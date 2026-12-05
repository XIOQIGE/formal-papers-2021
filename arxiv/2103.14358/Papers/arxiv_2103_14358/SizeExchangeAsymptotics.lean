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

public import PaperLib.Combinatorics.Enumerative.BinomialAsymptotics
public import Papers.arxiv_2103_14358.SizeExchange

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymptotic Rank and Cardinality Upper Bounds for Size-Ordered Exchange

Theorem 3 and the asymptotic parameter optimization of Section 4 in Frankl, Pach, and Pálvölgyi,
*Exchange properties of finite set-systems* (`main.tex`),
constructing atomic downward-closed set-systems `sizeExchangeFinFamily n` on `Fin n` satisfying
`HasSizeExchange` with rank `(2 + o(1)) n / log₂ n` and cardinality
`2 ^ ((2 + o(1)) n log₂ log₂ n / log₂ n)` under standard Lean axioms inside
`namespace Papers.arxiv_2103_14358`.

## Main declarations

* `sizeOptPartSize`, `isGreatest_sizeOptPartSize`, `three_le_sizeOptPartSize`,
  `tendsto_sizeOptPartSize_div_logb`, `sizeOptPartCount`, `two_pow_le_sizeOptPartCount`,
  `le_sizeOptPartCount_mul_sizeOptPartSize`.
* `sizeExchangeFinFamily`, `isAtomicFamily_sizeExchangeFinFamily`,
  `isLowerSet_sizeExchangeFinFamily`, `hasSizeExchange_sizeExchangeFinFamily`,
  `setSystemRank_sizeExchangeFinFamily_le`, `setSystemRank_sizeExchangeFinFamily_le_of_dvd`.
* `card_le_exp_mul_div_pow_of_setSystemRank_le`,
  `exists_tendsto_zero_card_and_rank_sizeExchangeFinFamily`,
  `exists_sizeExchange_family_card_and_rank_bounds`,
  `eventually_exists_sizeExchange_family_le`,
  `sizeExchangeGridFamily_two_three_benchmark`.

## Source correspondence

* Theorem 3 (`main.tex` lines 190–194):
  `exists_tendsto_zero_card_and_rank_sizeExchangeFinFamily`,
  `exists_sizeExchange_family_card_and_rank_bounds`,
  `eventually_exists_sizeExchange_family_le`.
* Section 4 (`main.tex` lines 357–495): `sizeOptPartSize`, `sizeOptPartCount`,
  `sizeExchangeFinFamily`, `setSystemRank_sizeExchangeFinFamily_le`, and
  `sizeExchangeGridFamily_two_three_benchmark`.
-/

public section

namespace Papers.arxiv_2103_14358

open Finset Filter

/-! ### 4. General-`n` Family on `Fin n` and Asymptotic Upper Bounds -/

section FinFamilyAndBounds

/-- Optimal block size `k(n)` for `1 ≤ n`: the largest `k ∈ Icc 1 n` with `2 ^ (k - 2) ≤ n / k`
(defaulting to `1` at `n = 0`). -/
def sizeOptPartSize (n : ℕ) : ℕ :=
  max 1 (((Icc (1 : ℕ) n).filter fun k ↦ 2 ^ (k - 2) ≤ n / k).sup id)

theorem sizeOptPartSize_def (n : ℕ) : sizeOptPartSize n =
    max 1 (((Icc (1 : ℕ) n).filter fun k ↦ 2 ^ (k - 2) ≤ n / k).sup id) := by
  rw [sizeOptPartSize]

private lemma one_le_sizeOptPartSize (n : ℕ) : 1 ≤ sizeOptPartSize n := le_max_left _ _

/-- For `1 ≤ n`, `sizeOptPartSize n` is the greatest integer `k ≥ 1` with `2 ^ (k - 2) ≤ n / k`. -/
theorem isGreatest_sizeOptPartSize {n : ℕ} (hn : 1 ≤ n) :
    IsGreatest {k : ℕ | 1 ≤ k ∧ 2 ^ (k - 2) ≤ n / k} (sizeOptPartSize n) := by
  let S := (Icc (1 : ℕ) n).filter fun k ↦ 2 ^ (k - 2) ≤ n / k
  have h1S : 1 ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hn⟩, by simpa using hn⟩
  obtain ⟨k₀, hk₀, hsup⟩ := exists_mem_eq_sup S ⟨1, h1S⟩ id
  have heq : sizeOptPartSize n = k₀ := by
    rw [sizeOptPartSize_def]
    change max 1 (S.sup id) = k₀
    have := Finset.le_sup (f := id) h1S
    rw [hsup] at this ⊢
    dsimp only [id] at this ⊢
    omega
  rw [heq]
  obtain ⟨hk₀Icc, hk₀div⟩ := mem_filter.mp hk₀
  refine ⟨⟨(mem_Icc.mp hk₀Icc).1, hk₀div⟩, fun k ⟨hk1, hkdiv⟩ ↦ ?_⟩
  have h1_div : 1 ≤ n / k := (Nat.one_le_pow _ 2 (by norm_num)).trans hkdiv
  have hkn := (Nat.one_mul k).symm.trans_le
    ((Nat.mul_le_mul_right k h1_div).trans (Nat.div_mul_le_self n k))
  have hle := Finset.le_sup (f := id) (s := S) (mem_filter.mpr ⟨mem_Icc.mpr ⟨hk1, hkn⟩, hkdiv⟩)
  rw [hsup] at hle
  exact hle

/-- For `6 ≤ n`, `3 ≤ sizeOptPartSize n`. -/
theorem three_le_sizeOptPartSize {n : ℕ} (hn : 6 ≤ n) : 3 ≤ sizeOptPartSize n :=
  (isGreatest_sizeOptPartSize (by omega)).2 ⟨by omega, by omega⟩

private lemma le_logb_two_of_two_pow_le {m n : ℕ} (h : 2 ^ m ≤ n) :
    (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
  calc (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ (m : ℝ)) :=
        (Real.logb_rpow (by norm_num) (by norm_num)).symm
    _ = Real.logb 2 ((2 ^ m : ℕ) : ℝ) := by rw [Real.rpow_natCast]; norm_cast
    _ ≤ Real.logb 2 (n : ℝ) :=
        Real.logb_le_logb_of_le (by norm_num) (by positivity) (by exact_mod_cast h)

private lemma sizeOptPartSize_le_logb_add_two {n : ℕ} (hn : 8 ≤ n) :
    (sizeOptPartSize n : ℝ) ≤ Real.logb 2 (n : ℝ) + 2 := by
  have hk3 := three_le_sizeOptPartSize (by omega : 6 ≤ n)
  have hlog := le_logb_two_of_two_pow_le
    (((isGreatest_sizeOptPartSize (by omega : 1 ≤ n)).1.2).trans (Nat.div_le_self n _))
  rw [Nat.cast_sub (by omega : 2 ≤ sizeOptPartSize n)] at hlog
  push_cast at hlog
  linarith

private lemma logb_sub_logb_logb_le_sizeOptPartSize {n : ℕ} (hn : 8 ≤ n) :
    Real.logb 2 (n : ℝ) - Real.logb 2 (Real.logb 2 (n : ℝ)) ≤ (sizeOptPartSize n : ℝ) := by
  let k := sizeOptPartSize n
  let L := Real.logb 2 (n : ℝ)
  have hk1 : 1 ≤ k := one_le_sizeOptPartSize n
  have hL3 : (3 : ℝ) ≤ L := le_logb_two_of_two_pow_le (m := 3) (by omega)
  have hL_pos : (0 : ℝ) < L := by linarith
  have hnot : ¬ (2 ^ (k + 1 - 2) ≤ n / (k + 1)) := fun hle ↦ by
    have hmax : k + 1 ≤ sizeOptPartSize n :=
      (isGreatest_sizeOptPartSize (by omega : 1 ≤ n)).2 ⟨by omega, hle⟩
    dsimp only [k] at hmax
    omega
  rw [show k + 1 - 2 = k - 1 by omega, Nat.le_div_iff_mul_le (by omega : 0 < k + 1), not_le] at hnot
  have hlt_real : (n : ℝ) < ((k : ℝ) + 1) * (2 : ℝ) ^ (k - 1) := by
    have : (n : ℝ) < ((2 ^ (k - 1) * (k + 1) : ℕ) : ℝ) := by exact_mod_cast hnot
    push_cast at this
    linarith
  have hk1_le : (k : ℝ) + 1 ≤ 2 * L := by
    have := sizeOptPartSize_le_logb_add_two hn
    linarith
  have hn_le : (n : ℝ) ≤ L * (2 : ℝ) ^ (k : ℝ) := by
    have hpow_k : (2 : ℝ) * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ (k : ℝ) := by
      rw [Real.rpow_natCast, ← pow_succ', Nat.sub_add_cancel hk1]
    calc (n : ℝ) ≤ ((k : ℝ) + 1) * (2 : ℝ) ^ (k - 1) := hlt_real.le
      _ ≤ (2 * L) * (2 : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_right hk1_le (by positivity)
      _ = L * ((2 : ℝ) * (2 : ℝ) ^ (k - 1)) := by ring
      _ = L * (2 : ℝ) ^ (k : ℝ) := by rw [hpow_k]
  have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity)
    ((div_le_iff₀ hL_pos).mpr (by linarith : (n : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) * L))
  rwa [Real.logb_div (by positivity) hL_pos.ne', Real.logb_rpow (by norm_num) (by norm_num)] at hlog

private lemma tendsto_logb_two_natCast : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
  (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop

private lemma tendsto_logb_div_self_real :
    Tendsto (fun x : ℝ ↦ Real.logb 2 x / x) atTop (nhds 0) := by
  simpa using Real.tendsto_pow_logb_div_mul_add_atTop (b := 2) 1 0 1 one_ne_zero

private lemma tendsto_logb_div_self_natCast :
    Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  tendsto_logb_div_self_real.comp tendsto_natCast_atTop_atTop

/-- Asymptotic scaling `sizeOptPartSize n / log₂ n → 1` (`k = (1 + o(1)) log₂ n`). -/
theorem tendsto_sizeOptPartSize_div_logb :
    Tendsto (fun n : ℕ ↦ (sizeOptPartSize n : ℝ) / Real.logb 2 (n : ℝ)) atTop (nhds 1) := by
  have hLL := tendsto_logb_div_self_real.comp tendsto_logb_two_natCast
  have h2L : Tendsto (fun n : ℕ ↦ 2 / Real.logb 2 (n : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_logb_two_natCast
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hLL) (by simpa using tendsto_const_nhds.add h2L) ?_ ?_
  · filter_upwards [eventually_ge_atTop 8] with n hn
    have hL_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hlb := div_le_div_of_nonneg_right (logb_sub_logb_logb_le_sizeOptPartSize hn) hL_pos.le
    rwa [sub_div, div_self hL_pos.ne'] at hlb
  · filter_upwards [eventually_ge_atTop 8] with n hn
    have hL_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < n))
    have hub := div_le_div_of_nonneg_right (sizeOptPartSize_le_logb_add_two hn) hL_pos.le
    rwa [add_div, div_self hL_pos.ne'] at hub

/-- Block count `m(n) = ⌈n / sizeOptPartSize n⌉` on `ℕ`. -/
def sizeOptPartCount (n : ℕ) : ℕ := (n + sizeOptPartSize n - 1) / sizeOptPartSize n

theorem sizeOptPartCount_def (n : ℕ) :
    sizeOptPartCount n = (n + sizeOptPartSize n - 1) / sizeOptPartSize n := by
  rw [sizeOptPartCount]

/-- For `6 ≤ n`, `2 ^ (sizeOptPartSize n - 2) ≤ sizeOptPartCount n`. -/
theorem two_pow_le_sizeOptPartCount {n : ℕ} (hn : 6 ≤ n) :
    2 ^ (sizeOptPartSize n - 2) ≤ sizeOptPartCount n := by
  have := one_le_sizeOptPartSize n
  exact (isGreatest_sizeOptPartSize (by omega)).1.2.trans (Nat.div_le_div_right (by omega))

/-- For every `n : ℕ`, `n ≤ sizeOptPartCount n * sizeOptPartSize n`. -/
theorem le_sizeOptPartCount_mul_sizeOptPartSize (n : ℕ) :
    n ≤ sizeOptPartCount n * sizeOptPartSize n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · let k := sizeOptPartSize n
    have hk : 0 < k := one_le_sizeOptPartSize n
    have := Nat.div_add_mod (n + k - 1) k
    have := Nat.mod_lt (n + k - 1) hk
    rw [sizeOptPartCount_def, Nat.mul_comm]
    change k * ((n + k - 1) / k) ≥ n
    omega

private lemma sizeOptPartCount_le_div_add_one (n : ℕ) :
    sizeOptPartCount n ≤ n / sizeOptPartSize n + 1 := by
  let k := sizeOptPartSize n
  have hk : 0 < k := one_le_sizeOptPartSize n
  have := Nat.div_add_mod n k
  have := Nat.mod_lt n hk
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr ?_)
  have : (n / k + 1 + 1) * k = k * (n / k) + k + k := by ring
  change n + k - 1 < (n / k + 1 + 1) * k
  omega

private lemma sizeOptPartCount_eq_div_of_dvd {n : ℕ} (hdvd : sizeOptPartSize n ∣ n) :
    sizeOptPartCount n = n / sizeOptPartSize n := by
  obtain ⟨q, hq_eq⟩ := hdvd
  let k := sizeOptPartSize n
  have hk : 0 < k := one_le_sizeOptPartSize n
  rw [sizeOptPartCount_def]
  change (n + k - 1) / k = n / k
  rw [hq_eq]
  change (k * q + k - 1) / k = k * q / k
  rw [Nat.mul_div_right _ hk]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simpa using Nat.div_eq_of_lt (a := k - 1) (b := k) (by omega)
  · rw [show k * q + k - 1 = k * q + (k - 1) by omega, Nat.mul_add_div hk,
      Nat.div_eq_of_lt (by omega : k - 1 < k)]
    rfl

/-- Canonical size-exchange set-system on `Fin n` for every `n : ℕ`: pulls back
`sizeExchangeGridFamily (sizeOptPartCount n) (sizeOptPartSize n)` for `6 ≤ n`, and uses
`(univ : Finset (Fin n)).powerset` for `n < 6`. -/
noncomputable def sizeExchangeFinFamily (n : ℕ) : Finset (Finset (Fin n)) :=
  if 6 ≤ n then pullbackEmb ((Fin.castLEEmb (le_sizeOptPartCount_mul_sizeOptPartSize n)).trans
      finProdFinEquiv.symm.toEmbedding)
    (sizeExchangeGridFamily (sizeOptPartCount n) (sizeOptPartSize n))
  else (univ : Finset (Fin n)).powerset

theorem sizeExchangeFinFamily_def (n : ℕ) : sizeExchangeFinFamily n =
    if 6 ≤ n then pullbackEmb ((Fin.castLEEmb (le_sizeOptPartCount_mul_sizeOptPartSize n)).trans
        finProdFinEquiv.symm.toEmbedding)
      (sizeExchangeGridFamily (sizeOptPartCount n) (sizeOptPartSize n))
    else (univ : Finset (Fin n)).powerset := by
  rw [sizeExchangeFinFamily]

/-- `sizeExchangeFinFamily n` is atomic for every `n : ℕ`. -/
theorem isAtomicFamily_sizeExchangeFinFamily (n : ℕ) :
    IsAtomicFamily (sizeExchangeFinFamily n) := by
  rw [sizeExchangeFinFamily_def]
  split_ifs with hn
  · exact (isAtomicFamily_sizeExchangeGridFamily _
      ((by omega : 1 ≤ 3).trans (three_le_sizeOptPartSize hn))).pullbackEmb _
  · exact isAtomicFamily_powerset_univ

/-- `sizeExchangeFinFamily n` is downward closed (`IsLowerSet`) for every `n : ℕ`. -/
theorem isLowerSet_sizeExchangeFinFamily (n : ℕ) :
    IsLowerSet ((sizeExchangeFinFamily n) : Set (Finset (Fin n))) := by
  rw [sizeExchangeFinFamily_def]
  split_ifs
  · exact isLowerSet_pullbackEmb (isLowerSet_sizeExchangeGridFamily _ _) _
  · exact isLowerSet_powerset_univ

/-- `sizeExchangeFinFamily n` satisfies `HasSizeExchange` for every `n : ℕ`. -/
theorem hasSizeExchange_sizeExchangeFinFamily (n : ℕ) :
    HasSizeExchange (sizeExchangeFinFamily n) := by
  rw [sizeExchangeFinFamily_def]
  split_ifs with hn
  · exact (hasSizeExchange_sizeExchangeGridFamily (three_le_sizeOptPartSize hn)
      (two_pow_le_sizeOptPartCount hn)).pullbackEmb _
  · exact hasSizeExchange_powerset_univ

/-- Non-asymptotic rank bound `setSystemRank (sizeExchangeFinFamily n) ≤ 2 * (n / k(n)) + 1` for
`6 ≤ n`. -/
theorem setSystemRank_sizeExchangeFinFamily_le {n : ℕ} (hn : 6 ≤ n) :
    setSystemRank (sizeExchangeFinFamily n) ≤ 2 * (n / sizeOptPartSize n) + 1 := by
  have hk3 := three_le_sizeOptPartSize hn
  have hm := two_pow_le_sizeOptPartCount hn
  have hm_pow := (Nat.pow_le_pow_right (by norm_num)
    (by omega : sizeOptPartSize n - 3 ≤ sizeOptPartSize n - 2)).trans hm
  have := (isGreatest_sizeOptPartSize (by omega : 1 ≤ n)).1.2
  have := sizeOptPartCount_le_div_add_one n
  rw [sizeExchangeFinFamily_def]
  simp only [hn, ↓reduceIte]
  refine (setSystemRank_pullbackEmb_le _ _).trans ?_
  rw [setSystemRank_sizeExchangeGridFamily hk3 hm_pow]
  omega

/-- Exact-divisibility rank bound `setSystemRank (sizeExchangeFinFamily n) ≤ 2 * (n / k(n))` for
`6 ≤ n` when `sizeOptPartSize n ∣ n`. -/
theorem setSystemRank_sizeExchangeFinFamily_le_of_dvd {n : ℕ} (hn : 6 ≤ n)
    (hdvd : sizeOptPartSize n ∣ n) :
    setSystemRank (sizeExchangeFinFamily n) ≤ 2 * (n / sizeOptPartSize n) := by
  have hk3 := three_le_sizeOptPartSize hn
  have hm := two_pow_le_sizeOptPartCount hn
  rw [sizeExchangeFinFamily_def]
  simp only [hn, ↓reduceIte]
  exact (setSystemRank_pullbackEmb_le _ _).trans
    ((setSystemRank_sizeExchangeGridFamily_le_two_mul (by omega) hm).trans_eq
      (by rw [sizeOptPartCount_eq_div_of_dvd hdvd]))

/-- Hamming-ball upper bound: any family `ℱ` on `Fin n` with `setSystemRank ℱ ≤ R` (`1 ≤ R ≤ n`)
satisfies `(#ℱ : ℝ) ≤ (e n / R) ^ R`. -/
theorem card_le_exp_mul_div_pow_of_setSystemRank_le {n R : ℕ} (ℱ : Finset (Finset (Fin n)))
    (hR : setSystemRank ℱ ≤ R) (hR1 : 1 ≤ R) (hRn : R ≤ n) :
    (#ℱ : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (R : ℝ)) ^ R := by
  have hnat : (#ℱ : ℝ) ≤ ∑ j ∈ range (setSystemRank ℱ + 1), (n.choose j : ℝ) := by
    simpa [Fintype.card_fin] using (by exact_mod_cast card_le_sum_choose_setSystemRank ℱ :
      (#ℱ : ℝ) ≤ ((∑ j ∈ range (setSystemRank ℱ + 1), (Fintype.card (Fin n)).choose j : ℕ) : ℝ))
  have hmono : ∑ j ∈ range (setSystemRank ℱ + 1), (n.choose j : ℝ) ≤
      ∑ j ∈ range (R + 1), (n.choose j : ℝ) * (1 : ℝ) ^ j := by
    simp only [one_pow, mul_one]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.add_le_add_right hR 1))
      fun _ _ _ ↦ by positivity
  exact (hnat.trans hmono).trans
    (by simpa using Real.sum_choose_mul_pow_le_exp_mul_div_pow hR1 hRn le_rfl)

/-- There exist sequences `o₁, o₂ : ℕ → ℝ` tending to `0` such that eventually
`#(sizeExchangeFinFamily n) ≤ 2 ^ ((2 + o₁ n) n log₂ (log₂ n) / log₂ n)` and
`setSystemRank (sizeExchangeFinFamily n) ≤ (2 + o₂ n) n / log₂ n`. -/
theorem exists_tendsto_zero_card_and_rank_sizeExchangeFinFamily :
    ∃ o₁ o₂ : ℕ → ℝ, Tendsto o₁ atTop (nhds 0) ∧ Tendsto o₂ atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop,
        (#(sizeExchangeFinFamily n) : ℝ) ≤ (2 : ℝ) ^ ((2 + o₁ n) * (n : ℝ) *
          Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) ∧
        (setSystemRank (sizeExchangeFinFamily n) : ℝ) ≤
          (2 + o₂ n) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  let L (n : ℕ) := Real.logb 2 (n : ℝ)
  let LL (n : ℕ) := Real.logb 2 (L n)
  let o₂ (n : ℕ) : ℝ := 2 * (L n / (sizeOptPartSize n : ℝ)) + L n / (n : ℝ) - 2
  let o₁ (n : ℕ) : ℝ := (2 * (L n / (sizeOptPartSize n : ℝ)) + 2 * (L n / (n : ℝ))) *
    (1 + Real.logb 2 (Real.exp 1) / LL n) - 2
  have hLk : Tendsto (fun n : ℕ ↦ L n / (sizeOptPartSize n : ℝ)) atTop (nhds 1) := by
    simpa [inv_div] using tendsto_sizeOptPartSize_div_logb.inv₀ one_ne_zero
  have hLL_top : Tendsto LL atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_logb_two_natCast
  have ho₂ : Tendsto o₂ atTop (nhds 0) := by
    simpa [o₂] using ((hLk.const_mul 2).add tendsto_logb_div_self_natCast).sub
      (tendsto_const_nhds (x := (2 : ℝ)))
  have ho₁ : Tendsto o₁ atTop (nhds 0) := by
    have h1 : Tendsto (fun n ↦ 2 * (L n / (sizeOptPartSize n : ℝ)) + 2 * (L n / (n : ℝ)))
        atTop (nhds 2) := by
      simpa using (hLk.const_mul 2).add (tendsto_logb_div_self_natCast.const_mul 2)
    have h2 : Tendsto (fun n ↦ 1 + Real.logb 2 (Real.exp 1) / LL n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hLL_top)
    simpa [o₁] using (h1.mul h2).sub (tendsto_const_nhds (x := (2 : ℝ)))
  refine ⟨o₁, o₂, ho₁, ho₂, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with n hn
  let k := sizeOptPartSize n
  let m := sizeOptPartCount n
  have hk4 : 4 ≤ k := (isGreatest_sizeOptPartSize (by omega : 1 ≤ n)).2 ⟨by omega, by omega⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL4 : (4 : ℝ) ≤ L n := le_logb_two_of_two_pow_le (m := 4) (by omega)
  have hL_pos : (0 : ℝ) < L n := by linarith
  have hLL_pos : (0 : ℝ) < LL n := Real.logb_pos (by norm_num) (by linarith)
  refine ⟨?_, ?_⟩
  · have hm2 : 1 ≤ 2 * m := by
      have := Nat.one_le_pow (sizeOptPartSize n - 2) 2 (by norm_num)
      have := two_pow_le_sizeOptPartCount (by omega : 6 ≤ n)
      omega
    have h2m_le_n : 2 * m ≤ n := by
      have := sizeOptPartCount_le_div_add_one n
      have := Nat.div_le_div_left (a := n) hk4 (by omega : 0 < 4)
      dsimp only [m, k] at *
      omega
    have hrk_2m : setSystemRank (sizeExchangeFinFamily n) ≤ 2 * m := by
      rw [sizeExchangeFinFamily_def]
      simp only [show 6 ≤ n by omega, ↓reduceIte]
      exact (setSystemRank_pullbackEmb_le _ _).trans
        (setSystemRank_sizeExchangeGridFamily_le_two_mul (by omega)
          (two_pow_le_sizeOptPartCount (by omega)))
    have hham := card_le_exp_mul_div_pow_of_setSystemRank_le (sizeExchangeFinFamily n)
      hrk_2m hm2 h2m_le_n
    have hn_le_mk : (n : ℝ) ≤ (m : ℝ) * (k : ℝ) := by
      exact_mod_cast le_sizeOptPartCount_mul_sizeOptPartSize n
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    have hbase_le : Real.exp 1 * (n : ℝ) / ((2 * m : ℕ) : ℝ) ≤ Real.exp 1 * L n := by
      have hk_le_2L : (k : ℝ) ≤ 2 * L n := by
        have := sizeOptPartSize_le_logb_add_two (by omega : 8 ≤ n)
        dsimp only [k, L] at *
        linarith
      have : (n : ℝ) ≤ 2 * (m : ℝ) * L n := by nlinarith
      push_cast
      rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.exp_pos 1]
    have hpow_le : (#(sizeExchangeFinFamily n) : ℝ) ≤
        (2 : ℝ) ^ ((2 * (m : ℝ)) * (Real.logb 2 (Real.exp 1) + LL n)) := by
      have h1 := hham.trans (pow_le_pow_left₀ (by positivity) hbase_le (2 * m))
      refine h1.trans_eq ?_
      rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num)
        (mul_pos (Real.exp_pos 1) hL_pos), ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
        Real.logb_mul (Real.exp_pos 1).ne' hL_pos.ne']
      dsimp only [LL]
      push_cast
      congr 1
      ring
    have hm_ub : (m : ℝ) ≤ (n : ℝ) / (k : ℝ) + 1 := by
      have hcnt : (m : ℝ) ≤ ((n / k + 1 : ℕ) : ℝ) := by
        exact_mod_cast sizeOptPartCount_le_div_add_one n
      push_cast at hcnt
      linarith [Nat.cast_div_le (m := n) (n := k) (α := ℝ)]
    refine hpow_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have hexp_id : (2 * ((n : ℝ) / (k : ℝ) + 1)) * (Real.logb 2 (Real.exp 1) + LL n) =
        (2 + o₁ n) * (n : ℝ) * LL n / L n := by
      dsimp only [o₁, k]
      field_simp [hn_pos.ne', hL_pos.ne', hLL_pos.ne', hk_pos.ne']
      ring
    rw [← hexp_id]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (add_nonneg (Real.logb_nonneg (by norm_num) (Real.one_le_exp zero_le_one)) hLL_pos.le)
  · have hrk : (setSystemRank (sizeExchangeFinFamily n) : ℝ) ≤ 2 * ((n : ℝ) / (k : ℝ)) + 1 := by
      have hnat : (setSystemRank (sizeExchangeFinFamily n) : ℝ) ≤ ((2 * (n / k) + 1 : ℕ) : ℝ) := by
        exact_mod_cast setSystemRank_sizeExchangeFinFamily_le (by omega)
      push_cast at hnat
      linarith [Nat.cast_div_le (m := n) (n := k) (α := ℝ)]
    refine hrk.trans_eq ?_
    dsimp only [o₂, k, L] at *
    field_simp [hn_pos.ne', hL_pos.ne', hk_pos.ne']
    ring

/-- There exist atomic downward-closed size-exchange families `ℱ n` on `Fin n` and `o₁, o₂ → 0`
such that eventually `#(ℱ n) ≤ 2 ^ ((2 + o₁ n) n log₂ (log₂ n) / log₂ n)` and
`setSystemRank (ℱ n) ≤ (2 + o₂ n) n / log₂ n`. -/
theorem exists_sizeExchange_family_card_and_rank_bounds :
    ∃ (ℱ : ∀ n : ℕ, Finset (Finset (Fin n))) (o₁ o₂ : ℕ → ℝ), (∀ n : ℕ, IsAtomicFamily (ℱ n) ∧
        IsLowerSet (ℱ n : Set (Finset (Fin n))) ∧ HasSizeExchange (ℱ n)) ∧
      Tendsto o₁ atTop (nhds 0) ∧ Tendsto o₂ atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop,
        (#(ℱ n) : ℝ) ≤ (2 : ℝ) ^ ((2 + o₁ n) * (n : ℝ) *
          Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) ∧
        (setSystemRank (ℱ n) : ℝ) ≤ (2 + o₂ n) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  obtain ⟨o₁, o₂, ho₁, ho₂, hev⟩ := exists_tendsto_zero_card_and_rank_sizeExchangeFinFamily
  exact ⟨sizeExchangeFinFamily, o₁, o₂, fun n ↦ ⟨isAtomicFamily_sizeExchangeFinFamily n,
    isLowerSet_sizeExchangeFinFamily n, hasSizeExchange_sizeExchangeFinFamily n⟩, ho₁, ho₂, hev⟩

/-- For every `ε > 0`, eventually there exists an atomic downward-closed size-exchange family `ℱ`
on `Fin n` with `#ℱ ≤ 2 ^ ((2 + ε) n log₂ (log₂ n) / log₂ n)` and
`setSystemRank ℱ ≤ (2 + ε) n / log₂ n`. -/
theorem eventually_exists_sizeExchange_family_le :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ ℱ : Finset (Finset (Fin n)),
      IsAtomicFamily ℱ ∧ IsLowerSet (ℱ : Set (Finset (Fin n))) ∧ HasSizeExchange ℱ ∧
      (#ℱ : ℝ) ≤ (2 : ℝ) ^ ((2 + ε) * (n : ℝ) *
        Real.logb 2 (Real.logb 2 (n : ℝ)) / Real.logb 2 (n : ℝ)) ∧
      (setSystemRank ℱ : ℝ) ≤ (2 + ε) * (n : ℝ) / Real.logb 2 (n : ℝ) := by
  intro ε hε
  obtain ⟨o₁, o₂, ho₁, ho₂, hev⟩ := exists_tendsto_zero_card_and_rank_sizeExchangeFinFamily
  filter_upwards [eventually_ge_atTop 4, hev, ho₁.eventually (gt_mem_nhds hε),
    ho₂.eventually (gt_mem_nhds hε)] with n hn ⟨hc, hr⟩ h1 h2
  have hL2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := le_logb_two_of_two_pow_le (m := 2) (by omega)
  have hL_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) := by linarith
  have hLL_nn : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by linarith)
  refine ⟨sizeExchangeFinFamily n, isAtomicFamily_sizeExchangeFinFamily n,
    isLowerSet_sizeExchangeFinFamily n, hasSizeExchange_sizeExchangeFinFamily n,
    hc.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_), hr.trans ?_⟩
  · rw [mul_div_assoc, mul_div_assoc, mul_assoc (2 + o₁ n), mul_assoc (2 + ε)]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end FinFamilyAndBounds

/-! ### 5. Threshold Intended-Domain Benchmark (`m = 2, k = 3`) -/

section Benchmark

/-- Intended-domain non-vacuity benchmark at `(m, k) = (2, 3)` (ground size `6`, meeting
`3 ≤ 3` and `2 ^ (3 - 2) = 2 ≤ 2`): `sizeExchangeGridFamily 2 3` is atomic, downward closed,
satisfies `HasSizeExchange`, has `setSystemRank = 4 < 6` and `#ℱ < 2 ^ 6`, yet fails
`HasBilateralExchange`. -/
theorem sizeExchangeGridFamily_two_three_benchmark : IsAtomicFamily (sizeExchangeGridFamily 2 3) ∧
      IsLowerSet ((sizeExchangeGridFamily 2 3) : Set (Finset (Fin 2 × Fin 3))) ∧
      HasSizeExchange (sizeExchangeGridFamily 2 3) ∧
      setSystemRank (sizeExchangeGridFamily 2 3) = 4 ∧
      setSystemRank (sizeExchangeGridFamily 2 3) < 6 ∧ #(sizeExchangeGridFamily 2 3) < 2 ^ 6 ∧
      ¬ HasBilateralExchange (sizeExchangeGridFamily 2 3) := by
  have hatom := isAtomicFamily_sizeExchangeGridFamily 2 (by norm_num : 1 ≤ 3)
  have hrk : setSystemRank (sizeExchangeGridFamily 2 3) = 4 := by
    rw [setSystemRank_sizeExchangeGridFamily (by norm_num) (by norm_num)]
    norm_num
  have huniv_not : (univ : Finset (Fin 2 × Fin 3)) ∉ sizeExchangeGridFamily 2 3 := fun hmem ↦ by
    have hle := card_le_setSystemRank hmem
    rw [hrk, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hle
    omega
  have hlt_pow : #(sizeExchangeGridFamily 2 3) < 2 ^ 6 := by
    have hssub : sizeExchangeGridFamily 2 3 ⊂ univ :=
      Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun heq ↦ huniv_not (heq ▸ mem_univ _)⟩
    simpa [card_univ, Fintype.card_finset, Fintype.card_prod, Fintype.card_fin] using
      card_lt_card hssub
  have hnot_bi : ¬ HasBilateralExchange (sizeExchangeGridFamily 2 3) := fun hbi ↦ by
    let A := sizeExchangeExtremalSet 2 3
    have hA_card : #A = 4 := by
      dsimp only [A]
      rw [card_sizeExchangeExtremalSet (by norm_num) (by norm_num)]
      norm_num
    have hb_notA : ((1, 1) : Fin 2 × Fin 3) ∉ A := by decide
    obtain ⟨-, ⟨x, hx, hins⟩⟩ := hbi A (sizeExchangeExtremalSet_mem (by norm_num) (by norm_num))
      {(1, 1)} (hatom.singleton_mem _) (card_pos.mp (by omega)) (singleton_nonempty _)
      (disjoint_singleton_right.mpr hb_notA)
    have hle := card_le_setSystemRank (mem_singleton.mp hx ▸ hins)
    rw [card_insert_of_notMem hb_notA, hA_card, hrk] at hle
    omega
  exact ⟨hatom, isLowerSet_sizeExchangeGridFamily 2 3,
    hasSizeExchange_sizeExchangeGridFamily (by norm_num) (by norm_num), hrk, by omega, hlt_pow,
    hnot_bi⟩

end Benchmark

end Papers.arxiv_2103_14358
