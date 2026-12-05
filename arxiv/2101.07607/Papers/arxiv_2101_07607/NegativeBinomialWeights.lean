module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Pierpaolo De Blasi, Ramsés H. Mena, Igor Prünster, "Asymptotic behavior of the number of distinct
values in a sample from the geometric stick-breaking process", arXiv:2101.07607 (2021-01-19),
https://arxiv.org/abs/2101.07607. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.LambertWNeg
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import TauCeti.Probability.Distributions.NegativeBinomial.Basic

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Analytic.Binomial

/-!
# Negative Binomial Stick-Breaking Weights and Lambert-W Inverse

This module formalizes Section 4 (general decreasing-frequency weights, shifted negative binomial
models for $s = 2, 3, 4$, threshold $\tilde{x}$, and exact inverse $m(x, p)$) and the Appendix
proof of the asymptotic expansion of $m(x, p)$ as $x \to 0^+$ via the lower Lambert $W$ branch
`Real.LambertWNeg.lambertWNeg`, from De Blasi, Mena, and Prünster (`arXiv:2101.07607v1`).

Under $0$-based Lean indexing `j : ℕ`, index `j` corresponds to the $(j + 1)$-st weight $w_{j+1}$
on $\{1, 2, \dots\}$.

## Main declarations

* `Papers.«arxiv-2101.07607».decreasingWeight`: general decreasing-frequency
  construction $w_{j+1} = \sum_{r \ge j} \phi(r) / (r + 1)$, with positivity, strict antitonicity,
  difference recurrence, and unit-sum conservation.
* `Papers.«arxiv-2101.07607».negBinomPmf` and
  `Papers.«arxiv-2101.07607».negBinomWeight`: shifted negative binomial pmf
  (bridged to `TauCeti.Probability.negativeBinomialWeightReal`) and induced decreasing weights,
  with closed forms for $s = 2, 3, 4$.
* `Papers.«arxiv-2101.07607».nb3Weight`: explicit $s = 3$ frequency
  $w_{j+1}(p) = p (1 - p)^j \frac{1 + (j + 1) p}{2}$.
* `Papers.«arxiv-2101.07607».nb3Threshold`: threshold
  $\tilde{x} = \frac{-1 + \sqrt{1 + 8 x}}{2}$ solving $w_1(\tilde{x}) = x$, with
  $x \le \tilde{x} \le 2 x$ and $\tilde{x} \sim 2 x$ as $x \to 0^+$.
* `Papers.«arxiv-2101.07607».nb3LambertArg` and
  `Papers.«arxiv-2101.07607».nb3Inv`: exact inverse $m(x, p)$ via
  `Real.LambertWNeg.lambertWNeg`, uniqueness, fixed-point equation, tail cardinality formula
  `Nat.card {j : ℕ | x ≤ nb3Weight p j} = ⌊nb3Inv x p + 1⌋₊`, continuity/measurability in $p$,
  and two-term asymptotic expansion `isBigO_nb3Inv_sub` as $x \to 0^+$.

## Source correspondence

* `knasymptotics-210119.tex` (`arXiv:2101.07607v1`):
  - General decreasing-frequency construction (Section 4, lines 674–680): `decreasingWeight`,
    `decreasingWeight_def`, `decreasingWeight_nonneg`, `summable_decreasingWeight_term`,
    `decreasingWeight_sub_succ`, `decreasingWeight_pos`, `decreasingWeight_strictAnti`,
    `decreasingWeight_antitone`, `tendsto_decreasingWeight_atTop`, `hasSum_decreasingWeight`.
  - Shifted negative binomial pmf and closed-form weights for $s = 2, 3, 4$ (Section 4, lines
    681–715, Eq. `\label{eq:wj}`): `negBinomPmf`, `negBinomPmf_def`, `negBinomPmf_nonneg`,
    `negBinomPmf_pos`, `negBinomPmf_eq_negativeBinomialWeightReal`, `hasSum_negBinomPmf`,
    `negBinomWeight`, `negBinomWeight_def`, `negBinomWeight_nonneg`, `negBinomWeight_pos`,
    `negBinomWeight_strictAnti`, `negBinomWeight_antitone`, `hasSum_negBinomWeight`,
    `negBinomWeight_two`, `negBinomWeight_three`, `negBinomWeight_four`, `nb3Weight`,
    `nb3Weight_def`, `nb3Weight_zero`, `nb3Weight_nonneg`, `nb3Weight_pos`,
    `nb3Weight_eq_negBinomWeight_three`, `nb3Weight_strictAnti`, `nb3Weight_antitone`,
    `hasSum_nb3Weight`, `tendsto_nb3Weight_atTop`.
  - Threshold $\tilde{x}$ (Section 4, lines 791–794): `nb3Threshold`, `nb3Threshold_def`,
    `nb3Threshold_zero`, `nb3Threshold_mul_eq`, `nb3Threshold_nonneg`, `nb3Threshold_pos`,
    `nb3Threshold_lt_one`, `nb3Threshold_mem_Ioo`, `nb3Threshold_le_iff`, `nb3Threshold_lt_iff`,
    `le_nb3Threshold_iff`, `lt_nb3Threshold_iff`, `le_nb3Threshold`, `nb3Threshold_le_two_mul`,
    `continuous_nb3Threshold`, `tendsto_nb3Threshold_zero`, `isEquivalent_nb3Threshold`.
  - Inverse $m(x, p)$ and tail cardinality (Section 4, lines 743–755, Eq. `\label{eq:m(x,p)}`,
    and Appendix, lines 1017–1067, Eq. `\label{eq:z}`, Eq. `\label{eq:T(x)_2}`):
    `nb3LambertArg`, `nb3LambertArg_def`, `nb3Inv`, `nb3Inv_def`,
    `one_add_div_mul_log_one_sub_lt_neg_one`, `neg_exp_neg_one_lt_mul_exp_log_one_sub`,
    `mul_exp_log_one_sub_le_nb3LambertArg`, `nb3LambertArg_neg`, `nb3LambertArg_mem_Ioo`,
    `nb3Inv_nonneg`, `nb3Inv_eq_spec`, `nb3Inv_unique`, `le_nb3Inv_iff`, `nb3Inv_fixed_point`,
    `card_nb3Weight_ge_eq_floor`, `nb3Inv_le_card_and_card_le`, `nb3Weight_ge_eq_empty`,
    `continuousOn_nb3Inv`, `measurable_nb3Inv`.
  - Asymptotic expansion of $m(x, p)$ as $x \to 0^+$ (Section 4, Eq. `\label{lemma:m(x,p)}`,
    lines 756–767, and Appendix, lines 1068–1117): `isBigO_nb3Inv_sub`.

## Formalization notes

None.
-/

@[expose] public section

open Asymptotics Filter MeasureTheory Real Real.LambertWNeg Set
open scoped Topology

namespace Papers.arxiv_2101_07607

/-! ### 1. General Decreasing-Frequency Construction -/

/-- General decreasing-frequency construction $w_{j+1} = \sum_{k \ge 0} \phi(j + k) / (j + k + 1)$
(with $0$-based Lean index `j : ℕ` representing paper index $j + 1 \ge 1$). -/
noncomputable def decreasingWeight (φ : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑' k : ℕ, φ (j + k) / ((j + k + 1 : ℕ) : ℝ)

/-- Definitional unfolding of `decreasingWeight`. -/
lemma decreasingWeight_def (φ : ℕ → ℝ) (j : ℕ) :
    decreasingWeight φ j = ∑' k : ℕ, φ (j + k) / ((j + k + 1 : ℕ) : ℝ) := rfl

/-- Nonnegativity of `decreasingWeight` when `φ` is pointwise nonnegative. -/
theorem decreasingWeight_nonneg {φ : ℕ → ℝ} (hφ : ∀ k, 0 ≤ φ k) (j : ℕ) :
    0 ≤ decreasingWeight φ j :=
  tsum_nonneg fun k ↦ div_nonneg (hφ (j + k)) (Nat.cast_nonneg _)

/-- Summability of the shifted divided tail defining `decreasingWeight φ j`. -/
theorem summable_decreasingWeight_term {φ : ℕ → ℝ} (hφ_sum : Summable φ)
    (hφ_nn : ∀ k, 0 ≤ φ k) (j : ℕ) :
    Summable fun k : ℕ ↦ φ (j + k) / ((j + k + 1 : ℕ) : ℝ) := by
  have hshift : Summable fun k : ℕ ↦ φ (j + k) := by
    simpa [Nat.add_comm] using (summable_nat_add_iff j).mpr hφ_sum
  refine hshift.of_nonneg_of_le
    (fun k ↦ div_nonneg (hφ_nn (j + k)) (Nat.cast_nonneg _)) fun k ↦ ?_
  have hden : (1 : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le (j + k))
  exact div_le_self (hφ_nn (j + k)) hden

/-- One-step difference identity:
`decreasingWeight φ j - decreasingWeight φ (j + 1) = φ j / (j + 1)`. -/
theorem decreasingWeight_sub_succ {φ : ℕ → ℝ} (hφ_sum : Summable φ)
    (hφ_nn : ∀ k, 0 ≤ φ k) (j : ℕ) :
    decreasingWeight φ j - decreasingWeight φ (j + 1) = φ j / ((j : ℝ) + 1) := by
  have hsum := summable_decreasingWeight_term hφ_sum hφ_nn j
  rw [decreasingWeight_def, decreasingWeight_def, hsum.tsum_eq_zero_add]
  have htail : (∑' k : ℕ, φ (j + (k + 1)) / ((j + (k + 1) + 1 : ℕ) : ℝ)) =
      ∑' k : ℕ, φ (j + 1 + k) / ((j + 1 + k + 1 : ℕ) : ℝ) := by
    congr 1
    ext k
    simp only [Nat.add_assoc, Nat.add_comm k 1]
  rw [add_zero, htail]
  push_cast
  ring

/-- Strict positivity of `decreasingWeight φ j` when `φ` is summable and strictly positive. -/
theorem decreasingWeight_pos {φ : ℕ → ℝ} (hφ_sum : Summable φ)
    (hφ_pos : ∀ k, 0 < φ k) (j : ℕ) :
    0 < decreasingWeight φ j := by
  have hnn : ∀ k, 0 ≤ φ k := fun k ↦ (hφ_pos k).le
  have hdiff := decreasingWeight_sub_succ hφ_sum hnn j
  have hsucc : 0 ≤ decreasingWeight φ (j + 1) := decreasingWeight_nonneg hnn (j + 1)
  have hterm : 0 < φ j / ((j : ℝ) + 1) := div_pos (hφ_pos j) (by positivity)
  linarith

/-- Strict antitonicity of `decreasingWeight φ` when `φ` is summable and strictly positive. -/
theorem decreasingWeight_strictAnti {φ : ℕ → ℝ} (hφ_sum : Summable φ)
    (hφ_pos : ∀ k, 0 < φ k) :
    StrictAnti (decreasingWeight φ) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  have hdiff := decreasingWeight_sub_succ hφ_sum (fun k ↦ (hφ_pos k).le) j
  have hterm : 0 < φ j / ((j : ℝ) + 1) := div_pos (hφ_pos j) (by positivity)
  linarith

/-- Antitonicity of `decreasingWeight φ` when `φ` is summable and nonnegative. -/
theorem decreasingWeight_antitone {φ : ℕ → ℝ} (hφ_sum : Summable φ)
    (hφ_nn : ∀ k, 0 ≤ φ k) :
    Antitone (decreasingWeight φ) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  have hdiff := decreasingWeight_sub_succ hφ_sum hφ_nn j
  have hterm : 0 ≤ φ j / ((j : ℝ) + 1) := div_nonneg (hφ_nn j) (by positivity)
  linarith

/-- Vanishing at infinity: `decreasingWeight φ j → 0` as `j → ∞`. -/
theorem tendsto_decreasingWeight_atTop {φ : ℕ → ℝ} (hφ_sum : Summable φ)
    (hφ_nn : ∀ k, 0 ≤ φ k) :
    Tendsto (decreasingWeight φ) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_sum_nat_add φ) (fun j ↦ decreasingWeight_nonneg hφ_nn j) fun j ↦ ?_
  rw [decreasingWeight_def]
  have hshift : Summable fun k : ℕ ↦ φ (k + j) := (summable_nat_add_iff j).mpr hφ_sum
  have hle : ∀ k : ℕ, φ (j + k) / ((j + k + 1 : ℕ) : ℝ) ≤ φ (k + j) := fun k ↦ by
    have hden : (1 : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le (j + k))
    simpa [Nat.add_comm] using div_le_self (hφ_nn (j + k)) hden
  exact (summable_decreasingWeight_term hφ_sum hφ_nn j).tsum_le_tsum hle hshift

/-- Total probability mass conservation: if `HasSum φ 1` and `φ ≥ 0`, then
`HasSum (decreasingWeight φ) 1`. -/
theorem hasSum_decreasingWeight {φ : ℕ → ℝ} (hφ_sum : HasSum φ 1)
    (hφ_nn : ∀ k, 0 ≤ φ k) :
    HasSum (decreasingWeight φ) 1 := by
  have hsumm : Summable φ := hφ_sum.summable
  have hterm : Summable fun r : ℕ ↦ φ r / ((r + 1 : ℕ) : ℝ) := by
    simpa using summable_decreasingWeight_term hsumm hφ_nn 0
  have hweight_eq : ∀ j : ℕ,
      decreasingWeight φ j = ∑' r : ℕ, if j ≤ r then φ r / ((r + 1 : ℕ) : ℝ) else 0 := by
    intro j
    let g : ℕ → ℝ := fun r ↦ if j ≤ r then φ r / ((r + 1 : ℕ) : ℝ) else 0
    have hg_sum : Summable g := by
      refine hterm.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
      · dsimp [g]
        split_ifs
        · exact div_nonneg (hφ_nn r) (Nat.cast_nonneg _)
        · exact le_rfl
      · dsimp [g]
        split_ifs
        · exact le_rfl
        · exact div_nonneg (hφ_nn r) (Nat.cast_nonneg _)
    have hsplit := hg_sum.sum_add_tsum_nat_add j
    have hhead : ∑ i ∈ Finset.range j, g i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right_iff.mpr
        fun h ↦ absurd h (Nat.not_le.mpr (Finset.mem_range.mp hi))
    have htail : (∑' k : ℕ, g (k + j)) = decreasingWeight φ j := by
      rw [decreasingWeight_def]
      congr 1
      ext k
      simp only [g, Nat.add_comm k j]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right j k) h
    linarith
  have hsub_sum : ∀ N j : ℕ,
      Summable fun r : ℕ ↦ if j ≤ r then φ r / ((r + 1 : ℕ) : ℝ) else 0 := by
    intro N j
    refine hterm.of_nonneg_of_le (fun r ↦ ?_) (fun r ↦ ?_)
    · split_ifs
      · exact div_nonneg (hφ_nn r) (Nat.cast_nonneg _)
      · exact le_rfl
    · split_ifs
      · exact le_rfl
      · exact div_nonneg (hφ_nn r) (Nat.cast_nonneg _)
  have hinner : ∀ N r : ℕ,
      (∑ j ∈ Finset.range N, if j ≤ r then φ r / ((r + 1 : ℕ) : ℝ) else 0) =
        ((min N (r + 1) : ℕ) : ℝ) * (φ r / ((r + 1 : ℕ) : ℝ)) := by
    intro N r
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hfilt : (Finset.range N).filter (fun j ↦ j ≤ r) = Finset.range (min N (r + 1)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff, Nat.lt_succ_iff]
    rw [hfilt, Finset.card_range]
  have hinner_le : ∀ N r : ℕ,
      (∑ j ∈ Finset.range N, if j ≤ r then φ r / ((r + 1 : ℕ) : ℝ) else 0) ≤ φ r := by
    intro N r
    rw [hinner N r]
    have hle : ((min N (r + 1) : ℕ) : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.min_le_right N (r + 1)
    have hdiv : 0 ≤ φ r / ((r + 1 : ℕ) : ℝ) := div_nonneg (hφ_nn r) (Nat.cast_nonneg _)
    have hmul := mul_le_mul_of_nonneg_right hle hdiv
    have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
    rwa [mul_div_cancel₀ _ hne] at hmul
  have hterm_sum : ∀ N : ℕ, Summable fun r : ℕ ↦
      ∑ j ∈ Finset.range N, if j ≤ r then φ r / ((r + 1 : ℕ) : ℝ) else 0 := by
    intro N
    refine hsumm.of_nonneg_of_le (fun r ↦ Finset.sum_nonneg fun j _ ↦ ?_) (hinner_le N)
    split_ifs
    · exact div_nonneg (hφ_nn r) (Nat.cast_nonneg _)
    · exact le_rfl
  have hpartial_ge : ∀ N : ℕ,
      ∑ r ∈ Finset.range N, φ r ≤ ∑ j ∈ Finset.range N, decreasingWeight φ j := by
    intro N
    simp_rw [hweight_eq]
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsub_sum N j]
    have hfin : ∑ r ∈ Finset.range N, φ r =
        ∑ r ∈ Finset.range N,
          ∑ j ∈ Finset.range N, if j ≤ r then φ r / ((r + 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [hinner N r, min_eq_right (Nat.succ_le_of_lt (Finset.mem_range.mp hr))]
      have hne : ((r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      push_cast
      field_simp [hne]
    rw [hfin]
    exact (hterm_sum N).sum_le_tsum (Finset.range N) fun r _ ↦
      Finset.sum_nonneg fun j _ ↦ by
        split_ifs
        · exact div_nonneg (hφ_nn r) (Nat.cast_nonneg _)
        · exact le_rfl
  have hpartial_le : ∀ N : ℕ, ∑ j ∈ Finset.range N, decreasingWeight φ j ≤ 1 := by
    intro N
    simp_rw [hweight_eq]
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsub_sum N j, ← hφ_sum.tsum_eq]
    exact Summable.tsum_le_tsum (hinner_le N) (hterm_sum N) hsumm
  rw [hasSum_iff_tendsto_nat_of_nonneg (decreasingWeight_nonneg hφ_nn)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hφ_sum.tendsto_sum_nat tendsto_const_nhds
    hpartial_ge hpartial_le

/-! ### 2. Shifted Negative Binomial PMF and Closed-Form Weights -/

/-- Shifted negative binomial probability mass function
$\phi(k + 1; s, p) = \binom{k + s - 1}{k} p^s (1 - p)^k$ on `k : ℕ`. -/
noncomputable def negBinomPmf (s : ℕ) (p : ℝ) (k : ℕ) : ℝ :=
  (Nat.choose (k + s - 1) k : ℝ) * p ^ s * (1 - p) ^ k

/-- Definitional unfolding of `negBinomPmf`. -/
lemma negBinomPmf_def (s : ℕ) (p : ℝ) (k : ℕ) :
    negBinomPmf s p k = (Nat.choose (k + s - 1) k : ℝ) * p ^ s * (1 - p) ^ k := rfl

/-- Nonnegativity of `negBinomPmf s p k` for $p \in [0, 1]$. -/
theorem negBinomPmf_nonneg (s : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (k : ℕ) :
    0 ≤ negBinomPmf s p k := by
  rw [negBinomPmf_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 s)) (pow_nonneg h1p k)

/-- Strict positivity of `negBinomPmf s p k` for $s \ge 1$ and $p \in (0, 1)$. -/
theorem negBinomPmf_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (k : ℕ) :
    0 < negBinomPmf s p k := by
  rw [negBinomPmf_def]
  have hchoose : 0 < Nat.choose (k + s - 1) k := Nat.choose_pos (by omega)
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  exact mul_pos (mul_pos (Nat.cast_pos.mpr hchoose) (pow_pos hp.1 s)) (pow_pos h1p k)

private lemma ring_multichoose_natCast (s k : ℕ) :
    Ring.multichoose (s : ℝ) k = (Nat.choose (k + s - 1) k : ℝ) := by
  have hcast : Ring.multichoose (s : ℝ) k = ((Nat.multichoose s k : ℕ) : ℝ) := by
    apply (nsmul_right_injective (Nat.factorial_ne_zero k))
    dsimp only
    have hnat : k.factorial * Nat.multichoose s k = (ascPochhammer ℕ k).smeval s := by
      change k.factorial * Ring.multichoose s k = (ascPochhammer ℕ k).smeval s
      rw [← smul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer]
    rw [Ring.factorial_nsmul_multichoose_eq_ascPochhammer, Polynomial.smeval_at_natCast,
      nsmul_eq_mul, ← Nat.cast_mul, hnat]
  rw [hcast, Nat.multichoose_eq, Nat.add_comm s k]

/-- Bridge to `TauCeti.Probability.negativeBinomialWeightReal`: for every `s : ℕ`, `p : ℝ`, and
`k : ℕ`, `negBinomPmf s p k = TauCeti.Probability.negativeBinomialWeightReal (s : ℝ) p k`. -/
theorem negBinomPmf_eq_negativeBinomialWeightReal (s : ℕ) (p : ℝ) (k : ℕ) :
    negBinomPmf s p k = TauCeti.Probability.negativeBinomialWeightReal (s : ℝ) p k := by
  rw [negBinomPmf_def, TauCeti.Probability.negativeBinomialWeightReal_eq_coeff (Nat.cast_nonneg s),
    ring_multichoose_natCast, Real.rpow_eq_pow, Real.rpow_natCast]

/-- Unit probability sum of `negBinomPmf s p` for any `s : ℕ` and $p \in (0, 1)$. -/
theorem hasSum_negBinomPmf (s : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasSum (negBinomPmf s p) 1 := by
  have h1p_abs : |1 - p| < 1 := by
    rw [abs_of_pos (sub_pos.mpr hp.2)]
    linarith [hp.1]
  have hbase := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := (s : ℝ)) h1p_abs
  have hmul := hbase.mul_left (p ^ s)
  have hden : 1 - (1 - p) = p := by ring
  have hval : p ^ s * (1 / (1 - (1 - p)) ^ (s : ℝ)) = 1 := by
    rw [hden, Real.rpow_natCast]
    exact mul_one_div_cancel (pow_ne_zero s hp.1.ne')
  rw [hval] at hmul
  refine hmul.congr_fun fun k ↦ ?_
  rw [negBinomPmf_def, ring_multichoose_natCast]
  ring

/-- Decreasing-frequency stick-breaking weights induced by the shifted negative binomial pmf
`negBinomPmf s p`. -/
noncomputable def negBinomWeight (s : ℕ) (p : ℝ) (j : ℕ) : ℝ :=
  decreasingWeight (negBinomPmf s p) j

/-- Definitional unfolding of `negBinomWeight`. -/
lemma negBinomWeight_def (s : ℕ) (p : ℝ) (j : ℕ) :
    negBinomWeight s p j = decreasingWeight (negBinomPmf s p) j := rfl

/-- Nonnegativity of `negBinomWeight s p j` for $p \in [0, 1]$. -/
theorem negBinomWeight_nonneg (s : ℕ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ negBinomWeight s p j :=
  decreasingWeight_nonneg (negBinomPmf_nonneg s hp) j

/-- Strict positivity of `negBinomWeight s p j` for $s \ge 1$ and $p \in (0, 1)$. -/
theorem negBinomWeight_pos {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    0 < negBinomWeight s p j :=
  decreasingWeight_pos (hasSum_negBinomPmf s hp).summable (negBinomPmf_pos hs hp) j

/-- Strict antitonicity of `negBinomWeight s p` for $s \ge 1$ and $p \in (0, 1)$. -/
theorem negBinomWeight_strictAnti {s : ℕ} (hs : 1 ≤ s) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictAnti (negBinomWeight s p) :=
  decreasingWeight_strictAnti (hasSum_negBinomPmf s hp).summable (negBinomPmf_pos hs hp)

/-- Antitonicity of `negBinomWeight s p` for $p \in (0, 1)$. -/
theorem negBinomWeight_antitone (s : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Antitone (negBinomWeight s p) :=
  decreasingWeight_antitone (hasSum_negBinomPmf s hp).summable
    (negBinomPmf_nonneg s (Ioo_subset_Icc_self hp))

/-- Unit total sum `HasSum (negBinomWeight s p) 1` for $p \in (0, 1)$. -/
theorem hasSum_negBinomWeight (s : ℕ) {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasSum (negBinomWeight s p) 1 :=
  hasSum_decreasingWeight (hasSum_negBinomPmf s hp)
    (negBinomPmf_nonneg s (Ioo_subset_Icc_self hp))

private lemma eq_decreasingWeight_of_sub_succ {a φ : ℕ → ℝ} (hφ_nn : ∀ k, 0 ≤ φ k)
    (hdiff : ∀ j, a j - a (j + 1) = φ j / ((j : ℝ) + 1))
    (hlim : Tendsto a atTop (𝓝 0)) (j : ℕ) :
    decreasingWeight φ j = a j := by
  have htend : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, φ (j + k) / ((j + k + 1 : ℕ) : ℝ))
      atTop (𝓝 (a j)) := by
    have hsum : ∀ N : ℕ,
        (∑ k ∈ Finset.range N, φ (j + k) / ((j + k + 1 : ℕ) : ℝ)) = a j - a (j + N) := by
      intro N
      have htel : (∑ k ∈ Finset.range N, (a (j + k) - a (j + (k + 1)))) = a j - a (j + N) := by
        simpa [add_zero] using Finset.sum_range_sub' (fun k ↦ a (j + k)) N
      rw [← htel]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Nat.add_assoc, hdiff (j + k)]
      push_cast
      ring
    simp_rw [hsum]
    have hlim_shift : Tendsto (fun N : ℕ ↦ a (j + N)) atTop (𝓝 0) :=
      (hlim.comp (tendsto_add_atTop_nat j)).congr fun N ↦ by simp [Nat.add_comm]
    simpa [sub_zero] using tendsto_const_nhds.sub hlim_shift
  have hhas : HasSum (fun k : ℕ ↦ φ (j + k) / ((j + k + 1 : ℕ) : ℝ)) (a j) :=
    (hasSum_iff_tendsto_nat_of_nonneg
      (fun k ↦ div_nonneg (hφ_nn (j + k)) (Nat.cast_nonneg _)) (a j)).mpr htend
  exact hhas.tsum_eq

private lemma tendsto_natCast_pow_mul_const_pow_nhds_zero (m : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Tendsto (fun j : ℕ ↦ (j : ℝ) ^ m * r ^ j) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj0 : j ≠ 0 := Nat.one_le_iff_ne_zero.mp hj
    simp [zero_pow hj0]
  · have hlog : 0 < -log r := neg_pos.mpr (log_neg hr_pos hr1)
    have hreal := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (m : ℝ) (-log r) hlog).comp
      tendsto_natCast_atTop_atTop
    refine hreal.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    dsimp only [Function.comp_def]
    rw [rpow_natCast, neg_neg, mul_comm (log r), exp_nat_mul, exp_log hr_pos]

/-- Closed-form geometric weights for $s = 2$:
$w_{j+1}(p) = p (1 - p)^j$ for $p \in (0, 1)$. -/
theorem negBinomWeight_two {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    negBinomWeight 2 p j = p * (1 - p) ^ j := by
  have h1p0 : 0 ≤ 1 - p := (sub_pos.mpr hp.2).le
  have h1p1 : 1 - p < 1 := sub_lt_self 1 hp.1
  rw [negBinomWeight_def]
  refine eq_decreasingWeight_of_sub_succ (a := fun k : ℕ ↦ p * (1 - p) ^ k)
    (negBinomPmf_nonneg 2 (Ioo_subset_Icc_self hp)) (fun k ↦ ?_) ?_ j
  · rw [negBinomPmf_def]
    have hchoose : Nat.choose (k + 2 - 1) k = k + 1 := by
      rw [show k + 2 - 1 = k + 1 by omega, Nat.choose_succ_self_right]
    rw [hchoose, Nat.cast_add, Nat.cast_one]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hne]
    ring
  · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h1p0 h1p1).const_mul p

/-- Closed-form weights for $s = 3$ (Eq. `\eqref{eq:wj}`):
$w_{j+1}(p) = p (1 - p)^j \frac{1 + (j + 1) p}{2}$ for $p \in (0, 1)$. -/
theorem negBinomWeight_three {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    negBinomWeight 3 p j = p * (1 - p) ^ j * (1 + ((j : ℝ) + 1) * p) / 2 := by
  have h1p0 : 0 ≤ 1 - p := (sub_pos.mpr hp.2).le
  have h1p1 : 1 - p < 1 := sub_lt_self 1 hp.1
  rw [negBinomWeight_def]
  refine eq_decreasingWeight_of_sub_succ
    (a := fun k : ℕ ↦ p * (1 - p) ^ k * (1 + ((k : ℝ) + 1) * p) / 2)
    (negBinomPmf_nonneg 3 (Ioo_subset_Icc_self hp)) (fun k ↦ ?_) ?_ j
  · rw [negBinomPmf_def, show k + 3 - 1 = k + 2 by omega]
    have hchoose : 2 * Nat.choose (k + 2) k = (k + 2) * (k + 1) := by
      rw [← Nat.choose_symm (by omega : k ≤ k + 2), show k + 2 - k = 2 by omega,
        Nat.choose_two_right, show k + 2 - 1 = k + 1 by omega, mul_comm (k + 2) (k + 1),
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (k + 1)).two_dvd, mul_comm]
    have hchoose_real : (Nat.choose (k + 2) k : ℝ) = ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 := by
      have h := congrArg (Nat.cast (R := ℝ)) hchoose
      push_cast at h
      linarith
    rw [hchoose_real]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [pow_succ]
    field_simp [hne]
    ring
  · have hlim0 := tendsto_pow_atTop_nhds_zero_of_lt_one h1p0 h1p1
    have hlim1 := tendsto_natCast_pow_mul_const_pow_nhds_zero 1 h1p0 h1p1
    have hcomb : Tendsto (fun k : ℕ ↦ (p * (1 + p) / 2) * (1 - p) ^ k +
        (p ^ 2 / 2) * ((k : ℝ) ^ 1 * (1 - p) ^ k)) atTop (𝓝 0) := by
      simpa using (hlim0.const_mul (p * (1 + p) / 2)).add (hlim1.const_mul (p ^ 2 / 2))
    refine hcomb.congr fun k ↦ ?_
    ring

/-- Closed-form weights for $s = 4$:
$w_{j+1}(p) = p (1 - p)^j \frac{2 + 2(j+1)p + (j+1)p^2 + (j+1)^2 p^2}{6}$ for $p \in (0, 1)$. -/
theorem negBinomWeight_four {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    negBinomWeight 4 p j = p * (1 - p) ^ j *
      (2 + 2 * ((j : ℝ) + 1) * p + ((j : ℝ) + 1) * p ^ 2 + ((j : ℝ) + 1) ^ 2 * p ^ 2) / 6 := by
  have h1p0 : 0 ≤ 1 - p := (sub_pos.mpr hp.2).le
  have h1p1 : 1 - p < 1 := sub_lt_self 1 hp.1
  rw [negBinomWeight_def]
  refine eq_decreasingWeight_of_sub_succ
    (a := fun k : ℕ ↦ p * (1 - p) ^ k *
      (2 + 2 * ((k : ℝ) + 1) * p + ((k : ℝ) + 1) * p ^ 2 + ((k : ℝ) + 1) ^ 2 * p ^ 2) / 6)
    (negBinomPmf_nonneg 4 (Ioo_subset_Icc_self hp)) (fun k ↦ ?_) ?_ j
  · rw [negBinomPmf_def, show k + 4 - 1 = k + 3 by omega]
    have hchoose : 6 * Nat.choose (k + 3) k = (k + 3) * (k + 2) * (k + 1) := by
      rw [← Nat.choose_symm (by omega : k ≤ k + 3), show k + 3 - k = 3 by omega]
      have hmul := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.descFactorial_one] at hmul
      have hfac : Nat.factorial 3 = 6 := by decide
      rw [hfac, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at hmul
      linarith
    have hchoose_real : (Nat.choose (k + 3) k : ℝ) =
        ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) / 6 := by
      have h := congrArg (Nat.cast (R := ℝ)) hchoose
      push_cast at h
      linarith
    rw [hchoose_real]
    have hne : (k : ℝ) + 1 ≠ 0 := by positivity
    push_cast
    rw [pow_succ]
    field_simp [hne]
    ring
  · have hlim0 := tendsto_pow_atTop_nhds_zero_of_lt_one h1p0 h1p1
    have hlim1 := tendsto_natCast_pow_mul_const_pow_nhds_zero 1 h1p0 h1p1
    have hlim2 := tendsto_natCast_pow_mul_const_pow_nhds_zero 2 h1p0 h1p1
    have hcomb : Tendsto (fun k : ℕ ↦
        (p * (2 + 2 * p + 2 * p ^ 2) / 6) * (1 - p) ^ k +
        (p * (2 * p + 3 * p ^ 2) / 6) * ((k : ℝ) ^ 1 * (1 - p) ^ k) +
        (p ^ 3 / 6) * ((k : ℝ) ^ 2 * (1 - p) ^ k)) atTop (𝓝 0) := by
      simpa using ((hlim0.const_mul (p * (2 + 2 * p + 2 * p ^ 2) / 6)).add
        (hlim1.const_mul (p * (2 * p + 3 * p ^ 2) / 6))).add (hlim2.const_mul (p ^ 3 / 6))
    refine hcomb.congr fun k ↦ ?_
    ring

/-- Explicit $s = 3$ negative-binomial stick-breaking frequency
$w_{j+1}(p) = p (1 - p)^j \frac{1 + (j + 1) p}{2}$. -/
noncomputable def nb3Weight (p : ℝ) (j : ℕ) : ℝ :=
  p * (1 - p) ^ j * (1 + ((j : ℝ) + 1) * p) / 2

/-- Definitional unfolding of `nb3Weight`. -/
lemma nb3Weight_def (p : ℝ) (j : ℕ) :
    nb3Weight p j = p * (1 - p) ^ j * (1 + ((j : ℝ) + 1) * p) / 2 := rfl

/-- Evaluation of `nb3Weight` at `j = 0` (paper index $w_1(p) = p(1+p)/2$). -/
@[simp, grind =] lemma nb3Weight_zero (p : ℝ) : nb3Weight p 0 = p * (1 + p) / 2 := by
  simp [nb3Weight_def]

/-- Nonnegativity of `nb3Weight p j` for $p \in [0, 1]$. -/
theorem nb3Weight_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (j : ℕ) :
    0 ≤ nb3Weight p j := by
  rw [nb3Weight_def]
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  positivity [hp.1]

/-- Strict positivity of `nb3Weight p j` for $p \in (0, 1)$. -/
theorem nb3Weight_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    0 < nb3Weight p j := by
  rw [nb3Weight_def]
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  positivity [hp.1]

/-- Equivalence between `nb3Weight p j` and `negBinomWeight 3 p j` for $p \in (0, 1)$. -/
theorem nb3Weight_eq_negBinomWeight_three {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (j : ℕ) :
    nb3Weight p j = negBinomWeight 3 p j :=
  (negBinomWeight_three hp j).symm

/-- Strict antitonicity of `nb3Weight p` for $p \in (0, 1)$. -/
theorem nb3Weight_strictAnti {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    StrictAnti (nb3Weight p) := by
  simpa only [funext (nb3Weight_eq_negBinomWeight_three hp)] using
    negBinomWeight_strictAnti (by decide : 1 ≤ 3) hp

/-- Antitonicity of `nb3Weight p` for $p \in (0, 1)$. -/
theorem nb3Weight_antitone {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Antitone (nb3Weight p) :=
  (nb3Weight_strictAnti hp).antitone

/-- Unit total probability sum `HasSum (nb3Weight p) 1` for $p \in (0, 1)$. -/
theorem hasSum_nb3Weight {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    HasSum (nb3Weight p) 1 :=
  (hasSum_negBinomWeight 3 hp).congr_fun fun j ↦ nb3Weight_eq_negBinomWeight_three hp j

/-- Limit `nb3Weight p j → 0` as `j → ∞` for $p \in (0, 1)$. -/
theorem tendsto_nb3Weight_atTop {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    Tendsto (nb3Weight p) atTop (𝓝 0) := by
  have heq : nb3Weight p = decreasingWeight (negBinomPmf 3 p) := funext fun j ↦ by
    rw [nb3Weight_eq_negBinomWeight_three hp, negBinomWeight_def]
  rw [heq]
  exact tendsto_decreasingWeight_atTop (hasSum_negBinomPmf 3 hp).summable
    (negBinomPmf_nonneg 3 (Ioo_subset_Icc_self hp))

/-! ### 3. Threshold $\tilde{x}$ and Inverse $m(x, p)$ via `Real.lambertWNeg` -/

/-- Threshold $\tilde{x} = \frac{-1 + \sqrt{1 + 8 x}}{2}$, the nonnegative solution to
$w_1(\tilde{x}) = \tilde{x} (1 + \tilde{x}) / 2 = x$. -/
noncomputable def nb3Threshold (x : ℝ) : ℝ :=
  (-1 + sqrt (1 + 8 * x)) / 2

/-- Definitional unfolding of `nb3Threshold`. -/
lemma nb3Threshold_def (x : ℝ) : nb3Threshold x = (-1 + sqrt (1 + 8 * x)) / 2 := rfl

/-- Evaluation of `nb3Threshold` at $0$. -/
@[simp, grind =] lemma nb3Threshold_zero : nb3Threshold 0 = 0 := by
  simp [nb3Threshold_def]

/-- Defining quadratic equation $\tilde{x}(1 + \tilde{x}) / 2 = x$ for $x \ge 0$. -/
theorem nb3Threshold_mul_eq {x : ℝ} (hx : 0 ≤ x) :
    nb3Threshold x * (1 + nb3Threshold x) / 2 = x := by
  rw [nb3Threshold_def]
  have hrad : 0 ≤ 1 + 8 * x := by linarith
  have hsq : sqrt (1 + 8 * x) ^ 2 = 1 + 8 * x := sq_sqrt hrad
  linarith [show ((-1 + sqrt (1 + 8 * x)) / 2) * (1 + (-1 + sqrt (1 + 8 * x)) / 2) / 2 =
    (sqrt (1 + 8 * x) ^ 2 - 1) / 8 by ring]

/-- Nonnegativity of `nb3Threshold x` for $x \ge 0$. -/
theorem nb3Threshold_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ nb3Threshold x := by
  rw [nb3Threshold_def]
  have hle : (1 : ℝ) ≤ sqrt (1 + 8 * x) := le_sqrt_of_sq_le (by linarith)
  linarith

/-- Strict positivity of `nb3Threshold x` for $x > 0$. -/
theorem nb3Threshold_pos {x : ℝ} (hx : 0 < x) : 0 < nb3Threshold x := by
  rw [nb3Threshold_def]
  have hlt : (1 : ℝ) < sqrt (1 + 8 * x) := by
    nth_rw 1 [← sqrt_one]
    exact sqrt_lt_sqrt zero_le_one (by linarith)
  linarith

/-- Strict upper bound `nb3Threshold x < 1` for $x < 1$. -/
theorem nb3Threshold_lt_one {x : ℝ} (hx : x < 1) : nb3Threshold x < 1 := by
  rw [nb3Threshold_def]
  have hlt : sqrt (1 + 8 * x) < 3 := by
    rw [sqrt_lt' (by norm_num)]
    linarith
  linarith

/-- Open-unit-interval membership `nb3Threshold x ∈ (0, 1)` for $x \in (0, 1)$. -/
theorem nb3Threshold_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    nb3Threshold x ∈ Ioo (0 : ℝ) 1 :=
  ⟨nb3Threshold_pos hx0, nb3Threshold_lt_one hx1⟩

/-- Order equivalence `nb3Threshold x ≤ p ↔ x ≤ p * (1 + p) / 2` for $p \ge 0$. -/
theorem nb3Threshold_le_iff {x p : ℝ} (hp : 0 ≤ p) :
    nb3Threshold x ≤ p ↔ x ≤ p * (1 + p) / 2 := by
  rw [nb3Threshold_def]
  have h2p : 0 ≤ 2 * p + 1 := by linarith
  have hdiv : (-1 + sqrt (1 + 8 * x)) / 2 ≤ p ↔ sqrt (1 + 8 * x) ≤ 2 * p + 1 := by
    constructor <;> intro h <;> linarith
  rw [hdiv, sqrt_le_left h2p]
  constructor <;> intro h <;> linarith [show (2 * p + 1) ^ 2 = 1 + 8 * (p * (1 + p) / 2) by ring]

/-- Strict order equivalence `nb3Threshold x < p ↔ x < p * (1 + p) / 2` for $p \ge 0$. -/
theorem nb3Threshold_lt_iff {x p : ℝ} (hp : 0 ≤ p) :
    nb3Threshold x < p ↔ x < p * (1 + p) / 2 := by
  rw [nb3Threshold_def]
  have h2p : 0 < 2 * p + 1 := by linarith
  have hdiv : (-1 + sqrt (1 + 8 * x)) / 2 < p ↔ sqrt (1 + 8 * x) < 2 * p + 1 := by
    constructor <;> intro h <;> linarith
  rw [hdiv, sqrt_lt' h2p]
  constructor <;> intro h <;> linarith [show (2 * p + 1) ^ 2 = 1 + 8 * (p * (1 + p) / 2) by ring]

/-- Dual order equivalence `p ≤ nb3Threshold x ↔ p * (1 + p) / 2 ≤ x` for $p \ge 0$. -/
theorem le_nb3Threshold_iff {x p : ℝ} (hp : 0 ≤ p) :
    p ≤ nb3Threshold x ↔ p * (1 + p) / 2 ≤ x :=
  le_iff_le_iff_lt_iff_lt.mpr (nb3Threshold_lt_iff hp)

/-- Strict dual order equivalence `p < nb3Threshold x ↔ p * (1 + p) / 2 < x` for $p \ge 0$. -/
theorem lt_nb3Threshold_iff {x p : ℝ} (hp : 0 ≤ p) :
    p < nb3Threshold x ↔ p * (1 + p) / 2 < x :=
  lt_iff_lt_of_le_iff_le (nb3Threshold_le_iff hp)

/-- Lower bound $x \le \tilde{x}$ for $x \in [0, 1]$. -/
theorem le_nb3Threshold {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x ≤ nb3Threshold x := by
  have hle1 : nb3Threshold x ≤ 1 := by
    rw [nb3Threshold_def]
    have hsq : sqrt (1 + 8 * x) ≤ 3 := by
      rw [sqrt_le_left (by norm_num)]
      linarith
    linarith
  have hmul : (1 + nb3Threshold x) / 2 ≤ 1 := by linarith
  have hnn : 0 ≤ nb3Threshold x := nb3Threshold_nonneg hx0
  calc
    x = nb3Threshold x * ((1 + nb3Threshold x) / 2) := by
      linarith [nb3Threshold_mul_eq hx0]
    _ ≤ nb3Threshold x * 1 := mul_le_mul_of_nonneg_left hmul hnn
    _ = nb3Threshold x := mul_one _

/-- Linear upper bound $\tilde{x} \le 2 x$ for $x \ge 0$. -/
theorem nb3Threshold_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) : nb3Threshold x ≤ 2 * x := by
  have hnn : 0 ≤ nb3Threshold x := nb3Threshold_nonneg hx0
  have hhalf : (1 / 2 : ℝ) ≤ (1 + nb3Threshold x) / 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hhalf hnn
  linarith [nb3Threshold_mul_eq hx0]

/-- Continuity of `nb3Threshold` on $\mathbb{R}$. -/
theorem continuous_nb3Threshold : Continuous nb3Threshold := by
  unfold nb3Threshold
  fun_prop

/-- Right limit $\lim_{x \to 0^+} \tilde{x} = 0$. -/
theorem tendsto_nb3Threshold_zero : Tendsto nb3Threshold (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simpa [nb3Threshold_zero] using
    (continuous_nb3Threshold.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

/-- Asymptotic equivalence $\tilde{x} \sim 2 x$ as $x \to 0^+$. -/
theorem isEquivalent_nb3Threshold :
    nb3Threshold ~[𝓝[>] (0 : ℝ)] (fun x : ℝ ↦ 2 * x) := by
  rw [isEquivalent_iff_tendsto_one]
  · have hlim : Tendsto (fun x : ℝ ↦ (1 + nb3Threshold x)⁻¹) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add tendsto_nb3Threshold_zero).inv₀
        (by norm_num)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hx_ne : x ≠ 0 := hx.ne'
    have hpos : 0 < 1 + nb3Threshold x := by linarith [nb3Threshold_pos hx]
    have hmul : nb3Threshold x * (1 + nb3Threshold x) = 2 * x := by
      linarith [nb3Threshold_mul_eq hx.le]
    change (1 + nb3Threshold x)⁻¹ = nb3Threshold x / (2 * x)
    field_simp [hx_ne, hpos.ne']
    linarith
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact by positivity

/-- Auxiliary Lambert $W$ argument (Eq. `\eqref{eq:z}`):
$z(x, p) = \frac{2 x \log(1 - p)}{p^2} \exp\!\left(\frac{1 + p}{p} \log(1 - p)\right)$. -/
noncomputable def nb3LambertArg (x p : ℝ) : ℝ :=
  (2 * x * log (1 - p) / p ^ 2) * exp ((1 + p) / p * log (1 - p))

/-- Definitional unfolding of `nb3LambertArg`. -/
lemma nb3LambertArg_def (x p : ℝ) :
    nb3LambertArg x p = (2 * x * log (1 - p) / p ^ 2) * exp ((1 + p) / p * log (1 - p)) := rfl

/-- Closed-form inverse $m(x, p)$ of $w_{m+1}(p) = x$ via the lower Lambert $W$ branch
(Eq. `\eqref{eq:T(x)_2}`):
$m(x, p) = \frac{p W_{-1}(z(x, p)) - \log(1 - p)}{p \log(1 - p)} - 1$. -/
noncomputable def nb3Inv (x p : ℝ) : ℝ :=
  (p * lambertWNeg (nb3LambertArg x p) - log (1 - p)) / (p * log (1 - p)) - 1

/-- Definitional unfolding of `nb3Inv`. -/
lemma nb3Inv_def (x p : ℝ) :
    nb3Inv x p =
      (p * lambertWNeg (nb3LambertArg x p) - log (1 - p)) / (p * log (1 - p)) - 1 := rfl

/-- Branch inequality $\frac{1 + p}{p} \log(1 - p) < -1$ for $p \in (0, 1)$. -/
theorem one_add_div_mul_log_one_sub_lt_neg_one {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (1 + p) / p * log (1 - p) < -1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  have hne : 1 - p ≠ 1 := by linarith [hp.1]
  have hlog : log (1 - p) < -p := by linarith [log_lt_sub_one_of_pos h1p hne]
  have hcoeff : 0 < (1 + p) / p := div_pos (by linarith [hp.1]) hp.1
  have hmul : (1 + p) / p * log (1 - p) < (1 + p) / p * (-p) :=
    mul_lt_mul_of_pos_left hlog hcoeff
  have hsimp : (1 + p) / p * (-p) = -1 - p := by
    field_simp [hp.1.ne']
    ring
  linarith [hp.1]

/-- Strict branch-point lower bound:
$-e^{-1} < \left(\frac{1 + p}{p} \log(1 - p)\right)
\exp\!\left(\frac{1 + p}{p} \log(1 - p)\right)$ for $p \in (0, 1)$. -/
theorem neg_exp_neg_one_lt_mul_exp_log_one_sub {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    -exp (-1) <
      ((1 + p) / p * log (1 - p)) * exp ((1 + p) / p * log (1 - p)) := by
  set w : ℝ := (1 + p) / p * log (1 - p)
  have hw : w < -1 := one_add_div_mul_log_one_sub_lt_neg_one hp
  have ht_ne : -1 - w ≠ 0 := by linarith
  have hexp_lt : -w < exp (-1 - w) := by
    linarith [add_one_lt_exp ht_ne]
  have hexp_mul : (-w) * exp w < exp (-1) := by
    calc
      (-w) * exp w < exp (-1 - w) * exp w :=
        mul_lt_mul_of_pos_right hexp_lt (exp_pos w)
      _ = exp (-1) := by
        rw [← exp_add]
        simp
  linarith

/-- Lower bound comparing `nb3LambertArg x p` against the threshold value at $x = p(1+p)/2$. -/
theorem mul_exp_log_one_sub_le_nb3LambertArg {x p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) :
    ((1 + p) / p * log (1 - p)) * exp ((1 + p) / p * log (1 - p)) ≤
      nb3LambertArg x p := by
  rw [nb3LambertArg_def]
  have hlog_neg : log (1 - p) < 0 := log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1)
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hcoeff_neg : 2 * log (1 - p) / p ^ 2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hlog_neg) (sq_pos_of_pos hp.1)
  have hexp_pos : 0 < exp ((1 + p) / p * log (1 - p)) := exp_pos _
  have hmul : p * (1 + p) / 2 * (2 * log (1 - p) / p ^ 2) ≤ x * (2 * log (1 - p) / p ^ 2) :=
    mul_le_mul_of_nonpos_right hle hcoeff_neg.le
  have hlhs : p * (1 + p) / 2 * (2 * log (1 - p) / p ^ 2) = (1 + p) / p * log (1 - p) := by
    field_simp [hp_ne]
  have hrhs : x * (2 * log (1 - p) / p ^ 2) = 2 * x * log (1 - p) / p ^ 2 := by ring
  rw [hlhs, hrhs] at hmul
  exact mul_le_mul_of_nonneg_right hmul hexp_pos.le

/-- Strict negativity `nb3LambertArg x p < 0` for $x > 0$ and $p \in (0, 1)$. -/
theorem nb3LambertArg_neg {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1) :
    nb3LambertArg x p < 0 := by
  rw [nb3LambertArg_def]
  have hlog_neg : log (1 - p) < 0 := log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1)
  have hnum : 2 * x * log (1 - p) < 0 := mul_neg_of_pos_of_neg (mul_pos two_pos hx0) hlog_neg
  exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hnum (sq_pos_of_pos hp.1)) (exp_pos _)

/-- Open branch domain membership `nb3LambertArg x p ∈ (-e^{-1}, 0)` for $p \in (0, 1)$,
$x > 0$, and $x \le p(1 + p)/2$. -/
theorem nb3LambertArg_mem_Ioo {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) :
    nb3LambertArg x p ∈ Ioo (-exp (-1)) 0 :=
  ⟨(neg_exp_neg_one_lt_mul_exp_log_one_sub hp).trans_le
      (mul_exp_log_one_sub_le_nb3LambertArg hp hle),
    nb3LambertArg_neg hx0 hp⟩

/-- Nonnegativity `0 ≤ nb3Inv x p` for $p \in (0, 1)$, $x > 0$, and $x \le p(1 + p)/2$. -/
theorem nb3Inv_nonneg {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) :
    0 ≤ nb3Inv x p := by
  rw [nb3Inv_def]
  set w : ℝ := (1 + p) / p * log (1 - p)
  have hw_le : w ≤ -1 := (one_add_div_mul_log_one_sub_lt_neg_one hp).le
  have hz_mem : nb3LambertArg x p ∈ Ico (-exp (-1)) 0 :=
    Ioo_subset_Ico_self (nb3LambertArg_mem_Ioo hx0 hp hle)
  have hW_le : lambertWNeg (nb3LambertArg x p) ≤ w :=
    (lambertWNeg_le_iff hz_mem hw_le).mpr (mul_exp_log_one_sub_le_nb3LambertArg hp hle)
  have hlog_neg : log (1 - p) < 0 := log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp.1)
  have hp_log_neg : p * log (1 - p) < 0 := mul_neg_of_pos_of_neg hp.1 hlog_neg
  have hmul : p * lambertWNeg (nb3LambertArg x p) ≤ p * w :=
    mul_le_mul_of_nonneg_left hW_le hp.1.le
  have hpw : p * w = (1 + p) * log (1 - p) := by
    dsimp [w]
    field_simp [hp.1.ne']
  have hnum : p * lambertWNeg (nb3LambertArg x p) - log (1 - p) ≤ p * log (1 - p) := by
    linarith [hpw]
  have hdiv : 1 ≤ (p * lambertWNeg (nb3LambertArg x p) - log (1 - p)) / (p * log (1 - p)) :=
    (one_le_div_of_neg hp_log_neg).mpr hnum
  linarith

/-- Defining equation Eq. `\eqref{eq:m(x,p)}`:
$p (1 - p)^{m(x,p)} \frac{1}{2}(1 + p + p \, m(x,p)) = x$. -/
theorem nb3Inv_eq_spec {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) :
    p * (1 - p) ^ nb3Inv x p * (1 + p + p * nb3Inv x p) / 2 = x := by
  have hz_mem : nb3LambertArg x p ∈ Ico (-exp (-1)) 0 :=
    Ioo_subset_Ico_self (nb3LambertArg_mem_Ioo hx0 hp hle)
  set W : ℝ := lambertWNeg (nb3LambertArg x p)
  have hW_eq : W * exp W = nb3LambertArg x p := lambertWNeg_mul_exp hz_mem
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog_neg : log (1 - p) < 0 := log_neg h1p_pos (sub_lt_self 1 hp.1)
  have hlog_ne : log (1 - p) ≠ 0 := hlog_neg.ne
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hm_lin : 1 + p + p * nb3Inv x p = p * W / log (1 - p) := by
    rw [nb3Inv_def]
    change 1 + p + p * ((p * W - log (1 - p)) / (p * log (1 - p)) - 1) = p * W / log (1 - p)
    field_simp [hp_ne, hlog_ne]
    ring
  have hpow_arg : log (1 - p) * nb3Inv x p = W - (1 + p) / p * log (1 - p) := by
    rw [nb3Inv_def]
    change log (1 - p) * ((p * W - log (1 - p)) / (p * log (1 - p)) - 1) =
      W - (1 + p) / p * log (1 - p)
    field_simp [hp_ne, hlog_ne]
    ring
  rw [rpow_def_of_pos h1p_pos, hpow_arg, exp_sub, hm_lin]
  calc
    p * (exp W / exp ((1 + p) / p * log (1 - p))) * (p * W / log (1 - p)) / 2
      = (p ^ 2 / (2 * log (1 - p))) * (W * exp W) / exp ((1 + p) / p * log (1 - p)) := by ring
    _ = (p ^ 2 / (2 * log (1 - p))) * nb3LambertArg x p /
          exp ((1 + p) / p * log (1 - p)) := by rw [hW_eq]
    _ = x := by
      rw [nb3LambertArg_def]
      field_simp [hp_ne, hlog_ne, (exp_pos _).ne']

/-- Uniqueness of the nonnegative solution $m \ge 0$ to Eq. `\eqref{eq:m(x,p)}`. -/
theorem nb3Inv_unique {x p m : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (hm : 0 ≤ m)
    (heq : p * (1 - p) ^ m * (1 + p + p * m) / 2 = x) :
    m = nb3Inv x p := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog_neg : log (1 - p) < 0 := log_neg h1p_pos (sub_lt_self 1 hp.1)
  have hlog_ne : log (1 - p) ≠ 0 := hlog_neg.ne
  have hp_ne : p ≠ 0 := hp.1.ne'
  set w : ℝ := log (1 - p) / p * (1 + p + p * m)
  have hw_le : w ≤ -1 := by
    have hw_bound : w ≤ (1 + p) / p * log (1 - p) := by
      have hfactor : 1 + p ≤ 1 + p + p * m := by linarith [mul_nonneg hp.1.le hm]
      have hcoeff : log (1 - p) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_neg.le hp.1.le
      calc
        w = (1 + p + p * m) * (log (1 - p) / p) := by dsimp [w]; ring
        _ ≤ (1 + p) * (log (1 - p) / p) := mul_le_mul_of_nonpos_right hfactor hcoeff
        _ = (1 + p) / p * log (1 - p) := by ring
    exact hw_bound.trans (one_add_div_mul_log_one_sub_lt_neg_one hp).le
  have hw_exp : w * exp w = nb3LambertArg x p := by
    have hw_split : w = log (1 - p) * m + (1 + p) / p * log (1 - p) := by
      dsimp [w]
      field_simp [hp_ne]
      ring
    rw [hw_split, exp_add, ← rpow_def_of_pos h1p_pos]
    rw [← heq, nb3LambertArg_def]
    field_simp [hp_ne, hlog_ne]
    ring
  have hW : lambertWNeg (nb3LambertArg x p) = w := by
    rw [← hw_exp]
    exact lambertWNeg_mul_exp_self hw_le
  rw [nb3Inv_def, hW]
  dsimp [w]
  field_simp [hp_ne, hlog_ne]
  ring

/-- Order equivalence characterizing `nb3Inv x p`: for $m \ge 0$, $p \in (0, 1)$, $x > 0$,
and $x \le p(1 + p)/2$, $m \le m(x, p)$ iff $x \le p(1 - p)^m(1 + p + p m)/2$. -/
theorem le_nb3Inv_iff {x p m : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) (hm : 0 ≤ m) :
    m ≤ nb3Inv x p ↔ x ≤ p * (1 - p) ^ m * (1 + p + p * m) / 2 := by
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog_neg : log (1 - p) < 0 := log_neg h1p_pos (sub_lt_self 1 hp.1)
  have hlog_ne : log (1 - p) ≠ 0 := hlog_neg.ne
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hp_log_neg : p * log (1 - p) < 0 := mul_neg_of_pos_of_neg hp.1 hlog_neg
  set w : ℝ := log (1 - p) / p * (1 + p + p * m)
  have hw_le : w ≤ -1 := by
    have hfactor : 1 + p ≤ 1 + p + p * m := by linarith [mul_nonneg hp.1.le hm]
    have hcoeff : log (1 - p) / p ≤ 0 := div_nonpos_of_nonpos_of_nonneg hlog_neg.le hp.1.le
    calc
      w = (1 + p + p * m) * (log (1 - p) / p) := by dsimp [w]; ring
      _ ≤ (1 + p) * (log (1 - p) / p) := mul_le_mul_of_nonpos_right hfactor hcoeff
      _ ≤ -1 := by
        have hlt := one_add_div_mul_log_one_sub_lt_neg_one hp
        linarith [show (1 + p) * (log (1 - p) / p) = (1 + p) / p * log (1 - p) by ring]
  have hm_rew : m = (p * w - log (1 - p)) / (p * log (1 - p)) - 1 := by
    dsimp [w]
    field_simp [hp_ne, hlog_ne]
    ring
  have hdiv_iff : m ≤ nb3Inv x p ↔ lambertWNeg (nb3LambertArg x p) ≤ w := by
    rw [nb3Inv_def]
    nth_rw 1 [hm_rew]
    constructor
    · intro h
      have h1 : (p * w - log (1 - p)) / (p * log (1 - p)) ≤
          (p * lambertWNeg (nb3LambertArg x p) - log (1 - p)) / (p * log (1 - p)) := by linarith
      have h2 := (div_le_div_right_of_neg hp_log_neg).mp h1
      have h3 : p * lambertWNeg (nb3LambertArg x p) ≤ p * w := by linarith
      exact le_of_mul_le_mul_left h3 hp.1
    · intro h
      have h1 : p * lambertWNeg (nb3LambertArg x p) - log (1 - p) ≤ p * w - log (1 - p) := by
        linarith [mul_le_mul_of_nonneg_left h hp.1.le]
      have h2 := (div_le_div_right_of_neg hp_log_neg).mpr h1
      linarith
  have hz_mem : nb3LambertArg x p ∈ Ico (-exp (-1)) 0 :=
    Ioo_subset_Ico_self (nb3LambertArg_mem_Ioo hx0 hp hle)
  rw [hdiv_iff, lambertWNeg_le_iff hz_mem hw_le]
  have hw_exp : w * exp w = nb3LambertArg (p * (1 - p) ^ m * (1 + p + p * m) / 2) p := by
    have hw_split : w = log (1 - p) * m + (1 + p) / p * log (1 - p) := by
      dsimp [w]
      field_simp [hp_ne]
      ring
    rw [hw_split, exp_add, ← rpow_def_of_pos h1p_pos]
    rw [nb3LambertArg_def]
    field_simp [hp_ne, hlog_ne]
    ring
  rw [hw_exp, nb3LambertArg_def, nb3LambertArg_def]
  have hfac_neg : (2 * log (1 - p) / p ^ 2) * exp ((1 + p) / p * log (1 - p)) < 0 :=
    mul_neg_of_neg_of_pos
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hlog_neg) (sq_pos_of_pos hp.1))
      (exp_pos _)
  have hrew : ∀ t : ℝ, (2 * t * log (1 - p) / p ^ 2) * exp ((1 + p) / p * log (1 - p)) =
      t * ((2 * log (1 - p) / p ^ 2) * exp ((1 + p) / p * log (1 - p))) := fun t ↦ by ring
  rw [hrew, hrew]
  exact mul_le_mul_right_of_neg hfac_neg

/-- Fixed-point logarithmic equation for `nb3Inv`:
$m(x, p) = \frac{\log(x/p)}{\log(1-p)} - \frac{\log((1 + p + p\,m(x,p))/2)}{\log(1-p)}$. -/
theorem nb3Inv_fixed_point {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) :
    nb3Inv x p = log (x / p) / log (1 - p) -
      log ((1 + p + p * nb3Inv x p) / 2) / log (1 - p) := by
  have hspec := nb3Inv_eq_spec hx0 hp hle
  have hm_nn := nb3Inv_nonneg hx0 hp hle
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hlog_ne : log (1 - p) ≠ 0 := (log_neg h1p_pos (sub_lt_self 1 hp.1)).ne
  have hp_ne : p ≠ 0 := hp.1.ne'
  have hpow_pos : 0 < (1 - p) ^ nb3Inv x p := rpow_pos_of_pos h1p_pos _
  have hpoly_pos : 0 < (1 + p + p * nb3Inv x p) / 2 := by
    have : 0 < 1 + p + p * nb3Inv x p := by linarith [hp.1, mul_nonneg hp.1.le hm_nn]
    linarith
  have hdiv_eq : (1 - p) ^ nb3Inv x p * ((1 + p + p * nb3Inv x p) / 2) = x / p := by
    have : p * ((1 - p) ^ nb3Inv x p * ((1 + p + p * nb3Inv x p) / 2)) = x := by
      linarith [hspec]
    field_simp [hp_ne]
    linarith
  have hlog_eq := congrArg Real.log hdiv_eq
  rw [log_mul hpow_pos.ne' hpoly_pos.ne', log_rpow h1p_pos] at hlog_eq
  have hsol : nb3Inv x p * log (1 - p) =
      log (x / p) - log ((1 + p + p * nb3Inv x p) / 2) := by linarith
  calc
    nb3Inv x p = (nb3Inv x p * log (1 - p)) / log (1 - p) := by field_simp [hlog_ne]
    _ = (log (x / p) - log ((1 + p + p * nb3Inv x p) / 2)) / log (1 - p) := by rw [hsol]
    _ = log (x / p) / log (1 - p) -
          log ((1 + p + p * nb3Inv x p) / 2) / log (1 - p) := sub_div _ _ _

/-- Tail cardinality formula (lines 748–749): when $x > 0$, $p \in (0, 1)$, and
$x \le p(1 + p)/2$, `Nat.card {j : ℕ | x ≤ nb3Weight p j} = ⌊nb3Inv x p + 1⌋₊`. -/
theorem card_nb3Weight_ge_eq_floor {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) :
    Nat.card {j : ℕ | x ≤ nb3Weight p j} = ⌊nb3Inv x p + 1⌋₊ := by
  have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx0 hp hle
  have hset : {j : ℕ | x ≤ nb3Weight p j} = (Finset.range (⌊nb3Inv x p⌋₊ + 1) : Set ℕ) := by
    ext j
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_range, Nat.lt_succ_iff,
      Nat.le_floor_iff hm_nn]
    rw [le_nb3Inv_iff hx0 hp hle (Nat.cast_nonneg j), nb3Weight_def, rpow_natCast]
    have hpoly : 1 + p + p * (j : ℝ) = 1 + ((j : ℝ) + 1) * p := by ring
    rw [hpoly]
  rw [hset, Nat.card_eq_card_toFinset]
  simp [← Nat.floor_add_one hm_nn]

/-- Two-sided counting-tail sandwich:
$m(x, p) \le \overrightarrow{\nu}(x, p) \le m(x, p) + 1$ when $x \le w_1(p)$. -/
theorem nb3Inv_le_card_and_card_le {x p : ℝ} (hx0 : 0 < x) (hp : p ∈ Ioo (0 : ℝ) 1)
    (hle : x ≤ p * (1 + p) / 2) :
    nb3Inv x p ≤ (Nat.card {j : ℕ | x ≤ nb3Weight p j} : ℝ) ∧
      (Nat.card {j : ℕ | x ≤ nb3Weight p j} : ℝ) ≤ nb3Inv x p + 1 := by
  rw [card_nb3Weight_ge_eq_floor hx0 hp hle]
  have hm_nn : 0 ≤ nb3Inv x p := nb3Inv_nonneg hx0 hp hle
  refine ⟨?_, Nat.floor_le (by linarith)⟩
  rw [Nat.floor_add_one hm_nn, Nat.cast_add, Nat.cast_one]
  exact (Nat.lt_floor_add_one (nb3Inv x p)).le

/-- Empty tail set above the threshold: `{j : ℕ | x ≤ nb3Weight p j} = ∅` when
$p(1 + p)/2 < x$ and $p \in (0, 1)$. -/
theorem nb3Weight_ge_eq_empty {x p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hlt : p * (1 + p) / 2 < x) :
    {j : ℕ | x ≤ nb3Weight p j} = ∅ := by
  ext j
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
  have hanti : nb3Weight p j ≤ nb3Weight p 0 := nb3Weight_antitone hp (Nat.zero_le j)
  rw [nb3Weight_zero] at hanti
  exact hanti.trans_lt hlt

/-- Continuity of `p ↦ nb3Inv x p` on `[nb3Threshold x, 1)` for $x \in (0, 1)$. -/
theorem continuousOn_nb3Inv {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (nb3Inv x) (Ico (nb3Threshold x) 1) := by
  intro p hp
  have hp_pos : 0 < p := (nb3Threshold_pos hx.1).trans_le hp.1
  have hp_Ioo : p ∈ Ioo (0 : ℝ) 1 := ⟨hp_pos, hp.2⟩
  have hle : x ≤ p * (1 + p) / 2 := (nb3Threshold_le_iff hp_pos.le).mp hp.1
  have hz_mem : nb3LambertArg x p ∈ Ioo (-exp (-1)) 0 := nb3LambertArg_mem_Ioo hx.1 hp_Ioo hle
  have h1p_ne : 1 - p ≠ 0 := (sub_pos.mpr hp.2).ne'
  have hp_ne : p ≠ 0 := hp_pos.ne'
  have hp2_ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
  have hlog_ne : log (1 - p) ≠ 0 := (log_neg (sub_pos.mpr hp.2) (sub_lt_self 1 hp_pos)).ne
  have harg_cont : ContinuousAt (nb3LambertArg x) p := by
    unfold nb3LambertArg
    fun_prop (disch := assumption)
  have hW_cont : ContinuousAt (fun q ↦ lambertWNeg (nb3LambertArg x q)) p :=
    (continuousAt_lambertWNeg hz_mem).comp harg_cont
  have hinv_cont : ContinuousAt (nb3Inv x) p := by
    unfold nb3Inv
    have hden : p * log (1 - p) ≠ 0 := mul_ne_zero hp_ne hlog_ne
    fun_prop (disch := assumption)
  exact hinv_cont.continuousWithinAt

private lemma measurable_lambertWNeg : Measurable lambertWNeg := by
  let f : ℝ → ℝ := fun w ↦ w * exp w
  let s : Set ℝ := Ico (-exp (-1)) 0
  let c : ℝ := Classical.choice (inferInstance : Nonempty ℝ)
  have hpiece : lambertWNeg = s.piecewise lambertWNeg (fun _ ↦ c) := by
    ext y
    by_cases hy : y ∈ s
    · simp [Set.piecewise_eq_of_mem _ _ _ hy]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hy, lambertWNeg_def]
      have hnex : ¬ ∃ w ∈ Iic (-1 : ℝ), f w = y := by
        rintro ⟨w, hw, rfl⟩
        apply hy
        refine ⟨?_, mul_neg_of_neg_of_pos (by linarith [mem_Iic.mp hw]) (exp_pos w)⟩
        have ht : 1 + (-1 - w) ≤ exp (-1 - w) := by linarith [add_one_le_exp (-1 - w)]
        have hmul : (-w) * exp w ≤ exp (-1) := by
          calc
            (-w) * exp w ≤ exp (-1 - w) * exp w :=
              mul_le_mul_of_nonneg_right (by linarith) (exp_pos w).le
            _ = exp (-1) := by
              rw [← exp_add]
              simp
        simpa [f] using neg_le_neg hmul
      exact Function.invFunOn_neg hnex
  rw [hpiece]
  exact ContinuousOn.measurable_piecewise continuousOn_lambertWNeg continuous_const.continuousOn
    measurableSet_Ico

/-- Global measurability of `p ↦ nb3Inv x p` for any $x \in \mathbb{R}$. -/
theorem measurable_nb3Inv (x : ℝ) : Measurable (nb3Inv x) := by
  unfold nb3Inv nb3LambertArg
  have h1m : Measurable fun p : ℝ ↦ 1 - p := measurable_const.sub measurable_id
  have hlog : Measurable fun p : ℝ ↦ log (1 - p) := measurable_log.comp h1m
  have hexp : Measurable fun p : ℝ ↦ exp ((1 + p) / p * log (1 - p)) :=
    measurable_exp.comp (((measurable_const.add measurable_id).div measurable_id).mul hlog)
  have harg : Measurable fun p : ℝ ↦
      (2 * x * log (1 - p) / p ^ 2) * exp ((1 + p) / p * log (1 - p)) :=
    (((measurable_const.mul hlog).div (measurable_id.pow_const 2)).mul hexp)
  have hW : Measurable fun p : ℝ ↦
      lambertWNeg ((2 * x * log (1 - p) / p ^ 2) * exp ((1 + p) / p * log (1 - p))) :=
    measurable_lambertWNeg.comp harg
  exact (((measurable_id.mul hW).sub hlog).div (measurable_id.mul hlog)).sub measurable_const

/-! ### 4. Asymptotic Expansion of `nb3Inv x p` as `x → 0⁺` -/

private lemma isBigO_log_shift_div_neg_shift (c : ℝ) :
    (fun t : ℝ ↦ log (t - c) / (-(t - c))) =O[atTop] (fun t : ℝ ↦ log t / t) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨4, ?_⟩
  filter_upwards [eventually_ge_atTop (max 2 (2 * |c| + 2))] with t ht
  have ht2 : 2 ≤ t := (le_max_left _ _).trans ht
  have htc : 2 * |c| + 2 ≤ t := (le_max_right _ _).trans ht
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < log t := log_pos (by linarith)
  have hlow : t / 2 + 1 ≤ t - c := by linarith [abs_le.mp (le_refl (|c|))]
  have htc_gt1 : 1 < t - c := by linarith
  have htc_pos : 0 < t - c := by linarith
  have hup : t - c ≤ t ^ 2 := by
    have h1 : t - c ≤ 2 * t := by linarith [abs_le.mp (le_refl (|c|))]
    have h2 : 2 * t ≤ t ^ 2 := by nlinarith
    exact h1.trans h2
  have hlog_nn : 0 ≤ log (t - c) := (log_pos htc_gt1).le
  have hlog_le : log (t - c) ≤ 2 * log t := by
    calc
      log (t - c) ≤ log (t ^ 2) := log_le_log htc_pos hup
      _ = 2 * log t := by rw [log_pow]; norm_num
  have hinv_le : 1 / (t - c) ≤ 2 / t := by
    have hhalf : t / 2 ≤ t - c := by linarith
    calc
      1 / (t - c) ≤ 1 / (t / 2) := one_div_le_one_div_of_le (by positivity) hhalf
      _ = 2 / t := by ring
  have hquot_le : log (t - c) / (t - c) ≤ 4 * (log t / t) := by
    calc
      log (t - c) / (t - c) = log (t - c) * (1 / (t - c)) := div_eq_mul_one_div _ _
      _ ≤ (2 * log t) * (2 / t) := mul_le_mul hlog_le hinv_le (by positivity) (by positivity)
      _ = 4 * (log t / t) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_nonneg hlog_nn,
    abs_neg, abs_of_pos htc_pos, abs_of_nonneg (div_nonneg hlogt_pos.le ht_pos.le)]
  exact hquot_le

/-- Pointwise asymptotic expansion of `nb3Inv x p` as $x \to 0^+$ for fixed $p \in (0, 1)$
(Eq. `\eqref{lemma:m(x,p)}`):
$m(x, p) - \left(\frac{\log(x/p)}{\log(1-p)} - \frac{1}{\log(1-p)}
\log\!\left(\frac{1}{2}\left(1 + p + p \frac{\log(x/p)}{\log(1-p)} +
\frac{p}{\log(1-p)} \log\frac{-2 \log(1-p)}{p}\right)\right)\right) =
\frac{1}{\log(1-p)} O\!\left(\frac{\log \log(1/x)}{\log(1/x)}\right)$. -/
theorem isBigO_nb3Inv_sub {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (fun x : ℝ ↦ nb3Inv x p - (log (x / p) / log (1 - p) -
      (1 / log (1 - p)) * log ((1 / 2) * (1 + p + p * (log (x / p) / log (1 - p)) +
        (p / log (1 - p)) * log (-2 * log (1 - p) / p))))) =O[𝓝[>] (0 : ℝ)]
      (fun x ↦ (1 / log (1 - p)) * (log (log (1 / x)) / log (1 / x))) := by
  set L : ℝ := log (1 - p)
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp.2
  have hL_neg : L < 0 := log_neg h1p_pos (sub_lt_self 1 hp.1)
  have hL_ne : L ≠ 0 := hL_neg.ne
  have hp_ne : p ≠ 0 := hp.1.ne'
  set A : ℝ := (-2 * L / p ^ 2) * exp ((1 + p) / p * L)
  have hA_pos : 0 < A := by
    have h1 : 0 < -2 * L / p ^ 2 := div_pos (by linarith) (sq_pos_of_pos hp.1)
    exact mul_pos h1 (exp_pos _)
  have hz_eq : ∀ x : ℝ, nb3LambertArg x p = -(A * x) := fun x ↦ by
    rw [nb3LambertArg_def]
    dsimp [A, L]
    ring
  have hz_tendsto : Tendsto (fun x : ℝ ↦ nb3LambertArg x p) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
    have hpos : Tendsto (fun x : ℝ ↦ A * x) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous fun x : ℝ ↦ A * x := continuous_const.mul continuous_id
        simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
        exact mul_pos hA_pos hx
    have hneg_zero : Tendsto (fun t : ℝ ↦ -t) (𝓝[>] (0 : ℝ)) (𝓝[<] (0 : ℝ)) := by
      simpa only [neg_zero] using (tendsto_neg_nhdsGT (a := (0 : ℝ)))
    exact (hneg_zero.comp hpos).congr fun x ↦ (hz_eq x).symm
  have hW_bigO := (isBigO_lambertWNeg_sub_log_add_log_log.comp_tendsto hz_tendsto).const_mul_left
    (1 / L)
  have hthresh_pos : 0 < p * (1 + p) / 2 := by positivity [hp.1]
  have hid :
      (fun x : ℝ ↦ nb3Inv x p - (log (x / p) / L - (1 / L) * log ((1 / 2) * (1 + p +
        p * (log (x / p) / L) + (p / L) * log (-2 * L / p)))))
      =ᶠ[𝓝[>] (0 : ℝ)]
      (fun x : ℝ ↦ (1 / L) * (lambertWNeg (nb3LambertArg x p) -
        (log (-nb3LambertArg x p) - log (-log (-nb3LambertArg x p))))) := by
    filter_upwards [Ioo_mem_nhdsGT hthresh_pos] with x hx
    have hneg_z_pos : 0 < -nb3LambertArg x p := neg_pos.mpr (nb3LambertArg_neg hx.1 hp)
    have hneg_z_eq : -nb3LambertArg x p = (x / p) * (-2 * L / p) * exp ((1 + p) / p * L) := by
      rw [hz_eq x, neg_neg]
      dsimp [A, L]
      field_simp [hp_ne]
    have h2Lp_pos : 0 < -2 * L / p := div_pos (by linarith) hp.1
    have hlog_z : log (-nb3LambertArg x p) =
        log (x / p) + log (-2 * L / p) + (1 + p) / p * L := by
      rw [hneg_z_eq, log_mul (mul_pos (div_pos hx.1 hp.1) h2Lp_pos).ne' (exp_pos _).ne',
        log_mul (div_pos hx.1 hp.1).ne' h2Lp_pos.ne', log_exp]
    have hL_neg_z_pos : 0 < -log (-nb3LambertArg x p) := by
      have hz_mem := nb3LambertArg_mem_Ioo hx.1 hp hx.2.le
      have hlt : -nb3LambertArg x p < exp (-1) := by linarith [hz_mem.1]
      have hlog_lt : log (-nb3LambertArg x p) < -1 := by
        simpa [log_exp] using log_lt_log hneg_z_pos hlt
      linarith
    have hlog_div : log (-2 * L / p) - log (-log (-nb3LambertArg x p)) =
        -log ((-log (-nb3LambertArg x p)) / (-2 * L / p)) := by
      rw [log_div hL_neg_z_pos.ne' h2Lp_pos.ne']
      ring
    have hinner_eq : (-log (-nb3LambertArg x p)) / (-2 * L / p) =
        (1 / 2) * (1 + p + p * (log (x / p) / L) + (p / L) * log (-2 * L / p)) := by
      rw [hlog_z]
      field_simp [hp_ne, hL_ne]
      ring
    rw [nb3Inv_def]
    have h1 : (p * lambertWNeg (nb3LambertArg x p) - L) / (p * L) - 1 =
        (1 / L) * lambertWNeg (nb3LambertArg x p) - (1 + p) / p := by
      field_simp [hp_ne, hL_ne]
      ring
    have h2 : log (x / p) / L - (1 / L) * log ((1 / 2) * (1 + p + p * (log (x / p) / L) +
        (p / L) * log (-2 * L / p))) =
        (1 / L) * (log (-nb3LambertArg x p) - log (-log (-nb3LambertArg x p))) - (1 + p) / p := by
      rw [← hinner_eq]
      have hsub : log (x / p) / L - (1 / L) * log (-log (-nb3LambertArg x p) / (-2 * L / p)) =
          log (x / p) / L + (1 / L) * (log (-2 * L / p) - log (-log (-nb3LambertArg x p))) := by
        rw [hlog_div]
        ring
      rw [hsub, hlog_z]
      field_simp [hp_ne, hL_ne]
      ring
    change (p * lambertWNeg (nb3LambertArg x p) - L) / (p * L) - 1 -
      (log (x / p) / L - (1 / L) * log ((1 / 2) * (1 + p + p * (log (x / p) / L) +
        (p / L) * log (-2 * L / p)))) =
      (1 / L) * (lambertWNeg (nb3LambertArg x p) -
        (log (-nb3LambertArg x p) - log (-log (-nb3LambertArg x p))))
    rw [h1, h2]
    ring
  have ht_tendsto : Tendsto (fun x : ℝ ↦ log (1 / x)) (𝓝[>] (0 : ℝ)) atTop := by
    simp_rw [one_div]
    exact tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hrem_bigO :
      (fun x : ℝ ↦ log (-log (-nb3LambertArg x p)) / log (-nb3LambertArg x p)) =O[𝓝[>] (0 : ℝ)]
        (fun x : ℝ ↦ log (log (1 / x)) / log (1 / x)) := by
    have hcomp := (isBigO_log_shift_div_neg_shift (log A)).comp_tendsto ht_tendsto
    refine hcomp.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    have hlog_eq : log (-nb3LambertArg x p) = -(log (1 / x) - log A) := by
      rw [hz_eq x, neg_neg, log_mul hA_pos.ne' hx.ne', one_div, log_inv]
      ring
    dsimp only [Function.comp_def]
    rw [hlog_eq, neg_neg]
  have h1L_ne : 1 / L ≠ 0 := one_div_ne_zero hL_ne
  exact (hW_bigO.congr' hid.symm (Eventually.of_forall fun _ ↦ rfl)).trans
    (hrem_bigO.const_mul_right h1L_ne)

end Papers.arxiv_2101_07607
