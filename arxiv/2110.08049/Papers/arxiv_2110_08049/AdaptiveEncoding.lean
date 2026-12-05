module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mohamed Sana and Emilio Calvanese Strinati, "Learning Semantics: An Opportunity for Effective 6G
Communications", arXiv:2110.08049 (v1), https://arxiv.org/abs/2110.08049. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2110_08049.SemanticChannel
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Data.Multiset.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# BLEU Evaluation Metric and Character-Length Adaptive Symbol Allocation

Formalization of the evaluation metrics, character-length adaptive symbol allocation scheme, and
cross-language semantic ambiguity lower bounds from Section III.B and Section IV of Mohamed Sana and
Emilio Calvanese Strinati, *"Learning Semantics: An Opportunity for Effective 6G Communications"*
(`arXiv:2110.08049v1`).

## Main declarations (in `namespace Papers.arxiv_2110_08049`)

- **BLEU-$K$ evaluation metric and semantic distortion**:
  - `ngrams`, `card_ngrams`, `ngrams_eq_zero_of_lt`, `length_eq_of_mem_ngrams`,
    `isInfix_of_mem_ngrams`.
  - `clippedNGramCount`, `clippedNGramCount_le_card`, `clippedNGramCount_self`.
  - `modifiedPrecision`, `modifiedPrecision_nonneg`, `modifiedPrecision_le_one`,
    `modifiedPrecision_self`.
  - `brevityPenalty`, `brevityPenalty_nonneg`, `brevityPenalty_le_one`, `brevityPenalty_of_ge`,
    `brevityPenalty_self`.
  - `bleuScore`, `bleuFourScore`, `bleuScore_nonneg`, `bleuScore_le_one`, `bleuScore_mem_Icc`,
    `bleuScore_self`, `bleuScore_nil`, `bleuDistortion`, `bleuDistortion_mem_Icc`,
    `bleuDistortion_self`.
- **Character-length adaptive symbol allocation and accuracy–complexity trade-off**:
  - `totalCharLen`, `charWeight`, `charWeight_nonneg`, `charWeight_le_one`,
    `sum_charWeight_eq_one`.
  - `adaptiveSymbolCount`, `wordAdaptiveSymbols`, `avgAdaptiveSymbols`.
  - `adaptiveSymbolCount_mem_Icc`, `wordAdaptiveSymbols_mem_Icc`, `avgAdaptiveSymbols_le_max`,
    `avgAdaptiveSymbols_ge_min`, `expectedAdaptiveSymbols_le_max`,
    `adaptiveSymbolCount_eq_max_of_equal_weight`, `wordAdaptiveSymbols_eq_max_of_const_length`,
    `adaptiveSymbolCount_lt_max_iff`, `adaptiveSymbolCount_lt_max`,
    `avgAdaptiveSymbols_lt_max_of_short_word`, `adaptive_tradeoff_dominates_fixed`.
- **Language-mismatch semantic ambiguity and decoding error lower bounds**:
  - `condEntropyReal_channelJointPMF_pure_pos`, `cross_vocab_bayes_error_lower_bound`,
    `bayes_error_lower_bound_of_collision`, `exists_collision_and_pos_ambiguity_of_card_lt`.

## Source correspondence

In `main.tex`:
- Section III.B (``), Eq. (14) (``):
  `adaptive_tradeoff_dominates_fixed` establishes strict dominance in the
  accuracy-vs.-complexity trade-off $\tau = \mathbb{E}[n]^{-1} (1 - \psi(M, \hat{M}))$
  (`accuracyComplexityTradeoff`).
- Section IV (``, NLP evaluation): `ngrams`, `clippedNGramCount`,
  `modifiedPrecision`, `brevityPenalty`, `bleuScore`, `bleuFourScore`, and `bleuDistortion`
  formalize the uniform-weight $K$-gram BLEU score ($K = 4$) and its $[0, 1]$ normalization.
- Section IV (``, Eq. (15)):
  `totalCharLen`, `charWeight`, `adaptiveSymbolCount`, `wordAdaptiveSymbols`,
  `avgAdaptiveSymbols`, `adaptiveSymbolCount_mem_Icc`, `avgAdaptiveSymbols_le_max`,
  `avgAdaptiveSymbols_ge_min`, `expectedAdaptiveSymbols_le_max`,
  `adaptiveSymbolCount_eq_max_of_equal_weight`, `wordAdaptiveSymbols_eq_max_of_const_length`,
  `adaptiveSymbolCount_lt_max_iff`, and `avgAdaptiveSymbols_lt_max_of_short_word` formalize
  character-weighted adaptive symbol allocation.
- Section IV (``, impact of languages mismatch):
  `condEntropyReal_channelJointPMF_pure_pos`, `cross_vocab_bayes_error_lower_bound`,
  `bayes_error_lower_bound_of_collision`, and `exists_collision_and_pos_ambiguity_of_card_lt`
  formalize positive conditional semantic entropy $H(M \mid X) > 0$ and Bayes $0$-$1$ error
  lower bounds under cross-language collisions.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2110_08049

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory

/-! ### BLEU-$K$ Evaluation Metric and Semantic Distortion -/

section BLEUMetric

/-- Multiset of all contiguous $k$-grams (sublists of length $k$) in a token sequence `s`,
returning `0` when $k = 0$ or $k > \mathrm{length}(s)$. -/
def ngrams {α : Type*} (k : ℕ) (s : List α) : Multiset (List α) :=
  if k = 0 ∨ s.length < k then 0
  else ↑((List.range (s.length + 1 - k)).map fun i ↦ (s.drop i).take k)

/-- Definitional unfolding of `ngrams`. -/
lemma ngrams_def {α : Type*} (k : ℕ) (s : List α) :
    ngrams k s = if k = 0 ∨ s.length < k then 0
      else ↑((List.range (s.length + 1 - k)).map fun i ↦ (s.drop i).take k) := rfl

/-- Extracting $0$-grams yields the empty multiset. -/
@[simp] theorem ngrams_zero {α : Type*} (s : List α) : ngrams 0 s = 0 := by
  simp [ngrams_def]

/-- Extracting $k$-grams from a sequence shorter than $k$ yields the empty multiset. -/
theorem ngrams_eq_zero_of_lt {α : Type*} {k : ℕ} {s : List α} (h : s.length < k) :
    ngrams k s = 0 := by
  simp [ngrams_def, h]

/-- Extracting $k$-grams from the empty token list yields `0` for every $k$. -/
@[simp] theorem ngrams_nil {α : Type*} (k : ℕ) : ngrams k ([] : List α) = 0 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ngrams_zero []
  · exact ngrams_eq_zero_of_lt (by simpa using hk)

/-- A sequence of length at least $k \ge 1$ contains exactly $\mathrm{length}(s) + 1 - k$
contiguous $k$-grams. -/
theorem card_ngrams {α : Type*} {k : ℕ} {s : List α} (hk : 0 < k) (hks : k ≤ s.length) :
    (ngrams k s).card = s.length + 1 - k := by
  have hcond : ¬ (k = 0 ∨ s.length < k) := by omega
  simp [ngrams_def, hcond]

/-- Every $k$-gram extracted by `ngrams k s` has length equal to $k$. -/
theorem length_eq_of_mem_ngrams {α : Type*} {k : ℕ} {s g : List α} (hg : g ∈ ngrams k s) :
    g.length = k := by
  rw [ngrams_def] at hg
  split_ifs at hg with hcond
  · simp at hg
  · rw [Multiset.mem_coe, List.mem_map] at hg
    obtain ⟨i, hi, rfl⟩ := hg
    rw [List.mem_range] at hi
    rw [List.length_take, List.length_drop]
    omega

/-- Every $k$-gram extracted by `ngrams k s` is a contiguous sublist (infix) of `s`. -/
theorem isInfix_of_mem_ngrams {α : Type*} {k : ℕ} {s g : List α} (hg : g ∈ ngrams k s) :
    g <:+: s := by
  rw [ngrams_def] at hg
  split_ifs at hg with hcond
  · simp at hg
  · rw [Multiset.mem_coe, List.mem_map] at hg
    obtain ⟨i, _, rfl⟩ := hg
    refine ⟨s.take i, (s.drop i).drop k, ?_⟩
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]

/-- Clipped $k$-gram count between candidate sequence `cand` and reference sequence `ref`. -/
def clippedNGramCount {α : Type*} [DecidableEq α] (k : ℕ) (cand ref : List α) : ℕ :=
  ∑ g ∈ (ngrams k cand).toFinset, min ((ngrams k cand).count g) ((ngrams k ref).count g)

/-- Definitional unfolding of `clippedNGramCount`. -/
lemma clippedNGramCount_def {α : Type*} [DecidableEq α] (k : ℕ) (cand ref : List α) :
    clippedNGramCount k cand ref =
      ∑ g ∈ (ngrams k cand).toFinset,
        min ((ngrams k cand).count g) ((ngrams k ref).count g) := rfl

/-- The clipped $k$-gram count never exceeds the total number of candidate $k$-grams. -/
theorem clippedNGramCount_le_card {α : Type*} [DecidableEq α] (k : ℕ) (cand ref : List α) :
    clippedNGramCount k cand ref ≤ (ngrams k cand).card := by
  rw [clippedNGramCount_def]
  exact (Finset.sum_le_sum fun g _ ↦ Nat.min_le_left _ _).trans_eq
    (Multiset.toFinset_sum_count_eq _)

/-- Comparing a sequence with itself recovers its full $k$-gram cardinality. -/
theorem clippedNGramCount_self {α : Type*} [DecidableEq α] (k : ℕ) (s : List α) :
    clippedNGramCount k s s = (ngrams k s).card := by
  simp [clippedNGramCount_def]

/-- Modified $k$-gram precision $p_k(\mathrm{cand}, \mathrm{ref}) \in [0, 1]$, defaulting to $0$
when the candidate has no $k$-grams. -/
def modifiedPrecision {α : Type*} [DecidableEq α] (k : ℕ) (cand ref : List α) : ℝ :=
  if (ngrams k cand).card = 0 then 0
  else (clippedNGramCount k cand ref : ℝ) / ((ngrams k cand).card : ℝ)

/-- Definitional unfolding of `modifiedPrecision`. -/
lemma modifiedPrecision_def {α : Type*} [DecidableEq α] (k : ℕ) (cand ref : List α) :
    modifiedPrecision k cand ref =
      if (ngrams k cand).card = 0 then 0
      else (clippedNGramCount k cand ref : ℝ) / ((ngrams k cand).card : ℝ) := rfl

/-- Modified $k$-gram precision is nonnegative. -/
theorem modifiedPrecision_nonneg {α : Type*} [DecidableEq α] (k : ℕ) (cand ref : List α) :
    0 ≤ modifiedPrecision k cand ref := by
  rw [modifiedPrecision_def]
  split_ifs
  · exact le_rfl
  · positivity

/-- Modified $k$-gram precision is at most $1$. -/
theorem modifiedPrecision_le_one {α : Type*} [DecidableEq α] (k : ℕ) (cand ref : List α) :
    modifiedPrecision k cand ref ≤ 1 := by
  rw [modifiedPrecision_def]
  split_ifs with h0
  · exact zero_le_one
  · have hpos : (0 : ℝ) < ((ngrams k cand).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    exact (div_le_one hpos).mpr (Nat.cast_le.mpr (clippedNGramCount_le_card k cand ref))

/-- Self-precision equals $1$ whenever $1 \le k \le \mathrm{length}(s)$. -/
theorem modifiedPrecision_self {α : Type*} [DecidableEq α] {k : ℕ} {s : List α}
    (hk : 0 < k) (hks : k ≤ s.length) : modifiedPrecision k s s = 1 := by
  have hcard : (ngrams k s).card = s.length + 1 - k := card_ngrams hk hks
  have hne : (ngrams k s).card ≠ 0 := by omega
  rw [modifiedPrecision_def]
  split_ifs with h0
  · exact absurd h0 hne
  · rw [clippedNGramCount_self]
    exact div_self (Nat.cast_ne_zero.mpr hne)

/-- Papineni et al. brevity penalty $\mathrm{BP}(c, r) = \min(1, \exp(1 - r / c))$ for $c > 0$,
and $0$ when the candidate length $c = 0$. -/
def brevityPenalty (candLen refLen : ℕ) : ℝ :=
  if candLen = 0 then 0 else min 1 (Real.exp (1 - (refLen : ℝ) / (candLen : ℝ)))

/-- Definitional unfolding of `brevityPenalty`. -/
lemma brevityPenalty_def (candLen refLen : ℕ) :
    brevityPenalty candLen refLen =
      if candLen = 0 then 0 else min 1 (Real.exp (1 - (refLen : ℝ) / (candLen : ℝ))) := rfl

/-- The brevity penalty is nonnegative. -/
theorem brevityPenalty_nonneg (candLen refLen : ℕ) : 0 ≤ brevityPenalty candLen refLen := by
  rw [brevityPenalty_def]
  split_ifs
  · exact le_rfl
  · exact le_min zero_le_one (Real.exp_nonneg _)

/-- The brevity penalty is at most $1$. -/
theorem brevityPenalty_le_one (candLen refLen : ℕ) : brevityPenalty candLen refLen ≤ 1 := by
  rw [brevityPenalty_def]
  split_ifs
  · exact zero_le_one
  · exact min_le_left _ _

/-- When candidate length $c > 0$ is at least reference length $r$, the brevity penalty equals
$1$. -/
theorem brevityPenalty_of_ge {c r : ℕ} (hc : 0 < c) (hrc : r ≤ c) : brevityPenalty c r = 1 := by
  rw [brevityPenalty_def]
  split_ifs with h0
  · exact absurd h0 hc.ne'
  · have hdiv : (r : ℝ) / (c : ℝ) ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hc)).mpr (Nat.cast_le.mpr hrc)
    exact min_eq_left (Real.one_le_exp (sub_nonneg.mpr hdiv))

/-- Equal positive candidate and reference lengths incur no brevity penalty ($\mathrm{BP} = 1$). -/
theorem brevityPenalty_self {n : ℕ} (hn : 0 < n) : brevityPenalty n n = 1 :=
  brevityPenalty_of_ge hn le_rfl

/-- Uniform-weight BLEU-$K$ score combining the brevity penalty with the geometric mean of modified
$k$-gram precisions for $1 \le k \le K$. -/
def bleuScore {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) : ℝ :=
  if K = 0 ∨ (∃ k ∈ Finset.Icc 1 K, modifiedPrecision k cand ref = 0) then 0
  else brevityPenalty cand.length ref.length *
    Real.exp ((∑ k ∈ Finset.Icc 1 K, Real.log (modifiedPrecision k cand ref)) / (K : ℝ))

/-- Definitional unfolding of `bleuScore`. -/
lemma bleuScore_def {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) :
    bleuScore K cand ref =
      if K = 0 ∨ (∃ k ∈ Finset.Icc 1 K, modifiedPrecision k cand ref = 0) then 0
      else brevityPenalty cand.length ref.length *
        Real.exp ((∑ k ∈ Finset.Icc 1 K, Real.log (modifiedPrecision k cand ref)) / (K : ℝ)) := rfl

/-- Standard $4$-gram BLEU score ($K = 4$) used in the paper's NLP evaluation. -/
def bleuFourScore {α : Type*} [DecidableEq α] (cand ref : List α) : ℝ :=
  bleuScore 4 cand ref

/-- Definitional unfolding of `bleuFourScore`. -/
lemma bleuFourScore_def {α : Type*} [DecidableEq α] (cand ref : List α) :
    bleuFourScore cand ref = bleuScore 4 cand ref := rfl

/-- The BLEU-$K$ score is always nonnegative. -/
theorem bleuScore_nonneg {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) :
    0 ≤ bleuScore K cand ref := by
  rw [bleuScore_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (brevityPenalty_nonneg _ _) (Real.exp_nonneg _)

/-- The BLEU-$K$ score never exceeds $1$. -/
theorem bleuScore_le_one {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) :
    bleuScore K cand ref ≤ 1 := by
  rw [bleuScore_def]
  split_ifs with h
  · exact zero_le_one
  · have hsum_nonpos : ∑ k ∈ Finset.Icc 1 K, Real.log (modifiedPrecision k cand ref) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦
        Real.log_nonpos (modifiedPrecision_nonneg k cand ref) (modifiedPrecision_le_one k cand ref)
    have hdiv_nonpos :
        (∑ k ∈ Finset.Icc 1 K, Real.log (modifiedPrecision k cand ref)) / (K : ℝ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg hsum_nonpos (Nat.cast_nonneg K)
    have hexp_le :
        Real.exp ((∑ k ∈ Finset.Icc 1 K, Real.log (modifiedPrecision k cand ref)) / (K : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr hdiv_nonpos
    exact (mul_le_mul_of_nonneg_left hexp_le (brevityPenalty_nonneg _ _)).trans
      ((mul_one _).trans_le (brevityPenalty_le_one _ _))

/-- Every BLEU-$K$ score lies in the closed unit interval $[0, 1]$. -/
theorem bleuScore_mem_Icc {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) :
    bleuScore K cand ref ∈ Set.Icc 0 1 :=
  ⟨bleuScore_nonneg K cand ref, bleuScore_le_one K cand ref⟩

/-- Identical candidate and reference sequences of length at least $K \ge 1$ achieve
$\mathrm{BLEU}_K = 1$. -/
theorem bleuScore_self {α : Type*} [DecidableEq α] {K : ℕ} {s : List α}
    (hK : 0 < K) (hKs : K ≤ s.length) : bleuScore K s s = 1 := by
  have hprec : ∀ k ∈ Finset.Icc 1 K, modifiedPrecision k s s = 1 := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    exact modifiedPrecision_self (by omega) (hk.2.trans hKs)
  have hcond : ¬ (K = 0 ∨ ∃ k ∈ Finset.Icc 1 K, modifiedPrecision k s s = 0) := by
    push Not
    refine ⟨hK.ne', fun k hk ↦ ?_⟩
    rw [hprec k hk]
    exact one_ne_zero
  have hsum : ∑ k ∈ Finset.Icc 1 K, Real.log (modifiedPrecision k s s) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [hprec k hk, Real.log_one]
  rw [bleuScore_def]
  split_ifs
  rw [brevityPenalty_self (hK.trans_le hKs), hsum, zero_div, Real.exp_zero, mul_one]

/-- An empty candidate sequence receives BLEU-$K$ score $0$ whenever $K > 0$. -/
theorem bleuScore_nil {α : Type*} [DecidableEq α] {K : ℕ} (ref : List α) (hK : 0 < K) :
    bleuScore K [] ref = 0 := by
  have hzero : ∃ k ∈ Finset.Icc 1 K, modifiedPrecision k [] ref = 0 := by
    refine ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hK⟩, ?_⟩
    simp [modifiedPrecision_def]
  rw [bleuScore_def]
  split_ifs with h
  · rfl
  · exact absurd (Or.inr hzero) h

/-- Semantic distortion induced by the BLEU-$K$ score,
$\psi_K(\mathrm{cand}, \mathrm{ref}) = 1 - \mathrm{BLEU}_K(\mathrm{cand}, \mathrm{ref})$. -/
def bleuDistortion {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) : ℝ :=
  1 - bleuScore K cand ref

/-- Definitional unfolding of `bleuDistortion`. -/
lemma bleuDistortion_def {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) :
    bleuDistortion K cand ref = 1 - bleuScore K cand ref := rfl

/-- The BLEU-$K$ semantic distortion lies in $[0, 1]$. -/
theorem bleuDistortion_mem_Icc {α : Type*} [DecidableEq α] (K : ℕ) (cand ref : List α) :
    bleuDistortion K cand ref ∈ Set.Icc 0 1 := by
  rw [bleuDistortion_def, Set.mem_Icc]
  constructor <;> linarith [bleuScore_nonneg K cand ref, bleuScore_le_one K cand ref]

/-- Exact reconstruction incurs zero BLEU-$K$ semantic distortion whenever
$1 \le K \le \mathrm{length}(s)$. -/
theorem bleuDistortion_self {α : Type*} [DecidableEq α] {K : ℕ} {s : List α}
    (hK : 0 < K) (hKs : K ≤ s.length) : bleuDistortion K s s = 0 := by
  rw [bleuDistortion_def, bleuScore_self hK hKs, sub_self]

end BLEUMetric

/-! ### Character-Length Adaptive Symbol Allocation and Trade-Off Dominance -/

section AdaptiveAllocation

/-- Total character length $L_{\mathbf{m}} = \sum_{i=1}^N l(m_i)$ of a sentence $\mathbf{m}$. -/
def totalCharLen {W : Type*} {N : ℕ} (charLen : W → ℕ) (m : Fin N → W) : ℕ :=
  ∑ i : Fin N, charLen (m i)

/-- Definitional unfolding of `totalCharLen`. -/
lemma totalCharLen_def {W : Type*} {N : ℕ} (charLen : W → ℕ) (m : Fin N → W) :
    totalCharLen charLen m = ∑ i : Fin N, charLen (m i) := rfl

/-- Character-length weight $p_i = l(m_i) / L_{\mathbf{m}}$ of word $m_i$ in sentence
$\mathbf{m}$. -/
def charWeight {W : Type*} {N : ℕ} (charLen : W → ℕ) (m : Fin N → W) (i : Fin N) : ℝ :=
  (charLen (m i) : ℝ) / (totalCharLen charLen m : ℝ)

/-- Definitional unfolding of `charWeight`. -/
lemma charWeight_def {W : Type*} {N : ℕ} (charLen : W → ℕ) (m : Fin N → W) (i : Fin N) :
    charWeight charLen m i = (charLen (m i) : ℝ) / (totalCharLen charLen m : ℝ) := rfl

/-- Every character weight $p_i$ is nonnegative. -/
theorem charWeight_nonneg {W : Type*} {N : ℕ} (charLen : W → ℕ) (m : Fin N → W) (i : Fin N) :
    0 ≤ charWeight charLen m i := by
  rw [charWeight_def]
  positivity

/-- Every character weight $p_i$ is at most $1$ when the sentence has positive total character
length. -/
theorem charWeight_le_one {W : Type*} {N : ℕ} {charLen : W → ℕ} {m : Fin N → W}
    (hL : 0 < totalCharLen charLen m) (i : Fin N) : charWeight charLen m i ≤ 1 := by
  rw [charWeight_def]
  have hle : charLen (m i) ≤ totalCharLen charLen m := by
    rw [totalCharLen_def]
    exact Finset.single_le_sum (f := fun j ↦ charLen (m j)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  exact (div_le_one (Nat.cast_pos.mpr hL)).mpr (Nat.cast_le.mpr hle)

/-- The character weights across a sentence sum to $1$ whenever $L_{\mathbf{m}} > 0$. -/
theorem sum_charWeight_eq_one {W : Type*} {N : ℕ} {charLen : W → ℕ} {m : Fin N → W}
    (hL : 0 < totalCharLen charLen m) : ∑ i : Fin N, charWeight charLen m i = 1 := by
  simp_rw [charWeight_def]
  rw [← Finset.sum_div, ← Nat.cast_sum, ← totalCharLen_def]
  exact div_self (Nat.cast_ne_zero.mpr hL.ne')

/-- Adaptive symbol count
$n_i = \min(\max(n_{\min}, \lfloor n_{\max} N p_i + 1/2 \rfloor), n_{\max})$
allocated to a word of weight $p_i$ in an $N$-word sentence. -/
def adaptiveSymbolCount (nMin nMax : ℕ) (N : ℕ) (p_i : ℝ) : ℕ :=
  min (max nMin ⌊(nMax : ℝ) * (N : ℝ) * p_i + 1 / 2⌋₊) nMax

/-- Definitional unfolding of `adaptiveSymbolCount`. -/
lemma adaptiveSymbolCount_def (nMin nMax : ℕ) (N : ℕ) (p_i : ℝ) :
    adaptiveSymbolCount nMin nMax N p_i =
      min (max nMin ⌊(nMax : ℝ) * (N : ℝ) * p_i + 1 / 2⌋₊) nMax := rfl

/-- Adaptive symbol count assigned to the $i$-th word of sentence $\mathbf{m}$. -/
def wordAdaptiveSymbols {W : Type*} {N : ℕ} (nMin nMax : ℕ) (charLen : W → ℕ)
    (m : Fin N → W) (i : Fin N) : ℕ :=
  adaptiveSymbolCount nMin nMax N (charWeight charLen m i)

/-- Definitional unfolding of `wordAdaptiveSymbols`. -/
lemma wordAdaptiveSymbols_def {W : Type*} {N : ℕ} (nMin nMax : ℕ) (charLen : W → ℕ)
    (m : Fin N → W) (i : Fin N) :
    wordAdaptiveSymbols nMin nMax charLen m i =
      adaptiveSymbolCount nMin nMax N (charWeight charLen m i) := rfl

/-- Sentence-level average number of symbols per word under adaptive allocation. -/
def avgAdaptiveSymbols {W : Type*} {N : ℕ} (nMin nMax : ℕ) (charLen : W → ℕ)
    (m : Fin N → W) : ℝ :=
  (∑ i : Fin N, (wordAdaptiveSymbols nMin nMax charLen m i : ℝ)) / (N : ℝ)

/-- Definitional unfolding of `avgAdaptiveSymbols`. -/
lemma avgAdaptiveSymbols_def {W : Type*} {N : ℕ} (nMin nMax : ℕ) (charLen : W → ℕ)
    (m : Fin N → W) :
    avgAdaptiveSymbols nMin nMax charLen m =
      (∑ i : Fin N, (wordAdaptiveSymbols nMin nMax charLen m i : ℝ)) / (N : ℝ) := rfl

/-- Every adaptive symbol count lies in $[n_{\min}, n_{\max}]$ whenever $n_{\min} \le n_{\max}$. -/
theorem adaptiveSymbolCount_mem_Icc {nMin nMax : ℕ} (hMinMax : nMin ≤ nMax) (N : ℕ) (p_i : ℝ) :
    adaptiveSymbolCount nMin nMax N p_i ∈ Set.Icc nMin nMax := by
  rw [adaptiveSymbolCount_def, Set.mem_Icc]
  exact ⟨le_min (le_max_left nMin _) hMinMax, min_le_right _ _⟩

/-- Every word in a sentence receives between $n_{\min}$ and $n_{\max}$ symbols when
$n_{\min} \le n_{\max}$. -/
theorem wordAdaptiveSymbols_mem_Icc {W : Type*} {N : ℕ} {nMin nMax : ℕ}
    (hMinMax : nMin ≤ nMax) (charLen : W → ℕ) (m : Fin N → W) (i : Fin N) :
    wordAdaptiveSymbols nMin nMax charLen m i ∈ Set.Icc nMin nMax :=
  adaptiveSymbolCount_mem_Icc hMinMax N (charWeight charLen m i)

/-- The sentence-average adaptive symbol count never exceeds $n_{\max}$. -/
theorem avgAdaptiveSymbols_le_max {W : Type*} {nMin nMax N : ℕ} (hN : 0 < N)
    (hMinMax : nMin ≤ nMax) (charLen : W → ℕ) (m : Fin N → W) :
    avgAdaptiveSymbols nMin nMax charLen m ≤ nMax := by
  rw [avgAdaptiveSymbols_def, div_le_iff₀ (Nat.cast_pos.mpr hN)]
  calc
    ∑ i : Fin N, (wordAdaptiveSymbols nMin nMax charLen m i : ℝ) ≤
        ∑ _ : Fin N, (nMax : ℝ) :=
      Finset.sum_le_sum fun i _ ↦
        Nat.cast_le.mpr (wordAdaptiveSymbols_mem_Icc hMinMax charLen m i).2
    _ = (nMax : ℝ) * (N : ℝ) := by simp [mul_comm]

/-- The sentence-average adaptive symbol count is at least $n_{\min}$. -/
theorem avgAdaptiveSymbols_ge_min {W : Type*} {nMin nMax N : ℕ} (hN : 0 < N)
    (hMinMax : nMin ≤ nMax) (charLen : W → ℕ) (m : Fin N → W) :
    (nMin : ℝ) ≤ avgAdaptiveSymbols nMin nMax charLen m := by
  rw [avgAdaptiveSymbols_def, le_div_iff₀ (Nat.cast_pos.mpr hN)]
  calc
    (nMin : ℝ) * (N : ℝ) = ∑ _ : Fin N, (nMin : ℝ) := by simp [mul_comm]
    _ ≤ ∑ i : Fin N, (wordAdaptiveSymbols nMin nMax charLen m i : ℝ) :=
      Finset.sum_le_sum fun i _ ↦
        Nat.cast_le.mpr (wordAdaptiveSymbols_mem_Icc hMinMax charLen m i).1

/-- Expected symbol count $\mathbb{E}[n] \le n_{\max}$ across any distribution `pSent` over
length-$N$ sentences. -/
theorem expectedAdaptiveSymbols_le_max {W : Type*} [Fintype W] {nMin nMax N : ℕ} (hN : 0 < N)
    (hMinMax : nMin ≤ nMax) (charLen : W → ℕ) (pSent : PMF (Fin N → W)) :
    ∑ m, (pSent m).toReal * avgAdaptiveSymbols nMin nMax charLen m ≤ nMax :=
  PMF.sum_toReal_mul_le pSent Finset.univ (Nat.cast_nonneg nMax) fun m _ ↦
    avgAdaptiveSymbols_le_max hN hMinMax charLen m

/-- Uniform character weight $p_i = 1 / N$ saturates the adaptive symbol allocation at
$n_{\max}$. -/
theorem adaptiveSymbolCount_eq_max_of_equal_weight {nMin nMax N : ℕ} (hMinMax : nMin ≤ nMax)
    (hN : 0 < N) {p_i : ℝ} (hp : p_i = 1 / (N : ℝ)) :
    adaptiveSymbolCount nMin nMax N p_i = nMax := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have harg : (nMax : ℝ) * (N : ℝ) * p_i + 1 / 2 = (nMax : ℝ) + 1 / 2 := by
    rw [hp, mul_assoc, mul_one_div_cancel hN_ne, mul_one]
  have hfloor : ⌊(nMax : ℝ) * (N : ℝ) * p_i + 1 / 2⌋₊ = nMax := by
    rw [harg]
    exact (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
  rw [adaptiveSymbolCount_def, hfloor, max_eq_right hMinMax, min_self]

/-- In a sentence whose words all have the same positive character length $c > 0$, every word
receives the maximum $n_{\max}$ symbols. -/
theorem wordAdaptiveSymbols_eq_max_of_const_length {W : Type*} {nMin nMax N c : ℕ}
    (hMinMax : nMin ≤ nMax) (hN : 0 < N) (hc : 0 < c) {charLen : W → ℕ} {m : Fin N → W}
    (hlen : ∀ i : Fin N, charLen (m i) = c) (i : Fin N) :
    wordAdaptiveSymbols nMin nMax charLen m i = nMax := by
  have htot : totalCharLen charLen m = N * c := by
    rw [totalCharLen_def]
    simp [hlen]
  have hp : charWeight charLen m i = 1 / (N : ℝ) := by
    rw [charWeight_def, hlen i, htot, Nat.cast_mul]
    have hc_ne : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc.ne'
    field_simp [hc_ne]
  exact adaptiveSymbolCount_eq_max_of_equal_weight hMinMax hN hp

/-- Characterization of when a word receives strictly fewer than $n_{\max}$ symbols (for
$n_{\min} < n_{\max}$). -/
theorem adaptiveSymbolCount_lt_max_iff {nMin nMax : ℕ} (hMinMax : nMin < nMax) (N : ℕ) (p_i : ℝ) :
    adaptiveSymbolCount nMin nMax N p_i < nMax ↔
      (nMax : ℝ) * (N : ℝ) * p_i + 1 / 2 < (nMax : ℝ) := by
  have hnMax_ne : nMax ≠ 0 := by omega
  rw [adaptiveSymbolCount_def, min_lt_iff, or_iff_left (lt_irrefl nMax), max_lt_iff,
    and_iff_right hMinMax, Nat.floor_lt' hnMax_ne]

/-- Any word whose scaled weight satisfies $n_{\max} N p_i + 1/2 < n_{\max}$ (with
$n_{\min} < n_{\max}$) receives strictly fewer than $n_{\max}$ symbols. -/
theorem adaptiveSymbolCount_lt_max {nMin nMax N : ℕ} {p_i : ℝ} (hMinMax : nMin < nMax)
    (hp : (nMax : ℝ) * (N : ℝ) * p_i + 1 / 2 < (nMax : ℝ)) :
    adaptiveSymbolCount nMin nMax N p_i < nMax :=
  (adaptiveSymbolCount_lt_max_iff hMinMax N p_i).mpr hp

/-- If a sentence contains at least one short word satisfying $n_{\max} N p_j + 1/2 < n_{\max}$
(with $N > 0$, $n_{\min} < n_{\max}$, and $L_{\mathbf{m}} > 0$), the sentence-average symbol
count is strictly below $n_{\max}$. -/
theorem avgAdaptiveSymbols_lt_max_of_short_word {W : Type*} {nMin nMax N : ℕ} (hN : 0 < N)
    (hMinMax : nMin < nMax) {charLen : W → ℕ} {m : Fin N → W}
    (hL : 0 < totalCharLen charLen m)
    (hshort : ∃ j : Fin N,
      (nMax : ℝ) * (N : ℝ) * charWeight charLen m j + 1 / 2 < (nMax : ℝ)) :
    avgAdaptiveSymbols nMin nMax charLen m < nMax := by
  obtain ⟨j, hj⟩ := hshort
  have hL_pos : (0 : ℝ) < totalCharLen charLen m := Nat.cast_pos.mpr hL
  have hmul : (nMax : ℝ) * (N : ℝ) * (charLen (m j) : ℝ) +
      (1 / 2 : ℝ) * (totalCharLen charLen m : ℝ) <
      (nMax : ℝ) * (totalCharLen charLen m : ℝ) := by
    have h := mul_lt_mul_of_pos_right hj hL_pos
    rw [add_mul, mul_assoc ((nMax : ℝ) * (N : ℝ)), charWeight_def,
      div_mul_cancel₀ _ hL_pos.ne'] at h
    exact h
  have hj' : (nMax : ℝ) * (N : ℝ) * charWeight charLen m j + 1 / 2 < (nMax : ℝ) := by
    rw [charWeight_def]
    rw [← div_lt_iff₀ hL_pos, add_div,
      mul_div_assoc ((nMax : ℝ) * (N : ℝ)) (charLen (m j) : ℝ),
      mul_div_cancel_right₀ _ hL_pos.ne'] at hmul
    exact hmul
  rw [avgAdaptiveSymbols_def, div_lt_iff₀ (Nat.cast_pos.mpr hN)]
  have hsum_lt :
      ∑ i : Fin N, (wordAdaptiveSymbols nMin nMax charLen m i : ℝ) <
        ∑ _ : Fin N, (nMax : ℝ) :=
    Finset.sum_lt_sum
      (fun i _ ↦ Nat.cast_le.mpr (wordAdaptiveSymbols_mem_Icc hMinMax.le charLen m i).2)
      ⟨j, Finset.mem_univ j, Nat.cast_lt.mpr (adaptiveSymbolCount_lt_max hMinMax hj')⟩
  simpa [mul_comm] using hsum_lt

/-- Strict accuracy-vs.-complexity trade-off ($\tau$) dominance of adaptive symbol allocation over
fixed $n_{\max}$ allocation whenever $0 < \mathbb{E}[n] < n_{\max}$ and semantic error does not
increase ($\psi_{\mathrm{adapt}} \le \psi_{\mathrm{fixed}} < 1$). -/
theorem adaptive_tradeoff_dominates_fixed {nMax : ℕ} {E_n_adapt ψ_adapt ψ_fixed : ℝ}
    (hE_pos : 0 < E_n_adapt) (hE_lt : E_n_adapt < (nMax : ℝ))
    (hψ_le : ψ_adapt ≤ ψ_fixed) (hψ_lt : ψ_fixed < 1) :
    (1 / (nMax : ℝ)) * (1 - ψ_fixed) < (1 / E_n_adapt) * (1 - ψ_adapt) := by
  have hinv_lt : 1 / (nMax : ℝ) < 1 / E_n_adapt := one_div_lt_one_div_of_lt hE_pos hE_lt
  have h1 : (1 / (nMax : ℝ)) * (1 - ψ_fixed) < (1 / E_n_adapt) * (1 - ψ_fixed) :=
    mul_lt_mul_of_pos_right hinv_lt (sub_pos.mpr hψ_lt)
  have h2 : (1 / E_n_adapt) * (1 - ψ_fixed) ≤ (1 / E_n_adapt) * (1 - ψ_adapt) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_left hψ_le 1) (one_div_nonneg.mpr hE_pos.le)
  exact h1.trans_le h2

end AdaptiveAllocation

/-! ### Language-Mismatch Semantic Ambiguity and Decoding Error Lower Bounds -/

section LanguageMismatch

private lemma joint_pure_singleton {Mt X : Type*} [MeasurableSpace Mt]
    [MeasurableSingletonClass Mt] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF Mt) (f : Mt → X) (m : Mt) (x : X) :
    (InformationTheory.channelJointPMF pM (fun m' ↦ PMF.pure (f m'))).toMeasure {(m, x)} =
      pM m * PMF.pure (f m) x := by
  rw [PMF.toMeasure_apply_singleton _ (m, x) (measurableSet_singleton _),
    InformationTheory.channelJointPMF_apply]

private lemma add_singleton_le_snd_pure {Mt X : Type*} [Finite Mt] [MeasurableSpace Mt]
    [MeasurableSingletonClass Mt] [MeasurableSpace X] [MeasurableSingletonClass X]
    (pM : PMF Mt) (f : Mt → X) (x₀ : X) {a b : Mt} (hab : a ≠ b) :
    (InformationTheory.channelJointPMF pM (fun m ↦ PMF.pure (f m))).toMeasure {(a, x₀)} +
      (InformationTheory.channelJointPMF pM (fun m ↦ PMF.pure (f m))).toMeasure {(b, x₀)} ≤
      (InformationTheory.channelJointPMF pM (fun m ↦ PMF.pure (f m))).toMeasure.snd {x₀} := by
  classical
  let _ : Fintype Mt := Fintype.ofFinite Mt
  set W : InformationTheory.DiscreteChannel Mt X := fun m ↦ PMF.pure (f m)
  set π := InformationTheory.channelJointPMF pM W
  have hsnd : π.toMeasure.snd = (InformationTheory.channelOutputPMF pM W).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map Prod.snd π measurable_snd,
      InformationTheory.map_snd_channelJointPMF]
  rw [hsnd, PMF.toMeasure_apply_singleton _ x₀ (measurableSet_singleton x₀),
    InformationTheory.channelOutputPMF_apply_fintype]
  have hpair : ∑ m ∈ ({a, b} : Finset Mt), pM m * W m x₀ ≤ ∑ m : Mt, pM m * W m x₀ :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [Finset.sum_pair hab, ← joint_pure_singleton pM f a x₀,
    ← joint_pure_singleton pM f b x₀] at hpair
  exact hpair

/-- Whenever a deterministic encoder/channel $f : \mathcal{M}_t \to \mathcal{X}$ maps two distinct
messages $m_1 \neq m_2$ of positive prior mass to the same symbol $x_0$, the conditional semantic
entropy $H(M \mid X)$ is strictly positive. -/
theorem condEntropyReal_channelJointPMF_pure_pos {Mt X : Type*} [Fintype Mt] [Fintype X]
    [MeasurableSpace Mt] [MeasurableSingletonClass Mt] [MeasurableSpace X]
    [MeasurableSingletonClass X] {pM : PMF Mt} {f : Mt → X} {m₁ m₂ : Mt} {x₀ : X}
    (hm_ne : m₁ ≠ m₂) (hm₁ : m₁ ∈ pM.support) (hm₂ : m₂ ∈ pM.support)
    (hf₁ : f m₁ = x₀) (hf₂ : f m₂ = x₀) :
    0 < InformationTheory.condEntropyReal
      ((InformationTheory.channelJointPMF pM (fun m ↦ PMF.pure (f m))).toMeasure) := by
  set ρ := (InformationTheory.channelJointPMF pM (fun m ↦ PMF.pure (f m))).toMeasure
  refine lt_of_le_of_ne (InformationTheory.condEntropyReal_nonneg ρ) fun hzero ↦ ?_
  have hdet := (InformationTheory.condEntropyReal_eq_zero_iff ρ).1 hzero.symm
  have h1 : ρ {(m₁, x₀)} = pM m₁ := by
    rw [joint_pure_singleton, hf₁, PMF.pure_apply_self, mul_one]
  have h2 : ρ {(m₂, x₀)} = pM m₂ := by
    rw [joint_pure_singleton, hf₂, PMF.pure_apply_self, mul_one]
  have h1_pos : 0 < ρ {(m₁, x₀)} := by
    rw [h1]
    exact pos_iff_ne_zero.mpr ((pM.mem_support_iff m₁).mp hm₁)
  have h2_pos : 0 < ρ {(m₂, x₀)} := by
    rw [h2]
    exact pos_iff_ne_zero.mpr ((pM.mem_support_iff m₂).mp hm₂)
  have hle12 : ρ {(m₁, x₀)} + ρ {(m₂, x₀)} ≤ ρ.snd {x₀} :=
    add_singleton_le_snd_pure pM f x₀ hm_ne
  have hsnd_ne : ρ.snd {x₀} ≠ 0 :=
    (h1_pos.trans_le (le_self_add.trans hle12)).ne'
  obtain ⟨m, hm⟩ := hdet x₀ hsnd_ne
  by_cases hm1 : m = m₁
  · subst hm1
    have hlt : ρ {(m, x₀)} < ρ {(m, x₀)} + ρ {(m₂, x₀)} :=
      ENNReal.lt_add_right (h1 ▸ pM.apply_ne_top m) h2_pos.ne'
    exact lt_irrefl _ ((hlt.trans_le hle12).trans_eq hm.symm)
  · have hle_m1 : ρ {(m, x₀)} + ρ {(m₁, x₀)} ≤ ρ.snd {x₀} :=
      add_singleton_le_snd_pure pM f x₀ hm1
    have hm_top : ρ {(m, x₀)} ≠ ⊤ := by
      rw [joint_pure_singleton]
      exact ENNReal.mul_ne_top (pM.apply_ne_top m) ((PMF.pure (f m)).apply_ne_top x₀)
    have hlt : ρ {(m, x₀)} < ρ {(m, x₀)} + ρ {(m₁, x₀)} :=
      ENNReal.lt_add_right hm_top h1_pos.ne'
    exact lt_irrefl _ ((hlt.trans_le hle_m1).trans_eq hm.symm)

/-- Under a cross-language collision $f(m_1) = f(m_2) = x_0$ between two source messages with
distinct reference interpretations $\tau(m_1) \neq \tau(m_2)$ in the receiver vocabulary
$\mathcal{M}_r$, every deterministic receiver decoder $g : \mathcal{X} \to \mathcal{M}_r$ incurs
Bayes $0$-$1$ semantic error at least $\min(p(m_1), p(m_2)) > 0$. -/
theorem cross_vocab_bayes_error_lower_bound {Mt Mr X : Type*} [Fintype Mt] [DecidableEq Mr]
    {pM : PMF Mt} {f : Mt → X} {refTrans : Mt → Mr} {m₁ m₂ : Mt} {x₀ : X}
    (href_ne : refTrans m₁ ≠ refTrans m₂) (hm₁ : m₁ ∈ pM.support) (hm₂ : m₂ ∈ pM.support)
    (hf₁ : f m₁ = x₀) (hf₂ : f m₂ = x₀) (g : X → Mr) :
    0 < min (pM m₁).toReal (pM m₂).toReal ∧
      min (pM m₁).toReal (pM m₂).toReal ≤
        ∑ m : Mt, (pM m).toReal * (if g (f m) ≠ refTrans m then 1 else 0) := by
  have hp1 : 0 < (pM m₁).toReal :=
    ENNReal.toReal_pos ((pM.mem_support_iff m₁).mp hm₁) (pM.apply_ne_top m₁)
  have hp2 : 0 < (pM m₂).toReal :=
    ENNReal.toReal_pos ((pM.mem_support_iff m₂).mp hm₂) (pM.apply_ne_top m₂)
  refine ⟨lt_min hp1 hp2, ?_⟩
  have hterm_nonneg :
      ∀ m : Mt, 0 ≤ (pM m).toReal * (if g (f m) ≠ refTrans m then (1 : ℝ) else 0) :=
    fun m ↦ mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)
  by_cases hg1 : g x₀ = refTrans m₁
  · have hg2 : g (f m₂) ≠ refTrans m₂ := by
      rw [hf₂, hg1]
      exact href_ne
    have hsingle :
        (pM m₂).toReal * (if g (f m₂) ≠ refTrans m₂ then (1 : ℝ) else 0) ≤
          ∑ m : Mt, (pM m).toReal * (if g (f m) ≠ refTrans m then 1 else 0) :=
      Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) (Finset.mem_univ m₂)
    split_ifs at hsingle
    rw [mul_one] at hsingle
    exact (min_le_right _ _).trans hsingle
  · have hg1' : g (f m₁) ≠ refTrans m₁ := by
      rw [hf₁]
      exact hg1
    have hsingle :
        (pM m₁).toReal * (if g (f m₁) ≠ refTrans m₁ then (1 : ℝ) else 0) ≤
          ∑ m : Mt, (pM m).toReal * (if g (f m) ≠ refTrans m then 1 else 0) :=
      Finset.single_le_sum (fun m _ ↦ hterm_nonneg m) (Finset.mem_univ m₁)
    split_ifs at hsingle
    rw [mul_one] at hsingle
    exact (min_le_left _ _).trans hsingle

/-- Bayes $0$-$1$ decoding error lower bound for any deterministic decoder $g : \mathcal{X} \to
\mathcal{M}_t$ when two distinct messages $m_1 \neq m_2$ in `pM.support` collide under $f$. -/
theorem bayes_error_lower_bound_of_collision {Mt X : Type*} [Fintype Mt] [DecidableEq Mt]
    {pM : PMF Mt} {f : Mt → X} {m₁ m₂ : Mt} {x₀ : X}
    (hm_ne : m₁ ≠ m₂) (hm₁ : m₁ ∈ pM.support) (hm₂ : m₂ ∈ pM.support)
    (hf₁ : f m₁ = x₀) (hf₂ : f m₂ = x₀) (g : X → Mt) :
    0 < min (pM m₁).toReal (pM m₂).toReal ∧
      min (pM m₁).toReal (pM m₂).toReal ≤
        ∑ m : Mt, (pM m).toReal * (if g (f m) ≠ m then 1 else 0) :=
  cross_vocab_bayes_error_lower_bound (refTrans := id) hm_ne hm₁ hm₂ hf₁ hf₂ g

/-- When the receiver vocabulary $\mathcal{M}_r$ has strictly smaller cardinality than the source
vocabulary $\mathcal{M}_t$, every deterministic cross-language map $f : \mathcal{M}_t \to
\mathcal{M}_r$ induces a collision and strictly positive semantic ambiguity for any full-support
source distribution. -/
theorem exists_collision_and_pos_ambiguity_of_card_lt {Mt Mr : Type*} [Fintype Mt] [Fintype Mr]
    [MeasurableSpace Mt] [MeasurableSingletonClass Mt] [MeasurableSpace Mr]
    [MeasurableSingletonClass Mr] (hcard : Fintype.card Mr < Fintype.card Mt)
    {pM : PMF Mt} (hsupp : pM.support = Set.univ) (f : Mt → Mr) :
    (∃ m₁ m₂ : Mt, m₁ ≠ m₂ ∧ f m₁ = f m₂) ∧
      0 < InformationTheory.condEntropyReal
        ((InformationTheory.channelJointPMF pM (fun m ↦ PMF.pure (f m))).toMeasure) := by
  obtain ⟨m₁, m₂, hm_ne, hf_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨⟨m₁, m₂, hm_ne, hf_eq⟩, ?_⟩
  have hm₁ : m₁ ∈ pM.support := by simp [hsupp]
  have hm₂ : m₂ ∈ pM.support := by simp [hsupp]
  exact condEntropyReal_channelJointPMF_pure_pos hm_ne hm₁ hm₂ rfl hf_eq.symm

end LanguageMismatch

end Papers.arxiv_2110_08049
