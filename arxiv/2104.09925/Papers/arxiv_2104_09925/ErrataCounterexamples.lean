module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Rosen, Adnan M. Abu-Mahfouz, Ling
   Cheng, "A Note on Slepian-Wolf Bounds for Several Node Grouping Configurations",
   arXiv:2104.09925 (v1), https://arxiv.org/abs/2104.09925. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_09925.SectionVBits

/-!
# Printed Disjoint-Grouping Bounds and Binary Unachievability Counterexamples

Formal definitions of the literal printed multiplicative expressions in Theorem 4
(``, eq. (12)) and Lemma 2 (``,
eq. (14)) of Rosen, Abu-Mahfouz, and Cheng (`arXiv:2104.09925v1`), together with unachievability
witnesses on a four-node, two-group correlated binary sensor system (`Bool`) showing that the
printed multiplicative values fall strictly below every Slepian–Wolf admissible total rate
(`exists_printedDisjointProductBound_counterexample`,
`exists_printedDisjointProductBoundBits_counterexample`).

For direct refutations of the literal `≥` inequality (constructing an admissible rate allocation
with `totalRate R < printed`), see `Papers/arxiv_2104_09925/ErrataDirectRefutations.lean`.

## Main declarations

- `printedDisjointProductBound`, `printedDisjointProductBoundBits`,
  `printedDisjointMarkovProductBound`, `printedDisjointMarkovProductBoundBits`.
- `pair_condEntropy_sum_eq`,
  `exists_printedDisjointProductBound_counterexample`,
  `exists_printedDisjointProductBoundBits_counterexample`.

## Source correspondence

In `bounds_paper.tex` (`arXiv:2104.09925v1`), Section V
(``):
- Theorem 4 (``, eq. (12)) and Lemma 2
  (``, eq. (14)) literal printed multiplicative expressions and
  binary unachievability witnesses:
  `printedDisjointProductBound`, `printedDisjointProductBoundBits`,
  `printedDisjointMarkovProductBound`, `printedDisjointMarkovProductBoundBits`,
  `exists_printedDisjointProductBound_counterexample`,
  `exists_printedDisjointProductBoundBits_counterexample`.

## Formalization Notes

In `arXiv:2104.09925v1`, the displayed formulas in Theorem 4 (``,
eq. (12)) and Lemma 2 (``, eq. (14)) omit the `+` sign between
$H(X_{i,1})$ and $\sum_{j=2}^{|T_i|} H(X_{i,j} \mid \dots)$, printing a product within each group
summand even though equation (13) in the proof of Theorem 4 writes the per-group bound additively as
$H(X_{i,1}) + \sum_{j=2}^{|T_i|} H(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})$.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Function
open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability

namespace Papers.arxiv_2104_09925

/-! ### 1. Literal printed multiplicative expressions (Theorem 4 & Lemma 2) -/

/-- Literal printed multiplicative expression
$\sum_{i=1}^k H_{P,\mathbb{R}}(X_{i,1}) \cdot \sum_{j=2}^{|T_i|}
H_{P,\mathbb{R}}(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})$ in natural-logarithm units (nats). -/
def printedDisjointProductBound {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*}
    [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m)
    (P : Measure Ω) (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVReal (groupSources X (T i) j)
          (coordBlock (groupSources X (T i)) (Finset.Iio j)) P

/-- Definitional unfolding of `printedDisjointProductBound`. -/
lemma printedDisjointProductBound_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointProductBound X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P := by rfl

/-- Evaluation of `printedDisjointProductBound`. -/
@[simp, grind =] theorem printedDisjointProductBound_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointProductBound X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P := by rfl

/-- Literal printed multiplicative expression
$\sum_{i=1}^k H_{P,\mathrm{bits}}(X_{i,1}) \cdot \sum_{j=2}^{|T_i|}
H_{P,\mathrm{bits}}(X_{i,j} \mid X_{i,j-1}, \dots, X_{i,1})$ in base-2 bits. -/
def printedDisjointProductBoundBits {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVBits (groupSources X (T i) j)
          (coordBlock (groupSources X (T i)) (Finset.Iio j)) P

/-- Definitional unfolding of `printedDisjointProductBoundBits`. -/
lemma printedDisjointProductBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointProductBoundBits X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P := by rfl

/-- Evaluation of `printedDisjointProductBoundBits`. -/
@[simp, grind =] theorem printedDisjointProductBoundBits_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointProductBoundBits X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (coordBlock (groupSources X (T i)) (Finset.Iio j)) P := by rfl

/-- Literal printed multiplicative Markov expression
$\sum_{i=1}^k H_{P,\mathbb{R}}(X_{i,1}) \cdot \sum_{j=2}^{|T_i|}
H_{P,\mathbb{R}}(X_{i,j} \mid X_{i,j-1})$ in natural-logarithm units (nats). -/
def printedDisjointMarkovProductBound {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVReal (groupSources X (T i) j)
          (groupSources X (T i) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P

/-- Definitional unfolding of `printedDisjointMarkovProductBound`. -/
lemma printedDisjointMarkovProductBound_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointMarkovProductBound X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by rfl

/-- Evaluation of `printedDisjointMarkovProductBound`. -/
@[simp, grind =] theorem printedDisjointMarkovProductBound_apply {Ω : Type*} [MeasurableSpace Ω]
    {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointMarkovProductBound X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVReal (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVReal (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by rfl

/-- Literal printed multiplicative Markov expression
$\sum_{i=1}^k H_{P,\mathrm{bits}}(X_{i,1}) \cdot \sum_{j=2}^{|T_i|}
H_{P,\mathrm{bits}}(X_{i,j} \mid X_{i,j-1})$ in base-2 bits. -/
def printedDisjointMarkovProductBoundBits {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) : ℝ :=
  ∑ i : Fin k,
    shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
      ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
        condEntropyRVBits (groupSources X (T i) j)
          (groupSources X (T i) ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P

/-- Definitional unfolding of `printedDisjointMarkovProductBoundBits`. -/
lemma printedDisjointMarkovProductBoundBits_def {Ω : Type*} [MeasurableSpace Ω] {N k : ℕ}
    {α : Fin N → Type*} [∀ m, Fintype (α m)] [∀ m, MeasurableSpace (α m)]
    (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω) (T : Fin k → Finset (Fin N))
    (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointMarkovProductBoundBits X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by rfl

/-- Evaluation of `printedDisjointMarkovProductBoundBits`. -/
@[simp, grind =] theorem printedDisjointMarkovProductBoundBits_apply {Ω : Type*}
    [MeasurableSpace Ω] {N k : ℕ} {α : Fin N → Type*} [∀ m, Fintype (α m)]
    [∀ m, MeasurableSpace (α m)] (X : ∀ m : Fin N, Ω → α m) (P : Measure Ω)
    (T : Fin k → Finset (Fin N)) (hT : ∀ i : Fin k, (T i).Nonempty) :
    printedDisjointMarkovProductBoundBits X P T hT =
      ∑ i : Fin k,
        shannonEntropyRVBits (groupSources X (T i) ⟨0, (T i).card_pos.mpr (hT i)⟩) P *
          ∑ j ∈ Finset.univ.erase (⟨0, (T i).card_pos.mpr (hT i)⟩ : Fin (T i).card),
            condEntropyRVBits (groupSources X (T i) j)
              (groupSources X (T i)
                ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P := by rfl

/-! ### 2. Two-node group decomposition and binary unachievability counterexamples -/

private lemma groupNodeIndex_pair_eq {N : ℕ} {T : Finset (Fin N)} {a b : Fin N}
    (hab : a < b) (hT : T = {a, b}) (h0 : 0 < T.card) (h1 : 1 < T.card) :
    groupNodeIndex T ⟨0, h0⟩ = a ∧ groupNodeIndex T ⟨1, h1⟩ = b := by
  have hm0 : groupNodeIndex T ⟨0, h0⟩ ∈ ({a, b} : Finset (Fin N)) :=
    hT ▸ groupNodeIndex_mem T ⟨0, h0⟩
  have hm1 : groupNodeIndex T ⟨1, h1⟩ ∈ ({a, b} : Finset (Fin N)) :=
    hT ▸ groupNodeIndex_mem T ⟨1, h1⟩
  have hlt : groupNodeIndex T ⟨0, h0⟩ < groupNodeIndex T ⟨1, h1⟩ :=
    groupNodeIndex_strictMono T (Fin.mk_lt_mk.mpr zero_lt_one)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0a | h0b <;> rcases hm1 with h1a | h1b
  · exfalso; rw [h0a, h1a] at hlt; exact lt_irrefl _ hlt
  · exact ⟨h0a, h1b⟩
  · exfalso; rw [h0b, h1a] at hlt; exact lt_asymm hab hlt
  · exfalso; rw [h0b, h1b] at hlt; exact lt_irrefl _ hlt

private lemma shannonEntropyRVReal_bool_le_one {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P] (hU : Measurable U) :
    shannonEntropyRVReal U P ≤ 1 := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hle : shannonEntropyRVReal U P ≤ Real.log (Fintype.card Bool) := by
    rw [shannonEntropyRVReal_def]
    exact shannonEntropyReal_le_log_card (P.map U)
  rw [Fintype.card_bool, Nat.cast_ofNat] at hle
  have hlog2_lt : Real.log 2 < 1 :=
    (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  linarith

private lemma shannonEntropyRVBits_bool_le_one {Ω : Type*} [MeasurableSpace Ω]
    {U : Ω → Bool} {P : Measure Ω} [IsProbabilityMeasure P] (hU : Measurable U) :
    shannonEntropyRVBits U P ≤ 1 := by
  have : IsProbabilityMeasure (P.map U) :=
    (Measure.isProbabilityMeasure_map_iff hU.aemeasurable).mpr inferInstance
  have hle : shannonEntropyRVReal U P ≤ Real.log 2 := by
    have h := shannonEntropyReal_le_log_card (P.map U)
    rw [Fintype.card_bool, Nat.cast_ofNat] at h
    rwa [shannonEntropyRVReal_def]
  rw [shannonEntropyRVBits_apply]
  exact (inv_mul_le_iff₀ (Real.log_pos one_lt_two)).mpr (by linarith)

private lemma shannonEntropyRVReal_pos_of_mutualInfoRV_pos {Ω α β : Type*} [MeasurableSpace Ω]
    [Fintype α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    {U : Ω → α} {V : Ω → β} {P : Measure Ω} [IsProbabilityMeasure P]
    (hU : Measurable U) (hV : Measurable V) (hmi : 0 < (mutualInfoRV U V P).toReal) :
    0 < shannonEntropyRVReal U P := by
  let _ := Fintype.ofFinite β
  rw [toReal_mutualInfoRV_eq_sub_condEntropyRVReal hU.aemeasurable hV.aemeasurable] at hmi
  linarith [condEntropyRVReal_nonneg U V P]

/-- Decomposition of initial node entropy and conditional entropy sums on a two-node group
`S = {a, b}` with `a < b`. -/
theorem pair_condEntropy_sum_eq {Ω γ : Type*} [MeasurableSpace Ω]
    [Fintype γ] [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (X : ∀ _ : Fin 4, Ω → γ) (P : Measure Ω) (hX : ∀ m, Measurable (X m))
    {S : Finset (Fin 4)} {a b : Fin 4} (hab : a < b) (hS : S = {a, b}) (hne : S.Nonempty) :
    shannonEntropyRVReal (groupSources X S ⟨0, S.card_pos.mpr hne⟩) P =
        shannonEntropyRVReal (X a) P ∧
      (∑ j ∈ Finset.univ.erase (⟨0, S.card_pos.mpr hne⟩ : Fin S.card),
          condEntropyRVReal (groupSources X S j) (coordBlock (groupSources X S) (Finset.Iio j)) P) =
        condEntropyRVReal (X b) (X a) P ∧
      (∑ j ∈ Finset.univ.erase (⟨0, S.card_pos.mpr hne⟩ : Fin S.card),
          condEntropyRVReal (groupSources X S j)
            (groupSources X S ⟨j.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j.val 1) j.isLt⟩) P) =
        condEntropyRVReal (X b) (X a) P := by
  have hcard : S.card = 2 := by rw [hS, Finset.card_pair hab.ne]
  have h0 : 0 < S.card := by omega
  have h1 : 1 < S.card := by omega
  obtain ⟨hidx0, hidx1⟩ := groupNodeIndex_pair_eq hab hS h0 h1
  let j₀ : Fin S.card := ⟨0, h0⟩
  let j₁ : Fin S.card := ⟨1, h1⟩
  have hgs0 : groupSources X S j₀ = X a := by
    rw [groupSources_def, hidx0]
  have hgs1 : groupSources X S j₁ = X b := by
    rw [groupSources_def, hidx1]
  have herase : Finset.univ.erase j₀ = {j₁} := by
    ext j
    have hj : j.val < 2 := by rw [← hcard]; exact j.isLt
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, ne_eq,
      Fin.ext_iff]
    change j.val ≠ 0 ↔ j.val = 1
    omega
  have hiio : Finset.Iio j₁ = {j₀} := by
    ext j
    have hj : j.val < 2 := by rw [← hcard]; exact j.isLt
    simp only [Finset.mem_Iio, Finset.mem_singleton, Fin.lt_def, Fin.ext_iff]
    change j.val < 1 ↔ j.val = 0
    omega
  refine ⟨by rw [show (⟨0, S.card_pos.mpr hne⟩ : Fin S.card) = j₀ from rfl, hgs0], ?_, ?_⟩
  · rw [show (⟨0, S.card_pos.mpr hne⟩ : Fin S.card) = j₀ from rfl, herase, Finset.sum_singleton,
      hiio, condEntropyRVReal_coordBlock_singleton (groupSources X S) j₀
        (by rw [hgs1]; exact (hX b).aemeasurable)
        (by rw [hgs0]; exact (hX a).aemeasurable),
      hgs1, hgs0]
  · rw [show (⟨0, S.card_pos.mpr hne⟩ : Fin S.card) = j₀ from rfl, herase, Finset.sum_singleton]
    have hprev :
        (⟨j₁.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le j₁.val 1) j₁.isLt⟩ : Fin S.card) = j₀ :=
      rfl
    rw [hprev, hgs1, hgs0]

/-- **Unachievability counterexample to the literal printed multiplicative formulas in Theorem 4
and Lemma 2 (nats)**: on a four-node, two-group correlated binary sensor system `(P, X, T)` with
`T 0 = {0, 1}` and `T 1 = {2, 3}` satisfying `IsDisjointMarkovGrouping X P T`, strictly positive
within-group mutual information, and strictly positive within-group conditional entropies, the
literal printed multiplicative values `printedDisjointProductBound` and
`printedDisjointMarkovProductBound` are strictly smaller than the repaired additive bounds, so no
Slepian–Wolf admissible rate allocation achieves total rate at or below the printed value. -/
theorem exists_printedDisjointProductBound_counterexample :
    ∃ (P : Measure (Fin 4 × Fin 4)) (X : ∀ _ : Fin 4, Fin 4 × Fin 4 → Bool)
      (T : Fin 2 → Finset (Fin 4)) (hGM : IsDisjointMarkovGrouping X P T),
      IsProbabilityMeasure P ∧ (∀ m, Measurable (X m)) ∧
      T 0 = {0, 1} ∧ T 1 = {2, 3} ∧
      0 < (mutualInfoRV (X 0) (X 1) P).toReal ∧
      0 < (mutualInfoRV (X 2) (X 3) P).toReal ∧
      0 < condEntropyRVReal (X 1) (X 0) P ∧
      0 < condEntropyRVReal (X 3) (X 2) P ∧
      printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty <
        disjointTotalRateBound X P T hGM.isDisjointGrouping.nonempty ∧
      printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty <
        disjointMarkovTotalRateBound X P T hGM.isDisjointGrouping.nonempty ∧
      (∀ R : Fin 4 → ℝ, IsSlepianWolfAdmissible X P R →
        printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty < totalRate R) ∧
      (∀ R : Fin 4 → ℝ, IsSlepianWolfAdmissible X P R →
        printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty < totalRate R) := by
  obtain ⟨P, X, T, hP, hX, hT0, hT1, hGM, hmi01, hmi23, hce10, hce32⟩ :=
    exists_nontrivial_disjointMarkovGrouping_witness
  have hp0 := pair_condEntropy_sum_eq X P hX (by decide : (0 : Fin 4) < 1) hT0
    (hGM.isDisjointGrouping.nonempty 0)
  have hp1 := pair_condEntropy_sum_eq X P hX (by decide : (2 : Fin 4) < 3) hT1
    (hGM.isDisjointGrouping.nonempty 1)
  have ha0_pos : 0 < shannonEntropyRVReal (X 0) P :=
    shannonEntropyRVReal_pos_of_mutualInfoRV_pos (hX 0) (hX 1) hmi01
  have ha1_pos : 0 < shannonEntropyRVReal (X 2) P :=
    shannonEntropyRVReal_pos_of_mutualInfoRV_pos (hX 2) (hX 3) hmi23
  have ha0_le : shannonEntropyRVReal (X 0) P ≤ 1 := shannonEntropyRVReal_bool_le_one (hX 0)
  have ha1_le : shannonEntropyRVReal (X 2) P ≤ 1 := shannonEntropyRVReal_bool_le_one (hX 2)
  have hlt_disj :
      printedDisjointProductBound X P T hGM.isDisjointGrouping.nonempty <
        disjointTotalRateBound X P T hGM.isDisjointGrouping.nonempty := by
    rw [printedDisjointProductBound_apply, disjointTotalRateBound_apply, Fin.sum_univ_two,
      Fin.sum_univ_two, hp0.1, hp0.2.1, hp1.1, hp1.2.1]
    nlinarith
  have hlt_markov :
      printedDisjointMarkovProductBound X P T hGM.isDisjointGrouping.nonempty <
        disjointMarkovTotalRateBound X P T hGM.isDisjointGrouping.nonempty := by
    rw [printedDisjointMarkovProductBound_apply, disjointMarkovTotalRateBound_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, hp0.1, hp0.2.2, hp1.1, hp1.2.2]
    nlinarith
  refine ⟨P, X, T, hGM, hP, hX, hT0, hT1, hmi01, hmi23, hce10, hce32, hlt_disj, hlt_markov,
    fun R hR ↦ hlt_disj.trans_le
      (disjointTotalRateBound_le_totalRate X P hX T hGM.isDisjointGrouping R hR),
    fun R hR ↦ hlt_markov.trans_le
      (disjointMarkovTotalRateBound_le_totalRate X P hX T hGM R hR)⟩

/-- **Unachievability counterexample to the literal printed multiplicative formulas in Theorem 4
and Lemma 2 (base-2 bit-rate units)**: on the same four-node, two-group correlated binary sensor
system `(P, X, T)`, no base-2 Slepian–Wolf admissible rate allocation can achieve a total rate at
or below `printedDisjointProductBoundBits` or `printedDisjointMarkovProductBoundBits`. -/
theorem exists_printedDisjointProductBoundBits_counterexample :
    ∃ (P : Measure (Fin 4 × Fin 4)) (X : ∀ _ : Fin 4, Fin 4 × Fin 4 → Bool)
      (T : Fin 2 → Finset (Fin 4)) (hGM : IsDisjointMarkovGrouping X P T),
      IsProbabilityMeasure P ∧ (∀ m, Measurable (X m)) ∧
      T 0 = {0, 1} ∧ T 1 = {2, 3} ∧
      printedDisjointProductBoundBits X P T hGM.isDisjointGrouping.nonempty <
        disjointTotalRateBoundBits X P T hGM.isDisjointGrouping.nonempty ∧
      printedDisjointMarkovProductBoundBits X P T hGM.isDisjointGrouping.nonempty <
        disjointMarkovTotalRateBoundBits X P T hGM.isDisjointGrouping.nonempty ∧
      (∀ R : Fin 4 → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) →
        printedDisjointProductBoundBits X P T hGM.isDisjointGrouping.nonempty < totalRate R) ∧
      (∀ R : Fin 4 → ℝ, IsSlepianWolfAdmissible X P (Real.log 2 • R) →
        printedDisjointMarkovProductBoundBits X P T hGM.isDisjointGrouping.nonempty <
          totalRate R) := by
  obtain ⟨P, X, T, hP, hX, hT0, hT1, hGM, hmi01, hmi23, hce10, hce32⟩ :=
    exists_nontrivial_disjointMarkovGrouping_witness
  have hT := hGM.isDisjointGrouping.nonempty
  have hlog2 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr (Real.log_pos one_lt_two)
  have hp0 := pair_condEntropy_sum_eq X P hX (by decide : (0 : Fin 4) < 1) hT0 (hT 0)
  have hp1 := pair_condEntropy_sum_eq X P hX (by decide : (2 : Fin 4) < 3) hT1 (hT 1)
  have ha0_pos : 0 < shannonEntropyRVBits (X 0) P := by
    rw [shannonEntropyRVBits_apply]
    exact mul_pos hlog2 (shannonEntropyRVReal_pos_of_mutualInfoRV_pos (hX 0) (hX 1) hmi01)
  have ha1_pos : 0 < shannonEntropyRVBits (X 2) P := by
    rw [shannonEntropyRVBits_apply]
    exact mul_pos hlog2 (shannonEntropyRVReal_pos_of_mutualInfoRV_pos (hX 2) (hX 3) hmi23)
  have ha0_le : shannonEntropyRVBits (X 0) P ≤ 1 := shannonEntropyRVBits_bool_le_one (hX 0)
  have ha1_le : shannonEntropyRVBits (X 2) P ≤ 1 := shannonEntropyRVBits_bool_le_one (hX 2)
  have hb0_pos : 0 < (Real.log 2)⁻¹ * condEntropyRVReal (X 1) (X 0) P := mul_pos hlog2 hce10
  have hb1_pos : 0 < (Real.log 2)⁻¹ * condEntropyRVReal (X 3) (X 2) P := mul_pos hlog2 hce32
  have hlt_disj :
      printedDisjointProductBoundBits X P T hT < disjointTotalRateBoundBits X P T hT := by
    simp only [printedDisjointProductBoundBits_apply, disjointTotalRateBoundBits_apply,
      condEntropyRVBits_apply, ← Finset.mul_sum]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp0.2.1, hp1.2.1]
    simp only [shannonEntropyRVBits_apply]
    rw [hp0.1, hp1.1]
    simp only [← shannonEntropyRVBits_apply]
    nlinarith
  have hlt_markov :
      printedDisjointMarkovProductBoundBits X P T hT <
        disjointMarkovTotalRateBoundBits X P T hT := by
    simp only [printedDisjointMarkovProductBoundBits_apply,
      disjointMarkovTotalRateBoundBits_apply, condEntropyRVBits_apply, ← Finset.mul_sum]
    rw [Fin.sum_univ_two, Fin.sum_univ_two, hp0.2.2, hp1.2.2]
    simp only [shannonEntropyRVBits_apply]
    rw [hp0.1, hp1.1]
    simp only [← shannonEntropyRVBits_apply]
    nlinarith
  refine ⟨P, X, T, hGM, hP, hX, hT0, hT1, hlt_disj, hlt_markov,
    fun R hR ↦ hlt_disj.trans_le
      (disjointTotalRateBoundBits_le_totalRate X P hX T hGM.isDisjointGrouping R hR),
    fun R hR ↦ hlt_markov.trans_le
      (disjointMarkovTotalRateBoundBits_le_totalRate X P hX T hGM R hR)⟩

end Papers.arxiv_2104_09925

end
