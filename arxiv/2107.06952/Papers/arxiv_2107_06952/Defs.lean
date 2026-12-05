module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reed Phillips, A. J. Hildebrand, "The
   Number of Optimal Strategies in the Penney-Ante Game", arXiv:2107.06952,
   https://arxiv.org/abs/2107.06952. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.ENat.Lattice
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Core Definitions for the Penney-Ante Game and Conway Numbers

This module defines binary head/tail words (`Fin n → Bool`, with `true` for heads $H$ and `false`
for tails $T$), Conway correlation numbers and autocorrelations, the fair coin-flip probability
space on `ℕ → Bool`, winning probabilities and odds in both the standard and flipped Penney-Ante
games, optimal strategy counts `optStratCount` ($c_n$) and `csirikCoreCount` ($c_m^*$), and
optimal-versus-random strategy probabilities `pOptOpt`, `pRandOpt`, and `pOptRand`.

## Main declarations

- `conwayMatch`, `conwayDelta`, `conwayNumber`, `autocorrelation`: Conway correlation bits,
  Conway number $C(A, B)$, and autocorrelation $C(A, A)$, plus bounds and the worked example
  $C(HHTHT, HTHTT) = 10$.
- `fairCoinMeasure`, `appearsAt`, `firstOccurrence`, `appearsBefore`, `penneyAnteWinProb`,
  `penneyAnteOdds`: fair coin-flip model on `ℕ → Bool` and pairwise winning probabilities/odds.
- `playerIWorstWinProb`, `IsOptimalPlayerIStrategy`, `optimalStrategiesI`, `optStratCount`,
  `csirikCoreCount`, `playerIIBestWinProb`, `IsBestResponseII`, `pOptOpt`, `pRandOpt`, `pOptRand`:
  optimal strategy sets, $c_n$, $c_m^*$, and strategy comparison quantities.
- `flippedWinProb`, `flippedOdds`, `flippedWorstWinProb`, `IsOptimalFlippedPlayerIStrategy`,
  `IsFlippedBestResponseII`: flipped Penney-Ante game definitions.

## Source correspondence

Corresponds to `penney-ante-final.tex` (`arXiv:2107.06952`):
- ``: Penney-Ante game setup, `optStratCount` ($c_n$), `pOptOpt`, etc.
- ``, ``, ``:
  `conwayMatch`, `conwayDelta`, `conwayNumber`, `autocorrelation`, and basic bounds.
- Example 2.2 (`penney-ante-final.tex:683-739`): `example_conwayNumber_HHTHT_HTHTT`.
- ``: `IsCsirikCore`, `csirikCoreCount` ($c_m^*$).
- ``: `flippedWinProb`, `flippedOdds`, `flippedWorstWinProb`,
  `IsOptimalFlippedPlayerIStrategy`.
- ``: `pOptOpt`, `pRandOpt`, `pOptRand`, `IsFlippedBestResponseII`.

## Formalization Notes

None in the definitions themselves; discrepancies in lemmas and numerical values are documented
in `README.md#formalization-notes`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2107_06952

section ConwayNumbers

/-- Overlap match predicate at 0-based shift `i : Fin n` between length-`n` words `A` and `B`:
the last `n - i` bits of `A` equal the first `n - i` bits of `B`. -/
def conwayMatch {n : ℕ} (A B : Fin n → Bool) (i : Fin n) : Prop :=
  ∀ j : Fin (n - i.1), A ⟨i.1 + j.1, by omega⟩ = B ⟨j.1, by omega⟩

/-- Definitional expansion of `conwayMatch`. -/
lemma conwayMatch_def {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayMatch A B i = ∀ j : Fin (n - i.1), A ⟨i.1 + j.1, by omega⟩ = B ⟨j.1, by omega⟩ := by
  rfl

/-- Characterization of `conwayMatch`. -/
lemma conwayMatch_iff {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayMatch A B i ↔ ∀ j : Fin (n - i.1), A ⟨i.1 + j.1, by omega⟩ = B ⟨j.1, by omega⟩ := by
  rfl

/-- Decidability of `conwayMatch`. -/
instance instDecidableConwayMatch {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    Decidable (conwayMatch A B i) := by
  rw [conwayMatch_def]
  exact inferInstanceAs
    (Decidable (∀ j : Fin (n - i.1), A ⟨i.1 + j.1, by omega⟩ = B ⟨j.1, by omega⟩))

/-- The `i`-th Conway correlation bit (`1` if `conwayMatch A B i`, `0` otherwise). -/
def conwayDelta {n : ℕ} (A B : Fin n → Bool) (i : Fin n) : ℕ :=
  if conwayMatch A B i then 1 else 0

/-- Definitional expansion of `conwayDelta`. -/
lemma conwayDelta_def {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayDelta A B i = if conwayMatch A B i then 1 else 0 := by rfl

/-- Evaluation of `conwayDelta` in terms of `conwayMatch`. -/
lemma conwayDelta_eq_ite {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayDelta A B i = if conwayMatch A B i then 1 else 0 := by rfl

/-- `conwayDelta` is always `0` or `1`. -/
lemma conwayDelta_le_one {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayDelta A B i ≤ 1 := by
  rw [conwayDelta_def]
  split_ifs <;> omega

/-- `conwayDelta A B i = 1` iff `conwayMatch A B i`. -/
@[simp]
lemma conwayDelta_eq_one_iff {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayDelta A B i = 1 ↔ conwayMatch A B i := by
  rw [conwayDelta_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false not_false h

/-- `conwayDelta A B i = 0` iff `¬ conwayMatch A B i`. -/
@[simp]
lemma conwayDelta_eq_zero_iff {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayDelta A B i = 0 ↔ ¬ conwayMatch A B i := by
  rw [conwayDelta_def]
  split_ifs with h
  · exact iff_of_false not_false (not_not.mpr h)
  · exact iff_of_true rfl h

/-- The **Conway number** (or correlation) $C(A, B) = \sum_{i=0}^{n-1} \delta_i 2^{n-1-i}$
associated to two binary strings `A, B : Fin n → Bool`. -/
def conwayNumber {n : ℕ} (A B : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, conwayDelta A B i * 2 ^ (n - 1 - i.1)

/-- Definitional expansion of `conwayNumber`. -/
lemma conwayNumber_def {n : ℕ} (A B : Fin n → Bool) :
    conwayNumber A B = ∑ i : Fin n, conwayDelta A B i * 2 ^ (n - 1 - i.1) := by rfl

/-- The **autocorrelation** $C(A, A)$ of a binary string `A : Fin n → Bool`. -/
def autocorrelation {n : ℕ} (A : Fin n → Bool) : ℕ :=
  conwayNumber A A

/-- Definitional expansion of `autocorrelation`. -/
lemma autocorrelation_def {n : ℕ} (A : Fin n → Bool) :
    autocorrelation A = conwayNumber A A := by rfl

/-- Matching at index `0` (`n ≥ 1`) holds if and only if `A = B`. -/
@[simp]
lemma conwayMatch_zero_iff {n : ℕ} (hn : 1 ≤ n) (A B : Fin n → Bool) :
    conwayMatch A B ⟨0, hn⟩ ↔ A = B := by
  rw [conwayMatch_iff]
  constructor
  · intro h
    ext j
    have hj := h ⟨j.1, by dsimp; omega⟩
    exact (congrArg A (Fin.ext (by dsimp; omega))).symm.trans hj
  · intro h j
    subst h
    exact congrArg A (Fin.ext (by dsimp; omega))

/-- `conwayMatch` is invariant under bitwise Boolean negation `not`. -/
@[simp]
lemma conwayMatch_comp_not {n : ℕ} (A B : Fin n → Bool) (i : Fin n) :
    conwayMatch (not ∘ A) (not ∘ B) i ↔ conwayMatch A B i := by
  simp [conwayMatch_iff, Function.comp_apply]

/-- `conwayNumber` is invariant under bitwise Boolean negation `not`. -/
@[simp]
lemma conwayNumber_comp_not {n : ℕ} (A B : Fin n → Bool) :
    conwayNumber (not ∘ A) (not ∘ B) = conwayNumber A B := by
  simp [conwayNumber_def, conwayDelta_def]

/-- `autocorrelation` is invariant under bitwise Boolean negation `not`. -/
@[simp]
lemma autocorrelation_comp_not {n : ℕ} (A : Fin n → Bool) :
    autocorrelation (not ∘ A) = autocorrelation A :=
  conwayNumber_comp_not A A

/-- Upper bound `∑ i ∈ s, 2 ^ (n - 1 - i.1) < 2 ^ n` via subset of `Finset.range n`. -/
private lemma sum_pow_two_lt {n : ℕ} (s : Finset (Fin n)) :
    ∑ i ∈ s, 2 ^ (n - 1 - i.1) ≤ ∑ k ∈ Finset.range n, 2 ^ k := by
  have himg : ∑ i ∈ s, 2 ^ (n - 1 - i.1) =
      ∑ k ∈ s.image (fun i : Fin n ↦ n - 1 - i.1), 2 ^ k := by
    rw [Finset.sum_image]
    intro x _ y _ hxy
    dsimp at hxy
    ext
    omega
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨i, _, rfl⟩
  rw [Finset.mem_range]
  omega

/-- Every Conway number of length-`n` words is strictly less than `2 ^ n`. -/
lemma conwayNumber_lt_two_pow {n : ℕ} (A B : Fin n → Bool) :
    conwayNumber A B < 2 ^ n := by
  rw [conwayNumber_def]
  calc ∑ i : Fin n, conwayDelta A B i * 2 ^ (n - 1 - i.1)
      ≤ ∑ i : Fin n, 2 ^ (n - 1 - i.1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := conwayDelta_le_one A B i
        nlinarith [Nat.one_le_two_pow (n := n - 1 - i.1)]
    _ ≤ ∑ k ∈ Finset.range n, 2 ^ k := sum_pow_two_lt Finset.univ
    _ < 2 ^ n := by
        rw [Nat.geomSum_eq (by norm_num : 1 < 2)]
        simp only [Nat.reduceSub, Nat.div_one]
        exact Nat.sub_lt (Nat.two_pow_pos n) Nat.zero_lt_one

/-- For distinct words `A ≠ B` of length `n ≥ 1`, `conwayNumber A B < 2 ^ (n - 1)`. -/
lemma conwayNumber_lt_two_pow_pred {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    conwayNumber A B < 2 ^ (n - 1) := by
  rw [conwayNumber_def]
  have h0 : conwayDelta A B ⟨0, hn⟩ = 0 := by
    rw [conwayDelta_eq_zero_iff, conwayMatch_zero_iff hn]
    exact hne
  have hsplit : ∑ i : Fin n, conwayDelta A B i * 2 ^ (n - 1 - i.1) =
      ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), conwayDelta A B i * 2 ^ (n - 1 - i.1) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun i : Fin n ↦ conwayDelta A B i * 2 ^ (n - 1 - i.1))
      (Finset.mem_univ (⟨0, hn⟩ : Fin n)), h0, zero_mul, zero_add]
  rw [hsplit]
  calc ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), conwayDelta A B i * 2 ^ (n - 1 - i.1)
      ≤ ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), 2 ^ (n - 1 - i.1) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have h := conwayDelta_le_one A B i
        nlinarith [Nat.one_le_two_pow (n := n - 1 - i.1)]
    _ ≤ ∑ k ∈ Finset.range (n - 1), 2 ^ k := by
        have himg : ∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), 2 ^ (n - 1 - i.1) =
            ∑ k ∈ (Finset.univ.erase (⟨0, hn⟩ : Fin n)).image (fun i : Fin n ↦ n - 1 - i.1),
              2 ^ k := by
          rw [Finset.sum_image]
          intro x _ y _ hxy
          dsimp at hxy
          ext
          omega
        rw [himg]
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
        intro k hk
        rcases Finset.mem_image.mp hk with ⟨i, hi, rfl⟩
        have hine : i ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hi).1
        have hipos : 0 < i.1 := Nat.pos_of_ne_zero fun hzero ↦ hine (Fin.ext hzero)
        rw [Finset.mem_range]
        omega
    _ < 2 ^ (n - 1) := by
        rw [Nat.geomSum_eq (by norm_num : 1 < 2)]
        simp only [Nat.reduceSub, Nat.div_one]
        exact Nat.sub_lt (Nat.two_pow_pos (n - 1)) Nat.zero_lt_one

/-- For `n ≥ 1`, every string `A : Fin n → Bool` has `2 ^ (n - 1) ≤ autocorrelation A`. -/
lemma two_pow_pred_le_autocorrelation {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    2 ^ (n - 1) ≤ autocorrelation A := by
  rw [autocorrelation_def, conwayNumber_def]
  have h0 : conwayDelta A A ⟨0, hn⟩ = 1 := by
    rw [conwayDelta_eq_one_iff, conwayMatch_zero_iff hn]
  rw [← Finset.add_sum_erase Finset.univ (fun i : Fin n ↦ conwayDelta A A i * 2 ^ (n - 1 - i.1))
    (Finset.mem_univ ⟨0, hn⟩), h0, one_mul]
  simpa only [Fin.val_mk, Nat.sub_zero] using Nat.le_add_right (2 ^ (n - 1 - 0))
    (∑ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n), conwayDelta A A i * 2 ^ (n - 1 - i.1))

/-- Every autocorrelation is strictly less than `2 ^ n`. -/
lemma autocorrelation_lt_two_pow {n : ℕ} (A : Fin n → Bool) :
    autocorrelation A < 2 ^ n :=
  conwayNumber_lt_two_pow A A

/-- For distinct strings `A ≠ B` of length `n ≥ 1`, `conwayNumber A B < autocorrelation A`. -/
lemma conwayNumber_lt_autocorrelation {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : A ≠ B) :
    conwayNumber A B < autocorrelation A :=
  (conwayNumber_lt_two_pow_pred hn hne).trans_le (two_pow_pred_le_autocorrelation hn A)

/-- Worked Conway number example: $C(HHTHT, HTHTT) = 10$. -/
theorem example_conwayNumber_HHTHT_HTHTT :
    conwayNumber ![true, true, false, true, false] ![true, false, true, false, false] = 10 := by
  decide

end ConwayNumbers

section PenneyAnteGame

/-- The uniform fair-coin measure on `Bool`: `Ber(true, false, 1/2)`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩

/-- Definitional expansion of `fairBoolMeasure`. -/
lemma fairBoolMeasure_def :
    fairBoolMeasure =
      ProbabilityTheory.bernoulliMeasure true false ⟨(1 / 2 : ℝ), by norm_num⟩ := by
  rfl

/-- `fairBoolMeasure` is a probability measure. -/
instance instIsProbabilityMeasureFairBoolMeasure : IsProbabilityMeasure fairBoolMeasure := by
  rw [fairBoolMeasure_def]
  infer_instance

/-- Every singleton `{b}` has `fairBoolMeasure` equal to `2⁻¹`. -/
@[simp]
lemma fairBoolMeasure_singleton (b : Bool) : fairBoolMeasure {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairBoolMeasure_def]
  have h2 : (2 : ℝ≥0∞)⁻¹ = ((2⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_inv (by norm_num)]
    norm_cast
  cases b
  · rw [bernoulliMeasure_apply_of_notMem_of_mem _ (MeasurableSet.singleton false)
      (by simp) (by simp), h2, ENNReal.coe_inj]
    ext
    simp [unitInterval.symm]
    norm_num
  · rw [bernoulliMeasure_apply_of_mem_of_notMem _ (MeasurableSet.singleton true)
      (by simp) (by simp), h2, ENNReal.coe_inj]
    ext
    norm_num

/-- The i.i.d. fair coin-flip product probability measure on infinite sequences `ℕ → Bool`. -/
noncomputable def fairCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure)

/-- Definitional expansion of `fairCoinMeasure`. -/
lemma fairCoinMeasure_def :
    fairCoinMeasure = Measure.infinitePi (fun _ : ℕ ↦ fairBoolMeasure) := by rfl

/-- `fairCoinMeasure` is a probability measure on `ℕ → Bool`. -/
instance instIsProbabilityMeasureFairCoinMeasure : IsProbabilityMeasure fairCoinMeasure := by
  rw [fairCoinMeasure_def]
  infer_instance

/-- Word `A : Fin n → Bool` appears in `ω : ℕ → Bool` starting at position `t : ℕ`. -/
def appearsAt (ω : ℕ → Bool) {n : ℕ} (A : Fin n → Bool) (t : ℕ) : Prop :=
  ∀ j : Fin n, ω (t + j.1) = A j

/-- Definitional expansion of `appearsAt`. -/
lemma appearsAt_def (ω : ℕ → Bool) {n : ℕ} (A : Fin n → Bool) (t : ℕ) :
    appearsAt ω A t = ∀ j : Fin n, ω (t + j.1) = A j := by rfl

/-- Characterization of `appearsAt`. -/
@[simp, grind =]
lemma appearsAt_iff (ω : ℕ → Bool) {n : ℕ} (A : Fin n → Bool) (t : ℕ) :
    appearsAt ω A t ↔ ∀ j : Fin n, ω (t + j.1) = A j := by rfl

/-- Decidability of `appearsAt`. -/
instance instDecidableAppearsAt (ω : ℕ → Bool) {n : ℕ} (A : Fin n → Bool) (t : ℕ) :
    Decidable (appearsAt ω A t) := by
  rw [appearsAt_def]
  exact inferInstanceAs (Decidable (∀ j : Fin n, ω (t + j.1) = A j))

/-- The first starting index `t : ℕ` (in `ℕ∞`, `⊤` if never) where `A` appears in `ω`. -/
noncomputable def firstOccurrence (ω : ℕ → Bool) {n : ℕ} (A : Fin n → Bool) : ℕ∞ :=
  ⨅ (t : ℕ) (_ : appearsAt ω A t), (t : ℕ∞)

/-- Definitional expansion of `firstOccurrence`. -/
lemma firstOccurrence_def (ω : ℕ → Bool) {n : ℕ} (A : Fin n → Bool) :
    firstOccurrence ω A = ⨅ (t : ℕ) (_ : appearsAt ω A t), (t : ℕ∞) := by rfl

/-- If `A` appears at `t`, then `firstOccurrence ω A ≤ t`. -/
lemma firstOccurrence_le_coe {ω : ℕ → Bool} {n : ℕ} {A : Fin n → Bool} {t : ℕ}
    (ht : appearsAt ω A t) : firstOccurrence ω A ≤ t := by
  rw [firstOccurrence_def]
  exact iInf₂_le t ht

/-- `(k : ℕ∞) ≤ firstOccurrence ω A` iff `A` does not appear before `k`. -/
lemma coe_le_firstOccurrence_iff {ω : ℕ → Bool} {n : ℕ} {A : Fin n → Bool} {k : ℕ} :
    (k : ℕ∞) ≤ firstOccurrence ω A ↔ ∀ t < k, ¬ appearsAt ω A t := by
  rw [firstOccurrence_def, le_iInf₂_iff]
  constructor
  · intro h t ht happ
    have := h t happ
    exact Nat.not_lt_of_le (Nat.cast_le.mp this) ht
  · intro h t ht
    by_contra hlt
    push Not at hlt
    exact h t (Nat.cast_lt.mp hlt) ht

/-- `firstOccurrence ω A = k` iff `k` is the least index where `A` appears. -/
lemma firstOccurrence_eq_coe_iff {ω : ℕ → Bool} {n : ℕ} {A : Fin n → Bool} {k : ℕ} :
    firstOccurrence ω A = k ↔ appearsAt ω A k ∧ ∀ t < k, ¬ appearsAt ω A t := by
  constructor
  · intro heq
    have hle : (k : ℕ∞) ≤ firstOccurrence ω A := heq.symm.le
    have hnone := coe_le_firstOccurrence_iff.mp hle
    refine ⟨?_, hnone⟩
    by_contra hnot
    have hsucc : ((k + 1 : ℕ) : ℕ∞) ≤ firstOccurrence ω A := by
      rw [coe_le_firstOccurrence_iff]
      intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
      · exact hnone t hlt
      · exact hnot
    rw [heq] at hsucc
    exact Nat.not_succ_le_self k (Nat.cast_le.mp hsucc)
  · rintro ⟨hk, hnone⟩
    exact le_antisymm (firstOccurrence_le_coe hk) (coe_le_firstOccurrence_iff.mpr hnone)

/-- `firstOccurrence ω A = ⊤` iff `A` never appears in `ω`. -/
lemma firstOccurrence_eq_top_iff {ω : ℕ → Bool} {n : ℕ} {A : Fin n → Bool} :
    firstOccurrence ω A = ⊤ ↔ ∀ t : ℕ, ¬ appearsAt ω A t := by
  simp only [firstOccurrence_def, iInf_eq_top]
  exact ⟨fun h t ht ↦ absurd (h t ht) (ENat.natCast_ne_top t), fun h t ht ↦ absurd ht (h t)⟩

/-- Distinct words `A ≠ B` cannot share a finite first occurrence index. -/
lemma firstOccurrence_ne_of_ne {ω : ℕ → Bool} {n : ℕ} {A B : Fin n → Bool} (hne : A ≠ B)
    (k : ℕ) (hA : firstOccurrence ω A = k) : firstOccurrence ω B ≠ k := by
  intro hB
  have hAA := (firstOccurrence_eq_coe_iff.mp hA).1
  have hBB := (firstOccurrence_eq_coe_iff.mp hB).1
  apply hne
  ext j
  rw [← hAA j, ← hBB j]

/-- The event that string `A` appears strictly before string `B` in the coin-flip sequence. -/
def appearsBefore {n : ℕ} (A B : Fin n → Bool) : Set (ℕ → Bool) :=
  {ω : ℕ → Bool | firstOccurrence ω A < firstOccurrence ω B}

/-- Definitional expansion of `appearsBefore`. -/
lemma appearsBefore_def {n : ℕ} (A B : Fin n → Bool) :
    appearsBefore A B = {ω : ℕ → Bool | firstOccurrence ω A < firstOccurrence ω B} := by rfl

/-- Membership in `appearsBefore`. -/
@[simp, grind =]
lemma mem_appearsBefore_iff {n : ℕ} (A B : Fin n → Bool) (ω : ℕ → Bool) :
    ω ∈ appearsBefore A B ↔ firstOccurrence ω A < firstOccurrence ω B := by rfl

/-- Pairwise winning probability $P(A \text{ appears before } B)$ in the Penney-Ante game. -/
noncomputable def penneyAnteWinProb {n : ℕ} (A B : Fin n → Bool) : ℝ :=
  fairCoinMeasure.real (appearsBefore A B)

/-- Definitional expansion of `penneyAnteWinProb`. -/
lemma penneyAnteWinProb_def {n : ℕ} (A B : Fin n → Bool) :
    penneyAnteWinProb A B = fairCoinMeasure.real (appearsBefore A B) := by rfl

/-- Pairwise winning odds $P(A \text{ appears before } B) / P(B \text{ appears before } A)$. -/
noncomputable def penneyAnteOdds {n : ℕ} (A B : Fin n → Bool) : ℝ :=
  penneyAnteWinProb A B / penneyAnteWinProb B A

/-- Definitional expansion of `penneyAnteOdds`. -/
lemma penneyAnteOdds_def {n : ℕ} (A B : Fin n → Bool) :
    penneyAnteOdds A B = penneyAnteWinProb A B / penneyAnteWinProb B A := by rfl

private lemma erase_univ_nonempty {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    (Finset.univ.erase A).Nonempty := by
  have hcard : 1 < Fintype.card (Fin n → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  rw [← Finset.card_univ] at hcard
  have hsub : (Finset.univ.erase A).card = Finset.univ.card - 1 :=
    Finset.card_erase_of_mem (Finset.mem_univ A)
  rw [← Finset.card_pos]
  omega

/-- Player I's worst-case winning probability $\min_{B \ne A} P(A \text{ beats } B)$ against
optimal counterplay by Player II. -/
noncomputable def playerIWorstWinProb {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) : ℝ :=
  (Finset.univ.erase A).inf' (erase_univ_nonempty hn A) (fun B ↦ penneyAnteWinProb A B)

/-- Definitional expansion of `playerIWorstWinProb`. -/
lemma playerIWorstWinProb_def {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool)
    (h : (Finset.univ.erase A).Nonempty) :
    playerIWorstWinProb hn A =
      (Finset.univ.erase A).inf' h (fun B ↦ penneyAnteWinProb A B) := by
  rfl

/-- `playerIWorstWinProb` lower bound for every `B ≠ A`. -/
lemma playerIWorstWinProb_le {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    playerIWorstWinProb hn A ≤ penneyAnteWinProb A B := by
  rw [playerIWorstWinProb_def hn A (erase_univ_nonempty hn A)]
  exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ B⟩)

/-- Characterization of lower bounds on `playerIWorstWinProb`. -/
lemma le_playerIWorstWinProb_iff {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) (r : ℝ) :
    r ≤ playerIWorstWinProb hn A ↔ ∀ B : Fin n → Bool, B ≠ A → r ≤ penneyAnteWinProb A B := by
  rw [playerIWorstWinProb_def hn A (erase_univ_nonempty hn A), Finset.le_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- There exists `B ≠ A` attaining `playerIWorstWinProb hn A`. -/
lemma exists_eq_playerIWorstWinProb {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    ∃ B : Fin n → Bool, B ≠ A ∧ playerIWorstWinProb hn A = penneyAnteWinProb A B := by
  rw [playerIWorstWinProb_def hn A (erase_univ_nonempty hn A)]
  obtain ⟨B, hB, hEq⟩ := Finset.exists_mem_eq_inf' (erase_univ_nonempty hn A)
    (fun B ↦ penneyAnteWinProb A B)
  exact ⟨B, (Finset.mem_erase.mp hB).1, hEq⟩

/-- `IsOptimalPlayerIStrategy n A` holds when `n ≥ 1` and `A` maximizes `playerIWorstWinProb`
among all binary strings of length `n`. -/
def IsOptimalPlayerIStrategy (n : ℕ) (A : Fin n → Bool) : Prop :=
  ∃ hn : 1 ≤ n, ∀ A' : Fin n → Bool, playerIWorstWinProb hn A' ≤ playerIWorstWinProb hn A

/-- Definitional expansion of `IsOptimalPlayerIStrategy`. -/
lemma isOptimalPlayerIStrategy_def (n : ℕ) (A : Fin n → Bool) :
    IsOptimalPlayerIStrategy n A =
      ∃ hn : 1 ≤ n, ∀ A' : Fin n → Bool,
        playerIWorstWinProb hn A' ≤ playerIWorstWinProb hn A := by rfl

/-- Characterization of `IsOptimalPlayerIStrategy` for `1 ≤ n`. -/
@[simp]
lemma isOptimalPlayerIStrategy_iff {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    IsOptimalPlayerIStrategy n A ↔
      ∀ A' : Fin n → Bool, playerIWorstWinProb hn A' ≤ playerIWorstWinProb hn A := by
  simp [isOptimalPlayerIStrategy_def, hn]

/-- The finset of optimal strategies for Player I on strings of length `n`. -/
noncomputable def optimalStrategiesI (n : ℕ) : Finset (Fin n → Bool) :=
  @Finset.filter _ (IsOptimalPlayerIStrategy n) (Classical.decPred _) Finset.univ

/-- Definitional expansion of `optimalStrategiesI`. -/
lemma optimalStrategiesI_def (n : ℕ) :
    optimalStrategiesI n =
      @Finset.filter _ (IsOptimalPlayerIStrategy n) (Classical.decPred _) Finset.univ := by rfl

/-- Membership in `optimalStrategiesI`. -/
@[simp]
lemma mem_optimalStrategiesI_iff {n : ℕ} {A : Fin n → Bool} :
    A ∈ optimalStrategiesI n ↔ IsOptimalPlayerIStrategy n A := by
  classical
  simp [optimalStrategiesI_def]

/-- For `1 ≤ n`, `optimalStrategiesI n` is nonempty. -/
lemma optimalStrategiesI_nonempty {n : ℕ} (hn : 1 ≤ n) :
    (optimalStrategiesI n).Nonempty := by
  obtain ⟨A, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n → Bool))
    (playerIWorstWinProb hn) Finset.univ_nonempty
  exact ⟨A, mem_optimalStrategiesI_iff.mpr ((isOptimalPlayerIStrategy_iff hn A).mpr
    fun A' ↦ hmax A' (Finset.mem_univ A'))⟩

/-- The number $c_n$ of optimal strategies for Player I in the Penney-Ante game of length `n`. -/
noncomputable def optStratCount (n : ℕ) : ℕ :=
  (optimalStrategiesI n).card

/-- Definitional expansion of `optStratCount`. -/
lemma optStratCount_def (n : ℕ) : optStratCount n = (optimalStrategiesI n).card := by rfl

/-- Predicate for Csirik's core strings of length `m ≥ 2`: strings beginning with `HT`, ending
in `TH`, and having autocorrelation $2^{m-1} + 1$. -/
def IsCsirikCore (m : ℕ) (A : Fin m → Bool) : Prop :=
  ∃ hm : 2 ≤ m,
    A ⟨0, by omega⟩ = true ∧
    A ⟨1, by omega⟩ = false ∧
    A ⟨m - 2, by omega⟩ = false ∧
    A ⟨m - 1, by omega⟩ = true ∧
    autocorrelation A = 2 ^ (m - 1) + 1

/-- Definitional expansion of `IsCsirikCore`. -/
lemma isCsirikCore_def (m : ℕ) (A : Fin m → Bool) :
    IsCsirikCore m A = ∃ hm : 2 ≤ m,
      A ⟨0, by omega⟩ = true ∧
      A ⟨1, by omega⟩ = false ∧
      A ⟨m - 2, by omega⟩ = false ∧
      A ⟨m - 1, by omega⟩ = true ∧
      autocorrelation A = 2 ^ (m - 1) + 1 := by rfl

/-- Decidability of `IsCsirikCore`. -/
instance instDecidableIsCsirikCore (m : ℕ) (A : Fin m → Bool) :
    Decidable (IsCsirikCore m A) :=
  if hm : 2 ≤ m then
    decidable_of_iff
      (A ⟨0, by omega⟩ = true ∧ A ⟨1, by omega⟩ = false ∧
       A ⟨m - 2, by omega⟩ = false ∧ A ⟨m - 1, by omega⟩ = true ∧
       autocorrelation A = 2 ^ (m - 1) + 1)
      (by rw [isCsirikCore_def]; exact ⟨fun h ↦ ⟨hm, h⟩, fun ⟨_, h⟩ ↦ h⟩)
  else
    isFalse (by rw [isCsirikCore_def]; rintro ⟨h, _⟩; exact hm h)

/-- The count $c_m^*$ of strings of length `m` satisfying `IsCsirikCore`. -/
def csirikCoreCount (m : ℕ) : ℕ :=
  (Finset.univ.filter (IsCsirikCore m)).card

/-- Definitional expansion of `csirikCoreCount`. -/
lemma csirikCoreCount_def (m : ℕ) :
    csirikCoreCount m = (Finset.univ.filter (IsCsirikCore m)).card := by rfl

/-- Player II's maximal winning probability against Player I's choice `A`. -/
noncomputable def playerIIBestWinProb {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) : ℝ :=
  (Finset.univ.erase A).sup' (erase_univ_nonempty hn A) (fun B ↦ penneyAnteWinProb B A)

/-- Definitional expansion of `playerIIBestWinProb`. -/
lemma playerIIBestWinProb_def {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool)
    (h : (Finset.univ.erase A).Nonempty) :
    playerIIBestWinProb hn A =
      (Finset.univ.erase A).sup' h (fun B ↦ penneyAnteWinProb B A) := by
  rfl

/-- Upper bound characterization for `playerIIBestWinProb`. -/
lemma playerIIBestWinProb_le_iff {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) (r : ℝ) :
    playerIIBestWinProb hn A ≤ r ↔ ∀ B : Fin n → Bool, B ≠ A → penneyAnteWinProb B A ≤ r := by
  rw [playerIIBestWinProb_def hn A (erase_univ_nonempty hn A), Finset.sup'_le_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- Lower bound on `playerIIBestWinProb` from any `B ≠ A`. -/
lemma le_playerIIBestWinProb {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    penneyAnteWinProb B A ≤ playerIIBestWinProb hn A := by
  rw [playerIIBestWinProb_def hn A (erase_univ_nonempty hn A)]
  exact Finset.le_sup' (fun B ↦ penneyAnteWinProb B A)
    (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ B⟩)

/-- There exists `B ≠ A` attaining `playerIIBestWinProb hn A`. -/
lemma exists_eq_playerIIBestWinProb {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    ∃ B : Fin n → Bool, B ≠ A ∧ playerIIBestWinProb hn A = penneyAnteWinProb B A := by
  rw [playerIIBestWinProb_def hn A (erase_univ_nonempty hn A)]
  obtain ⟨B, hB, hEq⟩ := Finset.exists_mem_eq_sup' (erase_univ_nonempty hn A)
    (fun B ↦ penneyAnteWinProb B A)
  exact ⟨B, (Finset.mem_erase.mp hB).1, hEq⟩

/-- `IsBestResponseII A B` holds when `B ≠ A` and `B` maximizes `penneyAnteWinProb · A`. -/
def IsBestResponseII {n : ℕ} (A B : Fin n → Bool) : Prop :=
  B ≠ A ∧ ∀ B' : Fin n → Bool, B' ≠ A → penneyAnteWinProb B' A ≤ penneyAnteWinProb B A

/-- Definitional expansion of `IsBestResponseII`. -/
lemma isBestResponseII_def {n : ℕ} (A B : Fin n → Bool) :
    IsBestResponseII A B =
      (B ≠ A ∧ ∀ B' : Fin n → Bool, B' ≠ A → penneyAnteWinProb B' A ≤ penneyAnteWinProb B A) := by
  rfl

/-- Player II's winning probability $p_n^{\opt,\opt}$ under optimal play by both players. -/
noncomputable def pOptOpt {n : ℕ} (hn : 1 ≤ n) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (playerIIBestWinProb hn)

/-- Definitional expansion of `pOptOpt`. -/
lemma pOptOpt_def {n : ℕ} (hn : 1 ≤ n) :
    pOptOpt hn = Finset.univ.inf' Finset.univ_nonempty (playerIIBestWinProb hn) := by rfl

/-- Player II's winning probability $p_n^{\rand,\opt}$ when Player I chooses uniformly at random
and Player II responds optimally. -/
noncomputable def pRandOpt {n : ℕ} (hn : 1 ≤ n) : ℝ :=
  (∑ A : Fin n → Bool, playerIIBestWinProb hn A) / (2 ^ n : ℝ)

/-- Definitional expansion of `pRandOpt`. -/
lemma pRandOpt_def {n : ℕ} (hn : 1 ≤ n) :
    pRandOpt hn = (∑ A : Fin n → Bool, playerIIBestWinProb hn A) / (2 ^ n : ℝ) := by rfl

/-- Player II's winning probability $p_n^{\opt,\rand}$ when Player I plays an optimal strategy
(averaged uniformly over `optimalStrategiesI n`) and Player II picks another string uniformly at
random. -/
noncomputable def pOptRand (n : ℕ) : ℝ :=
  (∑ A ∈ optimalStrategiesI n,
    (∑ B ∈ Finset.univ.erase A, penneyAnteWinProb B A) / ((2 ^ n - 1 : ℕ) : ℝ)) /
    ((optimalStrategiesI n).card : ℝ)

/-- Definitional expansion of `pOptRand`. -/
lemma pOptRand_def (n : ℕ) :
    pOptRand n = (∑ A ∈ optimalStrategiesI n,
      (∑ B ∈ Finset.univ.erase A, penneyAnteWinProb B A) / ((2 ^ n - 1 : ℕ) : ℝ)) /
      ((optimalStrategiesI n).card : ℝ) := by rfl

end PenneyAnteGame

section FlippedGame

/-- Player I's winning probability in the flipped Penney-Ante game (last string to appear wins),
equal to `P(B appears before A)`. -/
noncomputable def flippedWinProb {n : ℕ} (A B : Fin n → Bool) : ℝ :=
  penneyAnteWinProb B A

/-- Definitional expansion of `flippedWinProb`. -/
lemma flippedWinProb_def {n : ℕ} (A B : Fin n → Bool) :
    flippedWinProb A B = penneyAnteWinProb B A := by rfl

/-- Player I's winning odds $q(A, B) = P(B \text{ before } A) / P(A \text{ before } B)$ in the
flipped Penney-Ante game. -/
noncomputable def flippedOdds {n : ℕ} (A B : Fin n → Bool) : ℝ :=
  penneyAnteOdds B A

/-- Definitional expansion of `flippedOdds`. -/
lemma flippedOdds_def {n : ℕ} (A B : Fin n → Bool) :
    flippedOdds A B = penneyAnteOdds B A := by rfl

/-- Player I's worst-case winning probability in the flipped Penney-Ante game. -/
noncomputable def flippedWorstWinProb {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) : ℝ :=
  (Finset.univ.erase A).inf' (erase_univ_nonempty hn A) (fun B ↦ flippedWinProb A B)

/-- Definitional expansion of `flippedWorstWinProb`. -/
lemma flippedWorstWinProb_def {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool)
    (h : (Finset.univ.erase A).Nonempty) :
    flippedWorstWinProb hn A =
      (Finset.univ.erase A).inf' h (fun B ↦ flippedWinProb A B) := by
  rfl

/-- `flippedWorstWinProb` lower bound for every `B ≠ A`. -/
lemma flippedWorstWinProb_le {n : ℕ} (hn : 1 ≤ n) {A B : Fin n → Bool} (hne : B ≠ A) :
    flippedWorstWinProb hn A ≤ flippedWinProb A B := by
  rw [flippedWorstWinProb_def hn A (erase_univ_nonempty hn A)]
  exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ B⟩)

/-- Characterization of lower bounds on `flippedWorstWinProb`. -/
lemma le_flippedWorstWinProb_iff {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) (r : ℝ) :
    r ≤ flippedWorstWinProb hn A ↔ ∀ B : Fin n → Bool, B ≠ A → r ≤ flippedWinProb A B := by
  rw [flippedWorstWinProb_def hn A (erase_univ_nonempty hn A), Finset.le_inf'_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true]

/-- There exists `B ≠ A` attaining `flippedWorstWinProb hn A`. -/
lemma exists_eq_flippedWorstWinProb {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    ∃ B : Fin n → Bool, B ≠ A ∧ flippedWorstWinProb hn A = flippedWinProb A B := by
  rw [flippedWorstWinProb_def hn A (erase_univ_nonempty hn A)]
  obtain ⟨B, hB, hEq⟩ := Finset.exists_mem_eq_inf' (erase_univ_nonempty hn A)
    (fun B ↦ flippedWinProb A B)
  exact ⟨B, (Finset.mem_erase.mp hB).1, hEq⟩

/-- `IsOptimalFlippedPlayerIStrategy n A` holds when `n ≥ 1` and `A` maximizes
`flippedWorstWinProb`. -/
def IsOptimalFlippedPlayerIStrategy (n : ℕ) (A : Fin n → Bool) : Prop :=
  ∃ hn : 1 ≤ n, ∀ A' : Fin n → Bool, flippedWorstWinProb hn A' ≤ flippedWorstWinProb hn A

/-- Definitional expansion of `IsOptimalFlippedPlayerIStrategy`. -/
lemma isOptimalFlippedPlayerIStrategy_def (n : ℕ) (A : Fin n → Bool) :
    IsOptimalFlippedPlayerIStrategy n A =
      ∃ hn : 1 ≤ n, ∀ A' : Fin n → Bool,
        flippedWorstWinProb hn A' ≤ flippedWorstWinProb hn A := by rfl

/-- Characterization of `IsOptimalFlippedPlayerIStrategy` for `1 ≤ n`. -/
@[simp]
lemma isOptimalFlippedPlayerIStrategy_iff {n : ℕ} (hn : 1 ≤ n) (A : Fin n → Bool) :
    IsOptimalFlippedPlayerIStrategy n A ↔
      ∀ A' : Fin n → Bool, flippedWorstWinProb hn A' ≤ flippedWorstWinProb hn A := by
  simp [isOptimalFlippedPlayerIStrategy_def, hn]

/-- `IsFlippedBestResponseII A B` holds when `B ≠ A` maximizes Player II's winning probability
`penneyAnteWinProb A B` in the flipped Penney-Ante game. -/
def IsFlippedBestResponseII {n : ℕ} (A B : Fin n → Bool) : Prop :=
  B ≠ A ∧ ∀ B' : Fin n → Bool, B' ≠ A → penneyAnteWinProb A B' ≤ penneyAnteWinProb A B

/-- Definitional expansion of `IsFlippedBestResponseII`. -/
lemma isFlippedBestResponseII_def {n : ℕ} (A B : Fin n → Bool) :
    IsFlippedBestResponseII A B =
      (B ≠ A ∧ ∀ B' : Fin n → Bool, B' ≠ A → penneyAnteWinProb A B' ≤ penneyAnteWinProb A B) := by
  rfl

end FlippedGame

end Papers.arxiv_2107_06952
