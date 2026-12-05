module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun-Woo Tak, Sang-Hyo Kim, Yongjune Kim,
   Jong-Seon No, "Weakly Private Information Retrieval Under R\'enyi Divergence",
   arXiv:2105.08114 (v1), https://arxiv.org/abs/2105.08114. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Foundations of Probabilistic Private Information Retrieval

Core protocol carriers, capacity, decodability, conditional-entropy correctness, and query-privacy
definitions for probabilistic private information retrieval (PIR) (`arXiv:2105.08114v1`, Sections
II.A–II.B and IV.A) proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_08114.pirCapacity`: classical $N$-server, $K$-message PIR capacity
  $C = (\sum_{k=0}^{K-1} N^{-k})^{-1}$.
- `Papers.arxiv_2105_08114.altUniformDownloadCost`: expected normalized download cost
  $1 + (1 - (L+1)^{-(K-1)}) / L$ under uniform option selection for message length $L$.
- `Papers.arxiv_2105_08114.symbolEntropy`: base-$|A|$ Shannon entropy $H(p) / \log |A|$.
- `Papers.arxiv_2105_08114.ProbabilisticPIR`: probabilistic $M$-option PIR protocol over
  $N$ databases and $K$ messages of length $L$, equipped with `optionDownloadCost`,
  `expectedDownloadCost`, `achievableRate`, `IsDecodable`, `IsEntropyCorrect`,
  `HasQueryPrivacy`, `HasEpsPrivacy`, `HasMutualInfoPrivacy`, and `maximalLeakage`.
- `Papers.arxiv_2105_08114.uniformFinPMF`: uniform probability mass function on `Fin M` for
  $M > 0$.

## Source correspondence

In `PIR.tex` (`arXiv:2105.08114v1`):
- Section II.A: `pirCapacity`,
  `inv_pirCapacity_eq_one_add_div`, `symbolEntropy_uniform_message`,
  `ProbabilisticPIR.IsDecodable`, `ProbabilisticPIR.IsEntropyCorrect`,
  `ProbabilisticPIR.HasQueryPrivacy`, `ProbabilisticPIR.HasQueryPrivacy.mutualInfo_eq_zero`.
- Section II.B (`\label{expected_D}`, equations (6)–(9)):
  `ProbabilisticPIR.optionDownloadCost`, `ProbabilisticPIR.expectedDownloadCost`,
  `ProbabilisticPIR.achievableRate`, `ProbabilisticPIR.HasEpsPrivacy`,
  `ProbabilisticPIR.HasMutualInfoPrivacy`, `ProbabilisticPIR.maximalLeakage`,
  `ProbabilisticPIR.HasQueryPrivacy.maximalLeakage_eq_zero`.
- Section IV (`PIR.tex:1093`, `1162`): `altUniformDownloadCost`,
  `inv_pirCapacity_lt_altUniformDownloadCost`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2105_08114

/-! ### Classical PIR capacity and operational download-cost endpoints -/

/-- Classical PIR capacity $C = (\sum_{k=0}^{K-1} N^{-k})^{-1}$ for $N$ non-colluding databases
and $K$ equally sized messages. -/
def pirCapacity (N K : ℕ) : ℝ :=
  (∑ k ∈ Finset.range K, ((N : ℝ) ^ k)⁻¹)⁻¹

/-- Definitional unfolding of `pirCapacity`. -/
lemma pirCapacity_def (N K : ℕ) :
    pirCapacity N K = (∑ k ∈ Finset.range K, ((N : ℝ) ^ k)⁻¹)⁻¹ := by rfl

/-- Reciprocal of `pirCapacity` as the geometric sum $\sum_{k=0}^{K-1} N^{-k}$. -/
@[simp]
lemma inv_pirCapacity_eq_sum (N K : ℕ) :
    (pirCapacity N K)⁻¹ = ∑ k ∈ Finset.range K, ((N : ℝ) ^ k)⁻¹ :=
  inv_inv _

/-- For $K \ge 1$, the geometric sum $\sum_{k=0}^{K-1} N^{-k}$ is at least $1$. -/
theorem one_le_inv_pirCapacity {N K : ℕ} (hK : 1 ≤ K) :
    1 ≤ (pirCapacity N K)⁻¹ := by
  rw [inv_pirCapacity_eq_sum]
  have h0 : 0 ∈ Finset.range K := Finset.mem_range.2 hK
  have hpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsingle := Finset.single_le_sum (fun k _ ↦ inv_nonneg.2 (pow_nonneg hpos k)) h0
  simpa using hsingle

/-- For $K \ge 1$, the classical PIR capacity is strictly positive. -/
theorem pirCapacity_pos {N K : ℕ} (hK : 1 ≤ K) : 0 < pirCapacity N K := by
  rw [pirCapacity_def, inv_pos]
  exact lt_of_lt_of_le zero_lt_one (by simpa using one_le_inv_pirCapacity hK)

/-- For $N \ge 2$ and $K \ge 2$, the reciprocal capacity satisfies $1 < 1 / C$. -/
theorem one_lt_inv_pirCapacity {N K : ℕ} (hN : 2 ≤ N) (hK : 2 ≤ K) :
    1 < (pirCapacity N K)⁻¹ := by
  rw [inv_pirCapacity_eq_sum]
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 2 := ⟨K - 2, by omega⟩
  rw [Finset.sum_range_succ', pow_zero, inv_one]
  have hNpos : (0 : ℝ) < N := by positivity
  have hterm : 0 < ∑ k ∈ Finset.range (m + 1), ((N : ℝ) ^ (k + 1))⁻¹ := by
    refine Finset.sum_pos (fun k _ ↦ by positivity) ⟨0, Finset.mem_range.2 (by omega)⟩
  linarith

/-- Closed-form geometric-series identity
$1 / C = 1 + (1 - N^{-(K-1)}) / (N - 1)$ for $N \ge 2$ and $K \ge 1$. -/
theorem inv_pirCapacity_eq_one_add_div {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    (pirCapacity N K)⁻¹ = 1 + (1 - ((N : ℝ) ^ (K - 1))⁻¹) / ((N : ℝ) - 1) := by
  rw [inv_pirCapacity_eq_sum]
  obtain ⟨m, rfl⟩ : ∃ m, K = m + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1 : (N : ℝ) - 1 ≠ 0 := by linarith
  have hinv_ne1 : (N : ℝ)⁻¹ ≠ 1 := by
    intro hEq
    have : (N : ℝ) = 1 := inv_eq_one.1 hEq
    linarith
  have h1N : (1 : ℝ) - N ≠ 0 := by linarith
  have hinv_sub : (N : ℝ)⁻¹ - 1 ≠ 0 := sub_ne_zero.2 hinv_ne1
  have hgeom : ∑ k ∈ Finset.range (m + 1), ((N : ℝ) ^ k)⁻¹ =
      (((N : ℝ)⁻¹) ^ (m + 1) - 1) / ((N : ℝ)⁻¹ - 1) := by
    simp_rw [← inv_pow]
    exact geom_sum_eq hinv_ne1 (m + 1)
  rw [hgeom, inv_pow, pow_succ]
  field_simp [hNpos.ne', hN1, h1N, hinv_sub]
  ring

/-- Expected normalized download cost $1 + (1 - (L + 1)^{-(K - 1)}) / L$ achieved under the
uniform option distribution for message length $L$ and $K$ messages. -/
def altUniformDownloadCost (L K : ℕ) : ℝ :=
  1 + (1 - ((L + 1 : ℝ) ^ (K - 1))⁻¹) / (L : ℝ)

/-- Definitional unfolding of `altUniformDownloadCost`. -/
lemma altUniformDownloadCost_def (L K : ℕ) :
    altUniformDownloadCost L K = 1 + (1 - ((L + 1 : ℝ) ^ (K - 1))⁻¹) / (L : ℝ) := by rfl

/-- At $L = N - 1$ (with $N \ge 2$ and $K \ge 1$), `altUniformDownloadCost (N - 1) K` coincides
with $1 / C$. -/
theorem altUniformDownloadCost_pred_eq_inv_pirCapacity {N K : ℕ} (hN : 2 ≤ N) (hK : 1 ≤ K) :
    altUniformDownloadCost (N - 1) K = (pirCapacity N K)⁻¹ := by
  rw [altUniformDownloadCost_def, inv_pirCapacity_eq_one_add_div hN hK]
  have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  rw [hN1]
  ring

/-- Expressing `altUniformDownloadCost L K` as the geometric sum
$\sum_{k=0}^{K-1} (L + 1)^{-k}$ for $L \ge 1$ and $K \ge 1$. -/
theorem altUniformDownloadCost_eq_sum {L K : ℕ} (hL : 1 ≤ L) (hK : 1 ≤ K) :
    altUniformDownloadCost L K = ∑ k ∈ Finset.range K, ((L + 1 : ℝ) ^ k)⁻¹ := by
  have hL2 : 2 ≤ L + 1 := by omega
  have h := inv_pirCapacity_eq_one_add_div (N := L + 1) hL2 hK
  rw [inv_pirCapacity_eq_sum] at h
  push_cast at h
  rw [altUniformDownloadCost_def, add_sub_cancel_right] at *
  linarith

/-- For $1 \le L < N - 1$ and $K \ge 2$, the uniform-distribution normalized download cost of the
alternative PIR scheme strictly exceeds the reciprocal capacity $1 / C$, while staying strictly
below $1 + 1 / L$. -/
theorem inv_pirCapacity_lt_altUniformDownloadCost {N K L : ℕ} (hL1 : 1 ≤ L) (hLN : L < N - 1)
    (hK : 2 ≤ K) :
    (pirCapacity N K)⁻¹ < altUniformDownloadCost L K ∧
      altUniformDownloadCost L K < 1 + (L : ℝ)⁻¹ := by
  constructor
  · rw [inv_pirCapacity_eq_sum, altUniformDownloadCost_eq_sum hL1 (by omega)]
    have hlt : (L + 1 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : L + 1 < N)
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨1, Finset.mem_range.2 hK, ?_⟩
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hlt.le k)
    · simpa using inv_strictAnti₀ (by positivity : (0 : ℝ) < L + 1) hlt
  · rw [altUniformDownloadCost_def]
    have hLpos : (0 : ℝ) < L := by positivity
    have hpow_pos : (0 : ℝ) < ((L + 1 : ℝ) ^ (K - 1))⁻¹ := by positivity
    have hsub : 1 - ((L + 1 : ℝ) ^ (K - 1))⁻¹ < 1 := by linarith
    have hdiv : (1 - ((L + 1 : ℝ) ^ (K - 1))⁻¹) / (L : ℝ) < 1 / (L : ℝ) :=
      div_lt_div_of_pos_right hsub hLpos
    simpa [one_div] using add_lt_add_left hdiv 1

/-! ### Probabilistic PIR protocols, correctness, privacy, and download cost -/

/-- Base-$|A|$ Shannon entropy $H(p) / \log |A|$ of a discrete probability mass function `p`,
measuring uncertainty in units of alphabet-$A$ symbols. -/
def symbolEntropy (A : Type*) [Fintype A] {X : Type*} [Fintype X] (p : PMF X) : ℝ :=
  pmfShannonEntropyReal p / Real.log (Fintype.card A)

/-- Definitional unfolding of `symbolEntropy`. -/
lemma symbolEntropy_def (A : Type*) [Fintype A] {X : Type*} [Fintype X] (p : PMF X) :
    symbolEntropy A p = pmfShannonEntropyReal p / Real.log (Fintype.card A) := by rfl

/-- Point-mass distributions have zero symbol entropy. -/
@[simp]
lemma symbolEntropy_pure (A : Type*) [Fintype A] {X : Type*} [Fintype X] (x : X) :
    symbolEntropy A (PMF.pure x) = 0 := by
  simp [symbolEntropy]

/-- The uniform distribution on a nontrivial finite alphabet $A$ has unit symbol entropy. -/
@[simp]
lemma symbolEntropy_uniform_self (A : Type*) [Fintype A] [Nontrivial A] :
    symbolEntropy A (PMF.uniformFintype A) = 1 := by
  have hcard : 1 < Fintype.card A := Fintype.one_lt_card
  have hlog : Real.log (Fintype.card A) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast hcard)).ne'
  rw [symbolEntropy_def, (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype A)).2 rfl,
    div_self hlog]

/-- Each equally sized message $W_k \in A^L$ ($k \in \{0, \dots, K-1\}$) under the uniform
database distribution on $(A^L)^K$ has symbol entropy $H(W_k) = L$ when $A$ is finite and
nontrivial. -/
theorem symbolEntropy_uniform_message (A : Type*) [Fintype A] [Nontrivial A] {K L : ℕ}
    (k : Fin K) :
    symbolEntropy A
      ((PMF.uniformFintype (Fin K → Fin L → A)).map (fun W ↦ W k)) = (L : ℝ) := by
  have hcardA : 1 < Fintype.card A := Fintype.one_lt_card
  have hlogA : Real.log (Fintype.card A) ≠ 0 := (Real.log_pos (by exact_mod_cast hcardA)).ne'
  have hmap : (PMF.uniformFintype (Fin K → Fin L → A)).map (fun W ↦ W k) =
      PMF.uniformFintype (Fin L → A) := by
    classical
    ext v
    rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_fintype]
    simp only [PMF.uniformFintype_apply]
    let e₂ : (Fin K → Fin L → A) ≃ (Fin L → A) × ({j : Fin K // j ≠ k} → Fin L → A) :=
      { toFun := fun W ↦ (W k, fun j ↦ W j.1)
        invFun := fun p j ↦ if h : j = k then p.1 else p.2 ⟨j, h⟩
        left_inv := fun W ↦ funext fun j ↦ by by_cases hj : j = k <;> simp [hj]
        right_inv := fun ⟨u, f⟩ ↦ Prod.ext (by simp) (funext fun ⟨j, hj⟩ ↦ by simp [hj]) }
    rw [← e₂.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single v]
    · have heval : ∀ f : {j : Fin K // j ≠ k} → Fin L → A, e₂.symm (v, f) k = v := fun f ↦ by
        change (if h : k = k then v else f ⟨k, h⟩) = v
        simp
      simp only [heval, ↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Fintype.card_congr e₂, Fintype.card_prod, Nat.cast_mul,
        ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
          (Or.inl (ENNReal.natCast_ne_top _)),
        mul_comm ((Fintype.card (Fin L → A) : ℝ≥0∞)⁻¹) _, ← mul_assoc,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
          (ENNReal.natCast_ne_top _), one_mul]
    · intro u _ hne
      refine Finset.sum_eq_zero fun f _ ↦ ?_
      have heval : e₂.symm (u, f) k = u := by
        change (if h : k = k then u else f ⟨k, h⟩) = u
        simp
      simp [heval, hne.symm]
    · simp
  rw [hmap, symbolEntropy_def,
    (pmfShannonEntropyReal_eq_log_card_iff (PMF.uniformFintype (Fin L → A))).2 rfl]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
  exact mul_div_cancel_right₀ (L : ℝ) hlogA

/-- A probabilistic $M$-option PIR protocol over $K$ messages of length $L$ and $N$ databases,
with symbol alphabet `A`, query alphabet `Q`, and answer alphabet `Ans`. -/
@[ext]
structure ProbabilisticPIR (K N M L : ℕ) (A Q Ans : Type*) where
  /-- Query $Q_n^{[\theta]}(m)$ sent to database $n$ under option $m$ for message $\theta$. -/
  query : Fin K → Fin M → Fin N → Q
  /-- Answer returned by database $n$ on stored database $W$ and received query $q$. -/
  answer : (Fin K → Fin L → A) → Fin N → Q → Ans
  /-- User decoder reconstructing $W_\theta$ from the sent queries and received answers. -/
  decode : Fin K → Fin M → (Fin N → Q) → (Fin N → Ans) → (Fin L → A)

/-- Answer $A_n^{[\theta]}(m)$ returned by database $n$ when option $m$ retrieves $W_\theta$. -/
def ProbabilisticPIR.answerAt {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M)
    (n : Fin N) : Ans :=
  S.answer W n (S.query θ m n)

/-- Pointwise evaluation of `ProbabilisticPIR.answerAt`. -/
@[simp, grind =]
lemma ProbabilisticPIR.answerAt_apply {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M)
    (n : Fin N) :
    S.answerAt W θ m n = S.answer W n (S.query θ m n) := by rfl

/-- Full tuple of answers $A_{[1:N]}^{[\theta]}(m)$ across all $N$ databases. -/
def ProbabilisticPIR.answerTuple {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M) :
    Fin N → Ans :=
  fun n ↦ S.answerAt W θ m n

/-- Pointwise evaluation of `ProbabilisticPIR.answerTuple`. -/
@[simp, grind =]
lemma ProbabilisticPIR.answerTuple_apply {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M)
    (n : Fin N) :
    S.answerTuple W θ m n = S.answer W n (S.query θ m n) := by rfl

/-- Per-option download cost $d_m = \sum_{n=1}^N H(A_n^{[\theta]}(m))$ in base-$|A|$ symbol units
under uniformly distributed messages $W \in (A^L)^K$. -/
def ProbabilisticPIR.optionDownloadCost {K N M L : ℕ} {A Q Ans : Type*} [Fintype A] [Nonempty A]
    [Fintype Ans] (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K) (m : Fin M) : ℝ :=
  ∑ n : Fin N, symbolEntropy A
    ((PMF.uniformFintype (Fin K → Fin L → A)).map (fun W ↦ S.answerAt W θ m n))

/-- Definitional unfolding of `ProbabilisticPIR.optionDownloadCost`. -/
lemma ProbabilisticPIR.optionDownloadCost_def {K N M L : ℕ} {A Q Ans : Type*} [Fintype A]
    [Nonempty A] [Fintype Ans] (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K) (m : Fin M) :
    S.optionDownloadCost θ m = ∑ n : Fin N, symbolEntropy A
      ((PMF.uniformFintype (Fin K → Fin L → A)).map (fun W ↦ S.answerAt W θ m n)) := by rfl

/-- Expected normalized download cost $D = \frac{1}{L} \sum_{m=1}^M p_m d_m$ of option
distribution `p`. -/
def ProbabilisticPIR.expectedDownloadCost {K N M L : ℕ} {A Q Ans : Type*} [Fintype A]
    [Nonempty A] [Fintype Ans] (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K)
    (p : PMF (Fin M)) : ℝ :=
  (L : ℝ)⁻¹ * ∑ m : Fin M, (p m).toReal * S.optionDownloadCost θ m

/-- Definitional unfolding of `ProbabilisticPIR.expectedDownloadCost`. -/
lemma ProbabilisticPIR.expectedDownloadCost_def {K N M L : ℕ} {A Q Ans : Type*} [Fintype A]
    [Nonempty A] [Fintype Ans] (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K)
    (p : PMF (Fin M)) :
    S.expectedDownloadCost θ p =
      (L : ℝ)⁻¹ * ∑ m : Fin M, (p m).toReal * S.optionDownloadCost θ m := by rfl

/-- Achievable PIR rate $1 / D$, the reciprocal of the expected normalized download cost. -/
def ProbabilisticPIR.achievableRate {K N M L : ℕ} {A Q Ans : Type*} [Fintype A] [Nonempty A]
    [Fintype Ans] (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K) (p : PMF (Fin M)) : ℝ :=
  (S.expectedDownloadCost θ p)⁻¹

/-- Definitional unfolding of `ProbabilisticPIR.achievableRate`. -/
lemma ProbabilisticPIR.achievableRate_def {K N M L : ℕ} {A Q Ans : Type*} [Fintype A] [Nonempty A]
    [Fintype Ans] (S : ProbabilisticPIR K N M L A Q Ans) (θ : Fin K) (p : PMF (Fin M)) :
    S.achievableRate θ p = (S.expectedDownloadCost θ p)⁻¹ := by rfl

/-- Exact decodability of every desired message $W_\theta$ under every query option $m$. -/
def ProbabilisticPIR.IsDecodable {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) : Prop :=
  ∀ (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M),
    S.decode θ m (S.query θ m) (S.answerTuple W θ m) = W θ

/-- Characterization of `ProbabilisticPIR.IsDecodable`. -/
@[simp, grind =]
lemma ProbabilisticPIR.isDecodable_iff {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) :
    S.IsDecodable ↔ ∀ (W : Fin K → Fin L → A) (θ : Fin K) (m : Fin M),
      S.decode θ m (S.query θ m) (S.answerTuple W θ m) = W θ := by rfl

/-- Conditional-entropy correctness condition
$H(W_\theta \mid Q_{[1:N]}^{[\theta]}(m), A_{[1:N]}^{[\theta]}(m)) = 0$ for all $\theta$ and $m$
under the uniform database law. -/
def ProbabilisticPIR.IsEntropyCorrect {K N M L : ℕ} {A Q Ans : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A]
    [Fintype Q] [MeasurableSpace Q]
    [Fintype Ans] [MeasurableSpace Ans]
    (S : ProbabilisticPIR K N M L A Q Ans) : Prop :=
  ∀ (θ : Fin K) (m : Fin M),
    condEntropyRVReal (fun W : Fin K → Fin L → A ↦ W θ)
      (fun W : Fin K → Fin L → A ↦ (S.query θ m, S.answerTuple W θ m))
      (PMF.uniformFintype (Fin K → Fin L → A)).toMeasure = 0

/-- Exact decodability implies zero conditional Shannon entropy
$H(W_\theta \mid Q_{[1:N]}^{[\theta]}(m), A_{[1:N]}^{[\theta]}(m)) = 0$. -/
theorem ProbabilisticPIR.IsDecodable.isEntropyCorrect {K N M L : ℕ} {A Q Ans : Type*}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    [Fintype Ans] [MeasurableSpace Ans] [MeasurableSingletonClass Ans]
    {S : ProbabilisticPIR K N M L A Q Ans} (hdec : S.IsDecodable) :
    S.IsEntropyCorrect := by
  intro θ m
  let g : (Fin N → Q) × (Fin N → Ans) → (Fin L → A) := fun qa ↦ S.decode θ m qa.1 qa.2
  let V : (Fin K → Fin L → A) → (Fin N → Q) × (Fin N → Ans) :=
    fun W ↦ (S.query θ m, S.answerTuple W θ m)
  have hcomp : (fun W : Fin K → Fin L → A ↦ W θ) = g ∘ V := by
    funext W
    exact (hdec W θ m).symm
  rw [hcomp]
  exact condEntropyRVReal_comp_self (Measurable.of_discrete)
    (Measurable.of_discrete).aemeasurable

/-- Marginal query distribution $\Pr(Q_n^{[\theta]} = \cdot)$ observed at database $n$ when
message $\theta$ is requested under option distribution `p`. -/
def ProbabilisticPIR.queryMarginal {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) (θ : Fin K) (n : Fin N) : PMF Q :=
  p.map (fun m ↦ S.query θ m n)

/-- Definitional unfolding of `ProbabilisticPIR.queryMarginal`. -/
lemma ProbabilisticPIR.queryMarginal_def {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) (θ : Fin K) (n : Fin N) :
    S.queryMarginal p θ n = p.map (fun m ↦ S.query θ m n) := by rfl

/-- Perfect query privacy: at every database $n$, the marginal query distribution is invariant
with respect to the requested message index $\theta$. -/
def ProbabilisticPIR.HasQueryPrivacy {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) : Prop :=
  ∀ (n : Fin N) (θ₁ θ₂ : Fin K), S.queryMarginal p θ₁ n = S.queryMarginal p θ₂ n

/-- Characterization of `ProbabilisticPIR.HasQueryPrivacy`. -/
@[simp, grind =]
lemma ProbabilisticPIR.hasQueryPrivacy_iff {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) :
    S.HasQueryPrivacy p ↔
      ∀ (n : Fin N) (θ₁ θ₂ : Fin K), S.queryMarginal p θ₁ n = S.queryMarginal p θ₂ n := by rfl

/-- Perfect query privacy implies zero mutual information $I(\theta ; Q_n^{[\theta]}) = 0$ at
every database $n$ for every prior distribution `π` on the message index $\theta$. -/
theorem ProbabilisticPIR.HasQueryPrivacy.mutualInfo_eq_zero {K N M L : ℕ} {A Q Ans : Type*}
    [Finite Q] [MeasurableSpace Q] [MeasurableSingletonClass Q]
    {S : ProbabilisticPIR K N M L A Q Ans} {p : PMF (Fin M)} (hpriv : S.HasQueryPrivacy p)
    (π : PMF (Fin K)) (n : Fin N) :
    mutualInfoRV Prod.fst (fun ω : Fin K × Fin M ↦ S.query ω.1 ω.2 n)
      (π.prod p).toMeasure = 0 := by
  cases nonempty_fintype Q
  obtain ⟨θ₀, _⟩ := π.support_nonempty
  let q₀ : PMF Q := S.queryMarginal p θ₀ n
  have hpmf : (π.prod p).map (fun ω : Fin K × Fin M ↦ (ω.1, S.query ω.1 ω.2 n)) =
      π.prod q₀ := by
    classical
    ext x
    rcases x with ⟨θ, q⟩
    rw [PMF.map_apply, PMF.prod_apply, tsum_fintype, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single θ]
    · simp only [PMF.prod_apply, Prod.mk.injEq, true_and]
      have hm : S.queryMarginal p θ n q = q₀ q := by rw [hpriv n θ θ₀]
      rw [← hm, ProbabilisticPIR.queryMarginal_def, PMF.map_apply, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs <;> simp
    · intro θ' _ hne
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      split_ifs with h
      · exact absurd (Prod.mk.inj h).1.symm hne
      · rfl
    · simp
  have hprod_meas : (π.prod q₀).toMeasure = π.toMeasure.prod q₀.toMeasure := by
    ext s hs
    rw [Measure.prod_apply hs, PMF.toMeasure_apply _ hs]
    classical
    rw [tsum_fintype, Fintype.sum_prod_type, lintegral_fintype]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hsec : q₀.toMeasure (Prod.mk θ ⁻¹' s) =
        ∑ q : Q, (Prod.mk θ ⁻¹' s).indicator q₀ q := by
      rw [PMF.toMeasure_apply _ (hs.preimage (Measurable.of_discrete)), tsum_fintype]
    rw [hsec, π.toMeasure_apply_singleton θ (measurableSet_singleton θ), mul_comm,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases hmem : (θ, q) ∈ s <;> simp [hmem]
  have hmap_meas : (π.prod p).toMeasure.map (fun ω : Fin K × Fin M ↦ (ω.1, S.query ω.1 ω.2 n)) =
      ((π.prod p).map (fun ω : Fin K × Fin M ↦ (ω.1, S.query ω.1 ω.2 n))).toMeasure :=
    PMF.toMeasure_map (fun ω : Fin K × Fin M ↦ (ω.1, S.query ω.1 ω.2 n)) (π.prod p)
      (Measurable.of_discrete)
  rw [mutualInfoRV_def, hmap_meas, hpmf, hprod_meas, mutualInfo_prod]

/-- Differential-privacy-style $\epsilon$-privacy condition
$\Pr(Q_n^{[k_1]} = q) \le e^\epsilon \Pr(Q_n^{[k_2]} = q)$ across all messages, databases, and
queries. -/
def ProbabilisticPIR.HasEpsPrivacy {K N M L : ℕ} {A Q Ans : Type*}
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) (ε : ℝ) : Prop :=
  ∀ (k₁ k₂ : Fin K) (n : Fin N) (q : Q),
    (S.queryMarginal p k₁ n q).toReal ≤ Real.exp ε * (S.queryMarginal p k₂ n q).toReal

/-- Mutual-information $\rho$-privacy condition $I(\theta ; Q_n^{[\theta]}) \le \rho$ across all
databases $n$. -/
def ProbabilisticPIR.HasMutualInfoPrivacy {K N M L : ℕ} {A Q Ans : Type*}
    [MeasurableSpace Q] (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M))
    (π : PMF (Fin K)) (ρ : ℝ) : Prop :=
  ∀ n : Fin N,
    mutualInfoRV Prod.fst (fun ω : Fin K × Fin M ↦ S.query ω.1 ω.2 n)
      (π.prod p).toMeasure ≤ ENNReal.ofReal ρ

/-- Maximal leakage $\mathcal{L}(\theta \to Q_n^{[\theta]}) =
\log \sum_{q \in Q} \sup_{k \in [1:K]} \Pr(Q_n^{[k]} = q)$ at database $n$. -/
def ProbabilisticPIR.maximalLeakage {K N M L : ℕ} {A Q Ans : Type*} [Fintype Q]
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) (n : Fin N) : ℝ :=
  Real.log (∑ q : Q, ⨆ k : Fin K, (S.queryMarginal p k n q).toReal)

/-- Definitional unfolding of `ProbabilisticPIR.maximalLeakage`. -/
lemma ProbabilisticPIR.maximalLeakage_def {K N M L : ℕ} {A Q Ans : Type*} [Fintype Q]
    (S : ProbabilisticPIR K N M L A Q Ans) (p : PMF (Fin M)) (n : Fin N) :
    S.maximalLeakage p n =
      Real.log (∑ q : Q, ⨆ k : Fin K, (S.queryMarginal p k n q).toReal) := by rfl

/-- Perfect query privacy implies zero maximal leakage $\mathcal{L}(\theta \to Q_n^{[\theta]}) = 0$
whenever $K \ge 1$. -/
theorem ProbabilisticPIR.HasQueryPrivacy.maximalLeakage_eq_zero {K N M L : ℕ} {A Q Ans : Type*}
    [Fintype Q] {S : ProbabilisticPIR K N M L A Q Ans} {p : PMF (Fin M)}
    (hpriv : S.HasQueryPrivacy p) (hK : 1 ≤ K) (n : Fin N) :
    S.maximalLeakage p n = 0 := by
  let k₀ : Fin K := ⟨0, hK⟩
  have : Nonempty (Fin K) := ⟨k₀⟩
  rw [ProbabilisticPIR.maximalLeakage_def]
  have hconst : ∀ q : Q, (⨆ k : Fin K, (S.queryMarginal p k n q).toReal) =
      (S.queryMarginal p k₀ n q).toReal := fun q ↦ by
    have hfun : (fun k : Fin K ↦ (S.queryMarginal p k n q).toReal) =
        fun _ ↦ (S.queryMarginal p k₀ n q).toReal :=
      funext fun k ↦ by rw [hpriv n k k₀]
    rw [hfun, ciSup_const]
  simp_rw [hconst]
  rw [(S.queryMarginal p k₀ n).sum_toReal_eq_one, Real.log_one]

/-! ### Rényi divergence information leakage and uniform-reference complementarity -/

/-- Uniform probability mass function on `Fin M` for any positive $M > 0$. -/
def uniformFinPMF (M : ℕ) (hM : 0 < M) : PMF (Fin M) :=
  @PMF.uniformFintype (Fin M) _ ⟨⟨0, hM⟩⟩

/-- Definitional unfolding of `uniformFinPMF`. -/
lemma uniformFinPMF_def (M : ℕ) (hM : 0 < M) :
    uniformFinPMF M hM = @PMF.uniformFintype (Fin M) _ ⟨⟨0, hM⟩⟩ := by rfl

/-- Pointwise mass `(uniformFinPMF M hM) m = M⁻¹`. -/
@[simp, grind =]
lemma uniformFinPMF_apply {M : ℕ} (hM : 0 < M) (m : Fin M) :
    uniformFinPMF M hM m = (M : ℝ≥0∞)⁻¹ := by
  have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  simp [uniformFinPMF]

/-- Under `[NeZero M]`, `uniformFinPMF M hM` agrees with `PMF.uniformFintype (Fin M)`. -/
@[simp]
lemma uniformFinPMF_eq_uniformFintype (M : ℕ) [NeZero M] (hM : 0 < M) :
    uniformFinPMF M hM = PMF.uniformFintype (Fin M) := by rfl

end Papers.arxiv_2105_08114
