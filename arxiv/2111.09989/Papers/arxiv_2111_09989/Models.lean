module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2111_09989.Defs
public import Papers.arxiv_2111_09989.OptimizationSharp

import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.PDF

/-!
# Concrete Distribution Models for Sequential Anomaly Detection

Constructs concrete `AnomalyProblem` instances over genuine probability measures from Sections 5.8,
6.2, and 7 of Aristomenis Tsopelakos and Georgios Fellouris, *Sequential anomaly detection under
sampling constraints* (`arXiv:2111.09989`), and evaluates their Kullback–Leibler divergences,
effective budgets, and optimal sampling parameters.

## Main declarations

* **KL-summary and prefix-subset helpers**: `minAnomKL_const`, `minNullKL_const`,
  `anomBudget_const`, `nullBudget_const`, `klRatio_const`, `prefixSet`, `prefixSet_def`,
  `mem_prefixSet_iff`, `card_prefixSet`, `card_compl_prefixSet`,
  `prefixSet_mem_admissibleSets`.
* **Gaussian location and general models (`𝕊 = ℝ`)**: `gaussianLocationProblem`,
  `gaussianLocationProblem_anomKL`, `gaussianLocationProblem_nullKL`,
  `gaussianLocationProblem_minAnomKL`, `gaussianLocationProblem_minNullKL`,
  `gaussianLocationProblem_klRatio`, `gaussianLocationProblem_klRatio_const`,
  `gaussianAnomalyProblem`, `gaussianAnomalyProblem_anomKL`, `gaussianAnomalyProblem_nullKL`.
* **Paper Gaussian setups (Sections 5.8 and 7)**: `simHomogProblem`,
  `simHomogProblem_anomKL`, `simHomogProblem_nullKL`, `simHomogProblem_summaries`,
  `simHomogProblem_params_card_eq_one`, `simHomogProblem_params_interior`,
  `simHomogProblem_params_card_eq_six`, `simHeteroProblem`, `simHeteroProblem_anomKL`,
  `simHeteroProblem_nullKL`, `simHeteroProblem_prefix_card_one`,
  `simHeteroProblem_prefix_interior`, `simHeteroProblem_prefix_three`,
  `simHeteroProblem_prefix_card_six`, `heteroErratumProblem`, `heteroErratumProblem_anomKL`,
  `heteroErratumProblem_nullKL`, `heteroErratumProblem_prefix_card_one`,
  `heteroErratumProblem_prefix_card_two`, `heteroErratumProblem_prefix_card_three`.
* **Exponential KL divergence and rate-change model (`𝕊 = ℝ`, Section 6.2)**:
  `expMeasure_ac_expMeasure`, `llr_expMeasure_ae`, `integrable_llr_expMeasure`,
  `klDiv_expMeasure_ne_top`, `toReal_klDiv_expMeasure`, `klDiv_expMeasure`,
  `klDiv_expMeasure_pos`, `expRateProblem`, `expRateProblem_anomKL`, `expRateProblem_nullKL`,
  `expRateProblem_klRatio`, `expRateProblem_singleton_params`.
* **Bernoulli anomaly model (`𝕊 = Bool`)**: `bernoulliProblem`, `bernoulliProblem_anomKL`,
  `bernoulliProblem_nullKL`, `bernoulliProblem_anomKL_eq`, `bernoulliProblem_nullKL_eq`.

## Source correspondence

* `arxiv.tex`:
  - Section 5.8 (`\label{subsec:heterogeneous}`, `\label{I_hetero}`–`\label{ao_lu44}`, lines
    948–984): `heteroErratumProblem` and heterogeneous prefix evaluations.
  - Section 6.2 Remark (lines 1100–1106): `expMeasure_ac_expMeasure`, `llr_expMeasure_ae`,
    `klDiv_expMeasure`, `expRateProblem`, `expRateProblem_klRatio`,
    `expRateProblem_singleton_params`.
  - Section 7 (`\label{sec:simulations}`, lines
    1114–1192): `gaussianLocationProblem`, `simHomogProblem`, `simHeteroProblem`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for downstream checks using
`heteroErratumProblem` and `expRateProblem`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_09989

attribute [local instance] AnomalyProblem.isProb_null AnomalyProblem.isProb_anom
/-! ### KL-summary helpers on constant functions and prefix subsets -/

section Helpers

/-- On a nonempty subset `A`, `minAnomKL` of a constant function equals that constant. -/
theorem minAnomKL_const {M : ℕ} (c : ℝ) {A : Finset (Fin M)} (hA : A.Nonempty) :
    minAnomKL (fun _ ↦ c) A = c := by
  rw [minAnomKL_of_nonempty _ _ hA]
  exact le_antisymm (Finset.inf'_le _ hA.choose_spec) (Finset.le_inf' hA _ fun _ _ ↦ le_rfl)

/-- On a subset `A` with nonempty complement, `minNullKL` of a constant function equals that
constant. -/
theorem minNullKL_const {M : ℕ} (c : ℝ) {A : Finset (Fin M)} (hAc : Aᶜ.Nonempty) :
    minNullKL (fun _ ↦ c) A = c := by
  rw [minNullKL_def]; exact minAnomKL_const c hAc

/-- On a nonempty subset `A`, `anomBudget` of a nonzero constant function equals `|A|`. -/
theorem anomBudget_const {M : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Finset (Fin M)} (hA : A.Nonempty) :
    anomBudget (fun _ ↦ c) A = (A.card : ℝ) := by
  rw [anomBudget_def, minAnomKL_const c hA]; simp [div_self hc]

/-- On a subset `A` with nonempty complement, `nullBudget` of a nonzero constant function equals
`|Aᶜ|`. -/
theorem nullBudget_const {M : ℕ} {c : ℝ} (hc : c ≠ 0) {A : Finset (Fin M)} (hAc : Aᶜ.Nonempty) :
    nullBudget (fun _ ↦ c) A = (Aᶜ.card : ℝ) := by
  rw [nullBudget_def]; exact anomBudget_const hc hAc

/-- When `A` and `Aᶜ` are both nonempty, `klRatio` of constant KL vectors equals `c₁ / c₂`. -/
theorem klRatio_const {M : ℕ} (c₁ c₂ : ℝ) {A : Finset (Fin M)} (hA : A.Nonempty)
    (hAc : Aᶜ.Nonempty) :
    klRatio (fun _ ↦ c₁) (fun _ ↦ c₂) A = c₁ / c₂ := by
  rw [klRatio_def, minAnomKL_const c₁ hA, minNullKL_const c₂ hAc]

/-- Canonical prefix subset `{i : Fin M | i.val < k}` representing `{1, ..., k}` in `Fin M`. -/
def prefixSet (M k : ℕ) : Finset (Fin M) :=
  Finset.univ.filter fun i : Fin M ↦ i.val < k

/-- Definitional unfolding of `prefixSet`. -/
theorem prefixSet_def (M k : ℕ) :
    prefixSet M k = Finset.univ.filter fun i : Fin M ↦ i.val < k := rfl

@[simp]
theorem mem_prefixSet_iff {M k : ℕ} {i : Fin M} : i ∈ prefixSet M k ↔ i.val < k := by
  simp [prefixSet_def]

@[simp]
theorem card_prefixSet {M k : ℕ} (hk : k ≤ M) : (prefixSet M k).card = k := by
  have heq : prefixSet M k = (Finset.univ : Finset (Fin k)).map
      ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext i
    simp only [mem_prefixSet_iff, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk,
      true_and]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, Finset.card_map, Finset.card_fin]

@[simp]
theorem card_compl_prefixSet {M k : ℕ} (hk : k ≤ M) : (prefixSet M k)ᶜ.card = M - k := by
  rw [Finset.card_compl, Fintype.card_fin, card_prefixSet hk]

/-- A prefix subset `prefixSet prob.M k` with `k ≤ prob.M` is admissible iff `prob.l ≤ k ≤ prob.u`.
-/
theorem prefixSet_mem_admissibleSets {𝕊 : Type*} [MeasurableSpace 𝕊] (prob : AnomalyProblem 𝕊)
    {k : ℕ} (hk : k ≤ prob.M) :
    prefixSet prob.M k ∈ prob.admissibleSets ↔ prob.l ≤ k ∧ k ≤ prob.u := by
  rw [AnomalyProblem.mem_admissibleSets_iff, card_prefixSet hk]

private lemma inf'_div_two {M : ℕ} {A : Finset (Fin M)} (hA : A.Nonempty) (f : Fin M → ℝ) :
    A.inf' hA (fun i ↦ f i / 2) = A.inf' hA f / 2 := by
  apply le_antisymm
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_mem_eq_inf' hA f
    exact (Finset.inf'_le _ hi).trans_eq (by rw [hmin])
  · exact Finset.le_inf' hA _ fun i hi ↦
      div_le_div_of_nonneg_right (Finset.inf'_le _ hi) (by positivity)

private lemma nonempty_and_compl_of_admissible {𝕊 : Type*} [MeasurableSpace 𝕊]
    (prob : AnomalyProblem 𝕊) {A : Finset (Fin prob.M)} (hA : A ∈ prob.admissibleSets)
    (hl0 : 0 < prob.l) (huM : prob.u < prob.M) : A.Nonempty ∧ Aᶜ.Nonempty := by
  rw [AnomalyProblem.mem_admissibleSets_iff] at hA
  have hc : Aᶜ.card = prob.M - A.card := by rw [Finset.card_compl, Fintype.card_fin]
  exact ⟨Finset.card_pos.1 (by omega), Finset.card_pos.1 (by omega)⟩

private lemma twoStep_inf'_prefixSet {M m k : ℕ} {a b : ℝ} (hab : a ≤ b) (hk : 1 ≤ k)
    (hm : 1 ≤ m) (hkM : k ≤ M) :
    (prefixSet M k).inf' ⟨⟨0, by omega⟩, by rw [mem_prefixSet_iff]; exact hk⟩
      (fun i : Fin M ↦ if i.val < m then a else b) = a := by
  have h0 : (⟨0, by omega⟩ : Fin M) ∈ prefixSet M k := by rw [mem_prefixSet_iff]; exact hk
  refine le_antisymm ((Finset.inf'_le _ h0).trans_eq (ite_eq_left hm))
    (Finset.le_inf' _ _ fun i _ ↦ ?_)
  split_ifs <;> linarith

private lemma twoStep_inf'_compl_prefixSet_lt {M m k : ℕ} {a b : ℝ} (hab : a ≤ b) (hkm : k < m)
    (hmM : m ≤ M) :
    (prefixSet M k)ᶜ.inf' ⟨⟨k, by omega⟩, by rw [Finset.mem_compl, mem_prefixSet_iff]; simp⟩
      (fun i : Fin M ↦ if i.val < m then a else b) = a := by
  have hk : (⟨k, by omega⟩ : Fin M) ∈ (prefixSet M k)ᶜ := by
    rw [Finset.mem_compl, mem_prefixSet_iff]; simp
  refine le_antisymm ((Finset.inf'_le _ hk).trans_eq (ite_eq_left hkm))
    (Finset.le_inf' _ _ fun i _ ↦ ?_)
  split_ifs <;> linarith

private lemma twoStep_inf'_compl_prefixSet_ge {M m k : ℕ} {a b : ℝ} (hmk : m ≤ k) (hkM : k < M) :
    (prefixSet M k)ᶜ.inf' ⟨⟨k, by omega⟩, by rw [Finset.mem_compl, mem_prefixSet_iff]; simp⟩
      (fun i : Fin M ↦ if i.val < m then a else b) = b := by
  have hk : (⟨k, by omega⟩ : Fin M) ∈ (prefixSet M k)ᶜ := by
    rw [Finset.mem_compl, mem_prefixSet_iff]; simp
  refine le_antisymm ((Finset.inf'_le _ hk).trans_eq (ite_eq_right (not_lt.2 hmk)))
    (Finset.le_inf' _ _ fun i hi ↦ ?_)
  simp only [Finset.mem_compl, mem_prefixSet_iff, not_lt] at hi
  rw [ite_eq_right (not_lt.2 (hmk.trans hi))]

private lemma sum_prefixSet_twoStep {M m k : ℕ} (hkM : k ≤ M) (a b : ℝ) :
    ∑ i ∈ prefixSet M k, (if i.val < m then a else b) =
      ((min k m : ℕ) : ℝ) * a + ((k - min k m : ℕ) : ℝ) * b := by
  classical
  have hsub : prefixSet M (min k m) ⊆ prefixSet M k := fun i hi ↦ by
    simp only [mem_prefixSet_iff] at hi ⊢; exact lt_of_lt_of_le hi (min_le_left _ _)
  rw [← Finset.sum_sdiff hsub]
  have h1 : ∑ i ∈ prefixSet M k \ prefixSet M (min k m), (if i.val < m then a else b) =
      ((k - min k m : ℕ) : ℝ) * b := by
    have hc : ∀ i ∈ prefixSet M k \ prefixSet M (min k m),
        (if i.val < m then a else b) = b := fun i hi ↦ by
      simp only [Finset.mem_sdiff, mem_prefixSet_iff, not_lt, lt_min_iff, not_and] at hi
      exact ite_eq_right (not_lt.2 (hi.2 hi.1))
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      Finset.card_sdiff_of_subset hsub, card_prefixSet hkM,
      card_prefixSet ((min_le_left k m).trans hkM)]
  have h2 : ∑ i ∈ prefixSet M (min k m), (if i.val < m then a else b) =
      ((min k m : ℕ) : ℝ) * a := by
    have hc : ∀ i ∈ prefixSet M (min k m), (if i.val < m then a else b) = a := fun i hi ↦ by
      simp only [mem_prefixSet_iff] at hi
      exact ite_eq_left (lt_of_lt_of_le hi (min_le_right _ _))
    rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul,
      card_prefixSet ((min_le_left k m).trans hkM)]
  rw [h1, h2, add_comm]

private lemma sum_compl_prefixSet_twoStep {M m k : ℕ} (hkM : k ≤ M) (hmM : m ≤ M) (a b : ℝ) :
    ∑ i ∈ (prefixSet M k)ᶜ, (if i.val < m then a else b) =
      ((max k m - k : ℕ) : ℝ) * a + ((M - max k m : ℕ) : ℝ) * b := by
  have huniv : prefixSet M M = Finset.univ := by ext i; simp
  have hadd : ∑ i ∈ prefixSet M k, (if i.val < m then a else b) +
      ∑ i ∈ (prefixSet M k)ᶜ, (if i.val < m then a else b) =
      ∑ i ∈ prefixSet M M, (if i.val < m then a else b) := by
    rw [huniv]; exact Finset.sum_add_sum_compl _ _
  have hfull := sum_prefixSet_twoStep (M := M) (m := m) (k := M) le_rfl a b
  have hpref := sum_prefixSet_twoStep (M := M) (m := m) (k := k) hkM a b
  rw [min_eq_right hmM] at hfull
  have h1 : (m : ℝ) - ((min k m : ℕ) : ℝ) = ((max k m - k : ℕ) : ℝ) := by
    rcases le_total k m with h | h
    · rw [min_eq_left h, max_eq_right h, Nat.cast_sub h]
    · rw [min_eq_right h, max_eq_left h, Nat.sub_self, Nat.cast_zero, sub_self]
  have h2 : ((M - m : ℕ) : ℝ) - ((k - min k m : ℕ) : ℝ) = ((M - max k m : ℕ) : ℝ) := by
    rcases le_total k m with h | h
    · rw [min_eq_left h, max_eq_right h, Nat.sub_self, Nat.cast_zero, sub_zero]
    · rw [min_eq_right h, max_eq_left h, Nat.cast_sub hmM, Nat.cast_sub h, Nat.cast_sub hkM]
      ring
  have hsub_a : (m : ℝ) * a - ((min k m : ℕ) : ℝ) * a = ((max k m - k : ℕ) : ℝ) * a := by
    rw [← sub_mul, h1]
  have hsub_b : ((M - m : ℕ) : ℝ) * b - ((k - min k m : ℕ) : ℝ) * b =
      ((M - max k m : ℕ) : ℝ) * b := by
    rw [← sub_mul, h2]
  linarith

private lemma twoStep_prefix_summaries {M m k : ℕ} {I J : Fin M → ℝ} {a b : ℝ} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a ≤ b) (hk1 : 1 ≤ k) (hkM : k < M) (hm1 : 1 ≤ m) (hmM : m ≤ M)
    (hI : I = fun i : Fin M ↦ if i.val < m then a else b)
    (hJ : J = fun i : Fin M ↦ if i.val < m then a else b) :
    minAnomKL I (prefixSet M k) = a ∧
      minNullKL J (prefixSet M k) = (if k < m then a else b) ∧
      anomBudget I (prefixSet M k) =
        ((min k m : ℕ) : ℝ) + ((k - min k m : ℕ) : ℝ) * (a / b) ∧
      nullBudget J (prefixSet M k) = if k < m then
        ((m - k : ℕ) : ℝ) + ((M - m : ℕ) : ℝ) * (a / b) else ((M - k : ℕ) : ℝ) := by
  have hAne : (prefixSet M k).Nonempty := ⟨⟨0, by omega⟩, by rw [mem_prefixSet_iff]; exact hk1⟩
  have hAc : (prefixSet M k)ᶜ.Nonempty :=
    ⟨⟨k, hkM⟩, by rw [Finset.mem_compl, mem_prefixSet_iff]; simp⟩
  have hIa : minAnomKL I (prefixSet M k) = a := by
    rw [minAnomKL_of_nonempty _ _ hAne, hI]
    exact twoStep_inf'_prefixSet hab hk1 hm1 hkM.le
  have hJa : minNullKL J (prefixSet M k) = if k < m then a else b := by
    rw [minNullKL_def, minAnomKL_of_nonempty _ _ hAc, hJ]
    split_ifs with hkm
    · exact twoStep_inf'_compl_prefixSet_lt hab hkm hmM
    · exact twoStep_inf'_compl_prefixSet_ge (not_lt.1 hkm) hkM
  have hKa : anomBudget I (prefixSet M k) =
      ((min k m : ℕ) : ℝ) + ((k - min k m : ℕ) : ℝ) * (a / b) := by
    rw [anomBudget_def, hIa]
    have hterm : ∀ i : Fin M, a / I i = if i.val < m then (1 : ℝ) else a / b := fun i ↦ by
      rw [hI]; dsimp only; split_ifs
      · exact div_self ha
      · rfl
    simp_rw [hterm, sum_prefixSet_twoStep hkM.le (1 : ℝ) (a / b), mul_one]
  have hKc : nullBudget J (prefixSet M k) = if k < m then
      ((m - k : ℕ) : ℝ) + ((M - m : ℕ) : ℝ) * (a / b) else ((M - k : ℕ) : ℝ) := by
    rw [nullBudget_def, anomBudget_def, ← minNullKL_def, hJa]
    split_ifs with hkm
    · have hterm : ∀ i : Fin M, a / J i = if i.val < m then (1 : ℝ) else a / b := fun i ↦ by
        rw [hJ]; dsimp only; split_ifs
        · exact div_self ha
        · rfl
      simp_rw [hterm, sum_compl_prefixSet_twoStep hkM.le hmM (1 : ℝ) (a / b),
        max_eq_right hkm.le, mul_one]
    · have hmk : m ≤ k := not_lt.1 hkm
      have heq : ∀ i ∈ (prefixSet M k)ᶜ, b / J i = 1 := fun i hi ↦ by
        simp only [Finset.mem_compl, mem_prefixSet_iff, not_lt] at hi
        rw [hJ]; dsimp only; rw [ite_eq_right (not_lt.2 (hmk.trans hi)), div_self hb]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul, mul_one,
        card_compl_prefixSet hkM.le]
  exact ⟨hIa, hJa, hKa, hKc⟩

end Helpers

/-! ### Gaussian location and general Gaussian anomaly models -/

section GaussianLocation

variable {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
  (μ : Fin M → ℝ) (hμ : ∀ i, μ i ≠ 0)

/-- Gaussian location sequential anomaly detection problem over `ℝ`, with null distribution
`gaussianReal 0 1` and anomalous distribution `gaussianReal (μ i) 1` at each source `i`. -/
noncomputable def gaussianLocationProblem : AnomalyProblem ℝ where
  M := M
  l := l
  u := u
  hl_le := hl_le
  hu_le := hu_le
  hl_eq := hl_eq
  nullMeasure := fun _ ↦ gaussianReal 0 1
  anomMeasure := fun i ↦ gaussianReal (μ i) 1
  isProb_null := fun _ ↦ inferInstance
  isProb_anom := fun _ ↦ inferInstance
  klAnom_pos := fun i ↦ by
    rw [InformationTheory.klDiv_gaussianReal_same_var (μ i) 0 one_ne_zero, ENNReal.ofReal_pos]
    have hne := hμ i; positivity
  klAnom_ne_top := fun _ ↦ InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero
  klNull_pos := fun i ↦ by
    rw [InformationTheory.klDiv_gaussianReal_same_var 0 (μ i) one_ne_zero, ENNReal.ofReal_pos]
    have hne : (0 : ℝ) - μ i ≠ 0 := sub_ne_zero.mpr (hμ i).symm; positivity
  klNull_ne_top := fun _ ↦ InformationTheory.klDiv_gaussianReal_ne_top one_ne_zero one_ne_zero

@[simp] theorem gaussianLocationProblem_M :
    (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).M = M := rfl
@[simp] theorem gaussianLocationProblem_l :
    (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).l = l := rfl
@[simp] theorem gaussianLocationProblem_u :
    (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).u = u := rfl
@[simp] theorem gaussianLocationProblem_nullMeasure (i : Fin M) :
    (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).nullMeasure i = gaussianReal 0 1 := rfl
@[simp] theorem gaussianLocationProblem_anomMeasure (i : Fin M) :
    (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).anomMeasure i = gaussianReal (μ i) 1 := rfl

/-- Closed-form anomalous KL divergence `(μ i) ^ 2 / 2` for `gaussianLocationProblem`. -/
@[simp]
theorem gaussianLocationProblem_anomKL (i : Fin M) :
    (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).anomKL i = (μ i) ^ 2 / 2 := by
  have hdef := AnomalyProblem.anomKL_def (gaussianLocationProblem hl_le hu_le hl_eq μ hμ) i
  rw [gaussianLocationProblem_anomMeasure, gaussianLocationProblem_nullMeasure,
    InformationTheory.toReal_klDiv_gaussianReal_same_var (μ i) 0 one_ne_zero] at hdef
  rw [hdef]; norm_num

/-- Closed-form null KL divergence `(μ i) ^ 2 / 2` for `gaussianLocationProblem`. -/
@[simp]
theorem gaussianLocationProblem_nullKL (i : Fin M) :
    (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).nullKL i = (μ i) ^ 2 / 2 := by
  have hdef := AnomalyProblem.nullKL_def (gaussianLocationProblem hl_le hu_le hl_eq μ hμ) i
  rw [gaussianLocationProblem_nullMeasure, gaussianLocationProblem_anomMeasure,
    InformationTheory.toReal_klDiv_gaussianReal_same_var 0 (μ i) one_ne_zero] at hdef
  rw [hdef]; norm_num

/-- Minimum anomalous KL divergence on a nonempty subset `A` in `gaussianLocationProblem`. -/
theorem gaussianLocationProblem_minAnomKL {A : Finset (Fin M)} (hA : A.Nonempty) :
    minAnomKL (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).anomKL A =
      A.inf' hA (fun i ↦ (μ i) ^ 2) / 2 := by
  let prob := gaussianLocationProblem hl_le hu_le hl_eq μ hμ
  have hmin : minAnomKL (M := M) prob.anomKL A = A.inf' hA prob.anomKL :=
    minAnomKL_of_nonempty (M := M) prob.anomKL A hA
  have heq : A.inf' hA (prob.anomKL : Fin M → ℝ) = A.inf' hA fun i ↦ (μ i) ^ 2 / 2 :=
    congrArg (A.inf' hA) (funext (gaussianLocationProblem_anomKL hl_le hu_le hl_eq μ hμ))
  exact hmin.trans (heq.trans (inf'_div_two hA fun i ↦ (μ i) ^ 2))

/-- Minimum null KL divergence on a subset `A` with nonempty complement in
`gaussianLocationProblem`. -/
theorem gaussianLocationProblem_minNullKL {A : Finset (Fin M)} (hAc : Aᶜ.Nonempty) :
    minNullKL (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).nullKL A =
      Aᶜ.inf' hAc (fun i ↦ (μ i) ^ 2) / 2 := by
  let prob := gaussianLocationProblem hl_le hu_le hl_eq μ hμ
  have hmin : minNullKL (M := M) prob.nullKL A = Aᶜ.inf' hAc prob.nullKL :=
    (minNullKL_def (M := M) prob.nullKL A).trans (minAnomKL_of_nonempty (M := M) prob.nullKL Aᶜ hAc)
  have heq : Aᶜ.inf' hAc (prob.nullKL : Fin M → ℝ) = Aᶜ.inf' hAc fun i ↦ (μ i) ^ 2 / 2 :=
    congrArg (Aᶜ.inf' hAc) (funext (gaussianLocationProblem_nullKL hl_le hu_le hl_eq μ hμ))
  exact hmin.trans (heq.trans (inf'_div_two hAc fun i ↦ (μ i) ^ 2))

/-- Closed-form KL ratio `θ_A` for `gaussianLocationProblem` when `A` and `Aᶜ` are nonempty. -/
theorem gaussianLocationProblem_klRatio {A : Finset (Fin M)} (hA : A.Nonempty)
    (hAc : Aᶜ.Nonempty) :
    klRatio (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).anomKL
        (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).nullKL A =
      (A.inf' hA fun i ↦ (μ i) ^ 2) / (Aᶜ.inf' hAc fun j ↦ (μ j) ^ 2) := by
  have h1 := gaussianLocationProblem_minAnomKL hl_le hu_le hl_eq μ hμ hA
  have h2 := gaussianLocationProblem_minNullKL hl_le hu_le hl_eq μ hμ hAc
  refine (klRatio_def (M := M) _ _ A).trans ?_
  calc minAnomKL (M := M) (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).anomKL A /
        minNullKL (M := M) (gaussianLocationProblem hl_le hu_le hl_eq μ hμ).nullKL A
      = (A.inf' hA (fun i ↦ (μ i) ^ 2) / 2) /
          (Aᶜ.inf' hAc (fun i ↦ (μ i) ^ 2) / 2) := congrArg₂ (· / ·) h1 h2
    _ = (A.inf' hA fun i ↦ (μ i) ^ 2) / (Aᶜ.inf' hAc fun j ↦ (μ j) ^ 2) := by
        rw [div_div_div_cancel_right₀ (by norm_num)]

/-- In a homogeneous Gaussian location problem, `klRatio` equals `1` whenever `A` and `Aᶜ` are
nonempty. -/
theorem gaussianLocationProblem_klRatio_const (c : ℝ) (hc : c ≠ 0) {A : Finset (Fin M)}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    klRatio (gaussianLocationProblem hl_le hu_le hl_eq (fun _ ↦ c) (fun _ ↦ hc)).anomKL
        (gaussianLocationProblem hl_le hu_le hl_eq (fun _ ↦ c) (fun _ ↦ hc)).nullKL A = 1 := by
  rw [gaussianLocationProblem_klRatio hl_le hu_le hl_eq _ _ hA hAc]
  have h1 : A.inf' hA (fun _ ↦ c ^ 2) = c ^ 2 :=
    le_antisymm (Finset.inf'_le _ hA.choose_spec) (Finset.le_inf' hA _ fun _ _ ↦ le_rfl)
  have h2 : Aᶜ.inf' hAc (fun _ ↦ c ^ 2) = c ^ 2 :=
    le_antisymm (Finset.inf'_le _ hAc.choose_spec) (Finset.le_inf' hAc _ fun _ _ ↦ le_rfl)
  rw [h1, h2, div_self (pow_ne_zero 2 hc)]

end GaussianLocation

section GaussianGeneral

variable {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
  (m₀ m₁ : Fin M → ℝ) (v₀ v₁ : Fin M → ℝ≥0) (hv₀ : ∀ i, v₀ i ≠ 0) (hv₁ : ∀ i, v₁ i ≠ 0)
  (hne : ∀ i, m₁ i ≠ m₀ i ∨ v₁ i ≠ v₀ i)

/-- General univariate Gaussian sequential anomaly detection problem over `ℝ`, with source-dependent
means and nonzero variances `(m₀ i, v₀ i)` under the null and `(m₁ i, v₁ i)` under the alternative.
-/
noncomputable def gaussianAnomalyProblem : AnomalyProblem ℝ where
  M := M
  l := l
  u := u
  hl_le := hl_le
  hu_le := hu_le
  hl_eq := hl_eq
  nullMeasure := fun i ↦ gaussianReal (m₀ i) (v₀ i)
  anomMeasure := fun i ↦ gaussianReal (m₁ i) (v₁ i)
  isProb_null := fun _ ↦ inferInstance
  isProb_anom := fun _ ↦ inferInstance
  klAnom_pos := fun i ↦ by
    rw [pos_iff_ne_zero, ne_eq, InformationTheory.klDiv_eq_zero_iff, gaussianReal_ext_iff]
    rintro ⟨hm, hv⟩; exact (hne i).elim (fun h ↦ h hm) (fun h ↦ h hv)
  klAnom_ne_top := fun i ↦ InformationTheory.klDiv_gaussianReal_ne_top (hv₁ i) (hv₀ i)
  klNull_pos := fun i ↦ by
    rw [pos_iff_ne_zero, ne_eq, InformationTheory.klDiv_eq_zero_iff, gaussianReal_ext_iff]
    rintro ⟨hm, hv⟩; exact (hne i).elim (fun h ↦ h hm.symm) (fun h ↦ h hv.symm)
  klNull_ne_top := fun i ↦ InformationTheory.klDiv_gaussianReal_ne_top (hv₀ i) (hv₁ i)

@[simp] theorem gaussianAnomalyProblem_M :
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne).M = M := rfl
@[simp] theorem gaussianAnomalyProblem_l :
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne).l = l := rfl
@[simp] theorem gaussianAnomalyProblem_u :
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne).u = u := rfl
@[simp] theorem gaussianAnomalyProblem_nullMeasure (i : Fin M) :
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne).nullMeasure i =
      gaussianReal (m₀ i) (v₀ i) := rfl
@[simp] theorem gaussianAnomalyProblem_anomMeasure (i : Fin M) :
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne).anomMeasure i =
      gaussianReal (m₁ i) (v₁ i) := rfl

/-- Closed-form anomalous KL divergence `D_KL(N(m₁ i, v₁ i) ‖ N(m₀ i, v₀ i))` for
`gaussianAnomalyProblem`. -/
@[simp]
theorem gaussianAnomalyProblem_anomKL (i : Fin M) :
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne).anomKL i =
      2⁻¹ * (Real.log ((v₀ i : ℝ) / v₁ i) + ((v₁ i : ℝ) + (m₁ i - m₀ i) ^ 2) / v₀ i - 1) := by
  have hdef := AnomalyProblem.anomKL_def
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne) i
  rw [gaussianAnomalyProblem_anomMeasure, gaussianAnomalyProblem_nullMeasure,
    InformationTheory.toReal_klDiv_gaussianReal (m₁ i) (m₀ i) (hv₁ i) (hv₀ i)] at hdef
  exact hdef

/-- Closed-form null KL divergence `D_KL(N(m₀ i, v₀ i) ‖ N(m₁ i, v₁ i))` for
`gaussianAnomalyProblem`. -/
@[simp]
theorem gaussianAnomalyProblem_nullKL (i : Fin M) :
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne).nullKL i =
      2⁻¹ * (Real.log ((v₁ i : ℝ) / v₀ i) + ((v₀ i : ℝ) + (m₀ i - m₁ i) ^ 2) / v₁ i - 1) := by
  have hdef := AnomalyProblem.nullKL_def
    (gaussianAnomalyProblem hl_le hu_le hl_eq m₀ m₁ v₀ v₁ hv₀ hv₁ hne) i
  rw [gaussianAnomalyProblem_nullMeasure, gaussianAnomalyProblem_anomMeasure,
    InformationTheory.toReal_klDiv_gaussianReal (m₀ i) (m₁ i) (hv₀ i) (hv₁ i)] at hdef
  exact hdef

end GaussianGeneral

/-! ### Concrete Gaussian setups from Sections 5.8 and 7 -/

section ConcreteGaussianSetups

/-- Homogeneous Gaussian location simulation problem from Section 7: `M = 10`, `l = 1`, `u = 6`,
and common alternative mean `μ = 1 / 2` (so `I_i = J_i = 1 / 8`). -/
noncomputable def simHomogProblem : AnomalyProblem ℝ :=
  gaussianLocationProblem (M := 10) (l := 1) (u := 6) (by omega) (by omega)
    (fun h ↦ by omega) (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num)

/-- Definitional unfolding of `simHomogProblem`. -/
theorem simHomogProblem_def :
    simHomogProblem = gaussianLocationProblem (M := 10) (l := 1) (u := 6) (by omega) (by omega)
      (fun h ↦ by omega) (fun _ ↦ 1 / 2) (fun _ ↦ by norm_num) := rfl

@[simp] theorem simHomogProblem_M : simHomogProblem.M = 10 := rfl
@[simp] theorem simHomogProblem_l : simHomogProblem.l = 1 := rfl
@[simp] theorem simHomogProblem_u : simHomogProblem.u = 6 := rfl

@[simp]
theorem simHomogProblem_anomKL (i : Fin simHomogProblem.M) :
    simHomogProblem.anomKL i = 1 / 8 := by
  have h := gaussianLocationProblem_anomKL (M := 10) (l := 1) (u := 6) (by omega) (by omega)
    (fun h ↦ by omega) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) ⟨i.val, i.isLt⟩
  change simHomogProblem.anomKL i = _ at h
  rw [h]; norm_num

@[simp]
theorem simHomogProblem_nullKL (i : Fin simHomogProblem.M) :
    simHomogProblem.nullKL i = 1 / 8 := by
  have h := gaussianLocationProblem_nullKL (M := 10) (l := 1) (u := 6) (by omega) (by omega)
    (fun h ↦ by omega) (fun _ ↦ (1 / 2 : ℝ)) (fun _ ↦ by norm_num) ⟨i.val, i.isLt⟩
  change simHomogProblem.nullKL i = _ at h
  rw [h]; norm_num

/-- KL summaries and effective budgets on every admissible subset `A` of `simHomogProblem`. -/
theorem simHomogProblem_summaries {A : Finset (Fin simHomogProblem.M)}
    (hA : A ∈ simHomogProblem.admissibleSets) :
    minAnomKL simHomogProblem.anomKL A = 1 / 8 ∧
      minNullKL simHomogProblem.nullKL A = 1 / 8 ∧
      klRatio simHomogProblem.anomKL simHomogProblem.nullKL A = 1 ∧
      anomBudget simHomogProblem.anomKL A = (A.card : ℝ) ∧
      nullBudget simHomogProblem.nullKL A = (Aᶜ.card : ℝ) := by
  obtain ⟨hAne, hAc⟩ := nonempty_and_compl_of_admissible simHomogProblem hA (by decide) (by decide)
  have hI : simHomogProblem.anomKL = fun _ ↦ (1 / 8 : ℝ) := funext simHomogProblem_anomKL
  have hJ : simHomogProblem.nullKL = fun _ ↦ (1 / 8 : ℝ) := funext simHomogProblem_nullKL
  rw [hI, hJ]
  exact ⟨minAnomKL_const _ hAne, minNullKL_const _ hAc,
    (klRatio_const (1 / 8) (1 / 8) hAne hAc).trans (by norm_num),
    anomBudget_const (by norm_num) hAne, nullBudget_const (by norm_num) hAc⟩

/-- Sharp and paper optimization parameters for `simHomogProblem` at `|A| = 1`, `r = 1`, `K = 5`.
-/
theorem simHomogProblem_params_card_eq_one {A : Finset (Fin simHomogProblem.M)}
    (hA : A ∈ simHomogProblem.admissibleSets) (hcard : A.card = 1) :
    xOptSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 0 ∧
      yOptSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 9 ∧
      xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 0 ∧
      yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 9 ∧
      fullSamplingThresholdSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 9 ∧
      fullSamplingThreshold 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 9 ∧
      asympDenomSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 72 ∧
      asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 72 ∧
      asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 10 = 1 / 8 := by
  obtain ⟨_, hJa, _, _, hKc⟩ := simHomogProblem_summaries hA
  have hM10 : (simHomogProblem.M : ℝ) = 10 := rfl
  have hcAc : (Aᶜ.card : ℝ) = 9 := by
    have hc : Aᶜ.card = 9 := by rw [Finset.card_compl, Fintype.card_fin, hcard]; rfl
    rw [hc]; norm_num
  have hagr := fun K : ℝ ↦ xyOptSharp_eq_xyOpt_of_card_eq_l (l := 1) (u := 6)
    (M := simHomogProblem.M) (A := A) (r := 1) (K := K) (by simp) (by omega) hcard
    simHomogProblem.anomKL_pos simHomogProblem.nullKL_pos (Or.inr (Or.inl le_rfl))
  have hx : ∀ K, xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K = 0 := fun _ ↦
    xOpt_eq_of_card_eq_l_le (by omega) hcard (Or.inr le_rfl)
  have hy5 : yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 9 := by
    rw [yOpt_eq_of_card_eq_l_le (by omega) hcard (Or.inr le_rfl), hKc, hcAc]; norm_num
  have hyM :
      yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 simHomogProblem.M = 1 := by
    rw [yOpt_eq_of_card_eq_l_le (by omega) hcard (Or.inr le_rfl), hKc, hcAc, hM10]; norm_num
  have hQ : fullSamplingThreshold 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 9 := by
    rw [fullSamplingThreshold_def, hx _, hyM, hKc, hcAc]; ring
  have hQSharp :
      fullSamplingThresholdSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 9 := by
    rw [fullSamplingThresholdSharp_def, (hagr _).1, (hagr _).2, ← fullSamplingThreshold_def, hQ]
  have hd : ∀ K, asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K =
      yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K * (1 / 8) := fun K ↦ by
    rw [asympDenom_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), hJa]
  have hdS5 :
      asympDenomSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 72 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), (hagr 5).2, hy5, hJa]; norm_num
  have hy10 : yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 10 = 1 := by
    rw [← hM10]; exact hyM
  exact ⟨(hagr 5).1.trans (hx 5), (hagr 5).2.trans hy5, hx 5, hy5, hQSharp, hQ, hdS5,
    (hd 5).trans (by rw [hy5]; norm_num), (hd 10).trans (by rw [hy10]; norm_num)⟩

/-- Sharp and paper optimization parameters for `simHomogProblem` in the interior regime
`1 < |A| < 6` at `r = 1`, `K = 5`. -/
theorem simHomogProblem_params_interior {A : Finset (Fin simHomogProblem.M)}
    (hA : A ∈ simHomogProblem.admissibleSets) (hlA : 1 < A.card) (hAu : A.card < 6) :
    xOptSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 2 ∧
      yOptSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 2 ∧
      xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 2 ∧
      yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 2 ∧
      fullSamplingThresholdSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 10 ∧
      fullSamplingThreshold 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 10 ∧
      asympDenomSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 16 ∧
      asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 16 ∧
      asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 10 = 1 / 8 := by
  obtain ⟨_, hJa, hθ, hKa, hKc⟩ := simHomogProblem_summaries hA
  have hM10 : (simHomogProblem.M : ℝ) = 10 := rfl
  have hsumK : (A.card : ℝ) + (Aᶜ.card : ℝ) = 10 := by
    have hsum : A.card + Aᶜ.card = 10 := by
      calc A.card + Aᶜ.card = simHomogProblem.M := Finset.card_add_card_compl A
        _ = 10 := rfl
    exact_mod_cast hsum
  have hx5 : xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 2 := by
    rw [xOpt_eq_of_lt_lt (by omega) hlA hAu, hKa, hKc, hθ, div_one, one_mul, hsumK]; norm_num
  have hy5 : yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 2 := by
    rw [yOpt_eq_of_lt_lt (by omega) hlA hAu, hKa, hKc, hθ, div_one, one_mul, add_comm, hsumK]
    norm_num
  have hxM :
      xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 simHomogProblem.M = 1 := by
    rw [xOpt_eq_of_lt_lt (by omega) hlA hAu, hKa, hKc, hθ, div_one, one_mul, hsumK, hM10]; norm_num
  have hyM :
      yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 simHomogProblem.M = 1 := by
    rw [yOpt_eq_of_lt_lt (by omega) hlA hAu, hKa, hKc, hθ, div_one, one_mul, add_comm, hsumK, hM10]
    norm_num
  have hQ : fullSamplingThreshold 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 10 := by
    rw [fullSamplingThreshold_def, hxM, hyM, hKa, hKc]; linarith
  have hxS := fun K : ℝ ↦ xOptSharp_eq_xOpt_of_lt_lt (I := simHomogProblem.anomKL)
    (J := simHomogProblem.nullKL) (A := A) (r := 1) (K := K) (by omega) hlA hAu
  have hyS := fun K : ℝ ↦ yOptSharp_eq_yOpt_of_lt_lt (I := simHomogProblem.anomKL)
    (J := simHomogProblem.nullKL) (A := A) (r := 1) (K := K) (by omega) hlA hAu
  have hQSharp :
      fullSamplingThresholdSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 10 := by
    rw [fullSamplingThresholdSharp_def, hxS _, hyS _, ← fullSamplingThreshold_def, hQ]
  have hd : ∀ K, asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K =
      yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K * (1 / 8) := fun K ↦ by
    rw [asympDenom_def, ite_eq_right (by omega), ite_eq_left ⟨hlA, hAu⟩, hJa]
  have hdS5 :
      asympDenomSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 1 / 16 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_left ⟨hlA, hAu⟩, hyS 5, hy5, hJa]
    norm_num
  have hy10 : yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 10 = 1 := by
    rw [← hM10]; exact hyM
  exact ⟨(hxS 5).trans hx5, (hyS 5).trans hy5, hx5, hy5, hQSharp, hQ, hdS5,
    (hd 5).trans (by rw [hy5]; norm_num), (hd 10).trans (by rw [hy10]; norm_num)⟩

/-- Sharp and paper optimization parameters for `simHomogProblem` at `|A| = 6`, `r = 1`, `K = 5`.
-/
theorem simHomogProblem_params_card_eq_six {A : Finset (Fin simHomogProblem.M)}
    (hA : A ∈ simHomogProblem.admissibleSets) (hcard : A.card = 6) :
    xOptSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 6 ∧
      yOptSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 0 ∧
      xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 6 ∧
      yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 0 ∧
      fullSamplingThresholdSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 6 ∧
      fullSamplingThreshold 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 6 ∧
      asympDenomSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 48 ∧
      asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 48 ∧
      asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 10 = 1 / 8 := by
  obtain ⟨hIa, _, _, hKa, _⟩ := simHomogProblem_summaries hA
  have hM10 : (simHomogProblem.M : ℝ) = 10 := rfl
  have hcA : (A.card : ℝ) = 6 := by rw [hcard]; norm_num
  have hagr := fun K : ℝ ↦ xyOptSharp_eq_xyOpt_of_card_eq_u (l := 1) (u := 6)
    (M := simHomogProblem.M) (A := A) (r := 1) (K := K) (by simp) (by omega) hcard
    simHomogProblem.anomKL_pos simHomogProblem.nullKL_pos one_pos (Or.inr (Or.inl le_rfl))
  have hx5 : xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 6 := by
    rw [xOpt_eq_of_card_eq_u_ge (M := simHomogProblem.M) (by omega) hcard (Or.inr le_rfl),
      hKa, hcA]; norm_num
  have hy : ∀ K, yOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K = 0 := fun _ ↦
    yOpt_eq_of_card_eq_u_ge (M := simHomogProblem.M) (by omega) hcard (Or.inr le_rfl)
  have hxM :
      xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 simHomogProblem.M = 1 := by
    rw [xOpt_eq_of_card_eq_u_ge (M := simHomogProblem.M) (by omega) hcard (Or.inr le_rfl),
      hKa, hcA, hM10]; norm_num
  have hQ : fullSamplingThreshold 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 6 := by
    rw [fullSamplingThreshold_def, hxM, hy _, hKa, hcA]; ring
  have hQSharp :
      fullSamplingThresholdSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 = 6 := by
    rw [fullSamplingThresholdSharp_def, (hagr _).1, (hagr _).2, ← fullSamplingThreshold_def, hQ]
  have hd : ∀ K, asympDenom 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K =
      xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 K * (1 / 8) := fun K ↦ by
    rw [asympDenom_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), hIa, div_one]
  have hdS5 :
      asympDenomSharp 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 5 = 5 / 48 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), (hagr 5).1, hx5,
      hIa]; norm_num
  have hx10 : xOpt 1 6 simHomogProblem.anomKL simHomogProblem.nullKL A 1 10 = 1 := by
    rw [← hM10]; exact hxM
  exact ⟨(hagr 5).1.trans hx5, (hagr 5).2.trans (hy 5), hx5, hy 5, hQSharp, hQ, hdS5,
    (hd 5).trans (by rw [hx5]; norm_num), (hd 10).trans (by rw [hx10]; norm_num)⟩

/-- Heterogeneous Gaussian location simulation problem from Section 7: `M = 10`, `l = 1`, `u = 6`,
`μ_i = 1 / 2` for `i < 5` and `μ_i = 1` for `5 ≤ i`, giving `I = 1 / 8` and `I / φ = 1 / 2`
(`φ = 1 / 4`). -/
noncomputable def simHeteroProblem : AnomalyProblem ℝ :=
  gaussianLocationProblem (M := 10) (l := 1) (u := 6) (by omega) (by omega)
    (fun h ↦ by omega) (fun i ↦ if i.val < 5 then 1 / 2 else 1)
    (fun i ↦ by dsimp; split_ifs <;> norm_num)

/-- Definitional unfolding of `simHeteroProblem`. -/
theorem simHeteroProblem_def :
    simHeteroProblem = gaussianLocationProblem (M := 10) (l := 1) (u := 6) (by omega) (by omega)
      (fun h ↦ by omega) (fun i ↦ if i.val < 5 then 1 / 2 else 1)
      (fun i ↦ by dsimp; split_ifs <;> norm_num) := rfl

@[simp] theorem simHeteroProblem_M : simHeteroProblem.M = 10 := rfl
@[simp] theorem simHeteroProblem_l : simHeteroProblem.l = 1 := rfl
@[simp] theorem simHeteroProblem_u : simHeteroProblem.u = 6 := rfl

@[simp]
theorem simHeteroProblem_anomKL (i : Fin simHeteroProblem.M) :
    simHeteroProblem.anomKL i = if i.val < 5 then 1 / 8 else 1 / 2 := by
  have h := gaussianLocationProblem_anomKL (M := 10) (l := 1) (u := 6) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j.val < 5 then (1 / 2 : ℝ) else 1)
    (fun j ↦ by dsimp; split_ifs <;> norm_num) ⟨i.val, i.isLt⟩
  change simHeteroProblem.anomKL i = _ at h
  rw [h]; split_ifs <;> norm_num

@[simp]
theorem simHeteroProblem_nullKL (i : Fin simHeteroProblem.M) :
    simHeteroProblem.nullKL i = if i.val < 5 then 1 / 8 else 1 / 2 := by
  have h := gaussianLocationProblem_nullKL (M := 10) (l := 1) (u := 6) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j.val < 5 then (1 / 2 : ℝ) else 1)
    (fun j ↦ by dsimp; split_ifs <;> norm_num) ⟨i.val, i.isLt⟩
  change simHeteroProblem.nullKL i = _ at h
  rw [h]; split_ifs <;> norm_num

private lemma simHeteroProblem_prefix_summaries {k : ℕ} (hk1 : 1 ≤ k) (hk10 : k < 10) :
    minAnomKL simHeteroProblem.anomKL (prefixSet simHeteroProblem.M k) = 1 / 8 ∧
      minNullKL simHeteroProblem.nullKL (prefixSet simHeteroProblem.M k) =
        (if k < 5 then 1 / 8 else 1 / 2) ∧
      anomBudget simHeteroProblem.anomKL (prefixSet simHeteroProblem.M k) =
        ((min k 5 : ℕ) : ℝ) + ((k - min k 5 : ℕ) : ℝ) / 4 ∧
      nullBudget simHeteroProblem.nullKL (prefixSet simHeteroProblem.M k) =
        (if k < 5 then 25 / 4 - (k : ℝ) else 10 - (k : ℝ)) := by
  obtain ⟨hIa, hJa, hKa, hKc⟩ := twoStep_prefix_summaries (M := simHeteroProblem.M) (m := 5)
    (k := k) (a := 1 / 8) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hk1
    (by change k < 10; exact hk10) (by omega) (by decide)
    (funext simHeteroProblem_anomKL) (funext simHeteroProblem_nullKL)
  refine ⟨hIa, hJa, ?_, ?_⟩
  · rw [hKa]; norm_num; ring
  · rw [hKc]
    split_ifs with hk5
    · rw [Nat.cast_sub hk5.le]; norm_num; ring
    · change ((10 - k : ℕ) : ℝ) = 10 - (k : ℝ); rw [Nat.cast_sub hk10.le]; norm_num

/-- KL summaries and optimization parameters for `simHeteroProblem` on `prefixSet 10 1` (`|A| = 1`)
at `r = 1`, `K = 5`. -/
theorem simHeteroProblem_prefix_card_one :
    let A := prefixSet simHeteroProblem.M 1
    A ∈ simHeteroProblem.admissibleSets ∧ minAnomKL simHeteroProblem.anomKL A = 1 / 8 ∧
      minNullKL simHeteroProblem.nullKL A = 1 / 8 ∧
      klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A = 1 ∧
      anomBudget simHeteroProblem.anomKL A = 1 ∧
      nullBudget simHeteroProblem.nullKL A = 21 / 4 ∧
      xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 0 ∧
      yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 20 / 21 ∧
      fullSamplingThresholdSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 =
        21 / 4 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 5 / 42 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 / 8 := by
  intro A
  have hM10 : (simHeteroProblem.M : ℝ) = 10 := rfl
  have hcard : A.card = 1 := card_prefixSet (by simp)
  have hmem : A ∈ simHeteroProblem.admissibleSets :=
    (prefixSet_mem_admissibleSets simHeteroProblem (by simp)).2 (by simp)
  obtain ⟨hIa, hJa, hKa, hKc⟩ := simHeteroProblem_prefix_summaries (k := 1) (by omega) (by omega)
  norm_num at hJa hKa hKc
  have hθ : klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A = 1 := by
    rw [klRatio_def, hIa, hJa]; norm_num
  have hnot : ¬ (1 < A.card ∧ A.card < 6) := by omega
  have hx : ∀ K, xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 K = 0 :=
    fun _ ↦ by
      rw [xOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot, ite_eq_left hcard,
        ite_eq_left (Or.inr le_rfl)]
  have hy5 : yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 20 / 21 := by
    rw [yOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot, ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), hKc]; norm_num
  have hy10 : yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 := by
    rw [yOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot, ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), hKc]; norm_num
  have hQ : fullSamplingThresholdSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 =
      21 / 4 := by
    rw [fullSamplingThresholdSharp_def, hx _, hM10, hy10, hKc]; norm_num
  have hd5 :
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 5 / 42 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right hnot, ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), hy5, hJa]; norm_num
  have hd10 :
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 / 8 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right hnot, ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), hy10, hJa]; norm_num
  exact ⟨hmem, hIa, hJa, hθ, hKa, hKc, hx 5, hy5, hQ, hd5, hd10⟩

/-- KL summaries and optimization parameters for `simHeteroProblem` on `prefixSet 10 k` in the
interior regime `1 < k < 6` at `r = 1`, `K = 5`. -/
theorem simHeteroProblem_prefix_interior {k : ℕ} (hk1 : 1 < k) (hk6 : k < 6) :
    let A := prefixSet simHeteroProblem.M k
    A ∈ simHeteroProblem.admissibleSets ∧ minAnomKL simHeteroProblem.anomKL A = 1 / 8 ∧
      anomBudget simHeteroProblem.anomKL A +
        klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A *
          nullBudget simHeteroProblem.nullKL A = 25 / 4 ∧
      xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 4 / 5 ∧
      fullSamplingThresholdSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 =
        25 / 4 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 1 / 10 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 / 8 := by
  intro A
  have hM10 : (simHeteroProblem.M : ℝ) = 10 := rfl
  have hcard : A.card = k := card_prefixSet (by simp; omega)
  have hmem : A ∈ simHeteroProblem.admissibleSets :=
    (prefixSet_mem_admissibleSets simHeteroProblem (by simp; omega)).2
      (by rw [simHeteroProblem_l, simHeteroProblem_u]; omega)
  obtain ⟨hIa, hJa, hKa, hKc⟩ := simHeteroProblem_prefix_summaries (k := k) (by omega) (by omega)
  have hθ : klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A =
      if k < 5 then 1 else 1 / 4 := by
    rw [klRatio_def, hIa, hJa]; split_ifs <;> norm_num
  have hsum_num : anomBudget simHeteroProblem.anomKL A +
      klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A *
        nullBudget simHeteroProblem.nullKL A = 25 / 4 := by
    rw [hKa, hKc, hθ]
    rcases lt_trichotomy k 5 with hk5 | rfl | hk5
    · rw [ite_eq_left hk5, ite_eq_left hk5, min_eq_left hk5.le, Nat.sub_self, Nat.cast_zero]; ring
    · norm_num
    · omega
  have hsum_den : nullBudget simHeteroProblem.nullKL A +
      (klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A)⁻¹ *
        anomBudget simHeteroProblem.anomKL A = if k < 5 then 25 / 4 else 25 := by
    rw [hKa, hKc, hθ]
    rcases lt_trichotomy k 5 with hk5 | rfl | hk5
    · rw [ite_eq_left hk5, ite_eq_left hk5, ite_eq_left hk5, min_eq_left hk5.le, Nat.sub_self,
        Nat.cast_zero]; norm_num
    · norm_num
    · omega
  have hmid : 1 < A.card ∧ A.card < 6 := by omega
  have hx5 : xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 4 / 5 := by
    rw [xOptSharp_eq_xOpt_of_lt_lt (by omega) hmid.1 hmid.2,
      xOpt_eq_of_lt_lt (by omega) hmid.1 hmid.2, div_one, hsum_num, hθ]; split_ifs <;> norm_num
  have hx10 : xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 := by
    rw [xOptSharp_eq_xOpt_of_lt_lt (by omega) hmid.1 hmid.2,
      xOpt_eq_of_lt_lt (by omega) hmid.1 hmid.2, div_one, hsum_num, hθ]; split_ifs <;> norm_num
  have hy5 : yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 =
      if k < 5 then 4 / 5 else 1 / 5 := by
    rw [yOptSharp_eq_yOpt_of_lt_lt (by omega) hmid.1 hmid.2,
      yOpt_eq_of_lt_lt (by omega) hmid.1 hmid.2, one_div, hsum_den, hθ]; split_ifs <;> norm_num
  have hy10 : yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 =
      if k < 5 then 1 else 1 / 4 := by
    rw [yOptSharp_eq_yOpt_of_lt_lt (by omega) hmid.1 hmid.2,
      yOpt_eq_of_lt_lt (by omega) hmid.1 hmid.2, one_div, hsum_den, hθ]; split_ifs <;> norm_num
  have hQ : fullSamplingThresholdSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 =
      25 / 4 := by
    rw [fullSamplingThresholdSharp_def, hM10, hx10, hy10, hKa, hKc]
    rcases lt_trichotomy k 5 with hk5 | rfl | hk5
    · rw [ite_eq_left hk5, ite_eq_left hk5, min_eq_left hk5.le, Nat.sub_self, Nat.cast_zero]; ring
    · norm_num
    · omega
  have hd5 :
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 1 / 10 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_left hmid, hy5, hJa]
    split_ifs <;> norm_num
  have hd10 :
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 / 8 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_left hmid, hy10, hJa]
    split_ifs <;> norm_num
  exact ⟨hmem, hIa, hsum_num, hx5, hQ, hd5, hd10⟩

/-- Specialization of `simHeteroProblem_prefix_interior` to `k = 3` (`A = {0, 1, 2}`). -/
theorem simHeteroProblem_prefix_three :
    let A := prefixSet simHeteroProblem.M 3
    A ∈ simHeteroProblem.admissibleSets ∧ minAnomKL simHeteroProblem.anomKL A = 1 / 8 ∧
      minNullKL simHeteroProblem.nullKL A = 1 / 8 ∧
      klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A = 1 ∧
      anomBudget simHeteroProblem.anomKL A = 3 ∧
      nullBudget simHeteroProblem.nullKL A = 13 / 4 ∧
      xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 4 / 5 ∧
      yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 4 / 5 ∧
      fullSamplingThresholdSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 =
        25 / 4 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 1 / 10 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 / 8 := by
  intro A
  obtain ⟨hmem, hIa, _, hx5, hQ, hd5, hd10⟩ :=
    simHeteroProblem_prefix_interior (k := 3) (by omega) (by omega)
  obtain ⟨_, hJa, hKa, hKc⟩ := simHeteroProblem_prefix_summaries (k := 3) (by omega) (by omega)
  norm_num at hJa hKa hKc
  have hθ : klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A = 1 := by
    rw [klRatio_def, hIa, hJa]; norm_num
  have hcard : A.card = 3 := card_prefixSet (by simp)
  have hy5 : yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 4 / 5 := by
    rw [yOptSharp_eq_yOpt_of_lt_lt (by omega) (by omega) (by omega),
      yOpt_eq_of_lt_lt (by omega) (by omega) (by omega), hKc, hKa, hθ]; norm_num
  exact ⟨hmem, hIa, hJa, hθ, hKa, hKc, hx5, hy5, hQ, hd5, hd10⟩

/-- KL summaries and optimization parameters for `simHeteroProblem` on `prefixSet 10 6` (`|A| = 6`)
at `r = 1`, `K = 5`. -/
theorem simHeteroProblem_prefix_card_six :
    let A := prefixSet simHeteroProblem.M 6
    A ∈ simHeteroProblem.admissibleSets ∧ minAnomKL simHeteroProblem.anomKL A = 1 / 8 ∧
      minNullKL simHeteroProblem.nullKL A = 1 / 2 ∧
      klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A = 1 / 4 ∧
      anomBudget simHeteroProblem.anomKL A = 21 / 4 ∧
      nullBudget simHeteroProblem.nullKL A = 4 ∧
      xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 20 / 21 ∧
      yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 0 ∧
      fullSamplingThresholdSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 =
        21 / 4 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 5 / 42 ∧
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 / 8 := by
  intro A
  have hM10 : (simHeteroProblem.M : ℝ) = 10 := rfl
  have hcard : A.card = 6 := card_prefixSet (by simp)
  have hmem : A ∈ simHeteroProblem.admissibleSets :=
    (prefixSet_mem_admissibleSets simHeteroProblem (by simp)).2 (by simp)
  obtain ⟨hIa, hJa, hKa, hKc⟩ := simHeteroProblem_prefix_summaries (k := 6) (by omega) (by omega)
  norm_num at hJa hKa hKc
  have hθ : klRatio simHeteroProblem.anomKL simHeteroProblem.nullKL A = 1 / 4 := by
    rw [klRatio_def, hIa, hJa]; norm_num
  have hnot1 : ¬ (1 < A.card ∧ A.card < 6) := by omega
  have hnot2 : A.card ≠ 1 := by omega
  have hx5 : xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 20 / 21 := by
    rw [xOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), hKa]; norm_num
  have hy : ∀ K, yOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 K = 0 :=
    fun _ ↦ by
      rw [yOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
        ite_eq_left hcard, ite_eq_left (Or.inr le_rfl)]
  have hx10 : xOptSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 := by
    rw [xOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), hKa]; norm_num
  have hQ : fullSamplingThresholdSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 =
      21 / 4 := by
    rw [fullSamplingThresholdSharp_def, hM10, hx10, hy _, hKa]; norm_num
  have hd5 :
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 5 = 5 / 42 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), hx5, hIa]; norm_num
  have hd10 :
      asympDenomSharp 1 6 simHeteroProblem.anomKL simHeteroProblem.nullKL A 1 10 = 1 / 8 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), hx10, hIa]; norm_num
  exact ⟨hmem, hIa, hJa, hθ, hKa, hKc, hx5, hy 5, hQ, hd5, hd10⟩

/-- Heterogeneous Gaussian location setup from Section 5.8 (`M = 4`, `l = 1`, `u = 3`, `μ_i = 1`
for `i < 2` and `μ_i = √2` for `2 ≤ i`, giving `I = 1 / 2` and `I / φ = 1` with `φ = 1 / 2`). -/
noncomputable def heteroErratumProblem : AnomalyProblem ℝ :=
  gaussianLocationProblem (M := 4) (l := 1) (u := 3) (by omega) (by omega)
    (fun h ↦ by omega) (fun i ↦ if i.val < 2 then 1 else √2)
    (fun i ↦ by dsimp; split_ifs <;> positivity)

/-- Definitional unfolding of `heteroErratumProblem`. -/
theorem heteroErratumProblem_def :
    heteroErratumProblem = gaussianLocationProblem (M := 4) (l := 1) (u := 3) (by omega) (by omega)
      (fun h ↦ by omega) (fun i ↦ if i.val < 2 then 1 else √2)
      (fun i ↦ by dsimp; split_ifs <;> positivity) := rfl

@[simp] theorem heteroErratumProblem_M : heteroErratumProblem.M = 4 := rfl
@[simp] theorem heteroErratumProblem_l : heteroErratumProblem.l = 1 := rfl
@[simp] theorem heteroErratumProblem_u : heteroErratumProblem.u = 3 := rfl

@[simp]
theorem heteroErratumProblem_anomKL (i : Fin heteroErratumProblem.M) :
    heteroErratumProblem.anomKL i = if i.val < 2 then 1 / 2 else 1 := by
  have h := gaussianLocationProblem_anomKL (M := 4) (l := 1) (u := 3) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j.val < 2 then (1 : ℝ) else √2)
    (fun j ↦ by dsimp; split_ifs <;> positivity) ⟨i.val, i.isLt⟩
  change heteroErratumProblem.anomKL i = _ at h
  rw [h]; split_ifs
  · norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num

@[simp]
theorem heteroErratumProblem_nullKL (i : Fin heteroErratumProblem.M) :
    heteroErratumProblem.nullKL i = if i.val < 2 then 1 / 2 else 1 := by
  have h := gaussianLocationProblem_nullKL (M := 4) (l := 1) (u := 3) (by omega) (by omega)
    (fun h ↦ by omega) (fun j ↦ if j.val < 2 then (1 : ℝ) else √2)
    (fun j ↦ by dsimp; split_ifs <;> positivity) ⟨i.val, i.isLt⟩
  change heteroErratumProblem.nullKL i = _ at h
  rw [h]; split_ifs
  · norm_num
  · rw [Real.sq_sqrt (by norm_num)]; norm_num

private lemma heteroErratumProblem_prefix_summaries {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k < 4) :
    minAnomKL heteroErratumProblem.anomKL (prefixSet heteroErratumProblem.M k) = 1 / 2 ∧
      minNullKL heteroErratumProblem.nullKL (prefixSet heteroErratumProblem.M k) =
        (if k < 2 then 1 / 2 else 1) ∧
      anomBudget heteroErratumProblem.anomKL (prefixSet heteroErratumProblem.M k) =
        ((min k 2 : ℕ) : ℝ) + ((k - min k 2 : ℕ) : ℝ) / 2 ∧
      nullBudget heteroErratumProblem.nullKL (prefixSet heteroErratumProblem.M k) =
        (if k < 2 then 3 - (k : ℝ) else 4 - (k : ℝ)) := by
  obtain ⟨hIa, hJa, hKa, hKc⟩ := twoStep_prefix_summaries (M := heteroErratumProblem.M) (m := 2)
    (k := k) (a := 1 / 2) (b := 1) (by norm_num) (by norm_num) (by norm_num) hk1
    (by change k < 4; exact hk4) (by omega) (by decide)
    (funext heteroErratumProblem_anomKL) (funext heteroErratumProblem_nullKL)
  refine ⟨hIa, hJa, ?_, ?_⟩
  · rw [hKa]; norm_num; ring
  · rw [hKc]
    split_ifs with hk2
    · rw [Nat.cast_sub hk2.le]; norm_num; ring
    · change ((4 - k : ℕ) : ℝ) = 4 - (k : ℝ); rw [Nat.cast_sub hk4.le]; norm_num

/-- KL summaries and sharp/paper parameters for `heteroErratumProblem` on `prefixSet 4 1`
(`|A| = 1 = l`) at `r = 1`: `asympDenom = min (K / 2) 1 / 2`, so at `K = 1` the denominator is
`1 / 4` (witnessing the extra factor of `φ = 1 / 2` in the Section 5.8 formula). -/
theorem heteroErratumProblem_prefix_card_one (K : ℝ) :
    let A := prefixSet heteroErratumProblem.M 1
    A ∈ heteroErratumProblem.admissibleSets ∧ minAnomKL heteroErratumProblem.anomKL A = 1 / 2 ∧
      minNullKL heteroErratumProblem.nullKL A = 1 / 2 ∧
      klRatio heteroErratumProblem.anomKL heteroErratumProblem.nullKL A = 1 ∧
      anomBudget heteroErratumProblem.anomKL A = 1 ∧
      nullBudget heteroErratumProblem.nullKL A = 2 ∧
      xOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K = 0 ∧
      yOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / 2) 1 ∧
      xOpt 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K = 0 ∧
      yOpt 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K = min (K / 2) 1 ∧
      fullSamplingThresholdSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 =
        2 ∧
      fullSamplingThreshold 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 = 2 ∧
      asympDenomSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / 2) 1 / 2 ∧
      asympDenom 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / 2) 1 / 2 := by
  intro A
  have hM4 : (heteroErratumProblem.M : ℝ) = 4 := rfl
  have hcard : A.card = 1 := card_prefixSet (by simp)
  have hmem : A ∈ heteroErratumProblem.admissibleSets :=
    (prefixSet_mem_admissibleSets heteroErratumProblem (by simp)).2 (by simp)
  obtain ⟨hIa, hJa, hKa, hKc⟩ :=
    heteroErratumProblem_prefix_summaries (k := 1) (by omega) (by omega)
  norm_num at hJa hKa hKc
  have hθ : klRatio heteroErratumProblem.anomKL heteroErratumProblem.nullKL A = 1 := by
    rw [klRatio_def, hIa, hJa]; norm_num
  have hagr := fun t : ℝ ↦ xyOptSharp_eq_xyOpt_of_card_eq_l (l := 1) (u := 3)
    (M := heteroErratumProblem.M) (A := A) (r := 1) (K := t) (by simp) (by omega) hcard
    heteroErratumProblem.anomKL_pos heteroErratumProblem.nullKL_pos (Or.inr (Or.inl le_rfl))
  have hx : ∀ t, xOpt 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 t = 0 :=
    fun _ ↦ xOpt_eq_of_card_eq_l_le (by omega) hcard (Or.inr le_rfl)
  have hy :
      yOpt 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K = min (K / 2) 1 := by
    rw [yOpt_eq_of_card_eq_l_le (by omega) hcard (Or.inr le_rfl), hKc]
  have hyM :
      yOpt 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 heteroErratumProblem.M =
        1 := by
    rw [yOpt_eq_of_card_eq_l_le (by omega) hcard (Or.inr le_rfl), hKc, hM4]; norm_num
  have hQ : fullSamplingThreshold 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 =
      2 := by
    rw [fullSamplingThreshold_def, hx _, hyM, hKc]; norm_num
  have hQS :
      fullSamplingThresholdSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 =
        2 := by
    rw [fullSamplingThresholdSharp_def, (hagr _).1, (hagr _).2, ← fullSamplingThreshold_def, hQ]
  have hd : asympDenom 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
      min (K / 2) 1 / 2 := by
    rw [asympDenom_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), hy, hJa]; ring
  have hdS : asympDenomSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
      min (K / 2) 1 / 2 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hcard,
      ite_eq_left (Or.inr le_rfl), (hagr K).2, hy, hJa]; ring
  exact ⟨hmem, hIa, hJa, hθ, hKa, hKc, (hagr K).1.trans (hx K), (hagr K).2.trans hy, hx K, hy,
    hQS, hQ, hdS, hd⟩

/-- KL summaries and parameters for `heteroErratumProblem` on `prefixSet 4 2` (`|A| = 2`,
interior regime) at `r = 1`. -/
theorem heteroErratumProblem_prefix_card_two (K : ℝ) :
    let A := prefixSet heteroErratumProblem.M 2
    A ∈ heteroErratumProblem.admissibleSets ∧ minAnomKL heteroErratumProblem.anomKL A = 1 / 2 ∧
      minNullKL heteroErratumProblem.nullKL A = 1 ∧
      klRatio heteroErratumProblem.anomKL heteroErratumProblem.nullKL A = 1 / 2 ∧
      anomBudget heteroErratumProblem.anomKL A = 2 ∧
      nullBudget heteroErratumProblem.nullKL A = 2 ∧
      xOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / 3) 1 ∧
      yOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / 6) (1 / 2) ∧
      fullSamplingThresholdSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 =
        3 ∧
      asympDenomSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / 6) (1 / 2) := by
  intro A
  have hM4 : (heteroErratumProblem.M : ℝ) = 4 := rfl
  have hcard : A.card = 2 := card_prefixSet (by simp)
  have hmem : A ∈ heteroErratumProblem.admissibleSets :=
    (prefixSet_mem_admissibleSets heteroErratumProblem (by simp)).2 (by simp)
  obtain ⟨hIa, hJa, hKa, hKc⟩ :=
    heteroErratumProblem_prefix_summaries (k := 2) (by omega) (by omega)
  norm_num at hJa hKa hKc
  have hθ : klRatio heteroErratumProblem.anomKL heteroErratumProblem.nullKL A = 1 / 2 := by
    rw [klRatio_def, hIa, hJa, div_one]
  have hmid : 1 < A.card ∧ A.card < 3 := by omega
  have h21 : min (2 : ℝ) 1 = 1 := by norm_num
  have hx : ∀ t : ℝ, xOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 t =
      min (t / 3) 1 := fun t ↦ by
    rw [xOptSharp_eq_xOpt_of_lt_lt (by omega) hmid.1 hmid.2,
      xOpt_eq_of_lt_lt (by omega) hmid.1 hmid.2, hKa, hKc, hθ, div_one, one_div_div]
    norm_num; rw [min_assoc, h21]
  have hy : ∀ t : ℝ, yOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 t =
      min (t / 6) (1 / 2) := fun t ↦ by
    rw [yOptSharp_eq_yOpt_of_lt_lt (by omega) hmid.1 hmid.2,
      yOpt_eq_of_lt_lt (by omega) hmid.1 hmid.2, hKa, hKc, hθ, one_div, div_one]; norm_num
  have hQ :
      fullSamplingThresholdSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 =
        3 := by
    rw [fullSamplingThresholdSharp_def, hx _, hy _, hM4, hKa, hKc]; norm_num
  have hd : asympDenomSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
      min (K / 6) (1 / 2) := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_left hmid, hy K, hJa, mul_one]
  exact ⟨hmem, hIa, hJa, hθ, hKa, hKc, hx K, hy K, hQ, hd⟩

/-- KL summaries and parameters for `heteroErratumProblem` on `prefixSet 4 3` (`|A| = 3 = u`) at
`r = 1`. -/
theorem heteroErratumProblem_prefix_card_three (K : ℝ) :
    let A := prefixSet heteroErratumProblem.M 3
    A ∈ heteroErratumProblem.admissibleSets ∧ minAnomKL heteroErratumProblem.anomKL A = 1 / 2 ∧
      minNullKL heteroErratumProblem.nullKL A = 1 ∧
      klRatio heteroErratumProblem.anomKL heteroErratumProblem.nullKL A = 1 / 2 ∧
      anomBudget heteroErratumProblem.anomKL A = 5 / 2 ∧
      nullBudget heteroErratumProblem.nullKL A = 1 ∧
      xOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / (5 / 2)) 1 ∧
      yOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K = 0 ∧
      fullSamplingThresholdSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 =
        5 / 2 ∧
      asympDenomSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
        min (K / (5 / 2)) 1 / 2 := by
  intro A
  have hM4 : (heteroErratumProblem.M : ℝ) = 4 := rfl
  have hcard : A.card = 3 := card_prefixSet (by simp)
  have hmem : A ∈ heteroErratumProblem.admissibleSets :=
    (prefixSet_mem_admissibleSets heteroErratumProblem (by simp)).2 (by simp)
  obtain ⟨hIa, hJa, hKa, hKc⟩ :=
    heteroErratumProblem_prefix_summaries (k := 3) (by omega) (by omega)
  norm_num at hJa hKa hKc
  have hθ : klRatio heteroErratumProblem.anomKL heteroErratumProblem.nullKL A = 1 / 2 := by
    rw [klRatio_def, hIa, hJa, div_one]
  have hnot1 : ¬ (1 < A.card ∧ A.card < 3) := by omega
  have hnot2 : A.card ≠ 1 := by omega
  have hx : ∀ t : ℝ, xOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 t =
      min (t / (5 / 2)) 1 := fun _ ↦ by
    rw [xOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), hKa]
  have hy : ∀ t : ℝ, yOptSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 t =
      0 := fun _ ↦ by
    rw [yOptSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl)]
  have hQ :
      fullSamplingThresholdSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 =
        5 / 2 := by
    rw [fullSamplingThresholdSharp_def, hx _, hy _, hM4, hKa]; norm_num
  have hd : asympDenomSharp 1 3 heteroErratumProblem.anomKL heteroErratumProblem.nullKL A 1 K =
      min (K / (5 / 2)) 1 / 2 := by
    rw [asympDenomSharp_def, ite_eq_right (by omega), ite_eq_right hnot1, ite_eq_right hnot2,
      ite_eq_left hcard, ite_eq_left (Or.inr le_rfl), hx K, hIa]; ring
  exact ⟨hmem, hIa, hJa, hθ, hKa, hKc, hx K, hy K, hQ, hd⟩

end ConcreteGaussianSetups

/-! ### Exponential KL divergence and Section 6.2 rate-change model -/

section ExponentialModel

/-- Any two positive-rate exponential distributions are mutually absolutely continuous. -/
theorem expMeasure_ac_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    expMeasure r₁ ≪ expMeasure r₂ := by
  have hprob₁ := isProbabilityMeasure_expMeasure hr₁
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r₁,
    TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi r₂]
  refine (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous'
      ((measurable_exponentialPDFReal r₂).ennreal_ofReal).aemeasurable ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [exponentialPDF_of_nonneg (le_of_lt hx)]
  exact (ENNReal.ofReal_pos.mpr (mul_pos hr₂ (Real.exp_pos _))).ne'

/-- Log-likelihood ratio `llr (expMeasure r₁) (expMeasure r₂)` agrees `(expMeasure r₁)`-a.e. with
`x ↦ log (r₁ / r₂) - (r₁ - r₂) * x`. -/
theorem llr_expMeasure_ae {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    MeasureTheory.llr (expMeasure r₁) (expMeasure r₂) =ᵐ[expMeasure r₁]
      fun x ↦ Real.log (r₁ / r₂) - (r₁ - r₂) * x := by
  have hprob₁ := isProbabilityMeasure_expMeasure hr₁
  have hprob₂ := isProbabilityMeasure_expMeasure hr₂
  have hac₁ : expMeasure r₁ ≪ volume := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hac₂ : expMeasure r₂ ≪ volume := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity]; exact withDensity_absolutelyContinuous _ _
  have hac : expMeasure r₁ ≪ expMeasure r₂ := expMeasure_ac_expMeasure hr₁ hr₂
  have hdiv : (expMeasure r₁).rnDeriv (expMeasure r₂) =ᵐ[expMeasure r₁]
      fun x ↦ (expMeasure r₁).rnDeriv volume x / (expMeasure r₂).rnDeriv volume x :=
    hac.ae_le (Measure.rnDeriv_eq_div hac₁ hac₂)
  filter_upwards [hdiv, hac₁.ae_le (TauCeti.Probability.rnDeriv_expMeasure r₁),
    hac₁.ae_le (TauCeti.Probability.rnDeriv_expMeasure r₂),
    TauCeti.Probability.ae_pos_expMeasure r₁] with x hx h₁ h₂ hxpos
  simp only [MeasureTheory.llr_def, hx, h₁, h₂, ENNReal.toReal_div,
    exponentialPDF_of_nonneg hxpos.le]
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    Real.log_div (by positivity) (by positivity),
    Real.log_mul hr₁.ne' (Real.exp_pos _).ne', Real.log_mul hr₂.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, Real.log_div hr₁.ne' hr₂.ne']
  ring

/-- The log-likelihood ratio `llr (expMeasure r₁) (expMeasure r₂)` is integrable under
`expMeasure r₁` for positive rates `r₁, r₂`. -/
theorem integrable_llr_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Integrable (MeasureTheory.llr (expMeasure r₁) (expMeasure r₂)) (expMeasure r₁) := by
  have hprob₁ := isProbabilityMeasure_expMeasure hr₁
  refine (integrable_congr (llr_expMeasure_ae hr₁ hr₂)).mpr ?_
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure r₁) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr₁ 1
  exact (integrable_const _).sub (hid.const_mul _)

/-- Relative entropy between two positive-rate exponential distributions is finite. -/
theorem klDiv_expMeasure_ne_top {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    InformationTheory.klDiv (expMeasure r₁) (expMeasure r₂) ≠ ⊤ :=
  InformationTheory.klDiv_ne_top (expMeasure_ac_expMeasure hr₁ hr₂)
    (integrable_llr_expMeasure hr₁ hr₂)

/-- Real-valued closed form `(klDiv (expMeasure r₁) (expMeasure r₂)).toReal =
log (r₁ / r₂) + r₂ / r₁ - 1` for positive rates `r₁, r₂`. -/
theorem toReal_klDiv_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (InformationTheory.klDiv (expMeasure r₁) (expMeasure r₂)).toReal =
      Real.log (r₁ / r₂) + r₂ / r₁ - 1 := by
  have hprob₁ := isProbabilityMeasure_expMeasure hr₁
  have hprob₂ := isProbabilityMeasure_expMeasure hr₂
  have hid : Integrable (fun x : ℝ ↦ x) (expMeasure r₁) := by
    simpa using TauCeti.Probability.integrable_pow_expMeasure hr₁ 1
  rw [InformationTheory.toReal_klDiv_of_measure_eq (expMeasure_ac_expMeasure hr₁ hr₂) (by simp),
    integral_congr_ae (llr_expMeasure_ae hr₁ hr₂),
    integral_sub (integrable_const _) (hid.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    TauCeti.Probability.integral_id_expMeasure hr₁]
  field_simp [hr₁.ne']; ring

/-- Extended-nonnegative closed form `klDiv (expMeasure r₁) (expMeasure r₂) =
ENNReal.ofReal (log (r₁ / r₂) + r₂ / r₁ - 1)` for positive rates `r₁, r₂`. -/
theorem klDiv_expMeasure {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    InformationTheory.klDiv (expMeasure r₁) (expMeasure r₂) =
      ENNReal.ofReal (Real.log (r₁ / r₂) + r₂ / r₁ - 1) := by
  rw [← ENNReal.ofReal_toReal (klDiv_expMeasure_ne_top hr₁ hr₂), toReal_klDiv_expMeasure hr₁ hr₂]

/-- Positive-rate exponential measures with distinct rates have strictly positive relative entropy.
-/
theorem klDiv_expMeasure_pos {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : r₁ ≠ r₂) :
    0 < InformationTheory.klDiv (expMeasure r₁) (expMeasure r₂) := by
  have hprob₁ := isProbabilityMeasure_expMeasure hr₁
  have hprob₂ := isProbabilityMeasure_expMeasure hr₂
  rw [pos_iff_ne_zero, ne_eq, InformationTheory.klDiv_eq_zero_iff]
  intro heq
  have hm := congrArg (fun μ : Measure ℝ ↦ ∫ x, x ∂μ) heq
  rw [TauCeti.Probability.integral_id_expMeasure hr₁,
    TauCeti.Probability.integral_id_expMeasure hr₂] at hm
  exact hne (inv_inj.mp hm)

section RateProblem

variable {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
  (lam : ℝ) (hlam_pos : 0 < lam) (hlam_ne : lam ≠ 1)

/-- Exponential rate-change sequential anomaly detection problem over `ℝ` from Section 6.2,
with null distribution `expMeasure 1` and anomalous distribution `expMeasure lam` (`0 < lam`,
`lam ≠ 1`). -/
noncomputable def expRateProblem : AnomalyProblem ℝ where
  M := M
  l := l
  u := u
  hl_le := hl_le
  hu_le := hu_le
  hl_eq := hl_eq
  nullMeasure := fun _ ↦ expMeasure 1
  anomMeasure := fun _ ↦ expMeasure lam
  isProb_null := fun _ ↦ isProbabilityMeasure_expMeasure one_pos
  isProb_anom := fun _ ↦ isProbabilityMeasure_expMeasure hlam_pos
  klAnom_pos := fun _ ↦ klDiv_expMeasure_pos hlam_pos one_pos hlam_ne
  klAnom_ne_top := fun _ ↦ klDiv_expMeasure_ne_top hlam_pos one_pos
  klNull_pos := fun _ ↦ klDiv_expMeasure_pos one_pos hlam_pos hlam_ne.symm
  klNull_ne_top := fun _ ↦ klDiv_expMeasure_ne_top one_pos hlam_pos

@[simp] theorem expRateProblem_M :
    (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).M = M := rfl
@[simp] theorem expRateProblem_l :
    (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).l = l := rfl
@[simp] theorem expRateProblem_u :
    (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).u = u := rfl
@[simp] theorem expRateProblem_nullMeasure (i : Fin M) :
    (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).nullMeasure i = expMeasure 1 := rfl
@[simp] theorem expRateProblem_anomMeasure (i : Fin M) :
    (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).anomMeasure i = expMeasure lam := rfl

/-- Closed-form anomalous KL divergence `log lam + lam⁻¹ - 1` for `expRateProblem`. -/
@[simp]
theorem expRateProblem_anomKL
    (i : Fin (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).M) :
    (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).anomKL i =
      Real.log lam + lam⁻¹ - 1 := by
  have hdef := AnomalyProblem.anomKL_def (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne) i
  have h1 : (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).anomMeasure i =
      expMeasure lam := rfl
  have h0 : (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).nullMeasure i =
      expMeasure 1 := rfl
  rw [h1, h0, toReal_klDiv_expMeasure hlam_pos one_pos, div_one, one_div] at hdef; exact hdef

/-- Closed-form null KL divergence `-log lam + lam - 1` for `expRateProblem`. -/
@[simp]
theorem expRateProblem_nullKL
    (i : Fin (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).M) :
    (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).nullKL i =
      -Real.log lam + lam - 1 := by
  have hdef := AnomalyProblem.nullKL_def (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne) i
  have h1 : (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).anomMeasure i =
      expMeasure lam := rfl
  have h0 : (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).nullMeasure i =
      expMeasure 1 := rfl
  rw [h0, h1, toReal_klDiv_expMeasure one_pos hlam_pos, one_div, Real.log_inv, div_one] at hdef
  exact hdef

/-- Closed-form KL ratio `θ_A = I / J = (log lam + lam⁻¹ - 1) / (-log lam + lam - 1)` for
`expRateProblem` when `A` and `Aᶜ` are nonempty. -/
theorem expRateProblem_klRatio
    {A : Finset (Fin (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).M)}
    (hA : A.Nonempty) (hAc : Aᶜ.Nonempty) :
    klRatio (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).anomKL
        (expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne).nullKL A =
      (Real.log lam + lam⁻¹ - 1) / (-Real.log lam + lam - 1) := by
  let prob := expRateProblem hl_le hu_le hl_eq lam hlam_pos hlam_ne
  have hI : prob.anomKL = fun _ ↦ Real.log lam + lam⁻¹ - 1 :=
    funext (expRateProblem_anomKL hl_le hu_le hl_eq lam hlam_pos hlam_ne)
  have hJ : prob.nullKL = fun _ ↦ -Real.log lam + lam - 1 :=
    funext (expRateProblem_nullKL hl_le hu_le hl_eq lam hlam_pos hlam_ne)
  rw [hI, hJ]; exact klRatio_const _ _ hA hAc

end RateProblem

/-- In the unconstrained Section 6.2 exponential setup (`l = 0`, `u = M`, `1 < M`, `K = 1`,
`r = 1`, `|A| = 1`), computes `xOpt` and `yOpt` in terms of `θ = klRatio` and verifies
`xOpt + yOpt < 1 ↔ 2 < M`. -/
theorem expRateProblem_singleton_params {M : ℕ} (hM : 1 < M) {lam : ℝ} (hlam_pos : 0 < lam)
    (hlam_ne : lam ≠ 1)
    {A : Finset (Fin (expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam
      hlam_pos hlam_ne).M)}
    (hcard : A.card = 1) :
    let prob := expRateProblem (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne
    let θ := klRatio prob.anomKL prob.nullKL A
    A ∈ prob.admissibleSets ∧ θ = (Real.log lam + lam⁻¹ - 1) / (-Real.log lam + lam - 1) ∧
      xOpt 0 M prob.anomKL prob.nullKL A 1 1 = 1 / (1 + ((M : ℝ) - 1) * θ) ∧
      yOpt 0 M prob.anomKL prob.nullKL A 1 1 = θ * xOpt 0 M prob.anomKL prob.nullKL A 1 1 ∧
      (xOpt 0 M prob.anomKL prob.nullKL A 1 1 + yOpt 0 M prob.anomKL prob.nullKL A 1 1 < 1 ↔
        2 < M) := by
  intro prob θ
  have hM' : prob.M = M := rfl
  have hmem : A ∈ prob.admissibleSets := by
    rw [AnomalyProblem.mem_admissibleSets_iff]; change 0 ≤ A.card ∧ A.card ≤ M; omega
  have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
  have hAc_card : Aᶜ.card = M - 1 := by
    have hc : prob.M - A.card = M - 1 := by rw [hcard]; exact congrArg (· - 1) hM'
    exact (Finset.card_compl A).trans ((congrArg (· - A.card) (Fintype.card_fin prob.M)).trans hc)
  have hAc : Aᶜ.Nonempty := Finset.card_pos.1 (by omega)
  have hθ_eq : θ = (Real.log lam + lam⁻¹ - 1) / (-Real.log lam + lam - 1) :=
    expRateProblem_klRatio (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne hAne hAc
  have hθ_pos : 0 < θ := klRatio_pos hAne hAc prob.anomKL_pos prob.nullKL_pos
  have hI : prob.anomKL = fun _ ↦ Real.log lam + lam⁻¹ - 1 :=
    funext (expRateProblem_anomKL (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne)
  have hJ : prob.nullKL = fun _ ↦ -Real.log lam + lam - 1 :=
    funext (expRateProblem_nullKL (Nat.zero_le M) le_rfl (fun h ↦ by omega) lam hlam_pos hlam_ne)
  have hKa : anomBudget prob.anomKL A = 1 := by
    have hpos : Real.log lam + lam⁻¹ - 1 ≠ 0 := by
      have hp := prob.anomKL_pos ⟨0, by omega⟩; rw [hI] at hp; exact hp.ne'
    rw [hI, anomBudget_const hpos hAne, hcard, Nat.cast_one]
  have hKc : nullBudget prob.nullKL A = (M : ℝ) - 1 := by
    have hpos : -Real.log lam + lam - 1 ≠ 0 := by
      have hp := prob.nullKL_pos ⟨0, by omega⟩; rw [hJ] at hp; exact hp.ne'
    rw [hJ, nullBudget_const hpos hAc, hAc_card, Nat.cast_sub (by omega), Nat.cast_one]
  have h2M : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hM2 : (1 : ℝ) ≤ (M : ℝ) - 1 := by linarith
  have hden_pos : 0 < 1 + ((M : ℝ) - 1) * θ := by positivity
  have hle_inv : 1 / (1 + ((M : ℝ) - 1) * θ) ≤ 1 / θ :=
    one_div_le_one_div_of_le hθ_pos (by nlinarith)
  have hle_one : 1 / (1 + ((M : ℝ) - 1) * θ) ≤ 1 := by rw [div_le_one hden_pos]; nlinarith
  have hx : xOpt 0 M prob.anomKL prob.nullKL A 1 1 = 1 / (1 + ((M : ℝ) - 1) * θ) := by
    rw [xOpt_eq_of_lt_lt (by omega) (by omega) (by omega), hKa, hKc, ← show θ = klRatio prob.anomKL
      prob.nullKL A from rfl, div_one, mul_comm θ ((M : ℝ) - 1),
      min_eq_left hle_inv, min_eq_left hle_one]
  have hdiv2 : 1 / (((M : ℝ) - 1) + (1 / θ) * 1) = θ / (1 + ((M : ℝ) - 1) * θ) := by
    have hden2 : ((M : ℝ) - 1) + (1 / θ) * 1 = (1 + ((M : ℝ) - 1) * θ) / θ := by
      field_simp [hθ_pos.ne']; ring
    rw [hden2, one_div_div]
  have hy_le_θ : θ / (1 + ((M : ℝ) - 1) * θ) ≤ θ / 1 := by
    rw [div_one]; exact div_le_self hθ_pos.le (by nlinarith)
  have hy_le_one : θ / (1 + ((M : ℝ) - 1) * θ) ≤ 1 := by rw [div_le_one hden_pos]; nlinarith
  have hy : yOpt 0 M prob.anomKL prob.nullKL A 1 1 =
      θ * xOpt 0 M prob.anomKL prob.nullKL A 1 1 := by
    rw [yOpt_eq_of_lt_lt (by omega) (by omega) (by omega), hKa, hKc, ← show θ = klRatio prob.anomKL
      prob.nullKL A from rfl, hdiv2, min_eq_left hy_le_θ, min_eq_left hy_le_one, hx]; ring
  have hiff : xOpt 0 M prob.anomKL prob.nullKL A 1 1 +
      yOpt 0 M prob.anomKL prob.nullKL A 1 1 < 1 ↔ 2 < M := by
    rw [hy, hx, show 1 / (1 + ((M : ℝ) - 1) * θ) + θ * (1 / (1 + ((M : ℝ) - 1) * θ)) =
      (1 + θ) / (1 + ((M : ℝ) - 1) * θ) by ring, div_lt_one hden_pos]
    refine ⟨fun hlt ↦ ?_, fun h2 ↦ ?_⟩
    · have h1 : 1 < (M : ℝ) - 1 := by nlinarith
      exact_mod_cast (by linarith : (2 : ℝ) < M)
    · have h2' : (2 : ℝ) < M := by exact_mod_cast h2
      nlinarith
  exact ⟨hmem, hθ_eq, hx, hy, hiff⟩

end ExponentialModel

/-! ### Bernoulli anomaly detection model -/

section BernoulliModel

variable {M l u : ℕ} (hl_le : l ≤ u) (hu_le : u ≤ M) (hl_eq : l = u → 0 < l ∧ l < M)
  (p₀ p₁ : Fin M → unitInterval) (hp₀ : ∀ i, (p₀ i : ℝ) ∈ Set.Ioo 0 1)
  (hp₁ : ∀ i, (p₁ i : ℝ) ∈ Set.Ioo 0 1) (hne : ∀ i, p₁ i ≠ p₀ i)

/-- Bernoulli sequential anomaly detection problem over `Bool`, with source-dependent null
probabilities `p₀ i ∈ (0, 1)` and anomalous probabilities `p₁ i ∈ (0, 1)` (`p₁ i ≠ p₀ i`). -/
noncomputable def bernoulliProblem : AnomalyProblem Bool where
  M := M
  l := l
  u := u
  hl_le := hl_le
  hu_le := hu_le
  hl_eq := hl_eq
  nullMeasure := fun i ↦ bernoulliMeasure true false (p₀ i)
  anomMeasure := fun i ↦ bernoulliMeasure true false (p₁ i)
  isProb_null := fun _ ↦ inferInstance
  isProb_anom := fun _ ↦ inferInstance
  klAnom_pos := fun i ↦ by
    rw [← InformationTheory.binaryKL_def, pos_iff_ne_zero, ne_eq,
      InformationTheory.binaryKL_eq_zero_iff]; exact hne i
  klAnom_ne_top := fun i ↦ by
    rw [← InformationTheory.binaryKL_def]
    exact InformationTheory.binaryKL_ne_top_of_pos_of_lt_one (p₁ i) (hp₀ i).1 (hp₀ i).2
  klNull_pos := fun i ↦ by
    rw [← InformationTheory.binaryKL_def, pos_iff_ne_zero, ne_eq,
      InformationTheory.binaryKL_eq_zero_iff]; exact (hne i).symm
  klNull_ne_top := fun i ↦ by
    rw [← InformationTheory.binaryKL_def]
    exact InformationTheory.binaryKL_ne_top_of_pos_of_lt_one (p₀ i) (hp₁ i).1 (hp₁ i).2

@[simp] theorem bernoulliProblem_M :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).M = M := rfl
@[simp] theorem bernoulliProblem_l :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).l = l := rfl
@[simp] theorem bernoulliProblem_u :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).u = u := rfl
@[simp] theorem bernoulliProblem_nullMeasure (i : Fin M) :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).nullMeasure i =
      bernoulliMeasure true false (p₀ i) := rfl
@[simp] theorem bernoulliProblem_anomMeasure (i : Fin M) :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).anomMeasure i =
      bernoulliMeasure true false (p₁ i) := rfl

/-- Anomalous KL divergence of `bernoulliProblem` in terms of `InformationTheory.binaryKL`. -/
@[simp]
theorem bernoulliProblem_anomKL (i : Fin M) :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).anomKL i =
      (InformationTheory.binaryKL (p₁ i) (p₀ i)).toReal := by
  have hdef := AnomalyProblem.anomKL_def
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne) i
  rw [bernoulliProblem_anomMeasure, bernoulliProblem_nullMeasure,
    ← InformationTheory.binaryKL_def] at hdef
  exact hdef

/-- Null KL divergence of `bernoulliProblem` in terms of `InformationTheory.binaryKL`. -/
@[simp]
theorem bernoulliProblem_nullKL (i : Fin M) :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).nullKL i =
      (InformationTheory.binaryKL (p₀ i) (p₁ i)).toReal := by
  have hdef := AnomalyProblem.nullKL_def
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne) i
  rw [bernoulliProblem_nullMeasure, bernoulliProblem_anomMeasure,
    ← InformationTheory.binaryKL_def] at hdef
  exact hdef

private lemma toReal_binaryKL_of_ne {p q : unitInterval} (hq0 : 0 < (q : ℝ)) (hq1 : (q : ℝ) < 1)
    (hne : p ≠ q) :
    (InformationTheory.binaryKL p q).toReal =
      (p : ℝ) * Real.log ((p : ℝ) / q) + (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
  have hpos : 0 < InformationTheory.binaryKL p q := by
    rw [pos_iff_ne_zero, ne_eq, InformationTheory.binaryKL_eq_zero_iff]; exact hne
  rw [InformationTheory.binaryKL_of_pos_of_lt_one p hq0 hq1] at hpos ⊢
  exact ENNReal.toReal_ofReal (ENNReal.ofReal_pos.mp hpos).le

/-- Explicit logarithmic closed form for the anomalous KL divergence of `bernoulliProblem`. -/
theorem bernoulliProblem_anomKL_eq (i : Fin M) :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).anomKL i =
      (p₁ i : ℝ) * Real.log ((p₁ i : ℝ) / p₀ i) +
        (1 - (p₁ i : ℝ)) * Real.log ((1 - (p₁ i : ℝ)) / (1 - p₀ i)) := by
  rw [bernoulliProblem_anomKL]; exact toReal_binaryKL_of_ne (hp₀ i).1 (hp₀ i).2 (hne i)

/-- Explicit logarithmic closed form for the null KL divergence of `bernoulliProblem`. -/
theorem bernoulliProblem_nullKL_eq (i : Fin M) :
    (bernoulliProblem hl_le hu_le hl_eq p₀ p₁ hp₀ hp₁ hne).nullKL i =
      (p₀ i : ℝ) * Real.log ((p₀ i : ℝ) / p₁ i) +
        (1 - (p₀ i : ℝ)) * Real.log ((1 - (p₀ i : ℝ)) / (1 - p₁ i)) := by
  rw [bernoulliProblem_nullKL]; exact toReal_binaryKL_of_ne (hp₁ i).1 (hp₁ i).2 (hne i).symm

end BernoulliModel

end Papers.arxiv_2111_09989
