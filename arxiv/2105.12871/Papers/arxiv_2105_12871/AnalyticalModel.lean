module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos A. Astudillo, Ekram Hossain, Nelson
   L. S. da Fonseca, "Random Access Based on Maximum Average Distance Code for Massive MTC in
   Cellular IoT Networks", arXiv:2105.12871 (v1), https://arxiv.org/abs/2105.12871. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2105_12871.HypergraphDecoding
public import PaperLib.Probability.ProbabilityMassFunction.Subdistribution
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytical Model for Code-Expanded Random Access

This module formalizes the superframe probability space, binomial contention law, and random
access performance metrics in Section III of Astudillo, Hossain, and da Fonseca, *"Random Access
Based on Maximum Average Distance Code for Massive MTC in Cellular IoT Networks"*
(`arXiv:2105.12871v1`):

1. **Superframe i.i.d. uniform word-selection probability space** (`superframePMF`,
   `superframeProb`, `superframeExpectation`, `superframePMF_toReal`, `superframeProb_eq_sum`,
   `superframeExpectation_eq_sum`, `sum_toReal_superframePMF`, `superframeProb_nonneg`,
   `superframeProb_le_one`, `superframeProb_forall_mem`, `superframeExpectation_card_subset`,
   `superframeProb_eq_card_mul`): the `K`-fold i.i.d. uniform product distribution over a nonempty
   codebook `C ⊆ Fin n → Fin r`.
2. **Contention binomial law** (`contendingDevices`, `superframeProb_contendingDevices_eq`,
   `codewordUnitProb`, `hasLaw_contendingDevices_binomial`): proof that for each codeword `c ∈ C`,
   the number of contending devices `X` follows `Bin(K, |C|⁻¹)`.
3. **Random access performance metrics** (`selectedCodewords`, `expectedSelectedCodewords`,
   `expectedSelectedCodewords_eq`, `nonCollidedCodewords`, `expectedNonCollidedCodewords`,
   `expectedNonCollidedCodewords_eq`, `nonCollisionProb`, `nonCollisionProb_eq_div`,
   `superframeProb_device_nonCollided_eq`, `resourceAllocProb`, `raSuccessProb`,
   `expectedGrantUtil`, `grantUtil_cancel_resourceAllocProb`): closed-form formulas for `N_C`,
   `N_S`, `P_N`, `P_alloc`, `P_S`, and `𝔼[η]`.

## Main declarations

- Superframe space: `Papers.arxiv_2105_12871.superframePMF`,
  `Papers.arxiv_2105_12871.superframePMF_def`, `Papers.arxiv_2105_12871.superframeProb`,
  `Papers.arxiv_2105_12871.superframeProb_def`,
  `Papers.arxiv_2105_12871.superframeExpectation`,
  `Papers.arxiv_2105_12871.superframeExpectation_def`,
  `Papers.arxiv_2105_12871.superframePMF_toReal`,
  `Papers.arxiv_2105_12871.superframeProb_eq_sum`,
  `Papers.arxiv_2105_12871.superframeExpectation_eq_sum`,
  `Papers.arxiv_2105_12871.sum_toReal_superframePMF`,
  `Papers.arxiv_2105_12871.superframeProb_nonneg`,
  `Papers.arxiv_2105_12871.superframeProb_le_one`,
  `Papers.arxiv_2105_12871.superframeProb_forall_mem`,
  `Papers.arxiv_2105_12871.superframeExpectation_card_subset`,
  `Papers.arxiv_2105_12871.superframeProb_eq_card_mul`.
- Contention & RA metrics: `Papers.arxiv_2105_12871.contendingDevices`,
  `Papers.arxiv_2105_12871.contendingDevices_def`,
  `Papers.arxiv_2105_12871.superframeProb_contendingDevices_eq`,
  `Papers.arxiv_2105_12871.codewordUnitProb`, `Papers.arxiv_2105_12871.codewordUnitProb_def`,
  `Papers.arxiv_2105_12871.coe_codewordUnitProb`,
  `Papers.arxiv_2105_12871.hasLaw_contendingDevices_binomial`,
  `Papers.arxiv_2105_12871.selectedCodewords`, `Papers.arxiv_2105_12871.selectedCodewords_def`,
  `Papers.arxiv_2105_12871.mem_selectedCodewords_iff`,
  `Papers.arxiv_2105_12871.expectedSelectedCodewords`,
  `Papers.arxiv_2105_12871.expectedSelectedCodewords_def`,
  `Papers.arxiv_2105_12871.expectedSelectedCodewords_eq`,
  `Papers.arxiv_2105_12871.nonCollidedCodewords`,
  `Papers.arxiv_2105_12871.nonCollidedCodewords_def`,
  `Papers.arxiv_2105_12871.mem_nonCollidedCodewords_iff`,
  `Papers.arxiv_2105_12871.expectedNonCollidedCodewords`,
  `Papers.arxiv_2105_12871.expectedNonCollidedCodewords_def`,
  `Papers.arxiv_2105_12871.expectedNonCollidedCodewords_eq`,
  `Papers.arxiv_2105_12871.nonCollisionProb`, `Papers.arxiv_2105_12871.nonCollisionProb_def`,
  `Papers.arxiv_2105_12871.nonCollisionProb_nonneg`,
  `Papers.arxiv_2105_12871.nonCollisionProb_le_one`,
  `Papers.arxiv_2105_12871.nonCollisionProb_eq_div`,
  `Papers.arxiv_2105_12871.superframeProb_device_nonCollided_eq`,
  `Papers.arxiv_2105_12871.resourceAllocProb`, `Papers.arxiv_2105_12871.resourceAllocProb_def`,
  `Papers.arxiv_2105_12871.resourceAllocProb_nonneg`,
  `Papers.arxiv_2105_12871.resourceAllocProb_le_one`,
  `Papers.arxiv_2105_12871.resourceAllocProb_pos`, `Papers.arxiv_2105_12871.raSuccessProb`,
  `Papers.arxiv_2105_12871.raSuccessProb_def`, `Papers.arxiv_2105_12871.raSuccessProb_nonneg`,
  `Papers.arxiv_2105_12871.raSuccessProb_le_one`, `Papers.arxiv_2105_12871.expectedGrantUtil`,
  `Papers.arxiv_2105_12871.expectedGrantUtil_def`,
  `Papers.arxiv_2105_12871.grantUtil_cancel_resourceAllocProb`.

## Source correspondence

- Section III (binomial contention model, `N_C`, `N_S`, `P_N`, `P_alloc`, `P_S`, `𝔼[η]`):
  `superframePMF`, `superframeProb`, `superframeExpectation`, `contendingDevices`,
  `superframeProb_contendingDevices_eq`, `hasLaw_contendingDevices_binomial`,
  `expectedSelectedCodewords_eq`, `expectedNonCollidedCodewords_eq`, `nonCollisionProb`,
  `resourceAllocProb`, `raSuccessProb`, `expectedGrantUtil`, `grantUtil_cancel_resourceAllocProb`.
-/

@[expose] public section

namespace Papers.arxiv_2105_12871

open Finset MeasureTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval

/-! ### Superframe i.i.d. uniform word-selection probability space -/

section SuperframeProbabilitySpace

/-- The `K`-fold i.i.d. uniform probability mass function over a nonempty codebook
`C ⊆ Fin n → Fin r`, modeling independent uniform codeword selection by `K` devices in a
superframe. -/
noncomputable def superframePMF (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) : PMF (Fin K → (Fin n → Fin r)) :=
  PMF.iidPMF K (PMF.ofFinset (fun c ↦ if c ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0) C
    (by
      have hterm : ∀ c ∈ C, (if c ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0) = (C.card : ℝ≥0∞)⁻¹ :=
        fun c hc ↦ by simp [hc]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hC.card_pos.ne') (ENNReal.natCast_ne_top _)])
    (fun c hc ↦ by simp [hc]))

/-- Definitional unfolding of `superframePMF`. -/
lemma superframePMF_def (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    superframePMF K C hC =
      PMF.iidPMF K (PMF.ofFinset (fun c ↦ if c ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0) C
        (by
          have hterm : ∀ c ∈ C,
              (if c ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0) = (C.card : ℝ≥0∞)⁻¹ :=
            fun c hc ↦ by simp [hc]
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hC.card_pos.ne')
              (ENNReal.natCast_ne_top _)])
        (fun c hc ↦ by simp [hc])) := rfl

/-- The probability of an event `E` on `Fin K → (Fin n → Fin r)` under `superframePMF K C hC`. -/
noncomputable def superframeProb (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (E : (Fin K → (Fin n → Fin r)) → Prop) : ℝ :=
  (superframePMF K C hC).toMeasure.real {ω | E ω}

/-- Definitional unfolding of `superframeProb`. -/
lemma superframeProb_def (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r)) (hC : C.Nonempty)
    (E : (Fin K → (Fin n → Fin r)) → Prop) :
    superframeProb K C hC E = (superframePMF K C hC).toMeasure.real {ω | E ω} := rfl

/-- The expectation of a real-valued random variable `f` under `superframePMF K C hC`. -/
noncomputable def superframeExpectation (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (f : (Fin K → (Fin n → Fin r)) → ℝ) : ℝ :=
  ∫ ω, f ω ∂(superframePMF K C hC).toMeasure

/-- Definitional unfolding of `superframeExpectation`. -/
lemma superframeExpectation_def (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (f : (Fin K → (Fin n → Fin r)) → ℝ) :
    superframeExpectation K C hC f = ∫ ω, f ω ∂(superframePMF K C hC).toMeasure := rfl

/-- Pointwise real-valued mass of `superframePMF K C hC`: equals `(C.card : ℝ)⁻¹ ^ K` if every
device selects a codeword in `C`, and `0` otherwise. -/
theorem superframePMF_toReal (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (ω : Fin K → (Fin n → Fin r)) :
    (superframePMF K C hC ω).toReal =
      if ∀ d : Fin K, ω d ∈ C then (C.card : ℝ)⁻¹ ^ K else 0 := by
  rw [superframePMF_def, PMF.iidPMF_apply]; simp only [PMF.ofFinset_apply]; split_ifs with hmem
  · have hterm : ∀ d ∈ (Finset.univ : Finset (Fin K)),
        (if ω d ∈ C then (C.card : ℝ≥0∞)⁻¹ else 0) = (C.card : ℝ≥0∞)⁻¹ :=
      fun d _ ↦ by simp [hmem d]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  · push Not at hmem; obtain ⟨d₀, hd₀⟩ := hmem
    rw [Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀]), ENNReal.toReal_zero]

/-- Finite-sum representation of `superframeProb K C hC E`. -/
theorem superframeProb_eq_sum (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (E : (Fin K → (Fin n → Fin r)) → Prop) [DecidablePred E] :
    superframeProb K C hC E =
      ∑ ω : Fin K → (Fin n → Fin r), if E ω then (superframePMF K C hC ω).toReal else 0 := by
  rw [superframeProb_def, MeasureTheory.measureReal_def, PMF.toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun ω _ ↦ ne_top_of_le_ne_top
      ((superframePMF K C hC).apply_ne_top ω) (Set.indicator_apply_le fun _ ↦ le_rfl))]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hE : E ω <;> simp [Set.indicator_of_mem, Set.indicator_of_notMem, hE]

/-- Finite-sum representation of `superframeExpectation K C hC f`. -/
theorem superframeExpectation_eq_sum (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (f : (Fin K → (Fin n → Fin r)) → ℝ) :
    superframeExpectation K C hC f =
      ∑ ω : Fin K → (Fin n → Fin r), (superframePMF K C hC ω).toReal * f ω := by
  rw [superframeExpectation_def, PMF.integral_eq_sum]; simp only [smul_eq_mul]

/-- The total real-valued probability mass of `superframePMF K C hC` over all outcomes is `1`. -/
theorem sum_toReal_superframePMF (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) :
    ∑ ω : Fin K → (Fin n → Fin r), (superframePMF K C hC ω).toReal = 1 := by
  have h : ∑ ω : Fin K → (Fin n → Fin r), superframePMF K C hC ω = 1 :=
    (tsum_fintype fun ω ↦ superframePMF K C hC ω).symm.trans (superframePMF K C hC).tsum_coe
  rw [← ENNReal.toReal_sum fun ω _ ↦ (superframePMF K C hC).apply_ne_top ω, h, ENNReal.toReal_one]

/-- Every superframe event has nonnegative probability. -/
theorem superframeProb_nonneg (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (E : (Fin K → (Fin n → Fin r)) → Prop) :
    0 ≤ superframeProb K C hC E := MeasureTheory.measureReal_nonneg

/-- Every superframe event has probability at most `1`. -/
theorem superframeProb_le_one (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (E : (Fin K → (Fin n → Fin r)) → Prop) :
    superframeProb K C hC E ≤ 1 := by
  rw [superframeProb_def, MeasureTheory.measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.one_ne_top MeasureTheory.prob_le_one).trans_eq
    ENNReal.toReal_one

/-- Probability that all `K` devices select codewords inside a target finset `S`. -/
theorem superframeProb_forall_mem (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (S : Finset (Fin n → Fin r)) :
    superframeProb K C hC (fun ω ↦ ∀ d : Fin K, ω d ∈ S) =
      ((C ∩ S).card : ℝ) ^ K / (C.card : ℝ) ^ K := by
  rw [superframeProb_eq_sum]
  have hprod : ∀ ω : Fin K → (Fin n → Fin r),
      (if (∀ d : Fin K, ω d ∈ S) then (superframePMF K C hC ω).toReal else 0) =
        ∏ d : Fin K, (if ω d ∈ C ∩ S then (C.card : ℝ)⁻¹ else 0) := by
    intro ω; rw [superframePMF_toReal]; split_ifs with hS hCω
    · have hterm : ∀ d ∈ (Finset.univ : Finset (Fin K)),
          (if ω d ∈ C ∩ S then (C.card : ℝ)⁻¹ else 0) = (C.card : ℝ)⁻¹ :=
        fun d _ ↦ by simp [hCω d, hS d]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    · push Not at hCω; obtain ⟨d₀, hd₀⟩ := hCω
      exact (Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀])).symm
    · push Not at hS; obtain ⟨d₀, hd₀⟩ := hS
      exact (Finset.prod_eq_zero (Finset.mem_univ d₀) (by simp [hd₀])).symm
  simp_rw [hprod]
  have hpi : (Fintype.piFinset fun _ : Fin K ↦ (Finset.univ : Finset (Fin n → Fin r))) =
      Finset.univ := by ext ω; simp
  rw [← hpi, ← Finset.sum_pow' (Finset.univ : Finset (Fin n → Fin r))
    (fun c ↦ if c ∈ C ∩ S then (C.card : ℝ)⁻¹ else 0) K, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul, ← div_eq_mul_inv, div_pow]

/-- Linearity of expectation over indicator sums for random subsets `s ω ⊆ C`. -/
theorem superframeExpectation_card_subset (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty)
    (s : (Fin K → (Fin n → Fin r)) → Finset (Fin n → Fin r)) (hs : ∀ ω, s ω ⊆ C) :
    superframeExpectation K C hC (fun ω ↦ ((s ω).card : ℝ)) =
      ∑ c ∈ C, superframeProb K C hC (fun ω ↦ c ∈ s ω) := by
  rw [superframeExpectation_eq_sum]
  have hcard : ∀ ω, ((s ω).card : ℝ) = ∑ c ∈ C, if c ∈ s ω then (1 : ℝ) else 0 := fun ω ↦ by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (hs ω),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hcard, Finset.mul_sum]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [superframeProb_eq_sum]; refine Finset.sum_congr rfl fun ω _ ↦ ?_; split_ifs <;> simp

/-- Combinatorial counting formula for `superframeProb K C hC E` in terms of valid outcomes in
`C ^ K`. -/
theorem superframeProb_eq_card_mul (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) (E : (Fin K → (Fin n → Fin r)) → Prop) [DecidablePred E] :
    superframeProb K C hC E =
      ((Finset.univ.filter fun ω : Fin K → (Fin n → Fin r) ↦
        (∀ d : Fin K, ω d ∈ C) ∧ E ω).card : ℝ) * (C.card : ℝ)⁻¹ ^ K := by
  rw [superframeProb_eq_sum]
  have hpt : ∀ ω : Fin K → (Fin n → Fin r),
      (if E ω then (superframePMF K C hC ω).toReal else 0) =
        if (∀ d : Fin K, ω d ∈ C) ∧ E ω then (C.card : ℝ)⁻¹ ^ K else 0 := by
    intro ω; rw [superframePMF_toReal]
    by_cases h1 : ∀ d : Fin K, ω d ∈ C <;> by_cases h2 : E ω <;> simp [h1, h2]
  simp_rw [hpt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end SuperframeProbabilitySpace

/-! ### Contention binomial law and random access metrics -/

section AccessMetrics

/-- Number of devices among `K` contending devices selecting codeword `c` in superframe outcome
`ω`. -/
def contendingDevices {K n r : ℕ} (ω : Fin K → (Fin n → Fin r)) (c : Fin n → Fin r) : ℕ :=
  (Finset.univ.filter (fun d : Fin K ↦ ω d = c)).card

/-- Definitional unfolding of `contendingDevices`. -/
lemma contendingDevices_def {K n r : ℕ} (ω : Fin K → (Fin n → Fin r)) (c : Fin n → Fin r) :
    contendingDevices ω c = (Finset.univ.filter (fun d : Fin K ↦ ω d = c)).card := rfl

private lemma card_filter_univ_eq {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (Finset.univ.filter p).card = Fintype.card {x // p x} :=
  (Fintype.card_of_subtype (Finset.univ.filter p) (fun _ ↦ by simp)).symm

private def fixedFiberEquiv {K n r : ℕ} (C : Finset (Fin n → Fin r))
    {c : Fin n → Fin r} (hc : c ∈ C) (D : Finset (Fin K)) :
    {ω : Fin K → (Fin n → Fin r) //
      (∀ d : Fin K, ω d ∈ C) ∧ (∀ d ∈ D, ω d = c) ∧ (∀ d ∉ D, ω d ≠ c)} ≃
      ({d : Fin K // d ∉ D} → {x : Fin n → Fin r // x ∈ C.erase c}) where
  toFun ω d := ⟨ω.1 d.1, Finset.mem_erase.mpr ⟨ω.2.2.2 d.1 d.2, ω.2.1 d.1⟩⟩
  invFun f := ⟨fun d ↦ if hd : d ∈ D then c else (f ⟨d, hd⟩).1,
    ⟨fun d ↦ by
      dsimp only; split_ifs with hd
      · exact hc
      · exact Finset.mem_of_mem_erase (f ⟨d, hd⟩).2,
     fun d hd ↦ by simp [hd],
     fun d hd ↦ by simp only [hd, ↓reduceDIte]; exact (Finset.mem_erase.mp (f ⟨d, hd⟩).2).1⟩⟩
  left_inv ω := Subtype.ext (funext fun d ↦ by
    dsimp only; split_ifs with hd
    · exact (ω.2.2.1 d hd).symm
    · rfl)
  right_inv f := by ext ⟨d, hd⟩; simp [hd]

private lemma card_fixedFiber {K n r : ℕ} (C : Finset (Fin n → Fin r))
    {c : Fin n → Fin r} (hc : c ∈ C) (D : Finset (Fin K)) :
    (Finset.univ.filter (fun ω : Fin K → (Fin n → Fin r) ↦
      (∀ d : Fin K, ω d ∈ C) ∧ (∀ d ∈ D, ω d = c) ∧ (∀ d ∉ D, ω d ≠ c))).card =
      (C.card - 1) ^ (K - D.card) := by
  rw [card_filter_univ_eq, Fintype.card_congr (fixedFiberEquiv C hc D), Fintype.card_fun,
    Fintype.card_coe, Finset.card_erase_of_mem hc, Fintype.card_subtype_compl, Fintype.card_fin,
    Fintype.card_coe]

private lemma filter_eq_iff_mem_notMem {K n r : ℕ} (ω : Fin K → (Fin n → Fin r))
    (c : Fin n → Fin r) (D : Finset (Fin K)) :
    Finset.univ.filter (fun d : Fin K ↦ ω d = c) = D ↔
      (∀ d ∈ D, ω d = c) ∧ (∀ d ∉ D, ω d ≠ c) := by
  rw [Finset.ext_iff]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨fun d hd ↦ (h d).mpr hd, fun d hd hwc ↦ hd ((h d).mp hwc)⟩,
    fun ⟨h1, h2⟩ d ↦ ⟨fun hwc ↦ by_contra fun hd ↦ h2 d hd hwc, h1 d⟩⟩

private lemma sub_one_pow_mul_inv_pow {M K m : ℕ} (hM : 0 < M) (hmK : m ≤ K) :
    ((M - 1 : ℕ) : ℝ) ^ (K - m) * (M : ℝ)⁻¹ ^ K =
      (M : ℝ)⁻¹ ^ m * (1 - (M : ℝ)⁻¹) ^ (K - m) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'; rw [Nat.cast_sub hM, Nat.cast_one]
  have hsplit : (M : ℝ)⁻¹ ^ K = (M : ℝ)⁻¹ ^ m * (M : ℝ)⁻¹ ^ (K - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmK]
  rw [hsplit, ← mul_assoc, mul_comm (((M : ℝ) - 1) ^ (K - m)) ((M : ℝ)⁻¹ ^ m), mul_assoc, ← mul_pow]
  congr 2; field_simp

/-- For each codebook word `c ∈ C`, the number of devices selecting `c` follows the binomial
probability mass function with parameters `K` and `|C|⁻¹`. -/
theorem superframeProb_contendingDevices_eq (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) {c : Fin n → Fin r} (hc : c ∈ C) (m : ℕ) :
    superframeProb K C hC (fun ω ↦ contendingDevices ω c = m) =
      (K.choose m : ℝ) * (C.card : ℝ)⁻¹ ^ m * (1 - (C.card : ℝ)⁻¹) ^ (K - m) := by
  by_cases hmK : m ≤ K
  · rw [superframeProb_eq_card_mul]
    set Ωm := Finset.univ.filter (fun ω : Fin K → (Fin n → Fin r) ↦
      (∀ d : Fin K, ω d ∈ C) ∧ contendingDevices ω c = m)
    set fiber : Finset (Fin K) → Finset (Fin K → (Fin n → Fin r)) :=
      fun D ↦ Finset.univ.filter (fun ω : Fin K → (Fin n → Fin r) ↦
        (∀ d : Fin K, ω d ∈ C) ∧ (∀ d ∈ D, ω d = c) ∧ (∀ d ∉ D, ω d ≠ c))
    have hunion : Ωm = ((Finset.univ : Finset (Fin K)).powersetCard m).biUnion fiber := by
      rw [Finset.ext_iff]; intro ω; rw [Finset.mem_filter, Finset.mem_biUnion]
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
        contendingDevices_def, ← filter_eq_iff_mem_notMem]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨_, ⟨Finset.subset_univ _, h2⟩, h1, rfl⟩,
        fun ⟨_, ⟨_, h1⟩, h2, h3⟩ ↦ ⟨h2, h3 ▸ h1⟩⟩
    have hdisj : Set.PairwiseDisjoint
        (((Finset.univ : Finset (Fin K)).powersetCard m) : Set (Finset (Fin K))) fiber := by
      intro D₁ _ D₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ω h1 h2
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and,
        ← filter_eq_iff_mem_notMem] at h1 h2
      exact hne (h1.2.symm.trans h2.2)
    have hcard_Ωm : Ωm.card = K.choose m * (C.card - 1) ^ (K - m) := by
      rw [hunion, Finset.card_biUnion hdisj,
        Finset.sum_congr rfl fun D hD ↦
          (card_fixedFiber C hc D).trans (by rw [(Finset.mem_powersetCard.mp hD).2]),
        Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [hcard_Ωm, Nat.cast_mul, Nat.cast_pow, mul_assoc,
      sub_one_pow_mul_inv_pow hC.card_pos hmK, ← mul_assoc]
  · rw [superframeProb_eq_sum]
    have hzero : ∀ ω : Fin K → (Fin n → Fin r), contendingDevices ω c ≠ m := fun ω heq ↦ by
      have hle : contendingDevices ω c ≤ K := (Finset.card_filter_le _ _).trans_eq (by simp); omega
    simp [hzero, Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hmK)]

/-- Uniform per-codeword selection probability `(C.card : ℝ)⁻¹` as a `unitInterval` value. -/
noncomputable def codewordUnitProb {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) : unitInterval :=
  ⟨(C.card : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _),
    inv_le_one_of_one_le₀ (by exact_mod_cast hC.card_pos)⟩

/-- Definitional unfolding of `codewordUnitProb`. -/
lemma codewordUnitProb_def {n r : ℕ} (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    codewordUnitProb C hC =
      ⟨(C.card : ℝ)⁻¹, inv_nonneg.mpr (Nat.cast_nonneg _),
        inv_le_one_of_one_le₀ (by exact_mod_cast hC.card_pos)⟩ := rfl

/-- Coercion of `codewordUnitProb C hC` to `ℝ` is `(C.card : ℝ)⁻¹`. -/
@[simp]
theorem coe_codewordUnitProb {n r : ℕ} (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    (codewordUnitProb C hC : ℝ) = (C.card : ℝ)⁻¹ := rfl

/-- For every `c ∈ C`, the contention count `fun ω ↦ contendingDevices ω c` has binomial law
`Bin(K, |C|⁻¹)` under `superframePMF K C hC`. -/
theorem hasLaw_contendingDevices_binomial (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) {c : Fin n → Fin r} (hc : c ∈ C) :
    ProbabilityTheory.HasLaw (fun ω ↦ contendingDevices ω c)
      (ProbabilityTheory.binomial K (codewordUnitProb C hC))
      (superframePMF K C hC).toMeasure := by
  refine ⟨Measurable.of_discrete.aemeasurable, Measure.ext_of_measureReal_singleton fun m ↦ ?_⟩
  rw [MeasureTheory.measureReal_def, Measure.map_apply .of_discrete (measurableSet_singleton m),
    ← MeasureTheory.measureReal_def, ProbabilityTheory.binomial_real_singleton,
    coe_codewordUnitProb]
  exact superframeProb_contendingDevices_eq K C hC hc m

/-- The finset of codewords in `C` selected by at least one of the `K` devices in outcome `ω`. -/
def selectedCodewords {K n r : ℕ} (C : Finset (Fin n → Fin r))
    (ω : Fin K → (Fin n → Fin r)) : Finset (Fin n → Fin r) :=
  C.filter (fun c ↦ ∃ d : Fin K, ω d = c)

/-- Definitional unfolding of `selectedCodewords`. -/
lemma selectedCodewords_def {K n r : ℕ} (C : Finset (Fin n → Fin r))
    (ω : Fin K → (Fin n → Fin r)) :
    selectedCodewords C ω = C.filter (fun c ↦ ∃ d : Fin K, ω d = c) := rfl

/-- Membership characterization for `selectedCodewords C ω`. -/
@[simp, grind =]
theorem mem_selectedCodewords_iff {K n r : ℕ} {C : Finset (Fin n → Fin r)}
    {ω : Fin K → (Fin n → Fin r)} {c : Fin n → Fin r} :
    c ∈ selectedCodewords C ω ↔ c ∈ C ∧ ∃ d : Fin K, ω d = c := by
  rw [selectedCodewords_def, Finset.mem_filter]

/-- Expected number `N_C` of distinct codewords selected by at least one device in a superframe. -/
noncomputable def expectedSelectedCodewords (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) : ℝ :=
  superframeExpectation K C hC (fun ω ↦ ((selectedCodewords C ω).card : ℝ))

/-- Definitional unfolding of `expectedSelectedCodewords`. -/
lemma expectedSelectedCodewords_def (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) :
    expectedSelectedCodewords K C hC =
      superframeExpectation K C hC (fun ω ↦ ((selectedCodewords C ω).card : ℝ)) := rfl

/-- Closed-form formula `N_C = |C| * (1 - (1 - |C|⁻¹)^K)` for the expected number of selected
codewords. -/
theorem expectedSelectedCodewords_eq (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) :
    expectedSelectedCodewords K C hC = (C.card : ℝ) * (1 - (1 - (C.card : ℝ)⁻¹) ^ K) := by
  rw [expectedSelectedCodewords_def, superframeExpectation_card_subset K C hC
    (selectedCodewords C) (fun _ ↦ Finset.filter_subset _ _)]
  have hterm : ∀ c ∈ C,
      superframeProb K C hC (fun ω ↦ c ∈ selectedCodewords C ω) =
        1 - (1 - (C.card : ℝ)⁻¹) ^ K := by
    intro c hc
    have hzero : ∀ ω : Fin K → (Fin n → Fin r),
        c ∈ selectedCodewords C ω ↔ contendingDevices ω c ≠ 0 := fun ω ↦ by
      rw [mem_selectedCodewords_iff, and_iff_right hc, contendingDevices_def, ← Nat.pos_iff_ne_zero,
        Finset.card_pos, Finset.filter_nonempty_iff]; simp
    simp_rw [hzero, superframeProb_eq_sum]
    have hsplit : (∑ ω : Fin K → (Fin n → Fin r),
        if contendingDevices ω c ≠ 0 then (superframePMF K C hC ω).toReal else 0) =
        (∑ ω : Fin K → (Fin n → Fin r), (superframePMF K C hC ω).toReal) -
          ∑ ω : Fin K → (Fin n → Fin r),
            if contendingDevices ω c = 0 then (superframePMF K C hC ω).toReal else 0 := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h0 : contendingDevices ω c = 0 <;> simp [h0]
    rw [hsplit, sum_toReal_superframePMF, ← superframeProb_eq_sum,
      superframeProb_contendingDevices_eq K C hC hc 0]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]

/-- The finset of codewords in `C` selected by a single device (`contendingDevices ω c = 1`). -/
def nonCollidedCodewords {K n r : ℕ} (C : Finset (Fin n → Fin r))
    (ω : Fin K → (Fin n → Fin r)) : Finset (Fin n → Fin r) :=
  C.filter (fun c ↦ contendingDevices ω c = 1)

/-- Definitional unfolding of `nonCollidedCodewords`. -/
lemma nonCollidedCodewords_def {K n r : ℕ} (C : Finset (Fin n → Fin r))
    (ω : Fin K → (Fin n → Fin r)) :
    nonCollidedCodewords C ω = C.filter (fun c ↦ contendingDevices ω c = 1) := rfl

/-- Membership characterization for `nonCollidedCodewords C ω`. -/
@[simp, grind =]
theorem mem_nonCollidedCodewords_iff {K n r : ℕ} {C : Finset (Fin n → Fin r)}
    {ω : Fin K → (Fin n → Fin r)} {c : Fin n → Fin r} :
    c ∈ nonCollidedCodewords C ω ↔ c ∈ C ∧ contendingDevices ω c = 1 := by
  rw [nonCollidedCodewords_def, Finset.mem_filter]

/-- Expected number `N_S` of non-collided codewords in a superframe. -/
noncomputable def expectedNonCollidedCodewords (K : ℕ) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) : ℝ :=
  superframeExpectation K C hC (fun ω ↦ ((nonCollidedCodewords C ω).card : ℝ))

/-- Definitional unfolding of `expectedNonCollidedCodewords`. -/
lemma expectedNonCollidedCodewords_def (K : ℕ) {n r : ℕ} (C : Finset (Fin n → Fin r))
    (hC : C.Nonempty) :
    expectedNonCollidedCodewords K C hC =
      superframeExpectation K C hC (fun ω ↦ ((nonCollidedCodewords C ω).card : ℝ)) := rfl

/-- Closed-form formula `N_S = K * (1 - |C|⁻¹)^(K - 1)` for `1 ≤ K`. -/
theorem expectedNonCollidedCodewords_eq {K : ℕ} (hK : 1 ≤ K) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    expectedNonCollidedCodewords K C hC = (K : ℝ) * (1 - (C.card : ℝ)⁻¹) ^ (K - 1) := by
  rw [expectedNonCollidedCodewords_def,
    superframeExpectation_card_subset K C hC (nonCollidedCodewords C)
      (fun _ ↦ Finset.filter_subset _ _)]
  have hterm : ∀ c ∈ C,
      superframeProb K C hC (fun ω ↦ c ∈ nonCollidedCodewords C ω) =
        (K : ℝ) * (C.card : ℝ)⁻¹ * (1 - (C.card : ℝ)⁻¹) ^ (K - 1) := by
    intro c hc
    have hmem : ∀ ω : Fin K → (Fin n → Fin r),
        (c ∈ nonCollidedCodewords C ω) ↔ contendingDevices ω c = 1 :=
      fun ω ↦ by rw [mem_nonCollidedCodewords_iff, and_iff_right hc]
    simp_rw [hmem, superframeProb_contendingDevices_eq K C hC hc 1]; simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hC0 : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hC.card_pos.ne'
  have hK1 : 0 < K := hK; field_simp

/-- Codeword non-collision probability `P_N = (1 - M⁻¹)^(K - 1)`. -/
noncomputable def nonCollisionProb (K M : ℕ) : ℝ := (1 - (M : ℝ)⁻¹) ^ (K - 1)

/-- Definitional unfolding of `nonCollisionProb`. -/
lemma nonCollisionProb_def (K M : ℕ) : nonCollisionProb K M = (1 - (M : ℝ)⁻¹) ^ (K - 1) := rfl

/-- `nonCollisionProb K M` is nonnegative for all `K, M : ℕ`. -/
theorem nonCollisionProb_nonneg (K M : ℕ) : 0 ≤ nonCollisionProb K M := by
  rw [nonCollisionProb_def]; rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact pow_nonneg (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hM))) _

/-- `nonCollisionProb K M` is at most `1` for all `K, M : ℕ`. -/
theorem nonCollisionProb_le_one (K M : ℕ) : nonCollisionProb K M ≤ 1 := by
  rw [nonCollisionProb_def]; rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · exact pow_le_one₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hM)))
      (sub_le_self 1 (by positivity))

/-- Relation `P_N = N_S / K` between non-collision probability and expected non-collided codewords
for `1 ≤ K`. -/
theorem nonCollisionProb_eq_div {K : ℕ} (hK : 1 ≤ K) {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) :
    nonCollisionProb K C.card = expectedNonCollidedCodewords K C hC / (K : ℝ) := by
  have hK0 : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [nonCollisionProb_def, expectedNonCollidedCodewords_eq hK C hC]; field_simp

/-- A tagged device `d₀ : Fin K` experiences no codeword collision with probability
`nonCollisionProb K C.card`. -/
theorem superframeProb_device_nonCollided_eq {K : ℕ} {n r : ℕ}
    (C : Finset (Fin n → Fin r)) (hC : C.Nonempty) (d₀ : Fin K) :
    superframeProb K C hC (fun ω ↦ ∀ d : Fin K, d ≠ d₀ → ω d ≠ ω d₀) =
      nonCollisionProb K C.card := by
  rw [superframeProb_eq_card_mul]
  set Ωnc := Finset.univ.filter (fun ω : Fin K → (Fin n → Fin r) ↦
    (∀ d : Fin K, ω d ∈ C) ∧ (∀ d : Fin K, d ≠ d₀ → ω d ≠ ω d₀))
  set fiber : (Fin n → Fin r) → Finset (Fin K → (Fin n → Fin r)) :=
    fun c ↦ Finset.univ.filter (fun ω : Fin K → (Fin n → Fin r) ↦
      (∀ d : Fin K, ω d ∈ C) ∧
        (∀ d ∈ ({d₀} : Finset (Fin K)), ω d = c) ∧
        (∀ d ∉ ({d₀} : Finset (Fin K)), ω d ≠ c))
  have hunion : Ωnc = C.biUnion fiber := by
    ext ω; simp only [Ωnc, fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_singleton, forall_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨ω d₀, h1 d₀, h1, rfl, h2⟩, fun ⟨_, _, h1, rfl, h2⟩ ↦ ⟨h1, h2⟩⟩
  have hdisj : Set.PairwiseDisjoint (C : Set (Fin n → Fin r)) fiber := by
    intro c₁ _ c₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro ω h1 h2
    simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      forall_eq] at h1 h2
    exact hne (h1.2.1.symm.trans h2.2.1)
  have hcard_Ωnc : Ωnc.card = C.card * (C.card - 1) ^ (K - 1) := by
    rw [hunion, Finset.card_biUnion hdisj]
    have hterm : ∀ c ∈ C, (fiber c).card = (C.card - 1) ^ (K - 1) :=
      fun c hc ↦ (card_fixedFiber C hc {d₀}).trans (by simp)
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  rw [hcard_Ωnc, Nat.cast_mul, Nat.cast_pow, mul_assoc,
    sub_one_pow_mul_inv_pow hC.card_pos d₀.pos, pow_one, ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hC.card_pos.ne'), one_mul, nonCollisionProb_def]

/-- Resource allocation probability `P_alloc = R / 𝔼[V]` when `𝔼[V] > R`, and `1` otherwise. -/
noncomputable def resourceAllocProb (R expV : ℝ) : ℝ := if expV > R then R / expV else 1

/-- Definitional unfolding of `resourceAllocProb`. -/
lemma resourceAllocProb_def (R expV : ℝ) :
    resourceAllocProb R expV = if expV > R then R / expV else 1 := rfl

/-- `resourceAllocProb R expV` is nonnegative whenever `0 ≤ R`. -/
theorem resourceAllocProb_nonneg {R expV : ℝ} (hR : 0 ≤ R) : 0 ≤ resourceAllocProb R expV := by
  rw [resourceAllocProb_def]; split_ifs with hgt
  · exact div_nonneg hR (le_trans hR hgt.le)
  · exact zero_le_one

/-- `resourceAllocProb R expV` is at most `1` whenever `0 ≤ R`. -/
theorem resourceAllocProb_le_one {R expV : ℝ} (hR : 0 ≤ R) : resourceAllocProb R expV ≤ 1 := by
  rw [resourceAllocProb_def]; split_ifs with hgt
  · exact (div_le_one (lt_of_le_of_lt hR hgt)).mpr hgt.le
  · exact le_rfl

/-- `resourceAllocProb R expV` is strictly positive whenever `0 < R`. -/
theorem resourceAllocProb_pos {R expV : ℝ} (hR : 0 < R) : 0 < resourceAllocProb R expV := by
  rw [resourceAllocProb_def]; split_ifs with hgt
  · exact div_pos hR (lt_trans hR hgt)
  · exact zero_lt_one

/-- Random access success probability `P_S = P_N * P_alloc`. -/
noncomputable def raSuccessProb (K M : ℕ) (R expV : ℝ) : ℝ :=
  nonCollisionProb K M * resourceAllocProb R expV

/-- Definitional unfolding of `raSuccessProb`. -/
lemma raSuccessProb_def (K M : ℕ) (R expV : ℝ) :
    raSuccessProb K M R expV = nonCollisionProb K M * resourceAllocProb R expV := rfl

/-- `raSuccessProb K M R expV` is nonnegative whenever `0 ≤ R`. -/
theorem raSuccessProb_nonneg (K M : ℕ) {R expV : ℝ} (hR : 0 ≤ R) :
    0 ≤ raSuccessProb K M R expV :=
  mul_nonneg (nonCollisionProb_nonneg K M) (resourceAllocProb_nonneg hR)

/-- `raSuccessProb K M R expV` is at most `1` whenever `0 ≤ R`. -/
theorem raSuccessProb_le_one (K M : ℕ) {R expV : ℝ} (hR : 0 ≤ R) :
    raSuccessProb K M R expV ≤ 1 :=
  (mul_le_mul_of_nonneg_right (nonCollisionProb_le_one K M)
    (resourceAllocProb_nonneg hR)).trans (by simpa using resourceAllocProb_le_one hR)

/-- Expected grant utilization `𝔼[η] = 𝔼[C] / 𝔼[V]`. -/
noncomputable def expectedGrantUtil (expC expV : ℝ) : ℝ := expC / expV

/-- Definitional unfolding of `expectedGrantUtil`. -/
lemma expectedGrantUtil_def (expC expV : ℝ) : expectedGrantUtil expC expV = expC / expV := rfl

/-- Cancellation of the positive factor `P_alloc` in the grant utilization ratio
`(𝔼[C] * P_alloc) / (𝔼[V] * P_alloc) = 𝔼[C] / 𝔼[V]`. -/
theorem grantUtil_cancel_resourceAllocProb (c v R expV : ℝ)
    (hp : 0 < resourceAllocProb R expV) :
    (c * resourceAllocProb R expV) / (v * resourceAllocProb R expV) = c / v :=
  mul_div_mul_right c v hp.ne'

end AccessMetrics

end Papers.arxiv_2105_12871
