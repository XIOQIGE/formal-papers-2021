module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10256.Defs
public import Papers.arxiv_2102_10256.SensitivityBound
public import Papers.arxiv_2102_10256.SensitivityExistence
public import Mathlib.Probability.Distributions.Binomial

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Adaptive Estimation of the Defective Count

Formalizes the threshold-testing subroutine `LoM(d̂, q̂, ε̂)` (`algo:sub`), the exact distributional
bridge from the Bernoulli group-testing design (`bernoulliMatrixPMF`, `testOutcomePMF`,
`bernoulliDesignMeasure`) to `Bin(R, lomPosProb f d qHat)`, the error bound (`lem:sub:error`), the
`d`-independent adaptive two-phase exponential-doubling and binary-search stochastic process
(`algo:est`, `algoEstPMF`), its correctness and stage/sample complexity (`lem:estimation:d`), and
compiling counterexamples documenting the two genuine gaps in `estimation_d.tex` (flat prefixes
`f(0) = f(2)` and unbounded `H(f, 2) / H(f, d)` at the initial stage `d̂ = 2`).

## Main declarations

- **Subroutine `LoM` & threshold equivalence**: `lomPosProb`, `lomPrevPosProb`, `lomSensitivity`,
  `lomTests`, `lomDecideCount`, `lomDecide`, `lomPosProb_sub_lomPrevPosProb`,
  `lomDecide_iff_threshold`, `lomPosProb_mono`.
- **Distributional bridge & error bound (`lem:sub:error`)**:
  `toMeasure_bernoulliOutcomeCount_eq_binomial`, `map_posCount_bernoulliDesignMeasure_eq_binomial`,
  `lomDecide_error_logb_le`, `bernoulliDesignMeasure_lomDecide_error_le`.
- **Adaptive estimation process (`algo:est`, `lem:estimation:d`)**: `lomStepPMF`,
  `algoEstBinarySearchPMF`, `algoEstDoublingPMF`, `algoEstPMF`, `estimateDefectiveCount_correct`,
  `estimateDefectiveCount_correct_of_H2_le`.
- **Sharpness counterexamples**: `errata_counterexample_algo_est_flat_prefix`,
  `counterexample_estimation_sensitivity_gap`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{algo:sub}`,
  `\label{lem:sub:error}` (`estimation_d.tex:117-193`): `lomPosProb`, `lomPrevPosProb`,
  `lomSensitivity`, `lomTests`, `lomDecide`, `lomDecide_iff_threshold`,
  `toMeasure_bernoulliOutcomeCount_eq_binomial`, `lomDecide_error_logb_le`,
  `bernoulliDesignMeasure_lomDecide_error_le`.
- `\label{algo:est}`, `\label{lem:estimation:d}` (`main_results.tex:223-226`,
  `estimation_d.tex:197-237`): `lomStepPMF`, `algoEstBinarySearchPMF`, `algoEstDoublingPMF`,
  `algoEstPMF`, `estimateDefectiveCount_correct`, `estimateDefectiveCount_correct_of_H2_le`,
  `errata_counterexample_algo_est_flat_prefix`, `counterexample_estimation_sensitivity_gap`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10256

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Subroutine `LoM(d̂, q̂, ε̂)` and threshold equivalence -/

/-- Positive test probability `P̂_+(d̂, q̂)` conditioned on `d = d̂` (`eq:lompp`). -/
@[expose] def lomPosProb (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) : ℝ := itemInclPosProbNonDef f dHat qHat

lemma lomPosProb_def (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) :
    lomPosProb f dHat qHat = itemInclPosProbNonDef f dHat qHat := rfl

lemma lomPosProb_mem_Icc {f : ℕ → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (d : ℕ) {qHat : ℝ}
    (hq : qHat ∈ Set.Icc (0 : ℝ) 1) : lomPosProb f d qHat ∈ Set.Icc (0 : ℝ) 1 :=
  itemInclPosProbNonDef_mem_Icc hf_mem d hq

/-- Positive test probability `P̂_-(d̂, q̂)` conditioned on `d = d̂ - 1`. -/
@[expose] def lomPrevPosProb (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) : ℝ := itemExclPosProbDef f dHat qHat

lemma lomPrevPosProb_def (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) :
    lomPrevPosProb f dHat qHat = itemExclPosProbDef f dHat qHat := rfl

/-- Putative sensitivity `Δ̂(d̂, q̂)` (`eq:def:lompgap`). -/
@[expose] def lomSensitivity (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) : ℝ :=
  itemInclSensitivity f dHat qHat

lemma lomSensitivity_def (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) :
    lomSensitivity f dHat qHat = itemInclSensitivity f dHat qHat := rfl

/-- Sample count `R̂ = ⌈8.32 * ((1 - q̂) / (q̂ * Δ̂))² * log₂(1 / ε̂)⌉` (`eq:def:lomrs`). -/
@[expose] def lomTests (f : ℕ → ℝ) (dHat : ℕ) (qHat epsHat : ℝ) : ℕ :=
  Nat.ceil (8.32 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
    Real.logb 2 (1 / epsHat))

lemma lomTests_def (f : ℕ → ℝ) (dHat : ℕ) (qHat epsHat : ℝ) :
    lomTests f dHat qHat epsHat =
      Nat.ceil (8.32 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
        Real.logb 2 (1 / epsHat)) := rfl

/-- Decision predicate of `LoM` on positive-test count `k` (`eq:lom_l`). -/
@[expose] def lomDecideCount (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) (R k : ℕ) : Prop :=
  (k : ℝ) / (R : ℝ) ≤
    lomPosProb f dHat qHat - qHat / (2 * (1 - qHat)) * lomSensitivity f dHat qHat

lemma lomDecideCount_def (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) (R k : ℕ) :
    lomDecideCount f dHat qHat R k =
      ((k : ℝ) / (R : ℝ) ≤
        lomPosProb f dHat qHat - qHat / (2 * (1 - qHat)) * lomSensitivity f dHat qHat) := rfl

/-- Decision predicate of `LoM` on boolean test outcomes `Y : Fin R → Bool` (`eq:lom_l`). -/
@[expose] def lomDecide (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) (R : ℕ) (Y : Fin R → Bool) : Prop :=
  lomDecideCount f dHat qHat R (Finset.univ.filter fun t : Fin R ↦ Y t).card

lemma lomDecide_def (f : ℕ → ℝ) (dHat : ℕ) (qHat : ℝ) (R : ℕ) (Y : Fin R → Bool) :
    lomDecide f dHat qHat R Y =
      lomDecideCount f dHat qHat R (Finset.univ.filter fun t : Fin R ↦ Y t).card := rfl

/-- Gap identity `P̂_+ - P̂_- = (q̂ / (1 - q̂)) * Δ̂` (`eq:lompgap_dif`). -/
theorem lomPosProb_sub_lomPrevPosProb {f : ℕ → ℝ} {dHat : ℕ} {qHat : ℝ} (hd : 1 ≤ dHat)
    (hq : qHat ≠ 1) :
    lomPosProb f dHat qHat - lomPrevPosProb f dHat qHat =
      qHat / (1 - qHat) * lomSensitivity f dHat qHat := by
  rw [lomPosProb_def, lomPrevPosProb_def, lomSensitivity_def,
    itemInclPosProbNonDef_eq_itemExclPosProbNonDef, ← itemExclSensitivity_def]
  exact itemExclSensitivity_eq hd hq

lemma lomDecideCount_iff_threshold {f : ℕ → ℝ} {dHat : ℕ} {qHat : ℝ} (hd : 1 ≤ dHat)
    (hq : qHat ≠ 1) (R k : ℕ) :
    lomDecideCount f dHat qHat R k ↔
      (k : ℝ) / (R : ℝ) ≤ (lomPosProb f dHat qHat + lomPrevPosProb f dHat qHat) / 2 := by
  rw [lomDecideCount_def]
  have hsub := lomPosProb_sub_lomPrevPosProb (f := f) hd hq
  have hhalf : qHat / (2 * (1 - qHat)) * lomSensitivity f dHat qHat =
      (qHat / (1 - qHat) * lomSensitivity f dHat qHat) / 2 := by
    field_simp [sub_ne_zero.mpr (Ne.symm hq)]
  constructor <;> intro h <;> linarith

/-- Midpoint threshold equivalence (`eq:sub:threshold`). -/
theorem lomDecide_iff_threshold {f : ℕ → ℝ} {dHat : ℕ} {qHat : ℝ} (hd : 1 ≤ dHat)
    (hq : qHat ≠ 1) (R : ℕ) (Y : Fin R → Bool) :
    lomDecide f dHat qHat R Y ↔
      ((Finset.univ.filter fun t : Fin R ↦ Y t).card : ℝ) / (R : ℝ) ≤
        (lomPosProb f dHat qHat + lomPrevPosProb f dHat qHat) / 2 :=
  lomDecideCount_iff_threshold hd hq R _

lemma lomPrevPosProb_eq_lomPosProb_pred {f : ℕ → ℝ} {dHat : ℕ} (hd : 1 ≤ dHat) (qHat : ℝ) :
    lomPrevPosProb f dHat qHat = lomPosProb f (dHat - 1) qHat := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [lomPrevPosProb_def, lomPosProb_def, itemExclPosProbDef_def, itemInclPosProbNonDef_def]
  simp only [Nat.add_sub_cancel]

/-- Monotonicity of `lomPosProb f d qHat` in the defective count `d`. -/
theorem lomPosProb_mono {f : ℕ → ℝ} (hf_mono : Monotone f) {qHat : ℝ}
    (hq : qHat ∈ Set.Icc (0 : ℝ) 1) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    lomPosProb f d₁ qHat ≤ lomPosProb f d₂ qHat := by
  induction hd with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    by_cases hq1 : qHat = 1
    · subst hq1
      rw [lomPosProb_def, lomPosProb_def, itemInclPosProbNonDef_def, itemInclPosProbNonDef_def]
      have heval : ∀ k : ℕ, (∑ j ∈ Finset.range (k + 1),
          (k.choose j : ℝ) * (1 : ℝ) ^ j * (1 - (1 : ℝ)) ^ (k - j) * f j) = f k := fun k ↦ by
        rw [Finset.sum_eq_single k]
        · simp
        · intro j hj _
          have : j < k := by have := Finset.mem_range.mp hj; omega
          simp [zero_pow (by omega : k - j ≠ 0)]
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) hnot
      rw [heval m, heval (m + 1)]; exact hf_mono (Nat.le_succ m)
    · have hsub := lomPosProb_sub_lomPrevPosProb (f := f) (dHat := m + 1) (by omega) hq1
      rw [lomPrevPosProb_eq_lomPosProb_pred (by omega), Nat.add_sub_cancel] at hsub
      have hΔ : 0 ≤ lomSensitivity f (m + 1) qHat := by
        rw [lomSensitivity_def, itemInclSensitivity_eq_sum f (by omega) qHat]
        exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
          (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg (sub_nonneg.mpr hq.2) _))
          (sub_nonneg.mpr (hf_mono (Nat.le_succ j)))
      linarith [mul_nonneg (div_nonneg hq.1 (sub_nonneg.mpr hq.2)) hΔ]

/-! ### Exact distributional bridge to `Bin(R, lomPosProb f d qHat)` -/

private def boolTrueCount {ι : Type*} [Fintype ι] (w : ι → Bool) : ℕ :=
  (Finset.univ.filter fun t : ι ↦ w t = true).card

private lemma boolTrueCount_le {ι : Type*} [Fintype ι] (w : ι → Bool) :
    boolTrueCount w ≤ Fintype.card ι :=
  (Finset.card_filter_le _ _).trans_eq Finset.card_univ

private lemma sum_choose_pow_sub_pow (m : ℕ) (q : ℝ) :
    (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j)) = 1 := by
  have hpow := add_pow q (1 - q) m
  rw [add_sub_cancel, one_pow] at hpow
  simpa [mul_assoc, mul_left_comm, mul_comm] using hpow.symm

private lemma prod_bernoulliBitPMF_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : ι → Bool, ∏ t : ι, bernoulliBitPMF q hq (w t)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : ι) b ↦ bernoulliBitPMF q hq b)]
  exact Finset.prod_eq_one fun _ _ ↦ by
    rw [Fintype.sum_bool]; simpa [bernoulliBitPMF_apply] using bernoulliBitPMF_sum q hq

private lemma sum_prod_bernoulliBitPMF_eq_card {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (j : ℕ) :
    (∑ w : ι → Bool, if boolTrueCount w = j then ∏ t : ι, bernoulliBitPMF p hp (w t) else 0) =
      ENNReal.ofReal
        (((Fintype.card ι).choose j : ℝ) * p ^ j * (1 - p) ^ (Fintype.card ι - j)) := by
  classical
  let e : (ι → Bool) ≃ Finset ι :=
    { toFun := fun w ↦ Finset.univ.filter fun t : ι ↦ w t = true
      invFun := fun S t ↦ decide (t ∈ S)
      left_inv := fun w ↦ by ext t; simp
      right_inv := fun S ↦ by ext t; simp }
  have hprod : ∀ w : ι → Bool, (∏ t : ι, bernoulliBitPMF p hp (w t)) =
      ENNReal.ofReal p ^ boolTrueCount w *
        ENNReal.ofReal (1 - p) ^ (Fintype.card ι - boolTrueCount w) := fun w ↦ by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t : ι ↦ w t = true)]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ι))
      (p := fun t : ι ↦ w t = true)
    rw [Finset.card_univ] at hsum
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [boolTrueCount, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    · rw [show Fintype.card ι - boolTrueCount w =
            (Finset.univ.filter fun t : ι ↦ ¬ w t = true).card by rw [boolTrueCount]; omega,
          ← Finset.prod_const]
      exact Finset.prod_congr rfl fun t ht ↦ by
        simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp ht).2]
  rw [Fintype.sum_equiv e _ (fun S ↦ if S.card = j then
        ENNReal.ofReal p ^ j * ENNReal.ofReal (1 - p) ^ (Fintype.card ι - j) else 0)
      (fun w ↦ by
        have he : (e w).card = boolTrueCount w := rfl
        by_cases h : boolTrueCount w = j <;> simp only [h, he, ↓reduceIte, hprod w]),
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    show (Finset.univ.filter fun S : Finset ι ↦ S.card = j) =
      (Finset.univ : Finset ι).powersetCard j by ext S; simp [Finset.mem_powersetCard],
    Finset.card_powersetCard, Finset.card_univ,
    ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 j)),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hp.1,
    ENNReal.ofReal_pow (sub_nonneg.mpr hp.2), mul_assoc]

private lemma sum_row_outcome_eq {f : ℕ → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {n d : ℕ}
    {D : Finset (Fin n)} (hD : D.card = d) {qHat : ℝ} (hq : qHat ∈ Set.Icc (0 : ℝ) 1)
    (y : Bool) :
    (∑ r : Fin n → Bool, (∏ i : Fin n, bernoulliBitPMF qHat hq (r i)) *
        bernoulliBitPMF (f (D.filter fun i ↦ r i).card) (hf_mem _) y) =
      bernoulliBitPMF (lomPosProb f d qHat) (lomPosProb_mem_Icc hf_mem d hq) y := by
  classical
  let e : ((D → Bool) × ({i : Fin n // i ∉ D} → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun p i ↦ if h : i ∈ D then p.1 ⟨i, h⟩ else p.2 ⟨i, h⟩
      invFun := fun r ↦ (fun i ↦ r i.1, fun i ↦ r i.1)
      left_inv := fun ⟨r₁, r₂⟩ ↦ by ext i <;> simp [i.2]
      right_inv := fun r ↦ by ext i; dsimp; split_ifs with h <;> rfl }
  have hsplit : (∑ r : Fin n → Bool, (∏ i : Fin n, bernoulliBitPMF qHat hq (r i)) *
        bernoulliBitPMF (f (D.filter fun i ↦ r i).card) (hf_mem _) y) =
      ∑ r₁ : D → Bool, (∏ i : D, bernoulliBitPMF qHat hq (r₁ i)) *
        bernoulliBitPMF (f (boolTrueCount r₁)) (hf_mem _) y := by
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
    have hcongr : ∀ r₂ : {i : Fin n // i ∉ D} → Bool,
        (∏ i : Fin n, bernoulliBitPMF qHat hq (e (r₁, r₂) i)) *
          bernoulliBitPMF (f (D.filter fun i ↦ e (r₁, r₂) i).card) (hf_mem _) y =
        (∏ i : D, bernoulliBitPMF qHat hq (r₁ i)) *
          ((∏ i : {i : Fin n // i ∉ D}, bernoulliBitPMF qHat hq (r₂ i)) *
            bernoulliBitPMF (f (boolTrueCount r₁)) (hf_mem _) y) := fun r₂ ↦ by
      have hcard : (D.filter fun i ↦ e (r₁, r₂) i).card = boolTrueCount r₁ := by
        rw [Finset.card_filter, boolTrueCount, Finset.card_filter, ← Finset.sum_coe_sort]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [e, i.2]
      have hprod : (∏ i : Fin n, bernoulliBitPMF qHat hq (e (r₁, r₂) i)) =
          (∏ i : D, bernoulliBitPMF qHat hq (r₁ i)) *
            ∏ i : {i : Fin n // i ∉ D}, bernoulliBitPMF qHat hq (r₂ i) := by
        rw [← Fintype.prod_subtype_mul_prod_subtype (fun i : Fin n ↦ i ∈ D)]
        refine congrArg₂ (· * ·) ?_ ?_
        · rw [show @Finset.univ D _ = @Finset.univ D (Subtype.fintype fun i : Fin n ↦ i ∈ D) by
            ext i; simp]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.2]
        · rw [show @Finset.univ {i : Fin n // i ∉ D} _ =
            @Finset.univ {i : Fin n // i ∉ D} (Subtype.fintype fun i : Fin n ↦ i ∉ D) by
              ext i; simp]
          exact Finset.prod_congr rfl fun i _ ↦ by simp [e, i.2]
      rw [hprod, mul_assoc]; congr 2; simp only [hcard]
    simp_rw [hcongr, ← Finset.mul_sum, ← Finset.sum_mul, prod_bernoulliBitPMF_eq_one hq, one_mul]
  rw [hsplit]
  simp_rw [show ∀ r₁ : D → Bool, (∏ i : D, bernoulliBitPMF qHat hq (r₁ i)) *
      bernoulliBitPMF (f (boolTrueCount r₁)) (hf_mem _) y =
    ∑ j ∈ Finset.range (d + 1), if j = boolTrueCount r₁ then
      (∏ i : D, bernoulliBitPMF qHat hq (r₁ i)) * bernoulliBitPMF (f j) (hf_mem j) y else 0
    from fun r₁ ↦ by
      rw [Finset.sum_ite_eq' (Finset.range (d + 1)) (boolTrueCount r₁),
        ite_eq_left_iff.mpr (fun hnot ↦ absurd
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa [hD] using boolTrueCount_le r₁)))
          hnot)]]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl (g := fun j ↦
      ENNReal.ofReal ((d.choose j : ℝ) * qHat ^ j * (1 - qHat) ^ (d - j)) *
        bernoulliBitPMF (f j) (hf_mem j) y) fun j _ ↦ ?_).trans ?_
  · calc (∑ r₁ : D → Bool, if j = boolTrueCount r₁ then
          (∏ i : D, bernoulliBitPMF qHat hq (r₁ i)) * bernoulliBitPMF (f j) (hf_mem j) y else 0)
        = (∑ r₁ : D → Bool, if boolTrueCount r₁ = j then
            ∏ i : D, bernoulliBitPMF qHat hq (r₁ i) else 0) * bernoulliBitPMF (f j)
              (hf_mem j) y := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          by_cases h : boolTrueCount r₁ = j
          · subst h; simp
          · simp only [h, Ne.symm h, ↓reduceIte, zero_mul]
      _ = ENNReal.ofReal ((d.choose j : ℝ) * qHat ^ j * (1 - qHat) ^ (d - j)) *
            bernoulliBitPMF (f j) (hf_mem j) y := by
          rw [sum_prod_bernoulliBitPMF_eq_card hq, Fintype.card_coe, hD]
  · cases y <;> simp only [bernoulliBitPMF_apply, Bool.false_eq_true, ↓reduceIte] <;>
      simp_rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (pow_nonneg hq.1 _)) (pow_nonneg (sub_nonneg.mpr hq.2) _))]
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg (sub_nonneg.mpr hq.2) _))
        (sub_nonneg.mpr (hf_mem j).2))]
      congr 1; rw [lomPosProb_def, itemInclPosProbNonDef_def]
      have h1 := sum_choose_pow_sub_pow d qHat
      have hdiff : (∑ j ∈ Finset.range (d + 1),
          (d.choose j : ℝ) * qHat ^ j * (1 - qHat) ^ (d - j) * (1 - f j)) =
        (∑ j ∈ Finset.range (d + 1), (d.choose j : ℝ) * qHat ^ j * (1 - qHat) ^ (d - j)) -
        ∑ j ∈ Finset.range (d + 1),
          (d.choose j : ℝ) * qHat ^ j * (1 - qHat) ^ (d - j) * f j := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg (sub_nonneg.mpr hq.2) _))
        (hf_mem j).1)]
      congr 1

private lemma bernoulliOutcomePMF_apply {f : ℕ → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {n d R : ℕ} {D : Finset (Fin n)} (hD : D.card = d) {qHat : ℝ}
    (hq : qHat ∈ Set.Icc (0 : ℝ) 1) (Y : Fin R → Bool) :
    ((bernoulliMatrixPMF R n qHat hq).bind (testOutcomePMF f hf_mem D)) Y =
      ∏ t : Fin R, bernoulliBitPMF (lomPosProb f d qHat)
        (lomPosProb_mem_Icc hf_mem d hq) (Y t) := by
  rw [PMF.bind_apply, tsum_fintype]
  simp only [bernoulliMatrixPMF_apply, testOutcomePMF_apply, poolDefectives_def,
    ← Finset.prod_mul_distrib]
  let e : (Fin R → Fin n → Bool) ≃ Matrix (Fin R) (Fin n) Bool := Matrix.of
  rw [← Fintype.sum_equiv e
    (fun g ↦ ∏ t : Fin R, (∏ i : Fin n, bernoulliBitPMF qHat hq (g t i)) *
      bernoulliBitPMF (f (D.filter fun i ↦ g t i).card) (hf_mem _) (Y t))
    (fun M ↦ ∏ t : Fin R, (∏ i : Fin n, bernoulliBitPMF qHat hq (M t i)) *
      bernoulliBitPMF (f (D.filter fun i ↦ M t i).card) (hf_mem _) (Y t))
    (fun _ ↦ rfl)]
  rw [← Fintype.prod_sum (fun (t : Fin R) (r : Fin n → Bool) ↦
    (∏ i : Fin n, bernoulliBitPMF qHat hq (r i)) *
      bernoulliBitPMF (f (D.filter fun i ↦ r i).card) (hf_mem _) (Y t))]
  exact Finset.prod_congr rfl fun t _ ↦ sum_row_outcome_eq hf_mem hD hq (Y t)

/-- Exact distributional bridge: for any fixed defective set `D ⊆ Fin n` with `D.card = d`, the
positive-outcome count under `bernoulliMatrixPMF` and `testOutcomePMF` has exact law
`Bin(R, lomPosProb f d qHat)`. -/
theorem toMeasure_bernoulliOutcomeCount_eq_binomial {f : ℕ → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {n d R : ℕ} {D : Finset (Fin n)} (hD : D.card = d)
    {qHat : ℝ} (hq : qHat ∈ Set.Icc (0 : ℝ) 1) :
    ((bernoulliMatrixPMF R n qHat hq).bind fun M ↦
      (testOutcomePMF f hf_mem D M).map fun Y ↦
        (Finset.univ.filter fun t : Fin R ↦ Y t).card).toMeasure =
      Bin(R, ⟨lomPosProb f d qHat, lomPosProb_mem_Icc hf_mem d hq⟩) := by
  set p := lomPosProb f d qHat
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := lomPosProb_mem_Icc hf_mem d hq
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k)]
  have hbind : ((bernoulliMatrixPMF R n qHat hq).bind fun M ↦
      (testOutcomePMF f hf_mem D M).map fun Y ↦
        (Finset.univ.filter fun t : Fin R ↦ Y t).card) k =
      (((bernoulliMatrixPMF R n qHat hq).bind (testOutcomePMF f hf_mem D)).map
        fun Y ↦ (Finset.univ.filter fun t : Fin R ↦ Y t).card) k := by
    rw [PMF.map_bind]
  rw [hbind, PMF.map_apply, tsum_fintype]
  have hsum : (∑ Y : Fin R → Bool, if k = (Finset.univ.filter fun t : Fin R ↦ Y t).card then
        ((bernoulliMatrixPMF R n qHat hq).bind (testOutcomePMF f hf_mem D)) Y else 0) =
      ENNReal.ofReal ((R.choose k : ℝ) * p ^ k * (1 - p) ^ (R - k)) := by
    calc (∑ Y : Fin R → Bool, if k = (Finset.univ.filter fun t : Fin R ↦ Y t).card then
            ((bernoulliMatrixPMF R n qHat hq).bind (testOutcomePMF f hf_mem D)) Y else 0)
          = ∑ Y : Fin R → Bool, if boolTrueCount Y = k then
              ∏ t : Fin R, bernoulliBitPMF p hp (Y t) else 0 := by
            refine Finset.sum_congr rfl fun Y _ ↦ ?_
            have hcnt : (Finset.univ.filter fun t : Fin R ↦ Y t).card = boolTrueCount Y := rfl
            rw [hcnt, bernoulliOutcomePMF_apply hf_mem hD hq Y]
            by_cases h : boolTrueCount Y = k
            · simp only [h, ↓reduceIte]; rfl
            · simp only [h, Ne.symm h, ↓reduceIte]
        _ = ENNReal.ofReal ((R.choose k : ℝ) * p ^ k * (1 - p) ^ (R - k)) := by
            simpa [Fintype.card_fin] using sum_prod_bernoulliBitPMF_eq_card (ι := Fin R) hp k
  refine (Finset.sum_congr rfl fun Y _ ↦ by split_ifs <;> rfl).trans (hsum.trans ?_)
  have hbin : Bin(R, ⟨p, hp⟩) {k} = ENNReal.ofReal (Bin(R, ⟨p, hp⟩).real {k}) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hbin, ProbabilityTheory.binomial_real_singleton]

/-- Under `bernoulliDesignMeasure`, the positive-test count `#{t | Y t}` has exact law
`Bin(R, lomPosProb f d qHat)`. -/
theorem map_posCount_bernoulliDesignMeasure_eq_binomial {f : ℕ → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {n d R : ℕ} (hdn : d ≤ n) {qHat : ℝ}
    (hq : qHat ∈ Set.Icc (0 : ℝ) 1) :
    (bernoulliDesignMeasure f hf_mem n d R hdn qHat hq).map
      (fun ω ↦ (Finset.univ.filter fun t : Fin R ↦ ω.2.2 t).card) =
      Bin(R, ⟨lomPosProb f d qHat, lomPosProb_mem_Icc hf_mem d hq⟩) := by
  set p := lomPosProb f d qHat
  have hp : p ∈ Set.Icc (0 : ℝ) 1 := lomPosProb_mem_Icc hf_mem d hq
  let cnt : Finset (Fin n) × Matrix (Fin R) (Fin n) Bool × (Fin R → Bool) → ℕ :=
    fun ω ↦ (Finset.univ.filter fun t : Fin R ↦ ω.2.2 t).card
  rw [bernoulliDesignMeasure_def, PMF.toMeasure_map cnt _ Measurable.of_discrete]
  refine Measure.ext_of_singleton fun k ↦ ?_
  rw [PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
    bernoulliDesignPMF_def, PMF.map_bind, PMF.bind_apply]
  have hterm : ∀ D : Finset (Fin n),
      uniformDefectivePMF n d hdn D *
        (((bernoulliMatrixPMF R n qHat hq).bind fun M ↦
          (testOutcomePMF f hf_mem D M).map fun Y ↦ (D, M, Y)).map cnt) k =
      uniformDefectivePMF n d hdn D * Bin(R, ⟨p, hp⟩) {k} := fun D ↦ by
    by_cases hD : D.card = d
    · congr 1
      have hmap : (((bernoulliMatrixPMF R n qHat hq).bind fun M ↦
            (testOutcomePMF f hf_mem D M).map fun Y ↦ (D, M, Y)).map cnt) =
          (bernoulliMatrixPMF R n qHat hq).bind fun M ↦
            (testOutcomePMF f hf_mem D M).map fun Y ↦
              (Finset.univ.filter fun t : Fin R ↦ Y t).card := by
        rw [PMF.map_bind]; congr 1; funext M; rw [PMF.map_comp]; rfl
      rw [hmap, ← PMF.toMeasure_apply_singleton _ k (measurableSet_singleton k),
        toMeasure_bernoulliOutcomeCount_eq_binomial hf_mem hD hq]
    · simp [uniformDefectivePMF_apply, hD]
  simp_rw [hterm, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]; rfl

/-! ### Elementary multiplicative Chernoff bounds for `Bin(R, p)` -/

private lemma log_one_add_ge_two_mul_div {x : ℝ} (hx : 0 ≤ x) :
    2 * x / (2 + x) ≤ Real.log (1 + x) := by
  let g : ℝ → ℝ := fun u ↦ Real.log (1 + u) - 2 * u / (2 + u)
  have hd : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt g (u ^ 2 / ((1 + u) * (2 + u) ^ 2)) u := fun u hu ↦ by
    have h1 : (0 : ℝ) < 1 + u := by linarith [Set.mem_Ici.mp hu]
    have h2 : (0 : ℝ) < 2 + u := by linarith [Set.mem_Ici.mp hu]
    have hd1 : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add 1).log h1.ne'
    have hd2 : HasDerivAt (fun t ↦ 2 * t / (2 + t)) (4 / (2 + u) ^ 2) u := by
      have hnum : HasDerivAt (fun t ↦ 2 * t) 2 u := by simpa using (hasDerivAt_id u).const_mul 2
      have hden : HasDerivAt (fun t ↦ 2 + t) 1 u := by simpa using (hasDerivAt_id u).const_add 2
      exact (hnum.div hden h2.ne').congr_deriv (by ring)
    exact (hd1.sub hd2).congr_deriv (by field_simp [h1.ne', h2.ne']; ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [(hd u (interior_subset hu)).deriv]
      have : 0 ≤ u := Set.mem_Ici.mp (interior_subset hu); positivity)
  have hle := hm Set.self_mem_Ici hx hx; simp only [g, add_zero, Real.log_one, mul_zero, zero_div,
    sub_self] at hle; linarith

private lemma bennett_upper_ineq {δ : ℝ} (hδ : 0 ≤ δ) :
    δ ^ 2 / (2 + 2 * δ / 3) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  let g : ℝ → ℝ := fun u ↦ (1 + u) * Real.log (1 + u) - u - u ^ 2 / (2 + 2 * u / 3)
  have hd : ∀ u ∈ Set.Ici (0 : ℝ),
      HasDerivAt g (Real.log (1 + u) - (4 * u + 2 * u ^ 2 / 3) / (2 + 2 * u / 3) ^ 2) u :=
    fun u hu ↦ by
      have hu' : 0 ≤ u := Set.mem_Ici.mp hu
      have h1 : (0 : ℝ) < 1 + u := by linarith
      have hden : (0 : ℝ) < 2 + 2 * u / 3 := by linarith
      have hlin : HasDerivAt (fun t ↦ 1 + t) 1 u := by simpa using (hasDerivAt_id u).const_add 1
      have hlog : HasDerivAt (fun t ↦ Real.log (1 + t)) (1 / (1 + u)) u := by
        simpa using hlin.log h1.ne'
      have hd1 : HasDerivAt (fun t ↦ (1 + t) * Real.log (1 + t) - t) (Real.log (1 + u)) u :=
        ((hlin.mul hlog).sub (hasDerivAt_id u)).congr_deriv (by field_simp [h1.ne']; ring)
      have hnum : HasDerivAt (fun t ↦ t ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
      have hlin2 : HasDerivAt (fun t ↦ 2 + 2 * t / 3) (2 / 3) u := by
        simpa using (((hasDerivAt_id u).const_mul 2).div_const 3).const_add 2
      exact (hd1.sub (hnum.div hlin2 hden.ne')).congr_deriv (by ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [(hd u (interior_subset hu)).deriv]
      have hu' : 0 ≤ u := Set.mem_Ici.mp (interior_subset hu)
      have hrat : (4 * u + 2 * u ^ 2 / 3) / (2 + 2 * u / 3) ^ 2 ≤ 2 * u / (2 + u) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [sq_nonneg u, mul_nonneg hu' (sq_nonneg u)]
      linarith [log_one_add_ge_two_mul_div hu'])
  have hle := hm Set.self_mem_Ici hδ hδ; simp only [g, add_zero, Real.log_one, mul_zero,
    sub_self, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle; linarith

private lemma bennett_lower_ineq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  let g : ℝ → ℝ := fun u ↦ (1 - u) * Real.log (1 - u) + u - u ^ 2 / 2
  have hd : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt g (-Real.log (1 - u) - u) u := fun u hu ↦ by
    have h1 : (0 : ℝ) < 1 - u := sub_pos.mpr hu.2
    have hlin : HasDerivAt (fun t ↦ 1 - t) (-1) u := by simpa using (hasDerivAt_id u).const_sub 1
    have hlog : HasDerivAt (fun t ↦ Real.log (1 - t)) ((-1) / (1 - u)) u := by
      simpa using hlin.log h1.ne'
    have hsq : HasDerivAt (fun t ↦ t ^ 2 / 2) u u :=
      ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
    exact (((hlin.mul hlog).add (hasDerivAt_id u)).sub hsq).congr_deriv
      (by field_simp [h1.ne']; ring)
  have hm := monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    (fun u hu ↦ (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu ↦ (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [(hd u (interior_subset hu)).deriv]
      have h1 : 0 < 1 - u := sub_pos.mpr (interior_subset hu).2
      have hlog : Real.log (1 - u) ≤ -u :=
        (Real.log_le_log h1 (by linarith [Real.add_one_le_exp (-u)])).trans_eq (Real.log_exp (-u))
      linarith)
  have hle := hm ⟨le_rfl, zero_lt_one⟩ ⟨hδ0, hδ1⟩ hδ0
  simp only [g, sub_zero, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div, sub_self] at hle; linarith

private lemma binomial_real_eq_sum_range (R : ℕ) (p : unitInterval) (P : ℕ → Prop)
    [DecidablePred P] :
    Bin(R, p).real {k : ℕ | P k} =
      ∑ k ∈ Finset.range (R + 1), if P k then Bin(R, p).real {k} else 0 := by
  have hsum : Bin(R, p).real (⋃ k ∈ Finset.range (R + 1), ({k} : Set ℕ)) = 1 := by
    rw [measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)]
    simp_rw [ProbabilityTheory.binomial_real_singleton]; exact sum_choose_pow_sub_pow R (p : ℝ)
  have hcompl : Bin(R, p).real {k : ℕ | R < k} = 0 := by
    rw [show {k : ℕ | R < k} = (⋃ k ∈ Finset.range (R + 1), ({k} : Set ℕ))ᶜ by
        ext k; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_range,
          Set.mem_singleton_iff, not_exists]
        exact ⟨fun hk x hx hxk ↦ by omega, fun h ↦ by by_contra hle; exact h k (by omega) rfl⟩,
      Set.compl_eq_univ_sdiff,
      measureReal_sdiff (Set.subset_univ _)
        (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_singleton _) (measure_ne_top _ _),
      MeasureTheory.probReal_univ, hsum, sub_self]
  have hnull : Bin(R, p).real {k : ℕ | R < k ∧ P k} = 0 :=
    le_antisymm ((measureReal_mono (s₁ := {k : ℕ | R < k ∧ P k}) (s₂ := {k : ℕ | R < k})
      (fun _ h ↦ h.1) (h₂ := measure_ne_top _ _)).trans hcompl.le) measureReal_nonneg
  have hset : {k : ℕ | P k} =
      (⋃ k ∈ (Finset.range (R + 1)).filter P, ({k} : Set ℕ)) ∪ {k : ℕ | R < k ∧ P k} := by
    ext k; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_range, Set.mem_singleton_iff]
    exact ⟨fun hP ↦ if hk : k < R + 1 then Or.inl ⟨k, ⟨hk, hP⟩, rfl⟩ else Or.inr ⟨by omega, hP⟩,
      fun h ↦ h.elim (fun ⟨_, ⟨_, hP⟩, h'⟩ ↦ h' ▸ hP) (fun h ↦ h.2)⟩
  rw [show Bin(R, p).real {k : ℕ | P k} =
      Bin(R, p).real (⋃ k ∈ (Finset.range (R + 1)).filter P, ({k} : Set ℕ)) by
    rw [hset]; exact le_antisymm ((measureReal_union_le _ _).trans (by rw [hnull, add_zero]))
      (measureReal_mono Set.subset_union_left (h₂ := measure_ne_top _ _)),
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _), Finset.sum_filter]

private lemma binomial_exp_markov_le (R : ℕ) (p : unitInterval) (t a : ℝ) (P : ℕ → Prop)
    (hP : ∀ k : ℕ, P k → t * a ≤ t * (k : ℝ)) :
    Bin(R, p).real {k : ℕ | P k} ≤ Real.exp ((p : ℝ) * (R : ℝ) * (Real.exp t - 1) - t * a) := by
  classical
  have hmgf : ∑ k ∈ Finset.range (R + 1), Bin(R, p).real {k} * Real.exp (t * (k : ℝ)) ≤
      Real.exp ((p : ℝ) * (R : ℝ) * (Real.exp t - 1)) := by
    have hpow := add_pow ((p : ℝ) * Real.exp t) (1 - (p : ℝ)) R
    rw [show (p : ℝ) * Real.exp t + (1 - (p : ℝ)) = (p : ℝ) * (Real.exp t - 1) + 1 by ring] at hpow
    have hid : ∑ k ∈ Finset.range (R + 1), Bin(R, p).real {k} * Real.exp (t * (k : ℝ)) =
        ((p : ℝ) * (Real.exp t - 1) + 1) ^ R := by
      rw [hpow]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [ProbabilityTheory.binomial_real_singleton, mul_pow, ← Real.exp_nat_mul]; ring
    have hbase : 0 ≤ (p : ℝ) * (Real.exp t - 1) + 1 := by
      have := sub_nonneg.mpr (unitInterval.le_one p)
      have := mul_nonneg (unitInterval.nonneg p) (Real.exp_pos t).le; linarith
    rw [hid]
    exact (pow_le_pow_left₀ hbase (Real.add_one_le_exp ((p : ℝ) * (Real.exp t - 1))) R).trans_eq
      (by rw [← Real.exp_nat_mul]; congr 1; ring)
  have hmarkov : Real.exp (t * a) * Bin(R, p).real {k : ℕ | P k} ≤
      Real.exp ((p : ℝ) * (R : ℝ) * (Real.exp t - 1)) := by
    rw [binomial_real_eq_sum_range, Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hmgf
    split_ifs with hk
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hP k hk)) measureReal_nonneg
    · rw [mul_zero]; exact mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  exact ((le_div_iff₀' (Real.exp_pos _)).mpr hmarkov).trans_eq (Real.exp_sub _ _).symm

private lemma binomial_upper_chernoff (R : ℕ) (p : unitInterval) {δ : ℝ} (hδ : 0 < δ) :
    Bin(R, p).real {k : ℕ | (1 + δ) * ((p : ℝ) * R) ≤ (k : ℝ)} ≤
      Real.exp (-((p : ℝ) * R) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  have ht : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have h1 := binomial_exp_markov_le R p (Real.log (1 + δ)) ((1 + δ) * ((p : ℝ) * R))
    (fun k ↦ (1 + δ) * ((p : ℝ) * R) ≤ (k : ℝ))
    (fun k hk ↦ mul_le_mul_of_nonneg_left hk ht.le)
  rw [Real.exp_log (by linarith)] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hben := mul_le_mul_of_nonneg_left (bennett_upper_ineq hδ.le)
    (mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg R))
  linarith [show -((p : ℝ) * R) * δ ^ 2 / (2 + 2 * δ / 3) =
    -(((p : ℝ) * R) * (δ ^ 2 / (2 + 2 * δ / 3))) by ring,
    show (p : ℝ) * (R : ℝ) * (1 + δ - 1) - Real.log (1 + δ) * ((1 + δ) * ((p : ℝ) * R)) =
    -(((p : ℝ) * R) * ((1 + δ) * Real.log (1 + δ) - δ)) by ring]

private lemma binomial_lower_chernoff (R : ℕ) (p : unitInterval) {δ : ℝ} (hδ0 : 0 < δ)
    (hδ1 : δ < 1) :
    Bin(R, p).real {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * R)} ≤
      Real.exp (-((p : ℝ) * R) * δ ^ 2 / 2) := by
  have ht : Real.log (1 - δ) < 0 := Real.log_neg (sub_pos.mpr hδ1) (by linarith)
  have h1 := binomial_exp_markov_le R p (Real.log (1 - δ)) ((1 - δ) * ((p : ℝ) * R))
    (fun k ↦ (k : ℝ) ≤ (1 - δ) * ((p : ℝ) * R))
    (fun k hk ↦ mul_le_mul_of_nonpos_left hk ht.le)
  rw [Real.exp_log (sub_pos.mpr hδ1)] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have hben := mul_le_mul_of_nonneg_left (bennett_lower_ineq hδ0.le hδ1)
    (mul_nonneg (unitInterval.nonneg p) (Nat.cast_nonneg R))
  linarith [show -((p : ℝ) * R) * δ ^ 2 / 2 = -(((p : ℝ) * R) * (δ ^ 2 / 2)) by ring,
    show (p : ℝ) * (R : ℝ) * (1 - δ - 1) - Real.log (1 - δ) * ((1 - δ) * ((p : ℝ) * R)) =
    -(((p : ℝ) * R) * ((1 - δ) * Real.log (1 - δ) + δ)) by ring]

/-! ### Error bound for `LoM(d̂, q̂, ε̂)` (`lem:sub:error`) -/

/-- **Subroutine `LoM` error bound (`lem:sub:error`, binomial law form)**:
When `R ≥ 8.32 * ((1 - q̂) / (q̂ * Δ̂))² * log₂(1 / ε̂)` and `0 < Δ̂`, both Type I (`d ≤ d̂ - 1`)
and Type II (`d ≥ d̂`) error probabilities of `LoM(d̂, q̂, ε̂)` under `Bin(R, P̂_+(d, q̂))` are
at most `ε̂`. -/
theorem lomDecide_error_logb_le {f : ℕ → ℝ} {dHat d R : ℕ} {qHat epsHat : ℝ} (hdHat : 1 ≤ dHat)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hΔ_pos : 0 < lomSensitivity f dHat qHat) (hqHat : qHat ∈ Set.Ioo (0 : ℝ) 1)
    (hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1)
    (hR : 8.32 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
      Real.logb 2 (1 / epsHat) ≤ (R : ℝ)) :
    let hp : lomPosProb f d qHat ∈ Set.Icc (0 : ℝ) 1 :=
      lomPosProb_mem_Icc hf_mem d (Ioo_subset_Icc_self hqHat)
    (d ≤ dHat - 1 →
      Bin(R, ⟨lomPosProb f d qHat, hp⟩).real {k : ℕ | ¬lomDecideCount f dHat qHat R k} ≤
        epsHat) ∧
    (dHat ≤ d →
      Bin(R, ⟨lomPosProb f d qHat, hp⟩).real {k : ℕ | lomDecideCount f dHat qHat R k} ≤
        epsHat) := by
  intro hp
  have h1q : 0 < 1 - qHat := sub_pos.mpr hqHat.2
  have hlog_pos : 0 < Real.log (1 / epsHat) := Real.log_pos (one_lt_one_div hepsHat.1 hepsHat.2)
  have hcoeff : 12 ≤ 8.32 / Real.log 2 := by
    rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_lt_d9]
  have hR12 : 12 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
      Real.log (1 / epsHat) ≤ (R : ℝ) := by
    have hpos : 0 ≤ ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
        Real.log (1 / epsHat) :=
      mul_nonneg (sq_nonneg _) hlog_pos.le
    have hmul := mul_le_mul_of_nonneg_right hcoeff hpos
    rw [Real.logb] at hR
    linarith [show 12 * (((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
        Real.log (1 / epsHat)) = 12 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
          Real.log (1 / epsHat) by ring,
      show 8.32 / Real.log 2 * (((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
        Real.log (1 / epsHat)) = 8.32 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
          (Real.log (1 / epsHat) / Real.log 2) by ring]
  have hR_pos : (0 : ℝ) < R := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num)
    (sq_pos_of_pos (div_pos h1q (mul_pos hqHat.1 hΔ_pos)))) hlog_pos) hR12
  set pPlus := lomPosProb f dHat qHat
  set pMinus := lomPrevPosProb f dHat qHat
  have hgap_eq : pPlus - pMinus = qHat / (1 - qHat) * lomSensitivity f dHat qHat :=
    lomPosProb_sub_lomPrevPosProb hdHat hqHat.2.ne
  have hgap_pos : 0 < pPlus - pMinus := by
    rw [hgap_eq]; exact mul_pos (div_pos hqHat.1 h1q) hΔ_pos
  have hpPlus_le1 : pPlus ≤ 1 :=
    (itemInclPosProbNonDef_mem_Icc hf_mem dHat (Ioo_subset_Icc_self hqHat)).2
  have hpMinus_nonneg : 0 ≤ pMinus :=
    (itemExclPosProbDef_mem_Icc hf_mem hdHat (Ioo_subset_Icc_self hqHat)).1
  set τ := (pPlus + pMinus) / 2
  have hτ_pos : 0 < τ := by dsimp [τ]; linarith
  have hexp_le_eps : Real.exp (-(R : ℝ) * (pPlus - pMinus) ^ 2 / 12) ≤ epsHat := by
    have hprod : 12 * Real.log (1 / epsHat) ≤ (R : ℝ) * (pPlus - pMinus) ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right hR12 (sq_nonneg (pPlus - pMinus))
      have hid : 12 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
          Real.log (1 / epsHat) * (pPlus - pMinus) ^ 2 = 12 * Real.log (1 / epsHat) := by
        rw [hgap_eq]; field_simp [hqHat.1.ne', h1q.ne', hΔ_pos.ne']
      linarith
    rw [one_div, Real.log_inv] at hprod
    exact (Real.exp_le_exp.mpr (by linarith)).trans_eq (Real.exp_log hepsHat.1)
  set p := lomPosProb f d qHat
  have hthresh := lomDecideCount_iff_threshold (f := f) hdHat hqHat.2.ne R
  refine ⟨fun hd_le ↦ ?_, fun hd_ge ↦ ?_⟩
  · have hp_le_Pm : p ≤ pMinus := by
      dsimp [p, pMinus]; rw [lomPrevPosProb_eq_lomPosProb_pred hdHat qHat]
      exact lomPosProb_mono hf_mono (Ioo_subset_Icc_self hqHat) hd_le
    rw [show {k : ℕ | ¬lomDecideCount f dHat qHat R k} = {k : ℕ | τ * (R : ℝ) < (k : ℝ)} by
      ext k; simp only [Set.mem_ofPred_eq, hthresh, not_le]; exact lt_div_iff₀ hR_pos]
    rcases hp.1.eq_or_lt with hp0 | hp_pos
    · rw [show (⟨p, hp⟩ : unitInterval) = 0 from Subtype.ext hp0.symm]
      have hcompl : Bin(R, (0 : unitInterval)).real ({0} : Set ℕ)ᶜ = 0 := by
        rw [Set.compl_eq_univ_sdiff, measureReal_sdiff (Set.subset_univ _)
          (measurableSet_singleton 0) (measure_ne_top _ _),
          MeasureTheory.probReal_univ, ProbabilityTheory.binomial_real_zero]; simp
      have hsub : {k : ℕ | τ * (R : ℝ) < (k : ℝ)} ⊆ ({0} : Set ℕ)ᶜ := by
        rintro k hk rfl; simp only [Set.mem_ofPred_eq, Nat.cast_zero] at hk
        linarith [mul_pos hτ_pos hR_pos]
      exact ((measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans hcompl.le).trans hepsHat.1.le
    · set δ := (τ - p) / p
      have hδ_pos : 0 < δ := div_pos (by dsimp [τ]; linarith) hp_pos
      have h1δ : (1 + δ) * (p * (R : ℝ)) = τ * (R : ℝ) := by
        dsimp [δ]; field_simp [hp_pos.ne']; ring
      have hsub : {k : ℕ | τ * (R : ℝ) < (k : ℝ)} ⊆
          {k : ℕ | (1 + δ) * (p * (R : ℝ)) ≤ (k : ℝ)} := fun k hk ↦ by
        simp only [Set.mem_ofPred_eq] at hk ⊢; linarith
      refine (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans ?_
      refine (binomial_upper_chernoff R ⟨p, hp⟩ hδ_pos).trans ?_
      refine (Real.exp_le_exp.mpr ?_).trans hexp_le_eps
      have hd2 : (4 / 3 : ℝ) * p + (2 / 3 : ℝ) * τ ≠ 0 := by positivity
      have hexp_eq : -(p * (R : ℝ)) * δ ^ 2 / (2 + 2 * δ / 3) =
          -((R : ℝ) * (τ - p) ^ 2 / ((4 / 3 : ℝ) * p + (2 / 3 : ℝ) * τ)) := by
        dsimp [δ]
        have hden : 2 + 2 * ((τ - p) / p) / 3 = ((4 / 3 : ℝ) * p + (2 / 3 : ℝ) * τ) / p := by
          field_simp [hp_pos.ne']; ring
        rw [hden]; field_simp [hp_pos.ne', hd2]
      rw [hexp_eq]
      have hnum : (pPlus - pMinus) ^ 2 / 4 ≤ (τ - p) ^ 2 := by
        calc (pPlus - pMinus) ^ 2 / 4 = ((pPlus - pMinus) / 2) ^ 2 := by ring
          _ ≤ (τ - p) ^ 2 := pow_le_pow_left₀ (by positivity) (by dsimp [τ]; linarith) 2
      have hquot : (R : ℝ) * (pPlus - pMinus) ^ 2 / 12 ≤
          (R : ℝ) * (τ - p) ^ 2 / ((4 / 3 : ℝ) * p + (2 / 3 : ℝ) * τ) := by
        rw [show (R : ℝ) * (pPlus - pMinus) ^ 2 / 12 =
            ((R : ℝ) * ((pPlus - pMinus) ^ 2 / 4)) / 3 by ring]
        exact div_le_div₀ (by positivity)
          (mul_le_mul_of_nonneg_left hnum hR_pos.le) (by positivity) (by dsimp [τ]; linarith)
      linarith
  · have hPp_le_p : pPlus ≤ p := lomPosProb_mono hf_mono (Ioo_subset_Icc_self hqHat) hd_ge
    have hp_pos : 0 < p := by linarith
    set δ := (p - τ) / p
    have hδ_pos : 0 < δ := div_pos (by dsimp [τ]; linarith) hp_pos
    have hδ_lt1 : δ < 1 := (div_lt_one hp_pos).mpr (by linarith)
    have h1δ : (1 - δ) * (p * (R : ℝ)) = τ * (R : ℝ) := by
      dsimp [δ]; field_simp [hp_pos.ne']; ring
    rw [show {k : ℕ | lomDecideCount f dHat qHat R k} =
        {k : ℕ | (k : ℝ) ≤ (1 - δ) * (p * (R : ℝ))} by
      ext k; simp only [Set.mem_ofPred_eq, hthresh, h1δ]; exact div_le_iff₀ hR_pos]
    refine (binomial_lower_chernoff R ⟨p, hp⟩ hδ_pos hδ_lt1).trans ?_
    refine (Real.exp_le_exp.mpr ?_).trans hexp_le_eps
    rw [show -(p * (R : ℝ)) * δ ^ 2 / 2 = -((R : ℝ) * (p - τ) ^ 2 / (2 * p)) by
      dsimp [δ]; field_simp [hp_pos.ne']]
    have hnum : (pPlus - pMinus) ^ 2 / 4 ≤ (p - τ) ^ 2 := by
      calc (pPlus - pMinus) ^ 2 / 4 = ((pPlus - pMinus) / 2) ^ 2 := by ring
        _ ≤ (p - τ) ^ 2 := pow_le_pow_left₀ (by positivity) (by dsimp [τ]; linarith) 2
    have hquot : (R : ℝ) * (pPlus - pMinus) ^ 2 / 12 ≤ (R : ℝ) * (p - τ) ^ 2 / (2 * p) := by
      rw [show (R : ℝ) * (pPlus - pMinus) ^ 2 / 12 =
          ((R : ℝ) * ((pPlus - pMinus) ^ 2 / 4)) / 3 by ring]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left hnum hR_pos.le) (by positivity) (by linarith [hp.2])
    linarith

/-- **Subroutine `LoM` error bound on `bernoulliDesignMeasure` (`lem:sub:error`)**:
Under `bernoulliDesignMeasure f hf_mem n d R hdn qHat hq` with `lomTests f dHat qHat epsHat ≤ R`,
both Type I (`d ≤ d̂ - 1`) and Type II (`d ≥ d̂`) error probabilities are at most `ε̂`. -/
theorem bernoulliDesignMeasure_lomDecide_error_le {f : ℕ → ℝ}
    (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) {n d dHat R : ℕ} {qHat epsHat : ℝ} (hdHat : 1 ≤ dHat)
    (hdn : d ≤ n) (hf_mono : Monotone f) (hΔ_pos : 0 < lomSensitivity f dHat qHat)
    (hqHat : qHat ∈ Set.Ioo (0 : ℝ) 1) (hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1)
    (hR : lomTests f dHat qHat epsHat ≤ R) :
    let μ := bernoulliDesignMeasure f hf_mem n d R hdn qHat (Ioo_subset_Icc_self hqHat)
    (d ≤ dHat - 1 → μ.real {ω | ¬lomDecide f dHat qHat R ω.2.2} ≤ epsHat) ∧
    (dHat ≤ d → μ.real {ω | lomDecide f dHat qHat R ω.2.2} ≤ epsHat) := by
  intro μ
  have hR_real : 8.32 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
      Real.logb 2 (1 / epsHat) ≤ (R : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hR)
  have herr := lomDecide_error_logb_le (d := d) hdHat hf_mono hf_mem hΔ_pos hqHat hepsHat hR_real
  have hmap := map_posCount_bernoulliDesignMeasure_eq_binomial (R := R) hf_mem hdn
    (Ioo_subset_Icc_self hqHat)
  let cnt : Finset (Fin n) × Matrix (Fin R) (Fin n) Bool × (Fin R → Bool) → ℕ :=
    fun ω ↦ (Finset.univ.filter fun t : Fin R ↦ ω.2.2 t).card
  have hpre : ∀ S : Set ℕ, μ.real (cnt ⁻¹' S) =
      Bin(R, ⟨lomPosProb f d qHat,
        lomPosProb_mem_Icc hf_mem d (Ioo_subset_Icc_self hqHat)⟩).real S := fun S ↦ by
    rw [← hmap, measureReal_def, measureReal_def,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · have h1 := (hpre {k : ℕ | ¬lomDecideCount f dHat qHat R k}).trans_le (herr.1 hle)
    simpa only [cnt, Set.preimage, Set.mem_ofPred_eq, lomDecide_def] using h1
  · have h2 := (hpre {k : ℕ | lomDecideCount f dHat qHat R k}).trans_le (herr.2 hge)
    simpa only [cnt, Set.preimage, Set.mem_ofPred_eq, lomDecide_def] using h2

/-! ### Adaptive stochastic process for Algorithm 2 (`algo:est`, `lem:estimation:d`) -/

/-- Single adaptive stage of `LoM(d̂, q̂*, ε̂)`: selects `q̂* = optDesignProb f d̂` and
`R = lomTests f d̂ q̂* ε̂` solely from `(f, d̂, ε̂)`, draws an `R × n` Bernoulli(`q̂*`) test matrix
and physical outcomes `Y` for the unknown defective set `D`, and returns
`(decide (lomDecide f d̂ q̂* R Y), R)`. -/
def lomStepPMF (f : ℕ → ℝ) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (D : Finset (Fin n)) (dHat : ℕ) (epsHat : ℝ) : PMF (Bool × ℕ) :=
  let qHat := optDesignProb f dHat
  let hq : qHat ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self (optDesignProb_mem_Ioo f dHat)
  let R := lomTests f dHat qHat epsHat
  (bernoulliMatrixPMF R n qHat hq).bind fun M ↦
    (testOutcomePMF f hf_mem D M).map fun Y ↦
      (by classical exact decide (lomDecide f dHat qHat R Y), R)

/-- Phase 2 (binary search) of Algorithm 2 (`algo:est`): starting from bracket `[dL, dU]` and
accumulated `(stages, tests)`, recursively bisects until `dU - dL < 2`, returning
`(dL, stages, tests)`. -/
def algoEstBinarySearchPMF (f : ℕ → ℝ) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (D : Finset (Fin n)) (epsHat : ℝ) : ℕ → ℕ → ℕ → ℕ → ℕ → PMF (ℕ × ℕ × ℕ)
  | 0, dL, _dU, stages, tests => PMF.pure (dL, stages, tests)
  | fuel + 1, dL, dU, stages, tests =>
    if dU - dL < 2 then PMF.pure (dL, stages, tests)
    else
      let dMid := (dL + dU) / 2
      (lomStepPMF f hf_mem n D dMid epsHat).bind fun res ↦
        if res.1 then
          algoEstBinarySearchPMF f hf_mem n D epsHat fuel dL dMid (stages + 1) (tests + res.2)
        else
          algoEstBinarySearchPMF f hf_mem n D epsHat fuel dMid dU (stages + 1) (tests + res.2)

/-- Phase 1 (exponential doubling) of Algorithm 2 (`algo:est`): starting from `dU = 2`, repeatedly
invokes `LoM(dU, q̂*, ε̂)` and doubles `dU` until `LoM` returns `true` (`d ≤ dU - 1`), then invokes
`algoEstBinarySearchPMF` on `[dU / 2, dU]`. -/
def algoEstDoublingPMF (f : ℕ → ℝ) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (n : ℕ)
    (D : Finset (Fin n)) (epsHat : ℝ) : ℕ → ℕ → ℕ → ℕ → PMF (ℕ × ℕ × ℕ)
  | 0, dU, stages, tests =>
    algoEstBinarySearchPMF f hf_mem n D epsHat (Nat.clog 2 n + 1) (dU / 2) dU stages tests
  | fuel + 1, dU, stages, tests =>
    (lomStepPMF f hf_mem n D dU epsHat).bind fun res ↦
      if res.1 then
        algoEstBinarySearchPMF f hf_mem n D epsHat (Nat.clog 2 n + 1)
          (dU / 2) dU (stages + 1) (tests + res.2)
      else
        algoEstDoublingPMF f hf_mem n D epsHat fuel (2 * dU) (stages + 1) (tests + res.2)

/-- Full `d`-independent adaptive stochastic execution of Algorithm 2 (`algo:est`): draws the
unknown `d`-element defective set `D` uniformly at random, runs `algoEstDoublingPMF` starting at
`dU = 2` with per-stage tolerance `ε̃ / (2 log₂ n + 2)`, returning `(dEst, stagesUsed, testsUsed)`.
-/
def algoEstPMF (f : ℕ → ℝ) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (n d : ℕ) (hdn : d ≤ n)
    (epsTilde : ℝ) : PMF (ℕ × ℕ × ℕ) :=
  (uniformDefectivePMF n d hdn).bind fun D ↦
    algoEstDoublingPMF f hf_mem n D (epsTilde / (2 * Real.logb 2 n + 2))
      (Nat.clog 2 n + 1) 2 0 0

private lemma pmf_bind_toMeasure_real_not_le {α β : Type*} [MeasurableSpace α]
    [DiscreteMeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (p : PMF α) (k : α → PMF β) (a₀ : α) (G : β → Prop) :
    (p.bind k).toMeasure.real {y | ¬G y} ≤
      p.toMeasure.real {x | x ≠ a₀} + (k a₀).toMeasure.real {y | ¬G y} := by
  classical
  have hs : MeasurableSet {y : β | ¬G y} := MeasurableSet.of_discrete
  have hne : MeasurableSet {x : α | x ≠ a₀} := MeasurableSet.of_discrete
  have henn : (p.bind k).toMeasure {y | ¬G y} ≤
      p.toMeasure {x | x ≠ a₀} + (k a₀).toMeasure {y | ¬G y} := by
    rw [PMF.toMeasure_bind_apply p k _ hs]
    have hpt : ∀ a : α, p a * (k a).toMeasure {y | ¬G y} ≤
        (if a ≠ a₀ then p a else 0) + (if a = a₀ then (k a₀).toMeasure {y | ¬G y} else 0) :=
      fun a ↦ by
        by_cases ha : a = a₀
        · subst ha; simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
          exact (mul_le_mul_of_nonneg_right (PMF.coe_le_one p a) zero_le).trans_eq (one_mul _)
        · simp only [ne_eq, ha, not_false_eq_true, ↓reduceIte, add_zero]
          exact (mul_le_mul_of_nonneg_left (prob_le_one (μ := (k a).toMeasure))
            zero_le).trans_eq (mul_one _)
    refine (tsum_le_tsum hpt).trans_eq ?_
    rw [tsum_add, tsum_ite_eq, PMF.toMeasure_apply _ hne]
    congr 1; refine tsum_congr fun a ↦ ?_
    by_cases ha : a = a₀ <;> simp [Set.indicator, ha]
  rw [measureReal_def, measureReal_def, measureReal_def,
    ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) henn

private lemma pmf_bind_toMeasure_real_le_of_forall {α β : Type*}
    [MeasurableSpace β] [DiscreteMeasurableSpace β]
    (p : PMF α) (k : α → PMF β) {s : Set β} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ a ∈ p.support, (k a).toMeasure.real s ≤ c) :
    (p.bind k).toMeasure.real s ≤ c := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  have henn : (p.bind k).toMeasure s ≤ ENNReal.ofReal c := by
    rw [PMF.toMeasure_bind_apply p k s hs]
    have hpt : ∀ a : α, p a * (k a).toMeasure s ≤ p a * ENNReal.ofReal c := fun a ↦ by
      by_cases ha : a ∈ p.support
      · refine mul_le_mul_of_nonneg_left ?_ zero_le
        have hle := h a ha
        rw [measureReal_def] at hle
        exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.trans_le
          (ENNReal.ofReal_le_ofReal hle)
      · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]
    exact (tsum_le_tsum hpt).trans_eq (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  rw [measureReal_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top henn).trans_eq (ENNReal.toReal_ofReal hc)

private lemma lomStepPMF_error_le {f : ℕ → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {n d dHat : ℕ} {D : Finset (Fin n)} (hD : D.card = d) (hdHat : 1 ≤ dHat)
    (hf_mono : Monotone f) (hf_lt : f 0 < f dHat) {epsHat : ℝ}
      (hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1) :
    let R := lomTests f dHat (optDesignProb f dHat) epsHat
    (lomStepPMF f hf_mem n D dHat epsHat).toMeasure.real
      {res : Bool × ℕ | res ≠ (decide (d ≤ dHat - 1), R)} ≤ epsHat := by
  classical
  intro R
  set qHat := optDesignProb f dHat
  have hqHat : qHat ∈ Set.Ioo (0 : ℝ) 1 := optDesignProb_mem_Ioo f dHat
  have hq : qHat ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hqHat
  have hΔ : 0 < lomSensitivity f dHat qHat := itemInclSensitivity_pos hdHat hf_mono hf_lt hqHat
  have herr := lomDecide_error_logb_le (d := d) (R := R) hdHat hf_mono hf_mem hΔ hqHat hepsHat
    (Nat.le_ceil _)
  let g : ℕ → Bool × ℕ := fun k ↦ (decide (lomDecideCount f dHat qHat R k), R)
  have hpmf : lomStepPMF f hf_mem n D dHat epsHat =
      ((bernoulliMatrixPMF R n qHat hq).bind fun M ↦
        (testOutcomePMF f hf_mem D M).map fun Y ↦
          (Finset.univ.filter fun t : Fin R ↦ Y t).card).map g := by
    rw [lomStepPMF, PMF.map_bind]
    congr 1; funext M; rw [PMF.map_comp]; rfl
  rw [hpmf, ← PMF.toMeasure_map g _ Measurable.of_discrete,
    toMeasure_bernoulliOutcomeCount_eq_binomial hf_mem hD hq,
    measureReal_def, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
    ← measureReal_def]
  by_cases hle : d ≤ dHat - 1
  · have hpre : g ⁻¹' {res : Bool × ℕ | res ≠ (decide (d ≤ dHat - 1), R)} =
        {k : ℕ | ¬lomDecideCount f dHat qHat R k} := by
      ext k; simp [g, hle]
    rw [hpre]; exact herr.1 hle
  · have hpre : g ⁻¹' {res : Bool × ℕ | res ≠ (decide (d ≤ dHat - 1), R)} =
        {k : ℕ | lomDecideCount f dHat qHat R k} := by
      ext k; simp [g, hle]
    rw [hpre]; exact herr.2 (by omega)

private lemma exists_two_pow_le_lt {d : ℕ} (hd : 1 ≤ d) :
    ∃ m : ℕ, 2 ^ m ≤ d ∧ d < 2 ^ (m + 1) := by
  induction d with
  | zero => omega
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · exact ⟨0, by norm_num, by norm_num⟩
    · obtain ⟨m, hm1, hm2⟩ := ih (by omega)
      by_cases hlt : k + 1 < 2 ^ (m + 1)
      · exact ⟨m, by omega, hlt⟩
      · have hp : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := pow_succ 2 (m + 1)
        exact ⟨m + 1, by omega, by omega⟩

private lemma algoEstBinarySearchPMF_error_le {f : ℕ → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {n d : ℕ} {D : Finset (Fin n)} (hD : D.card = d) (hf_mono : Monotone f) (hf02 : f 0 < f 2)
    {epsHat : ℝ} (hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1) {Rmax : ℕ}
    (hRmax : ∀ dHat, 2 ≤ dHat → dHat ≤ 2 * d →
      lomTests f dHat (optDesignProb f dHat) epsHat ≤ Rmax) :
    ∀ rem fuel dL dU stages tests, rem + 1 ≤ fuel → dU - dL = 2 ^ rem → 1 ≤ dL →
      dL ≤ d → d < dU → dU ≤ 2 * d →
      (algoEstBinarySearchPMF f hf_mem n D epsHat fuel dL dU stages tests).toMeasure.real
        {r : ℕ × ℕ × ℕ | ¬(r.1 = d ∧ r.2.1 = stages + rem ∧ r.2.2 ≤ tests + rem * Rmax)} ≤
        (rem : ℝ) * epsHat
  | _, 0, _, _, _, _, hfuel, _, _, _, _, _ => by omega
  | 0, fuel + 1, dL, dU, stages, tests, _, hdiff, _, hdL, hdU, _ => by
    have hlt : dU - dL < 2 := by rw [hdiff]; norm_num
    have hEq : dL = d := by omega
    simp only [algoEstBinarySearchPMF, hlt, ↓reduceIte, PMF.toMeasure_pure, Nat.cast_zero, zero_mul]
    rw [measureReal_def, Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [Set.indicator, hEq]
  | rem + 1, fuel + 1, dL, dU, stages, tests, hfuel, hdiff, hdL1, hdL, hdU, hdU2 => by
    have hpow2 : 2 ^ (rem + 1) = 2 * 2 ^ rem := by rw [pow_succ]; ring
    have hge2 : ¬(dU - dL < 2) := by have : 1 ≤ 2 ^ rem := Nat.one_le_two_pow; omega
    set dMid := (dL + dU) / 2
    have hdMid_parts : dMid - dL = 2 ^ rem ∧ dU - dMid = 2 ^ rem := by dsimp [dMid]; omega
    have hdMid2 : 2 ≤ dMid := by dsimp [dMid]; omega
    have hdMid_ub : dMid ≤ 2 * d := by dsimp [dMid]; omega
    have hstep_def : algoEstBinarySearchPMF f hf_mem n D epsHat (fuel + 1) dL dU stages tests =
        (lomStepPMF f hf_mem n D dMid epsHat).bind fun res ↦
          if res.1 then
            algoEstBinarySearchPMF f hf_mem n D epsHat fuel dL dMid (stages + 1) (tests + res.2)
          else
            algoEstBinarySearchPMF f hf_mem n D epsHat fuel dMid dU (stages + 1) (tests +
              res.2) := by
      rw [algoEstBinarySearchPMF]; simp only [hge2, ↓reduceIte, dMid]
    rw [hstep_def]
    set R := lomTests f dMid (optDesignProb f dMid) epsHat
    have hR_le : R ≤ Rmax := hRmax dMid hdMid2 hdMid_ub
    set bIdeal := decide (d ≤ dMid - 1)
    refine (pmf_bind_toMeasure_real_not_le _ _ (bIdeal, R) _).trans ?_
    have herr1 : (lomStepPMF f hf_mem n D dMid epsHat).toMeasure.real
        {x : Bool × ℕ | x ≠ (bIdeal, R)} ≤ epsHat :=
      lomStepPMF_error_le hf_mem hD (by omega) hf_mono (lt_of_lt_of_le hf02 (hf_mono hdMid2))
        hepsHat
    have herr2 : (if bIdeal then
          algoEstBinarySearchPMF f hf_mem n D epsHat fuel dL dMid (stages + 1) (tests + R)
        else
          algoEstBinarySearchPMF f hf_mem n D epsHat fuel dMid dU
            (stages + 1) (tests + R)).toMeasure.real
        {r : ℕ × ℕ × ℕ |
          ¬(r.1 = d ∧ r.2.1 = stages + (rem + 1) ∧ r.2.2 ≤ tests + (rem + 1) * Rmax)} ≤
        (rem : ℝ) * epsHat := by
      have hsub : {r : ℕ × ℕ × ℕ |
          ¬(r.1 = d ∧ r.2.1 = stages + (rem + 1) ∧ r.2.2 ≤ tests + (rem + 1) * Rmax)} ⊆
          {r : ℕ × ℕ × ℕ |
            ¬(r.1 = d ∧ r.2.1 = (stages + 1) + rem ∧ r.2.2 ≤ (tests + R) + rem * Rmax)} := by
        intro r hr hgood; apply hr
        refine ⟨hgood.1, by omega, ?_⟩
        have : tests + R + rem * Rmax ≤ tests + (rem + 1) * Rmax := by
          rw [add_mul, one_mul]; omega
        omega
      by_cases hle : d ≤ dMid - 1
      · have hb : bIdeal = true := by simp [bIdeal, hle]
        simp only [hb, ↓reduceIte]
        exact (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans
          (algoEstBinarySearchPMF_error_le hf_mem hD hf_mono hf02 hepsHat hRmax rem fuel dL dMid
            (stages + 1) (tests + R) (by omega) hdMid_parts.1 hdL1 hdL (by omega) hdMid_ub)
      · have hb : bIdeal = false := by simp [bIdeal, hle]
        simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans
          (algoEstBinarySearchPMF_error_le hf_mem hD hf_mono hf02 hepsHat hRmax rem fuel dMid dU
            (stages + 1) (tests + R) (by omega) hdMid_parts.2 (by omega) (by omega) hdU hdU2)
    push_cast; linarith

private lemma algoEstDoublingPMF_error_le {f : ℕ → ℝ} (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    {n d m : ℕ} {D : Finset (Fin n)} (hD : D.card = d) (hm_fuel : m + 1 ≤ Nat.clog 2 n + 1)
    (hm1 : 2 ^ m ≤ d) (hm2 : d < 2 ^ (m + 1)) (hf_mono : Monotone f) (hf02 : f 0 < f 2)
    {epsHat : ℝ} (hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1) {Rmax : ℕ}
    (hRmax : ∀ dHat, 2 ≤ dHat → dHat ≤ 2 * d →
      lomTests f dHat (optDesignProb f dHat) epsHat ≤ Rmax) :
    ∀ rem fuel k stages tests, rem + 1 ≤ fuel → m - k = rem → k ≤ m →
      (algoEstDoublingPMF f hf_mem n D epsHat fuel (2 ^ (k + 1)) stages tests).toMeasure.real
        {r : ℕ × ℕ × ℕ |
          ¬(r.1 = d ∧ r.2.1 = stages + rem + 1 + m ∧ r.2.2 ≤ tests + (rem + 1 + m) * Rmax)} ≤
        ((rem + 1 + m : ℕ) : ℝ) * epsHat
  | _, 0, _, _, _, hfuel, _, _ => by omega
  | 0, fuel + 1, k, stages, tests, _, hrem, hkm => by
    obtain rfl : k = m := by omega
    have hU2 : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hU_ub : 2 ^ (k + 1) ≤ 2 * d := by rw [pow_succ]; omega
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [pow_succ]; omega
    have hdiff : 2 ^ (k + 1) - 2 ^ k = 2 ^ k := by rw [pow_succ]; omega
    set R := lomTests f (2 ^ (k + 1)) (optDesignProb f (2 ^ (k + 1))) epsHat
    have hR_le : R ≤ Rmax := hRmax _ hU2 hU_ub
    have hb : decide (d ≤ 2 ^ (k + 1) - 1) = true := by simp; omega
    rw [algoEstDoublingPMF]
    refine (pmf_bind_toMeasure_real_not_le _ _ (true, R) _).trans ?_
    have herr1 : (lomStepPMF f hf_mem n D (2 ^ (k + 1)) epsHat).toMeasure.real
        {x : Bool × ℕ | x ≠ (true, R)} ≤ epsHat := by
      rw [← hb]
      exact lomStepPMF_error_le hf_mem hD (by omega) hf_mono (lt_of_lt_of_le hf02 (hf_mono hU2))
        hepsHat
    simp only [↓reduceIte, hdiv]
    have hsub : {r : ℕ × ℕ × ℕ |
        ¬(r.1 = d ∧ r.2.1 = stages + 0 + 1 + k ∧ r.2.2 ≤ tests + (0 + 1 + k) * Rmax)} ⊆
        {r : ℕ × ℕ × ℕ |
          ¬(r.1 = d ∧ r.2.1 = (stages + 1) + k ∧ r.2.2 ≤ (tests + R) + k * Rmax)} := by
      intro r hr hgood; apply hr
      refine ⟨hgood.1, by omega, ?_⟩
      have : tests + R + k * Rmax ≤ tests + (0 + 1 + k) * Rmax := by
        rw [zero_add, add_mul, one_mul]; omega
      omega
    have herr2 := (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans
      (algoEstBinarySearchPMF_error_le hf_mem hD hf_mono hf02 hepsHat hRmax k (Nat.clog 2 n + 1)
        (2 ^ k) (2 ^ (k + 1)) (stages + 1) (tests + R) hm_fuel hdiff Nat.one_le_two_pow hm1 hm2
        hU_ub)
    push_cast at herr2 ⊢; linarith
  | rem + 1, fuel + 1, k, stages, tests, hfuel, hrem, hkm => by
    have hU2 : 2 ≤ 2 ^ (k + 1) := by
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ]; omega
    have hU_le_m : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hU_ub : 2 ^ (k + 1) ≤ 2 * d := by omega
    have htwo : 2 * 2 ^ (k + 1) = 2 ^ (k + 1 + 1) := by rw [pow_succ]; ring
    set R := lomTests f (2 ^ (k + 1)) (optDesignProb f (2 ^ (k + 1))) epsHat
    have hR_le : R ≤ Rmax := hRmax _ hU2 hU_ub
    have hb : decide (d ≤ 2 ^ (k + 1) - 1) = false := by simp; omega
    rw [algoEstDoublingPMF]
    refine (pmf_bind_toMeasure_real_not_le _ _ (false, R) _).trans ?_
    have herr1 : (lomStepPMF f hf_mem n D (2 ^ (k + 1)) epsHat).toMeasure.real
        {x : Bool × ℕ | x ≠ (false, R)} ≤ epsHat := by
      rw [← hb]
      exact lomStepPMF_error_le hf_mem hD (by omega) hf_mono (lt_of_lt_of_le hf02 (hf_mono hU2))
        hepsHat
    simp only [Bool.false_eq_true, ↓reduceIte, htwo]
    have hsub : {r : ℕ × ℕ × ℕ |
        ¬(r.1 = d ∧ r.2.1 = stages + (rem + 1) + 1 + m ∧
          r.2.2 ≤ tests + (rem + 1 + 1 + m) * Rmax)} ⊆
        {r : ℕ × ℕ × ℕ |
          ¬(r.1 = d ∧ r.2.1 = (stages + 1) + rem + 1 + m ∧
            r.2.2 ≤ (tests + R) + (rem + 1 + m) * Rmax)} := by
      intro r hr hgood; apply hr
      refine ⟨hgood.1, by omega, ?_⟩
      have : tests + R + (rem + 1 + m) * Rmax ≤ tests + (rem + 1 + 1 + m) * Rmax := by
        have h1 : (rem + 1 + 1 + m) * Rmax = Rmax + (rem + 1 + m) * Rmax := by ring
        omega
      omega
    have herr2 := (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans
      (algoEstDoublingPMF_error_le hf_mem hD hm_fuel hm1 hm2 hf_mono hf02 hepsHat hRmax
        rem fuel (k + 1) (stages + 1) (tests + R) (by omega) (by omega) (by omega))
    push_cast at herr2 ⊢; linarith

private lemma lomTests_optDesignProb_le {f : ℕ → ℝ} {dHat : ℕ} {epsHat : ℝ} (hdHat : 1 ≤ dHat)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) (hf_lt : f 0 < f dHat)
    (hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1) :
    (lomTests f dHat (optDesignProb f dHat) epsHat : ℝ) ≤
      8.32 * (376017 * sensitivityParam f dHat * dHat) ^ 2 * Real.logb 2 (1 / epsHat) + 1 := by
  set qHat := optDesignProb f dHat
  have hqHat : qHat ∈ Set.Ioo (0 : ℝ) 1 := optDesignProb_mem_Ioo f dHat
  have h1q : 0 < 1 - qHat := sub_pos.mpr hqHat.2
  have hΔ : 0 < lomSensitivity f dHat qHat := itemInclSensitivity_pos hdHat hf_mono hf_lt hqHat
  have hlog_pos : 0 < Real.logb 2 (1 / epsHat) :=
    Real.logb_pos (by norm_num) (one_lt_one_div hepsHat.1 hepsHat.2)
  have hceil : (lomTests f dHat qHat epsHat : ℝ) ≤
      8.32 * ((1 - qHat) / (qHat * lomSensitivity f dHat qHat)) ^ 2 *
        Real.logb 2 (1 / epsHat) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) hlog_pos.le)).le
  have h12 : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨qStar, hqStar_mem, hqStar_ub⟩ :=
    exists_reqTestsUpper_le_sensitivityParam hdHat le_rfl hf_mono hf_mem hf_lt h12
  have hopt_ub := (reqTestsUpper_optDesignProb_le hdHat le_rfl hf_mono hf_mem hf_lt h12
    hqStar_mem).trans hqStar_ub
  rw [reqTestsUpper_eq 1 (1 / 2) hdHat hf_mono hf_mem hf_lt hqHat] at hopt_ub
  simp only [Nat.cast_one] at hopt_ub
  have hopt_cancel := le_of_mul_le_mul_right hopt_ub (Real.logb_pos (by norm_num) (by norm_num))
  have hratio_le : (1 - qHat) / (qHat * lomSensitivity f dHat qHat ^ 2) ≤
      376017 * sensitivityParam f dHat * dHat := by
    have hpos : 0 ≤ (1 - qHat) / (qHat * itemInclSensitivity f dHat qHat ^ 2) :=
      div_nonneg h1q.le (mul_nonneg hqHat.1.le (sq_nonneg _))
    have hrew : (2704 / 75 : ℝ) * (1 - qHat) / (qHat * itemInclSensitivity f dHat qHat ^ 2) =
        (2704 / 75 : ℝ) * ((1 - qHat) / (qHat * itemInclSensitivity f dHat qHat ^ 2)) := by ring
    rw [lomSensitivity_def]; nlinarith
  have hΔ_le1 : lomSensitivity f dHat qHat ≤ 1 :=
    ((le_max_left _ _).trans (max_sensitivity_le_minTestSensitivity hdHat hf_mono hf_mem hf_lt
      hqHat)).trans (minTestSensitivity_le_one hdHat hf_mono hf_mem hqHat)
  have hratio_sq_le : (1 - qHat) / (qHat * lomSensitivity f dHat qHat) ≤
      376017 * sensitivityParam f dHat * dHat := by
    refine le_trans ?_ hratio_le
    rw [div_le_div_iff₀ (mul_pos hqHat.1 hΔ) (mul_pos hqHat.1 (sq_pos_of_pos hΔ))]
    have hmul : lomSensitivity f dHat qHat ^ 2 ≤ lomSensitivity f dHat qHat := by nlinarith
    nlinarith [mul_pos h1q hqHat.1]
  have hsq := pow_le_pow_left₀ (div_nonneg h1q.le (mul_nonneg hqHat.1.le hΔ.le)) hratio_sq_le 2
  nlinarith

/-- **Algorithm 2 correctness and complexity (`lem:estimation:d`, `estimation_d.tex:197-237`)**:
For `1 ≤ d < n`, monotone `[0, 1]`-valued `f` with `f 0 < f 2`, and `ε̃ ∈ (0, 1)`, the
`d`-independent adaptive stochastic process `algoEstPMF` outputs the exact defective count `d`
with probability at least `1 - ε̃`, using at most `2 log₂(2d)` adaptive stages and at most
`67 * 376017² * (H(f, 2) * d)² * log₂(2d) * (log₂((2 log₂ n + 2) / ε̃) + 1)` tests. -/
theorem estimateDefectiveCount_correct {f : ℕ → ℝ} {n d : ℕ} {epsTilde : ℝ} (hd : 1 ≤ d)
    (hdn : d < n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hf02 : f 0 < f 2) (hepsTilde : epsTilde ∈ Set.Ioo (0 : ℝ) 1) :
    let μ := (algoEstPMF f hf_mem n d hdn.le epsTilde).toMeasure
    μ.real {r : ℕ × ℕ × ℕ |
      ¬(r.1 = d ∧
        (r.2.1 : ℝ) ≤ 2 * Real.logb 2 (2 * (d : ℝ)) ∧
        (r.2.2 : ℝ) ≤ 67 * (376017 : ℝ) ^ 2 * (sensitivityParam f 2 * (d : ℝ)) ^ 2 *
          Real.logb 2 (2 * (d : ℝ)) *
          (Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 2) / epsTilde) + 1))} ≤ epsTilde := by
  intro μ
  obtain ⟨m, hm1, hm2⟩ := exists_two_pow_le_lt hd
  have hn2 : 2 ≤ n := by omega
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (Nat.ofNat_le_cast.mpr hn2)
  have hden_pos : 0 < 2 * Real.logb 2 (n : ℝ) + 2 := by linarith
  set epsHat := epsTilde / (2 * Real.logb 2 (n : ℝ) + 2)
  have hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hepsTilde.1 hden_pos, (div_lt_one hden_pos).mpr (by linarith [hepsTilde.2])⟩
  have hm_lt_clog : m < Nat.clog 2 n := by
    have hpow : 2 ^ m < 2 ^ Nat.clog 2 n :=
      (hm1.trans_lt hdn).trans_le (Nat.le_pow_clog (by norm_num : 1 < 2) n)
    exact (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  have hm_fuel : m + 1 ≤ Nat.clog 2 n + 1 := by omega
  have hm_le_logn : (m : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hpow : (2 : ℝ) ^ m ≤ (n : ℝ) := by exact_mod_cast hm1.trans hdn.le
    calc (m : ℝ) = Real.logb 2 ((2 : ℝ) ^ m) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ ≤ Real.logb 2 (n : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  have hm1_le_log2d : ((m + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (d : ℝ)) := by
    have hpow : (2 : ℝ) ^ (m + 1) ≤ 2 * (d : ℝ) := by
      have : 2 ^ (m + 1) ≤ 2 * d := by rw [pow_succ]; omega
      exact_mod_cast this
    calc ((m + 1 : ℕ) : ℝ) = Real.logb 2 ((2 : ℝ) ^ (m + 1)) := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
      _ ≤ Real.logb 2 (2 * (d : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (by positivity) hpow
  have hstages_le : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (2 * (d : ℝ)) := by
    push_cast at hm1_le_log2d ⊢; linarith
  have hstages_le_den : ((2 * m + 1 : ℕ) : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) + 2 := by
    push_cast; linarith
  set L := Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 2) / epsTilde)
  have hL_eq : Real.logb 2 (1 / epsHat) = L := by dsimp [epsHat, L]; rw [one_div_div]
  have hL_pos : 0 < L := Real.logb_pos (by norm_num)
    ((one_lt_div hepsTilde.1).mpr (by linarith [hepsTilde.2]))
  have hH2_ge1 : 1 ≤ sensitivityParam f 2 := by
    have hgap_pos : 0 < f 2 - f 0 := sub_pos.mpr hf02
    have hgap_le1 : f 2 - f 0 ≤ 1 := by linarith [(hf_mem 2).2, (hf_mem 0).1]
    have h1 : 1 ≤ 1 / (f 2 - f 0) ^ 2 :=
      (one_le_div (sq_pos_of_pos hgap_pos)).mpr (by nlinarith)
    exact h1.trans (inv_sq_gap_le_sensitivityParam (by norm_num : 1 ≤ 2) hf_mono hf02)
  have hH2d_ge1 : 1 ≤ (sensitivityParam f 2 * (d : ℝ)) ^ 2 := by
    have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
    have hprod : 1 ≤ sensitivityParam f 2 * (d : ℝ) := by nlinarith
    nlinarith
  set B : ℝ := 8.32 * (376017 * sensitivityParam f 2 * (2 * (d : ℝ))) ^ 2 * L + 1
  set Rmax : ℕ := Nat.floor B
  have hB_nonneg : 0 ≤ B := by positivity
  have hRmax_le_B : (Rmax : ℝ) ≤ B := Nat.floor_le hB_nonneg
  have hRmax : ∀ dHat, 2 ≤ dHat → dHat ≤ 2 * d →
      lomTests f dHat (optDesignProb f dHat) epsHat ≤ Rmax := fun dHat hdHat2 hdHat_ub ↦ by
    refine Nat.le_floor ?_
    have hf0dHat : f 0 < f dHat := lt_of_lt_of_le hf02 (hf_mono hdHat2)
    have hH_le : sensitivityParam f dHat ≤ sensitivityParam f 2 :=
      sensitivityParam_le_of_le (by norm_num : 1 ≤ 2) hdHat2 hf_mono hf02
    have hH_pos : 0 < sensitivityParam f dHat := sensitivityParam_pos (by omega) hf_mono hf0dHat
    have hle := lomTests_optDesignProb_le (by omega : 1 ≤ dHat) hf_mono hf_mem hf0dHat hepsHat
    rw [hL_eq] at hle
    have hd_le : (dHat : ℝ) ≤ 2 * (d : ℝ) := by exact_mod_cast hdHat_ub
    have hprod : 376017 * sensitivityParam f dHat * (dHat : ℝ) ≤
        376017 * sensitivityParam f 2 * (2 * (d : ℝ)) := by nlinarith
    have hsq := pow_le_pow_left₀
      (mul_nonneg (mul_nonneg (by norm_num) hH_pos.le) (Nat.cast_nonneg _)) hprod 2
    exact hle.trans (by dsimp [B]; nlinarith)
  have htests_bound : ((2 * m + 1 : ℕ) : ℝ) * (Rmax : ℝ) ≤
      67 * (376017 : ℝ) ^ 2 * (sensitivityParam f 2 * (d : ℝ)) ^ 2 *
        Real.logb 2 (2 * (d : ℝ)) * (L + 1) := by
    have hB_le : B ≤ (67 / 2) * (376017 : ℝ) ^ 2 *
        (sensitivityParam f 2 * (d : ℝ)) ^ 2 * (L + 1) := by
      dsimp [B]
      have hsq_eq : (376017 * sensitivityParam f 2 * (2 * (d : ℝ))) ^ 2 =
          4 * (376017 : ℝ) ^ 2 * (sensitivityParam f 2 * (d : ℝ)) ^ 2 := by ring
      rw [hsq_eq]
      nlinarith
    have hlog2d_pos : 0 ≤ Real.logb 2 (2 * (d : ℝ)) := by
      have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      linarith
    calc ((2 * m + 1 : ℕ) : ℝ) * (Rmax : ℝ)
        ≤ (2 * Real.logb 2 (2 * (d : ℝ))) * B :=
          mul_le_mul hstages_le hRmax_le_B (Nat.cast_nonneg _) (by positivity)
      _ ≤ (2 * Real.logb 2 (2 * (d : ℝ))) *
            ((67 / 2) * (376017 : ℝ) ^ 2 * (sensitivityParam f 2 * (d : ℝ)) ^ 2 * (L + 1)) :=
          mul_le_mul_of_nonneg_left hB_le (by positivity)
      _ = 67 * (376017 : ℝ) ^ 2 * (sensitivityParam f 2 * (d : ℝ)) ^ 2 *
            Real.logb 2 (2 * (d : ℝ)) * (L + 1) := by ring
  dsimp only [μ, algoEstPMF]
  refine pmf_bind_toMeasure_real_le_of_forall _ _ hepsTilde.1.le fun D hD_supp ↦ ?_
  rw [support_uniformDefectivePMF, Finset.mem_coe, Finset.mem_powersetCard] at hD_supp
  have hD : D.card = d := hD_supp.2
  have hdoub := algoEstDoublingPMF_error_le hf_mem hD hm_fuel hm1 hm2 hf_mono hf02 hepsHat hRmax
    m (Nat.clog 2 n + 1) 0 0 0 hm_fuel (Nat.sub_zero m) (Nat.zero_le m)
  simp only [pow_one, zero_add] at hdoub
  have hsub : {r : ℕ × ℕ × ℕ |
      ¬(r.1 = d ∧
        (r.2.1 : ℝ) ≤ 2 * Real.logb 2 (2 * (d : ℝ)) ∧
        (r.2.2 : ℝ) ≤ 67 * (376017 : ℝ) ^ 2 * (sensitivityParam f 2 * (d : ℝ)) ^ 2 *
          Real.logb 2 (2 * (d : ℝ)) * (L + 1))} ⊆
      {r : ℕ × ℕ × ℕ |
        ¬(r.1 = d ∧ r.2.1 = m + 1 + m ∧ r.2.2 ≤ (m + 1 + m) * Rmax)} := by
    intro r hr hgood; apply hr
    refine ⟨hgood.1, ?_, ?_⟩
    · rw [hgood.2.1, show m + 1 + m = 2 * m + 1 by omega]; exact hstages_le
    · have hr2 : (r.2.2 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) * (Rmax : ℝ) := by
        have hle : r.2.2 ≤ (2 * m + 1) * Rmax := by
          simpa only [show m + 1 + m = 2 * m + 1 by omega] using hgood.2.2
        exact_mod_cast hle
      exact hr2.trans htests_bound
  refine (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans (hdoub.trans ?_)
  have hEq : m + 1 + m = 2 * m + 1 := by omega
  rw [hEq]
  calc ((2 * m + 1 : ℕ) : ℝ) * epsHat
      ≤ (2 * Real.logb 2 (n : ℝ) + 2) * epsHat :=
        mul_le_mul_of_nonneg_right hstages_le_den hepsHat.1.le
    _ = epsTilde := mul_div_cancel₀ _ hden_pos.ne'

/-- Corollary of `estimateDefectiveCount_correct` recovering the paper's
`O((H(f, d) * d)² log(2d) log((log n) / ε̃))` sample complexity when `H(f, 2) ≤ C₀ * H(f, d)`. -/
theorem estimateDefectiveCount_correct_of_H2_le {f : ℕ → ℝ} {n d : ℕ} {epsTilde C₀ : ℝ}
    (hd : 1 ≤ d) (hdn : d < n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1)
    (hf02 : f 0 < f 2) (hepsTilde : epsTilde ∈ Set.Ioo (0 : ℝ) 1)
    (hH2_le : sensitivityParam f 2 ≤ C₀ * sensitivityParam f d) :
    let μ := (algoEstPMF f hf_mem n d hdn.le epsTilde).toMeasure
    μ.real {r : ℕ × ℕ × ℕ |
      ¬(r.1 = d ∧
        (r.2.1 : ℝ) ≤ 2 * Real.logb 2 (2 * (d : ℝ)) ∧
        (r.2.2 : ℝ) ≤ 67 * (376017 : ℝ) ^ 2 * C₀ ^ 2 * (sensitivityParam f d * (d : ℝ)) ^ 2 *
          Real.logb 2 (2 * (d : ℝ)) *
          (Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 2) / epsTilde) + 1))} ≤ epsTilde := by
  intro μ
  have hbase := estimateDefectiveCount_correct hd hdn hf_mono hf_mem hf02 hepsTilde
  have hH2_pos : 0 < sensitivityParam f 2 := sensitivityParam_pos (by norm_num) hf_mono hf02
  have hsq : (sensitivityParam f 2 * (d : ℝ)) ^ 2 ≤
      C₀ ^ 2 * (sensitivityParam f d * (d : ℝ)) ^ 2 := by
    have hprod : sensitivityParam f 2 * (d : ℝ) ≤ C₀ * (sensitivityParam f d * (d : ℝ)) := by
      have := mul_le_mul_of_nonneg_right hH2_le (Nat.cast_nonneg d)
      linarith
    have hp := pow_le_pow_left₀ (mul_nonneg hH2_pos.le (Nat.cast_nonneg d)) hprod 2
    linarith [show (C₀ * (sensitivityParam f d * (d : ℝ))) ^ 2 =
      C₀ ^ 2 * (sensitivityParam f d * (d : ℝ)) ^ 2 by ring]
  have hn2 : 2 ≤ n := by omega
  have hlogn_ge1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (Nat.ofNat_le_cast.mpr hn2)
  have hL_pos : 0 < Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 2) / epsTilde) :=
    Real.logb_pos (by norm_num) ((one_lt_div hepsTilde.1).mpr (by linarith [hepsTilde.2]))
  have hlog2d_pos : 0 ≤ Real.logb 2 (2 * (d : ℝ)) :=
    Real.logb_nonneg (by norm_num) (by have : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd; linarith)
  have hsub : {r : ℕ × ℕ × ℕ |
      ¬(r.1 = d ∧
        (r.2.1 : ℝ) ≤ 2 * Real.logb 2 (2 * (d : ℝ)) ∧
        (r.2.2 : ℝ) ≤ 67 * (376017 : ℝ) ^ 2 * C₀ ^ 2 * (sensitivityParam f d * (d : ℝ)) ^ 2 *
          Real.logb 2 (2 * (d : ℝ)) *
          (Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 2) / epsTilde) + 1))} ⊆
      {r : ℕ × ℕ × ℕ |
        ¬(r.1 = d ∧
          (r.2.1 : ℝ) ≤ 2 * Real.logb 2 (2 * (d : ℝ)) ∧
          (r.2.2 : ℝ) ≤ 67 * (376017 : ℝ) ^ 2 * (sensitivityParam f 2 * (d : ℝ)) ^ 2 *
            Real.logb 2 (2 * (d : ℝ)) *
            (Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 2) / epsTilde) + 1))} := by
    intro r hr hgood; apply hr
    refine ⟨hgood.1, hgood.2.1, hgood.2.2.trans ?_⟩
    have hfac : 0 ≤ 67 * (376017 : ℝ) ^ 2 * Real.logb 2 (2 * (d : ℝ)) *
        (Real.logb 2 ((2 * Real.logb 2 (n : ℝ) + 2) / epsTilde) + 1) := by positivity
    have hmul := mul_le_mul_of_nonneg_right hsq hfac
    linarith
  exact (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans hbase

/-! ### Compiling counterexamples for genuine gaps in `estimation_d.tex` -/

/-- **Flat-prefix obstruction (`algo:est`, `estimation_d.tex:200-217`)**:
For `f = thresholdTestFn 2`, `f` is monotone `[0, 1]`-valued with `f 0 < f 3`, yet
`lomSensitivity f 2 qHat = 0` for every `qHat`, so `eq:def:lomrs` divides by zero at the initial
doubling stage `d̂ = 2`. -/
theorem errata_counterexample_algo_est_flat_prefix :
    Monotone (thresholdTestFn 2) ∧
    (∀ x, thresholdTestFn 2 x ∈ Set.Icc (0 : ℝ) 1) ∧
    thresholdTestFn 2 0 < thresholdTestFn 2 3 ∧
    (∀ qHat : ℝ, lomSensitivity (thresholdTestFn 2) 2 qHat = 0) ∧
    (∀ qHat epsHat : ℝ, lomTests (thresholdTestFn 2) 2 qHat epsHat = 0) := by
  have h0 : ∀ qHat : ℝ, lomSensitivity (thresholdTestFn 2) 2 qHat = 0 := fun qHat ↦ by
    rw [lomSensitivity_def, itemInclSensitivity_eq_sum _ (by norm_num) qHat]
    simp [Finset.sum_range_succ, thresholdTestFn_apply]
  refine ⟨monotone_thresholdTestFn 2, thresholdTestFn_mem_Icc 2, by simp, h0, fun qHat epsHat ↦ ?_⟩
  simp [lomTests_def, h0 qHat]

/-- **Sensitivity-gap counterexample (`lem:estimation:d`, `estimation_d.tex:231-237`)**:
For every `d ≥ 3`, `ε̂ ∈ (0, 1)`, and `M : ℝ`, there exists a monotone `[0, 1]`-valued measurement
function `f` with `0 = f 0 < f 1 ≤ f 2 < f d = 1` and `H(f, d) ≤ 4` (uniformly bounded independent
of `M`), yet the initial doubling stage `d̂ = 2` of Algorithm 2 requires strictly more than `M`
tests for every `q̂ ∈ (0, 1)`. Thus Algorithm 2's test complexity cannot in general be bounded in
terms of `H(f, d)` without `H(f, 2)`. -/
theorem counterexample_estimation_sensitivity_gap {d : ℕ} (hd : 3 ≤ d) {epsHat : ℝ}
    (hepsHat : epsHat ∈ Set.Ioo (0 : ℝ) 1) (M : ℝ) :
    ∃ f : ℕ → ℝ,
      Monotone f ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      f 0 = 0 ∧ 0 < f 1 ∧ f 1 ≤ f 2 ∧ f 2 < f d ∧ f d = 1 ∧
      sensitivityParam f d ≤ 4 ∧
      ∀ qHat ∈ Set.Ioo (0 : ℝ) 1, M < (lomTests f 2 qHat epsHat : ℝ) := by
  set L := Real.logb 2 (1 / epsHat)
  have hL_pos : 0 < L := Real.logb_pos (by norm_num) (one_lt_one_div hepsHat.1 hepsHat.2)
  set δ := min (1 / 4 : ℝ) (L / (max M 0 + 1))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hL_pos (by linarith [le_max_right M 0]))
  have hδ_le_qtr : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_ratio : δ ≤ L / (max M 0 + 1) := min_le_right _ _
  let f : ℕ → ℝ := fun x ↦ if x = 0 then 0 else if x < d then δ else 1
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y hxy; dsimp [f]
    split_ifs <;> first | exact le_rfl | linarith | omega
  · intro x; dsimp [f]; split_ifs <;> constructor <;> linarith
  · simp [f]
  · have h1d : 1 < d := by omega
    simpa [f, h1d] using hδ_pos
  · have h1d : 1 < d := by omega
    have h2d : 2 < d := by omega
    simp [f, h1d, h2d]
  · have h2d : 2 < d := by omega
    simp only [f, OfNat.ofNat_ne_zero, ↓reduceIte, h2d, lt_irrefl, show d ≠ 0 by omega]
    linarith
  · simp [f, show d ≠ 0 by omega]
  · have hdm1_lt : d - 1 < d := by omega
    have hdm1_ne : d - 1 ≠ 0 := by omega
    have hfdm1 : f (d - 1) = δ := by simp [f, hdm1_ne, hdm1_lt]
    have hfd : f d = 1 := by simp [f, show d ≠ 0 by omega]
    have hflt : f (d - 1) < f d := by rw [hfdm1, hfd]; linarith
    have hle := sensitivityParam_le_of_lt (f := f) (d := d) (L := d - 1) (U := d) hdm1_lt le_rfl
      hflt
    have hβ : intervalBeta d (d - 1) d = 1 := by
      rw [intervalBeta_def, Nat.sub_self, Nat.cast_zero, zero_add, Real.sqrt_one]
      have hcast : ((d : ℝ) - ((d - 1 : ℕ) : ℝ)) = 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
      have hsqrt : 1 ≤ Real.sqrt (((d - 1 : ℕ) : ℝ) + 1) := by
        rw [Real.one_le_sqrt]
        have : (1 : ℝ) ≤ (d - 1 : ℕ) := by exact_mod_cast (by omega : 1 ≤ d - 1)
        linarith
      rw [hcast, min_eq_right hsqrt, min_self]
    rw [hβ, hfdm1, hfd, one_div_one, one_mul] at hle
    have hcast : ((d : ℝ) - ((d - 1 : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring
    rw [hcast] at hle
    have hinv : 1 / (1 - δ) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hinv_nn : (0 : ℝ) ≤ 1 / (1 - δ) := div_nonneg zero_le_one (by linarith)
    exact hle.trans (by nlinarith [pow_le_pow_left₀ hinv_nn hinv 2])
  · intro qHat hqHat
    have h1d : 1 < d := by omega
    have h2d : 2 < d := by omega
    have hΔ : lomSensitivity f 2 qHat = (1 - qHat) ^ 2 * δ := by
      rw [lomSensitivity_def, itemInclSensitivity_eq_sum f (by norm_num : 1 ≤ 2) qHat]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one, one_mul,
        Nat.sub_zero]
      have hf0 : f 0 = 0 := by simp [f]
      have hf1 : f 1 = δ := by simp [f, h1d]
      have hf2 : f 2 = δ := by simp [f, h2d]
      rw [hf0, hf1, hf2]; ring
    have h1q : 0 < 1 - qHat := sub_pos.mpr hqHat.2
    have hprod_le : qHat * (1 - qHat) ≤ 1 / 4 := by nlinarith [sq_nonneg (qHat - 1 / 2)]
    have hratio : 4 / δ ≤ (1 - qHat) / (qHat * lomSensitivity f 2 qHat) := by
      rw [hΔ, show (1 - qHat) / (qHat * ((1 - qHat) ^ 2 * δ)) =
        1 / (qHat * (1 - qHat) * δ) by field_simp [hqHat.1.ne', h1q.ne', hδ_pos.ne']]
      rw [div_le_div_iff₀ hδ_pos (mul_pos (mul_pos hqHat.1 h1q) hδ_pos)]
      nlinarith
    have hsq : (4 / δ) ^ 2 ≤ ((1 - qHat) / (qHat * lomSensitivity f 2 qHat)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    have hδsq_lt : δ ^ 2 < L / (max M 0 + 1) := by
      have : δ ^ 2 < δ := by nlinarith
      exact this.trans_le hδ_le_ratio
    have hL_div : max M 0 + 1 < L / δ ^ 2 := by
      rw [lt_div_iff₀ (sq_pos_of_pos hδ_pos)]
      have hm_pos : 0 < max M 0 + 1 := by linarith [le_max_right M 0]
      have := (lt_div_iff₀ hm_pos).mp hδsq_lt
      linarith
    have hceil : 8.32 * ((1 - qHat) / (qHat * lomSensitivity f 2 qHat)) ^ 2 * L ≤
        (lomTests f 2 qHat epsHat : ℝ) := Nat.le_ceil _
    have hlow : M < 8.32 * (4 / δ) ^ 2 * L := by
      have hM : M ≤ max M 0 := le_max_left M 0
      have h4 : 8.32 * (4 / δ) ^ 2 * L = 133.12 * (L / δ ^ 2) := by field_simp [hδ_pos.ne']; ring
      rw [h4]; nlinarith
    exact hlow.trans_le ((mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 8.32)) hL_pos.le).trans hceil)

end Papers.arxiv_2102_10256
