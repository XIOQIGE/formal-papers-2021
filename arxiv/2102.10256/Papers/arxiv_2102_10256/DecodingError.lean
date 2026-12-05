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
public import Papers.arxiv_2102_10256.Chernoff

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Decoding Error Analysis for Bernoulli Group Testing

Formalizes the item-participation concentration, conditional decoding error bounds for Decoding
Rule 1 (`q ≤ 1 / 2`) and Decoding Rule 2 (`q > 1 / 2`), and the combined decoding error guarantee
of Theorem 1(a) for non-adaptive Bernoulli group testing with monotone probabilistic measurement
functions `f : ℕ → ℝ` (re-exporting the multiplicative binomial Chernoff bounds from
`Papers.arxiv_2102_10256.Chernoff`).

## Main declarations

- **Decoding Rule 1 analysis**: `bernoulliDesignMeasure_exists_itemInclTests_lt_le`,
  `bernoulliDesignMeasure_decodeRule1_item_error_cond_incl_le`,
  `bernoulliDesignMeasure_decodeRule1_error_given_incl_le`,
  `bernoulliDesignMeasure_decodeRule1_error_le`.
- **Decoding Rule 2 analysis**: `bernoulliDesignMeasure_exists_itemExclTests_lt_le`,
  `bernoulliDesignMeasure_decodeRule2_item_error_cond_excl_le`,
  `bernoulliDesignMeasure_decodeRule2_error_given_excl_le`,
  `bernoulliDesignMeasure_decodeRule2_error_le`.
- **Combined decoder guarantee (Theorem 1(a))**: `min_reqTestsRule_le_reqTests`,
  `bernoulliDecode_error_le`.

## Source correspondence

In `arXiv:2102.10256`:
- `\label{lem:num_tests_lb}`,
  `\label{eq:T_small_q}` (`proof_of_algo_error.tex`, `lem_small_q.tex`):
  `bernoulliDesignMeasure_exists_itemInclTests_lt_le`,
  `bernoulliDesignMeasure_decodeRule1_item_error_cond_incl_le`,
  `bernoulliDesignMeasure_decodeRule1_error_given_incl_le`,
  `bernoulliDesignMeasure_decodeRule1_error_le`.
- `\label{lem:num_tests_lb_l}`,
  `\label{eq:T_large_q}` (`proof_of_algo_error.tex`, `lem_large_q.tex`):
  `bernoulliDesignMeasure_exists_itemExclTests_lt_le`,
  `bernoulliDesignMeasure_decodeRule2_item_error_cond_excl_le`,
  `bernoulliDesignMeasure_decodeRule2_error_given_excl_le`,
  `bernoulliDesignMeasure_decodeRule2_error_le`.
- `\label{thm:main}`, `\label{thm1:item1}` (`main_results.tex`, `proof_of_algo_error.tex`):
  `min_reqTestsRule_le_reqTests`, `bernoulliDecode_error_le`.
-/

public section

noncomputable section

namespace Papers.arxiv_2102_10256

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal unitInterval

/-! ### Finite i.i.d. Bernoulli sum bridge and midpoint tail bounds -/

private def boolNotEquiv : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩
private def boolTrueCount {ι : Type*} [Fintype ι] (w : ι → Bool) : ℕ :=
  (Finset.univ.filter fun t : ι ↦ w t = true).card
private lemma boolTrueCount_le {ι : Type*} [Fintype ι] (w : ι → Bool) :
    boolTrueCount w ≤ Fintype.card ι := (Finset.card_filter_le _ _).trans_eq Finset.card_univ
private lemma ite_mem_Icc {c : Prop} [Decidable c] {a b : ℝ}
    (ha : a ∈ Set.Icc 0 1) (hb : b ∈ Set.Icc 0 1) : (if c then a else b) ∈ Set.Icc 0 1 := by
  split_ifs <;> assumption
private lemma sum_choose_pow_sub_pow (m : ℕ) (q : ℝ) :
    (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * q ^ j * (1 - q) ^ (m - j)) = 1 := by
  have hpow := add_pow q (1 - q) m; rw [add_sub_cancel, one_pow] at hpow
  simpa [mul_assoc, mul_left_comm, mul_comm] using hpow.symm
private lemma prod_bernoulliBitPMF_eq_one_general {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ι → ℝ} (hp : ∀ t, p t ∈ Set.Icc (0 : ℝ) 1) :
    (∑ w : ι → Bool, ∏ t : ι, bernoulliBitPMF (p t) (hp t) (w t)) = 1 := by
  rw [← Fintype.prod_sum (fun t b ↦ bernoulliBitPMF (p t) (hp t) b)]
  exact Finset.prod_eq_one fun t _ ↦ by
    rw [Fintype.sum_bool]; simpa [bernoulliBitPMF_apply] using bernoulliBitPMF_sum (p t) (hp t)

private lemma binomial_real_compl (k : ℕ) (p : unitInterval) (P : ℕ → Prop) :
    Bin(k, p).real {j : ℕ | P j} =
      Bin(k, ⟨1 - (p : ℝ), ⟨sub_nonneg.mpr (unitInterval.le_one p),
        sub_le_self _ (unitInterval.nonneg p)⟩⟩).real {j : ℕ | j ≤ k ∧ P (k - j)} := by
  classical
  let q : unitInterval := ⟨1 - (p : ℝ),
    ⟨sub_nonneg.mpr (unitInterval.le_one p), sub_le_self _ (unitInterval.nonneg p)⟩⟩
  rw [binomial_real_eq_sum k p P, binomial_real_eq_sum k q (fun j ↦ j ≤ k ∧ P (k - j))]
  symm; rw [← Finset.sum_range_reflect]; symm; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsub : k - (k - j) = j := Nat.sub_sub_self hjk
  simp only [Nat.add_sub_cancel, Nat.sub_le k j, true_and, hsub]; split_ifs with hP
  · rw [binomial_real_singleton, binomial_real_singleton, Nat.choose_symm hjk, hsub]
    dsimp [q]; ring
  · rfl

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
      (p := fun t : ι ↦ w t = true); rw [Finset.card_univ] at hsum
    refine congrArg₂ (· * ·) ?_ ?_
    · rw [boolTrueCount, ← Finset.prod_const]
      exact Finset.prod_congr rfl fun t ht ↦ by simp [(Finset.mem_filter.mp ht).2]
    · rw [show Fintype.card ι - boolTrueCount w =
            (Finset.univ.filter fun t : ι ↦ ¬ w t = true).card by
          rw [boolTrueCount]; omega, ← Finset.prod_const]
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

private lemma toReal_sum_prod_bernoulliBitPMF_eq_binomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (P : ℕ → Prop) [DecidablePred P] :
    (∑ w : ι → Bool,
        if P (boolTrueCount w) then ∏ t : ι, bernoulliBitPMF p hp (w t) else 0).toReal =
      Bin(Fintype.card ι, ⟨p, hp⟩).real {j : ℕ | P j} := by
  classical
  have hpart :
      (∑ w : ι → Bool, if P (boolTrueCount w) then ∏ t : ι, bernoulliBitPMF p hp (w t) else 0) =
        ∑ j ∈ Finset.range (Fintype.card ι + 1), if P j then
          ∑ w : ι → Bool, if boolTrueCount w = j then ∏ t : ι, bernoulliBitPMF p hp (w t) else 0
        else 0 := by
    simp_rw [← Finset.sum_filter]; rw [← Finset.sum_biUnion]
    · congr 1; ext w; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      exact ⟨fun hP ↦ ⟨boolTrueCount w, ⟨Nat.lt_succ_of_le (boolTrueCount_le w), hP⟩, rfl⟩,
        fun ⟨_, ⟨_, hP⟩, h⟩ ↦ h ▸ hP⟩
    · intro _ _ _ _ hne; exact Finset.disjoint_left.mpr fun _ h₁ h₂ ↦
        hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)
  rw [hpart, binomial_real_eq_sum, ENNReal.toReal_sum (fun j _ ↦ by
    split_ifs
    · exact ENNReal.sum_ne_top.mpr fun _ _ ↦ by
        split_ifs
        · exact ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top
    · exact ENNReal.zero_ne_top)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hP
  · rw [sum_prod_bernoulliBitPMF_eq_card hp j, binomial_real_singleton,
      ENNReal.toReal_ofReal (mul_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 j)) (pow_nonneg (sub_nonneg.mpr hp.2) _))]
  · rfl

private lemma exp_chernoff_third_le {p' γ P_min k : ℝ} (hp' : 0 < p') (hple : p' ≤ P_min)
    (hk : 0 ≤ k) :
    Real.exp (-((γ / (2 * p')) ^ 2 / 3) * (p' * k)) ≤ Real.exp (-(γ ^ 2 / (12 * P_min)) * k) := by
  refine Real.exp_le_exp.mpr ?_
  have hmul := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (sq_nonneg γ) (by positivity)
    (mul_le_mul_of_nonneg_left hple (by norm_num : (0 : ℝ) ≤ 12))) hk
  rw [neg_mul, show (γ / (2 * p')) ^ 2 / 3 * (p' * k) = γ ^ 2 / (12 * p') * k by
    field_simp [hp'.ne']; ring, neg_mul]; exact neg_le_neg hmul

private lemma binomial_midpoint_lower_le {k : ℕ} {p r P_min m_0 : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hrp : r < p)
    (hPmin_pos : 0 < P_min) (hPmin_ge : min p (1 - p) ≤ P_min) (hγ_Pmin : p - r ≤ P_min)
    (hm0_pos : 0 < m_0) (hm0_le : m_0 ≤ (k : ℝ)) :
    Bin(k, ⟨p, hp⟩).real {j : ℕ | (j : ℝ) / k ≤ (p + r) / 2} ≤
      Real.exp (-((p - r) ^ 2 / (12 * P_min)) * m_0) := by
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le hm0_pos hm0_le
  have hγ_pos : 0 < p - r := sub_pos.mpr hrp
  rcases hp.2.eq_or_lt with rfl | hp_lt_one
  · rw [binomial_real_compl k ⟨1, hp⟩ (fun j ↦ (j : ℝ) / k ≤ (1 + r) / 2),
      show (⟨1 - ((⟨1, hp⟩ : unitInterval) : ℝ), ⟨sub_nonneg.mpr (unitInterval.le_one _),
        sub_le_self _ (unitInterval.nonneg _)⟩⟩ : unitInterval) =
        ⟨0, ⟨le_rfl, zero_le_one⟩⟩ from Subtype.ext (sub_self 1)]
    have hzero : Bin(k, ⟨0, ⟨le_rfl, zero_le_one⟩⟩).real
        {j : ℕ | j ≤ k ∧ ((k - j : ℕ) : ℝ) / k ≤ (1 + r) / 2} = 0 := by
      refine le_antisymm ((measureReal_mono (s₂ := (Set.Iic (0 : ℕ))ᶜ)
        (fun j hj ↦ ?_) (measure_ne_top _ _)).trans ?_) measureReal_nonneg
      · have hj' := (div_le_iff₀ hk_pos).mp hj.2
        rw [Nat.cast_sub hj.1] at hj'
        by_cases hj0 : j = 0
        · subst hj0; simp at hj'; nlinarith
        · simp only [Set.mem_compl_iff, Set.mem_Iic, not_le]; omega
      · exact (binomial_real_compl_Iic_eq_zero k 0 ⟨0, ⟨le_rfl, zero_le_one⟩⟩
          (by rw [show Set.Iic (0 : ℕ) = {0} by ext j; simp, binomial_real_singleton]; simp)).le
    rw [hzero]; exact (Real.exp_pos _).le
  · have hp_pos : 0 < p := by linarith [hr.1]
    have h1p_pos : 0 < 1 - p := sub_pos.mpr hp_lt_one
    refine (show Bin(k, ⟨p, hp⟩).real {j : ℕ | (j : ℝ) / k ≤ (p + r) / 2} ≤
        Real.exp (-((p - r) ^ 2 / (12 * P_min)) * (k : ℝ)) by
      by_cases hp_half : p ≤ 1 / 2
      · set δ' : ℝ := (p - r) / (2 * p)
        have hδ'_mem : δ' ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨div_pos hγ_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith [hr.1])⟩
        refine (measureReal_mono
          (s₂ := {j : ℕ | (j : ℝ) ≤ (1 - δ') * (((⟨p, hp⟩ : unitInterval) : ℝ) * (k : ℝ))})
          (fun j hj ↦ ?_) (measure_ne_top _ _)).trans ?_
        · change (j : ℝ) ≤ (1 - δ') * (((⟨p, hp⟩ : unitInterval) : ℝ) * (k : ℝ))
          have hj' := (div_le_iff₀ hk_pos).mp hj
          change (j : ℝ) ≤ (1 - δ') * (p * (k : ℝ))
          linarith [show (1 - δ') * (p * (k : ℝ)) = (p + r) / 2 * (k : ℝ) by
            dsimp [δ']; field_simp [hp_pos.ne']; ring]
        · exact ((binomial_chernoff_lower k ⟨p, hp⟩ hδ'_mem).1.trans
            (binomial_chernoff_lower k ⟨p, hp⟩ hδ'_mem).2).trans
            (exp_chernoff_third_le hp_pos
              (by rw [min_eq_left (by linarith)] at hPmin_ge; exact hPmin_ge) hk_pos.le)
      · push Not at hp_half
        set q' : unitInterval := ⟨1 - p, ⟨h1p_pos.le, sub_le_self _ hp_pos.le⟩⟩
        set δ' : ℝ := (p - r) / (2 * (1 - p))
        have hδ'_pos : 0 < δ' := div_pos hγ_pos (by linarith)
        rw [binomial_real_compl k ⟨p, hp⟩ (fun j ↦ (j : ℝ) / k ≤ (p + r) / 2)]
        have hsub : {j : ℕ | j ≤ k ∧ ((k - j : ℕ) : ℝ) / k ≤ (p + r) / 2} ⊆
            {j : ℕ | (1 + δ') * ((q' : ℝ) * (k : ℝ)) ≤ (j : ℝ)} := fun j ⟨hjk, hj⟩ ↦ by
          change (1 + δ') * ((q' : ℝ) * (k : ℝ)) ≤ (j : ℝ)
          have hj' := (div_le_iff₀ hk_pos).mp hj; rw [Nat.cast_sub hjk] at hj'
          linarith [show (1 + δ') * ((q' : ℝ) * (k : ℝ)) = (k : ℝ) - (p + r) / 2 * (k : ℝ) by
            dsimp [δ', q']; field_simp [h1p_pos.ne']; ring]
        by_cases hδ'_lt : p - r < 2 * (1 - p)
        · exact (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans
            (((binomial_chernoff_upper k q'
                ⟨hδ'_pos, (div_lt_one (by linarith)).mpr hδ'_lt⟩).1.trans
              (binomial_chernoff_upper k q'
                ⟨hδ'_pos, (div_lt_one (by linarith)).mpr hδ'_lt⟩).2).trans
              (exp_chernoff_third_le h1p_pos (by rwa [min_eq_right (by linarith)] at hPmin_ge)
                hk_pos.le))
        · push Not at hδ'_lt
          have hδ'_ge : 1 ≤ δ' := (one_le_div (by linarith)).mpr hδ'_lt
          refine (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans
            ((binomial_chernoff_upper_nonneg k q' hδ'_pos.le).trans (Real.exp_le_exp.mpr ?_))
          have hmul1 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg δ')
            (by positivity) (show 2 + δ' ≤ 6 * δ' by linarith))
            (mul_nonneg h1p_pos.le hk_pos.le)
          have hmul2 := mul_le_mul_of_nonneg_right
            (show (p - r) ^ 2 / (12 * P_min) ≤ (p - r) / 12 by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq (p - r)]) hk_pos.le
          dsimp [q']
          linarith [show ((1 - p) * (k : ℝ)) * (δ' ^ 2 / (6 * δ')) = (p - r) / 12 * (k : ℝ) by
            dsimp [δ']; field_simp [h1p_pos.ne', hγ_pos.ne']; ring,
            show -(δ' ^ 2 / (2 + δ')) * ((1 - p) * (k : ℝ)) =
            -(((1 - p) * (k : ℝ)) * (δ' ^ 2 / (2 + δ'))) by ring,
            show -((p - r) ^ 2 / (12 * P_min)) * (k : ℝ) =
            -((p - r) ^ 2 / (12 * P_min) * (k : ℝ)) by ring]).trans (Real.exp_le_exp.mpr ?_)
    have hmul := mul_le_mul_of_nonneg_left hm0_le
      (show 0 ≤ (p - r) ^ 2 / (12 * P_min) by positivity)
    rw [neg_mul, neg_mul]; exact neg_le_neg hmul

private lemma binomial_midpoint_upper_le {k : ℕ} {p r P_min m_0 : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (hpr : p < r)
    (hPmin_pos : 0 < P_min) (hPmin_ge : min p (1 - p) ≤ P_min) (hγ_Pmin : r - p ≤ P_min)
    (hm0_pos : 0 < m_0) (hm0_le : m_0 ≤ (k : ℝ)) :
    Bin(k, ⟨p, hp⟩).real {j : ℕ | (p + r) / 2 < (j : ℝ) / k} ≤
      Real.exp (-((r - p) ^ 2 / (12 * P_min)) * m_0) := by
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le hm0_pos hm0_le
  rw [binomial_real_compl k ⟨p, hp⟩ (fun j ↦ (p + r) / 2 < (j : ℝ) / k)]
  refine (measureReal_mono
    (s₂ := {j : ℕ | (j : ℝ) / k ≤ ((1 - p) + (1 - r)) / 2})
    (fun j hj ↦ ?_) (measure_ne_top _ _)).trans ?_
  · change (j : ℝ) / k ≤ ((1 - p) + (1 - r)) / 2
    have hj2 := (lt_div_iff₀ hk_pos).mp hj.2
    rw [Nat.cast_sub hj.1] at hj2; rw [div_le_iff₀ hk_pos]; linarith
  · have hlow := binomial_midpoint_lower_le (k := k) (p := 1 - p) (r := 1 - r) (P_min := P_min)
      (m_0 := m_0) ⟨sub_nonneg.mpr hp.2, sub_le_self _ hp.1⟩
      ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩ (sub_lt_sub_left hpr 1) hPmin_pos
      (by simpa [min_comm] using hPmin_ge) (by simpa using hγ_Pmin) hm0_pos hm0_le
    simpa [show (1 - p) - (1 - r) = r - p by ring] using hlow

private lemma log_two_mul_div_nonneg {n : ℕ} {ε : ℝ} (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ Real.log (2 * (n : ℝ) / ε) := Real.log_nonneg
  ((one_le_div hε.1).mpr (by have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn; linarith [hε.2]))

private lemma twelve_le_832_div_log2 : (12 : ℝ) ≤ (832 / 100) / Real.log 2 := by
  rw [le_div_iff₀ (Real.log_pos (by norm_num))]; linarith [Real.log_two_lt_d9]

private lemma twelve_mul_log_le_m0 {P_min γ m_0 : ℝ} {n : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ P_min) (hPmin_le : P_min ≤ 1)
    (hm0 : m_0 = (832 / 100) * P_min / γ ^ 2 * Real.logb 2 (2 * (n : ℝ) / ε)) :
    12 * Real.log (2 * (n : ℝ) / ε) ≤ m_0 := by
  have hlog := log_two_mul_div_nonneg hn hε
  have h1_le : 1 ≤ P_min / γ ^ 2 := (one_le_div (sq_pos_of_pos hγ_pos)).mpr
    ((pow_le_pow_left₀ hγ_pos.le hγ_le 2).trans (by nlinarith))
  have h1 := mul_le_mul_of_nonneg_right twelve_le_832_div_log2 hlog
  have h2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1_le hlog)
    (show 0 ≤ (832 / 100) / Real.log 2 by positivity)
  rw [hm0, Real.logb]; linarith [show (832 / 100) / Real.log 2 *
    (P_min / γ ^ 2 * Real.log (2 * (n : ℝ) / ε)) =
    (832 / 100) * P_min / γ ^ 2 * (Real.log (2 * (n : ℝ) / ε) / Real.log 2) by ring]

private lemma exp_neg_sq_div_twelve_le {γ P_min m_0 : ℝ} {n : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ) (hPmin_pos : 0 < P_min)
    (hm0 : (832 / 100) * P_min / γ ^ 2 * Real.logb 2 (2 * (n : ℝ) / ε) ≤ m_0) :
    Real.exp (-(γ ^ 2 / (12 * P_min)) * m_0) ≤ ε / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hm0_12 : 12 * P_min / γ ^ 2 * Real.log (2 * (n : ℝ) / ε) ≤ m_0 := by
    have hlog := log_two_mul_div_nonneg hn hε
    have hmul := mul_le_mul_of_nonneg_right twelve_le_832_div_log2
      (show 0 ≤ P_min / γ ^ 2 * Real.log (2 * (n : ℝ) / ε) by positivity)
    rw [Real.logb] at hm0
    have h1 : 12 * P_min / γ ^ 2 * Real.log (2 * (n : ℝ) / ε) =
        12 * (P_min / γ ^ 2 * Real.log (2 * (n : ℝ) / ε)) := by ring
    have h2 : (832 / 100) / Real.log 2 * (P_min / γ ^ 2 * Real.log (2 * (n : ℝ) / ε)) =
        (832 / 100) * P_min / γ ^ 2 * (Real.log (2 * (n : ℝ) / ε) / Real.log 2) := by ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hm0_12 (show 0 ≤ γ ^ 2 / (12 * P_min) by positivity)
  rw [show γ ^ 2 / (12 * P_min) * (12 * P_min / γ ^ 2 * Real.log (2 * (n : ℝ) / ε)) =
    Real.log (2 * (n : ℝ) / ε) by field_simp [hγ_pos.ne', hPmin_pos.ne']] at hmul
  exact (Real.exp_le_exp.mpr
    (show -(γ ^ 2 / (12 * P_min)) * m_0 ≤ -Real.log (2 * (n : ℝ) / ε) by linarith)).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos zero_lt_two hn_pos) hε.1), inv_div])

private lemma exp_neg_sq_div_twelve_three_halves_le {γ P_min m_0 : ℝ} {n : ℕ} {ε : ℝ}
    (hn2 : 2 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hγ_pos : 0 < γ) (hPmin_pos : 0 < P_min)
    (hm0 : (832 / 100) * P_min / γ ^ 2 * Real.logb 2 (2 * (n : ℝ) / ε) ≤ m_0) :
    Real.exp (-(γ ^ 2 / (12 * P_min)) * ((3 / 2) * m_0)) ≤ ε / (2 * (n : ℝ)) / 2 := by
  have hn : 1 ≤ n := by omega
  have h1 := exp_neg_sq_div_twelve_le hn hε hγ_pos hPmin_pos hm0
  have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) / ε := (le_div_iff₀ hε.1).mpr (by nlinarith [hε.2])
  have hlog4 : 2 * Real.log 2 ≤ Real.log (2 * (n : ℝ) / ε) := by
    have h := Real.log_le_log (by norm_num) h4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have hbase : Real.log (2 * (n : ℝ) / ε) ≤ γ ^ 2 / (12 * P_min) * m_0 := by
    have hle := Real.exp_le_exp.mp (h1.trans_eq
      (by rw [← inv_div, ← Real.exp_log (div_pos (mul_pos zero_lt_two (by linarith)) hε.1),
        ← Real.exp_neg]))
    linarith
  have h2 : Real.exp (-(1 / 2) * (γ ^ 2 / (12 * P_min) * m_0)) ≤ 1 / 2 :=
    (Real.exp_le_exp.mpr
      (show -(1 / 2) * (γ ^ 2 / (12 * P_min) * m_0) ≤ -Real.log 2 by linarith)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log two_pos]; ring)
  rw [show -(γ ^ 2 / (12 * P_min)) * ((3 / 2) * m_0) =
      -(γ ^ 2 / (12 * P_min)) * m_0 + -(1 / 2) * (γ ^ 2 / (12 * P_min) * m_0) by ring,
    Real.exp_add]
  exact (mul_le_mul h1 h2 (Real.exp_pos _).le (div_nonneg hε.1.le (by positivity))).trans_eq
    (by ring)

private lemma thirteen_sixths_mul_le_of_div_le {P_min γ m_0 q T : ℝ} {n : ℕ} {ε : ℝ}
    (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : 0 < q) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ P_min) (hPmin_le : P_min ≤ 1)
    (hm0 : m_0 = (832 / 100) * P_min / γ ^ 2 * Real.logb 2 (2 * (n : ℝ) / ε))
    (hT : 13 / (6 * q) * m_0 ≤ T) :
    2 * m_0 + 2 * Real.log (2 * (n : ℝ) / ε) ≤ q * T := by
  have h12 := twelve_mul_log_le_m0 hn hε hγ_pos hγ_le hPmin_le hm0
  have hmul := mul_le_mul_of_nonneg_left hT hq.le
  rw [show q * (13 / (6 * q) * m_0) = (13 / 6) * m_0 by field_simp [hq.ne']] at hmul; linarith

private lemma binomial_participation_lt_le {T n : ℕ} {q m_0 ε : ℝ}
    (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hm0_pos : 0 < m_0) (hET : 2 * m_0 + 2 * Real.log (2 * (n : ℝ) / ε) ≤ q * (T : ℝ)) :
    Bin(T, ⟨q, Ioo_subset_Icc_self hq⟩).real {k : ℕ | (k : ℝ) < m_0} ≤ ε / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog := log_two_mul_div_nonneg hn hε
  set μ_T : ℝ := q * (T : ℝ); have hμ_pos : 0 < μ_T := by linarith
  set δ' : ℝ := (μ_T - m_0) / μ_T
  refine (measureReal_mono (fun k hk ↦ by
      simp only [Set.mem_ofPred_eq] at hk ⊢
      linarith [show (1 - δ') * μ_T = m_0 by dsimp [δ']; field_simp [hμ_pos.ne']; ring])
    (h₂ := measure_ne_top _ _)).trans ((binomial_chernoff_lower T ⟨q, Ioo_subset_Icc_self hq⟩
      ⟨div_pos (by linarith) hμ_pos, (div_lt_one hμ_pos).mpr (by linarith)⟩).1.trans ?_)
  have hsq_nonneg : 0 ≤ m_0 ^ 2 / (2 * μ_T) := by positivity
  have hT_ne : (T : ℝ) ≠ 0 := by intro hT0; simp [μ_T, hT0] at hμ_pos
  refine (Real.exp_le_exp.mpr ?_).trans_eq
    (by rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos zero_lt_two hn_pos) hε.1), inv_div])
  linarith [show -(δ' ^ 2 / 2) * ((⟨q, Ioo_subset_Icc_self hq⟩ : unitInterval) : ℝ) * (T : ℝ) =
    -μ_T / 2 + m_0 - m_0 ^ 2 / (2 * μ_T) by
    dsimp [δ', μ_T]; field_simp [hq.1.ne', hT_ne]; ring]

private lemma binomial_lt_scaled_le {T n : ℕ} {q m_0 ε : ℝ}
    (hn : 1 ≤ n) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hm0_12 : 12 * Real.log (2 * (n : ℝ) / ε) ≤ m_0)
    (hET : (13 / 6) * m_0 ≤ q * (T : ℝ)) :
    Bin(T, ⟨q, Ioo_subset_Icc_self hq⟩).real {k : ℕ | (k : ℝ) < m_0} ≤
        (ε / (2 * (n : ℝ))) ^ 3 ∧
      Bin(T, ⟨q, Ioo_subset_Icc_self hq⟩).real {k : ℕ | (k : ℝ) < (3 / 2) * m_0} ≤
        ε / (2 * (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hlog := log_two_mul_div_nonneg hn hε
  have hval : Real.exp (-Real.log (2 * (n : ℝ) / ε)) = ε / (2 * (n : ℝ)) := by
    rw [Real.exp_neg, Real.exp_log (div_pos (mul_pos zero_lt_two hn_pos) hε.1), inv_div]
  constructor
  · refine (measureReal_mono (fun k hk ↦ ?_) (measure_ne_top _ _)).trans
      ((binomial_chernoff_lower T ⟨q, Ioo_subset_Icc_self hq⟩
        (by norm_num : (7 / 13 : ℝ) ∈ Set.Ioo 0 1)).1.trans ?_)
    · change (k : ℝ) ≤ (1 - 7 / 13) * (q * (T : ℝ))
      have hk' : (k : ℝ) < m_0 := hk; linarith
    · refine (Real.exp_le_exp.mpr
        (show -((7 / 13 : ℝ) ^ 2 / 2) * (q * (T : ℝ)) ≤
          ((3 : ℕ) : ℝ) * (-Real.log (2 * (n : ℝ) / ε)) by push_cast; nlinarith)).trans_eq ?_
      rw [Real.exp_nat_mul, hval]
  · refine (measureReal_mono (fun k hk ↦ ?_) (measure_ne_top _ _)).trans
      ((binomial_chernoff_lower T ⟨q, Ioo_subset_Icc_self hq⟩
        (by norm_num : (4 / 13 : ℝ) ∈ Set.Ioo 0 1)).1.trans ?_)
    · change (k : ℝ) ≤ (1 - 4 / 13) * (q * (T : ℝ))
      have hk' : (k : ℝ) < (3 / 2) * m_0 := hk; linarith
    · refine (Real.exp_le_exp.mpr ?_).trans_eq hval
      change -((4 / 13 : ℝ) ^ 2 / 2) * (q * (T : ℝ)) ≤ -Real.log (2 * (n : ℝ) / ε)
      nlinarith

/-! ### Finite sample-space marginalization for `bernoulliDesignMeasure` -/

private abbrev DesignOutcome (n T : ℕ) :=
  Finset (Fin n) × Matrix (Fin T) (Fin n) Bool × (Fin T → Bool)
private def matrixCol {T n : ℕ} (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n) : Fin T → Bool :=
  fun t ↦ M t i
private def vecCount {T : ℕ} (w : Fin T → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ w t = b).card
private def vecPosCount {T : ℕ} (w Y : Fin T → Bool) (b : Bool) : ℕ :=
  (Finset.univ.filter fun t : Fin T ↦ (w t == b) && Y t).card
private def condRowPosProb (f : ℕ → ℝ) (d : ℕ) (q : ℝ) (isDef b : Bool) : ℝ :=
  match isDef, b with
  | false, true  => itemInclPosProbNonDef f d q
  | false, false => itemExclPosProbNonDef f d q
  | true,  true  => itemInclPosProbDef f d q
  | true,  false => itemExclPosProbDef f d q
private lemma condRowPosProb_mem_Icc {f : ℕ → ℝ} (hf : ∀ x, f x ∈ Set.Icc 0 1)
    {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : q ∈ Set.Icc 0 1) (isDef b : Bool) :
    condRowPosProb f d q isDef b ∈ Set.Icc 0 1 := by
  cases isDef <;> cases b <;> simp only [condRowPosProb]
  · exact itemExclPosProbNonDef_mem_Icc hf d hq
  · exact itemInclPosProbNonDef_mem_Icc hf d hq
  · exact itemExclPosProbDef_mem_Icc hf hd hq
  · exact itemInclPosProbDef_mem_Icc hf hd hq

private lemma sum_pi_bool_split_set {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p_in p_out : ℝ} (hp_in : p_in ∈ Set.Icc (0 : ℝ) 1) (hp_out : p_out ∈ Set.Icc (0 : ℝ) 1)
    (S : Finset ι) (φ : ℕ → ℝ≥0∞) :
    (∑ r : ι → Bool, (∏ j : ι, bernoulliBitPMF (if j ∈ S then p_in else p_out)
        (ite_mem_Icc hp_in hp_out) (r j)) * φ (S.filter fun j ↦ r j).card) =
      ∑ r₁ : S → Bool, (∏ j : S, bernoulliBitPMF p_in hp_in (r₁ j)) * φ (boolTrueCount r₁) := by
  classical
  let e : ((S → Bool) × ({j : ι // j ∉ S} → Bool)) ≃ (ι → Bool) :=
    { toFun := fun p' j ↦ if h : j ∈ S then p'.1 ⟨j, h⟩ else p'.2 ⟨j, h⟩
      invFun := fun r ↦ (fun j ↦ r j.1, fun j ↦ r j.1)
      left_inv := fun ⟨r₁, r₂⟩ ↦ by ext j <;> simp [j.2]
      right_inv := fun r ↦ by ext j; dsimp; split_ifs with h <;> rfl }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
  simp_rw [show ∀ r₂ : {j : ι // j ∉ S} → Bool,
      (S.filter fun j ↦ e (r₁, r₂) j).card = boolTrueCount r₁ from fun r₂ ↦ by
      rw [Finset.card_filter, boolTrueCount, Finset.card_filter, ← Finset.sum_coe_sort]
      exact Finset.sum_congr rfl fun j _ ↦ by simp [e, j.2],
    show ∀ r₂ : {j : ι // j ∉ S} → Bool,
      (∏ j : ι, bernoulliBitPMF (if j ∈ S then p_in else p_out)
        (ite_mem_Icc hp_in hp_out) (e (r₁, r₂) j)) =
      (∏ j : S, bernoulliBitPMF p_in hp_in (r₁ j)) *
        ∏ j : {j : ι // j ∉ S}, bernoulliBitPMF p_out hp_out (r₂ j) from fun r₂ ↦ by
      rw [← Fintype.prod_subtype_mul_prod_subtype (fun j : ι ↦ j ∈ S)]
      refine congrArg₂ (· * ·) ?_ ?_
      · rw [show @Finset.univ S _ = @Finset.univ S (Subtype.fintype fun j : ι ↦ j ∈ S) by
          ext j; simp]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [e, j.2]
      · rw [show @Finset.univ {j : ι // j ∉ S} _ =
          @Finset.univ {j : ι // j ∉ S} (Subtype.fintype fun j : ι ↦ j ∉ S) by ext j; simp]
        exact Finset.prod_congr rfl fun j _ ↦ by simp [e, j.2], mul_assoc, ← Finset.mul_sum]
  rw [← Finset.sum_mul, prod_bernoulliBitPMF_eq_one_general (fun _ ↦ hp_out), one_mul]

private lemma sum_subrow_pos_eq {ι : Type*} [Fintype ι] [DecidableEq ι] {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (S : Finset ι) {g : ℕ → ℝ} (hg : ∀ x, g x ∈ Set.Icc 0 1)
    (y : Bool) :
    (∑ r : ι → Bool, (∏ j : ι, bernoulliBitPMF q hq (r j)) *
        bernoulliBitPMF (g (S.filter fun j ↦ r j).card) (hg _) y) =
      bernoulliBitPMF
        (∑ j ∈ Finset.range (S.card + 1),
          (S.card.choose j : ℝ) * (q ^ j * ((1 - q) ^ (S.card - j) * g j)))
        ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _)
            (mul_nonneg (pow_nonneg hq.1 _) (mul_nonneg (pow_nonneg (sub_nonneg.mpr hq.2) _)
              (hg j).1)),
         (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
             (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hg j).2
               (pow_nonneg (sub_nonneg.mpr hq.2) _)) (pow_nonneg hq.1 _))
             (Nat.cast_nonneg _)).trans_eq
           (by simpa [mul_assoc] using sum_choose_pow_sub_pow S.card q)⟩ y := by
  classical
  rw [show (∑ r : ι → Bool, (∏ j : ι, bernoulliBitPMF q hq (r j)) *
      bernoulliBitPMF (g (S.filter fun j ↦ r j).card) (hg _) y) =
    ∑ r₁ : S → Bool, (∏ j : S, bernoulliBitPMF q hq (r₁ j)) *
      bernoulliBitPMF (g (boolTrueCount r₁)) (hg _) y by
    simpa [ite_self] using sum_pi_bool_split_set hq hq S (fun k ↦ bernoulliBitPMF (g k) (hg k) y)]
  simp_rw [show ∀ r₁ : S → Bool, (∏ j : S, bernoulliBitPMF q hq (r₁ j)) *
      bernoulliBitPMF (g (boolTrueCount r₁)) (hg _) y =
    ∑ j ∈ Finset.range (S.card + 1), if j = boolTrueCount r₁ then
      (∏ u : S, bernoulliBitPMF q hq (r₁ u)) * bernoulliBitPMF (g j) (hg j) y else 0
    from fun r₁ ↦ by
      rw [Finset.sum_ite_eq' (Finset.range (S.card + 1)) (boolTrueCount r₁),
        ite_eq_left (Finset.mem_range.mpr
          (Nat.lt_succ_of_le (by simpa using boolTrueCount_le r₁)))]]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl
    (g := fun j ↦
      ENNReal.ofReal ((S.card.choose j : ℝ) * q ^ j * (1 - q) ^ (S.card - j)) *
        bernoulliBitPMF (g j) (hg j) y) fun j _ ↦ ?_).trans ?_
  · calc (∑ r₁ : S → Bool, if j = boolTrueCount r₁ then
          (∏ u : S, bernoulliBitPMF q hq (r₁ u)) * bernoulliBitPMF (g j) (hg j) y else 0)
        = (∑ r₁ : S → Bool, if boolTrueCount r₁ = j then
            ∏ u : S, bernoulliBitPMF q hq (r₁ u) else 0) * bernoulliBitPMF (g j) (hg j) y := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
          by_cases h : boolTrueCount r₁ = j
          · subst h; simp
          · simp only [h, Ne.symm h, ↓reduceIte, zero_mul]
      _ = ENNReal.ofReal ((S.card.choose j : ℝ) * q ^ j * (1 - q) ^ (S.card - j)) *
            bernoulliBitPMF (g j) (hg j) y := by
          rw [sum_prod_bernoulliBitPMF_eq_card hq, Fintype.card_coe]
  · cases y <;> simp only [bernoulliBitPMF_apply, Bool.false_eq_true, ↓reduceIte] <;>
      simp_rw [← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hq.1 _))
        (pow_nonneg (sub_nonneg.mpr hq.2) _))]
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg (sub_nonneg.mpr hq.2) _))
        (sub_nonneg.mpr (hg j).2))]; congr 1
      have h1 := sum_choose_pow_sub_pow S.card q
      have hdiff : (∑ j ∈ Finset.range (S.card + 1),
          (S.card.choose j : ℝ) * q ^ j * (1 - q) ^ (S.card - j) * (1 - g j)) =
        (∑ j ∈ Finset.range (S.card + 1), (S.card.choose j : ℝ) * q ^ j * (1 - q) ^ (S.card - j)) -
        ∑ j ∈ Finset.range (S.card + 1),
          (S.card.choose j : ℝ) * (q ^ j * ((1 - q) ^ (S.card - j) * g j)) := by
        rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      linarith
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ mul_nonneg (mul_nonneg (mul_nonneg
        (Nat.cast_nonneg _) (pow_nonneg hq.1 _)) (pow_nonneg (sub_nonneg.mpr hq.2) _)) (hg j).1)]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_row_joint_eq (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1) {n d : ℕ}
    (hd : 1 ≤ d) {D : Finset (Fin n)} (hD : D.card = d) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin n) (b y : Bool) :
    (∑ r : Fin n → Bool, if r i = b then (∏ j : Fin n, bernoulliBitPMF q hq (r j)) *
        bernoulliBitPMF (f (D.filter fun j ↦ r j).card) (hf _) y else 0) =
      bernoulliBitPMF q hq b * bernoulliBitPMF (condRowPosProb f d q (decide (i ∈ D)) b)
          (condRowPosProb_mem_Icc hf hd hq _ _) y := by
  classical
  let e : (Bool × ({j : Fin n // j ≠ i} → Bool)) ≃ (Fin n → Bool) :=
    { toFun := fun p j ↦ if h : j = i then p.1 else p.2 ⟨j, h⟩
      invFun := fun r ↦ (r i, fun j ↦ r j.1)
      left_inv := fun ⟨b', r'⟩ ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2])
      right_inv := fun r ↦ by ext j; dsimp; split_ifs with h <;> simp [h] }
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp only [e, Equiv.coe_fn_mk, dite_true]
  rw [Finset.sum_eq_single b (fun x _ hxb ↦ by simp [hxb])
    (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp only [↓reduceIte]
  rw [show (∑ r' : {j : Fin n // j ≠ i} → Bool,
      (∏ j : Fin n, bernoulliBitPMF q hq (if h : j = i then b else r' ⟨j, h⟩)) *
        bernoulliBitPMF (f (D.filter fun j ↦ if h : j = i then b else r' ⟨j, h⟩).card)
          (hf _) y) =
    bernoulliBitPMF q hq b * ∑ r' : {j : Fin n // j ≠ i} → Bool,
      (∏ j : {j : Fin n // j ≠ i}, bernoulliBitPMF q hq (r' j)) *
        bernoulliBitPMF (f (D.filter fun j ↦ if h : j = i then b else r' ⟨j, h⟩).card)
          (hf _) y by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r' _ ↦ ?_; rw [← mul_assoc]; congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]; congr 1
    · simp
    · rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
      refine Finset.prod_bij (fun j _ ↦ ⟨j.1, (Finset.mem_erase.mp j.2).1⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun j _ ↦ ⟨⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩⟩,
          Finset.mem_univ _, Subtype.ext rfl⟩)
        (fun j _ ↦ by simp [(Finset.mem_erase.mp j.2).1])]
  congr 1
  let D' : Finset {j : Fin n // j ≠ i} :=
    Finset.univ.filter fun j : {j : Fin n // j ≠ i} ↦ j.1 ∈ D
  have hD'_eq : D'.map ⟨Subtype.val, Subtype.val_injective⟩ = D.erase i := by
    ext j; simp [D', and_comm]
  simp_rw [show ∀ r' : {j : Fin n // j ≠ i} → Bool,
      (D.filter fun j ↦ if h : j = i then b else r' ⟨j, h⟩).card =
      (D'.filter fun j ↦ r' j).card + (if i ∈ D ∧ b = true then 1 else 0) from fun r' ↦ by
    have her : ((D.erase i).filter fun j ↦ if h : j = i then b else r' ⟨j, h⟩).card =
        (D'.filter fun j ↦ r' j).card := by
      rw [← hD'_eq, Finset.filter_map, Finset.card_map]; congr 1; ext j; simp [j.2]
    by_cases hiD : i ∈ D
    · cases b
      · rw [show D.filter (fun j ↦ if h : j = i then false else r' ⟨j, h⟩) =
          (D.erase i).filter (fun j ↦ if h : j = i then false else r' ⟨j, h⟩) by
          ext j; by_cases hji : j = i <;> simp [hji], her]; simp
      · have hmem : i ∈ D.filter (fun j ↦ if h : j = i then true else r' ⟨j, h⟩) :=
          Finset.mem_filter.mpr ⟨hiD, by simp⟩
        rw [← Finset.card_erase_add_one hmem, ← Finset.filter_erase, her]; simp [hiD]
    · rw [← Finset.erase_eq_of_notMem hiD, her]; simp [hiD],
    sum_subrow_pos_eq hq D' (fun x ↦ hf (x + if i ∈ D ∧ b = true then 1 else 0)) y]
  congr 2
  by_cases hiD : i ∈ D
  · have hcard1 : D'.card = d - 1 := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hD'_eq,
        Finset.card_erase_of_mem hiD, hD]
    cases b <;> simp only [hiD, condRowPosProb, itemExclPosProbDef_def, itemInclPosProbDef_def,
      hcard1, Nat.sub_add_cancel hd, and_self, and_false, ↓reduceIte, Bool.false_eq_true,
      add_zero] <;> exact Finset.sum_congr rfl fun j _ ↦ by ring
  · have hcard0 : D'.card = d := by
      rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hD'_eq,
        Finset.erase_eq_of_notMem hiD, hD]
    cases b <;> simp only [hiD, condRowPosProb, itemExclPosProbNonDef_def,
      itemInclPosProbNonDef_def, hcard0, false_and, ↓reduceIte, add_zero] <;>
      exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma toReal_sum_outcome_subset_eq_binomial {T : ℕ} (w : Fin T → Bool) (b : Bool)
    (p_b p_nb : ℝ) (hp_b : p_b ∈ Set.Icc 0 1) (hp_nb : p_nb ∈ Set.Icc 0 1)
    (P : ℕ → Prop) [DecidablePred P] :
    (∑ Y : Fin T → Bool, if P (vecPosCount w Y b) then
        ∏ t : Fin T, bernoulliBitPMF (if w t = b then p_b else p_nb)
          (ite_mem_Icc hp_b hp_nb) (Y t) else 0).toReal =
      Bin(vecCount w b, ⟨p_b, hp_b⟩).real {j : ℕ | P j} := by
  classical
  let S : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ w t = b
  rw [show (∑ Y : Fin T → Bool, if P (vecPosCount w Y b) then
        ∏ t : Fin T, bernoulliBitPMF (if w t = b then p_b else p_nb)
          (ite_mem_Icc hp_b hp_nb) (Y t) else 0) =
      ∑ Y₁ : S → Bool,
        if P (boolTrueCount Y₁) then ∏ t : S, bernoulliBitPMF p_b hp_b (Y₁ t) else 0 by
      convert sum_pi_bool_split_set hp_b hp_nb S (fun k ↦ if P k then 1 else 0) using 2 with Y Y₁
      · rw [show (S.filter fun t ↦ Y t).card = vecPosCount w Y b by
            dsimp [S, vecPosCount]; congr 1; ext t; simp,
          show (∏ t : Fin T, bernoulliBitPMF (if w t = b then p_b else p_nb)
              (ite_mem_Icc hp_b hp_nb) (Y t)) = ∏ t : Fin T, bernoulliBitPMF (if t ∈ S then p_b
                else p_nb) (ite_mem_Icc hp_b hp_nb) (Y t) from
            Finset.prod_congr rfl fun t _ ↦ by by_cases ht : w t = b <;> simp [S, ht]]
        split_ifs <;> simp
      · split_ifs <;> simp,
    toReal_sum_prod_bernoulliBitPMF_eq_binomial hp_b P, Fintype.card_coe]; rfl

private lemma bernoulliDesignMeasure_col_event_eq {f : ℕ → ℝ} {n d T : ℕ} {q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) (Q : Bool → ℕ → ℕ → Prop) (i : Fin n) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
        {ω | Q (decide (i ∈ ω.1)) (vecPosCount (matrixCol ω.2.1 i) ω.2.2 b)
          (vecCount (matrixCol ω.2.1 i) b)} =
      ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (uniformDefectivePMF n d hdn D).toReal *
          ∑ w : Fin T → Bool,
            (∏ t : Fin T, bernoulliBitPMF q (Ioo_subset_Icc_self hq) (w t)).toReal *
              Bin(vecCount w b, ⟨condRowPosProb f d q (decide (i ∈ D)) b,
                condRowPosProb_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq) _ b⟩).real
                {j : ℕ | Q (decide (i ∈ D)) j (vecCount w b)} := by
  classical
  have hq' := Ioo_subset_Icc_self hq
  let μ := bernoulliDesignMeasure f hf_mem n d T hdn q hq'
  let uPMF (D : Finset (Fin n)) : ℝ≥0∞ := uniformDefectivePMF n d hdn D
  let wPMF (w : Fin T → Bool) : ℝ≥0∞ := ∏ t : Fin T, bernoulliBitPMF q hq' (w t)
  let p_row (isDef c : Bool) : ℝ := condRowPosProb f d q isDef c
  let hp_row (isDef c : Bool) : p_row isDef c ∈ Set.Icc 0 1 :=
    condRowPosProb_mem_Icc hf_mem hd hq' isDef c
  let P_ev (ω : DesignOutcome n T) : Prop :=
    Q (decide (i ∈ ω.1)) (vecPosCount (matrixCol ω.2.1 i) ω.2.2 b)
      (vecCount (matrixCol ω.2.1 i) b)
  have hcol_M : ∀ (D : Finset (Fin n)) (hD : D.card = d) (w Y : Fin T → Bool),
      (∑ M : Matrix (Fin T) (Fin n) Bool, if matrixCol M i = w then
          bernoulliMatrixPMF T n q hq' M * testOutcomePMF f hf_mem D M Y else 0) =
        wPMF w * ∏ t : Fin T,
          bernoulliBitPMF (p_row (decide (i ∈ D)) (w t)) (hp_row _ _) (Y t) := by
    intro D hD w Y
    rw [← Fintype.sum_equiv (Matrix.of : (Fin T → Fin n → Bool) ≃ _) _
      (fun M ↦ if matrixCol M i = w then
        bernoulliMatrixPMF T n q hq' M * testOutcomePMF f hf_mem D M Y else 0) (fun _ ↦ rfl)]
    have hrow : ∀ M : Fin T → Fin n → Bool, (if matrixCol (Matrix.of M) i = w then
          bernoulliMatrixPMF T n q hq' (Matrix.of M) *
            testOutcomePMF f hf_mem D (Matrix.of M) Y else 0) =
        ∏ t : Fin T, if M t i = w t then (∏ j : Fin n, bernoulliBitPMF q hq' (M t j)) *
            bernoulliBitPMF (f (D.filter fun j ↦ M t j).card) (hf_mem _) (Y t) else 0 := fun M ↦ by
      by_cases hw : matrixCol (Matrix.of M) i = w
      · have hwt : ∀ t : Fin T, M t i = w t := fun t ↦ congrFun hw t
        simp only [hw, hwt, ↓reduceIte, bernoulliMatrixPMF_apply, testOutcomePMF_apply,
          bernoulliBitPMF_apply, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ ↦ by dsimp [poolDefectives_def]; congr 1
      · obtain ⟨t₀, ht₀⟩ := not_forall.mp (fun h ↦ hw (funext h))
        simp only [hw, ↓reduceIte]
        exact (Finset.prod_eq_zero (Finset.mem_univ t₀) (ite_eq_right ht₀)).symm
    simp_rw [hrow]
    rw [← Fintype.prod_sum (fun (t : Fin T) (row : Fin n → Bool) ↦
      if row i = w t then (∏ j : Fin n, bernoulliBitPMF q hq' (row j)) *
        bernoulliBitPMF (f (D.filter fun j ↦ row j).card) (hf_mem _) (Y t) else 0),
      ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun t _ ↦ sum_row_joint_eq f hf_mem hd hD hq' i (w t) (Y t)
  let ySum (D : Finset (Fin n)) (w : Fin T → Bool) : ℝ≥0∞ :=
    ∑ Y : Fin T → Bool, if Q (decide (i ∈ D)) (vecPosCount w Y b) (vecCount w b) then
      ∏ t : Fin T, bernoulliBitPMF (p_row (decide (i ∈ D)) (w t)) (hp_row _ _) (Y t) else 0
  have hY_ne_top : ∀ D w, ySum D w ≠ ⊤ := fun D w ↦ ENNReal.sum_ne_top.mpr fun Y _ ↦ by
    split_ifs
    · exact ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top
  change μ.real {ω | P_ev ω} = _
  rw [show {ω | P_ev ω} = ⋃ ω ∈ Finset.univ.filter P_ev, ({ω} : Set _) by ext ω; simp,
    measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ measurableSet_singleton _)]
  simp only [measureReal_def]
  rw [Finset.sum_congr rfl
    (g := fun ω : DesignOutcome n T ↦
      (uniformDefectivePMF n d hdn ω.1 * bernoulliMatrixPMF T n q hq' ω.2.1 *
        testOutcomePMF f hf_mem ω.1 ω.2.1 ω.2.2).toReal)
    fun ⟨D, M, Y⟩ _ ↦ by rw [bernoulliDesignMeasure_singleton]]
  rw [← ENNReal.toReal_sum (fun _ _ ↦ ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))
      (PMF.apply_ne_top _ _)), Finset.sum_filter, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have hD_sub : (∑ D : Finset (Fin n), ∑ M : Matrix (Fin T) (Fin n) Bool, ∑ Y : Fin T → Bool,
      if P_ev (D, M, Y) then uPMF D * bernoulliMatrixPMF T n q hq' M *
        testOutcomePMF f hf_mem D M Y else 0) =
      ∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        uPMF D * ∑ w : Fin T → Bool, wPMF w * ySum D w := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · refine Finset.sum_congr rfl fun D hD ↦ ?_
      have hD_card : D.card = d := (Finset.mem_powersetCard.mp hD).2
      have hM_ite : ∀ (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool),
          (if P_ev (D, M, Y) then uPMF D * bernoulliMatrixPMF T n q hq' M *
            testOutcomePMF f hf_mem D M Y else 0) =
          ∑ w : Fin T → Bool, if Q (decide (i ∈ D)) (vecPosCount w Y b) (vecCount w b) then
            if matrixCol M i = w then uPMF D *
              (bernoulliMatrixPMF T n q hq' M * testOutcomePMF f hf_mem D M Y) else 0 else 0 := by
        intro M Y
        rw [show (if P_ev (D, M, Y) then uPMF D * bernoulliMatrixPMF T n q hq' M *
            testOutcomePMF f hf_mem D M Y else 0) =
          ∑ w : Fin T → Bool, if matrixCol M i = w then
            if Q (decide (i ∈ D)) (vecPosCount w Y b) (vecCount w b) then
              uPMF D * (bernoulliMatrixPMF T n q hq' M * testOutcomePMF f hf_mem D M Y)
            else 0 else (0 : ℝ≥0∞) by
          rw [Finset.sum_ite_eq Finset.univ (matrixCol M i)]; simp [P_ev, mul_assoc]]
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        by_cases hcw : matrixCol M i = w <;>
          by_cases hQ : Q (decide (i ∈ D)) (vecPosCount w Y b) (vecCount w b) <;>
          simp only [hcw, hQ, ↓reduceIte]
      simp_rw [hM_ite]
      rw [Finset.sum_comm
          (f := fun (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) ↦ (_ : ℝ≥0∞)),
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          (f := fun (M : Matrix (Fin T) (Fin n) Bool) (w : Fin T → Bool) ↦ (_ : ℝ≥0∞)),
        Finset.sum_comm
          (f := fun (Y : Fin T → Bool) (w : Fin T → Bool) ↦ (_ : ℝ≥0∞)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp [ySum]; rw [← mul_assoc, Finset.mul_sum]; refine Finset.sum_congr rfl fun Y _ ↦ ?_
      by_cases hY : Q (decide (i ∈ D)) (vecPosCount w Y b) (vecCount w b)
      · simp only [hY, ↓reduceIte]
        have hy := hcol_M D hD_card w Y; simp only [bernoulliBitPMF_apply] at hy
        rw [mul_assoc, ← hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ ↦ ?_; split_ifs <;> simp
      · simp only [hY, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    · intro D _ hD
      have hne : D.card ≠ d :=
        fun h ↦ hD (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩)
      simp [uPMF, uniformDefectivePMF_apply, hne]
  rw [hD_sub, ENNReal.toReal_sum (fun D _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
    (ENNReal.sum_ne_top.mpr fun w _ ↦ ENNReal.mul_ne_top (ENNReal.prod_ne_top fun _ _ ↦
      PMF.apply_ne_top _ _) (hY_ne_top D w)))]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_sum (fun w _ ↦ ENNReal.mul_ne_top
    (ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _) (hY_ne_top D w))]
  congr 1; refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [ENNReal.toReal_mul]; congr 1
  rw [show ySum D w = ∑ Y : Fin T → Bool,
      if Q (decide (i ∈ D)) (vecPosCount w Y b) (vecCount w b) then
        ∏ t : Fin T, bernoulliBitPMF
          (if w t = b then p_row (decide (i ∈ D)) b else p_row (decide (i ∈ D)) (!b))
          (ite_mem_Icc (hp_row _ _) (hp_row _ _)) (Y t) else 0 by
    refine Finset.sum_congr rfl fun Y _ ↦ ?_; split_ifs
    · refine Finset.prod_congr rfl fun t _ ↦ ?_; cases hwt : w t <;> cases b <;> rfl
    · rfl]
  exact toReal_sum_outcome_subset_eq_binomial w b _ _ (hp_row _ _) (hp_row _ _)
    (fun j ↦ Q (decide (i ∈ D)) j (vecCount w b))

private lemma sum_uniformDefectivePMF_toReal_mul {n d : ℕ} (hdn : d ≤ n) (c : ℝ) :
    (∑ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        (uniformDefectivePMF n d hdn D).toReal * c) = c := by
  rw [← Finset.sum_mul, ← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _)]
  simp only [uniformDefectivePMF_apply]
  rw [uniformDefectivePMF_sum n d hdn, ENNReal.toReal_one, one_mul]

private lemma bernoulliDesignMeasure_col_event_le_mul {f : ℕ → ℝ} {n d T : ℕ} {q c : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) (Q : Bool → ℕ → ℕ → Prop)
    (hbound : ∀ isDef : Bool,
      (∑ w : Fin T → Bool, (∏ t : Fin T, bernoulliBitPMF q (Ioo_subset_Icc_self hq) (w t)).toReal *
        Bin(vecCount w b, ⟨condRowPosProb f d q isDef b,
          condRowPosProb_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq) isDef b⟩).real
          {j : ℕ | Q isDef j (vecCount w b)}) ≤ c)
    {E : Set (DesignOutcome n T)}
    (hsub : E ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)),
      {ω | Q (decide (i ∈ ω.1)) (vecPosCount (matrixCol ω.2.1 i) ω.2.2 b)
        (vecCount (matrixCol ω.2.1 i) b)}) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real E ≤
      (n : ℝ) * c := by
  let μ := bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)
  let P_ev (i : Fin n) (ω : DesignOutcome n T) : Prop :=
    Q (decide (i ∈ ω.1)) (vecPosCount (matrixCol ω.2.1 i) ω.2.2 b)
      (vecCount (matrixCol ω.2.1 i) b)
  have hunion : μ.real (⋃ i ∈ (Finset.univ : Finset (Fin n)), {ω | P_ev i ω}) ≤
      ∑ i ∈ (Finset.univ : Finset (Fin n)), μ.real {ω | P_ev i ω} := by
    generalize (Finset.univ : Finset (Fin n)) = s; induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      exact (measureReal_union_le _ _).trans (by gcongr)
  refine (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans (hunion.trans ?_)
  have hi_le : ∀ i : Fin n, μ.real {ω | P_ev i ω} ≤ c := fun i ↦ by
    rw [show μ.real {ω | P_ev i ω} = _ from
      bernoulliDesignMeasure_col_event_eq hd hdn hf_mem hq b Q i]
    exact (Finset.sum_le_sum fun D _ ↦ mul_le_mul_of_nonneg_left (hbound (decide (i ∈ D)))
      ENNReal.toReal_nonneg).trans_eq (sum_uniformDefectivePMF_toReal_mul hdn _)
  exact (Finset.sum_le_sum fun i _ ↦ hi_le i).trans_eq (by simp)

private lemma binomial_real_const_prop (k : ℕ) (p : unitInterval) (P : Prop) [Decidable P] :
    Bin(k, p).real { _j : ℕ | P } = if P then 1 else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma bernoulliDesignMeasure_col_count_ge_eq {f : ℕ → ℝ} {n d T : ℕ} {q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) (m_0 : ℝ) (i : Fin n) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
        {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} =
      ∑ w : Fin T → Bool, if m_0 ≤ (vecCount w b : ℝ) then
        (∏ t : Fin T, bernoulliBitPMF q (Ioo_subset_Icc_self hq) (w t)).toReal else 0 := by
  classical
  rw [bernoulliDesignMeasure_col_event_eq (T := T) hd hdn hf_mem hq b
    (fun _ _ k ↦ m_0 ≤ (k : ℝ)) i]
  simp_rw [binomial_real_const_prop, mul_ite, mul_one, mul_zero]
  exact sum_uniformDefectivePMF_toReal_mul hdn _

private lemma bernoulliDesignMeasure_item_cond_count_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (b : Bool) {m_0 : ℝ} (hT : m_0 ≤ (T : ℝ))
    (pred : Bool → ℕ → ℕ → Prop)
    (hbound : ∀ (isDef : Bool) (k : ℕ), m_0 ≤ (k : ℝ) → Bin(k, ⟨condRowPosProb f d q isDef b,
        condRowPosProb_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq) isDef b⟩).real
        {j : ℕ | pred isDef j k} ≤ ε / (2 * (n : ℝ)))
    (i : Fin n) :
    0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} ∧
      (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ) ∧
            pred (decide (i ∈ ω.1)) (vecPosCount (matrixCol ω.2.1 i) ω.2.2 b)
              (vecCount (matrixCol ω.2.1 i) b)} /
        (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} ≤
        ε / (2 * (n : ℝ)) := by
  classical
  let g_w (w : Fin T → Bool) : ℝ := if m_0 ≤ (vecCount w b : ℝ) then
    (∏ t : Fin T, bernoulliBitPMF q (Ioo_subset_Icc_self hq) (w t)).toReal else 0
  have hpos : 0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
      {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} := by
    rw [bernoulliDesignMeasure_col_count_ge_eq hd hdn hf_mem hq b m_0 i]
    let w₀ : Fin T → Bool := fun _ ↦ b
    have hw₀ : m_0 ≤ (vecCount w₀ b : ℝ) := by
      have : vecCount w₀ b = T := by simp [vecCount, w₀]
      rw [this]; exact hT
    have hterm : 0 < (∏ t : Fin T, bernoulliBitPMF q (Ioo_subset_Icc_self hq) (w₀ t)).toReal := by
      rw [ENNReal.toReal_prod]; refine Finset.prod_pos fun t _ ↦ ?_
      cases b <;> simp only [w₀, bernoulliBitPMF_apply, Bool.false_eq_true, ↓reduceIte]
      · rw [ENNReal.toReal_ofReal (sub_nonneg.mpr hq.2.le)]; exact sub_pos.mpr hq.2
      · rw [ENNReal.toReal_ofReal hq.1.le]; exact hq.1
    exact lt_of_lt_of_le (by simpa [g_w, hw₀] using hterm) (Finset.single_le_sum (f := g_w)
      (fun w _ ↦ by dsimp [g_w]; split_ifs <;> positivity) (Finset.mem_univ w₀))
  refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
  rw [bernoulliDesignMeasure_col_event_eq hd hdn hf_mem hq b
      (fun isDef j k ↦ m_0 ≤ (k : ℝ) ∧ pred isDef j k) i,
    bernoulliDesignMeasure_col_count_ge_eq hd hdn hf_mem hq b m_0 i, mul_comm]
  refine (Finset.sum_le_sum
    (g := fun D ↦ (uniformDefectivePMF n d hdn D).toReal * ((∑ w, g_w w) * (ε / (2 * (n : ℝ)))))
    fun D _ ↦ mul_le_mul_of_nonneg_left
      ((Finset.sum_le_sum (g := fun w ↦ g_w w * (ε / (2 * (n : ℝ)))) fun w _ ↦ ?_).trans_eq
        (Finset.sum_mul _ _ _).symm) ENNReal.toReal_nonneg).trans_eq
    (sum_uniformDefectivePMF_toReal_mul hdn _)
  by_cases hw : m_0 ≤ (vecCount w b : ℝ)
  · simp only [g_w, hw, ↓reduceIte, true_and]
    exact mul_le_mul_of_nonneg_left (hbound (decide (i ∈ D)) (vecCount w b) hw)
      ENNReal.toReal_nonneg
  · simp only [g_w, hw, ↓reduceIte, false_and, Set.ofPred_false, measureReal_empty, mul_zero,
      zero_mul, le_rfl]

private lemma toReal_sum_col_count_lt_eq_binomial {T : ℕ} {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) (t : ℝ) :
    (∑ w : Fin T → Bool, if (vecCount w b : ℝ) < t then
        (∏ s : Fin T, bernoulliBitPMF q (Ioo_subset_Icc_self hq) (w s)).toReal else 0) =
      Bin(T, ⟨if b then q else 1 - q, by
        cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact ⟨sub_nonneg.mpr hq.2.le, sub_le_self _ hq.1.le⟩
        · exact Ioo_subset_Icc_self hq⟩).real {k : ℕ | (k : ℝ) < t} := by
  classical
  let hq' := Ioo_subset_Icc_self hq
  let wPMF (w : Fin T → Bool) : ℝ≥0∞ := ∏ s : Fin T, bernoulliBitPMF q hq' (w s)
  set qb : ℝ := if b then q else 1 - q
  have hqb : qb ∈ Set.Icc (0 : ℝ) 1 := by
    cases b <;> simp only [qb, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨sub_nonneg.mpr hq.2.le, sub_le_self _ hq.1.le⟩
    · exact hq'
  have hflip : (∑ w : Fin T → Bool, if (vecCount w b : ℝ) < t then wPMF w else 0) =
      ∑ w : Fin T → Bool, if (boolTrueCount w : ℝ) < t then
        ∏ s : Fin T, bernoulliBitPMF qb hqb (w s) else 0 := by
    cases b
    · refine Fintype.sum_equiv (Equiv.piCongrRight fun _ ↦ boolNotEquiv) _ _ fun w ↦ ?_
      simp only [show vecCount w false =
          boolTrueCount (Equiv.piCongrRight (fun _ : Fin T ↦ boolNotEquiv) w) by
          dsimp [vecCount, boolTrueCount, boolNotEquiv]; congr 1,
        show wPMF w = ∏ s : Fin T, bernoulliBitPMF qb hqb
            (Equiv.piCongrRight (fun _ : Fin T ↦ boolNotEquiv) w s) by
          dsimp [wPMF]; refine Finset.prod_congr rfl fun s _ ↦ ?_
          cases hws : w s <;> simp [qb, boolNotEquiv, hws]]
    · rfl
  rw [show (∑ w : Fin T → Bool, if (vecCount w b : ℝ) < t then (wPMF w).toReal else 0) =
      (∑ w : Fin T → Bool, if (vecCount w b : ℝ) < t then wPMF w else 0).toReal by
      rw [ENNReal.toReal_sum (fun w _ ↦ by
        split_ifs
        · exact ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _
        · exact ENNReal.zero_ne_top)]
      exact Finset.sum_congr rfl fun w _ ↦ by split_ifs <;> simp,
    hflip, toReal_sum_prod_bernoulliBitPMF_eq_binomial hqb (fun k : ℕ ↦ (k : ℝ) < t)]
  simp [Fintype.card_fin, qb]

private lemma bernoulliDesignMeasure_exists_col_count_lt_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) {m_0 : ℝ} (hm0_pos : 0 < m_0)
    (hET : 2 * m_0 + 2 * Real.log (2 * (n : ℝ) / ε) ≤ (if b then q else 1 - q) * (T : ℝ)) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
      {ω | ∃ i : Fin n, (vecCount (matrixCol ω.2.1 i) b : ℝ) < m_0} ≤ ε / 2 := by
  classical
  have hn : 1 ≤ n := hd.trans hdn; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set qb : ℝ := if b then q else 1 - q
  have hqb : qb ∈ Set.Ioo (0 : ℝ) 1 := by
    cases b <;> simp only [qb, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨sub_pos.mpr hq.2, sub_lt_self _ hq.1⟩
    · exact hq
  refine (bernoulliDesignMeasure_col_event_le_mul (c := ε / (2 * (n : ℝ))) hd hdn hf_mem hq b
    (fun _ _ k ↦ (k : ℝ) < m_0) (fun _ ↦ ?_)
    (E := {ω | ∃ i : Fin n, (vecCount (matrixCol ω.2.1 i) b : ℝ) < m_0})
    (fun ω ⟨i, hi⟩ ↦ Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩)).trans_eq
    (by field_simp [hn_ne])
  simp_rw [binomial_real_const_prop, mul_ite, mul_one, mul_zero]
  rw [toReal_sum_col_count_lt_eq_binomial hq b m_0]
  exact binomial_participation_lt_le hn hε hqb hm0_pos hET

private lemma measureReal_le_of_union_halves {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {ε : ℝ} {E₁ E₂ E₃ : Set α} (hsub : E₁ ⊆ E₂ ∪ E₃)
    (h₂ : μ.real E₂ ≤ ε / 2) (h₃ : μ.real E₃ ≤ ε / 2) : μ.real E₁ ≤ ε :=
  (measureReal_mono hsub (h₂ := measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₂ h₃).trans_eq (add_halves ε)))

private lemma binomial_condRow_midpoint_exp_le {k : ℕ} {p0 p1 P_min t : ℝ}
    (hp0 : p0 ∈ Set.Icc (0 : ℝ) 1) (hp1 : p1 ∈ Set.Icc (0 : ℝ) 1) (hlt : p0 < p1)
    (hPmin_pos : 0 < P_min) (hp0_Pmin : min p0 (1 - p0) ≤ P_min)
    (hp1_Pmin : min p1 (1 - p1) ≤ P_min) (hγ_Pmin : p1 - p0 ≤ P_min)
    (ht_pos : 0 < t) (ht_le : t ≤ (k : ℝ)) (isDef : Bool) :
    Bin(k, ⟨if isDef then p1 else p0, by cases isDef <;> assumption⟩).real
      {j : ℕ | if isDef then (j : ℝ) / k ≤ (p0 + p1) / 2 else (p0 + p1) / 2 < (j : ℝ) / k} ≤
      Real.exp (-((p1 - p0) ^ 2 / (12 * P_min)) * t) := by
  cases isDef
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact binomial_midpoint_upper_le hp0 hp1 hlt hPmin_pos hp0_Pmin hγ_Pmin ht_pos ht_le
  · simp only [↓reduceIte]
    have hmid := binomial_midpoint_lower_le hp1 hp0 hlt hPmin_pos hp1_Pmin hγ_Pmin ht_pos ht_le
    rwa [add_comm p1 p0] at hmid

private def decodeRulePred (f : ℕ → ℝ) (d : ℕ) (q : ℝ) (b isDef : Bool) (j k : ℕ) : Prop :=
  if b then
    if isDef then (j : ℝ) / k ≤ (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2
    else (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 < (j : ℝ) / k
  else if isDef then (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2 < (j : ℝ) / k
    else (j : ℝ) / k ≤ (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2

private lemma binomial_decodeRule_pred_exp_le {f : ℕ → ℝ} {d : ℕ} {q : ℝ}
    (hd : 1 ≤ d) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) {t : ℝ} (ht_pos : 0 < t) (isDef : Bool) (k : ℕ) (hk : t ≤ (k : ℝ)) :
    Bin(k, ⟨condRowPosProb f d q isDef b,
        condRowPosProb_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq) isDef b⟩).real
      {j : ℕ | decodeRulePred f d q b isDef j k} ≤
      Real.exp (-((if b then itemInclPosProbDef f d q - itemInclPosProbNonDef f d q
        else itemExclPosProbNonDef f d q - itemExclPosProbDef f d q) ^ 2 /
        (12 * minTestSensitivity f d q)) * t) := by
  have hc := relation_quantities_prob_chain hd hf_mono hf_lt hq
  have hmax := max_sensitivity_le_minTestSensitivity hd hf_mono hf_mem hf_lt hq
  cases b
  · have hmid := binomial_condRow_midpoint_exp_le
      (itemExclPosProbDef_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq))
      (itemExclPosProbNonDef_mem_Icc hf_mem d (Ioo_subset_Icc_self hq)) hc.2.1
      (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq)
      (min_itemExclPosProbDef_le_minTestSensitivity hd hf_mono hf_lt hq)
      (min_itemExclPosProbNonDef_le_minTestSensitivity hd hf_mono hf_lt hq)
      ((itemExclSensitivity_def f d q).symm.trans_le ((le_max_right _ _).trans hmax))
      ht_pos hk (!isDef)
    simp only [condRowPosProb, Bool.false_eq_true, ↓reduceIte] at *
    convert hmid using 2
    · ext p; cases isDef <;> simp
    · ext j; cases isDef <;> dsimp [decodeRulePred] <;> simp [add_comm]
  · have hmid := binomial_condRow_midpoint_exp_le
      (itemInclPosProbNonDef_mem_Icc hf_mem d (Ioo_subset_Icc_self hq))
      (itemInclPosProbDef_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq)) hc.2.2.2.1
      (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq)
      (min_itemInclPosProbNonDef_le_minTestSensitivity hd hf_mono hf_lt hq)
      (min_itemInclPosProbDef_le_minTestSensitivity hd hf_mono hf_lt hq)
      ((itemInclSensitivity_def f d q).symm.trans_le ((le_max_left _ _).trans hmax))
      ht_pos hk isDef
    simp only [↓reduceIte]
    convert hmid using 2
    · ext p; cases isDef <;> simp [condRowPosProb]
    · ext j; cases isDef <;> dsimp [decodeRulePred] <;> simp

private lemma binomial_decodeRule_pred_le {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) (m_0 : ℝ) (hm0_pos : 0 < m_0)
    (hm0_def : m_0 = (832 / 100) * minTestSensitivity f d q /
        (if b then itemInclPosProbDef f d q - itemInclPosProbNonDef f d q
         else itemExclPosProbNonDef f d q - itemExclPosProbDef f d q) ^ 2 *
        Real.logb 2 (2 * (n : ℝ) / ε))
    (isDef : Bool) (k : ℕ) (hk : m_0 ≤ (k : ℝ)) :
    Bin(k, ⟨condRowPosProb f d q isDef b,
        condRowPosProb_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq) isDef b⟩).real
      {j : ℕ | decodeRulePred f d q b isDef j k} ≤ ε / (2 * (n : ℝ)) := by
  have hc := relation_quantities_prob_chain hd hf_mono hf_lt hq
  have hγ_pos : 0 < if b then itemInclPosProbDef f d q - itemInclPosProbNonDef f d q
      else itemExclPosProbNonDef f d q - itemExclPosProbDef f d q := by
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true]
    · exact sub_pos.mpr hc.2.1
    · exact sub_pos.mpr hc.2.2.2.1
  exact (binomial_decodeRule_pred_exp_le hd hf_mono hf_mem hf_lt hq b hm0_pos isDef k hk).trans
    (exp_neg_sq_div_twelve_le (hd.trans hdn) hε hγ_pos
      (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq) hm0_def.symm.le)

private lemma bernoulliDesignMeasure_decodeRule_item_cond_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) (m_0 : ℝ) (hm0_pos : 0 < m_0) (hT : m_0 ≤ (T : ℝ))
    (decode : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → Finset (Fin n))
    (hdec : ∀ M Y i, i ∈ decode M Y ↔
      if b then (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 <
          (vecPosCount (matrixCol M i) Y true : ℝ) / (vecCount (matrixCol M i) true : ℝ)
      else (vecPosCount (matrixCol M i) Y false : ℝ) / (vecCount (matrixCol M i) false : ℝ) ≤
          (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2)
    (hm0_def : m_0 = (832 / 100) * minTestSensitivity f d q /
        (if b then itemInclPosProbDef f d q - itemInclPosProbNonDef f d q
         else itemExclPosProbNonDef f d q - itemExclPosProbDef f d q) ^ 2 *
        Real.logb 2 (2 * (n : ℝ) / ε))
    (i : Fin n) :
    0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} ∧
      (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ) ∧
            (i ∈ decode ω.2.1 ω.2.2 ↔ i ∉ ω.1)} /
        (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} ≤
        ε / (2 * (n : ℝ)) := by
  classical
  have hset : {ω : DesignOutcome n T | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ) ∧
      (i ∈ decode ω.2.1 ω.2.2 ↔ i ∉ ω.1)} =
    {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ) ∧
      decodeRulePred f d q b (decide (i ∈ ω.1)) (vecPosCount (matrixCol ω.2.1 i) ω.2.2 b)
        (vecCount (matrixCol ω.2.1 i) b)} := by
    ext ω; simp only [Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ?_
    rw [hdec]; by_cases hiD : i ∈ ω.1 <;> cases b <;> simp [decodeRulePred, hiD]
  rw [hset]
  exact bernoulliDesignMeasure_item_cond_count_le hd hdn hf_mem hq b hT
    (decodeRulePred f d q b)
    (binomial_decodeRule_pred_le hd hdn hf_mono hf_mem hf_lt hε hq b m_0 hm0_pos hm0_def) i

private lemma bernoulliDesignMeasure_decodeRule_error_cond_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (b : Bool) (m_0 : ℝ) (hm0_pos : 0 < m_0)
    (decode : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → Finset (Fin n))
    (hdec : ∀ M Y i, i ∈ decode M Y ↔
      if b then (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 <
          (vecPosCount (matrixCol M i) Y true : ℝ) / (vecCount (matrixCol M i) true : ℝ)
      else (vecPosCount (matrixCol M i) Y false : ℝ) / (vecCount (matrixCol M i) false : ℝ) ≤
          (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2)
    (hm0_def : m_0 = (832 / 100) * minTestSensitivity f d q /
        (if b then itemInclPosProbDef f d q - itemInclPosProbNonDef f d q
         else itemExclPosProbNonDef f d q - itemExclPosProbDef f d q) ^ 2 *
        Real.logb 2 (2 * (n : ℝ) / ε))
    (hT : 13 / (6 * (if b then q else 1 - q)) * m_0 ≤ (T : ℝ)) :
    0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | ∀ i : Fin n, m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} ∧
      (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | (∀ i : Fin n, m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)) ∧
            decode ω.2.1 ω.2.2 ≠ ω.1} /
        (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | ∀ i : Fin n, m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} ≤
        ε / 2 := by
  classical
  have hn : 1 ≤ n := hd.trans hdn
  set qb : ℝ := if b then q else 1 - q
  have hqb : qb ∈ Set.Ioo (0 : ℝ) 1 := by
    cases b <;> simp only [qb, ↓reduceIte, Bool.false_eq_true]
    · exact ⟨sub_pos.mpr hq.2, sub_lt_self _ hq.1⟩
    · exact hq
  have hET : (13 / 6) * m_0 ≤ qb * (T : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hT hqb.1.le
    rwa [show qb * (13 / (6 * qb) * m_0) = (13 / 6) * m_0 by field_simp [hqb.1.ne']] at hmul
  by_cases hn1 : n = 1
  · let i0 : Fin n := ⟨0, by omega⟩
    have hm0_le_T : m_0 ≤ (T : ℝ) := by nlinarith [hqb.2]
    have h1 := bernoulliDesignMeasure_decodeRule_item_cond_le hd hdn hf_mono hf_mem hf_lt hε hq b
      m_0 hm0_pos hm0_le_T decode hdec hm0_def i0
    have hA : {ω : DesignOutcome n T | ∀ i : Fin n, m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)} =
        {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i0) b : ℝ)} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h i0, fun h i ↦ by rwa [show i = i0 from Fin.ext (by omega)]⟩
    have hAE : {ω : DesignOutcome n T |
        (∀ i : Fin n, m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)) ∧ decode ω.2.1 ω.2.2 ≠ ω.1} =
        {ω | m_0 ≤ (vecCount (matrixCol ω.2.1 i0) b : ℝ) ∧
          (i0 ∈ decode ω.2.1 ω.2.2 ↔ i0 ∉ ω.1)} := by
      ext ω; simp only [Set.mem_ofPred_eq]
      refine and_congr
        ⟨fun h ↦ h i0, fun h i ↦ by rwa [show i = i0 from Fin.ext (by omega)]⟩ ?_
      constructor
      · intro hne; by_contra hiff
        apply hne; ext j; rw [show j = i0 from Fin.ext (by omega)]; tauto
      · intro hiff heq; rw [heq] at hiff; tauto
    rw [hA, hAE]; simpa [hn1] using h1
  · have hn2 : 2 ≤ n := by omega
    have hn2R : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    have hc := relation_quantities_prob_chain hd hf_mono hf_lt hq
    have hmax := max_sensitivity_le_minTestSensitivity hd hf_mono hf_mem hf_lt hq
    set γ : ℝ := if b then itemInclPosProbDef f d q - itemInclPosProbNonDef f d q
      else itemExclPosProbNonDef f d q - itemExclPosProbDef f d q
    have hγ_pos : 0 < γ := by
      cases b <;> simp only [γ, ↓reduceIte, Bool.false_eq_true]
      · exact sub_pos.mpr hc.2.1
      · exact sub_pos.mpr hc.2.2.2.1
    have hγ_le : γ ≤ minTestSensitivity f d q := by
      cases b <;> simp only [γ, ↓reduceIte, Bool.false_eq_true]
      · exact (itemExclSensitivity_def f d q).symm.trans_le ((le_max_right _ _).trans hmax)
      · exact (itemInclSensitivity_def f d q).symm.trans_le ((le_max_left _ _).trans hmax)
    have hm0_12 : 12 * Real.log (2 * (n : ℝ) / ε) ≤ m_0 :=
      twelve_mul_log_le_m0 hn hε hγ_pos hγ_le (minTestSensitivity_le_one hd hf_mono hf_mem hq)
        hm0_def
    obtain ⟨hbin1, hbin2⟩ := binomial_lt_scaled_le hn hε hqb hm0_12 hET
    let μ := bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)
    let A : Set (DesignOutcome n T) :=
      {ω | ∀ i : Fin n, m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)}
    set x : ℝ := ε / (2 * (n : ℝ))
    have hx_pos : 0 < x := div_pos hε.1 (by positivity)
    have hx_le : x ≤ 1 / 4 := (div_le_iff₀ (by positivity)).mpr (by nlinarith [hε.2])
    have hAc_le : μ.real Aᶜ ≤ (n : ℝ) * x ^ 3 := by
      refine bernoulliDesignMeasure_col_event_le_mul hd hdn hf_mem hq b (fun _ _ k ↦ (k : ℝ) < m_0)
        (fun _ ↦ ?_) (fun ω hω ↦ ?_)
      · simp_rw [binomial_real_const_prop, mul_ite, mul_one, mul_zero]
        rw [toReal_sum_col_count_lt_eq_binomial hq b m_0]; exact hbin1
      · simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, not_le] at hω
        obtain ⟨i, hi⟩ := hω; exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hi⟩
    have hnx3 : (n : ℝ) * x ^ 3 ≤ 1 / 32 := by
      have h1 : x ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_le 2
      have h2 : (n : ℝ) * x = ε / 2 := by dsimp [x]; field_simp [show (n : ℝ) ≠ 0 by linarith]
      nlinarith [show (n : ℝ) * x ^ 3 = ((n : ℝ) * x) * x ^ 2 by ring, hε.2]
    have hA_ge : 31 / 32 ≤ μ.real A := by
      have hcompl : μ.real Aᶜ = 1 - μ.real A :=
        probReal_compl_eq_one_sub (MeasurableSet.of_discrete)
      linarith
    have hpos : 0 < μ.real A := by linarith
    refine ⟨hpos, (div_le_iff₀ hpos).mpr ?_⟩
    have hjoint : μ.real {ω | (∀ i : Fin n, m_0 ≤ (vecCount (matrixCol ω.2.1 i) b : ℝ)) ∧
        decode ω.2.1 ω.2.2 ≠ ω.1} ≤ (n : ℝ) * ((3 / 4) * x) := by
      refine bernoulliDesignMeasure_col_event_le_mul hd hdn hf_mem hq b
        (fun isDef j k ↦ m_0 ≤ (k : ℝ) ∧ decodeRulePred f d q b isDef j k) (fun isDef ↦ ?_)
        (fun ω ⟨hall, hne⟩ ↦ ?_)
      · let wPMF (w : Fin T → Bool) : ℝ :=
          (∏ s : Fin T, bernoulliBitPMF q (Ioo_subset_Icc_self hq) (w s)).toReal
        have hsum1 : ∑ w : Fin T → Bool, wPMF w = 1 := by
          rw [← ENNReal.toReal_sum (fun _ _ ↦ ENNReal.prod_ne_top fun _ _ ↦ PMF.apply_ne_top _ _),
            prod_bernoulliBitPMF_eq_one_general (fun _ ↦ Ioo_subset_Icc_self hq),
              ENNReal.toReal_one]
        have hterm : ∀ w : Fin T → Bool,
            wPMF w * Bin(vecCount w b, ⟨condRowPosProb f d q isDef b,
              condRowPosProb_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq) isDef b⟩).real
              {j : ℕ | m_0 ≤ (vecCount w b : ℝ) ∧ decodeRulePred f d q b isDef j (vecCount w b)} ≤
            (if (vecCount w b : ℝ) < (3 / 2) * m_0 then wPMF w else 0) * x +
              wPMF w * (x / 2) := fun w ↦ by
          have hw_nn : 0 ≤ wPMF w := ENNReal.toReal_nonneg
          by_cases hw0 : m_0 ≤ (vecCount w b : ℝ)
          · simp only [hw0, true_and]
            by_cases hw3 : (vecCount w b : ℝ) < (3 / 2) * m_0
            · simp only [hw3, ↓reduceIte]
              have hb1 := binomial_decodeRule_pred_le hd hdn hf_mono hf_mem hf_lt hε hq b m_0
                hm0_pos hm0_def isDef (vecCount w b) hw0
              nlinarith [mul_le_mul_of_nonneg_left hb1 hw_nn, mul_nonneg hw_nn (show 0 ≤
                x / 2 by linarith)]
            · simp only [hw3, ↓reduceIte, zero_mul, zero_add]
              have hb2 : Bin(vecCount w b, ⟨condRowPosProb f d q isDef b,
                  condRowPosProb_mem_Icc hf_mem hd (Ioo_subset_Icc_self hq) isDef b⟩).real
                  {j : ℕ | decodeRulePred f d q b isDef j (vecCount w b)} ≤ x / 2 :=
                (binomial_decodeRule_pred_exp_le hd hf_mono hf_mem hf_lt hq b
                  (by positivity : 0 < (3 / 2) * m_0) isDef (vecCount w b) (not_lt.mp hw3)).trans
                  (exp_neg_sq_div_twelve_three_halves_le hn2 hε hγ_pos
                    (minTestSensitivity_pos hd hf_mono hf_mem hf_lt hq) hm0_def.symm.le)
              exact mul_le_mul_of_nonneg_left hb2 hw_nn
          · simp only [hw0, false_and, Set.ofPred_false, measureReal_empty, mul_zero]
            split_ifs <;> positivity
        refine (Finset.sum_le_sum fun w _ ↦ hterm w).trans ?_
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, hsum1, one_mul,
          toReal_sum_col_count_lt_eq_binomial hq b ((3 / 2) * m_0)]
        nlinarith [mul_le_mul_of_nonneg_right hbin2 hx_pos.le]
      · obtain ⟨i, hi⟩ := not_forall.mp fun hall' ↦ hne (Finset.ext hall')
        refine Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hall i, ?_⟩
        by_cases hiD : i ∈ ω.1 <;> rw [hdec] at hi <;> cases b <;> simp_all [decodeRulePred]
    have hnx : (n : ℝ) * ((3 / 4) * x) = (3 / 4) * (ε / 2) := by
      dsimp [x]; field_simp [show (n : ℝ) ≠ 0 by linarith]
    nlinarith [hε.1]

/-! ### Decoding Rule 1 error analysis -/

/-- **Lemma `lem:num_tests_lb`** (`proof_of_algo_error.tex`, `lem_small_q.tex`): when
`T ≥ reqTestsRule1 f n d ε q`, the probability that some item participates in fewer than
`inclParticipation f n d ε q` tests is at most `ε / 2`. -/
theorem bernoulliDesignMeasure_exists_itemInclTests_lt_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : reqTestsRule1 f n d ε q ≤ (T : ℝ)) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
      {ω | ∃ i : Fin n, (itemInclTests ω.2.1 i : ℝ) < inclParticipation f n d ε q} ≤ ε / 2 := by
  have hn : 1 ≤ n := hd.trans hdn
  rw [reqTestsRule1_def] at hT
  exact bernoulliDesignMeasure_exists_col_count_lt_le hd hdn hf_mem hε hq true
    (inclParticipation_pos hd hn hf_mono hf_mem hf_lt hε hq)
    (thirteen_sixths_mul_le_of_div_le hn hε hq.1 (itemInclSensitivity_pos hd hf_mono hf_lt hq)
      ((le_max_left _ _).trans (max_sensitivity_le_minTestSensitivity hd hf_mono hf_mem hf_lt hq))
      (minTestSensitivity_le_one hd hf_mono hf_mem hq) (inclParticipation_def f n d ε q) hT)

private lemma mem_decodeRule1_iff_vec {f : ℕ → ℝ} {n d T : ℕ} {q : ℝ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) (i : Fin n) :
    i ∈ decodeRule1 f d q M Y ↔
      (itemInclPosProbNonDef f d q + itemInclPosProbDef f d q) / 2 <
        (vecPosCount (matrixCol M i) Y true : ℝ) / (vecCount (matrixCol M i) true : ℝ) := by
  simp only [mem_decodeRule1, vecPosCount, vecCount, matrixCol,
    itemInclPosTests_def, itemInclTests_def, beq_true]; rfl

/-- **Per-item conditional bound for Lemma `lem:num_tests_correctness`** (`lem_small_q.tex`,
`proof_of_algo_error.tex`): when `T ≥ inclParticipation f n d ε q`, for every item `i : Fin n`
the event `itemInclTests ω.2.1 i ≥ inclParticipation f n d ε q` has strictly positive probability,
and conditioning on it the probability that `decodeRule1` misclassifies item `i` (either false
alarm or missed detection) is at most `ε / (2 * n)`. -/
theorem bernoulliDesignMeasure_decodeRule1_item_error_cond_incl_le {f : ℕ → ℝ} {n d T : ℕ}
    {ε q : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hT : inclParticipation f n d ε q ≤ (T : ℝ)) (i : Fin n) :
    0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | inclParticipation f n d ε q ≤ (itemInclTests ω.2.1 i : ℝ)} ∧
      (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | inclParticipation f n d ε q ≤ (itemInclTests ω.2.1 i : ℝ) ∧
            (i ∈ decodeRule1 f d q ω.2.1 ω.2.2 ↔ i ∉ ω.1)} /
        (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | inclParticipation f n d ε q ≤ (itemInclTests ω.2.1 i : ℝ)} ≤
        ε / (2 * (n : ℝ)) := by
  have hcnt : ∀ M : Matrix (Fin T) (Fin n) Bool, vecCount (matrixCol M i) true =
      itemInclTests M i := fun M ↦ by dsimp [vecCount, matrixCol]; rw [itemInclTests_def]; rfl
  simpa only [hcnt] using bernoulliDesignMeasure_decodeRule_item_cond_le hd hdn hf_mono hf_mem
    hf_lt hε hq true (inclParticipation f n d ε q)
    (inclParticipation_pos hd (hd.trans hdn) hf_mono hf_mem hf_lt hε hq) hT (decodeRule1 f d q)
    (fun M Y j ↦ by simp only [↓reduceIte, mem_decodeRule1_iff_vec])
    ((inclParticipation_def f n d ε q).trans (by simp [itemInclSensitivity_def])) i

/-- **Lemma `lem:num_tests_correctness`** (`proof_of_algo_error.tex`, `lem_small_q.tex`): when
`T ≥ reqTestsRule1 f n d ε q`, the event that every item participates in at least
`inclParticipation f n d ε q` tests has strictly positive probability, and conditioning on this
event the probability that `decodeRule1` misidentifies the defective set is at most `ε / 2`. -/
theorem bernoulliDesignMeasure_decodeRule1_error_given_incl_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : reqTestsRule1 f n d ε q ≤ (T : ℝ)) :
    0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | ∀ i : Fin n, inclParticipation f n d ε q ≤ (itemInclTests ω.2.1 i : ℝ)} ∧
      (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | (∀ i : Fin n, inclParticipation f n d ε q ≤ (itemInclTests ω.2.1 i : ℝ)) ∧
            decodeRule1 f d q ω.2.1 ω.2.2 ≠ ω.1} /
        (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | ∀ i : Fin n, inclParticipation f n d ε q ≤ (itemInclTests ω.2.1 i : ℝ)} ≤
        ε / 2 := by
  have hcnt : ∀ (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n),
      vecCount (matrixCol M i) true = itemInclTests M i := fun M i ↦ by
    dsimp [vecCount, matrixCol]; rw [itemInclTests_def]; rfl
  have h := bernoulliDesignMeasure_decodeRule_error_cond_le hd hdn hf_mono hf_mem
    hf_lt hε hq true (inclParticipation f n d ε q)
    (inclParticipation_pos hd (hd.trans hdn) hf_mono hf_mem hf_lt hε hq) (decodeRule1 f d q)
    (fun M Y i ↦ by simp only [↓reduceIte, mem_decodeRule1_iff_vec])
    ((inclParticipation_def f n d ε q).trans (by simp [itemInclSensitivity_def]))
    (by simpa [reqTestsRule1_def] using hT)
  simp_rw [hcnt] at h; exact h

/-- **Proposition `prop:error_small_q`** (`proof_of_algo_error.tex`, `eq:T_small_q`): if
`T ≥ reqTestsRule1 f n d ε q`, then the probability that `decodeRule1` misidentifies the defective
set is at most `ε`. -/
theorem bernoulliDesignMeasure_decodeRule1_error_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : reqTestsRule1 f n d ε q ≤ (T : ℝ)) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
      {ω | decodeRule1 f d q ω.2.1 ω.2.2 ≠ ω.1} ≤ ε := by
  obtain ⟨hpos, hcond⟩ := bernoulliDesignMeasure_decodeRule1_error_given_incl_le
    hd hdn hf_mono hf_mem hf_lt hε hq hT
  exact measureReal_le_of_union_halves
    (fun ω hne ↦ by
      by_cases hex : ∃ i : Fin n, (itemInclTests ω.2.1 i : ℝ) < inclParticipation f n d ε q
      · exact Or.inl hex
      · push Not at hex; exact Or.inr ⟨hex, hne⟩)
    (bernoulliDesignMeasure_exists_itemInclTests_lt_le hd hdn hf_mono hf_mem hf_lt hε hq hT)
    (((div_le_iff₀ hpos).mp hcond).trans (mul_le_of_le_one_right (by linarith [hε.1])
      ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        MeasureTheory.probReal_univ)))

/-! ### Decoding Rule 2 error analysis -/

private lemma exclParticipation_pos {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    0 < exclParticipation f n d ε q := by
  rw [exclParticipation_eq_mul_inclParticipation n ε hd hq]
  have h1q : 0 < 1 - q := sub_pos.mpr hq.2; have hq0 : 0 < q := hq.1
  have hm := inclParticipation_pos hd hn hf_mono hf_mem hf_lt hε hq; positivity

/-- **Lemma `lem:num_tests_lb_l`** (`proof_of_algo_error.tex`, `lem_large_q.tex`): when
`T ≥ reqTestsRule2 f n d ε q`, the probability that some item participates in strictly more than
`T - exclParticipation f n d ε q` tests is at most `ε / 2`. -/
theorem bernoulliDesignMeasure_exists_itemExclTests_lt_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : reqTestsRule2 f n d ε q ≤ (T : ℝ)) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
      {ω | ∃ i : Fin n, (T : ℝ) - exclParticipation f n d ε q < (itemInclTests ω.2.1 i : ℝ)} ≤
        ε / 2 := by
  have hn : 1 ≤ n := hd.trans hdn
  rw [reqTestsRule2_def] at hT
  have hev : {ω : DesignOutcome n T |
      ∃ i : Fin n, (T : ℝ) - exclParticipation f n d ε q < (itemInclTests ω.2.1 i : ℝ)} =
      {ω | ∃ i : Fin n, (vecCount (matrixCol ω.2.1 i) false : ℝ) <
        exclParticipation f n d ε q} := by
    ext ω; simp only [Set.mem_ofPred_eq]; refine exists_congr fun i ↦ ?_
    have hsum : (itemInclTests ω.2.1 i : ℝ) + (itemExclTests ω.2.1 i : ℝ) = (T : ℝ) := by
      exact_mod_cast itemInclTests_add_itemExclTests ω.2.1 i
    rw [show vecCount (matrixCol ω.2.1 i) false = itemExclTests ω.2.1 i by
      dsimp [vecCount, matrixCol]; rw [itemExclTests_def]; congr 1]
    constructor <;> intro h <;> linarith
  rw [hev]
  exact bernoulliDesignMeasure_exists_col_count_lt_le hd hdn hf_mem hε hq false
    (exclParticipation_pos hd hn hf_mono hf_mem hf_lt hε hq)
    (thirteen_sixths_mul_le_of_div_le hn hε (sub_pos.mpr hq.2)
      (itemExclSensitivity_pos hd hf_mono hf_lt hq)
      ((le_max_right _ _).trans (max_sensitivity_le_minTestSensitivity hd hf_mono hf_mem hf_lt hq))
      (minTestSensitivity_le_one hd hf_mono hf_mem hq) (exclParticipation_def f n d ε q) hT)

private lemma mem_decodeRule2_iff_vec {f : ℕ → ℝ} {n d T : ℕ} {q : ℝ}
    (M : Matrix (Fin T) (Fin n) Bool) (Y : Fin T → Bool) (i : Fin n) :
    i ∈ decodeRule2 f d q M Y ↔
      (vecPosCount (matrixCol M i) Y false : ℝ) / (vecCount (matrixCol M i) false : ℝ) ≤
        (itemExclPosProbNonDef f d q + itemExclPosProbDef f d q) / 2 := by
  simp only [mem_decodeRule2, vecPosCount, vecCount, matrixCol, itemExclPosTests_def,
    itemExclTests_def]
  have h1 : (Finset.univ.filter fun t : Fin T ↦ (!M t i && Y t) = true).card =
      (Finset.univ.filter fun t : Fin T ↦ (M t i == false && Y t) = true).card :=
    congrArg Finset.card (Finset.filter_congr fun t _ ↦ by simp)
  have h2 : (Finset.univ.filter fun t : Fin T ↦ (!M t i) = true).card =
      (Finset.univ.filter fun t : Fin T ↦ M t i = false).card :=
    congrArg Finset.card (Finset.filter_congr fun t _ ↦ by simp)
  simp only [h1, h2]; exact Iff.rfl

/-- **Per-item conditional bound for Lemma `lem:num_tests_correctness_l`** (`lem_large_q.tex`,
`proof_of_algo_error.tex`): when `T ≥ exclParticipation f n d ε q`, for every item `i : Fin n`
the event `itemExclTests ω.2.1 i ≥ exclParticipation f n d ε q` has strictly positive probability,
and conditioning on it the probability that `decodeRule2` misclassifies item `i` (either false
alarm or missed detection) is at most `ε / (2 * n)`. -/
theorem bernoulliDesignMeasure_decodeRule2_item_error_cond_excl_le {f : ℕ → ℝ} {n d T : ℕ}
    {ε q : ℝ} (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) (hT : exclParticipation f n d ε q ≤ (T : ℝ)) (i : Fin n) :
    0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | exclParticipation f n d ε q ≤ (itemExclTests ω.2.1 i : ℝ)} ∧
      (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | exclParticipation f n d ε q ≤ (itemExclTests ω.2.1 i : ℝ) ∧
            (i ∈ decodeRule2 f d q ω.2.1 ω.2.2 ↔ i ∉ ω.1)} /
        (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | exclParticipation f n d ε q ≤ (itemExclTests ω.2.1 i : ℝ)} ≤
        ε / (2 * (n : ℝ)) := by
  have hcnt : ∀ M : Matrix (Fin T) (Fin n) Bool, vecCount (matrixCol M i) false =
      itemExclTests M i := fun M ↦ by
    dsimp [vecCount, matrixCol]; rw [itemExclTests_def]
    exact congrArg Finset.card (Finset.filter_congr fun t _ ↦ by simp)
  simpa only [hcnt] using bernoulliDesignMeasure_decodeRule_item_cond_le hd hdn hf_mono hf_mem
    hf_lt hε hq false (exclParticipation f n d ε q)
    (exclParticipation_pos hd (hd.trans hdn) hf_mono hf_mem hf_lt hε hq) hT (decodeRule2 f d q)
    (fun M Y j ↦ by simp only [Bool.false_eq_true, ↓reduceIte, mem_decodeRule2_iff_vec])
    ((exclParticipation_def f n d ε q).trans (by simp [itemExclSensitivity_def])) i

/-- **Lemma `lem:num_tests_correctness_l`** (`proof_of_algo_error.tex`, `lem_large_q.tex`): when
`T ≥ reqTestsRule2 f n d ε q`, the event that every item is excluded from at least
`exclParticipation f n d ε q` tests (equivalently participates in at most
`T - exclParticipation f n d ε q` tests) has strictly positive probability, and conditioning on
this event the probability that `decodeRule2` misidentifies the defective set is at most `ε / 2`. -/
theorem bernoulliDesignMeasure_decodeRule2_error_given_excl_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : reqTestsRule2 f n d ε q ≤ (T : ℝ)) :
    0 < (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | ∀ i : Fin n, exclParticipation f n d ε q ≤ (itemExclTests ω.2.1 i : ℝ)} ∧
      (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | (∀ i : Fin n, exclParticipation f n d ε q ≤ (itemExclTests ω.2.1 i : ℝ)) ∧
            decodeRule2 f d q ω.2.1 ω.2.2 ≠ ω.1} /
        (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
          {ω | ∀ i : Fin n, exclParticipation f n d ε q ≤ (itemExclTests ω.2.1 i : ℝ)} ≤
        ε / 2 := by
  have hcnt : ∀ (M : Matrix (Fin T) (Fin n) Bool) (i : Fin n),
      vecCount (matrixCol M i) false = itemExclTests M i := fun M i ↦ by
    dsimp [vecCount, matrixCol]; rw [itemExclTests_def]
    exact congrArg Finset.card (Finset.filter_congr fun t _ ↦ by simp)
  have h := bernoulliDesignMeasure_decodeRule_error_cond_le hd hdn hf_mono hf_mem
    hf_lt hε hq false (exclParticipation f n d ε q)
    (exclParticipation_pos hd (hd.trans hdn) hf_mono hf_mem hf_lt hε hq) (decodeRule2 f d q)
    (fun M Y i ↦ by simp only [Bool.false_eq_true, ↓reduceIte, mem_decodeRule2_iff_vec])
    ((exclParticipation_def f n d ε q).trans (by simp [itemExclSensitivity_def]))
    (by simpa [reqTestsRule2_def] using hT)
  simp_rw [hcnt] at h; exact h

/-- **Proposition `prop:error_large_q`** (`proof_of_algo_error.tex`, `eq:T_large_q`): if
`T ≥ reqTestsRule2 f n d ε q`, then the probability that `decodeRule2` misidentifies the defective
set is at most `ε`. -/
theorem bernoulliDesignMeasure_decodeRule2_error_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : reqTestsRule2 f n d ε q ≤ (T : ℝ)) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
      {ω | decodeRule2 f d q ω.2.1 ω.2.2 ≠ ω.1} ≤ ε := by
  obtain ⟨hpos, hcond⟩ := bernoulliDesignMeasure_decodeRule2_error_given_excl_le
    hd hdn hf_mono hf_mem hf_lt hε hq hT
  exact measureReal_le_of_union_halves
    (fun ω hne ↦ by
      by_cases hex : ∃ i : Fin n,
          (T : ℝ) - exclParticipation f n d ε q < (itemInclTests ω.2.1 i : ℝ)
      · exact Or.inl hex
      · push Not at hex; refine Or.inr ⟨fun i ↦ ?_, hne⟩
        have hsum : (itemInclTests ω.2.1 i : ℝ) + (itemExclTests ω.2.1 i : ℝ) = (T : ℝ) := by
          exact_mod_cast itemInclTests_add_itemExclTests ω.2.1 i
        linarith [hex i])
    (bernoulliDesignMeasure_exists_itemExclTests_lt_le hd hdn hf_mono hf_mem hf_lt hε hq hT)
    (((div_le_iff₀ hpos).mp hcond).trans (mul_le_of_le_one_right (by linarith [hε.1])
      ((measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq
        MeasureTheory.probReal_univ)))

/-! ### Theorem 1(a): combined Bernoulli decoding error guarantee -/

/-- Upper bound `min(Γ₁(q), Γ₂(q)) ≤ Γ(q)` across all `q ∈ (0, 1)` (`proof_of_algo_error.tex`). -/
theorem min_reqTestsRule_le_reqTests {f : ℕ → ℝ} {n d : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    min (reqTestsRule1 f n d ε q) (reqTestsRule2 f n d ε q) ≤ reqTests f n d ε q := by
  by_cases hq2 : q ≤ 1 / 2
  · exact (min_le_left _ _).trans (reqTestsRule1_le_reqTests hd hn hf_mono hf_mem hf_lt hε hq.1 hq2)
  · exact (min_le_right _ _).trans
      (reqTestsRule2_le_reqTests hd hn hf_mono hf_mem hf_lt hε (not_le.mp hq2) hq.2)

/-- **Theorem `thm:main`(a)** (`main_results.tex`, `proof_of_algo_error.tex`): for `1 ≤ d ≤ n`,
monotone `f : ℕ → [0, 1]` with `f 0 < f d`, `ε ∈ (0, 1)`, `q ∈ (0, 1)`, and
`T ≥ reqTests f n d ε q`, the combined Bernoulli decoder `bernoulliDecode` misidentifies the
defective set with probability at most `ε`. -/
theorem bernoulliDecode_error_le {f : ℕ → ℝ} {n d T : ℕ} {ε q : ℝ}
    (hd : 1 ≤ d) (hdn : d ≤ n) (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1)
    (hf_lt : f 0 < f d) (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hq : q ∈ Set.Ioo (0 : ℝ) 1)
    (hT : reqTests f n d ε q ≤ (T : ℝ)) :
    (bernoulliDesignMeasure f hf_mem n d T hdn q (Ioo_subset_Icc_self hq)).real
      {ω | bernoulliDecode f d q ω.2.1 ω.2.2 ≠ ω.1} ≤ ε := by
  by_cases hq2 : q ≤ 1 / 2
  · simp only [bernoulliDecode_of_le hq2]
    exact bernoulliDesignMeasure_decodeRule1_error_le hd hdn hf_mono hf_mem hf_lt hε hq
      ((reqTestsRule1_le_reqTests hd (hd.trans hdn) hf_mono hf_mem hf_lt hε hq.1 hq2).trans hT)
  · have hq_gt : 1 / 2 < q := not_le.mp hq2
    simp only [bernoulliDecode_of_gt hq_gt]
    exact bernoulliDesignMeasure_decodeRule2_error_le hd hdn hf_mono hf_mem hf_lt hε hq
      ((reqTestsRule2_le_reqTests hd (hd.trans hdn) hf_mono hf_mem hf_lt hε hq_gt hq.2).trans hT)

end Papers.arxiv_2102_10256
