module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit N. Kumar, "Bounds on Negative Binomial
   Approximation to Call Function", arXiv:2105.07191, https://arxiv.org/abs/2105.07191. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_07191.SteinMethod

/-!
# Non-Uniform Stein Bounds for Negative Binomial Call Approximation

This module formalizes Lemma 2.2 (`10:le3`) and Remark 2.1 (`10:re1`, `10:kk8`) of Amit N. Kumar,
*Bounds on Negative Binomial Approximation to Call Function*, proving the sharp casewise and
unified non-uniform upper bounds on `|Δ g_z(k)|` for `k ≥ 1` and `z > 1`.

## Main definitions

* `Papers.arxiv_2105_07191.nbNonuniformFactor`: the non-uniform Stein factor `ϑ_{r,p,z}`.

## Main results

* `Papers.arxiv_2105_07191.abs_fwdDiff_nbSteinSol_nonuniform`: casewise non-uniform bound on
  `|Δ g_z(k)|` (Lemma 2.2).
* `Papers.arxiv_2105_07191.abs_fwdDiff_nbSteinSol_le_nonuniformFactor`: unified non-uniform
  bound `|Δ g_z(k)| ≤ ϑ_{r,p,z}` for all `k ≥ 1` and `z > 1` (Remark 2.1).

## References

* Amit N. Kumar, *Bounds on Negative Binomial Approximation to Call Function*, Section 2.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2105_07191

private lemma rpow_eq_hpow (x y : ℝ) : Real.rpow x y = x ^ y := rfl

/-- The non-uniform Stein factor `ϑ_{r,p,z} = ((r + 1) / z)((1 + q⁻¹) p^{-(r+2)} - p^{-2})`. -/
@[expose]
def nbNonuniformFactor (r p z : ℝ) : ℝ :=
  ((r + 1) / z) * ((1 + (1 - p)⁻¹) * Real.rpow p (-(r + 2)) - Real.rpow p (-2))

/-- Unfolding lemma for `nbNonuniformFactor`. -/
theorem nbNonuniformFactor_def (r p z : ℝ) :
    nbNonuniformFactor r p z =
      ((r + 1) / z) * ((1 + (1 - p)⁻¹) * Real.rpow p (-(r + 2)) - Real.rpow p (-2)) :=
  rfl

/-! ### Lemma 2.2 and Remark 2.1: Non-uniform bounds on `|Δ g_z|` -/

private lemma steinTerm2_sub_le_of_ge {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz_pos : 0 < z) (hk : 1 ≤ k) (hkz : z ≤ (k : ℝ)) :
    steinTerm2 r p z k - steinTerm2 r p z (k + 1) ≤ (1 / z) * (Real.rpow p (-(r + 1)) - p⁻¹) := by
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpr_sub1 : 0 ≤ Real.rpow p (-r) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1.le (by linarith))
  have h2_nonneg := steinTerm2_nonneg (z := z) hr hp1 (by omega : 1 ≤ k + 1)
  have hzk : (1 : ℝ) / (k : ℝ) ≤ 1 / z := one_div_le_one_div_of_le hz_pos hkz
  have hw_k :
      steinTerm2 r p z k =
        (1 / (k : ℝ)) *
          ((∑' m : ℕ, pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 - p) ^ m) *
            nbCallExpectation r p z) := by
    have hfun :
        (fun m : ℕ ↦ steinTermWeight r p k m) =
        (fun m : ℕ ↦
          (1 / (k : ℝ)) * (pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 - p) ^ m)) := by
      funext m; rw [steinTermWeight_def]; ring
    rw [steinTerm2_def, tsum_mul_right, hfun, tsum_mul_left, mul_assoc]
  have hw_sum_le :
      (∑' m : ℕ, pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 - p) ^ m) ≤
        (Real.rpow p (-r) - 1) / (r * (1 - p)) := by
    have hsw :
        Summable (fun m : ℕ ↦ pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 - p) ^ m) :=
      (summable_ascPoch_ratio_mul_pow (a := r + (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))
        (by positivity) (by exact_mod_cast (by omega : (1 : ℕ) ≤ k + 1))
        hq_pos.le (by linarith) 0 0).congr fun m ↦ by simp only [add_zero, pochRatio_def]
    rw [hsw.tsum_eq_zero_add]; simp only [pochRatio_zero, pow_zero, mul_one]
    have hpoc := pochhammerTailBound_two hr hp0 hp1 hk
    have hpoc' :
        (∑' j : ℕ, pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1)) ≤
          (Real.rpow p (-r) - 1) / (r * (1 - p)) - 1 := by
      refine hpoc.trans_eq' ?_; exact tsum_congr fun j ↦ by rw [pochRatio_def]
    linarith
  have hprod_le :
      (∑' m : ℕ, pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 - p) ^ m) *
        nbCallExpectation r p z ≤ Real.rpow p (-(r + 1)) - p⁻¹ := by
    calc
      (∑' m : ℕ, pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) m * (1 - p) ^ m) *
          nbCallExpectation r p z ≤
        ((Real.rpow p (-r) - 1) / (r * (1 - p))) * (r * (1 - p) / p) :=
        mul_le_mul hw_sum_le (nbCallExpectation_le_uniform hr hp0 hp1 hz_pos.le)
          (nbCallExpectation_nonneg r p z) (by positivity)
      _ = Real.rpow p (-(r + 1)) - p⁻¹ := rpow_neg_r_sub_one_div (by linarith) hp0 hp1
  calc
    steinTerm2 r p z k - steinTerm2 r p z (k + 1) ≤ steinTerm2 r p z k := by linarith
    _ ≤ (1 / z) * (Real.rpow p (-(r + 1)) - p⁻¹) := by
      rw [hw_k]
      exact mul_le_mul hzk hprod_le
        (mul_nonneg (tsum_nonneg fun m ↦ mul_nonneg
          (pochRatio_nonneg (by positivity) (by positivity) m) (pow_nonneg hq_pos.le m))
          (nbCallExpectation_nonneg r p z)) (by positivity)

private lemma steinTail1_diff_bounds {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p) (hp1 : p < 1)
    (hz_pos : 0 < z) (hk : 1 ≤ k) (hkz : z ≤ (k : ℝ)) :
    0 ≤ steinTail1 r p k - steinTail1 r p (k + 1) ∧
      steinTail1 r p k - steinTail1 r p (k + 1) ≤ Real.rpow p (-(r + 1)) / z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hs_k :
      Summable (fun j : ℕ ↦ pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1)) :=
    ((summable_ascPoch_ratio_mul_pow (a := r + (k : ℝ)) (b := (k : ℝ))
      (by positivity) (by exact_mod_cast hk) hq_pos.le (by linarith) 1 1).mul_right
      (1 - p)).congr fun j ↦ by rw [pochRatio_def, mul_assoc, ← pow_succ]
  have hs_k1 :
      Summable (fun j : ℕ ↦
        pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1)) :=
    ((summable_ascPoch_ratio_mul_pow (a := r + ((k + 1 : ℕ) : ℝ))
      (b := ((k + 1 : ℕ) : ℝ)) (by positivity)
      (by exact_mod_cast (by omega : (1 : ℕ) ≤ k + 1)) hq_pos.le (by linarith) 1 1).mul_right
      (1 - p)).congr fun j ↦ by rw [pochRatio_def, mul_assoc, ← pow_succ]
  rw [steinTail1_def, steinTail1_def, ← hs_k.tsum_sub hs_k1]
  constructor
  · refine tsum_nonneg fun j ↦ ?_
    have hstep := ascPoch_shift_ratio_le (a := r) (by positivity) (m := k) (by omega) (j + 1)
    rw [← pochRatio_def, ← pochRatio_def] at hstep
    have := mul_le_mul_of_nonneg_right hstep (pow_nonneg hq_pos.le (j + 1))
    linarith
  · have hs_maj :
        Summable (fun j : ℕ ↦ (1 / z) *
          (r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) j * (1 - p) ^ (j + 1))) := by
      have h := (summable_ascPoch_ratio_mul_pow (a := r + ((k + 1 : ℕ) : ℝ))
        (b := ((k + 1 : ℕ) : ℝ)) (by positivity)
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ k + 1)) hq_pos.le (by linarith) 0 0).mul_right
        ((1 / z) * r * (1 - p))
      refine h.congr fun j ↦ ?_; simp only [add_zero]; rw [pochRatio_def, pow_succ]; ring
    have hterm_maj (j : ℕ) :
        (pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) -
          pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1)) ≤
          (1 / z) * (r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) j *
            (1 - p) ^ (j + 1)) := by
      have hnum2 : ascPoch (r + ((k + 1 : ℕ) : ℝ)) (j + 1) =
          ascPoch (r + ((k + 1 : ℕ) : ℝ)) j * (r + (k : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
        rw [ascPoch_succ_right]; push_cast; ring
      have hden1 : ascPoch (k : ℝ) (j + 1) = (k : ℝ) * ascPoch ((k + 1 : ℕ) : ℝ) j := by
        rw [ascPoch_succ_left]; push_cast; ring
      have hden2 : ascPoch ((k + 1 : ℕ) : ℝ) (j + 1) =
          ascPoch ((k + 1 : ℕ) : ℝ) j * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
        rw [ascPoch_succ_right]; push_cast; ring
      have hden_j_pos : 0 < ascPoch ((k + 1 : ℕ) : ℝ) j := ascPoch_pos (by positivity) j
      have hden_j_ne : ascPoch ((k + 1 : ℕ) : ℝ) j ≠ 0 := hden_j_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hkj_pos : (0 : ℝ) < (k : ℝ) + ((j + 1 : ℕ) : ℝ) := by positivity
      have hkj_ne : (k : ℝ) + ((j + 1 : ℕ) : ℝ) ≠ 0 := hkj_pos.ne'
      have halg :
          pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) -
            pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) =
          pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) j *
            (r * ((j + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)))) := by
        rw [pochRatio_def, pochRatio_def, pochRatio_def,
          ascPoch_succ_shift_num r k j, hnum2, hden1, hden2]
        field_simp; ring
      have hfrac_le :
          r * ((j + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + ((j + 1 : ℕ) : ℝ))) ≤ (1 / z) * r := by
        have hj_le : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) + ((j + 1 : ℕ) : ℝ) := by linarith
        have h1 :
            r * ((j + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + ((j + 1 : ℕ) : ℝ))) ≤
              r * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) / ((k : ℝ) * ((k : ℝ) + ((j + 1 : ℕ) : ℝ))) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hj_le (by positivity))
            (by positivity)
        have h2 :
            r * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)) /
              ((k : ℝ) * ((k : ℝ) + ((j + 1 : ℕ) : ℝ))) = (1 / (k : ℝ)) * r := by field_simp
        have h3 : (1 / (k : ℝ)) * r ≤ (1 / z) * r :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hz_pos hkz) (by positivity)
        linarith
      calc
        pochRatio (r + (k : ℝ)) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) -
            pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 - p) ^ (j + 1) =
          pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) j *
            (r * ((j + 1 : ℕ) : ℝ) / ((k : ℝ) * ((k : ℝ) + ((j + 1 : ℕ) : ℝ)))) *
            (1 - p) ^ (j + 1) := by rw [← sub_mul, halg]
        _ ≤ pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) j *
              ((1 / z) * r) * (1 - p) ^ (j + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfrac_le
            (pochRatio_nonneg (by positivity) (by positivity) j)) (pow_nonneg hq_pos.le (j + 1))
        _ = (1 / z) * (r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) j *
              (1 - p) ^ (j + 1)) := by ring
    have htsum_le := (hs_k.sub hs_k1).tsum_le_tsum hterm_maj hs_maj
    have hs_inner :
        Summable (fun x : ℕ ↦
          r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) x * (1 - p) ^ (x + 1)) := by
      have h := (summable_ascPoch_ratio_mul_pow (a := r + ((k + 1 : ℕ) : ℝ))
        (b := ((k + 1 : ℕ) : ℝ)) (by positivity)
        (by exact_mod_cast (by omega : (1 : ℕ) ≤ k + 1)) hq_pos.le (by linarith) 0 0).mul_right
        (r * (1 - p))
      exact h.congr fun x ↦ by simp only [add_zero]; rw [pochRatio_def, pow_succ]; ring
    have hmaj_split :
        (∑' x : ℕ,
          (1 / z) * (r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) x *
            (1 - p) ^ (x + 1))) =
        (1 / z) * (r * (1 - p) +
          ∑' i : ℕ,
            r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
              (1 - p) ^ (i + 1 + 1)) := by
      rw [tsum_mul_left, hs_inner.tsum_eq_zero_add]
      simp only [pochRatio_zero, mul_one, zero_add, pow_one]
    rw [hmaj_split] at htsum_le
    have hpoc3 := pochhammerTailBound_three hr hp0 hp1 hk
    have hpull_r :
        (∑' i : ℕ,
          r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
            (1 - p) ^ (i + 1 + 1)) =
        r * ∑' i : ℕ,
          pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
            (1 - p) ^ (i + 1 + 1) := by
      have hfun :
          (fun i : ℕ ↦
            r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
              (1 - p) ^ (i + 1 + 1)) =
          (fun i : ℕ ↦
            r * (pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
              (1 - p) ^ (i + 1 + 1))) := by funext i; ring
      rw [hfun, tsum_mul_left]
    have htail3 :
        (∑' i : ℕ,
          r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
            (1 - p) ^ (i + 1 + 1)) ≤
          r * ((Real.rpow p (-(r + 1)) - 1) / r - (1 - p)) := by
      rw [hpull_r]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have hcongr :
          (fun i : ℕ ↦
            pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
              (1 - p) ^ (i + 1 + 1)) =
          (fun i : ℕ ↦
            (ascPoch (r + (k : ℝ) + 1) (i + 1) / ascPoch ((k + 1 : ℕ) : ℝ) (i + 1)) *
              (1 - p) ^ (i + 2)) := by
        funext i
        have harg : r + ((k + 1 : ℕ) : ℝ) = r + (k : ℝ) + 1 := by push_cast; ring
        rw [pochRatio_def, harg]
      rw [hcongr]; exact hpoc3
    have hr_ne : r ≠ 0 := by linarith
    have hsub_le :
        r * (1 - p) +
            (∑' i : ℕ,
              r * pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 : ℕ) : ℝ) (i + 1) *
                (1 - p) ^ (i + 1 + 1)) ≤
          Real.rpow p (-(r + 1)) := by
      have h1 :
          r * (1 - p) + r * ((Real.rpow p (-(r + 1)) - 1) / r - (1 - p)) =
            Real.rpow p (-(r + 1)) - 1 := by field_simp; ring
      linarith
    exact htsum_le.trans ((mul_le_mul_of_nonneg_left hsub_le (by positivity)).trans_eq (by ring))

private lemma steinWeightSum_diff_bounds {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hz_pos : 0 < z) (hk : 1 ≤ k) (hkz : z ≤ (k : ℝ)) :
    0 ≤ z * (steinWeightSum r p k - steinWeightSum r p (k + 1)) ∧
      z * (steinWeightSum r p k - steinWeightSum r p (k + 1)) ≤ Real.rpow p (-(r + 1)) / z := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hs_wk := summable_steinWeight hr hp0 hp1 hk
  have hs_wk1 := summable_steinWeight hr hp0 hp1 (by omega : 1 ≤ k + 1)
  rw [steinWeightSum_def, steinWeightSum_def, ← hs_wk.tsum_sub hs_wk1]
  constructor
  · refine mul_nonneg hz_pos.le (tsum_nonneg fun m ↦ ?_)
    have hk_inv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ 1 / (k : ℝ) := by
      refine one_div_le_one_div_of_le hk_pos ?_; push_cast; linarith
    have hmul := mul_le_mul (ascPoch_shift_ratio_step hr hk m) hk_inv (by positivity)
      (pochRatio_nonneg (by positivity) (by positivity) m)
    rw [steinTermWeight_def, steinTermWeight_def]
    have := mul_le_mul_of_nonneg_right hmul (pow_nonneg hq_pos.le m)
    linarith
  · rw [(hs_wk.sub hs_wk1).tsum_eq_zero_add]
    have h0_le : z * ((1 / (k : ℝ)) - (1 / ((k + 1 : ℕ) : ℝ))) ≤ 1 / z := by
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdiff : z * ((1 / (k : ℝ)) - (1 / ((k + 1 : ℕ) : ℝ))) =
          z / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) := by field_simp; push_cast; ring
      rw [hdiff, div_le_div_iff₀ (by positivity) hz_pos]
      have hk_lt : z < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have hs_tail_lhs := (summable_nat_add_iff 1).mpr (hs_wk.sub hs_wk1)
    have hs_tail_rhs :
        Summable (fun j : ℕ ↦
          (1 / z) * (Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1))) :=
      (((summable_nat_add_iff 1).mpr (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one
        (r := r + 1) (x := 1 - p) (by rw [abs_of_pos hq_pos]; linarith)).summable)).mul_left
        (1 / z)
    have htail_le :
        z * (∑' j : ℕ, (steinTermWeight r p k (j + 1) - steinTermWeight r p (k + 1) (j + 1))) ≤
          ∑' j : ℕ, (1 / z) * (Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1)) := by
      rw [← tsum_mul_left]
      refine (hs_tail_lhs.mul_left z).tsum_le_tsum (fun j ↦ ?_) hs_tail_rhs
      have hnum2 : ascPoch (r + ((k + 1 : ℕ) : ℝ)) (j + 1) =
          ascPoch (r + ((k + 1 : ℕ) : ℝ)) j * (r + (k : ℝ) + ((j + 1 : ℕ) : ℝ)) := by
        rw [ascPoch_succ_right]; push_cast; ring
      have hden2 : ascPoch ((k + 1 + 1 : ℕ) : ℝ) (j + 1) =
          ascPoch ((k + 1 + 1 : ℕ) : ℝ) j * ((k : ℝ) + ((j + 2 : ℕ) : ℝ)) := by
        rw [ascPoch_succ_right]; push_cast; ring
      have hden_j_pos : 0 < ascPoch ((k + 1 + 1 : ℕ) : ℝ) j := ascPoch_pos (by positivity) j
      have hden_j_ne : ascPoch ((k + 1 + 1 : ℕ) : ℝ) j ≠ 0 := hden_j_pos.ne'
      have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
      have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hkj2_pos : (0 : ℝ) < (k : ℝ) + ((j + 2 : ℕ) : ℝ) := by positivity
      have hkj2_ne : (k : ℝ) + ((j + 2 : ℕ) : ℝ) ≠ 0 := hkj2_pos.ne'
      have halg :
          z * (pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 / (k : ℝ)) -
              pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 + 1 : ℕ) : ℝ) (j + 1) *
                (1 / ((k + 1 : ℕ) : ℝ))) =
            (z / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
              ((r * ((j + 2 : ℕ) : ℝ) + (k : ℝ)) / ((k : ℝ) + ((j + 2 : ℕ) : ℝ))) *
              pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 + 1 : ℕ) : ℝ) j := by
        rw [pochRatio_def, pochRatio_def, pochRatio_def,
          ascPoch_succ_shift_num r k j, hnum2, ascPoch_succ_shift_den k j, hden2]
        field_simp; push_cast; ring
      have hzk1_le : z / ((k : ℝ) * ((k + 1 : ℕ) : ℝ)) ≤ 1 / z := by
        rw [div_le_div_iff₀ (by positivity) hz_pos]
        have hk_lt : z < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
        nlinarith
      have hlin_le :
          (r * ((j + 2 : ℕ) : ℝ) + (k : ℝ)) / ((k : ℝ) + ((j + 2 : ℕ) : ℝ)) ≤
            r + ((j + 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ hkj2_pos]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j]
      have hmc_eq :
          (r + ((j + 1 : ℕ) : ℝ)) * pochRatio (r + ((1 : ℕ) : ℝ)) ((1 + 1 : ℕ) : ℝ) j =
            Ring.multichoose (r + 1) (j + 1) := by
        have hnum : ascPoch (r + ((1 : ℕ) : ℝ)) j * (r + ((j + 1 : ℕ) : ℝ)) =
            ascPoch (r + 1) (j + 1) := by
          rw [ascPoch_succ_right]; push_cast; ring
        rw [pochRatio_def, multichoose_eq_ascPoch_div_factorial, ← hnum]
        norm_num; rw [ascPoch_two_eq_factorial j]; field_simp
      have hprod2 :
          (z / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
              ((r * ((j + 2 : ℕ) : ℝ) + (k : ℝ)) / ((k : ℝ) + ((j + 2 : ℕ) : ℝ))) ≤
            (1 / z) * (r + ((j + 1 : ℕ) : ℝ)) :=
        mul_le_mul hzk1_le hlin_le (by positivity) (by positivity)
      calc
        z * (steinTermWeight r p k (j + 1) - steinTermWeight r p (k + 1) (j + 1)) =
          (z * (pochRatio (r + (k : ℝ)) ((k + 1 : ℕ) : ℝ) (j + 1) * (1 / (k : ℝ)) -
              pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 + 1 : ℕ) : ℝ) (j + 1) *
                (1 / ((k + 1 : ℕ) : ℝ)))) * (1 - p) ^ (j + 1) := by
          rw [steinTermWeight_def, steinTermWeight_def]; ring
        _ ≤ ((1 / z) * (r + ((j + 1 : ℕ) : ℝ)) *
              pochRatio (r + ((1 : ℕ) : ℝ)) ((1 + 1 : ℕ) : ℝ) j) * (1 - p) ^ (j + 1) := by
          rw [halg]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq_pos.le (j + 1))
          calc
            (z / ((k : ℝ) * ((k + 1 : ℕ) : ℝ))) *
                ((r * ((j + 2 : ℕ) : ℝ) + (k : ℝ)) / ((k : ℝ) + ((j + 2 : ℕ) : ℝ))) *
                pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 + 1 : ℕ) : ℝ) j ≤
              ((1 / z) * (r + ((j + 1 : ℕ) : ℝ))) *
                pochRatio (r + ((k + 1 : ℕ) : ℝ)) ((k + 1 + 1 : ℕ) : ℝ) j :=
              mul_le_mul_of_nonneg_right hprod2
                (pochRatio_nonneg (by positivity) (by positivity) j)
            _ ≤ ((1 / z) * (r + ((j + 1 : ℕ) : ℝ))) *
                pochRatio (r + ((1 : ℕ) : ℝ)) ((1 + 1 : ℕ) : ℝ) j :=
              mul_le_mul_of_nonneg_left (ascPoch_shift_ratio_le_one hr (k + 1) (by omega) j)
                (by positivity)
        _ = (1 / z) * (Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1)) := by
          rw [← hmc_eq]; ring
    have hpoc1 : ∑' j : ℕ, Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1) ≤
        Real.rpow p (-(r + 1)) - 1 := by
      have h := pochhammerTailBound_one hr hp0 hp1 (k := 1) le_rfl
      have hcongr :
          (fun j : ℕ ↦ (ascPoch (r + ((1 : ℕ) : ℝ)) (j + 1) / ascPoch ((1 : ℕ) : ℝ) (j + 1)) *
            (1 - p) ^ (j + 1)) =
          (fun j : ℕ ↦ Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1)) := by
        funext j
        rw [Nat.cast_one, ascPoch_one_eq_factorial, multichoose_eq_ascPoch_div_factorial]
      rwa [hcongr] at h
    have htsum_rhs :
        (∑' j : ℕ, (1 / z) * (Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1))) =
        (1 / z) * ∑' j : ℕ, Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1) := tsum_mul_left
    simp only [steinTermWeight_zero]; rw [mul_add]; rw [htsum_rhs] at htail_le
    have h2 : (1 / z) * ∑' j : ℕ, Ring.multichoose (r + 1) (j + 1) * (1 - p) ^ (j + 1) ≤
        (1 / z) * (Real.rpow p (-(r + 1)) - 1) := mul_le_mul_of_nonneg_left hpoc1 (by positivity)
    have hsum_end : 1 / z + (1 / z) * (Real.rpow p (-(r + 1)) - 1) =
        Real.rpow p (-(r + 1)) / z := by ring
    linarith

private lemma abs_fwdDiff_nbSteinSol_of_ge {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hz : 1 < z) (hkz : z ≤ (k : ℝ)) :
    |fwdDiff (nbSteinSol r p z) k| ≤ (1 / z) * (2 * Real.rpow p (-(r + 1)) - p⁻¹) := by
  have hk : 1 ≤ k := by
    by_contra h0; have : k = 0 := by omega
    subst this; simp at hkz; linarith
  have hz_pos : 0 < z := by linarith
  rw [fwdDiff_nbSteinSol_eq hr hp0 hp1 hz_pos.le hk]
  have hA2_nonneg : 0 ≤ steinTerm2 r p z k - steinTerm2 r p z (k + 1) :=
    sub_nonneg.mpr (steinTerm2_antitone_step hr hp0 hp1 hk)
  have hA2_le := steinTerm2_sub_le_of_ge hr hp0 hp1 hz_pos hk hkz
  have hzk1 : z ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [steinTerm1_of_ge hr hp0 hp1 hk hkz, steinTerm1_of_ge hr hp0 hp1 (by omega) hzk1]
  have hU1 := steinTail1_diff_bounds hr hp0 hp1 hz_pos hk hkz
  have hU2 := steinWeightSum_diff_bounds hr hp0 hp1 hz_pos hk hkz
  have hA1_abs : |(steinTail1 r p k - steinTail1 r p (k + 1)) -
      z * (steinWeightSum r p k - steinWeightSum r p (k + 1))| ≤
      Real.rpow p (-(r + 1)) / z := by
    rw [abs_le]; constructor <;> linarith [hU1.1, hU1.2, hU2.1, hU2.2]
  have hdiff_eq : ((1 + steinTail1 r p k) - z * steinWeightSum r p k) -
      ((1 + steinTail1 r p (k + 1)) - z * steinWeightSum r p (k + 1)) =
      (steinTail1 r p k - steinTail1 r p (k + 1)) -
        z * (steinWeightSum r p k - steinWeightSum r p (k + 1)) := by ring
  rw [hdiff_eq]
  calc
    |((steinTail1 r p k - steinTail1 r p (k + 1)) -
        z * (steinWeightSum r p k - steinWeightSum r p (k + 1))) +
        (steinTerm2 r p z (k + 1) - steinTerm2 r p z k)| ≤
      |(steinTail1 r p k - steinTail1 r p (k + 1)) -
        z * (steinWeightSum r p k - steinWeightSum r p (k + 1))| +
        |steinTerm2 r p z (k + 1) - steinTerm2 r p z k| := abs_add_le _ _
    _ ≤ Real.rpow p (-(r + 1)) / z + (1 / z) * (Real.rpow p (-(r + 1)) - p⁻¹) := by
      rw [abs_sub_comm (steinTerm2 r p z (k + 1)), abs_of_nonneg hA2_nonneg]
      exact add_le_add hA1_abs hA2_le
    _ = (1 / z) * (2 * Real.rpow p (-(r + 1)) - p⁻¹) := by ring

private lemma steinTerm1_diff_term_eq {r p z : ℝ} {k : ℕ} (hr : 0 < r) (hk : 1 ≤ k) (m : ℕ) :
    (steinTermWeight r p k m * ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) -
      steinTermWeight r p (k + 1) m * ProbabilityTheory.callPayoff z ((k + 1 + m : ℕ) : ℝ)) =
    (ascPoch (r + (k : ℝ)) m /
        ((k : ℝ) * (r + (k : ℝ)) * ascPoch ((k + 1 : ℕ) : ℝ) (m + 1))) * (1 - p) ^ m *
      ((r + (k : ℝ)) * ((k + m + 1 : ℕ) : ℝ) * ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) -
        (k : ℝ) * (r + ((k + m : ℕ) : ℝ)) *
          ProbabilityTheory.callPayoff z ((k + m + 1 : ℕ) : ℝ)) := by
  have hnum_right : ascPoch (r + (k : ℝ)) (m + 1) =
      ascPoch (r + (k : ℝ)) m * (r + ((k + m : ℕ) : ℝ)) := by
    rw [ascPoch_succ_right]; push_cast; ring
  have hden_right : ascPoch ((k + 1 : ℕ) : ℝ) (m + 1) =
      ascPoch ((k + 1 : ℕ) : ℝ) m * ((k + m + 1 : ℕ) : ℝ) := by
    rw [ascPoch_succ_right]; push_cast; ring
  have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hrk_ne : r + (k : ℝ) ≠ 0 := by positivity
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hkm1_ne : ((k + m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hd1_ne : ascPoch ((k + 1 : ℕ) : ℝ) m ≠ 0 := (ascPoch_pos (by positivity) m).ne'
  have hd2_ne : ascPoch ((k + 1 + 1 : ℕ) : ℝ) m ≠ 0 := (ascPoch_pos (by positivity) m).ne'
  have hidx : k + 1 + m = k + m + 1 := by omega
  rw [hidx, steinTermWeight_def, steinTermWeight_def, pochRatio_def, pochRatio_def]
  calc
    (ascPoch (r + (k : ℝ)) m / ascPoch ((k + 1 : ℕ) : ℝ) m * (1 / (k : ℝ)) * (1 - p) ^ m) *
        ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) -
      (ascPoch (r + ((k + 1 : ℕ) : ℝ)) m / ascPoch ((k + 1 + 1 : ℕ) : ℝ) m *
        (1 / ((k + 1 : ℕ) : ℝ)) * (1 - p) ^ m) *
        ProbabilityTheory.callPayoff z ((k + m + 1 : ℕ) : ℝ) =
      (ascPoch (r + (k : ℝ)) m * (r + (k : ℝ)) * ((k + m + 1 : ℕ) : ℝ) /
          ((k : ℝ) * (r + (k : ℝ)) *
            (ascPoch ((k + 1 : ℕ) : ℝ) m * ((k + m + 1 : ℕ) : ℝ)))) *
        (1 - p) ^ m * ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) -
      ((k : ℝ) * ((r + (k : ℝ)) * ascPoch (r + ((k + 1 : ℕ) : ℝ)) m) /
          ((k : ℝ) * (r + (k : ℝ)) *
            (((k + 1 : ℕ) : ℝ) * ascPoch ((k + 1 + 1 : ℕ) : ℝ) m))) *
        (1 - p) ^ m * ProbabilityTheory.callPayoff z ((k + m + 1 : ℕ) : ℝ) := by
      congr 1 <;> [ (congr 1; field_simp) ; (congr 1; field_simp) ]
    _ = (ascPoch (r + (k : ℝ)) m /
          ((k : ℝ) * (r + (k : ℝ)) * ascPoch ((k + 1 : ℕ) : ℝ) (m + 1))) * (1 - p) ^ m *
        ((r + (k : ℝ)) * ((k + m + 1 : ℕ) : ℝ) *
            ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) -
          (k : ℝ) * (r + ((k + m : ℕ) : ℝ)) *
            ProbabilityTheory.callPayoff z ((k + m + 1 : ℕ) : ℝ)) := by
      rw [← ascPoch_succ_shift_num r k m, hnum_right, ← ascPoch_succ_shift_den k m, ← hden_right]
      ring

private lemma abs_steinTerm1_diff_of_lt {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hz : 1 < z) (hk : 1 ≤ k) (hkz : (k : ℝ) < z) :
    |steinTerm1 r p z k - steinTerm1 r p z (k + 1)| ≤
      if 2 ≤ k then Real.rpow p (-(r + 2)) / ((1 - p) * z)
      else ((r + 1) * Real.rpow p (-(r + 2))) / z := by
  have hz_pos : 0 < z := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hs_k := summable_steinTerm1 hr hp0 hp1 hz_pos.le hk
  have hs_k1 := summable_steinTerm1 hr hp0 hp1 hz_pos.le (by omega : 1 ≤ k + 1)
  rw [steinTerm1_def, steinTerm1_def, ← hs_k.tsum_sub hs_k1]
  simp_rw [steinTerm1_diff_term_eq (by linarith : 0 < r) hk]
  set f : ℕ → ℝ := fun m ↦
    (ascPoch (r + (k : ℝ)) m /
        ((k : ℝ) * (r + (k : ℝ)) * ascPoch ((k + 1 : ℕ) : ℝ) (m + 1))) *
      (1 - p) ^ m *
      ((r + (k : ℝ)) * ((k + m + 1 : ℕ) : ℝ) *
          ProbabilityTheory.callPayoff z ((k + m : ℕ) : ℝ) -
        (k : ℝ) * (r + ((k + m : ℕ) : ℝ)) *
          ProbabilityTheory.callPayoff z ((k + m + 1 : ℕ) : ℝ))
  have hf_sum : Summable f :=
    (hs_k.sub hs_k1).congr fun m ↦ steinTerm1_diff_term_eq (by linarith) hk m
  have hf0_bound : |f 0| ≤ 1 / z := by
    dsimp [f]
    simp only [ascPoch_zero, pow_zero, mul_one, ascPoch_one]
    rw [ProbabilityTheory.callPayoff_of_le hkz.le]
    simp only [mul_zero, zero_sub]
    have hrk_ne : r + (k : ℝ) ≠ 0 := by positivity
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := hk1_pos.ne'
    have hcoeff :
        1 / ((k : ℝ) * (r + (k : ℝ)) * ((k + 1 : ℕ) : ℝ)) *
            ((k : ℝ) * (r + (k : ℝ)) * ProbabilityTheory.callPayoff z ((k + 1 : ℕ) : ℝ)) =
          ProbabilityTheory.callPayoff z ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) := by field_simp
    have hcall_nonneg := ProbabilityTheory.callPayoff_nonneg z ((k + 1 : ℕ) : ℝ)
    rw [abs_mul, abs_of_nonneg (by positivity), abs_neg, abs_of_nonneg (by positivity), hcoeff]
    by_cases hk1z : ((k + 1 : ℕ) : ℝ) ≤ z
    · rw [ProbabilityTheory.callPayoff_of_le hk1z, zero_div]; positivity
    · push Not at hk1z
      rw [ProbabilityTheory.callPayoff_of_ge hk1z.le, div_le_div_iff₀ hk1_pos hz_pos]
      have hsub1 : ((k + 1 : ℕ) : ℝ) - z ≤ 1 := by push_cast; linarith
      nlinarith
  have hfj_bound (j : ℕ) :
      |f (j + 1)| ≤
        ((r + 1) / z) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) := by
    dsimp [f]
    set P0 : ℝ := ascPoch (r + (k : ℝ)) (j + 1) /
      ((k : ℝ) * (r + (k : ℝ)) * ascPoch ((k + 1 : ℕ) : ℝ) (j + 2))
    have hP0_nonneg : 0 ≤ P0 := div_nonneg (ascPoch_pos (by positivity) (j + 1)).le
      (mul_nonneg (by positivity) (ascPoch_pos (by positivity) (j + 2)).le)
    have hpre_nonneg : 0 ≤ P0 * (1 - p) ^ (j + 1) :=
      mul_nonneg hP0_nonneg (pow_nonneg hq_pos.le (j + 1))
    rw [abs_mul, abs_of_nonneg hpre_nonneg]
    set n : ℕ := k + (j + 1)
    have hn_gt_k : k < n := by omega
    have hden_cancel := ascPoch_nat_denom_cancel2 k j
    have hnum_cancel := ascPoch_shift_num_cancel r k j
    by_cases hn1z : ((n + 1 : ℕ) : ℝ) ≤ z
    · have hnz : (n : ℝ) ≤ z := by push_cast at hn1z; linarith
      rw [ProbabilityTheory.callPayoff_of_le hnz, ProbabilityTheory.callPayoff_of_le hn1z]
      simp only [mul_zero, sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity)
        (pochRatio_nonneg (by positivity) hk_pos (j + 1))) (pow_nonneg hq_pos.le (j + 1))
    · push Not at hn1z
      have hrk_ne : r + (k : ℝ) ≠ 0 := by positivity
      have hdenk_ne : ascPoch (k : ℝ) (j + 1) ≠ 0 := (ascPoch_pos hk_pos (j + 1)).ne'
      have hn_ne : (n : ℝ) ≠ 0 := by positivity
      have hn1_ne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hP0_id :
          P0 * ((r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ)) =
            (1 / (n : ℝ)) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) := by
        dsimp [P0]; rw [pochRatio_def]
        calc
          (ascPoch (r + (k : ℝ)) (j + 1) /
              ((k : ℝ) * (r + (k : ℝ)) * ascPoch ((k + 1 : ℕ) : ℝ) (j + 2))) *
            ((r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ)) =
            ((ascPoch (r + (k : ℝ)) (j + 1) * (r + (n : ℝ))) * ((n + 1 : ℕ) : ℝ)) /
              ((r + (k : ℝ)) * ((k : ℝ) * ascPoch ((k + 1 : ℕ) : ℝ) (j + 2))) := by field_simp
          _ = (((r + (k : ℝ)) * ascPoch (r + (k : ℝ) + 1) (j + 1)) * ((n + 1 : ℕ) : ℝ)) /
              ((r + (k : ℝ)) * (ascPoch (k : ℝ) (j + 1) * (n : ℝ) * ((n + 1 : ℕ) : ℝ))) := by
              rw [hnum_cancel, hden_cancel]
          _ = (1 / (n : ℝ)) *
              (ascPoch (r + (k : ℝ) + 1) (j + 1) / ascPoch (k : ℝ) (j + 1)) := by field_simp
      by_cases hnz : (n : ℝ) ≤ z
      · rw [ProbabilityTheory.callPayoff_of_le hnz, ProbabilityTheory.callPayoff_of_ge hn1z.le]
        simp only [mul_zero, zero_sub, abs_neg]
        have hpos_br : 0 ≤ (k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z) := by
          have : 0 ≤ ((n + 1 : ℕ) : ℝ) - z := by linarith
          positivity
        rw [abs_of_nonneg hpos_br]
        have hsub1 : ((n + 1 : ℕ) : ℝ) - z ≤ 1 := by push_cast; linarith
        have hzk_lt : z < (n : ℝ) * ((n + 1 : ℕ) : ℝ) / (k : ℝ) := by
          rw [lt_div_iff₀ hk_pos]
          have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hn_gt_k
          nlinarith
        have hfactor_le :
            ((k : ℝ) * (((n + 1 : ℕ) : ℝ) - z)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) ≤
              (r + 1) / z := by
          rw [div_le_div_iff₀ (by positivity) hz_pos]
          have h1 : (k : ℝ) * (((n + 1 : ℕ) : ℝ) - z) * z ≤ (k : ℝ) * z := by
            have : (((n + 1 : ℕ) : ℝ) - z) * z ≤ 1 * z :=
              mul_le_mul_of_nonneg_right hsub1 hz_pos.le
            nlinarith [mul_le_mul_of_nonneg_left this hk_pos.le]
          have h2 : (k : ℝ) * z ≤ (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by
            rw [lt_div_iff₀ hk_pos] at hzk_lt; linarith
          have h3 : (n : ℝ) * ((n + 1 : ℕ) : ℝ) ≤ (r + 1) * ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
            have hnn1_pos : 0 < (n : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
            nlinarith
          linarith
        have hrewrite :
            P0 * ((k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z)) =
              (((k : ℝ) * (((n + 1 : ℕ) : ℝ) - z)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) *
                pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) := by
          calc
            P0 * ((k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z)) =
              (P0 * ((r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ))) *
                ((k : ℝ) * (((n + 1 : ℕ) : ℝ) - z) / ((n + 1 : ℕ) : ℝ)) := by field_simp
            _ = (((k : ℝ) * (((n + 1 : ℕ) : ℝ) - z)) / ((n : ℝ) * ((n + 1 : ℕ) : ℝ))) *
                pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) := by rw [hP0_id]; ring
        calc
          P0 * (1 - p) ^ (j + 1) * ((k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z)) =
            (P0 * ((k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z))) * (1 - p) ^ (j + 1) := by
            ring
          _ ≤ ((r + 1) / z) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) *
              (1 - p) ^ (j + 1) := by
            rw [hrewrite]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfactor_le
              (pochRatio_nonneg (by positivity) hk_pos (j + 1))) (pow_nonneg hq_pos.le (j + 1))
      · push Not at hnz
        rw [ProbabilityTheory.callPayoff_of_ge hnz.le, ProbabilityTheory.callPayoff_of_ge hn1z.le]
        have hbr_le :
            |(r + (k : ℝ)) * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) - z) -
              (k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z)| ≤
            (r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
          have hid :
              (r + (k : ℝ)) * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) - z) -
                (k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z) =
              r * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) -
                (r * ((n : ℝ) - (k : ℝ)) + (k : ℝ) + r) * z := by push_cast; ring
          rw [hid, abs_le]
          have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_of_lt hn_gt_k
          have hA_nonneg : 0 ≤ r * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) := by
            have : 0 ≤ (n : ℝ) - (k : ℝ) := (by linarith); positivity
          have hB_nonneg : 0 ≤ (r * ((n : ℝ) - (k : ℝ)) + (k : ℝ) + r) * z := by
            have : 0 ≤ (n : ℝ) - (k : ℝ) := (by linarith); positivity
          have hA_le : r * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) ≤
              (r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
            have h1 : r * ((n : ℝ) - (k : ℝ)) ≤ (r + 1) * (r + (n : ℝ)) := by nlinarith
            calc
              r * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)) =
                (r * ((n : ℝ) - (k : ℝ))) * ((n + 1 : ℕ) : ℝ) := by ring
              _ ≤ ((r + 1) * (r + (n : ℝ))) * ((n + 1 : ℕ) : ℝ) :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
          have hB_le : (r * ((n : ℝ) - (k : ℝ)) + (k : ℝ) + r) * z ≤
              (r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
            have h1 : r * ((n : ℝ) - (k : ℝ)) + (k : ℝ) + r ≤ r * (n : ℝ) + r := by nlinarith
            have h2 : (r * (n : ℝ) + r) * z ≤ (r * (n : ℝ) + r) * (n : ℝ) :=
              mul_le_mul_of_nonneg_left hnz.le (by positivity)
            have h3 : (r * (n : ℝ) + r) * (n : ℝ) ≤
                (r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ) := by
              have hn_le_n1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
              have hquad : r * (n : ℝ) + r ≤ (r + 1) * (r + (n : ℝ)) := by nlinarith
              exact mul_le_mul hquad hn_le_n1 (by positivity) (by positivity)
            linarith [mul_le_mul_of_nonneg_right h1 hz_pos.le]
          constructor <;> linarith
        have hrewrite :
            P0 * ((r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ)) =
              ((r + 1) / (n : ℝ)) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) := by
          calc
            P0 * ((r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ)) =
              (r + 1) * (P0 * ((r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ))) := by ring
            _ = ((r + 1) / (n : ℝ)) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) := by
              rw [hP0_id]; ring
        have hzn_le : (r + 1) / (n : ℝ) ≤ (r + 1) / z :=
          div_le_div_of_nonneg_left (by positivity) hz_pos hnz.le
        calc
          P0 * (1 - p) ^ (j + 1) *
              |(r + (k : ℝ)) * ((n + 1 : ℕ) : ℝ) * ((n : ℝ) - z) -
                (k : ℝ) * (r + (n : ℝ)) * (((n + 1 : ℕ) : ℝ) - z)| ≤
            P0 * (1 - p) ^ (j + 1) * ((r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbr_le hpre_nonneg
          _ = (P0 * ((r + 1) * (r + (n : ℝ)) * ((n + 1 : ℕ) : ℝ))) * (1 - p) ^ (j + 1) := by ring
          _ ≤ ((r + 1) / z) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) *
              (1 - p) ^ (j + 1) := by
            rw [hrewrite]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzn_le
              (pochRatio_nonneg (by positivity) hk_pos (j + 1))) (pow_nonneg hq_pos.le (j + 1))
  have hmaj_sum :
      Summable (fun j : ℕ ↦
        ((r + 1) / z) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1)) :=
    ((summable_ascPoch_ratio_mul_pow (a := r + (k : ℝ) + 1) (b := (k : ℝ))
      (by positivity) (by exact_mod_cast hk) hq_pos.le (by linarith) 1 1).mul_right
      (((r + 1) / z) * (1 - p))).congr fun j ↦ by rw [pochRatio_def, pow_succ]; ring
  set T := ∑' j : ℕ, pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1)
  have habs_sum : |∑' m : ℕ, f m| ≤ 1 / z + ((r + 1) / z) * T := by
    calc
      |∑' m : ℕ, f m| ≤ ∑' m : ℕ, |f m| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hf_sum.norm
      _ = |f 0| + ∑' j : ℕ, |f (j + 1)| := hf_sum.norm.tsum_eq_zero_add
      _ ≤ 1 / z + ∑' j : ℕ,
            ((r + 1) / z) * pochRatio (r + (k : ℝ) + 1) (k : ℝ) (j + 1) * (1 - p) ^ (j + 1) :=
        add_le_add hf0_bound (((summable_nat_add_iff 1).mpr hf_sum.norm).tsum_le_tsum
          hfj_bound hmaj_sum)
      _ = 1 / z + ((r + 1) / z) * T := by
        dsimp [T]; rw [← tsum_mul_left]; congr 1; exact tsum_congr fun j ↦ by ring
  split_ifs with hk2
  · have hpoc4 := pochhammerTailBound_four hr hp0 hp1 hk2
    have hpoc4' : T ≤ (Real.rpow p (-(r + 2)) - 1) / ((r + 1) * (1 - p)) - 1 := by
      refine hpoc4.trans_eq' ?_; dsimp [T]
      exact tsum_congr fun j ↦ by rw [pochRatio_def]
    have h1 : ((r + 1) / z) * T ≤
        ((r + 1) / z) * ((Real.rpow p (-(r + 2)) - 1) / ((r + 1) * (1 - p)) - 1) :=
      mul_le_mul_of_nonneg_left hpoc4' (by positivity)
    have hr1_ne : r + 1 ≠ 0 := by linarith
    have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
    have hz_ne : z ≠ 0 := hz_pos.ne'
    have hident :
        1 / z + ((r + 1) / z) * ((Real.rpow p (-(r + 2)) - 1) / ((r + 1) * (1 - p)) - 1) =
          Real.rpow p (-(r + 2)) / ((1 - p) * z) - 1 / ((1 - p) * z) - r / z := by field_simp; ring
    have hneg1 : 0 ≤ 1 / ((1 - p) * z) := by positivity
    have hneg2 : 0 ≤ r / z := by positivity
    linarith
  · have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    have hpoc1 : T ≤ Real.rpow p (-(r + 2)) - 1 := by
      have h := pochhammerTailBound_one (r := r + 1) (by linarith) hp0 hp1 (k := 1) le_rfl
      have harg : r + 1 + 1 = r + 2 := by ring
      have harg' : r + ((1 : ℕ) : ℝ) + 1 = r + 1 + ((1 : ℕ) : ℝ) := by push_cast; ring
      rw [harg] at h; dsimp [T]; rw [harg']
      refine h.trans_eq' ?_; exact tsum_congr fun j ↦ by rw [pochRatio_def]
    have h1 : ((r + 1) / z) * T ≤ ((r + 1) / z) * (Real.rpow p (-(r + 2)) - 1) :=
      mul_le_mul_of_nonneg_left hpoc1 (by positivity)
    have hident :
        1 / z + ((r + 1) / z) * (Real.rpow p (-(r + 2)) - 1) =
          ((r + 1) * Real.rpow p (-(r + 2))) / z - r / z := by ring
    have hr_z_nonneg : 0 ≤ r / z := by positivity
    linarith

private lemma rpow_neg_r_sub_two_div {r p : ℝ} (hp0 : 0 < p) :
    (Real.rpow p (-r) - 1) / p ^ 2 = Real.rpow p (-(r + 2)) - Real.rpow p (-2) := by
  have hp_ne : p ≠ 0 := hp0.ne'
  rw [rpow_eq_hpow p (-r), rpow_eq_hpow p (-(r + 2)), rpow_eq_hpow p (-2)]
  have h1 : p ^ (-(r + 2)) = p ^ (-r) * (p ^ 2)⁻¹ := by
    have harg : -(r + 2) = (-r) + (-2) := by ring
    rw [harg, Real.rpow_add hp0 (-r) (-2)]
    congr 1
    have h2 : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [h2, Real.rpow_neg hp0.le (2 : ℕ), Real.rpow_natCast]
  have h2 : p ^ (-2 : ℝ) = (p ^ 2)⁻¹ := by
    have h2' : (-2 : ℝ) = -((2 : ℕ) : ℝ) := by norm_num
    rw [h2', Real.rpow_neg hp0.le (2 : ℕ), Real.rpow_natCast]
  rw [h1, h2]; field_simp

private lemma abs_fwdDiff_nbSteinSol_of_lt {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hz : 1 < z) (hk : 1 ≤ k) (hkz : (k : ℝ) < z) :
    |fwdDiff (nbSteinSol r p z) k| ≤
      if 2 ≤ k then (1 / z) * ((1 + (1 - p)⁻¹) * Real.rpow p (-(r + 2)) - Real.rpow p (-2))
      else ((r + 1) / z) * (2 * Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
  have hz_pos : 0 < z := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hpr_sub1_nonneg : 0 ≤ Real.rpow p (-r) - 1 :=
    sub_nonneg.mpr (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp0 hp1.le (by linarith))
  rw [fwdDiff_nbSteinSol_eq hr hp0 hp1 hz_pos.le hk]
  have hA1 := abs_steinTerm1_diff_of_lt hr hp0 hp1 hz hk hkz
  have hA2_nonneg : 0 ≤ steinTerm2 r p z k - steinTerm2 r p z (k + 1) :=
    sub_nonneg.mpr (steinTerm2_antitone_step hr hp0 hp1 hk)
  have hpow_rel := rpow_neg_r_sub_two_div (r := r) hp0
  split_ifs with hk2
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hk2 hn)] at hA1
    have hA2_le :
        steinTerm2 r p z k - steinTerm2 r p z (k + 1) ≤
          (1 / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
      have h2_nonneg := steinTerm2_nonneg (z := z) hr hp1 (by omega : 1 ≤ k + 1)
      have hwk_le : steinWeightSum r p k ≤
          (Real.rpow p (-r) - 1) / (r * (r + 1) * (1 - p) ^ 2) := by
        rw [steinWeightSum_def, (summable_steinWeight hr hp0 hp1 hk).tsum_eq_zero_add]
        simp only [steinTermWeight_zero, one_div]
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have hinv_le : (k : ℝ)⁻¹ ≤ 1 / 2 := by
          rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hk_ge2
        have hpoc5 := pochhammerTailBound_five hr hp0 hp1 hk2
        have htail_congr :
            (∑' j : ℕ, steinTermWeight r p k (j + 1)) =
            ∑' j : ℕ,
              (ascPoch (r + (k : ℝ)) (j + 1) / ascPoch (k : ℝ) (j + 2)) * (1 - p) ^ (j + 1) := by
          refine tsum_congr fun j ↦ ?_
          have hden : (k : ℝ) * ascPoch ((k + 1 : ℕ) : ℝ) (j + 1) = ascPoch (k : ℝ) (j + 2) := by
            rw [ascPoch_succ_left (k : ℝ) (j + 1)]; congr 2; push_cast; ring
          have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
          have hd1_ne : ascPoch ((k + 1 : ℕ) : ℝ) (j + 1) ≠ 0 :=
            (ascPoch_pos (by positivity) (j + 1)).ne'
          have hd2_ne : ascPoch (k : ℝ) (j + 2) ≠ 0 :=
            (ascPoch_pos (by exact_mod_cast (by omega : 0 < k)) (j + 2)).ne'
          rw [steinTermWeight_def, pochRatio_def]
          calc
            (ascPoch (r + (k : ℝ)) (j + 1) / ascPoch ((k + 1 : ℕ) : ℝ) (j + 1)) *
                (1 / (k : ℝ)) * (1 - p) ^ (j + 1) =
              (ascPoch (r + (k : ℝ)) (j + 1) * (1 - p) ^ (j + 1)) /
                ((k : ℝ) * ascPoch ((k + 1 : ℕ) : ℝ) (j + 1)) := by field_simp
            _ = (ascPoch (r + (k : ℝ)) (j + 1) / ascPoch (k : ℝ) (j + 2)) * (1 - p) ^ (j + 1) := by
              rw [hden]; field_simp
        rw [htail_congr]; linarith
      have hterm2_le :
          steinTerm2 r p z k ≤ (1 / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
        rw [steinTerm2_def, tsum_mul_right, ← steinWeightSum_def]
        calc
          steinWeightSum r p k * nbCallExpectation r p z ≤
            ((Real.rpow p (-r) - 1) / (r * (r + 1) * (1 - p) ^ 2)) *
              (r * (r + 1) * (1 - p) ^ 2 / (z * p ^ 2)) :=
            mul_le_mul hwk_le (nbCallExpectation_le_nonuniform hr hp0 hp1 hz)
              (nbCallExpectation_nonneg r p z) (by positivity)
          _ = (1 / z) * ((Real.rpow p (-r) - 1) / p ^ 2) := by
            have hr_ne : r ≠ 0 := by linarith
            have hr1_ne : r + 1 ≠ 0 := by linarith
            have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
            field_simp
          _ = (1 / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by rw [hpow_rel]
      linarith
    calc
      |(steinTerm1 r p z k - steinTerm1 r p z (k + 1)) +
          (steinTerm2 r p z (k + 1) - steinTerm2 r p z k)| ≤
        |steinTerm1 r p z k - steinTerm1 r p z (k + 1)| +
          |steinTerm2 r p z (k + 1) - steinTerm2 r p z k| := abs_add_le _ _
      _ ≤ Real.rpow p (-(r + 2)) / ((1 - p) * z) +
            (1 / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
        rw [abs_sub_comm (steinTerm2 r p z (k + 1)), abs_of_nonneg hA2_nonneg]
        exact add_le_add hA1 hA2_le
      _ = (1 / z) * ((1 + (1 - p)⁻¹) * Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
        have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
        have hz_ne : z ≠ 0 := hz_pos.ne'
        field_simp; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk2)] at hA1
    have hk_eq1 : k = 1 := by omega
    subst hk_eq1
    have hA2_le :
        steinTerm2 r p z 1 - steinTerm2 r p z 2 ≤
          ((r + 1) / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
      have h2_nonneg := steinTerm2_nonneg (z := z) hr hp1 (by omega : 1 ≤ 2)
      have hterm2_le :
          steinTerm2 r p z 1 ≤
            ((r + 1) / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
        rw [steinTerm2_def, tsum_mul_right, ← steinWeightSum_def]
        have h1 :
            steinWeightSum r p 1 * nbCallExpectation r p z ≤
              ((Real.rpow p (-r) - 1) / (r * (1 - p))) *
                (r * (r + 1) * (1 - p) ^ 2 / (z * p ^ 2)) :=
          mul_le_mul (steinWeightSum_le_of_one_le hr hp0 hp1 le_rfl)
            (nbCallExpectation_le_nonuniform hr hp0 hp1 hz)
            (nbCallExpectation_nonneg r p z) (by positivity)
        have h2 :
            ((Real.rpow p (-r) - 1) / (r * (1 - p))) *
                (r * (r + 1) * (1 - p) ^ 2 / (z * p ^ 2)) =
              (1 - p) * (((r + 1) / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2))) := by
          rw [← hpow_rel]
          have hr_ne : r ≠ 0 := by linarith
          have hq_ne : 1 - p ≠ 0 := hq_pos.ne'
          field_simp
        have hdiff_nonneg : 0 ≤ ((r + 1) / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
          rw [← hpow_rel]; positivity
        have hq_le1 : 1 - p ≤ 1 := by linarith
        nlinarith
      linarith
    calc
      |(steinTerm1 r p z 1 - steinTerm1 r p z 2) + (steinTerm2 r p z 2 - steinTerm2 r p z 1)| ≤
        |steinTerm1 r p z 1 - steinTerm1 r p z 2| + |steinTerm2 r p z 2 - steinTerm2 r p z 1| :=
        abs_add_le _ _
      _ ≤ ((r + 1) * Real.rpow p (-(r + 2))) / z +
            ((r + 1) / z) * (Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
        rw [abs_sub_comm (steinTerm2 r p z 2), abs_of_nonneg hA2_nonneg]
        exact add_le_add hA1 hA2_le
      _ = ((r + 1) / z) * (2 * Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by ring

/-- **Lemma 2.2 (`10:le3`)**: Non-uniform upper bound on `|Δ g_z(k)|` for `k ≥ 1` and `z > 1`. -/
theorem abs_fwdDiff_nbSteinSol_nonuniform {r p z : ℝ} {k : ℕ} (hr : 1 < r) (hp0 : 0 < p)
    (hp1 : p < 1) (hz : 1 < z) (hk : 1 ≤ k) :
    |fwdDiff (nbSteinSol r p z) k| ≤
      if z ≤ (k : ℝ) then (1 / z) * (2 * Real.rpow p (-(r + 1)) - p⁻¹)
      else if 2 ≤ k then (1 / z) * ((1 + (1 - p)⁻¹) * Real.rpow p (-(r + 2)) - Real.rpow p (-2))
      else ((r + 1) / z) * (2 * Real.rpow p (-(r + 2)) - Real.rpow p (-2)) := by
  by_cases hkz : z ≤ (k : ℝ)
  · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hkz hn)]
    exact abs_fwdDiff_nbSteinSol_of_ge hr hp0 hp1 hz hkz
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkz)]
    push Not at hkz
    exact abs_fwdDiff_nbSteinSol_of_lt hr hp0 hp1 hz hk hkz

/-- **Remark 2.1 (`10:re1`, `10:kk8`)**: Unified non-uniform upper bound
`|Δ g_z(k)| ≤ ϑ_{r,p,z}` for all `k ≥ 1` and `z > 1`. -/
theorem abs_fwdDiff_nbSteinSol_le_nonuniformFactor {r p z : ℝ} {k : ℕ} (hr : 1 < r)
    (hp0 : 0 < p) (hp1 : p < 1) (hz : 1 < z) (hk : 1 ≤ k) :
    |fwdDiff (nbSteinSol r p z) k| ≤ nbNonuniformFactor r p z := by
  have hz_pos : 0 < z := by linarith
  have hq_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hq_inv_gt1 : 1 < (1 - p)⁻¹ := (one_lt_inv₀ hq_pos).mpr (by linarith)
  have hp_inv_gt1 : 1 < p⁻¹ := (one_lt_inv₀ hp0).mpr hp1
  have hpr2_pos : 0 < Real.rpow p (-(r + 2)) := Real.rpow_pos_of_pos hp0 (-(r + 2))
  have hpr1_pos : 0 < Real.rpow p (-(r + 1)) := Real.rpow_pos_of_pos hp0 (-(r + 1))
  have hpr2_eq : Real.rpow p (-(r + 2)) = p⁻¹ * Real.rpow p (-(r + 1)) := by
    rw [rpow_eq_hpow p (-(r + 2)), rpow_eq_hpow p (-(r + 1)), ← Real.rpow_neg_one p]
    have harg : -(r + 2) = (-1) + (-(r + 1)) := by ring
    rw [harg, Real.rpow_add hp0 (-1) (-(r + 1))]
  have hp2_eq : Real.rpow p (-2) = p⁻¹ * p⁻¹ := by
    rw [rpow_eq_hpow p (-2), ← Real.rpow_neg_one p]
    have harg : (-2 : ℝ) = (-1) + (-1) := by ring
    rw [harg, Real.rpow_add hp0 (-1) (-1)]
  have hpinv_le : p⁻¹ ≤ Real.rpow p (-(r + 1)) := by
    rw [← Real.rpow_neg_one p]
    exact Real.rpow_le_rpow_of_exponent_ge hp0 hp1.le (by linarith)
  have hbase_pos : 0 < 2 * Real.rpow p (-(r + 1)) - p⁻¹ := by linarith
  have hcore_le : 2 * Real.rpow p (-(r + 2)) - Real.rpow p (-2) ≤
      (1 + (1 - p)⁻¹) * Real.rpow p (-(r + 2)) - Real.rpow p (-2) := by nlinarith
  have hcore_pos : 0 < (1 + (1 - p)⁻¹) * Real.rpow p (-(r + 2)) - Real.rpow p (-2) := by
    have h1 : 0 < 2 * Real.rpow p (-(r + 2)) - Real.rpow p (-2) := by
      rw [hpr2_eq, hp2_eq]
      have : 2 * (p⁻¹ * Real.rpow p (-(r + 1))) - p⁻¹ * p⁻¹ =
          p⁻¹ * (2 * Real.rpow p (-(r + 1)) - p⁻¹) := by ring
      rw [this]; exact mul_pos (inv_pos.mpr hp0) hbase_pos
    linarith
  have hnonunif := abs_fwdDiff_nbSteinSol_nonuniform hr hp0 hp1 hz hk
  rw [nbNonuniformFactor_def]
  refine hnonunif.trans ?_
  split_ifs with hkz hk2
  · have h1 : 2 * Real.rpow p (-(r + 1)) - p⁻¹ ≤
        2 * Real.rpow p (-(r + 2)) - Real.rpow p (-2) := by
      rw [hpr2_eq, hp2_eq]
      have hfac : 2 * (p⁻¹ * Real.rpow p (-(r + 1))) - p⁻¹ * p⁻¹ =
          p⁻¹ * (2 * Real.rpow p (-(r + 1)) - p⁻¹) := by ring
      rw [hfac]; nlinarith
    have hdiv_le : 1 / z ≤ (r + 1) / z := div_le_div_of_nonneg_right (by linarith) hz_pos.le
    exact mul_le_mul hdiv_le (h1.trans hcore_le) hbase_pos.le (by positivity)
  · have hdiv_le : 1 / z ≤ (r + 1) / z := div_le_div_of_nonneg_right (by linarith) hz_pos.le
    exact mul_le_mul_of_nonneg_right hdiv_le hcore_pos.le
  · exact mul_le_mul_of_nonneg_left hcore_le (by positivity)

end Papers.arxiv_2105_07191
end
