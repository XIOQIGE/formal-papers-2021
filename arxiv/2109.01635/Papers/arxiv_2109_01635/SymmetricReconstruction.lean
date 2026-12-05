module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Braverman, Viska Wei, Samson Zhou,
   "Symmetric Norm Estimation and Regression on Sliding Windows", arXiv:2109.01635,
   https://arxiv.org/abs/2109.01635. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_01635.Defs
public import Papers.arxiv_2109_01635.SphereConcentration
public import Papers.arxiv_2109_01635.SymmetricLevelSets

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Contributing Levels, Block Averaging, and Level-Vector Reconstruction

Formalizes Appendix B of Braverman–Wei–Zhou (`arXiv:2109.01635`):
- Lemma `lem:contribute:num` (`main.tex:968-973`, `contributing_level_count_ge`);
- Lemma `lem:contribute:weight` (`main.tex:975-980`, `contributing_level_weight_ge`);
- Multi-block proportional shrinkage (`norm_blocks_shrink_ge`);
- Lemma `lem:reconstruction` (`main.tex:959-966`, `levelVector_reconstruction`).
-/

public section

namespace Papers.arxiv_2109_01635

open Finset
open scoped BigOperators

private theorem log_nine_mul_le_seven_sq_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log (9 * (n : ℝ)) ≤ 7 * (Real.log (n : ℝ)) ^ 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog_n : (0.693 : ℝ) < Real.log (n : ℝ) :=
    hlog2.trans_le (Real.log_le_log (by norm_num) hn2)
  have hlog9 : Real.log 9 < (2.25 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have he225 : (Real.exp 1) ^ 2 * Real.exp (1 / 4 : ℝ) = Real.exp (2.25 : ℝ) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; norm_num
    have h14 : (1.25 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
    have h9 : (9 : ℝ) < (2.7182818283 : ℝ) ^ 2 * (1.25 : ℝ) := by norm_num
    have hprod :
        (2.7182818283 : ℝ) ^ 2 * (1.25 : ℝ) < (Real.exp 1) ^ 2 * Real.exp (1 / 4 : ℝ) := by
      nlinarith [Real.exp_pos 1]
    linarith
  rw [Real.log_mul (by norm_num) (by linarith)]
  nlinarith

private theorem levelCount_pos_of_contributing {n : ℕ} (ℓ : SymmetricNorm n) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) {K i : ℕ} (hi : i ∈ Finset.Icc 1 K)
    {x : EuclideanSpace ℝ (Fin n)} (hpos : 0 < ℓ (levelVector α K x))
    (hcontrib : IsContributingLevel ℓ α β K x i) : 1 ≤ levelCount α x i := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hfit_i : ∑ r ∈ Finset.Icc 1 i, levelCount α x r ≤ n :=
    (Finset.sum_le_sum_of_subset
      (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2)).trans (sum_levelCount_le hα K x)
  by_contra h0
  have hbi0 : levelCount α x i = 0 := by omega
  have hVi0 : ℓ (levelBucket α x i) = 0 := by
    rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_i, hbi0]
    have hz : prefixOnesVec n 0 = 0 := by ext idx; simp [prefixOnesVec_apply]
    simp [hz]
  rw [isContributingLevel_iff, hVi0] at hcontrib
  nlinarith

/-- Sharp form of **Lemma `lem:contribute:num`** (`main.tex:968-973`) with `log(9 n)` factor. -/
theorem contributing_level_count_ge_sharp {n : ℕ} (ℓ : SymmetricNorm n) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) {K i : ℕ} (hi : i ∈ Finset.Icc 1 K)
    {x : EuclideanSpace ℝ (Fin n)} (hpos : 0 < ℓ (levelVector α K x))
    (hcontrib : IsContributingLevel ℓ α β K x i) :
    (β ^ 2 / (36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ)))) *
        (∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ)) ≤
      (levelCount α x i : ℝ) := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hfit_all := sum_levelCount_le hα K x
  have hfit_i : ∑ j ∈ Finset.Icc 1 i, levelCount α x j ≤ n :=
    (Finset.sum_le_sum_of_subset
      (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi).2)).trans hfit_all
  have hbi_pos : 1 ≤ levelCount α x i :=
    levelCount_pos_of_contributing ℓ hα hβ hi hpos hcontrib
  have hn1 : 1 ≤ n := hbi_pos.trans ((Finset.single_le_sum (f := levelCount α x)
    (fun _ _ ↦ Nat.zero_le _) hi).trans hfit_all)
  set S := ∑ j ∈ Finset.Ioc i K, levelCount α x j
  have hS_le_n : S ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Icc_self.trans
      (Finset.Icc_subset_Icc_left (by omega : 1 ≤ i)))).trans hfit_all
  have hβ_le1 : β ≤ 1 := by
    have hleV : ℓ (levelBucket α x i) ≤ ℓ (levelVector α K x) := by
      rw [levelVector_eq, levelVectorOfCounts_eq_sum_buckets]
      refine ℓ.le_of_abs_le fun idx ↦ ?_
      have hcoord : (∑ j ∈ Finset.Icc 1 K, levelBucketOfCounts n α (levelCount α x) j) idx =
          ∑ j ∈ Finset.Icc 1 K, levelBucketOfCounts n α (levelCount α x) j idx := by
        have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
          (fun j ↦ levelBucketOfCounts n α (levelCount α x) j) (Finset.Icc 1 K)
        exact (congrFun h1 idx).trans (Finset.sum_apply idx (Finset.Icc 1 K) _)
      rw [hcoord, levelBucket_eq]
      have hnn : ∀ j, 0 ≤ levelBucketOfCounts n α (levelCount α x) j idx := fun j ↦ by
        rw [levelBucketOfCounts_apply]; split_ifs
        · exact pow_nonneg (by linarith) j
        · exact le_rfl
      rw [abs_of_nonneg (hnn i), abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnn j)]
      exact Finset.single_le_sum (fun j _ ↦ hnn j) hi
    rw [isContributingLevel_iff] at hcontrib
    nlinarith
  have hlog_pos : 0 < Real.log (9 * (n : ℝ)) := lt_trans (by norm_num) (two_lt_log_nine_mul hn1)
  have hmmc_ge1 : 1 ≤ mmc ℓ := one_le_mmc ℓ
  have hcoef_le1 : β ^ 2 / (36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ))) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hlog2 : (2 : ℝ) < Real.log (9 * (n : ℝ)) := two_lt_log_nine_mul hn1
    nlinarith [sq_nonneg β, sq_nonneg (mmc ℓ)]
  by_cases hle_bi : S ≤ levelCount α x i
  · have hS_cast : (∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ)) = (S : ℝ) := by
      simp [S]
    rw [hS_cast]
    have h1 : (S : ℝ) ≤ (levelCount α x i : ℝ) := by exact_mod_cast hle_bi
    nlinarith [Nat.cast_nonneg (α := ℝ) S]
  · push Not at hle_bi
    -- `1 ≤ b_i < S ≤ n`. Compare `α ^ i • 1_S` against `V(x)` via permutation!
    set off : ℕ := ∑ j ∈ Finset.Icc 1 i, levelCount α x j
    have hoff_S : off + S = ∑ j ∈ Finset.Icc 1 K, levelCount α x j := by
      have hunion : Finset.Icc 1 i ∪ Finset.Ioc i K = Finset.Icc 1 K := by
        ext j; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
        have := (Finset.mem_Icc.mp hi).2; omega
      have hdisj : Disjoint (Finset.Icc 1 i) (Finset.Ioc i K) :=
        Finset.disjoint_left.mpr fun j h1 h2 ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
      rw [← Finset.sum_union hdisj, hunion]
    have hoff_le_n : off + S ≤ n := hoff_S ▸ hfit_all
    have : NeZero n := ⟨by omega⟩
    let σ : Equiv.Perm (Fin n) :=
      Equiv.addRight (⟨off % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by omega))⟩ : Fin n)
    have halpha_S_le_V : α ^ i * ℓ (prefixOnesVec n S) ≤ ℓ (levelVector α K x) := by
      rw [← ℓ.map_perm' σ (levelVector α K x),
        ← abs_of_pos (pow_pos (show 0 < α by linarith) i), ← ℓ.map_smul_eq_mul]
      refine ℓ.le_of_abs_le fun idx ↦ ?_
      simp only [PiLp.smul_apply, smul_eq_mul, prefixOnesVec_apply, permVec_apply,
        levelVector_eq, levelVectorOfCounts_apply, σ, Equiv.coe_addRight, Fin.val_add]
      by_cases hlt : idx.val < S
      · simp only [hlt, ↓reduceIte, mul_one, abs_of_pos (pow_pos (show 0 < α by linarith) i)]
        have hoff_lt_n : off < n := by omega
        have hsum_lt_n : idx.val + off < n := by omega
        have hmod : (idx.val + off % n) % n = idx.val + off := by
          rw [Nat.mod_eq_of_lt hoff_lt_n, Nat.mod_eq_of_lt hsum_lt_n]
        simp only [hmod]
        have hpos_in : ∃ j ∈ Finset.Ioc i K,
            (∑ r ∈ Finset.Ico 1 j, levelCount α x r) ≤ idx.val + off ∧
            idx.val + off < ∑ r ∈ Finset.Icc 1 j, levelCount α x r := by
          -- First `j > i` where cumulative sum exceeds `idx.val + off`.
          have hex : ∃ j : ℕ, i < j ∧ idx.val + off < ∑ r ∈ Finset.Icc 1 j, levelCount α x r :=
            ⟨K, by
              by_contra hle; have hS0 : S = 0 := by
                simp only [S, Finset.sum_eq_zero_iff, Finset.mem_Ioc]; omega
              omega, by omega⟩
          set j₀ := Nat.find hex
          obtain ⟨hj0_gt, hj0_lt⟩ := Nat.find_spec hex
          have hj0_leK : j₀ ≤ K := Nat.find_min' hex ⟨by
            by_contra hle; have hS0 : S = 0 := by
              simp only [S, Finset.sum_eq_zero_iff, Finset.mem_Ioc]; omega
            omega, by omega⟩
          refine ⟨j₀, Finset.mem_Ioc.mpr ⟨hj0_gt, hj0_leK⟩, ?_, hj0_lt⟩
          have hIco : Finset.Ico 1 j₀ = Finset.Icc 1 (j₀ - 1) := by
            ext r; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
          rw [hIco]
          by_cases hprev : j₀ - 1 = i
          · rw [hprev]; omega
          · have hmin := Nat.find_min hex (show j₀ - 1 < j₀ by omega)
            push Not at hmin
            exact hmin (by omega)
        obtain ⟨j, hj, hj_lo, hj_hi⟩ := hpos_in
        have hj_icc : j ∈ Finset.Icc 1 K :=
          Finset.Icc_subset_Icc_left (by omega : 1 ≤ i) (Finset.Ioc_subset_Icc_self hj)
        have hne : ((Finset.Icc 1 K).filter (fun r ↦
            (∑ q ∈ Finset.Ico 1 r, levelCount α x q) ≤ idx.val + off ∧
            idx.val + off < ∑ q ∈ Finset.Icc 1 r, levelCount α x q)).Nonempty :=
          ⟨j, Finset.mem_filter.mpr ⟨hj_icc, hj_lo, hj_hi⟩⟩
        simp only [hne, ↓reduceDIte, abs_of_pos (pow_pos (show 0 < α by linarith) _)]
        have hmin_mem := Finset.min'_mem _ hne
        obtain ⟨_, hm_lo, hm_hi⟩ := Finset.mem_filter.mp hmin_mem
        set m₀ := ((Finset.Icc 1 K).filter (fun r ↦
            (∑ q ∈ Finset.Ico 1 r, levelCount α x q) ≤ idx.val + off ∧
            idx.val + off < ∑ q ∈ Finset.Icc 1 r, levelCount α x q)).min' hne
        have hm_gt : i < m₀ := by
          by_contra hle
          have hsub : Finset.Icc 1 m₀ ⊆ Finset.Icc 1 i := Finset.Icc_subset_Icc_right (by omega)
          have hsum_le : ∑ q ∈ Finset.Icc 1 m₀, levelCount α x q ≤ off :=
            Finset.sum_le_sum_of_subset hsub (f := levelCount α x)
          omega
        exact pow_le_pow_right₀ hα.le hm_gt.le
      · simp only [hlt, ↓reduceIte, mul_zero, abs_zero]
        exact abs_nonneg _
    have hVi_eq : ℓ (levelBucket α x i) = α ^ i * ℓ (prefixOnesVec n (levelCount α x i)) := by
      rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_i,
        abs_of_pos (pow_pos (by linarith) i)]
    rw [isContributingLevel_iff, hVi_eq] at hcontrib
    have hα_pos : 0 < α ^ i := pow_pos (by linarith) i
    have hones_le : β * ℓ (prefixOnesVec n S) ≤ ℓ (prefixOnesVec n (levelCount α x i)) := by
      nlinarith
    have hscale := norm_prefixOnesVec_ratio_le hbi_pos hle_bi.le hS_le_n ℓ
    have hS_pos : 0 < ℓ (prefixOnesVec n S) := by
      refine ℓ.apply_pos_of_ne_zero fun h0 ↦ ?_
      have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn1⟩) h0
      simp only [prefixOnesVec_apply, PiLp.zero_apply] at hval
      have h0lt : 0 < S := by omega
      simp [h0lt] at hval
    have hstep : β * Real.sqrt S ≤
        6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ * Real.sqrt (levelCount α x i) := by
      have h1 : β * ℓ (prefixOnesVec n S) * Real.sqrt S ≤
          ℓ (prefixOnesVec n (levelCount α x i)) * Real.sqrt S :=
        mul_le_mul_of_nonneg_right hones_le (Real.sqrt_nonneg _)
      have h2 := h1.trans hscale
      have h3 : (β * Real.sqrt S) * ℓ (prefixOnesVec n S) ≤
          (6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ *
            Real.sqrt (levelCount α x i)) * ℓ (prefixOnesVec n S) := by linarith
      exact le_of_mul_le_mul_right h3 hS_pos
    have hsq : (β * Real.sqrt S) ^ 2 ≤
        (6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ * Real.sqrt (levelCount α x i)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hstep 2
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
      Real.sq_sqrt hlog_pos.le, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
    have hS_cast : (∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ)) = (S : ℝ) := by simp [S]
    rw [hS_cast, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith

/-- **Lemma `lem:contribute:num` (`main.tex:968-973`)**: if level `i` is `β`-contributing (`β > 0`,
`n ≥ 2`), then `b_i ≥ ((1 / 252) * β² / (mmc(ℓ)² * (log n)²)) * ∑_{j > i} b_j`. -/
theorem contributing_level_count_ge {n : ℕ} (hn : 2 ≤ n) (ℓ : SymmetricNorm n) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) {K i : ℕ} (hi : i ∈ Finset.Icc 1 K)
    {x : EuclideanSpace ℝ (Fin n)} (hpos : 0 < ℓ (levelVector α K x))
    (hcontrib : IsContributingLevel ℓ α β K x i) :
    ((1 / 252 : ℝ) * β ^ 2 / ((mmc ℓ) ^ 2 * (Real.log (n : ℝ)) ^ 2)) *
        (∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ)) ≤
      (levelCount α x i : ℝ) := by
  have hsharp := contributing_level_count_ge_sharp ℓ hα hβ hi hpos hcontrib
  have hlog := log_nine_mul_le_seven_sq_log hn
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog9_pos : 0 < Real.log (9 * (n : ℝ)) :=
    lt_trans (by norm_num) (two_lt_log_nine_mul (by omega))
  have hmmc_pos : 0 < mmc ℓ := lt_of_lt_of_le zero_lt_one (one_le_mmc ℓ)
  have hcoef : (1 / 252 : ℝ) * β ^ 2 / ((mmc ℓ) ^ 2 * (Real.log (n : ℝ)) ^ 2) ≤
      β ^ 2 / (36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog (show (0 : ℝ) ≤ 36 * (mmc ℓ) ^ 2 by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg β)
    linarith
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right hcoef hsum_nn).trans hsharp

/-- Sharp form of **Lemma `lem:contribute:weight`** (`main.tex:975-980`) with `K * log(9 n)`. -/
theorem contributing_level_weight_ge_sharp {n : ℕ} (ℓ : SymmetricNorm n) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) {K i : ℕ} (hi : i ∈ Finset.Icc 1 K)
    {x : EuclideanSpace ℝ (Fin n)} (hpos : 0 < ℓ (levelVector α K x))
    (hcontrib : IsContributingLevel ℓ α β K x i) :
    (β ^ 2 / (36 * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ)))) *
        (∑ j ∈ Finset.Icc 1 i, (levelCount α x j : ℝ) * α ^ (2 * j)) ≤
      (levelCount α x i : ℝ) * α ^ (2 * i) := by
  have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
  have hiK : i ≤ K := (Finset.mem_Icc.mp hi).2
  have hK1 : 1 ≤ K := hi1.trans hiK
  have hfit_all := sum_levelCount_le hα K x
  have hfit_i : ∑ r ∈ Finset.Icc 1 i, levelCount α x r ≤ n :=
    (Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hiK)).trans hfit_all
  have hbi_pos : 1 ≤ levelCount α x i :=
    levelCount_pos_of_contributing ℓ hα hβ hi hpos hcontrib
  have hn1 : 1 ≤ n := hbi_pos.trans ((Finset.single_le_sum (f := levelCount α x)
    (fun _ _ ↦ Nat.zero_le _) hi).trans hfit_all)
  have hlog2 : (2 : ℝ) < Real.log (9 * (n : ℝ)) := two_lt_log_nine_mul hn1
  have hlog_pos : 0 < Real.log (9 * (n : ℝ)) := lt_trans (by norm_num) hlog2
  have hmmc_ge1 : 1 ≤ mmc ℓ := one_le_mmc ℓ
  have hbucket_le_V : ∀ j ∈ Finset.Icc 1 K, ℓ (levelBucket α x j) ≤ ℓ (levelVector α K x) := by
    intro j hj
    rw [levelVector_eq, levelVectorOfCounts_eq_sum_buckets]
    refine ℓ.le_of_abs_le fun idx ↦ ?_
    have hcoord : (∑ r ∈ Finset.Icc 1 K, levelBucketOfCounts n α (levelCount α x) r) idx =
        ∑ r ∈ Finset.Icc 1 K, levelBucketOfCounts n α (levelCount α x) r idx := by
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        (fun r ↦ levelBucketOfCounts n α (levelCount α x) r) (Finset.Icc 1 K)
      exact (congrFun h1 idx).trans (Finset.sum_apply idx (Finset.Icc 1 K) _)
    rw [hcoord, levelBucket_eq]
    have hnn : ∀ r, 0 ≤ levelBucketOfCounts n α (levelCount α x) r idx := fun r ↦ by
      rw [levelBucketOfCounts_apply]; split_ifs
      · exact pow_nonneg (by linarith) r
      · exact le_rfl
    rw [abs_of_nonneg (hnn j), abs_of_nonneg (Finset.sum_nonneg fun r _ ↦ hnn r)]
    exact Finset.single_le_sum (fun r _ ↦ hnn r) hj
  have hβ_le1 : β ≤ 1 := by
    have h1 := hbucket_le_V i hi
    rw [isContributingLevel_iff] at hcontrib
    nlinarith
  -- Termwise bound: for every `j ∈ Icc 1 i`,
  -- `β² * b_j * α^(2j) ≤ 36 * mmc² * log(9n) * b_i * α^(2i)`.
  have hterm : ∀ j ∈ Finset.Icc 1 i,
      β ^ 2 * ((levelCount α x j : ℝ) * α ^ (2 * j)) ≤
        36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ)) * ((levelCount α x i : ℝ) * α ^ (2 * i)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
    have hj_icc : j ∈ Finset.Icc 1 K := Finset.mem_Icc.mpr ⟨hj1, hji.trans hiK⟩
    by_cases hbj_le : levelCount α x j ≤ levelCount α x i
    · have hbj_r : (levelCount α x j : ℝ) ≤ (levelCount α x i : ℝ) := by exact_mod_cast hbj_le
      have hpow_le : α ^ (2 * j) ≤ α ^ (2 * i) := pow_le_pow_right₀ hα.le (by omega)
      have hprod : (levelCount α x j : ℝ) * α ^ (2 * j) ≤
          (levelCount α x i : ℝ) * α ^ (2 * i) :=
        mul_le_mul hbj_r hpow_le (pow_nonneg (by linarith) _) (Nat.cast_nonneg _)
      have hcoef : β ^ 2 ≤ 36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ)) := by
        nlinarith [sq_nonneg β, sq_nonneg (mmc ℓ)]
      exact mul_le_mul hcoef hprod (by positivity) (by positivity)
    · push Not at hbj_le
      have hbj_le_n : levelCount α x j ≤ n :=
        (Finset.single_le_sum (f := levelCount α x) (fun _ _ ↦ Nat.zero_le _) hj_icc).trans hfit_all
      have hfit_j : ∑ r ∈ Finset.Icc 1 j, levelCount α x r ≤ n :=
        (Finset.sum_le_sum_of_subset
          (Finset.Icc_subset_Icc_right (hji.trans hiK))).trans hfit_all
      have hVj : ℓ (levelBucket α x j) = α ^ j * ℓ (prefixOnesVec n (levelCount α x j)) := by
        rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hj1 hfit_j,
          abs_of_pos (pow_pos (by linarith) j)]
      have hVi : ℓ (levelBucket α x i) = α ^ i * ℓ (prefixOnesVec n (levelCount α x i)) := by
        rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_i,
          abs_of_pos (pow_pos (by linarith) i)]
      have hcmp : β * (α ^ j * ℓ (prefixOnesVec n (levelCount α x j))) ≤
          α ^ i * ℓ (prefixOnesVec n (levelCount α x i)) := by
        rw [← hVj, ← hVi]
        exact (mul_le_mul_of_nonneg_left (hbucket_le_V j hj_icc) hβ.le).trans
          (isContributingLevel_iff.mp hcontrib)
      have hscale := norm_prefixOnesVec_ratio_le hbi_pos hbj_le.le hbj_le_n ℓ
      have hbj_norm_pos : 0 < ℓ (prefixOnesVec n (levelCount α x j)) := by
        refine ℓ.apply_pos_of_ne_zero fun h0 ↦ ?_
        have hval := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, hn1⟩) h0
        simp only [prefixOnesVec_apply, PiLp.zero_apply] at hval
        have h0lt : 0 < levelCount α x j := by omega
        simp [h0lt] at hval
      have hstep : β * α ^ j * Real.sqrt (levelCount α x j) ≤
          6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ *
            Real.sqrt (levelCount α x i) * α ^ i := by
        have h1 : β * α ^ j * Real.sqrt (levelCount α x j) *
            ℓ (prefixOnesVec n (levelCount α x j)) ≤
            α ^ i * (ℓ (prefixOnesVec n (levelCount α x i)) * Real.sqrt (levelCount α x j)) := by
          have := mul_le_mul_of_nonneg_right hcmp (Real.sqrt_nonneg (levelCount α x j))
          linarith
        have h2 : α ^ i * (ℓ (prefixOnesVec n (levelCount α x i)) * Real.sqrt (levelCount α x j)) ≤
            α ^ i * (6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ *
              Real.sqrt (levelCount α x i) * ℓ (prefixOnesVec n (levelCount α x j))) :=
          mul_le_mul_of_nonneg_left hscale (pow_nonneg (by linarith) i)
        exact le_of_mul_le_mul_right (by linarith : _ * ℓ (prefixOnesVec n (levelCount α x j)) ≤
          _ * ℓ (prefixOnesVec n (levelCount α x j))) hbj_norm_pos
      have hsq : (β * α ^ j * Real.sqrt (levelCount α x j)) ^ 2 ≤
          (6 * Real.sqrt (Real.log (9 * (n : ℝ))) * mmc ℓ *
            Real.sqrt (levelCount α x i) * α ^ i) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hstep 2
      rw [mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hlog_pos.le,
        Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
      have hpj : (α ^ j) ^ 2 = α ^ (2 * j) := by rw [← pow_mul, mul_comm]
      have hpi : (α ^ i) ^ 2 = α ^ (2 * i) := by rw [← pow_mul, mul_comm]
      rw [hpj, hpi] at hsq
      linarith
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at hsum
  have hcard : ((Finset.Icc 1 i).card : ℝ) ≤ (K : ℝ) := by
    simp only [Nat.card_Icc]; exact_mod_cast (by omega : i + 1 - 1 ≤ K)
  have hrhs_nn : 0 ≤ 36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ)) *
      ((levelCount α x i : ℝ) * α ^ (2 * i)) := by positivity
  have hsumK : β ^ 2 * ∑ j ∈ Finset.Icc 1 i, (levelCount α x j : ℝ) * α ^ (2 * j) ≤
      (K : ℝ) * (36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ)) *
        ((levelCount α x i : ℝ) * α ^ (2 * i))) :=
    hsum.trans (mul_le_mul_of_nonneg_right hcard hrhs_nn)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  linarith

/-- **Lemma `lem:contribute:weight` (`main.tex:975-980`)**: if level `i` is `β`-contributing
(`β > 0`, `n ≥ 2`), then
`b_i α^{2i} ≥ ((1 / 252) * β² / (mmc(ℓ)² * K * (log n)²)) * ∑_{j ≤ i} b_j α^{2j}`. -/
theorem contributing_level_weight_ge {n : ℕ} (hn : 2 ≤ n) (ℓ : SymmetricNorm n) {α β : ℝ}
    (hα : 1 < α) (hβ : 0 < β) {K i : ℕ} (hi : i ∈ Finset.Icc 1 K)
    {x : EuclideanSpace ℝ (Fin n)} (hpos : 0 < ℓ (levelVector α K x))
    (hcontrib : IsContributingLevel ℓ α β K x i) :
    ((1 / 252 : ℝ) * β ^ 2 / ((mmc ℓ) ^ 2 * (K : ℝ) * (Real.log (n : ℝ)) ^ 2)) *
        (∑ j ∈ Finset.Icc 1 i, (levelCount α x j : ℝ) * α ^ (2 * j)) ≤
      (levelCount α x i : ℝ) * α ^ (2 * i) := by
  have hsharp := contributing_level_weight_ge_sharp ℓ hα hβ hi hpos hcontrib
  have hlog := log_nine_mul_le_seven_sq_log hn
  have hK1 : 1 ≤ K := (Finset.mem_Icc.mp hi).1.trans (Finset.mem_Icc.mp hi).2
  have hlog_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hlog9_pos : 0 < Real.log (9 * (n : ℝ)) :=
    lt_trans (by norm_num) (two_lt_log_nine_mul (by omega))
  have hmmc_pos : 0 < mmc ℓ := lt_of_lt_of_le zero_lt_one (one_le_mmc ℓ)
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK1
  have hcoef : (1 / 252 : ℝ) * β ^ 2 / ((mmc ℓ) ^ 2 * (K : ℝ) * (Real.log (n : ℝ)) ^ 2) ≤
      β ^ 2 / (36 * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ))) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 36 * (mmc ℓ) ^ 2 * (K : ℝ) by positivity)
    have hmul2 := mul_le_mul_of_nonneg_left hmul (sq_nonneg β)
    linarith
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 i, (levelCount α x j : ℝ) * α ^ (2 * j) :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
  exact (mul_le_mul_of_nonneg_right hcoef hsum_nn).trans hsharp

/-! ### Block-averaging shrinkage bound and Lemma `lem:reconstruction` (`main.tex:959-966`) -/

/-- Averaging over all permutations of a single block `S : Finset (Fin n)` (fixing `Sᶜ`) replaces
a sub-block indicator on `T ⊆ S` by the uniform constant `(|T| / |S|)` on `S`, without altering
any coordinate outside `S`. -/
private theorem norm_single_block_avg_le {n : ℕ} (ℓ : SymmetricNorm n)
    {S T : Finset (Fin n)} (hTS : T ⊆ S) (hS : S.Nonempty) (c : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) (hw : ∀ j ∈ S, w j = 0) :
    let v_avg : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun j ↦ if j ∈ S then ((T.card : ℝ) / (S.card : ℝ)) * c else w j)
    let v_sub : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (fun j ↦ if j ∈ T then c else w j)
    ℓ v_avg ≤ ℓ v_sub := by
  classical
  set v_avg : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j ↦ if j ∈ S then ((T.card : ℝ) / (S.card : ℝ)) * c else w j)
  set v_sub : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (fun j ↦ if j ∈ T then c else w j)
  let G := Equiv.Perm {j : Fin n // j ∈ S}
  let embedPerm : G → Equiv.Perm (Fin n) := Equiv.Perm.ofSubtype
  have hne : (Finset.univ : Finset G).Nonempty := ⟨1, Finset.mem_univ _⟩
  have havg : (((Fintype.card G : ℝ))⁻¹) • ∑ σ : G, permVec (embedPerm σ) v_sub = v_avg := by
    ext j
    have hsum_j : (∑ σ : G, permVec (embedPerm σ) v_sub) j =
        ∑ σ : G, v_sub (embedPerm σ j) := by
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        (fun σ : G ↦ permVec (embedPerm σ) v_sub) Finset.univ
      rw [show (∑ σ : G, permVec (embedPerm σ) v_sub) j =
          (∑ σ : G, (permVec (embedPerm σ) v_sub).ofLp) j from congrFun h1 j,
        Finset.sum_apply]
      simp only [permVec_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, v_avg]
    rw [hsum_j]
    by_cases hj : j ∈ S
    · simp only [hj, ↓reduceIte]
      have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      have hS_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr hS.card_pos
      have hval : ∀ σ : G, v_sub (embedPerm σ j) =
          if (σ ⟨j, hj⟩).val ∈ T then c else 0 := by
        intro σ
        have hcoe : embedPerm σ j = (σ ⟨j, hj⟩).val := Equiv.Perm.ofSubtype_apply_coe σ ⟨j, hj⟩
        dsimp only [v_sub]
        rw [hcoe]
        by_cases ht : (σ ⟨j, hj⟩).val ∈ T
        · simp [ht]
        · simp [ht, hw _ (σ ⟨j, hj⟩).property]
      simp_rw [hval]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      -- Count permutations `σ : G` sending `⟨j, hj⟩` into `T`: `|T| * (|S| - 1)!`.
      have hcnt : (Finset.univ.filter fun σ : G ↦ (σ ⟨j, hj⟩).val ∈ T).card =
          T.card * Nat.factorial (S.card - 1) := by
        have hfib := Finset.card_eq_sum_card_fiberwise
          (s := Finset.univ.filter fun σ : G ↦ (σ ⟨j, hj⟩).val ∈ T)
          (t := T.attach.image fun x ↦ (⟨x.val, hTS x.property⟩ : {k : Fin n // k ∈ S}))
          (f := fun σ : G ↦ σ ⟨j, hj⟩)
          (fun σ hσ ↦ by
            have ht : (σ ⟨j, hj⟩).val ∈ T := (Finset.mem_filter.mp hσ).2
            exact Finset.mem_image.mpr ⟨⟨(σ ⟨j, hj⟩).val, ht⟩, Finset.mem_attach _ _, rfl⟩)
        rw [hfib]
        have hfiber_card : ∀ y ∈ T.attach.image
            (fun x ↦ (⟨x.val, hTS x.property⟩ : {k : Fin n // k ∈ S})),
            (Finset.filter (fun σ : G ↦ σ ⟨j, hj⟩ = y)
              (Finset.univ.filter fun σ : G ↦ (σ ⟨j, hj⟩).val ∈ T)).card =
              Nat.factorial (S.card - 1) := by
          intro y hy
          have hyT : y.val ∈ T := by
            obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy
            exact (congrArg Subtype.val hx) ▸ x.property
          have hfilt_eq : Finset.filter (fun σ : G ↦ σ ⟨j, hj⟩ = y)
              (Finset.univ.filter fun σ : G ↦ (σ ⟨j, hj⟩).val ∈ T) =
              Finset.univ.filter (fun σ : G ↦ σ ⟨j, hj⟩ = y) := by
            ext σ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hyT, h⟩⟩
          rw [hfilt_eq]
          let τ₀ : G := Equiv.swap ⟨j, hj⟩ y
          have h1 : (Finset.univ.filter fun σ : G ↦ σ ⟨j, hj⟩ = y).card =
              (Finset.univ.filter fun σ : G ↦ σ ⟨j, hj⟩ = ⟨j, hj⟩).card := by
            refine Finset.card_bij (fun σ _ ↦ τ₀ * σ) ?_ (fun _ _ _ _ h ↦ mul_left_cancel h) ?_
            · intro σ hσ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
              rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_right]
            · intro σ hσ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
              refine ⟨τ₀ * σ, ?_, by rw [← mul_assoc, Equiv.swap_mul_self, one_mul]⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              rw [Equiv.Perm.mul_apply, hσ, Equiv.swap_apply_left]
          have h2 : (Finset.univ.filter fun σ : G ↦ σ ⟨j, hj⟩ = ⟨j, hj⟩).card =
              Fintype.card (Equiv.Perm {k : {z : Fin n // z ∈ S} // k ≠ ⟨j, hj⟩}) := by
            rw [← Finset.card_univ]
            refine Finset.card_bij
              (fun σ hσ ↦ Equiv.Perm.subtypePerm σ (fun k ↦ by
                have hfix : σ ⟨j, hj⟩ = ⟨j, hj⟩ := (Finset.mem_filter.mp hσ).2
                exact ⟨fun hk heq ↦ hk (by rw [heq, hfix]),
                  fun hk heq ↦ hk (σ.injective (heq.trans hfix.symm))⟩))
              (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
            · intro σ₁ hσ₁ σ₂ hσ₂ h
              ext k
              by_cases hk : k = ⟨j, hj⟩
              · rw [hk, (Finset.mem_filter.mp hσ₁).2, (Finset.mem_filter.mp hσ₂).2]
              · have hk' := congrArg
                  (fun e : Equiv.Perm {k : {z : Fin n // z ∈ S} // k ≠ ⟨j, hj⟩} ↦
                    (e ⟨k, hk⟩).val) h
                have hkeq : σ₁ k = σ₂ k := by simpa using hk'
                exact congrArg (fun z : {z : Fin n // z ∈ S} ↦ z.val.val) hkeq
            · intro e _
              refine ⟨Equiv.Perm.ofSubtype e, ?_, ?_⟩
              · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                exact Equiv.Perm.ofSubtype_apply_of_not_mem e (by simp)
              · ext ⟨k, hk⟩
                simp
          rw [h1, h2, Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_coe,
            Fintype.card_unique]
        rw [Finset.sum_congr rfl hfiber_card, Finset.sum_const, smul_eq_mul]
        congr 1
        rw [Finset.card_image_of_injective _
            (fun (a b : {x : Fin n // x ∈ T}) h ↦
              Subtype.ext (congrArg (Subtype.val : {z : Fin n // z ∈ S} → Fin n) h)),
          Finset.card_attach]
      rw [hcnt, Fintype.card_perm, Fintype.card_coe]
      have hfac : (Nat.factorial S.card : ℝ) = (S.card : ℝ) * (Nat.factorial (S.card - 1) : ℝ) := by
        have hnat : Nat.factorial S.card = S.card * Nat.factorial (S.card - 1) := by
          cases hc : S.card with
          | zero => exact absurd hc hS.card_pos.ne'
          | succ m => exact Nat.factorial_succ m
        exact_mod_cast hnat
      have hfac_pos : (0 : ℝ) < (Nat.factorial (S.card - 1) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos _)
      rw [Nat.cast_mul, hfac]
      field_simp [hS_pos.ne', hfac_pos.ne']
    · simp only [hj, ↓reduceIte]
      have hfix : ∀ σ : G, v_sub (embedPerm σ j) = w j := by
        intro σ
        have h1 : embedPerm σ j = j := Equiv.Perm.ofSubtype_apply_of_not_mem σ hj
        have hnotT : j ∉ T := fun ht ↦ hj (hTS ht)
        simp [v_sub, h1, hnotT]
      simp_rw [hfix, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      have hcard_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
      field_simp [hcard_pos.ne']
  have hle := ℓ.map_avg_perm_le Finset.univ hne embedPerm v_sub
  rw [Finset.card_univ, havg] at hle
  exact hle

/-- **Multi-block proportional shrinkage**: given pairwise disjoint blocks `S i` (`i ∈ C`),
subsets `T i ⊆ S i` with `(1 - ε') * |S i| ≤ |T i|`, and nonnegative weights `val i`, shrinking
every block `S i` to `T i` retains at least `(1 - ε')` of the symmetric norm (with NO factor of
`|C|` loss). -/
theorem norm_blocks_shrink_ge {n : ℕ} (ℓ : SymmetricNorm n) {C : Finset ℕ}
    {S T : ℕ → Finset (Fin n)} (hdisj : Set.PairwiseDisjoint (↑C : Set ℕ) S)
    (hsub : ∀ i ∈ C, T i ⊆ S i) (val : ℕ → ℝ) (hval : ∀ i ∈ C, 0 ≤ val i)
    {ε' : ℝ} (hε'1 : ε' ≤ 1) (hfrac : ∀ i ∈ C, (1 - ε') * ((S i).card : ℝ) ≤ ((T i).card : ℝ)) :
    let vFull : EuclideanSpace ℝ (Fin n) :=
      ∑ i ∈ C, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ S i then val i else 0)
    let vSub : EuclideanSpace ℝ (Fin n) :=
      ∑ i ∈ C, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T i then val i else 0)
    (1 - ε') * ℓ vFull ≤ ℓ vSub := by
  classical
  -- Induction on a subset `A ⊆ C` of already-averaged blocks!
  have hind : ∀ A : Finset ℕ, A ⊆ C →
      ℓ (∑ i ∈ A, WithLp.toLp 2 (fun j : Fin n ↦
            if j ∈ S i then ((T i).card : ℝ) / ((S i).card : ℝ) * val i else 0) +
          ∑ i ∈ C \ A, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T i then val i else 0)) ≤
      ℓ (∑ i ∈ C, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T i then val i else 0)) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      simp
    | @insert a A ha ih =>
      intro hAC
      have haC : a ∈ C := hAC (Finset.mem_insert_self a A)
      have hA_sub : A ⊆ C := (Finset.subset_insert a A).trans hAC
      have ha_sdiff : a ∈ C \ A := Finset.mem_sdiff.mpr ⟨haC, ha⟩
      have hsdiff_eq : C \ insert a A = (C \ A).erase a := by
        ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
      let w : EuclideanSpace ℝ (Fin n) :=
        ∑ i ∈ A, WithLp.toLp 2 (fun j : Fin n ↦
          if j ∈ S i then ((T i).card : ℝ) / ((S i).card : ℝ) * val i else 0) +
        ∑ i ∈ (C \ A).erase a, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T i then val i else 0)
      have hw_zero : ∀ j ∈ S a, w j = 0 := by
        intro j hj
        have hcoord : ∀ (U : Finset ℕ) (f : ℕ → Fin n → ℝ),
            (∑ i ∈ U, WithLp.toLp 2 (f i)) j = ∑ i ∈ U, f i j := by
          intro U f
          have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (fun i ↦ WithLp.toLp 2 (f i)) U
          exact (congrFun h1 j).trans (Finset.sum_apply j U _)
        simp only [w, PiLp.add_apply, hcoord]
        have h1 : ∑ i ∈ A, (if j ∈ S i then ((T i).card : ℝ) / ((S i).card : ℝ) * val i else 0) =
            0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : i ≠ a := fun h ↦ ha (h ▸ hi)
          have hnot : j ∉ S i := Finset.disjoint_right.mp (hdisj (hA_sub hi) haC hne) hj
          simp [hnot]
        have h2 : ∑ i ∈ (C \ A).erase a, (if j ∈ T i then val i else 0) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : i ≠ a := (Finset.mem_erase.mp hi).1
          have hiC : i ∈ C := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hi).2).1
          have hnot : j ∉ T i := fun ht ↦
            Finset.disjoint_right.mp (hdisj hiC haC hne) hj (hsub i hiC ht)
          simp [hnot]
        linarith
      have hlhs_eq :
          (∑ i ∈ insert a A, WithLp.toLp 2 (fun j : Fin n ↦
            if j ∈ S i then ((T i).card : ℝ) / ((S i).card : ℝ) * val i else 0) +
          ∑ i ∈ C \ insert a A, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T i then val i else 0)) =
          WithLp.toLp 2 (fun j : Fin n ↦
            if j ∈ S a then ((T a).card : ℝ) / ((S a).card : ℝ) * val a else w j) := by
        rw [Finset.sum_insert ha, hsdiff_eq, add_assoc]
        ext j
        simp only [PiLp.add_apply, w]
        by_cases hj : j ∈ S a
        · have hw0 := hw_zero j hj
          simp only [w, PiLp.add_apply] at hw0
          simp only [hj, ↓reduceIte]
          linarith
        · simp [hj]
      have hrhs_eq :
          (∑ i ∈ A, WithLp.toLp 2 (fun j : Fin n ↦
            if j ∈ S i then ((T i).card : ℝ) / ((S i).card : ℝ) * val i else 0) +
          ∑ i ∈ C \ A, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T i then val i else 0)) =
          WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T a then val a else w j) := by
        rw [← Finset.add_sum_erase _ _ ha_sdiff]
        ext j
        simp only [PiLp.add_apply, w]
        by_cases hj : j ∈ T a
        · have hw0 := hw_zero j (hsub a haC hj)
          simp only [w, PiLp.add_apply] at hw0
          simp only [hj, ↓reduceIte]
          linarith
        · simp only [hj, ↓reduceIte]
          ring
      by_cases hSa : (S a).Nonempty
      · rw [hlhs_eq]
        exact (norm_single_block_avg_le ℓ (hsub a haC) hSa (val a) w hw_zero).trans
          (by rw [← hrhs_eq]; exact ih hA_sub)
      · have hSa_e : S a = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSa
        have hTa_e : T a = ∅ := Finset.subset_empty.mp (hSa_e ▸ hsub a haC)
        have heq_w :
            WithLp.toLp 2 (fun j : Fin n ↦
              if j ∈ S a then ((T a).card : ℝ) / ((S a).card : ℝ) * val a else w j) =
            WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T a then val a else w j) := by
          ext j; simp [hSa_e, hTa_e]
        rw [hlhs_eq, heq_w, ← hrhs_eq]
        exact ih hA_sub
  have hfull := hind C Finset.Subset.rfl
  rw [Finset.sdiff_self, Finset.sum_empty, add_zero] at hfull
  refine le_trans ?_ hfull
  rw [← abs_of_nonneg (by linarith : 0 ≤ 1 - ε'), ← ℓ.map_smul_eq_mul]
  refine ℓ.le_of_abs_le fun j ↦ ?_
  have hcoord : ∀ (f : ℕ → Fin n → ℝ),
      (∑ i ∈ C, WithLp.toLp 2 (f i)) j = ∑ i ∈ C, f i j := by
    intro f
    have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)) (fun i ↦ WithLp.toLp 2 (f i)) C
    exact (congrFun h1 j).trans (Finset.sum_apply j C _)
  rw [PiLp.smul_apply, smul_eq_mul, hcoord, hcoord]
  have hnn1 : 0 ≤ ∑ i ∈ C, if j ∈ S i then val i else 0 :=
    Finset.sum_nonneg fun i hi ↦ by split_ifs; exacts [hval i hi, le_rfl]
  have hnn2 : 0 ≤ ∑ i ∈ C, if j ∈ S i then ((T i).card : ℝ) / ((S i).card : ℝ) * val i else 0 :=
    Finset.sum_nonneg fun i hi ↦ by
      split_ifs
      · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hval i hi)
      · exact le_rfl
  rw [abs_of_nonneg (mul_nonneg (by linarith) hnn1), abs_of_nonneg hnn2, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  by_cases hj : j ∈ S i
  · simp only [hj, ↓reduceIte]
    have hSi_pos : (0 : ℝ) < (S i).card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, hj⟩)
    have hdiv : 1 - ε' ≤ ((T i).card : ℝ) / ((S i).card : ℝ) :=
      (le_div_iff₀ hSi_pos).mpr (hfrac i hi)
    exact mul_le_mul_of_nonneg_right hdiv (hval i hi)
  · simp [hj]

private theorem norm_subblocks_le_sum_buckets {n K : ℕ} (ℓ : SymmetricNorm n) {α : ℝ}
    (hα1 : 1 < α) {b bHat : ℕ → ℕ} (hfit : ∑ i ∈ Finset.Icc 1 K, b i ≤ n)
    (hb_le : ∀ i ∈ Finset.Icc 1 K, bHat i ≤ b i)
    {C₀ C_hat : Finset ℕ} (hC0_icc : C₀ ⊆ Finset.Icc 1 K) (hC0_sub : C₀ ⊆ C_hat) :
    let T_blk (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun idx ↦
      (∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧
        idx.val < (∑ j ∈ Finset.Ico 1 i, b j) + bHat i
    ℓ (∑ i ∈ C₀, WithLp.toLp 2 (fun idx : Fin n ↦ if idx ∈ T_blk i then α ^ i else 0)) ≤
      ℓ (∑ i ∈ C_hat, levelBucketOfCounts n α bHat i) := by
  classical
  let T_blk (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun idx ↦
    (∑ j ∈ Finset.Ico 1 i, b j) ≤ idx.val ∧ idx.val < (∑ j ∈ Finset.Ico 1 i, b j) + bHat i
  let vSub : EuclideanSpace ℝ (Fin n) :=
    ∑ i ∈ C₀, WithLp.toLp 2 (fun idx : Fin n ↦ if idx ∈ T_blk i then α ^ i else 0)
  let V' : EuclideanSpace ℝ (Fin n) := ∑ i ∈ C_hat, levelBucketOfCounts n α bHat i
  have hsum_split : ∀ (f : ℕ → ℕ) (i : ℕ), 1 ≤ i →
      ∑ j ∈ Finset.Icc 1 i, f j = (∑ j ∈ Finset.Ico 1 i, f j) + f i := by
    intro f i hi
    have hins : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← hins, Finset.sum_insert (by simp), add_comm]
  have hT_disj : Set.PairwiseDisjoint (↑C₀ : Set ℕ) T_blk := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
    simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have h1_icc := hC0_icc hi₁
    have h2_icc := hC0_icc hi₂
    have hle1 := hb_le i₁ h1_icc
    have hle2 := hb_le i₂ h2_icc
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Finset.Icc 1 i₁ ⊆ Finset.Ico 1 i₂ := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have hs := Finset.sum_le_sum_of_subset hsub (f := b)
      rw [hsum_split b i₁ (Finset.mem_Icc.mp h1_icc).1] at hs; omega
    · have hsub : Finset.Icc 1 i₂ ⊆ Finset.Ico 1 i₁ := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have hs := Finset.sum_le_sum_of_subset hsub (f := b)
      rw [hsum_split b i₂ (Finset.mem_Icc.mp h2_icc).1] at hs; omega
  let U : Finset (Fin n) := C₀.biUnion T_blk
  have hmem_T : ∀ idx ∈ U, ∃! i, i ∈ C₀ ∧ idx ∈ T_blk i := by
    intro idx hidx
    obtain ⟨i, hi, hti⟩ := Finset.mem_biUnion.mp hidx
    refine ⟨i, ⟨hi, hti⟩, fun i' ⟨hi', hti'⟩ ↦ ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (hT_disj hi' hi hne) hti' hti
  let bOf : U → ℕ := fun a ↦ (hmem_T a.val a.property).choose
  have hbOf_spec : ∀ a : U, bOf a ∈ C₀ ∧ a.val ∈ T_blk (bOf a) :=
    fun a ↦ (hmem_T a.val a.property).choose_spec.1
  let gFun : U → Fin n := fun a ↦
    let i := bOf a
    let r := a.val.val - ∑ j ∈ Finset.Ico 1 i, b j
    ⟨(∑ j ∈ Finset.Ico 1 i, bHat j) + r, by
      have hi_icc := hC0_icc (hbOf_spec a).1
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
      have ht := (hbOf_spec a).2
      simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at ht
      have hfit_h : ∑ j ∈ Finset.Icc 1 i, bHat j ≤ n :=
        (Finset.sum_le_sum fun j hj ↦ hb_le j
          (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2 hj)).trans
          ((Finset.sum_le_sum_of_subset
            (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2)).trans hfit)
      rw [hsum_split bHat i hi1] at hfit_h
      dsimp only [i, r] at hfit_h ⊢
      omega⟩
  have hg_inj : Function.Injective gFun := by
    intro a₁ a₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [gFun] at hval
    set i₁ := bOf a₁
    set i₂ := bOf a₂
    have h1_icc := hC0_icc (hbOf_spec a₁).1
    have h2_icc := hC0_icc (hbOf_spec a₂).1
    have h1_1 : 1 ≤ i₁ := (Finset.mem_Icc.mp h1_icc).1
    have h2_1 : 1 ≤ i₂ := (Finset.mem_Icc.mp h2_icc).1
    have ht1 := (hbOf_spec a₁).2
    have ht2 := (hbOf_spec a₂).2
    simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at ht1 ht2
    change (∑ j ∈ Finset.Ico 1 i₁, b j) ≤ a₁.val.val ∧
      a₁.val.val < (∑ j ∈ Finset.Ico 1 i₁, b j) + bHat i₁ at ht1
    change (∑ j ∈ Finset.Ico 1 i₂, b j) ≤ a₂.val.val ∧
      a₂.val.val < (∑ j ∈ Finset.Ico 1 i₂, b j) + bHat i₂ at ht2
    have hi_eq : i₁ = i₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hsub : Finset.Icc 1 i₁ ⊆ Finset.Ico 1 i₂ := fun j hj ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
        have hs := Finset.sum_le_sum_of_subset hsub (f := bHat)
        rw [hsum_split bHat i₁ h1_1] at hs; omega
      · have hsub : Finset.Icc 1 i₂ ⊆ Finset.Ico 1 i₁ := fun j hj ↦ by
          simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
        have hs := Finset.sum_le_sum_of_subset hsub (f := bHat)
        rw [hsum_split bHat i₂ h2_1] at hs; omega
    rw [hi_eq] at hval ht1
    exact Subtype.ext (Fin.ext (by omega))
  obtain ⟨σ, hσ⟩ := exists_perm_extending ⟨gFun, hg_inj⟩
  change ℓ vSub ≤ ℓ V'
  rw [← ℓ.map_perm' σ V']
  refine ℓ.le_of_abs_le fun idx ↦ ?_
  have hcoord_sub : vSub idx = ∑ i ∈ C₀, if idx ∈ T_blk i then α ^ i else 0 := by
    have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
      (fun i ↦ WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ T_blk i then α ^ i else 0)) C₀
    exact (congrFun h1 idx).trans (Finset.sum_apply idx C₀ _)
  have hcoord_V' : permVec σ V' idx =
      ∑ i ∈ C_hat, levelBucketOfCounts n α bHat i (σ idx) := by
    rw [permVec_apply]
    have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
      (fun i ↦ levelBucketOfCounts n α bHat i) C_hat
    exact (congrFun h1 (σ idx)).trans (Finset.sum_apply (σ idx) C_hat _)
  rw [hcoord_sub, hcoord_V']
  by_cases hmem : idx ∈ U
  · let a : U := ⟨idx, hmem⟩
    set i := bOf a
    have hiC0 : i ∈ C₀ := (hbOf_spec a).1
    have hiT : idx ∈ T_blk i := (hbOf_spec a).2
    have hlhs : (∑ j ∈ C₀, if idx ∈ T_blk j then α ^ j else 0) = α ^ i := by
      rw [Finset.sum_eq_single i]
      · simp [hiT]
      · intro j hj hne
        have hnot : idx ∉ T_blk j := Finset.disjoint_right.mp (hT_disj hj hiC0 hne) hiT
        simp [hnot]
      · intro hnot; exact absurd hiC0 hnot
    rw [hlhs, abs_of_pos (pow_pos (by linarith) i)]
    have hnn : ∀ j, 0 ≤ levelBucketOfCounts n α bHat j (σ idx) := fun j ↦ by
      rw [levelBucketOfCounts_apply]; split_ifs
      · exact pow_nonneg (by linarith) j
      · exact le_rfl
    rw [abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hnn j)]
    have hterm : levelBucketOfCounts n α bHat i (σ idx) = α ^ i := by
      rw [hσ a, levelBucketOfCounts_apply]
      have hi1 : 1 ≤ i := (Finset.mem_Icc.mp (hC0_icc hiC0)).1
      simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at hiT
      have hcond : (∑ j ∈ Finset.Ico 1 i, bHat j) ≤ (gFun a).val ∧
          (gFun a).val < ∑ j ∈ Finset.Icc 1 i, bHat j := by
        change (∑ j ∈ Finset.Ico 1 i, bHat j) ≤
            (∑ j ∈ Finset.Ico 1 i, bHat j) + (idx.val - ∑ j ∈ Finset.Ico 1 i, b j) ∧
          (∑ j ∈ Finset.Ico 1 i, bHat j) + (idx.val - ∑ j ∈ Finset.Ico 1 i, b j) <
            ∑ j ∈ Finset.Icc 1 i, bHat j
        rw [hsum_split bHat i hi1]; omega
      simp [hcond]
    rw [← hterm]
    exact Finset.single_le_sum (fun j _ ↦ hnn j) (hC0_sub hiC0)
  · have hlhs : (∑ j ∈ C₀, if idx ∈ T_blk j then α ^ j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : idx ∉ T_blk j := fun ht ↦ hmem (Finset.mem_biUnion.mpr ⟨j, hj, ht⟩)
      simp [hnot]
    rw [hlhs, abs_zero]
    exact abs_nonneg _

/-- **Lemma `lem:reconstruction` (`main.tex:959-966`)**:
For `n ≥ 2`, precision `ε ∈ (0, 1)`, `K ≥ 1`, base `1 < α ≤ 1 + ε / 4`, contributing threshold
`β₀ = ε / (4 * K)`, importance threshold `β = β₀² / (72 * mmc(ℓ)² * K * log(9 n))`, and
count-approximation error `0 ≤ ε' ≤ ε / 4`:
if `x ∈ ℝⁿ` has all nonzero coordinates in `[1, α ^ K)`, `bHat i ≤ levelCount α x i` for all
`i ∈ [1, K]`, and `(1 - ε') * levelCount α x i ≤ bHat i` for all `β`-important levels `i`,
then letting `VHat = levelVectorOfCounts n α K bHat` and `V'` be the sum of all buckets
`i ∈ [1, K]` that are `β`-contributing in `VHat`
(`β * ℓ VHat ≤ ℓ (levelBucketOfCounts n α bHat i)`),
the rescaled reconstruction `(1 / α) • V'` satisfies
`(1 - ε) * ℓ(x) ≤ ℓ((1 / α) • V') ≤ ℓ(x)` (and `(1 - ε) * ℓ(x) ≤ ℓ(V') ≤ α * ℓ(x)`). -/
theorem levelVector_reconstruction {n : ℕ} (hn : 2 ≤ n) (ℓ : SymmetricNorm n)
    {ε α ε' : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hα1 : 1 < α) (hα2 : α ≤ 1 + ε / 4)
    (hε'1 : ε' ≤ ε / 4) {K : ℕ} (hK : 1 ≤ K)
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ j : Fin n, x j ≠ 0 → 1 ≤ |x j| ∧ |x j| < α ^ K)
    {bHat : ℕ → ℕ}
    (hb_le : ∀ i ∈ Finset.Icc 1 K, bHat i ≤ levelCount α x i)
    (hb_ge : ∀ i ∈ Finset.Icc 1 K,
      IsImportantLevel α
        ((ε / (4 * (K : ℝ))) ^ 2 / (72 * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ))))
        K x i →
      (1 - ε') * (levelCount α x i : ℝ) ≤ (bHat i : ℝ)) :
    let β := (ε / (4 * (K : ℝ))) ^ 2 / (72 * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ)))
    let VHat := levelVectorOfCounts n α K bHat
    let V' := ∑ i ∈ (Finset.Icc 1 K).filter (fun i ↦
        β * ℓ VHat ≤ ℓ (levelBucketOfCounts n α bHat i)),
      levelBucketOfCounts n α bHat i
    (1 - ε) * ℓ x ≤ ℓ ((1 / α) • V') ∧ ℓ ((1 / α) • V') ≤ ℓ x := by
  classical
  set β₀ : ℝ := ε / (4 * (K : ℝ))
  set β : ℝ := β₀ ^ 2 / (72 * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ)))
  set V := levelVector α K x
  set VHat := levelVectorOfCounts n α K bHat
  set C_hat := (Finset.Icc 1 K).filter (fun i ↦ β * ℓ VHat ≤ ℓ (levelBucketOfCounts n α bHat i))
  set V' := ∑ i ∈ C_hat, levelBucketOfCounts n α bHat i
  have hfit_all := sum_levelCount_le hα1 K x
  have hsand := norm_levelVector_sandwich ℓ hα1 hx
  -- Upper bound: `ℓ V' ≤ ℓ VHat ≤ ℓ V ≤ α * ℓ x`.
  have hV'_le_VHat : ℓ V' ≤ ℓ VHat := by
    rw [show VHat = ∑ i ∈ Finset.Icc 1 K, levelBucketOfCounts n α bHat i from
      levelVectorOfCounts_eq_sum_buckets n α K bHat]
    refine ℓ.le_of_abs_le fun idx ↦ ?_
    have hcoord : ∀ (S : Finset ℕ), (∑ i ∈ S, levelBucketOfCounts n α bHat i) idx =
        ∑ i ∈ S, levelBucketOfCounts n α bHat i idx := by
      intro S
      have h1 := map_sum (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
        (fun i ↦ levelBucketOfCounts n α bHat i) S
      exact (congrFun h1 idx).trans (Finset.sum_apply idx S _)
    rw [hcoord, hcoord]
    have hnn : ∀ i, 0 ≤ levelBucketOfCounts n α bHat i idx := fun i ↦ by
      rw [levelBucketOfCounts_apply]; split_ifs
      · exact pow_nonneg (by linarith) i
      · exact le_rfl
    rw [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i),
      abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ hnn i)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ ↦ hnn i)
  have hVHat_le_V : ℓ VHat ≤ ℓ V := by
    rw [show V = levelVectorOfCounts n α K (levelCount α x) from levelVector_eq α K x]
    exact norm_levelVectorOfCounts_mono ℓ hfit_all hb_le
  have hupper : ℓ ((1 / α) • V') ≤ ℓ x := by
    rw [ℓ.map_smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / α), one_div,
      inv_mul_le_iff₀ (by linarith : 0 < α)]
    exact (hV'_le_VHat.trans hVHat_le_V).trans hsand.2
  refine ⟨?_, hupper⟩
  by_cases hx0 : x = 0
  · subst hx0; simp [ℓ.apply_nonneg]
  have hx_pos : 0 < ℓ x := ℓ.apply_pos_of_ne_zero hx0
  have hV_pos : 0 < ℓ V := lt_of_lt_of_le hx_pos hsand.1
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hβ0_pos : 0 < β₀ := by positivity
  have hlog2 : (2 : ℝ) < Real.log (9 * (n : ℝ)) := two_lt_log_nine_mul (by omega)
  have hlog_pos : 0 < Real.log (9 * (n : ℝ)) := lt_trans (by norm_num) hlog2
  have hmmc_ge1 : 1 ≤ mmc ℓ := one_le_mmc ℓ
  have hβ_pos : 0 < β := by positivity
  -- Every `β₀`-contributing level of `x` is `β`-important, hence accurately estimated in `bHat`
  -- and kept in `C_hat`!
  set C₀ := (Finset.Icc 1 K).filter (IsContributingLevel ℓ α β₀ K x)
  have hC0_imp : ∀ i ∈ C₀, IsImportantLevel α β K x i := by
    intro i hi
    obtain ⟨hi_icc, hcontrib⟩ := Finset.mem_filter.mp hi
    have hnum := contributing_level_count_ge_sharp ℓ hα1 hβ0_pos hi_icc hV_pos hcontrib
    have hwt := contributing_level_weight_ge_sharp ℓ hα1 hβ0_pos hi_icc hV_pos hcontrib
    have hbi_pos : 1 ≤ levelCount α x i :=
      levelCount_pos_of_contributing ℓ hα1 hβ0_pos hi_icc hV_pos hcontrib
    rw [isImportantLevel_iff]
    constructor
    · set S := ∑ j ∈ Finset.Ioc i K, (levelCount α x j : ℝ)
      have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hβ_lt : β < β₀ ^ 2 / (36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ))) := by
        dsimp only [β]
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hpos1 : 0 < (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ)) :=
          mul_pos (sq_pos_of_pos (lt_of_lt_of_le zero_lt_one hmmc_ge1)) hlog_pos
        have hK36 : (36 : ℝ) < 72 * (K : ℝ) := by linarith
        have h1 : 36 * (mmc ℓ) ^ 2 * Real.log (9 * (n : ℝ)) <
            72 * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ)) := by
          have := mul_lt_mul_of_pos_right hK36 hpos1
          linarith
        exact mul_lt_mul_of_pos_left h1 (sq_pos_of_pos hβ0_pos)
      by_cases hS0 : S = 0
      · rw [hS0, mul_zero]; exact_mod_cast hbi_pos
      · have hS_pos : 0 < S := lt_of_le_of_ne hS_nn (Ne.symm hS0)
        exact (mul_lt_mul_of_pos_right hβ_lt hS_pos).trans_le hnum
    · have hβ_le : β ≤ β₀ ^ 2 / (36 * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ))) := by
        dsimp only [β]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hpos1 : 0 < β₀ ^ 2 * ((mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ))) := by
          positivity
        linarith
      have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 i, (levelCount α x j : ℝ) * α ^ (2 * j) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith) _)
      exact (mul_le_mul_of_nonneg_right hβ_le hsum_nn).trans hwt
  have hC0_sub : C₀ ⊆ C_hat := by
    intro i hi
    obtain ⟨hi_icc, hcontrib⟩ := Finset.mem_filter.mp hi
    have himp := hC0_imp i hi
    have hge := hb_ge i hi_icc himp
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
    have hfit_i : ∑ r ∈ Finset.Icc 1 i, levelCount α x r ≤ n :=
      (Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2)).trans hfit_all
    have hfit_hat_i : ∑ r ∈ Finset.Icc 1 i, bHat r ≤ n :=
      (Finset.sum_le_sum fun r hr ↦ hb_le r
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2 hr)).trans hfit_i
    have hbi_le_n : levelCount α x i ≤ n :=
      (Finset.single_le_sum (f := levelCount α x) (fun _ _ ↦ Nat.zero_le _) hi_icc).trans hfit_all
    -- Single-bucket shrinkage via `sum_div_card_mul_ones_le`:
    have hbucket_ge : (1 - ε') * ℓ (levelBucket α x i) ≤
        ℓ (levelBucketOfCounts n α bHat i) := by
      rw [levelBucket_eq, norm_levelBucketOfCounts ℓ hi1 hfit_i,
        norm_levelBucketOfCounts ℓ hi1 hfit_hat_i, abs_of_pos (pow_pos (by linarith) i)]
      by_cases hbi0 : levelCount α x i = 0
      · have hz : prefixOnesVec n 0 = 0 := by ext idx; simp [prefixOnesVec_apply]
        rw [hbi0, hz, ℓ.map_zero, mul_zero, mul_zero]
        exact mul_nonneg (pow_nonneg (by linarith) i) (ℓ.apply_nonneg _)
      · have hbi_pos : 1 ≤ levelCount α x i := Nat.pos_of_ne_zero hbi0
        have havg := (ℓ.restrict hbi_le_n).sum_div_card_mul_ones_le hbi_pos
          (prefixOnesVec (levelCount α x i) (bHat i))
        have hsum_ones : ∑ j : Fin (levelCount α x i),
            |prefixOnesVec (levelCount α x i) (bHat i) j| = (bHat i : ℝ) := by
          have hfilt : ∑ j : Fin (levelCount α x i),
              |prefixOnesVec (levelCount α x i) (bHat i) j| =
              ((Finset.univ.filter fun j : Fin (levelCount α x i) ↦ j.val < bHat i).card : ℝ) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hj : j.val < bHat i <;> simp [prefixOnesVec_apply, hj]
          rw [hfilt]
          have hcard : (Finset.univ.filter fun j : Fin (levelCount α x i) ↦
              j.val < bHat i).card = bHat i := by
            have hle_bi := hb_le i hi_icc
            calc
              (Finset.univ.filter fun j : Fin (levelCount α x i) ↦ j.val < bHat i).card
                  = (Finset.univ : Finset (Fin (bHat i))).card :=
                    Finset.card_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
                      (fun _ _ ↦ Finset.mem_univ _)
                      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
                      (fun r _ ↦ ⟨⟨r.val, lt_of_lt_of_le r.isLt hle_bi⟩, by simp [r.isLt], rfl⟩)
              _ = bHat i := Finset.card_fin _
          rw [hcard]
        have hemb1 : embedPrefix hbi_le_n (prefixOnesVec (levelCount α x i) (levelCount α x i)) =
            prefixOnesVec n (levelCount α x i) := by
          ext j; by_cases hj : j.val < levelCount α x i
          · simp [embedPrefix_apply_lt hbi_le_n _ j hj, prefixOnesVec_apply, hj]
          · simp [embedPrefix_apply_ge hbi_le_n _ j (Nat.not_lt.mp hj), prefixOnesVec_apply, hj]
        have hemb2 : embedPrefix hbi_le_n (prefixOnesVec (levelCount α x i) (bHat i)) =
            prefixOnesVec n (bHat i) := by
          have hle_bi := hb_le i hi_icc
          ext j; by_cases hj : j.val < levelCount α x i
          · simp [embedPrefix_apply_lt hbi_le_n _ j hj, prefixOnesVec_apply]
          · have hnot : ¬j.val < bHat i := by omega
            simp [embedPrefix_apply_ge hbi_le_n _ j (Nat.not_lt.mp hj), prefixOnesVec_apply, hnot]
        rw [hsum_ones, SymmetricNorm.restrict_apply, SymmetricNorm.restrict_apply,
          hemb1, hemb2] at havg
        have hbi_r_pos : (0 : ℝ) < (levelCount α x i : ℝ) := Nat.cast_pos.mpr hbi_pos
        have hfrac_ge : 1 - ε' ≤ (bHat i : ℝ) / (levelCount α x i : ℝ) :=
          (le_div_iff₀ hbi_r_pos).mpr hge
        have hones : (1 - ε') * ℓ (prefixOnesVec n (levelCount α x i)) ≤
            ℓ (prefixOnesVec n (bHat i)) :=
          (mul_le_mul_of_nonneg_right hfrac_ge (ℓ.apply_nonneg _)).trans havg
        have hmul := mul_le_mul_of_nonneg_left hones (pow_nonneg (show 0 ≤ α by linarith) i)
        linarith
    have hβ_le_prod : β ≤ (1 - ε') * β₀ := by
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hβ0_le : β₀ ≤ 1 / 4 := by
        dsimp only [β₀]; rw [div_le_iff₀ (by positivity)]; linarith
      have h1e : (3 / 4 : ℝ) ≤ 1 - ε' := by linarith
      have hdenom : (72 : ℝ) * (mmc ℓ) ^ 2 * (K : ℝ) * Real.log (9 * (n : ℝ)) ≥ 144 := by
        have h1 : (1 : ℝ) ≤ (mmc ℓ) ^ 2 := by nlinarith
        have h2 : (1 : ℝ) ≤ (mmc ℓ) ^ 2 * (K : ℝ) := by nlinarith
        nlinarith
      have hstep : β ≤ β₀ / 4 := by
        dsimp only [β]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      nlinarith
    refine Finset.mem_filter.mpr ⟨hi_icc, ?_⟩
    calc
      β * ℓ VHat ≤ β * ℓ V := mul_le_mul_of_nonneg_left hVHat_le_V hβ_pos.le
      _ ≤ ((1 - ε') * β₀) * ℓ V := mul_le_mul_of_nonneg_right hβ_le_prod (ℓ.apply_nonneg _)
      _ = (1 - ε') * (β₀ * ℓ V) := by ring
      _ ≤ (1 - ε') * ℓ (levelBucket α x i) :=
            mul_le_mul_of_nonneg_left (isContributingLevel_iff.mp hcontrib) (by linarith)
      _ ≤ ℓ (levelBucketOfCounts n α bHat i) := hbucket_ge
  -- Compare `V'` against the `C₀`-subvector of `VHat`, then use `norm_blocks_shrink_ge`!
  let S_blk (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun idx ↦
    (∑ j ∈ Finset.Ico 1 i, levelCount α x j) ≤ idx.val ∧
      idx.val < ∑ j ∈ Finset.Icc 1 i, levelCount α x j
  let T_blk (i : ℕ) : Finset (Fin n) := Finset.univ.filter fun idx ↦
    (∑ j ∈ Finset.Ico 1 i, levelCount α x j) ≤ idx.val ∧
      idx.val < (∑ j ∈ Finset.Ico 1 i, levelCount α x j) + bHat i
  have hsum_split : ∀ (f : ℕ → ℕ) (i : ℕ), 1 ≤ i →
      ∑ j ∈ Finset.Icc 1 i, f j = (∑ j ∈ Finset.Ico 1 i, f j) + f i := by
    intro f i hi
    have hins : insert i (Finset.Ico 1 i) = Finset.Icc 1 i := by
      ext j; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [← hins, Finset.sum_insert (by simp), add_comm]
  have hS_disj : Set.PairwiseDisjoint (↑C₀ : Set ℕ) S_blk := by
    intro i₁ hi₁ i₂ hi₂ hne
    refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
    simp only [S_blk, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : Finset.Icc 1 i₁ ⊆ Finset.Ico 1 i₂ := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have := Finset.sum_le_sum_of_subset hsub (f := levelCount α x); omega
    · have hsub : Finset.Icc 1 i₂ ⊆ Finset.Ico 1 i₁ := fun j hj ↦ by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hj ⊢; omega
      have := Finset.sum_le_sum_of_subset hsub (f := levelCount α x); omega
  have hT_sub_S : ∀ i ∈ C₀, T_blk i ⊆ S_blk i := by
    intro i hi idx hidx
    have hi_icc := (Finset.mem_filter.mp hi).1
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
    have hle_bi := hb_le i hi_icc
    simp only [T_blk, S_blk, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    rw [hsum_split (levelCount α x) i hi1]
    omega
  have hS_card : ∀ i ∈ C₀, (S_blk i).card = levelCount α x i := by
    intro i hi
    have hi_icc := (Finset.mem_filter.mp hi).1
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
    have hfit_i : ∑ j ∈ Finset.Icc 1 i, levelCount α x j ≤ n :=
      (Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2)).trans hfit_all
    rw [hsum_split (levelCount α x) i hi1] at hfit_i
    set off := ∑ j ∈ Finset.Ico 1 i, levelCount α x j
    calc
      (S_blk i).card = (Finset.univ : Finset (Fin (levelCount α x i))).card := by
        refine Finset.card_bij (fun idx hidx ↦ ⟨idx.val - off, by
          simp only [S_blk, Finset.mem_filter, Finset.mem_univ, true_and] at hidx
          rw [hsum_split (levelCount α x) i hi1] at hidx; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro a ha b hb heq
          simp only [S_blk, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hv := congrArg Fin.val heq; dsimp only at hv
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨off + r.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [S_blk, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hsum_split (levelCount α x) i hi1]; omega
      _ = levelCount α x i := Finset.card_fin _
  have hT_card : ∀ i ∈ C₀, (T_blk i).card = bHat i := by
    intro i hi
    have hi_icc := (Finset.mem_filter.mp hi).1
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi_icc).1
    have hle_bi := hb_le i hi_icc
    have hfit_i : ∑ j ∈ Finset.Icc 1 i, levelCount α x j ≤ n :=
      (Finset.sum_le_sum_of_subset
        (Finset.Icc_subset_Icc_right (Finset.mem_Icc.mp hi_icc).2)).trans hfit_all
    rw [hsum_split (levelCount α x) i hi1] at hfit_i
    set off := ∑ j ∈ Finset.Ico 1 i, levelCount α x j
    calc
      (T_blk i).card = (Finset.univ : Finset (Fin (bHat i))).card := by
        refine Finset.card_bij (fun idx hidx ↦ ⟨idx.val - off, by
          simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at hidx; omega⟩)
          (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
        · intro a ha b hb heq
          simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
          have hv := congrArg Fin.val heq; dsimp only at hv
          exact Fin.ext (by omega)
        · intro r _
          refine ⟨⟨off + r.val, by omega⟩, ?_, Fin.ext (by dsimp only; omega)⟩
          simp only [T_blk, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      _ = bHat i := Finset.card_fin _
  -- Build a permutation moving each `T_blk i` (`i ∈ C₀`) onto the corresponding `bHat` bucket!
  let vSub : EuclideanSpace ℝ (Fin n) :=
    ∑ i ∈ C₀, WithLp.toLp 2 (fun idx : Fin n ↦ if idx ∈ T_blk i then α ^ i else 0)
  have hvSub_le_V' : ℓ vSub ≤ ℓ V' :=
    norm_subblocks_le_sum_buckets ℓ hα1 hfit_all hb_le (Finset.filter_subset _ _) hC0_sub
  -- Now apply `norm_blocks_shrink_ge` + `norm_levelVector_contributing_sandwich`!
  have hshrink := norm_blocks_shrink_ge ℓ hS_disj hT_sub_S (fun i ↦ α ^ i)
    (fun i _ ↦ pow_nonneg (by linarith) i) (by linarith : ε' ≤ 1)
    (fun i hi ↦ by
      rw [hS_card i hi, hT_card i hi]
      exact hb_ge i (Finset.mem_filter.mp hi).1 (hC0_imp i hi))
  have hvFull_eq : (∑ i ∈ C₀, WithLp.toLp 2 (fun j : Fin n ↦ if j ∈ S_blk i then α ^ i else 0)) =
      ∑ i ∈ C₀, levelBucket α x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ext j
    simp [levelBucket_eq, levelBucketOfCounts_apply, S_blk]
  rw [hvFull_eq] at hshrink
  have hcontrib_sand := (norm_levelVector_contributing_sandwich ℓ hα1 hβ0_pos.le K x).1
  have hKβ0 : (K : ℝ) * β₀ = ε / 4 := by
    dsimp only [β₀]; field_simp [hK_pos.ne']
  rw [hKβ0] at hcontrib_sand
  have hV'_ge : (1 - ε / 4) * (1 - ε / 4) * ℓ x ≤ ℓ V' := by
    have h1 : (1 - ε / 4) * ℓ (∑ i ∈ C₀, levelBucket α x i) ≤ ℓ vSub :=
      (mul_le_mul_of_nonneg_right (by linarith : 1 - ε / 4 ≤ 1 - ε') (ℓ.apply_nonneg _)).trans
        hshrink
    have h2 : (1 - ε / 4) * ((1 - ε / 4) * ℓ V) ≤ (1 - ε / 4) * ℓ (∑ i ∈ C₀, levelBucket α x i) :=
      mul_le_mul_of_nonneg_left hcontrib_sand (by linarith)
    have h3 : (1 - ε / 4) * (1 - ε / 4) * ℓ x ≤ (1 - ε / 4) * ((1 - ε / 4) * ℓ V) := by
      have : (1 - ε / 4) * (1 - ε / 4) * ℓ x ≤ (1 - ε / 4) * (1 - ε / 4) * ℓ V :=
        mul_le_mul_of_nonneg_left hsand.1 (by nlinarith)
      linarith
    exact (h3.trans h2).trans (h1.trans hvSub_le_V')
  rw [ℓ.map_smul_eq_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / α), one_div,
    le_inv_mul_iff₀ (by linarith : 0 < α)]
  have hpoly : α * (1 - ε) ≤ (1 - ε / 4) * (1 - ε / 4) := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpoly (ℓ.apply_nonneg x)
  linarith

end Papers.arxiv_2109_01635
