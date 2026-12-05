module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaodong Wang, Fushing Hsieh, "An Encoding
   Approach for Stable Change Point Detection", arXiv:2105.05341 (v1),
   https://arxiv.org/abs/2105.05341. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_05341.MultiChangeConsistency

import Papers.arxiv_2105_05341.MultiChangeCounterexampleSetup
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Bernoulli.Basic

/-!
# Counterexample to the Literal Statement of Theorem 2

This module shows under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and
zero `sorry`s that Theorem 2 (`main.tex`, lines 332–340) of Wang and
Hsieh (2021), *An Encoding Approach for Stable Change Point Detection* (`arXiv:2105.05341v1`), is
false as literally stated without the channel-jump identification condition
`p j i.castSucc ≠ p j i.succ → j ∈ C i`.

## Main declarations

- `Papers.arxiv_2105_05341.multi_change_point_consistency_literal_false`: refutation of the
  unrepaired Theorem 2 statement on a 3-channel, 2-change-point (`k > 1`) product-Bernoulli model
  with strictly interior channel probabilities summing to `1` on every segment, true jumps in
  every channel at every change point, `C = ![{0, 1}, {2}]`, and full deterministic cut separation.

## Source correspondence

From `main.tex` (`arXiv:2105.05341v1`), Section 3.4:
- Literal Theorem 2 (lines 332–340): `multi_change_point_consistency_literal_false`.

## Formalization notes

See `Papers/arxiv_2105_05341/README.md` (`## Formalization Notes`) for the Case-1 note on
Theorem 2 and `MultiChangeConsistency.lean` for the repaired theorem
`multi_change_point_consistency`.
-/

public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set
open scoped BigOperators Topology unitInterval

namespace Papers.arxiv_2105_05341

private lemma ce_mem_badEmp_of_small_error {N : ℕ} (hN : 921600 ^ 4 + 10000 ≤ N)
    {τ : Fin 2 → ℕ} (hτ_ord : IsOrderedCuts N 2 τ) {ω : CeOmega}
    (hτ_min : ∀ τ' : Fin 2 → ℕ, IsOrderedCuts N 2 τ' →
      multiCutVariance (fun j t ↦ ceE N j t ω) ceC (ceτHatSeq N) N τ ≤
        multiCutVariance (fun j t ↦ ceE N j t ω) ceC (ceτHatSeq N) N τ')
    (herr : maxChangePointError (by decide : 1 ≤ 2) τ N ![0, 1 / 3, 2 / 3, 1] < 1 / 6) :
    ω ∈ ceBadEmp N := by
  by_contra hnot_bad
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
  let s : ℕ := Nat.sqrt N
  let m : ℕ := s / 2
  have hs_ge : 921600 ^ 2 ≤ s := Nat.le_sqrt.mpr (by norm_num at hN ⊢; omega)
  have hs_sq : s * s ≤ N := Nat.sqrt_le N
  have hm_ge : 424673280000 ≤ m := by omega
  have hs_small : 120 * s + 2 ≤ N := by nlinarith
  have hδ_le : ceDelta N ≤ 1 / 16777216 := by
    have h256 : (256 : ℝ) ^ (8 : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (show 256 ^ 8 ≤ N by norm_num at hN ⊢; omega)
    calc ceDelta N = (N : ℝ) ^ (-(3 : ℝ) / 8) := ceDelta_def N
      _ ≤ ((256 : ℝ) ^ (8 : ℝ)) ^ (-(3 : ℝ) / 8) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h256 (by norm_num)
      _ = (256 : ℝ) ^ ((8 : ℝ) * (-(3 : ℝ) / 8)) := by rw [← Real.rpow_mul (by norm_num)]
      _ = 1 / 16777216 := by norm_num
  let r : ℕ → EuclideanSpace ℝ (Fin 3) :=
    reconstructedParamVec (fun j t ↦ ceE N j t ω) (seqDetectedCuts ceC (ceτHatSeq N)) N
  have hcuts0 : seqDetectedCuts ceC (ceτHatSeq N) 0 = [N / 3] := by
    have hf : (Finset.univ : Finset (Fin 2)).filter (fun i ↦ (0 : Fin 3) ∈ ceC i) = {0} := by decide
    rw [seqDetectedCuts_def, hf, Finset.sort_singleton]; rfl
  have hcuts1 : seqDetectedCuts ceC (ceτHatSeq N) 1 = [N / 3 + s] := by
    have hf : (Finset.univ : Finset (Fin 2)).filter (fun i ↦ (1 : Fin 3) ∈ ceC i) = {0} := by decide
    rw [seqDetectedCuts_def, hf, Finset.sort_singleton]; rfl
  have hcuts2 : seqDetectedCuts ceC (ceτHatSeq N) 2 = [2 * N / 3] := by
    have hf : (Finset.univ : Finset (Fin 2)).filter (fun i ↦ (2 : Fin 3) ∈ ceC i) = {1} := by decide
    rw [seqDetectedCuts_def, hf, Finset.sort_singleton]; rfl
  let L₀ : ℝ := singleCutLeftEst (fun t ↦ ceE N 0 t ω) (N / 3)
  let R₀ : ℝ := singleCutRightEst (fun t ↦ ceE N 0 t ω) (N / 3) N
  let L₁ : ℝ := singleCutLeftEst (fun t ↦ ceE N 1 t ω) (N / 3 + s)
  let R₁ : ℝ := singleCutRightEst (fun t ↦ ceE N 1 t ω) (N / 3 + s) N
  let L₂ : ℝ := singleCutLeftEst (fun t ↦ ceE N 2 t ω) (2 * N / 3)
  let R₂ : ℝ := singleCutRightEst (fun t ↦ ceE N 2 t ω) (2 * N / 3) N
  have hr0L : ∀ t, 0 < t → t ≤ N / 3 → r t 0 = L₀ := fun t ht1 ht2 ↦ by
    rw [reconstructedParamVec_apply, hcuts0]
    exact piecewiseSegmentMean_single_cut_left _ (by omega) (by omega) ht1 ht2
  have hr0R : ∀ t, N / 3 < t → t ≤ N → r t 0 = R₀ := fun t ht1 ht2 ↦ by
    rw [reconstructedParamVec_apply, hcuts0]
    exact piecewiseSegmentMean_single_cut_right _ (by omega) (by omega) ht1 ht2
  have hr1L : ∀ t, 0 < t → t ≤ N / 3 + s → r t 1 = L₁ := fun t ht1 ht2 ↦ by
    rw [reconstructedParamVec_apply, hcuts1]
    exact piecewiseSegmentMean_single_cut_left _ (by omega) (by omega) ht1 ht2
  have hr1R : ∀ t, N / 3 + s < t → t ≤ N → r t 1 = R₁ := fun t ht1 ht2 ↦ by
    rw [reconstructedParamVec_apply, hcuts1]
    exact piecewiseSegmentMean_single_cut_right _ (by omega) (by omega) ht1 ht2
  have hr2L : ∀ t, 0 < t → t ≤ 2 * N / 3 → r t 2 = L₂ := fun t ht1 ht2 ↦ by
    rw [reconstructedParamVec_apply, hcuts2]
    exact piecewiseSegmentMean_single_cut_left _ (by omega) (by omega) ht1 ht2
  have hr2R : ∀ t, 2 * N / 3 < t → t ≤ N → r t 2 = R₂ := fun t ht1 ht2 ↦ by
    rw [reconstructedParamVec_apply, hcuts2]
    exact piecewiseSegmentMean_single_cut_right _ (by omega) (by omega) ht1 ht2
  have hL2_est : |L₂ - 3 / 8| ≤ 2 * ceDelta N := by
    have hc := ce_leftEst_sub_mean_le (2 * N / 3) (j := 2) hnot_bad (by omega) (by omega) (by omega)
    have htrue_sum : ∑ t ∈ Finset.Ioc 0 (2 * N / 3), cepTrue N 2 t =
        ((N / 3 : ℕ) : ℝ) * (1 / 2) + ((2 * N / 3 - N / 3 : ℕ) : ℝ) * (1 / 4) := by
      have hunion : Finset.Ioc 0 (2 * N / 3) =
          Finset.Ioc 0 (N / 3) ∪ Finset.Ioc (N / 3) (2 * N / 3) := by
        ext t; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ioc 0 (N / 3)) (Finset.Ioc (N / 3) (2 * N / 3)) :=
        Finset.disjoint_left.mpr fun t h1 h2 ↦ by simp at h1 h2; omega
      have hf1 : ∀ t ∈ Finset.Ioc 0 (N / 3), cepTrue N 2 t = 1 / 2 := fun t ht ↦ by
        simp only [Finset.mem_Ioc] at ht; simp [cepTrue_def, ht.2, ceP_def]
      have hf2 : ∀ t ∈ Finset.Ioc (N / 3) (2 * N / 3), cepTrue N 2 t = 1 / 4 := fun t ht ↦ by
        simp only [Finset.mem_Ioc] at ht
        simp [cepTrue_def, show ¬ t ≤ N / 3 by omega, ht.2, ceP_def]
      rw [hunion, Finset.sum_union hdisj, Finset.sum_congr rfl hf1, Finset.sum_congr rfl hf2,
        Finset.sum_const, Finset.sum_const, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero,
        nsmul_eq_mul, nsmul_eq_mul]
    have hq_rel : ((2 * N / 3 - N / 3 : ℕ) : ℝ) =
        ((2 * N / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ) := by exact_mod_cast Nat.cast_sub (by omega)
    have hq_diff : |2 * ((N / 3 : ℕ) : ℝ) - ((2 * N / 3 : ℕ) : ℝ)| ≤ 1 := by
      have h1' : 2 * ((N / 3 : ℕ) : ℝ) ≤ ((2 * N / 3 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 2 * (N / 3) ≤ 2 * N / 3)
      have h2' : ((2 * N / 3 : ℕ) : ℝ) ≤ 2 * ((N / 3 : ℕ) : ℝ) + 1 := by
        exact_mod_cast (by omega : 2 * N / 3 ≤ 2 * (N / 3) + 1)
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hq2_pos : (0 : ℝ) < ((2 * N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * N / 3)
    have hq2_ge : (N : ℝ) ≤ 2 * ((2 * N / 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : N ≤ 2 * (2 * N / 3))
    have htrue_close : |((2 * N / 3 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 (2 * N / 3), cepTrue N 2 t -
        3 / 8| ≤ (N : ℝ)⁻¹ := by
      rw [htrue_sum, hq_rel]
      have hid : ((2 * N / 3 : ℕ) : ℝ)⁻¹ * (((N / 3 : ℕ) : ℝ) * (1 / 2) +
          (((2 * N / 3 : ℕ) : ℝ) - ((N / 3 : ℕ) : ℝ)) * (1 / 4)) - 3 / 8 =
          (2 * ((N / 3 : ℕ) : ℝ) - ((2 * N / 3 : ℕ) : ℝ)) / (8 * ((2 * N / 3 : ℕ) : ℝ)) := by
        field_simp [hq2_pos.ne']; ring
      have h8q_pos : 0 < 8 * ((2 * N / 3 : ℕ) : ℝ) := by positivity
      rw [hid, abs_div, abs_of_pos h8q_pos]
      calc |2 * ((N / 3 : ℕ) : ℝ) - ((2 * N / 3 : ℕ) : ℝ)| / (8 * ((2 * N / 3 : ℕ) : ℝ))
          ≤ 1 / (8 * ((2 * N / 3 : ℕ) : ℝ)) := by gcongr
        _ ≤ 1 / (N : ℝ) := by gcongr; linarith
        _ = (N : ℝ)⁻¹ := one_div _
    have hinv_le : (N : ℝ)⁻¹ ≤ ceDelta N := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN_ge1 (by norm_num)
    have htri := abs_sub_le L₂
      (((2 * N / 3 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 (2 * N / 3), cepTrue N 2 t) (3 / 8)
    linarith [abs_le.mp hc, abs_le.mp htrue_close]
  have hR2_est : |R₂ - 3 / 8| ≤ ceDelta N := by
    have hc := ce_rightEst_sub_mean_le (2 * N / 3) (j := 2) hnot_bad (by omega) (by omega)
    have hlen_pos : (0 : ℝ) < ((N - 2 * N / 3 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < N - 2 * N / 3)
    have hf3 : ∀ t ∈ Finset.Ioc (2 * N / 3) N, cepTrue N 2 t = 3 / 8 := fun t ht ↦ by
      simp only [Finset.mem_Ioc] at ht
      simp [cepTrue_def, show ¬ t ≤ N / 3 by omega, show ¬ t ≤ 2 * N / 3 by omega, ceP_def]
    have hsum : ((N - 2 * N / 3 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc (2 * N / 3) N, cepTrue N 2 t =
        3 / 8 := by
      rw [Finset.sum_congr rfl hf3, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_assoc,
        inv_mul_cancel₀ hlen_pos.ne', one_mul]
    rwa [hsum] at hc
  let τAlt : Fin 2 → ℕ := ![N / 3, N / 3 + s]
  have hτAlt_ord : IsOrderedCuts N 2 τAlt := ⟨fun i₁ i₂ hij ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> simp [τAlt] at hij ⊢; omega,
    fun i ↦ by fin_cases i <;> simp [τAlt] <;> omega⟩
  have hAlt_ub : multiCutVariance (fun j t ↦ ceE N j t ω) ceC (ceτHatSeq N) N τAlt ≤
      18 * (N : ℝ) ^ (-(3 : ℝ) / 4) := by
    rw [multiCutVariance_def, withinGroupVariance_eq_sum_coord, Fin.sum_univ_three]
    have hseg : segmentIntervals N (List.ofFn τAlt) =
        [(0, N / 3), (N / 3, N / 3 + s), (N / 3 + s, N)] := by
      rw [segmentIntervals_ofFn_of_isOrderedCuts (by omega) hτAlt_ord]
      simp [List.ofFn_succ, extendedCut_def, τAlt]
    have h0_zero : withinGroupVariance (fun t ↦ EuclideanSpace.single (0 : Fin 3) (r t 0))
        N (List.ofFn τAlt) = 0 := by
      refine withinGroupVariance_eq_zero_of_piecewise_const _ N _ fun ab hab ↦ ?_
      rw [hseg] at hab; simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl
      · exact ⟨EuclideanSpace.single 0 L₀, fun t ht ↦ by
          simp only [Finset.mem_Ioc] at ht; rw [hr0L t ht.1 ht.2]⟩
      · exact ⟨EuclideanSpace.single 0 R₀, fun t ht ↦ by
          simp only [Finset.mem_Ioc] at ht; rw [hr0R t ht.1 (by omega)]⟩
      · exact ⟨EuclideanSpace.single 0 R₀, fun t ht ↦ by
          simp only [Finset.mem_Ioc] at ht; rw [hr0R t (by omega) ht.2]⟩
    have h1_zero : withinGroupVariance (fun t ↦ EuclideanSpace.single (1 : Fin 3) (r t 1))
        N (List.ofFn τAlt) = 0 := by
      refine withinGroupVariance_eq_zero_of_piecewise_const _ N _ fun ab hab ↦ ?_
      rw [hseg] at hab; simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with rfl | rfl | rfl
      · exact ⟨EuclideanSpace.single 1 L₁, fun t ht ↦ by
          simp only [Finset.mem_Ioc] at ht; rw [hr1L t ht.1 (by omega)]⟩
      · exact ⟨EuclideanSpace.single 1 L₁, fun t ht ↦ by
          simp only [Finset.mem_Ioc] at ht; rw [hr1L t (by omega) ht.2]⟩
      · exact ⟨EuclideanSpace.single 1 R₁, fun t ht ↦ by
          simp only [Finset.mem_Ioc] at ht; rw [hr1R t ht.1 ht.2]⟩
    have h2_le : withinGroupVariance (fun t ↦ EuclideanSpace.single (2 : Fin 3) (r t 2))
        N (List.ofFn τAlt) ≤ 18 * (N : ℝ) ^ (-(3 : ℝ) / 4) := by
      rw [withinGroupVariance_def, hseg]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      rw [ce_coordSegVar_eq_zero_of_const r (by omega) 2 L₂ (fun t ht ↦ by
            simp only [Finset.mem_Ioc] at ht; exact hr2L t ht.1 (by omega)),
          ce_coordSegVar_eq_zero_of_const r (by omega) 2 L₂ (fun t ht ↦ by
            simp only [Finset.mem_Ioc] at ht; exact hr2L t (by omega) (by omega)),
          zero_add, zero_add]
      let a3 := N / 3 + s
      have ha3_pos : (0 : ℝ) < ((N - a3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [Finset.sum_congr rfl fun t _ ↦ ce_single_sq_dev_eq r a3 N t 2]
      have hμ3 : ((Finset.Ioc a3 N).card : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc a3 N, r t 2 =
          segmentMeanVec r a3 N 2 := by rw [segmentMeanVec_apply, Nat.card_Ioc]
      have hvar_le : ∑ t ∈ Finset.Ioc a3 N, (r t 2 - segmentMeanVec r a3 N 2) ^ 2 ≤
          ((N - a3 : ℕ) : ℝ) * (R₂ - L₂) ^ 2 := by
        rw [← hμ3]
        refine (ce_sum_sq_sub_mean_le (Finset.Ioc a3 N) (fun t ↦ r t 2) L₂).trans ?_
        calc ∑ t ∈ Finset.Ioc a3 N, (r t 2 - L₂) ^ 2
            ≤ ∑ _t ∈ Finset.Ioc a3 N, (R₂ - L₂) ^ 2 := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              simp only [Finset.mem_Ioc] at ht
              by_cases ht23 : t ≤ 2 * N / 3
              · rw [hr2L t (by omega) ht23, sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
              · rw [hr2R t (by omega) ht.2]
          _ = ((N - a3 : ℕ) : ℝ) * (R₂ - L₂) ^ 2 := by
              rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
      have hRL_diff : |R₂ - L₂| ≤ 3 * ceDelta N := by
        have h1 := abs_sub_le R₂ (3 / 8) L₂
        rw [abs_sub_comm (3 / 8) L₂] at h1; linarith
      have hRL_sq : (R₂ - L₂) ^ 2 ≤ 18 * (N : ℝ) ^ (-(3 : ℝ) / 4) := by
        rw [← sq_abs]
        calc |R₂ - L₂| ^ 2 ≤ (3 * ceDelta N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hRL_diff 2
          _ = 9 * ((N : ℝ) ^ (-(3 : ℝ) / 8)) ^ (2 : ℕ) := by rw [ceDelta_def]; ring
          _ = 9 * (N : ℝ) ^ (-(3 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
          _ ≤ 18 * (N : ℝ) ^ (-(3 : ℝ) / 4) := by
              have := Real.rpow_nonneg hN_pos.le (-(3 : ℝ) / 4); linarith
      calc (∑ t ∈ Finset.Ioc a3 N, (r t 2 - segmentMeanVec r a3 N 2) ^ 2) / ((N - a3 : ℕ) : ℝ)
          ≤ (((N - a3 : ℕ) : ℝ) * (R₂ - L₂) ^ 2) / ((N - a3 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hvar_le ha3_pos.le
        _ = (R₂ - L₂) ^ 2 := mul_div_cancel_left₀ _ ha3_pos.ne'
        _ ≤ 18 * (N : ℝ) ^ (-(3 : ℝ) / 4) := hRL_sq
    linarith
  have hτ_seg : segmentIntervals N (List.ofFn τ) = [(0, τ 0), (τ 0, τ 1), (τ 1, N)] := by
    rw [segmentIntervals_ofFn_of_isOrderedCuts (by omega) hτ_ord]
    simp [List.ofFn_succ, extendedCut_def]
  rw [maxChangePointError_lt_iff] at herr
  have hτ1_err := abs_lt.mp (herr 1)
  have hγ2_eq : (![0, 1 / 3, 2 / 3, 1] : Fin 4 → ℝ) (Fin.succ 1).castSucc = 2 / 3 := rfl
  rw [hγ2_eq] at hτ1_err
  have hτ1_lo : N < 2 * τ 1 := by
    have hdiv1 : 1 / 2 < (τ 1 : ℝ) / (N : ℝ) := by linarith [hτ1_err.1]
    have hmul1 : (N : ℝ) < ((2 * τ 1 : ℕ) : ℝ) := by
      rw [lt_div_iff₀ hN_pos] at hdiv1; push_cast; linarith
    exact Nat.cast_lt.mp hmul1
  have hτ0_lt_N : τ 0 < N := (hτ_ord.2 0).2
  have hτ1_lt_N : τ 1 < N := (hτ_ord.2 1).2
  have hlow : (m : ℝ) / (12800 * (N : ℝ)) ≤
      multiCutVariance (fun j t ↦ ceE N j t ω) ceC (ceτHatSeq N) N τ := by
    rw [multiCutVariance_def]
    by_cases hcase : τ 0 ≤ N / 3 + m
    · have hL1_est : L₁ ≤ 1 / 4 + 1 / 320 + ceDelta N := by
        have hc := ce_leftEst_sub_mean_le (N / 3 + s) (j := 1)
          hnot_bad (by omega) (by omega) (by omega)
        have hlen_pos : (0 : ℝ) < ((N / 3 + s : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N / 3 + s)
        have htrue_sum : ∑ t ∈ Finset.Ioc 0 (N / 3 + s), cepTrue N 1 t =
            ((N / 3 : ℕ) : ℝ) * (1 / 4) + (s : ℝ) * (3 / 8) := by
          have hunion : Finset.Ioc 0 (N / 3 + s) =
              Finset.Ioc 0 (N / 3) ∪ Finset.Ioc (N / 3) (N / 3 + s) := by
            ext t; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ioc 0 (N / 3)) (Finset.Ioc (N / 3) (N / 3 + s)) :=
            Finset.disjoint_left.mpr fun t h1 h2 ↦ by simp at h1 h2; omega
          have hf1 : ∀ t ∈ Finset.Ioc 0 (N / 3), cepTrue N 1 t = 1 / 4 := fun t ht ↦ by
            simp only [Finset.mem_Ioc] at ht; simp [cepTrue_def, ht.2, ceP_def]
          have hf2 : ∀ t ∈ Finset.Ioc (N / 3) (N / 3 + s), cepTrue N 1 t = 3 / 8 := fun t ht ↦ by
            simp only [Finset.mem_Ioc] at ht
            simp [cepTrue_def, show ¬ t ≤ N / 3 by omega, show t ≤ 2 * N / 3 by omega, ceP_def]
          rw [hunion, Finset.sum_union hdisj, Finset.sum_congr rfl hf1, Finset.sum_congr rfl hf2,
            Finset.sum_const, Finset.sum_const, Nat.card_Ioc, Nat.card_Ioc, Nat.sub_zero,
            Nat.add_sub_cancel_left, nsmul_eq_mul, nsmul_eq_mul]
        have hs_ratio : (s : ℝ) / ((N / 3 + s : ℕ) : ℝ) ≤ 1 / 40 := by
          rw [div_le_div_iff₀ hlen_pos (by norm_num)]
          exact_mod_cast (by omega : s * 40 ≤ 1 * (N / 3 + s))
        have htrue_ub : ((N / 3 + s : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 (N / 3 + s), cepTrue N 1 t ≤
            1 / 4 + 1 / 320 := by
          rw [htrue_sum]
          have hid : ((N / 3 + s : ℕ) : ℝ)⁻¹ * (((N / 3 : ℕ) : ℝ) * (1 / 4) + (s : ℝ) * (3 / 8)) =
              1 / 4 + (1 / 8) * ((s : ℝ) / ((N / 3 + s : ℕ) : ℝ)) := by
            have hcast : ((N / 3 + s : ℕ) : ℝ) = ((N / 3 : ℕ) : ℝ) + (s : ℝ) := by push_cast; rfl
            rw [hcast] at hlen_pos ⊢; field_simp [hlen_pos.ne']; ring
          rw [hid]; linarith
        linarith [(abs_le.mp hc).2]
      have hR1_est : 5 / 16 - ceDelta N ≤ R₁ := by
        have hc := ce_rightEst_sub_mean_le (N / 3 + s) (j := 1) hnot_bad (by omega) (by omega)
        have hlen_pos : (0 : ℝ) < ((N - (N / 3 + s) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N - (N / 3 + s))
        have htrue_lb : 5 / 16 ≤ ((N - (N / 3 + s) : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.Ioc (N / 3 + s) N, cepTrue N 1 t := by
          calc (5 / 16 : ℝ) = ((N - (N / 3 + s) : ℕ) : ℝ)⁻¹ *
                ∑ _t ∈ Finset.Ioc (N / 3 + s) N, (5 / 16 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hlen_pos.ne', one_mul]
            _ ≤ ((N - (N / 3 + s) : ℕ) : ℝ)⁻¹ *
                ∑ t ∈ Finset.Ioc (N / 3 + s) N, cepTrue N 1 t := by
                gcongr with t ht
                simp only [Finset.mem_Ioc] at ht; rw [cepTrue_def]
                rw [ite_eq_right (by omega)]; split_ifs <;> simp [ceP_def]; norm_num
        linarith [(abs_le.mp hc).1]
      have hdiff1 : (1 / 32 : ℝ) ≤ |R₁ - L₁| := le_trans (by linarith) (le_abs_self (R₁ - L₁))
      let IL := Finset.Ioc (N / 3 + m) (N / 3 + 2 * m)
      let IR := Finset.Ioc (N / 3 + s) (N / 3 + s + m)
      have hcard_IL : IL.card = m := by dsimp only [IL]; rw [Nat.card_Ioc]; omega
      rw [← hcard_IL]
      refine ce_withinGroupVariance_ge_of_two_blocks r N τ (τ 0) (τ 1)
        (by rw [hτ_seg]; simp) hτ1_lt_N.le 1 IL IR (s - m) L₁ R₁
        (fun t ht ↦ by simp only [IL, Finset.mem_Ioc] at ht ⊢; omega)
        (fun t ht ↦ by simp only [IR, Finset.mem_Ioc] at ht ⊢; omega)
        (Finset.disjoint_left.mpr fun t h1 h2 ↦ by
          simp only [IL, IR, Finset.mem_Ioc] at h1 h2; omega)
        (by ext u; simp only [IL, IR, Finset.mem_image, Finset.mem_Ioc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨u - (s - m), ⟨by omega, by omega⟩, by omega⟩,
              fun ⟨t, ⟨h1, h2⟩, htu⟩ ↦ ⟨by omega, by omega⟩⟩)
        (fun t ht ↦ by simp only [IL, Finset.mem_Ioc] at ht; exact hr1L t (by omega) (by omega))
        (fun t ht ↦ by simp only [IL, Finset.mem_Ioc] at ht; exact hr1R _ (by omega) (by omega))
        hdiff1
    · push Not at hcase
      have hL0_est : L₀ ≤ 1 / 4 + ceDelta N := by
        have hc := ce_leftEst_sub_mean_le (N / 3) (j := 0) hnot_bad (by omega) (by omega) (by omega)
        have hlen_pos : (0 : ℝ) < ((N / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / 3)
        have hf0 : ∀ t ∈ Finset.Ioc 0 (N / 3), cepTrue N 0 t = 1 / 4 := fun t ht ↦ by
          simp only [Finset.mem_Ioc] at ht; simp [cepTrue_def, ht.2, ceP_def]
        have hsum : ((N / 3 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc 0 (N / 3), cepTrue N 0 t = 1 / 4 := by
          rw [Finset.sum_congr rfl hf0, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
            nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hlen_pos.ne', one_mul]
        rw [hsum] at hc; linarith [(abs_le.mp hc).2]
      have hR0_est : 5 / 16 - ceDelta N ≤ R₀ := by
        have hc := ce_rightEst_sub_mean_le (N / 3) (j := 0) hnot_bad (by omega) (by omega)
        have hlen_pos : (0 : ℝ) < ((N - N / 3 : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 0 < N - N / 3)
        have htrue_lb : 5 / 16 ≤ ((N - N / 3 : ℕ) : ℝ)⁻¹ *
            ∑ t ∈ Finset.Ioc (N / 3) N, cepTrue N 0 t := by
          calc (5 / 16 : ℝ) = ((N - N / 3 : ℕ) : ℝ)⁻¹ *
                ∑ _t ∈ Finset.Ioc (N / 3) N, (5 / 16 : ℝ) := by
                rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, ← mul_assoc,
                  inv_mul_cancel₀ hlen_pos.ne', one_mul]
            _ ≤ ((N - N / 3 : ℕ) : ℝ)⁻¹ * ∑ t ∈ Finset.Ioc (N / 3) N, cepTrue N 0 t := by
                gcongr with t ht
                simp only [Finset.mem_Ioc] at ht; rw [cepTrue_def]
                rw [ite_eq_right (by omega)]; split_ifs <;> simp [ceP_def]; norm_num
        linarith [(abs_le.mp hc).1]
      have hdiff0 : (1 / 32 : ℝ) ≤ |R₀ - L₀| := le_trans (by linarith) (le_abs_self (R₀ - L₀))
      let IL := Finset.Ioc (N / 3 - m) (N / 3)
      let IR := Finset.Ioc (N / 3) (N / 3 + m)
      have hcard_IL : IL.card = m := by dsimp only [IL]; rw [Nat.card_Ioc]; omega
      rw [← hcard_IL]
      refine ce_withinGroupVariance_ge_of_two_blocks r N τ 0 (τ 0)
        (by rw [hτ_seg]; simp) hτ0_lt_N.le 0 IL IR m L₀ R₀
        (fun t ht ↦ by simp only [IL, Finset.mem_Ioc] at ht ⊢; omega)
        (fun t ht ↦ by simp only [IR, Finset.mem_Ioc] at ht ⊢; omega)
        (Finset.disjoint_left.mpr fun t h1 h2 ↦ by
          simp only [IL, IR, Finset.mem_Ioc] at h1 h2; omega)
        (by ext u; simp only [IL, IR, Finset.mem_image, Finset.mem_Ioc]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨u - m, ⟨by omega, by omega⟩, by omega⟩,
              fun ⟨t, ⟨h1, h2⟩, htu⟩ ↦ ⟨by omega, by omega⟩⟩)
        (fun t ht ↦ by simp only [IL, Finset.mem_Ioc] at ht; exact hr0L t (by omega) ht.2)
        (fun t ht ↦ by simp only [IL, Finset.mem_Ioc] at ht; exact hr0R _ (by omega) (by omega))
        hdiff0
  have hstrict : 18 * (N : ℝ) ^ (-(3 : ℝ) / 4) < (m : ℝ) / (12800 * (N : ℝ)) := by
    rw [lt_div_iff₀ (by positivity)]
    have hrpow_mul : (N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ) = (N : ℝ) ^ (1 / 4 : ℝ) := by
      conv_lhs => rhs; rw [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hN_pos]; norm_num
    have hlhs : 18 * (N : ℝ) ^ (-(3 : ℝ) / 4) * (12800 * (N : ℝ)) =
        230400 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc 18 * (N : ℝ) ^ (-(3 : ℝ) / 4) * (12800 * (N : ℝ))
          = 230400 * ((N : ℝ) ^ (-(3 : ℝ) / 4) * (N : ℝ)) := by ring
        _ = 230400 * (N : ℝ) ^ (1 / 4 : ℝ) := by rw [hrpow_mul]
    rw [hlhs]
    have hN_lt_sq : N < (s + 1) * (s + 1) := Nat.lt_succ_sqrt N
    have hnat_pow : 230400 ^ 4 * N < m ^ 4 := by
      have hsp1 : s + 1 ≤ 2 * m + 2 := by omega
      have h1 : N < 16 * (m * m) := by nlinarith
      have h2 : 230400 ^ 4 * 16 ≤ m * m := by norm_num at hm_ge ⊢; nlinarith
      have h3 : 230400 ^ 4 * (16 * (m * m)) ≤ (m * m) * (m * m) := by
        linarith [Nat.mul_le_mul_right (m * m) h2]
      have h4 : 230400 ^ 4 * N < 230400 ^ 4 * (16 * (m * m)) :=
        Nat.mul_lt_mul_of_pos_left h1 (by positivity)
      have hm4 : (m * m) * (m * m) = m ^ 4 := by ring
      omega
    have hreal_pow : ((230400 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 < (m : ℝ) ^ 4 := by
      have hcast : ((230400 : ℝ) ^ 4) * (N : ℝ) < (m : ℝ) ^ 4 := by exact_mod_cast hnat_pow
      have hr4 : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]; norm_num
      rw [mul_pow, hr4]; exact hcast
    exact lt_of_pow_lt_pow_left₀ 4 (Nat.cast_nonneg m) hreal_pow
  have hmin := hτ_min τAlt hτAlt_ord
  linarith

/-- **Refutation of the literal statement of Theorem 2**: without the channel-jump equivalence
`p j i.castSucc ≠ p j i.succ → j ∈ C i`, the multi-cut within-group variance minimizer can fail
to converge to `γStar`, even when `k > 1`, all Bernoulli parameters lie in `(0, 1)` and sum to
`1` on every segment, every change point has jumping channels, every `j ∈ C i` jumps, and full
deterministic cut separation holds. -/
theorem multi_change_point_consistency_literal_false :
    ¬ (∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {V k : ℕ} (hk : 1 < k)
      (γStar : Fin (k + 2) → ℝ) (hγ_zero : γStar 0 = 0)
      (hγ_one : γStar (Fin.last (k + 1)) = 1) (hγ_mono : StrictMono γStar)
      (τStar : ℕ → Fin (k + 2) → ℕ)
      (hτStar_zero : ∀ N, τStar N 0 = 0)
      (hτStar_last : ∀ N, τStar N (Fin.last (k + 1)) = N)
      (hτStar_mono : ∀ N, k + 1 ≤ N → StrictMono (τStar N))
      (hτStar_lim : ∀ i : Fin (k + 2),
        Tendsto (fun N ↦ (τStar N i : ℝ) / (N : ℝ)) atTop (𝓝 (γStar i)))
      (p : Fin V → Fin (k + 1) → ℝ)
      (hp_Ioo : ∀ j m, p j m ∈ Set.Ioo (0 : ℝ) 1)
      (hp_sum : ∀ m : Fin (k + 1), ∑ j : Fin V, p j m = 1)
      (hp_jump : ∀ m : Fin k, ∃ j : Fin V, p j m.castSucc ≠ p j m.succ)
      (C : Fin k → Finset (Fin V)) (hC_ne : ∀ i : Fin k, (C i).Nonempty)
      (hC_sub : ∀ (i : Fin k) (j : Fin V), j ∈ C i → p j i.castSucc ≠ p j i.succ)
      (E : ℕ → Fin V → ℕ → Ω → ℕ) (hE_meas : ∀ N j t, Measurable (E N j t))
      (hE_bin : ∀ N j t ω, E N j t ω = 0 ∨ E N j t ω = 1)
      (hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
        (fun t : Fin N ↦ fun ω ↦ (E N j (t.1 + 1) ω : ℝ)) P)
      (hE_mean : ∀ N, k + 1 ≤ N → ∀ (m : Fin (k + 1)) (j : Fin V) (t : ℕ),
        τStar N m.castSucc < t → t ≤ τStar N m.succ → ∫ ω, (E N j t ω : ℝ) ∂P = p j m)
      (τHatSeq : ℕ → Fin V → Fin k → Ω → ℕ)
      (hτHatSeq_meas : ∀ N j i, Measurable (τHatSeq N j i))
      (hτHatSeq_lim : ∀ (i : Fin k) (j : Fin V), j ∈ C i → ∀ δ > 0, Tendsto
        (fun N ↦ P.real {ω | |(τHatSeq N j i ω : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < δ})
        atTop (𝓝 1))
      (hSep : ∃ N₀, ∀ N, N₀ ≤ N → ∀ ω,
        seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) ⟨0, Nat.zero_lt_of_lt hk⟩ <
          τStar N ⟨1, by omega⟩ ∧
        (∀ (i : Fin k) (hi : i.1 + 1 < k),
          seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) i +
            seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) ⟨i.1 + 1, hi⟩ <
            τStar N ⟨i.1 + 2, by omega⟩ - τStar N i.succ.castSucc) ∧
        seqCutMaxDev C (fun j i ↦ τHatSeq N j i ω) (τStar N) ⟨k - 1, by omega⟩ <
          N - τStar N ⟨k, by omega⟩)
      (τHat : ℕ → Ω → Fin k → ℕ) (hτHat_meas : ∀ N, Measurable (τHat N))
      (hτHat_ord : ∀ N ω, k + 1 ≤ N → IsOrderedCuts N k (τHat N ω))
      (hτHat_min : ∀ N ω (τ : Fin k → ℕ), k + 1 ≤ N → IsOrderedCuts N k τ →
        multiCutVariance (fun j t ↦ E N j t ω) C (fun j i ↦ τHatSeq N j i ω) N (τHat N ω) ≤
          multiCutVariance (fun j t ↦ E N j t ω) C (fun j i ↦ τHatSeq N j i ω) N τ),
      ∀ ε > 0, Tendsto
        (fun N ↦ P.real {ω | maxChangePointError (Nat.le_of_lt hk) (τHat N ω) N γStar < ε})
        atTop (𝓝 1)) := by
  intro hAll
  have hrow_prob : ∀ N, IsProbabilityMeasure (ceRowMeasure N) := isProbabilityMeasure_ceRowMeasure
  let P : Measure CeOmega := Measure.infinitePi ceRowMeasure
  have hP : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
  let γStar : Fin 4 → ℝ := ![0, 1 / 3, 2 / 3, 1]
  have hγ_mono : StrictMono γStar := fun i₁ i₂ hij ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> simp [γStar] at hij ⊢ <;> norm_num
  have hτStar_mono : ∀ N, 3 ≤ N → StrictMono (ceτStar N) := fun N hN i₁ i₂ hij ↦ by
    fin_cases i₁ <;> fin_cases i₂ <;> simp [ceτStar_def] at hij ⊢ <;> omega
  have hτStar_lim : ∀ i : Fin 4,
      Tendsto (fun N ↦ (ceτStar N i : ℝ) / (N : ℝ)) atTop (𝓝 (γStar i)) := by
    intro i; fin_cases i
    · simp [ceτStar_def, γStar]
    · simpa [ceτStar_def, γStar] using tendsto_mul_nat_div_three_ce 1
    · simpa [ceτStar_def, γStar] using tendsto_mul_nat_div_three_ce 2
    · have hev : ∀ᶠ N : ℕ in atTop,
          (ceτStar N (Fin.last 3) : ℝ) / (N : ℝ) = γStar (Fin.last 3) :=
        (eventually_ge_atTop 1).mono fun N hN ↦ by
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp [ceτStar_def, γStar, div_self hN_ne]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  have hE_meas : ∀ N j t, Measurable (ceE N j t) := fun N j t ↦ by
    change Measurable fun ω : CeOmega ↦
      if h : 1 ≤ t ∧ t ≤ N then (if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0) else 0
    by_cases h : 1 ≤ t ∧ t ≤ N
    · simp only [h]
      let s : Fin N := ⟨t - 1, by omega⟩
      have hpi : Measurable (fun ω : CeOmega ↦ ω N j s) :=
        (measurable_pi_apply s).comp ((measurable_pi_apply j).comp (measurable_pi_apply N))
      exact (measurable_from_top (f := fun z : ℕ ↦ if z = 1 then (1 : ℕ) else 0)).comp hpi
    · simp only [h, ↓reduceDIte]; exact measurable_const
  have hmp_chan : ∀ N j, MeasurePreserving (fun ω : CeOmega ↦ ω N j) P
      (Measure.pi fun t : Fin N ↦ Ber((1 : ℕ), 0, ceBernoulliParam N j t)) := fun N j ↦
    (measurePreserving_eval _ j).comp (measurePreserving_eval_infinitePi ceRowMeasure N)
  have hE_indep : ∀ N j, ProbabilityTheory.iIndepFun
      (fun t : Fin N ↦ fun ω ↦ (ceE N j (t.1 + 1) ω : ℝ)) P := fun N j ↦ by
    let φ : CeOmega → (Fin N → ℕ) := fun ω ↦ ω N j; have hmp := hmp_chan N j
    let Y : Fin N → (Fin N → ℕ) → ℝ := fun t y ↦ if y t = 1 then 1 else 0
    have hY_indep := iIndepFun_pi (X := fun (_ : Fin N) (z : ℕ) ↦ if z = 1 then (1 : ℝ) else 0)
      (fun _ ↦ (measurable_from_top (α := ℕ)).aemeasurable)
      (μ := fun t : Fin N ↦ Ber((1 : ℕ), 0, ceBernoulliParam N j t))
    have hfun_eq : (fun t : Fin N ↦ fun ω ↦ (ceE N j (t.1 + 1) ω : ℝ)) =
        fun t : Fin N ↦ Y t ∘ φ := by
      ext t ω; have ht2 : t.1 < N := t.2
      have hcond : 1 ≤ t.1 + 1 ∧ t.1 + 1 ≤ N := ⟨by omega, ht2⟩
      rw [ceE_def]; dsimp only [Function.comp_apply, Y, φ]; simp [hcond]
    rw [hfun_eq, iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul] at hY_indep
    have hinter : (⋂ i ∈ S, (Y i ∘ φ) ⁻¹' sets i) = φ ⁻¹' (⋂ i ∈ S, Y i ⁻¹' sets i) := by
      ext ω; simp
    have hY_meas : ∀ i : Fin N, Measurable (Y i) := fun i ↦
      (measurable_from_top (f := fun z : ℕ ↦ if z = 1 then (1 : ℝ) else 0)).comp
        (measurable_pi_apply i)
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, Y i ⁻¹' sets i) :=
      MeasurableSet.biInter (Finset.countable_toSet S) fun i hi ↦ (hY_meas i) (hsets i hi)
    rw [hinter, hmp.measure_preimage hmeas_inter.nullMeasurableSet, hY_indep S hsets]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Set.preimage_comp, hmp.measure_preimage ((hY_meas i) (hsets i hi)).nullMeasurableSet]
  have hexp_eval : ∀ (N : ℕ) (j : Fin 3) (t : Fin N),
      ∫ ω, (if ω N j t = 1 then (1 : ℝ) else 0) ∂P = (ceBernoulliParam N j t : ℝ) := by
    intro N j t; have hmp := (measurePreserving_eval _ t).comp (hmp_chan N j)
    let g : ℕ → ℕ := fun z ↦ if z = 1 then 1 else 0
    have hg_law : HasLaw (fun z : ℕ ↦ (g z : ℝ))
        Ber((1 : ℝ), 0, ceBernoulliParam N j t) Ber((1 : ℕ), 0, ceBernoulliParam N j t) := by
      have hg_map : Ber((1 : ℕ), 0, ceBernoulliParam N j t).map g =
          Ber((1 : ℕ), 0, ceBernoulliParam N j t) := by
        rw [map_bernoulliMeasure]; simp [g]
      have h1 := TauCeti.Probability.hasLaw_natCast_bernoulliMeasure (ceBernoulliParam N j t)
      rw [← hg_map] at h1; exact h1.comp ⟨measurable_from_top.aemeasurable, rfl⟩
    have hint := TauCeti.Probability.integral_of_hasLaw_bernoulliMeasure (hg_law.comp hmp.hasLaw)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)) hint
    dsimp only [g, Function.comp_apply]; split_ifs <;> simp
  have hE_mean_pTrue : ∀ N (j : Fin 3) (t : ℕ), 1 ≤ t → t ≤ N →
      ∫ ω, (ceE N j t ω : ℝ) ∂P = cepTrue N j t := by
    intro N j t ht1 htN
    have hcond : 1 ≤ t ∧ t ≤ N := ⟨ht1, htN⟩
    have hfun : (fun ω ↦ (ceE N j t ω : ℝ)) =
        fun ω ↦ if ω N j ⟨t - 1, by omega⟩ = 1 then 1 else 0 := by
      ext ω; rw [ceE_def]; simp [hcond]
    rw [hfun, hexp_eval, ceBernoulliParam_def, cepTrue_def]
    dsimp only
    have hsub1 : t - 1 + 1 = t := Nat.sub_add_cancel ht1
    rw [hsub1]; split_ifs <;> fin_cases j <;> simp [ceP_def]
  let τHat : ℕ → CeOmega → Fin 2 → ℕ := fun N ω ↦
    ceArgminCutList (fun τ ↦ multiCutVariance (fun j t ↦ ceE N j t ω) ceC (ceτHatSeq N) N τ) N
  have hcons := hAll P (V := 3) (k := 2) (by decide : 1 < 2)
    γStar rfl rfl hγ_mono ceτStar (fun _ ↦ rfl) (fun _ ↦ rfl) hτStar_mono hτStar_lim
    ceP
    (fun j m ↦ by fin_cases j <;> fin_cases m <;> simp [ceP_def] <;> norm_num)
    (fun m ↦ by fin_cases m <;> simp [Fin.sum_univ_three, ceP_def] <;> norm_num)
    (fun m ↦ by
      fin_cases m; exacts [⟨0, by simp [ceP_def]; norm_num⟩, ⟨2, by simp [ceP_def]; norm_num⟩])
    ceC (fun i ↦ by fin_cases i <;> simp [ceC_def])
    (fun i j hj ↦ by
      fin_cases i <;> fin_cases j <;> simp [ceC_def, ceP_def] at hj ⊢ <;> norm_num)
    ceE hE_meas (fun N j t ω ↦ by rw [ceE_def]; split_ifs <;> simp) hE_indep
    (fun N hN m j t ht1 ht2 ↦ by
      have hlt := hτStar_mono N hN (Fin.castSucc_lt_succ (i := m))
      have hleN := (hτStar_mono N hN).monotone (Fin.le_last m.succ)
      rw [hE_mean_pTrue N j t (by omega) (by simpa [ceτStar_def] using le_trans ht2 hleN)]
      rw [cepTrue_def]; fin_cases m <;> simp [ceτStar_def] at ht1 ht2
      · simp [ht2]
      · simp [show ¬ t ≤ N / 3 by omega, ht2]
      · simp [show ¬ t ≤ N / 3 by omega, show ¬ t ≤ 2 * N / 3 by omega])
    (fun N j i _ ↦ ceτHatSeq N j i) (fun _ _ _ ↦ measurable_const)
    (fun i j hj δ hδ ↦ by
      have hlim_ij : Tendsto (fun N ↦ ((ceτHatSeq N j i : ℕ) : ℝ) / (N : ℝ))
          atTop (𝓝 (γStar i.succ.castSucc)) := by
        fin_cases i <;> fin_cases j <;> simp [ceC_def] at hj
        · simpa [ceτHatSeq_def, γStar] using tendsto_mul_nat_div_three_ce 1
        · simpa [ceτHatSeq_def, γStar] using tendsto_nat_div_three_add_sqrt
        · simpa [ceτHatSeq_def, γStar] using tendsto_mul_nat_div_three_ce 2
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hlim_ij δ hδ
      have hev : ∀ᶠ N in atTop,
          P.real {ω | |(ceτHatSeq N j i : ℝ) / (N : ℝ) - γStar i.succ.castSucc| < δ} = 1 :=
        (eventually_ge_atTop N₀).mono fun N hN ↦ by
          have hset : {ω : CeOmega | |(ceτHatSeq N j i : ℝ) / (N : ℝ) -
            γStar i.succ.castSucc| < δ} =
              Set.univ := by ext ω; simpa [Real.dist_eq] using hN₀ N hN
          rw [hset]; simp [Measure.real_def]
      exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
    ⟨25, fun N hN _ ↦ by
      have hd0 : seqCutMaxDev ceC (ceτHatSeq N) (ceτStar N) 0 = Nat.sqrt N := by
        simp [seqCutMaxDev_def, ceC_def, ceτHatSeq_def, ceτStar_def]
      have hd1 : seqCutMaxDev ceC (ceτHatSeq N) (ceτStar N) 1 = 0 := by
        simp [seqCutMaxDev_def, ceC_def, ceτHatSeq_def, ceτStar_def]
      have hq_ge : 8 ≤ N / 3 := by omega
      have hN_lt : N < (N / 3) ^ 2 := by rw [sq]; nlinarith [show N ≤ 3 * (N / 3) + 2 by omega]
      have hs_lt : Nat.sqrt N < N / 3 := Nat.sqrt_lt'.mpr hN_lt
      refine ⟨?_, ?_, ?_⟩
      · change seqCutMaxDev ceC (ceτHatSeq N) (ceτStar N) 0 < ceτStar N 1
        rw [hd0, ceτStar_def]; exact hs_lt
      · intro i hi
        have hi0 : i = 0 := Fin.ext (by omega); subst hi0
        have hidx1 : (⟨(0 : Fin 2).1 + 1, hi⟩ : Fin 2) = 1 := rfl
        rw [hidx1]
        change seqCutMaxDev ceC (ceτHatSeq N) (ceτStar N) 0 +
            seqCutMaxDev ceC (ceτHatSeq N) (ceτStar N) 1 <
          ceτStar N 2 - ceτStar N 1
        rw [hd0, hd1, ceτStar_def]; simp; omega
      · change seqCutMaxDev ceC (ceτHatSeq N) (ceτStar N) 1 < N - ceτStar N 2
        rw [hd1, ceτStar_def]; simp; omega⟩
    τHat
    (fun N ↦ measurable_ceArgminCutList _
      (measurable_ceMultiCutVariance (ceE N) (hE_meas N) ceC (ceτHatSeq N) N) N)
    (fun N _ hN ↦ ceArgminCutList_isOrderedCuts _ hN)
    (fun _ _ _ _ hτ ↦ ceArgminCutList_min _ hτ)
    (1 / 6) (by norm_num)
  have hzero : Tendsto (fun N ↦ P.real {ω | maxChangePointError (Nat.le_of_lt (by decide : 1 < 2))
      (τHat N ω) N γStar < 1 / 6}) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (ceBadEmp_tendsto_zero P hE_meas hE_indep hE_mean_pTrue)
      (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      ((eventually_ge_atTop (921600 ^ 4 + 10000)).mono fun N hN ↦
        measureReal_mono fun ω hω_lt ↦
          ce_mem_badEmp_of_small_error hN (ceArgminCutList_isOrderedCuts _ (by omega))
            (fun _ hτ ↦ ceArgminCutList_min _ hτ) hω_lt)
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hcons hzero
  norm_num at h10

end Papers.arxiv_2105_05341

end
