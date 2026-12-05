module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingao Yuan, Zuofeng Shang, "Heterogeneous
   Dense Subhypergraph Detection", arXiv:2104.04047 (v1), https://arxiv.org/abs/2104.04047.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_04047.AdaptivePower

import Mathlib.Data.Nat.Choose.Bounds

/-!
# Boundary Helper Lemmas for Theorem 3.1 ($m = 4$)

This module provides reusable $m = 4$ factorial/binomial bounds, two-sided planted-measure
Chernoff concentration bounds, $m = 4$ odd-cut expectation bounds for constant half weights, and
deterministic/probabilistic estimator overshoot estimates used by the Theorem 3.1 boundary
counterexample in `AdaptiveCounterexample.lean`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ProbabilityTheory unitInterval ENNReal NNReal Topology

namespace Papers.arxiv_2104_04047

section AdaptiveCounterexampleHelpers

lemma choose_4_bounds_m4 {d : ℕ} (hd : 4 ≤ d) :
    ((d : ℝ) ^ 4 / 24) * (1 - 6 / (d : ℝ)) ≤ (d.choose 4 : ℝ) ∧
      (d.choose 4 : ℝ) ≤ (d : ℝ) ^ 4 / 24 := by
  have hdf := Nat.descFactorial_eq_factorial_mul_choose d 4
  have hfact : (4 : ℕ).factorial = 24 := by decide
  rw [hfact] at hdf
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
  have hcast :
      (24 : ℝ) * (d.choose 4 : ℝ) =
        ((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) := by
    have h1 : (24 * d.choose 4 : ℕ) = (d - 3) * ((d - 2) * ((d - 1) * d)) := hdf.symm
    have h2 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub (by omega : 3 ≤ d), Nat.cast_sub (by omega : 2 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ d)] at h2
    linarith only [h2]
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlow_poly : (d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3 ≤
      ((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) := by
    have hdiff : ((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) -
        ((d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3) =
        (11 * (d : ℝ) - 6) * (d : ℝ) := by ring
    have hpos : 0 ≤ (11 * (d : ℝ) - 6) * (d : ℝ) := mul_nonneg (by linarith) hd_pos.le
    linarith only [hdiff, hpos]
  have hupp_poly : ((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) ≤ (d : ℝ) ^ 4 := by
    have h1 : (d : ℝ) - 3 ≤ (d : ℝ) := by linarith
    have h2 : (d : ℝ) - 2 ≤ (d : ℝ) := by linarith
    have h3 : (d : ℝ) - 1 ≤ (d : ℝ) := by linarith
    have h0_2 : 0 ≤ (d : ℝ) - 2 := by linarith
    have h0_1 : 0 ≤ (d : ℝ) - 1 := by linarith
    have ha := mul_le_mul h1 h2 h0_2 hd_pos.le
    have hb := mul_le_mul ha h3 h0_1 (mul_nonneg hd_pos.le hd_pos.le)
    have hc := mul_le_mul_of_nonneg_right hb hd_pos.le
    linarith only [hc]
  refine ⟨?_, ?_⟩
  · have hleft : ((d : ℝ) ^ 4 / 24) * (1 - 6 / (d : ℝ)) =
        ((d : ℝ) ^ 4 - 6 * (d : ℝ) ^ 3) / 24 := by
      field_simp [hd_pos.ne']
    rw [hleft]; linarith only [hcast, hlow_poly]
  · linarith only [hcast, hupp_poly]

lemma choose_4_exact_upp_m4 {d : ℕ} (hd : 4 ≤ d) :
    ((d.choose 4 : ℝ) / 16) ≤ ((d : ℝ) ^ 4 / 384) * (1 - 3 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdf := Nat.descFactorial_eq_factorial_mul_choose d 4
  have hfact : (4 : ℕ).factorial = 24 := by decide
  rw [hfact] at hdf
  simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
  have hcast :
      (24 : ℝ) * (d.choose 4 : ℝ) =
        ((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) := by
    have h1 : (24 * d.choose 4 : ℕ) = (d - 3) * ((d - 2) * ((d - 1) * d)) := hdf.symm
    have h2 := congrArg (Nat.cast (R := ℝ)) h1
    push_cast [Nat.cast_sub (by omega : 3 ≤ d), Nat.cast_sub (by omega : 2 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ d)] at h2
    linarith only [h2]
  have hd_ge4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hpoly : ((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) ≤
      (d : ℝ) ^ 4 - 3 * (d : ℝ) ^ 3 := by
    have hdiff : ((d : ℝ) ^ 4 - 3 * (d : ℝ) ^ 3) -
        ((d : ℝ) - 3) * ((d : ℝ) - 2) * ((d : ℝ) - 1) * (d : ℝ) =
        (d : ℝ) * (3 * (d : ℝ) ^ 2 - 11 * (d : ℝ) + 6) := by ring
    have hquad : 0 ≤ 3 * (d : ℝ) ^ 2 - 11 * (d : ℝ) + 6 := by nlinarith only [hd_ge4]
    linarith only [hdiff, mul_nonneg hd_pos.le hquad]
  have hdiv_eq : ((d : ℝ) ^ 4 / 384) * (1 - 3 / (d : ℝ)) =
      ((d : ℝ) ^ 4 - 3 * (d : ℝ) ^ 3) / 384 := by
    field_simp [hd_pos.ne']
  rw [hdiv_eq]; linarith only [hcast, hpoly]

lemma pow_fourth_lower_bound_m4 {x : ℝ} (hx : 10000 ≤ x) :
    1 - 1 / (2 * x) ≤ (1 - 1 / (8 * x)) ^ 4 := by
  have hx_pos : 0 < x := by linarith only [hx]
  have h16_nn : 0 ≤ 1 / (16 * x ^ 2) :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg hx_pos.le 2))
  have h64_nn : 0 ≤ 1 / (64 * x ^ 2) :=
    div_nonneg zero_le_one (mul_nonneg (by norm_num) (pow_nonneg hx_pos.le 2))
  have hsq : 1 - 1 / (4 * x) ≤ (1 - 1 / (8 * x)) ^ 2 := by
    have hid : (1 - 1 / (8 * x)) ^ 2 = 1 - 1 / (4 * x) + 1 / (64 * x ^ 2) := by
      field_simp [hx_pos.ne']; ring
    nlinarith only [hid, h64_nn]
  have hquad : (1 - 1 / (4 * x)) ^ 2 ≤ ((1 - 1 / (8 * x)) ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by
      have : 1 / (4 * x) ≤ 1 := by
        rw [div_le_one (mul_pos (by norm_num) hx_pos)]; linarith only [hx]
      linarith only [this]) hsq 2
  have h14_sq : 1 - 1 / (2 * x) ≤ (1 - 1 / (4 * x)) ^ 2 := by
    have hid : (1 - 1 / (4 * x)) ^ 2 = 1 - 1 / (2 * x) + 1 / (16 * x ^ 2) := by
      field_simp [hx_pos.ne']; ring
    linarith only [hid, h16_nn]
  calc 1 - 1 / (2 * x) ≤ (1 - 1 / (4 * x)) ^ 2 := h14_sq
    _ ≤ ((1 - 1 / (8 * x)) ^ 2) ^ 2 := hquad
    _ = (1 - 1 / (8 * x)) ^ 4 := by ring

lemma plantedMeasure_real_abs_sum_div_sub_one_gt_le {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) (ρ : ℝ)
    (s : Finset (Hyperedge m N)) {μ δ : ℝ} (hμ_eq : ∑ e ∈ s, (plantedProb p S ρ e : ℝ) = μ)
    (hμ : 0 < μ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    (plantedMeasure p S ρ).real {ω | |(∑ e ∈ s, (ω e : ℝ)) / μ - 1| > δ} ≤
      Real.exp (-μ * klRate δ) + Real.exp (-μ * klRate (-δ)) := by
  have hae_meas : ∀ e : Hyperedge m N,
      AEMeasurable (fun ω : HypergraphSample m N ↦ (ω e : ℝ)) (plantedMeasure p S ρ) :=
    fun e ↦ measurable_from_top.comp_aemeasurable (hasLaw_eval_plantedMeasure p S ρ e).aemeasurable
  have hae_icc : ∀ e : Hyperedge m N,
      ∀ᵐ ω ∂(plantedMeasure p S ρ), (ω e : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    have h01 : ∀ᵐ ω ∂(plantedMeasure p S ρ), ω e ∈ ({0, 1} : Set ℕ) := by
      have hm : Measurable (fun x : ℕ ↦ x ∈ ({0, 1} : Set ℕ)) := measurable_from_top
      rw [(hasLaw_eval_plantedMeasure p S ρ e).ae_iff hm, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem (plantedProb p S ρ e)
        MeasurableSpace.measurableSet_top (by simp) (by simp)
    refine h01.mono fun ω hω ↦ ?_
    rcases Set.mem_insert_iff.mp hω with h0 | h1
    · simp [h0]
    · rw [Set.mem_singleton_iff] at h1; simp [h1]
  have hsum : (∑ e ∈ s, ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ)) = μ := by
    have hint : ∀ e : Hyperedge m N,
        ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ) = (plantedProb p S ρ e : ℝ) := by
      intro e
      have hlaw1 := hasLaw_eval_plantedMeasure p S ρ e
      have hlaw0 := hasLaw_eval_nullMeasure (plantedProb p S ρ) e
      have h1 : ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ) =
          ∫ x : ℕ, (x : ℝ) ∂Ber((1 : ℕ), 0, plantedProb p S ρ e) := by
        rw [← hlaw1.map_eq,
          integral_map hlaw1.aemeasurable measurable_from_top.aestronglyMeasurable]
      have h0 : ∫ ω, (ω e : ℝ) ∂(nullMeasure (plantedProb p S ρ)) =
          ∫ x : ℕ, (x : ℝ) ∂Ber((1 : ℕ), 0, plantedProb p S ρ e) := by
        rw [← hlaw0.map_eq,
          integral_map hlaw0.aemeasurable measurable_from_top.aestronglyMeasurable]
      rw [h1, ← h0, integral_cast_eval_nullMeasure]
    simp_rw [hint]; exact hμ_eq
  have hupp :=
    (iIndepFun_cast_eval_plantedMeasure p S ρ).measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := s) (fun e _ ↦ hae_meas e) (fun e _ ↦ hae_icc e) hδ0.le
  have hlow :=
    (iIndepFun_cast_eval_plantedMeasure p S ρ).measureReal_sum_le_one_sub_mul_le_exp_bennettRate
      (s := s) (fun e _ ↦ hae_meas e) (fun e _ ↦ hae_icc e) hδ0.le hδ1
  rw [hsum, ← klRate_def] at hupp hlow
  have hsub :
      {ω : HypergraphSample m N | |(∑ e ∈ s, (ω e : ℝ)) / μ - 1| > δ} ⊆
        {ω | (1 + δ) * μ ≤ ∑ e ∈ s, (ω e : ℝ)} ∪
          {ω | ∑ e ∈ s, (ω e : ℝ) ≤ (1 - δ) * μ} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, gt_iff_lt, lt_abs] at hω
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases hω with hgt | hlt
    · left
      have h1 : δ + 1 < (∑ e ∈ s, (ω e : ℝ)) / μ := by linarith
      exact ((lt_div_iff₀ hμ).mp h1).le.trans_eq' (by ring)
    · right
      have h1 : (∑ e ∈ s, (ω e : ℝ)) / μ < 1 - δ := by linarith
      exact ((div_lt_iff₀ hμ).mp h1).le
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hupp hlow)

lemma plantedMeasure_real_subEdgeCount_ge_one_add_mul_le_exp_klRate {m N : ℕ}
    (p : Hyperedge m N → unitInterval) (S : Finset (Fin N)) (ρ : ℝ) (D : Finset (Fin N))
    {δ : ℝ} (hδ : 0 ≤ δ) :
    (plantedMeasure p S ρ).real
        {ω | (1 + δ) * nullExpectedEdges (plantedProb p S ρ) D ≤ subEdgeCount D ω} ≤
      Real.exp (-nullExpectedEdges (plantedProb p S ρ) D * klRate δ) := by
  have hae_meas : ∀ e : Hyperedge m N,
      AEMeasurable (fun ω : HypergraphSample m N ↦ (ω e : ℝ)) (plantedMeasure p S ρ) :=
    fun e ↦ measurable_from_top.comp_aemeasurable (hasLaw_eval_plantedMeasure p S ρ e).aemeasurable
  have hae_icc : ∀ e : Hyperedge m N,
      ∀ᵐ ω ∂(plantedMeasure p S ρ), (ω e : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    intro e
    have h01 : ∀ᵐ ω ∂(plantedMeasure p S ρ), ω e ∈ ({0, 1} : Set ℕ) := by
      have hm : Measurable (fun x : ℕ ↦ x ∈ ({0, 1} : Set ℕ)) := measurable_from_top
      rw [(hasLaw_eval_plantedMeasure p S ρ e).ae_iff hm, ae_iff]
      exact bernoulliMeasure_apply_of_notMem_of_notMem (plantedProb p S ρ e)
        MeasurableSpace.measurableSet_top (by simp) (by simp)
    refine h01.mono fun ω hω ↦ ?_
    rcases Set.mem_insert_iff.mp hω with h0 | h1
    · simp [h0]
    · rw [Set.mem_singleton_iff] at h1; simp [h1]
  have hsum : (∑ e ∈ subHyperedges m D, ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ)) =
      nullExpectedEdges (plantedProb p S ρ) D := by
    have hint : ∀ e : Hyperedge m N,
        ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ) = (plantedProb p S ρ e : ℝ) := by
      intro e
      have hlaw1 := hasLaw_eval_plantedMeasure p S ρ e
      have hlaw0 := hasLaw_eval_nullMeasure (plantedProb p S ρ) e
      have h1 : ∫ ω, (ω e : ℝ) ∂(plantedMeasure p S ρ) =
          ∫ x : ℕ, (x : ℝ) ∂Ber((1 : ℕ), 0, plantedProb p S ρ e) := by
        rw [← hlaw1.map_eq,
          integral_map hlaw1.aemeasurable measurable_from_top.aestronglyMeasurable]
      have h0 : ∫ ω, (ω e : ℝ) ∂(nullMeasure (plantedProb p S ρ)) =
          ∫ x : ℕ, (x : ℝ) ∂Ber((1 : ℕ), 0, plantedProb p S ρ e) := by
        rw [← hlaw0.map_eq,
          integral_map hlaw0.aemeasurable measurable_from_top.aestronglyMeasurable]
      rw [h1, ← h0, integral_cast_eval_nullMeasure]
    simp_rw [hint, nullExpectedEdges_def]
  have hbound :=
    (iIndepFun_cast_eval_plantedMeasure p S ρ).measureReal_sum_ge_one_add_mul_le_exp_bennettRate
      (s := subHyperedges m D) (fun e _ ↦ hae_meas e) (fun e _ ↦ hae_icc e) hδ
  simpa only [hsum, subEdgeCount_def, klRate_def] using hbound

lemma nullExpectedOddCut_const_half_m4 {N : ℕ} (W : Fin N → unitInterval)
    (hW : ∀ i, (W i : ℝ) = 1 / 2) {D : Finset (Fin N)} (_hD : 4 ≤ D.card)
    (hDc : 4 ≤ N - D.card) :
    ((4 * (D.card : ℝ) * ((N - D.card : ℕ) : ℝ) ^ 3 / 24) * (1 - 16 / ((N - D.card : ℕ) : ℝ)) *
        (1 / 16 : ℝ) ≤
      nullExpectedOddCut (rankOneProb (m := 4) W) D) ∧
    nullExpectedOddCut (rankOneProb (m := 4) W) D ≤
      idealOddCutWeightSum 4 W D := by
  have hupp := nullExpectedOddCut_le_idealOddCutWeightSum (m := 4) (by decide) W D
  refine ⟨?_, hupp⟩
  have hm1 : 1 ≤ 4 := by decide
  have h1 := weightSum_mul_nullExpectedEdges_compl_le_nullExpectedOddCut hm1 W D
  have hWD : weightSum W D = (D.card : ℝ) / 2 := by
    rw [weightSum_def, Finset.sum_congr rfl fun i _ ↦ hW i, Finset.sum_const, nsmul_eq_mul]; ring
  have hcompl_card : Dᶜ.card = N - D.card := by simp [Finset.card_compl]
  have hchoose3 : ((Dᶜ.card : ℕ).choose 3 : ℝ) ≥
      ((N - D.card : ℕ) : ℝ) ^ 3 / 6 * (1 - 3 / ((N - D.card : ℕ) : ℝ)) := by
    rw [hcompl_card]
    have hDc3 : 3 ≤ N - D.card := by omega
    have hdf := Nat.descFactorial_eq_factorial_mul_choose (N - D.card) 3
    have hfact : (3 : ℕ).factorial = 6 := by decide
    rw [hfact] at hdf
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one] at hdf
    have hcast : 6 * (((N - D.card : ℕ).choose 3 : ℕ) : ℝ) =
        (((N - D.card : ℕ) : ℝ) - 2) * (((N - D.card : ℕ) : ℝ) - 1) *
          ((N - D.card : ℕ) : ℝ) := by
      have h1' : (6 * (N - D.card).choose 3 : ℕ) =
          (N - D.card - 2) * ((N - D.card - 1) * (N - D.card)) := hdf.symm
      have h2' := congrArg (Nat.cast (R := ℝ)) h1'
      push_cast [Nat.cast_sub (by omega : 2 ≤ N - D.card),
        Nat.cast_sub (by omega : 1 ≤ N - D.card)] at h2'
      linarith only [h2']
    have hx_pos : (0 : ℝ) < ((N - D.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - D.card)
    have hpoly : ((N - D.card : ℕ) : ℝ) ^ 3 - 3 * ((N - D.card : ℕ) : ℝ) ^ 2 ≤
        (((N - D.card : ℕ) : ℝ) - 2) * (((N - D.card : ℕ) : ℝ) - 1) *
          ((N - D.card : ℕ) : ℝ) := by
      nlinarith [sq_nonneg ((N - D.card : ℕ) : ℝ)]
    have heq : ((N - D.card : ℕ) : ℝ) ^ 3 / 6 * (1 - 3 / ((N - D.card : ℕ) : ℝ)) =
        (((N - D.card : ℕ) : ℝ) ^ 3 - 3 * ((N - D.card : ℕ) : ℝ) ^ 2) / 6 := by
      field_simp [hx_pos.ne']
    rw [ge_iff_le, heq]; linarith only [hcast, hpoly]
  have hDc_pos : (0 : ℝ) < ((N - D.card : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - D.card)
  have h16 : 1 - 16 / ((N - D.card : ℕ) : ℝ) ≤ 1 - 3 / ((N - D.card : ℕ) : ℝ) := by
    gcongr; norm_num
  have hexp3 : nullExpectedEdges (rankOneProb (m := 3) W) Dᶜ =
      ((Dᶜ.card : ℕ).choose 3 : ℝ) * (1 / 8 : ℝ) := by
    rw [nullExpectedEdges_def]
    have hterm : ∀ e ∈ subHyperedges 3 Dᶜ, (rankOneProb (m := 3) W e : ℝ) = 1 / 8 := by
      intro e _
      rw [coe_rankOneProb, Finset.prod_congr rfl fun i _ ↦ hW i, Finset.prod_const,
        card_coe_hyperedge]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_subHyperedges, nsmul_eq_mul]
  have hD_nn : 0 ≤ (D.card : ℝ) / 2 := by positivity
  calc (4 * (D.card : ℝ) * ((N - D.card : ℕ) : ℝ) ^ 3 / 24) * (1 - 16 / ((N - D.card : ℕ) : ℝ)) *
        (1 / 16 : ℝ)
      = ((D.card : ℝ) / 2) *
          ((((N - D.card : ℕ) : ℝ) ^ 3 / 6 * (1 - 16 / ((N - D.card : ℕ) : ℝ))) *
            (1 / 8 : ℝ)) := by ring
    _ ≤ ((D.card : ℝ) / 2) *
          ((((N - D.card : ℕ) : ℝ) ^ 3 / 6 * (1 - 3 / ((N - D.card : ℕ) : ℝ))) *
            (1 / 8 : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h16 (by positivity)) (by positivity)) hD_nn
    _ ≤ weightSum W D * nullExpectedEdges (rankOneProb (m := 3) W) Dᶜ := by
        rw [hWD, hexp3]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hchoose3 (by positivity)) hD_nn
    _ ≤ nullExpectedOddCut (rankOneProb (m := 4) W) D := h1

lemma counterexample_m4_signal_and_cond3 :
    let M : ℕ → ℕ := fun k ↦ k + 10000
    let n : ℕ → ℕ := fun k ↦ (M k) ^ 2
    let N : ℕ → ℕ := fun k ↦ (M k) ^ 4
    let half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let W : ∀ k, Fin (N k) → unitInterval := fun _ _ ↦ half
    let ρ : ∀ k, Finset (Fin (N k)) → ℝ := fun k _ ↦ 1 + 1 / (n k : ℝ)
    Filter.Tendsto (fun k ↦ sInf ((fun S ↦ ρ k S *
      nullExpectedEdges (rankOneProb (m := 4) (W k))
        (optimalSignalSubset (rankOneProb (m := 4) (W k)) S)) ''
      {S : Finset (Fin (N k)) | S.card = n k})) Filter.atTop Filter.atTop ∧
    (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
      ∀ k (S : Finset (Fin (N k))), S.card = n k →
        1 + ε ≤ maxSubsetSignalRatio (rankOneProb (m := 4) (W k)) S * klRate (ρ k S - 1)) := by
  intro M n N half W ρ
  have hM10000 : ∀ k, 10000 ≤ M k := fun k ↦ by dsimp [M]; omega
  have hM_rge : ∀ k, (10000 : ℝ) ≤ (M k : ℝ) := fun k ↦ by exact_mod_cast hM10000 k
  have hM_pos : ∀ k, (0 : ℝ) < (M k : ℝ) := fun k ↦ by linarith [hM_rge k]
  have hn_cast : ∀ k, (n k : ℝ) = (M k : ℝ) ^ 2 := fun k ↦ by dsimp [n]; push_cast; ring
  have hN_cast : ∀ k, (N k : ℝ) = (M k : ℝ) ^ 4 := fun k ↦ by dsimp [N]; push_cast; ring
  have hn_ge : ∀ k, 10 ^ 8 ≤ n k := fun k ↦ by dsimp [n]; have := hM10000 k; nlinarith
  have hn_lt_N : ∀ k, 4 ≤ n k ∧ n k < N k := fun k ↦ by
    refine ⟨by have := hn_ge k; omega, ?_⟩
    dsimp [n, N]; have := hM10000 k
    calc (M k) ^ 2 = (M k) ^ 2 * 1 := by ring
      _ < (M k) ^ 2 * (M k) ^ 2 :=
          Nat.mul_lt_mul_of_pos_left (Nat.one_lt_pow (by decide) (by omega)) (by positivity)
      _ = (M k) ^ 4 := by ring
  have hM_top : Tendsto M atTop atTop := tendsto_add_atTop_nat 10000
  have hW_const : ∀ k (i : Fin (N k)), (W k i : ℝ) = 1 / 2 := fun _ _ ↦ rfl
  have hexp_eval : ∀ k (D : Finset (Fin (N k))),
      nullExpectedEdges (rankOneProb (m := 4) (W k)) D = (D.card.choose 4 : ℝ) / 16 := by
    intro k D
    rw [nullExpectedEdges_def]
    have hterm : ∀ e ∈ subHyperedges 4 D, (rankOneProb (m := 4) (W k) e : ℝ) = 1 / 16 := by
      intro e _
      rw [coe_rankOneProb, Finset.prod_congr rfl (fun i _ ↦ hW_const k i), Finset.prod_const,
        card_coe_hyperedge]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_subHyperedges, nsmul_eq_mul]; ring
  have hlog_Nn_le : ∀ k, Real.log ((N k : ℝ) / (n k : ℝ)) ≤ 2 * (M k : ℝ) := by
    intro k
    have hMk := hM_pos k
    have h1 : (N k : ℝ) / (n k : ℝ) = (M k : ℝ) ^ 2 := by
      rw [hn_cast, hN_cast]; field_simp [hMk.ne']
    rw [h1, Real.log_pow, Nat.cast_ofNat]
    linarith [Real.log_le_sub_one_of_pos hMk]
  have hlog_M_ge1 : ∀ k, (1 : ℝ) ≤ Real.log (M k : ℝ) := fun k ↦ by
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
      rw [one_div, Real.log_inv] at h; linarith
    have h4 : (4 : ℝ) ≤ (M k : ℝ) := by linarith [hM_rge k]
    calc (1 : ℝ) ≤ 2 * Real.log 2 := by linarith
      _ = Real.log ((2 : ℝ) ^ 2) := by rw [Real.log_pow, Nat.cast_ofNat]
      _ ≤ Real.log (M k : ℝ) := Real.log_le_log (by norm_num) (by linarith)
  refine ⟨?_, ?_⟩
  · have hlower_top : Tendsto (fun k ↦ (M k : ℝ) ^ 4 / 192) atTop atTop :=
      ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.comp hM_top)).atTop_div_const (by norm_num)
    refine tendsto_atTop_mono' _ (Eventually.of_forall fun k ↦ ?_) hlower_top
    have hMk := hM_pos k
    have hMr := hM_rge k
    rcases Finset.exists_subset_card_eq
      (by simp [(hn_lt_N k).2.le] : n k ≤ (Finset.univ : Finset (Fin (N k))).card) with ⟨S₀, _, hS₀⟩
    refine le_csInf ⟨_, ⟨S₀, hS₀, rfl⟩⟩ ?_
    rintro _ ⟨S, hS, rfl⟩
    dsimp only
    let D := optimalSignalSubset (rankOneProb (m := 4) (W k)) S
    have hS4 : 4 ≤ S.card := by rw [hS]; exact (hn_lt_N k).1
    have hD_sig_ge : subsetSignalRatio (rankOneProb (m := 4) (W k)) S ≤
        subsetSignalRatio (rankOneProb (m := 4) (W k)) D :=
      subsetSignalRatio_le_optimalSignalSubset _ Finset.Subset.rfl
    have hS_ch4 : (M k : ℝ) ^ 8 / 48 ≤ ((n k).choose 4 : ℝ) := by
      have h1 : (1 / 2 : ℝ) ≤ 1 - 6 / (n k : ℝ) := by
        have : (12 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (by have := hn_ge k; omega : 12 ≤ n k)
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by norm_num) this
        linarith
      have hch4 := (choose_4_bounds_m4 hS4).1
      rw [hS] at hch4
      have h2 := (mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (n k : ℝ) ^ 4 / 24)).trans
        hch4
      rw [hn_cast] at h2
      linarith only [h2, show ((M k : ℝ) ^ 2) ^ 4 / 24 * (1 / 2 : ℝ) = (M k : ℝ) ^ 8 / 48 by ring]
    have hlog_pos : 0 < Real.log ((N k : ℝ) / (n k : ℝ)) := by
      rw [show (N k : ℝ) / (n k : ℝ) = (M k : ℝ) ^ 2 by
        rw [hn_cast, hN_cast]; field_simp [hMk.ne']]
      exact Real.log_pos (by nlinarith [hMr])
    have hS_sig_ge : (M k : ℝ) ^ 5 / 1536 ≤
        subsetSignalRatio (rankOneProb (m := 4) (W k)) S := by
      rw [subsetSignalRatio_eq_nullExpectedEdges_div _ hS4, hexp_eval, hS]
      have h1 : (M k : ℝ) ^ 6 / 768 ≤
          ((n k).choose 4 : ℝ) / 16 / (n k : ℝ) := by
        rw [hn_cast]
        calc (M k : ℝ) ^ 6 / 768 = ((M k : ℝ) ^ 8 / 48 / 16) / (M k : ℝ) ^ 2 := by
              field_simp [hMk.ne']; ring
          _ ≤ ((n k).choose 4 : ℝ) / 16 / (M k : ℝ) ^ 2 :=
              div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hS_ch4 (by norm_num))
                (sq_nonneg _)
      calc (M k : ℝ) ^ 5 / 1536
          = ((M k : ℝ) ^ 6 / 768) / (2 * (M k : ℝ)) := by field_simp [hMk.ne']; ring
        _ ≤ (((n k).choose 4 : ℝ) / 16 / (n k : ℝ)) / Real.log ((N k : ℝ) / (n k : ℝ)) :=
            div_le_div₀ (by positivity) h1 hlog_pos (hlog_Nn_le k)
        _ = ((n k).choose 4 : ℝ) / 16 / ((n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) := by ring
    have hmax_pos : 0 < maxSubsetSignalRatio (rankOneProb (m := 4) (W k)) S := by
      rw [← subsetSignalRatio_optimalSignalSubset]
      exact lt_of_lt_of_le (by positivity) (hS_sig_ge.trans hD_sig_ge)
    rcases card_optimalSignalSubset_ge_m (rankOneProb (m := 4) (W k)) hmax_pos with
      ⟨hD4, hDN, _⟩
    have hD_le_n : D.card ≤ n k := hS ▸ optimalSignalSubset_card_le _ S
    have hD_pos : (0 : ℝ) < (D.card : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide) hD4)
    have hN_pos : (0 : ℝ) < (N k : ℝ) := by rw [hN_cast]; positivity
    have hn_pos : (0 : ℝ) < (n k : ℝ) := by rw [hn_cast]; positivity
    have hD_log_ge : (8 : ℝ) ≤ (D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ)) := by
      have hlog_Nn_ge2 : (2 : ℝ) ≤ Real.log ((N k : ℝ) / (n k : ℝ)) := by
        rw [show (N k : ℝ) / (n k : ℝ) = (M k : ℝ) ^ 2 by
          rw [hn_cast, hN_cast]; field_simp [hMk.ne'], Real.log_pow]
        push_cast; linarith [hlog_M_ge1 k]
      have hlog_D_ge2 : (2 : ℝ) ≤ Real.log ((N k : ℝ) / (D.card : ℝ)) :=
        hlog_Nn_ge2.trans (Real.log_le_log (div_pos hN_pos hn_pos)
          (div_le_div_of_nonneg_left hN_pos.le hD_pos (Nat.cast_le.mpr hD_le_n)))
      have hD_ge4 : (4 : ℝ) ≤ (D.card : ℝ) := by exact_mod_cast hD4
      calc (8 : ℝ) = 4 * 2 := by norm_num
        _ ≤ (D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ)) :=
            mul_le_mul hD_ge4 hlog_D_ge2 (by norm_num) hD_pos.le
    have hE_D_ge : (M k : ℝ) ^ 4 / 192 ≤
        nullExpectedEdges (rankOneProb (m := 4) (W k)) D := by
      have hsig_eq : subsetSignalRatio (rankOneProb (m := 4) (W k)) D *
          ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) =
          nullExpectedEdges (rankOneProb (m := 4) (W k)) D := by
        change subsetSignalRatio (rankOneProb (m := 4) (W k))
            (optimalSignalSubset (rankOneProb (m := 4) (W k)) S) *
            ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) =
          nullExpectedEdges (rankOneProb (m := 4) (W k)) D
        rw [subsetSignalRatio_eq_nullExpectedEdges_div _ hD4]
        have hden_ne : (D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ)) ≠ 0 := by linarith
        change nullExpectedEdges (rankOneProb (m := 4) (W k)) D /
            ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) *
            ((D.card : ℝ) * Real.log ((N k : ℝ) / (D.card : ℝ))) =
          nullExpectedEdges (rankOneProb (m := 4) (W k)) D
        exact div_mul_cancel₀ _ hden_ne
      have hprod := mul_le_mul (hS_sig_ge.trans hD_sig_ge) hD_log_ge (by norm_num)
        (le_trans (by positivity) (hS_sig_ge.trans hD_sig_ge))
      rw [hsig_eq] at hprod
      have hM4_le_M5 : (M k : ℝ) ^ 4 ≤ (M k : ℝ) ^ 5 := by
        calc (M k : ℝ) ^ 4 = (M k : ℝ) ^ 4 * 1 := by ring
          _ ≤ (M k : ℝ) ^ 4 * (M k : ℝ) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (M k : ℝ) ^ 5 := by ring
      have h1 : (M k : ℝ) ^ 4 / 192 ≤ (M k : ℝ) ^ 5 / 1536 * 8 := by linarith [hM4_le_M5]
      exact h1.trans hprod
    have hρ_ge1 : (1 : ℝ) ≤ ρ k S := by
      dsimp [ρ]; linarith [show (0 : ℝ) ≤ 1 / (n k : ℝ) by positivity]
    exact hE_D_ge.trans (le_mul_of_one_le_left (nullExpectedEdges_nonneg _ _) hρ_ge1)
  · intro ε hε k S hS
    have hMk := hM_pos k
    have hMr := hM_rge k
    have hn_pos : (0 : ℝ) < (n k : ℝ) := by rw [hn_cast]; positivity
    have hS4 : 4 ≤ S.card := by rw [hS]; exact (hn_lt_N k).1
    have hlog_pos : 0 < Real.log ((N k : ℝ) / (n k : ℝ)) := by
      rw [show (N k : ℝ) / (n k : ℝ) = (M k : ℝ) ^ 2 by
        rw [hn_cast, hN_cast]; field_simp [hMk.ne']]
      exact Real.log_pos (by nlinarith [hMr])
    have hmax_ge :
        ((M k : ℝ) ^ 6 / 768) / Real.log ((N k : ℝ) / (n k : ℝ)) ≤
          maxSubsetSignalRatio (rankOneProb (m := 4) (W k)) S := by
      rw [maxSubsetSignalRatio_def]
      have hsup := le_csSup
        ((S.powerset.finite_toSet.image (fun D : Finset (Fin (N k)) ↦
          subsetSignalRatio (rankOneProb (m := 4) (W k)) D)).bddAbove)
        (Set.mem_image_of_mem _ (Finset.mem_powerset.mpr Finset.Subset.rfl))
      refine le_trans ?_ hsup
      rw [subsetSignalRatio_eq_nullExpectedEdges_div _ hS4, hexp_eval, hS]
      have hch4 := (choose_4_bounds_m4 hS4).1
      rw [hS] at hch4
      have hsub1 : (1 / 2 : ℝ) ≤ 1 - 6 / (n k : ℝ) := by
        have : (12 : ℝ) ≤ (n k : ℝ) := by exact_mod_cast (by have := hn_ge k; omega : 12 ≤ n k)
        have := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 6) (by norm_num) this
        linarith
      have hch_M : (M k : ℝ) ^ 8 / 48 ≤ ((n k).choose 4 : ℝ) := by
        have h1 : ((n k : ℝ) ^ 4 / 24) * (1 / 2) ≤ ((n k).choose 4 : ℝ) :=
          (mul_le_mul_of_nonneg_left hsub1 (by positivity)).trans hch4
        rw [hn_cast] at h1
        linarith only [h1, show ((M k : ℝ) ^ 2) ^ 4 / 24 * (1 / 2 : ℝ) = (M k : ℝ) ^ 8 / 48 by ring]
      calc ((M k : ℝ) ^ 6 / 768) / Real.log ((N k : ℝ) / (n k : ℝ))
          = ((M k : ℝ) ^ 8 / 48 / 16) / ((M k : ℝ) ^ 2 * Real.log ((N k : ℝ) / (n k : ℝ))) := by
              field_simp [hMk.ne', hlog_pos.ne']; norm_num
        _ ≤ ((n k).choose 4 : ℝ) / 16 / ((n k : ℝ) * Real.log ((N k : ℝ) / (n k : ℝ))) := by
              conv_lhs => rw [← hn_cast]
              exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hch_M (by norm_num))
                (mul_nonneg hn_pos.le hlog_pos.le)
    have hkl_ge : 1 / (3 * (M k : ℝ) ^ 4) ≤ klRate (ρ k S - 1) := by
      dsimp [ρ]; rw [add_sub_cancel_left]
      have h1 := bernstein_rate_le_klRate (by positivity : 0 ≤ 1 / (n k : ℝ))
      have hle1 : 1 / (n k : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact_mod_cast (by have := hn_ge k; omega : 1 ≤ n k)
      have hden : 2 * (1 + (1 / (n k : ℝ)) / 3) ≤ 3 := by linarith
      have h2 : (1 / (n k : ℝ)) ^ 2 / 3 ≤
          (1 / (n k : ℝ)) ^ 2 / (2 * (1 + (1 / (n k : ℝ)) / 3)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      have h3 : (1 / (n k : ℝ)) ^ 2 / 3 = 1 / (3 * (M k : ℝ) ^ 4) := by
        rw [hn_cast]; field_simp [hMk.ne']
      linarith only [h1, h2, h3]
    have hprod_ge : (M k : ℝ) / 4608 ≤
        maxSubsetSignalRatio (rankOneProb (m := 4) (W k)) S * klRate (ρ k S - 1) := by
      have h1 : (M k : ℝ) / 4608 ≤ ((M k : ℝ) ^ 6 / 768) / Real.log ((N k : ℝ) / (n k : ℝ)) *
          (1 / (3 * (M k : ℝ) ^ 4)) := by
        have hdiv_ge : (M k : ℝ) ^ 5 / 1536 ≤
            ((M k : ℝ) ^ 6 / 768) / Real.log ((N k : ℝ) / (n k : ℝ)) := by
          rw [le_div_iff₀ hlog_pos]
          have := mul_le_mul_of_nonneg_left (hlog_Nn_le k)
            (by positivity : 0 ≤ (M k : ℝ) ^ 5 / 1536)
          linarith only [this, show (M k : ℝ) ^ 5 / 1536 * (2 * (M k : ℝ)) =
            (M k : ℝ) ^ 6 / 768 by ring]
        calc (M k : ℝ) / 4608 = ((M k : ℝ) ^ 5 / 1536) * (1 / (3 * (M k : ℝ) ^ 4)) := by
              field_simp [hMk.ne']; ring
          _ ≤ ((M k : ℝ) ^ 6 / 768) / Real.log ((N k : ℝ) / (n k : ℝ)) *
                (1 / (3 * (M k : ℝ) ^ 4)) :=
              mul_le_mul_of_nonneg_right hdiv_ge (by positivity)
      exact h1.trans (mul_le_mul hmax_ge hkl_ge (by positivity) (le_trans (by positivity) hmax_ge))
    have h2_le : (2 : ℝ) ≤ (M k : ℝ) / 4608 := by linarith [hMr]
    linarith [hε.2]

end AdaptiveCounterexampleHelpers

end Papers.arxiv_2104_04047
