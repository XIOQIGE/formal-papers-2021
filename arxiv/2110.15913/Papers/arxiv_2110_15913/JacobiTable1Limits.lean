module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fritz Gesztesy, Mateusz Piorkowski,
   Jonathan Stanfill, "The Jacobi operator and its Donoghue $m$-functions", arXiv:2110.15913,
   https://arxiv.org/abs/2110.15913, DOI: https://doi.org/10.1007/978-3-031-38020-4_7. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15913.JacobiEndpointLimits

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Endpoint Boundary Values and `L²` Membership for Table 1 Quasi-Rational Eigensolutions

This module formalizes under standard Lean axioms the generalized endpoint boundary values at
`x = ∓1` and the endpoint `L²` membership criteria (`MemL2NearLeft`, `MemL2NearRight`, and
`dom(jacobiMaxOp)`) for all four families of Jacobi quasi-rational eigensolutions in Remark A.1
and Table 1.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Appendix A (`\lb{rA1}`,
  Table 1, lines 1543 and 1555–1578): Friedrichs and Neumann boundary conditions and exact
  boundary values of `P_n^{α,β}`, `(1 - x)^{-α} P_n^{-α,β}`, `(1 + x)^{-β} P_n^{α,-β}`, and
  `(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` at `x = ±1`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Polynomial Set
open scoped ComplexConjugate ContDiff Nat Real Topology

namespace Papers.arxiv_2110_15913

/-! ### 1. General Left-Endpoint Smooth and Power-Singular Boundary Limit Lemmas -/

private lemma eventually_Ioo_nhdsGT_neg_one :
    ∀ᶠ x : ℝ in nhdsWithin (-1) (Set.Ioi (-1)), x ∈ Set.Ioo (-1) 1 := by
  have h1 : Set.Iio (1 : ℝ) ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h1] with x hx1 hx2 using ⟨hx1, hx2⟩

private lemma tendsto_one_add_nhdsGT_neg_one :
    Tendsto (fun x : ℝ ↦ 1 + x) (nhdsWithin (-1) (Set.Ioi (-1))) (nhdsWithin 0 (Set.Ioi 0)) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (((continuous_const.add continuous_id).tendsto (-1)).mono_left
      (nhdsWithin_le_nhds : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ 𝓝 (-1)) |>.trans_eq
      (by norm_num)) ?_
  filter_upwards [self_mem_nhdsWithin] with x hx using mem_Ioi.mpr (by linarith [mem_Ioi.mp hx])

private lemma tendsto_one_add_complex_neg_one :
    Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hr := tendsto_one_add_nhdsGT_neg_one.mono_right nhdsWithin_le_nhds
  simpa only [Function.comp_def, Complex.ofReal_zero] using
    (Complex.continuous_ofReal.tendsto 0).comp hr

private lemma tendsto_rpow_nhdsGT_zero_loc {q : ℝ} (hq : 0 < q) :
    Tendsto (fun t : ℝ ↦ t ^ q) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.mono_left
    (nhdsWithin_le_nhds : nhdsWithin (0 : ℝ) (Set.Ioi 0) ≤ 𝓝 0)
  rwa [Real.zero_rpow hq.ne'] at hc

private lemma tendsto_one_sub_cpow_neg_one_loc (q : ℝ) :
    Tendsto (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (q : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℂ) ^ (q : ℂ))) := by
  have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ q) (-1) :=
    (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))
  have hr := (Complex.continuous_ofReal.tendsto (2 ^ q)).comp (by
    simpa only [sub_neg_eq_add, one_add_one_eq_two] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ 𝓝 (-1)))
  have h2q : ((2 ^ q : ℝ) : ℂ) = (2 : ℂ) ^ (q : ℂ) := by
    rw [Complex.ofReal_cpow two_pos.le, Complex.ofReal_ofNat]
  rw [h2q] at hr
  refine hr.congr' ?_
  filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_cpow (sub_pos.mpr hx.2).le]

private lemma tendsto_jacobiP_neg_one_loc (α : ℝ) {β : ℝ} (hβ : -1 < β) :
    Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hp1 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1)) (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 (2 ^ (α + 1))) := by
    have hc : ContinuousAt (fun x : ℝ ↦ (1 - x) ^ (α + 1)) (-1) :=
      (continuous_const.sub continuous_id).continuousAt.rpow_const (Or.inl (by norm_num))
    simpa only [sub_neg_eq_add, one_add_one_eq_two] using
      hc.tendsto.mono_left (nhdsWithin_le_nhds : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ 𝓝 (-1))
  have hp2 : Tendsto (fun x : ℝ ↦ (1 + x) ^ (β + 1)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
    (tendsto_rpow_nhdsGT_zero_loc (by linarith : 0 < β + 1)).comp tendsto_one_add_nhdsGT_neg_one
  have hmul : Tendsto (fun x : ℝ ↦ (1 - x) ^ (α + 1) * (1 + x) ^ (β + 1))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [mul_zero] using hp1.mul hp2
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hmul
  rw [Complex.ofReal_zero] at hc
  exact hc.congr fun x ↦ by dsimp only [Function.comp_apply]; rw [jacobiP_apply]

private lemma tendsto_jacobiPrincipalNeg_zero_loc (α : ℝ) {β : ℝ} (hβ0 : β < 0) :
    Tendsto (fun x : ℝ ↦ (jacobiPrincipalNeg α β x : ℂ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hint : IntegrableOn (fun t ↦ (jacobiP α β t)⁻¹) (Set.uIcc (-1 : ℝ) 0) volume := by
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact ((integrableOn_inv_jacobiP_Ioo_neg_one_zero_iff α β).mpr hβ0).congr_set_ae
      Ioo_ae_eq_Icc.symm
  have hcont : ContinuousWithinAt (fun x : ℝ ↦ ∫ t in (-1 : ℝ)..x, (jacobiP α β t)⁻¹)
      (Set.uIcc (-1 : ℝ) 0) (-1) :=
    (intervalIntegral.continuousOn_primitive_interval hint) (-1) Set.left_mem_uIcc
  have h_eq : nhdsWithin (-1 : ℝ) (Set.Ioo (-1 : ℝ) 0) = nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    nhdsWithin_Ioo_eq_nhdsGT (by norm_num)
  have h_le : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ nhdsWithin (-1 : ℝ) (Set.uIcc (-1 : ℝ) 0) := by
    rw [← h_eq, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)]
    exact nhdsWithin_mono _ Set.Ioo_subset_Icc_self
  have hlim : Tendsto (fun x : ℝ ↦ (∫ t in (-1 : ℝ)..x, (jacobiP α β t)⁻¹ : ℝ))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    have h0 := hcont.tendsto.mono_left h_le
    rwa [intervalIntegral.integral_same] at h0
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hlim
  rw [Complex.ofReal_zero] at hc
  exact hc.congr fun x ↦ by
    dsimp only [Function.comp_apply]
    rw [jacobiPrincipalNeg_apply, ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]

private lemma jacobiNonprincipalNeg_eq_add_integral (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β) {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 0) :
    jacobiNonprincipalNeg α β x =
      jacobiNonprincipalNeg α β 0 + ∫ t in x..(0 : ℝ), (jacobiP α β t)⁻¹ := by
  have hoo := openInterval_coe_coe (-1) 1
  have hsol := (isRealSLHomSol_jacobiNonprincipalNeg α β).1
  have hx_mem : x ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; exact ⟨hx.1, hx.2.trans zero_lt_one⟩
  have h0_mem : (0 : ℝ) ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [hoo]; norm_num
  have heq := (hsol.1.2.2 x 0 hx_mem h0_mem hx.2.le).2
  have hsub : Set.uIcc x 0 ⊆ Set.Ioo (-1) 1 := by
    rw [Set.uIcc_of_le hx.2.le]; exact Icc_subset_Ioo hx.1 zero_lt_one
  have hint_eq : (∫ t in x..(0 : ℝ), ((jacobiP α β t)⁻¹ : ℂ) *
      (jacobiNonprincipalNegQuasi α β t : ℂ)) =
      Complex.ofReal (-∫ t in x..(0 : ℝ), (jacobiP α β t)⁻¹) := by
    rw [Complex.ofReal_neg, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [jacobiNonprincipalNegQuasi_eq_neg_one α hβ0 (hsub ht), Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_inv, mul_neg_one]
  rw [hint_eq, ← Complex.ofReal_sub] at heq
  have hre := Complex.ofReal_injective heq
  linarith

private lemma tendsto_jacobiNonprincipalNeg_mul_one_add_rpow (α : ℝ) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) :
    Tendsto (fun x : ℝ ↦ (jacobiNonprincipalNeg α β x : ℂ) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
  have hcont_c : ContinuousOn (fun t : ℝ ↦ (1 - t) ^ (-1 - α)) (Set.Icc (-1) 0) :=
    ((continuous_const.sub continuous_id).continuousOn (s := Set.Icc (-1) 0)).rpow_const
      fun t ht ↦ Or.inl (by change 1 - t ≠ 0; linarith [ht.2])
  obtain ⟨t₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num)) hcont_c
  set C : ℝ := max ((1 - t₀) ^ (-1 - α)) 0
  have hC0 : 0 ≤ C := le_max_right _ _
  have hbd_re : ∀ x ∈ Set.Ioo (-1 : ℝ) 0,
      |(jacobiNonprincipalNeg α β x) * (1 + x) ^ (β + 1)| ≤
        |jacobiNonprincipalNeg α β 0| * (1 + x) ^ (β + 1) +
          C * ((1 + x) ^ (β + 1) * ∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - β)) := fun x hx ↦ by
    have hx1 : 0 < 1 + x := by linarith [hx.1]
    have hsub : Set.uIcc x 0 ⊆ Set.Ioo (-1) 1 := by
      rw [Set.uIcc_of_le hx.2.le]; exact Icc_subset_Ioo hx.1 zero_lt_one
    have hi_p : IntervalIntegrable (fun t ↦ (jacobiP α β t)⁻¹) volume x 0 :=
      (((continuousOn_inv_jacobiP α β).mono hsub)).intervalIntegrable (μ := volume)
    have hi_pow : IntervalIntegrable (fun t ↦ (1 + t) ^ (-1 - β)) volume x 0 :=
      ((continuous_const.add continuous_id).continuousOn.rpow_const fun t
        (ht : t ∈ Set.uIcc x 0) ↦ Or.inl (by
          rw [Set.uIcc_of_le hx.2.le] at ht; change 1 + t ≠ 0; linarith [hx.1, ht.1])
      ).intervalIntegrable (μ := volume)
    have hint_le : 0 ≤ ∫ t in x..(0 : ℝ), (jacobiP α β t)⁻¹ ∧
        ∫ t in x..(0 : ℝ), (jacobiP α β t)⁻¹ ≤ C * ∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - β) := by
      have hsub_icc : Set.Icc x 0 ⊆ Set.Ioo (-1) 1 := Icc_subset_Ioo hx.1 zero_lt_one
      refine ⟨intervalIntegral.integral_nonneg hx.2.le fun t ht ↦
          inv_nonneg.mpr (jacobiP_pos α β (hsub_icc ⟨ht.1, ht.2⟩)).le, ?_⟩
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hx.2.le hi_p (hi_pow.const_mul C) fun t ht ↦ ?_
      have ht_oo : t ∈ Set.Ioo (-1 : ℝ) 1 := hsub_icc ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht_oo.2
      have ht1 : 0 < 1 + t := by linarith [ht_oo.1]
      rw [jacobiP_apply, mul_inv, ← Real.rpow_neg h1t.le, ← Real.rpow_neg ht1.le,
        show -(α + 1) = -1 - α by ring, show -(β + 1) = -1 - β by ring]
      exact mul_le_mul_of_nonneg_right
        ((hmax ⟨hx.1.le.trans ht.1, ht.2⟩).trans (le_max_left _ _))
        (Real.rpow_pos_of_pos ht1 _).le
    rw [jacobiNonprincipalNeg_eq_add_integral α hβ0 hx, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hx1 (β + 1))]
    have htri := mul_le_mul_of_nonneg_right (abs_add_le (jacobiNonprincipalNeg α β 0)
      (∫ t in x..(0 : ℝ), (jacobiP α β t)⁻¹)) (Real.rpow_pos_of_pos hx1 (β + 1)).le
    rw [add_mul, abs_of_nonneg hint_le.1] at htri
    refine htri.trans ?_
    nlinarith [Real.rpow_pos_of_pos hx1 (β + 1), hint_le.2]
  have h1 : Tendsto (fun x : ℝ ↦ |jacobiNonprincipalNeg α β 0| * (1 + x) ^ (β + 1))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_nhdsGT_zero_loc
      (by linarith : 0 < β + 1)).comp tendsto_one_add_nhdsGT_neg_one).const_mul _
  have h2 : Tendsto (fun x : ℝ ↦ C * ((1 + x) ^ (β + 1) * ∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - β)))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    by_cases hz : β = 0
    · subst hz
      have hlog : Tendsto (fun x : ℝ ↦ -((1 + x) * Real.log (1 + x)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have h0 := (Real.continuous_mul_log.tendsto 0).comp
          (tendsto_one_add_nhdsGT_neg_one.mono_right nhdsWithin_le_nhds)
        simpa only [Function.comp_def, zero_mul, neg_zero] using h0.neg
      have hint_zero : Tendsto (fun x : ℝ ↦ (1 + x) ^ ((0 : ℝ) + 1) *
          ∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - (0 : ℝ))) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        refine hlog.congr' ?_
        have hlt0 : Set.Iio (0 : ℝ) ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hlt0] with x hx1 hx0
        have hi_inv : IntervalIntegrable (fun t ↦ (1 + t) ^ (-1 : ℝ)) volume x 0 :=
          ((continuous_const.add continuous_id).continuousOn.rpow_const fun t
            (ht : t ∈ Set.uIcc x 0) ↦ Or.inl (by
              rw [Set.uIcc_of_le hx0.le] at ht; change 1 + t ≠ 0; linarith [mem_Ioi.mp hx1, ht.1])
          ).intervalIntegrable (μ := volume)
        have hd_log : ∀ t ∈ Set.uIcc x 0,
            HasDerivAt (fun u ↦ Real.log (1 + u)) ((1 + t) ^ (-1 : ℝ)) t := fun t ht ↦ by
          rw [Set.uIcc_of_le hx0.le] at ht
          have ht1 : 0 < 1 + t := by linarith [mem_Ioi.mp hx1, ht.1]
          refine ((Real.hasDerivAt_log ht1.ne').comp t
            ((hasDerivAt_id t).const_add 1)).congr_deriv ?_
          rw [mul_one, Real.rpow_neg_one]
        rw [zero_add, Real.rpow_one, show (-1 - (0 : ℝ)) = -1 by ring,
          intervalIntegral.integral_eq_sub_of_hasDerivAt hd_log hi_inv, add_zero, Real.log_one,
          zero_sub, mul_neg]
      simpa only [mul_zero] using hint_zero.const_mul C
    · have hβ_pos : 0 < β := lt_of_le_of_ne hβ0 (Ne.symm hz)
      have hp_pow : Tendsto (fun x : ℝ ↦ β⁻¹ * ((1 + x) - (1 + x) ^ (β + 1)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have hlin : Tendsto (fun x : ℝ ↦ 1 + x) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) :=
          tendsto_one_add_nhdsGT_neg_one.mono_right nhdsWithin_le_nhds
        have hp := (tendsto_rpow_nhdsGT_zero_loc (by linarith : 0 < β + 1)).comp
          tendsto_one_add_nhdsGT_neg_one
        simpa only [Function.comp_def, sub_zero, mul_zero] using (hlin.sub hp).const_mul β⁻¹
      have hint_pos : Tendsto (fun x : ℝ ↦ (1 + x) ^ (β + 1) *
          ∫ t in x..(0 : ℝ), (1 + t) ^ (-1 - β)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        refine hp_pow.congr' ?_
        have hlt0 : Set.Iio (0 : ℝ) ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
          nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
        filter_upwards [self_mem_nhdsWithin, hlt0] with x hx1 hx0
        have hx1' : 0 < 1 + x := by linarith [mem_Ioi.mp hx1]
        have hi_p : IntervalIntegrable (fun t ↦ (1 + t) ^ (-1 - β)) volume x 0 :=
          ((continuous_const.add continuous_id).continuousOn.rpow_const fun t
            (ht : t ∈ Set.uIcc x 0) ↦ Or.inl (by
              rw [Set.uIcc_of_le hx0.le] at ht; change 1 + t ≠ 0; linarith [hx1', ht.1])
          ).intervalIntegrable (μ := volume)
        have hd_p : ∀ t ∈ Set.uIcc x 0,
            HasDerivAt (fun u ↦ -β⁻¹ * (1 + u) ^ (-β)) ((1 + t) ^ (-1 - β)) t := fun t ht ↦ by
          rw [Set.uIcc_of_le hx0.le] at ht
          have ht1 : 0 < 1 + t := by linarith [hx1', ht.1]
          refine (((Real.hasDerivAt_rpow_const (p := -β) (Or.inl ht1.ne')).comp t
            ((hasDerivAt_id t).const_add 1)).const_mul (-β⁻¹)).congr_deriv ?_
          rw [mul_one, show -β - 1 = -1 - β by ring]; field_simp [hβ_pos.ne']
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_p hi_p, add_zero, Real.one_rpow,
          show (1 + x) ^ (β + 1) * (-β⁻¹ * 1 - -β⁻¹ * (1 + x) ^ (-β)) =
            β⁻¹ * ((1 + x) ^ (β + 1) * (1 + x) ^ (-β) - (1 + x) ^ (β + 1)) by ring,
          ← Real.rpow_add hx1', show β + 1 + -β = 1 by ring, Real.rpow_one]
      simpa only [mul_zero] using hint_pos.const_mul C
  have hsum := h1.add h2
  rw [add_zero] at hsum
  have hr : Tendsto (fun x : ℝ ↦ (jacobiNonprincipalNeg α β x) * (1 + x) ^ (β + 1))
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds hsum (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    have hlt0 : Set.Iio (0 : ℝ) ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, hlt0] with x hx1 hx0
    exact hbd_re x ⟨mem_Ioi.mp hx1, hx0⟩
  have hc := (Complex.continuous_ofReal.tendsto 0).comp hr
  rw [Complex.ofReal_zero] at hc
  refine hc.congr' ?_
  filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
  dsimp only [Function.comp_apply]
  rw [Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [hx.1])]; push_cast; rfl

/-- Left-endpoint generalized boundary limit for any function `g` with finite limits of `g` and
`deriv g` as `x ↓ -1` (`-1 < β`). -/
theorem tendsto_jacobiWronskIntegrandNeg_of_tendsto (α : ℝ) {β : ℝ} (hβ : -1 < β) {g : ℝ → ℂ}
    {g₀ g₁ : ℂ} (hg₀ : Tendsto g (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₀))
    (hg₁ : Tendsto (deriv g) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₁)) :
    Tendsto (jacobiWronskIntegrandNeg α β g) (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 (if β < 0 then g₀ else 0)) := by
  have hpdy : Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ) * deriv g x)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_jacobiP_neg_one_loc α hβ).mul hg₁
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
    have hsub := (tendsto_const_nhds (x := (1 : ℂ)).mul hg₀).sub
      ((tendsto_jacobiPrincipalNeg_zero_loc α hβ0).mul hpdy)
    rw [one_mul, zero_mul, sub_zero] at hsub
    refine hsub.congr fun x ↦ ?_
    rw [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
      ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h, Complex.ofReal_one]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]
    have hsub := (tendsto_const_nhds (x := (0 : ℂ)).mul hg₀).sub
      (tendsto_const_nhds (x := (1 : ℂ)).mul hpdy)
    rw [zero_mul, one_mul, sub_zero] at hsub
    refine hsub.congr fun x ↦ ?_
    simp only [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
      jacobiPrincipalNeg_apply, hβ0, ↓reduceIte, Complex.ofReal_zero, Complex.ofReal_one]

/-- Left-endpoint generalized derivative limit for any function `g` with finite limits of `g` and
`deriv g` as `x ↓ -1` (`β ∈ (-1, 1)`). -/
theorem tendsto_jacobiWronskPrimeIntegrandNeg_of_tendsto (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    {g : ℝ → ℂ} {g₀ g₁ : ℂ} (hg₀ : Tendsto g (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₀))
    (hg₁ : Tendsto (deriv g) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₁)) :
    Tendsto (jacobiWronskPrimeIntegrandNeg α β g) (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 (if β < 0 then 0 else g₀)) := by
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
    have hpdy : Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ) * deriv g x)
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_jacobiP_neg_one_loc α hβ.1).mul hg₁
    have hsub := (tendsto_const_nhds (x := (1 : ℂ)).mul hpdy).sub
      (tendsto_const_nhds (x := (0 : ℂ)).mul hg₀)
    rw [one_mul, zero_mul, sub_zero] at hsub
    refine hsub.congr fun x ↦ ?_
    simp only [jacobiWronskPrimeIntegrandNeg_apply, jacobiNonprincipalNeg_apply,
      jacobiNonprincipalNegQuasi_apply, hβ0, ↓reduceIte, Complex.ofReal_one, Complex.ofReal_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]
    have hnp := ((tendsto_jacobiNonprincipalNeg_mul_one_add_rpow α (not_lt.mp hβ0) hβ.2).mul
      ((tendsto_one_sub_cpow_neg_one_loc (α + 1)).mul hg₁))
    rw [zero_mul] at hnp
    have hfirst : Tendsto (fun x : ℝ ↦ (jacobiNonprincipalNeg α β x : ℂ) *
        ((jacobiP α β x : ℂ) * deriv g x)) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
      refine hnp.congr' ?_
      filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
      rw [jacobiP_apply, Complex.ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hx.2).le,
        Complex.ofReal_cpow (by linarith [hx.1])]
      push_cast; ring
    have hsub := hfirst.sub (tendsto_const_nhds (x := (-1 : ℂ)).mul hg₀)
    rw [zero_sub, neg_mul, neg_neg, one_mul] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
    rw [jacobiWronskPrimeIntegrandNeg_apply,
      jacobiNonprincipalNegQuasi_eq_neg_one α (not_lt.mp hβ0) hx, Complex.ofReal_neg,
      Complex.ofReal_one]

private lemma deriv_cpow_neg_mul_eq {β : ℝ} {g : ℝ → ℂ} {x : ℝ} (hx : x ∈ Set.Ioo (-1) 1)
    (hg : DifferentiableAt ℝ g x) :
    deriv (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t) x =
      (-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) * g x +
        ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * deriv g x := by
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hc0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-(β : ℂ)))
      (-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) (1 + x) :=
    (Complex.hasStrictDerivAt_cpow_const (c := -(β : ℂ))
      (Complex.ofReal_mem_slitPlane.mpr hx1)).hasDerivAt.comp_ofReal
  have hid : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 x := by
    simpa using (hasDerivAt_id x).const_add 1
  have hpow : HasDerivAt (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)))
      (-(β : ℂ) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1)) x := by
    simpa only [Function.comp_def, one_smul] using hc0.scomp x hid
  exact (hpow.mul hg.hasDerivAt).deriv

private lemma jacobiP_mul_deriv_cpow_neg_mul {α β : ℝ} {g : ℝ → ℂ} {x : ℝ}
    (hx : x ∈ Set.Ioo (-1) 1) (hg : DifferentiableAt ℝ g x) :
    (jacobiP α β x : ℂ) * deriv (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t) x =
      ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) *
        (-(β : ℂ) * g x + ((1 + x : ℝ) : ℂ) * deriv g x) := by
  have hx1 : ((1 + x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hx.1])
  have hp : (jacobiP α β x : ℂ) =
      ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) := by
    rw [jacobiP_apply, Complex.ofReal_mul, Complex.ofReal_cpow (sub_pos.mpr hx.2).le,
      Complex.ofReal_cpow (by linarith [hx.1])]
    push_cast; rfl
  have hq1 : ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ) - 1) = 1 := by
    rw [← Complex.cpow_add _ _ hx1, show (β : ℂ) + 1 + (-(β : ℂ) - 1) = 0 by ring,
      Complex.cpow_zero]
  have hq2 : ((1 + x : ℝ) : ℂ) ^ ((β : ℂ) + 1) * ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) =
      ((1 + x : ℝ) : ℂ) := by
    rw [← Complex.cpow_add _ _ hx1, show (β : ℂ) + 1 + -(β : ℂ) = 1 by ring, Complex.cpow_one]
  rw [deriv_cpow_neg_mul_eq hx hg, hp]
  linear_combination -(β : ℂ) * ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * g x * hq1 +
    ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) * deriv g x * hq2

/-- Left-endpoint generalized boundary limit for `(1 + x)^{-β} g(x)` when `β ∈ (-1, 1)`. -/
theorem tendsto_jacobiWronskIntegrandNeg_cpow_neg_one_add (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1)
    {g : ℝ → ℂ} {g₀ g₁ : ℂ} (hg_on : DifferentiableOn ℝ g (Set.Ioo (-1) 1))
    (hg₀ : Tendsto g (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₀))
    (hg₁ : Tendsto (deriv g) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₁)) :
    Tendsto (jacobiWronskIntegrandNeg α β (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t))
      (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 (if β ≤ 0 then 0 else (β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * g₀)) := by
  by_cases hz : β = 0
  · subst hz
    simp only [le_refl, ↓reduceIte]
    have heq : jacobiWronskIntegrandNeg α 0
        (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ)) * g t) =ᶠ[
          nhdsWithin (-1) (Set.Ioi (-1))] jacobiWronskIntegrandNeg α 0 g := by
      filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
      have hev : (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ)) * g t) =ᶠ[𝓝 x] g := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with t _
        simp
      rw [jacobiWronskIntegrandNeg_apply, jacobiWronskIntegrandNeg_apply, hev.deriv_eq]
      simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, one_mul]
    have h0 := tendsto_jacobiWronskIntegrandNeg_of_tendsto α hβ.1 hg₀ hg₁
    simp only [lt_irrefl, ↓reduceIte] at h0
    exact h0.congr' heq.symm
  · have hpdy : Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ) *
        deriv (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t) x)
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * g₀)) := by
      have hlim := ((tendsto_one_sub_cpow_neg_one_loc (α + 1)).congr' (by
        filter_upwards with x; rw [Complex.ofReal_add, Complex.ofReal_one])).mul
        (((tendsto_const_nhds (x := -(β : ℂ))).mul hg₀).add
          (tendsto_one_add_complex_neg_one.mul hg₁))
      rw [zero_mul, add_zero, Complex.ofReal_add, Complex.ofReal_one, ← mul_assoc,
        mul_comm ((2 : ℂ) ^ ((α : ℂ) + 1)) (-(β : ℂ))] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
      rw [jacobiP_mul_deriv_cpow_neg_mul hx
        ((hg_on x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))]
    by_cases hβ0 : β < 0
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0.le h]
      have hpow : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have hc := (Complex.continuous_ofReal.tendsto 0).comp
          ((tendsto_rpow_nhdsGT_zero_loc (by linarith : 0 < -β)).comp
            tendsto_one_add_nhdsGT_neg_one)
        rw [Complex.ofReal_zero] at hc
        refine hc.congr' ?_
        filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
        dsimp only [Function.comp_apply]
        rw [Complex.ofReal_cpow (by linarith [hx.1]), Complex.ofReal_neg]
      have hw : Tendsto (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * g x)
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        simpa only [zero_mul] using hpow.mul hg₀
      have hsub := (tendsto_const_nhds (x := (1 : ℂ)).mul hw).sub
        ((tendsto_jacobiPrincipalNeg_zero_loc α hβ0).mul hpdy)
      rw [one_mul, zero_mul, sub_zero] at hsub
      refine hsub.congr fun x ↦ ?_
      rw [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h, Complex.ofReal_one]
    · have hβ_pos : 0 < β := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ_pos.not_ge]
      have hneg := hpdy.neg
      rw [neg_mul, neg_mul, neg_neg] at hneg
      refine hneg.congr fun x ↦ ?_
      simp only [jacobiWronskIntegrandNeg_apply, jacobiPrincipalNegQuasi_apply,
        jacobiPrincipalNeg_apply, hβ0, ↓reduceIte, Complex.ofReal_zero, zero_mul, zero_sub,
        Complex.ofReal_one, one_mul]

/-- Left-endpoint generalized derivative limit for `(1 + x)^{-β} g(x)` when `β ∈ (-1, 1)`. -/
theorem tendsto_jacobiWronskPrimeIntegrandNeg_cpow_neg_one_add (α : ℝ) {β : ℝ}
    (hβ : β ∈ Set.Ioo (-1) 1) {g : ℝ → ℂ} {g₁ : ℂ}
    (hg_diff : DifferentiableAt ℝ g (-1))
    (hg_on : DifferentiableOn ℝ g (Set.Ioo (-1) 1))
    (hg₁ : Tendsto (deriv g) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₁)) :
    Tendsto (jacobiWronskPrimeIntegrandNeg α β
        (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t))
      (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 (if β < 0 then -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * g (-1)
        else if β = 0 then g (-1) else 0)) := by
  have hg₀ : Tendsto g (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (g (-1))) :=
    hg_diff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  by_cases hβ0 : β < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hβ0 h]
    have hpdy : Tendsto (fun x : ℝ ↦ (jacobiP α β x : ℂ) *
        deriv (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t) x)
        (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 (-(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * g (-1))) := by
      have hlim := ((tendsto_one_sub_cpow_neg_one_loc (α + 1)).congr' (by
        filter_upwards with x; rw [Complex.ofReal_add, Complex.ofReal_one])).mul
        (((tendsto_const_nhds (x := -(β : ℂ))).mul hg₀).add
          (tendsto_one_add_complex_neg_one.mul hg₁))
      rw [zero_mul, add_zero, Complex.ofReal_add, Complex.ofReal_one, ← mul_assoc,
        mul_comm ((2 : ℂ) ^ ((α : ℂ) + 1)) (-(β : ℂ))] at hlim
      refine hlim.congr' ?_
      filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
      rw [jacobiP_mul_deriv_cpow_neg_mul hx
        ((hg_on x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))]
    refine hpdy.congr fun x ↦ ?_
    simp only [jacobiWronskPrimeIntegrandNeg_apply, jacobiNonprincipalNeg_apply,
      jacobiNonprincipalNegQuasi_apply, hβ0, ↓reduceIte, Complex.ofReal_one, one_mul,
      Complex.ofReal_zero, zero_mul, sub_zero]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hβ0]
    by_cases hz : β = 0
    · subst hz
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      have heq : jacobiWronskPrimeIntegrandNeg α 0
          (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ)) * g t) =ᶠ[
            nhdsWithin (-1) (Set.Ioi (-1))] jacobiWronskPrimeIntegrandNeg α 0 g := by
        filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
        have hev : (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ)) * g t) =ᶠ[𝓝 x] g := by
          filter_upwards [isOpen_Ioo.mem_nhds hx] with t _
          simp
        rw [jacobiWronskPrimeIntegrandNeg_apply, jacobiWronskPrimeIntegrandNeg_apply, hev.deriv_eq]
        simp only [Complex.ofReal_zero, neg_zero, Complex.cpow_zero, one_mul]
      have h0 := tendsto_jacobiWronskPrimeIntegrandNeg_of_tendsto α hβ hg₀ hg₁
      simp only [lt_irrefl, ↓reduceIte] at h0
      exact h0.congr' heq.symm
    · have hβ_pos : 0 < β := lt_of_le_of_ne (not_lt.mp hβ0) (Ne.symm hz)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hz]
      let a0 := jacobiParamA α (-β) (jacobiSigma α β 0)
      let b0 := jacobiParamA α (-β) (-jacobiSigma α β 0)
      have h_half_O : (fun x : ℝ ↦ (((1 + x) / 2 : ℝ) : ℂ)) =O[nhdsWithin (-1) (Set.Ioi (-1))]
          fun x : ℝ ↦ 1 + x := by
        refine IsBigO.of_bound (1 / 2) (Eventually.of_forall fun x ↦ ?_)
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two, Real.norm_eq_abs]
        linarith [abs_nonneg (1 + x)]
      have h_hg_O : (fun x : ℝ ↦ hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2) - 1)
          =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
        have hana : AnalyticAt ℂ (ordinaryHypergeometric (𝔸 := ℂ) a0 b0 (1 - (β : ℂ))) 0 :=
          TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a0 b0 (1 - (β : ℂ)) 0 (by simp)
        have h0 : ordinaryHypergeometric (𝔸 := ℂ) a0 b0 (1 - (β : ℂ)) 0 = 1 := by simp
        have hbo0 : (fun t : ℂ ↦ ordinaryHypergeometric (𝔸 := ℂ) a0 b0 (1 - (β : ℂ)) t - 1)
            =O[𝓝 (0 : ℂ)] fun t ↦ t - 0 := by
          simpa only [h0] using hana.differentiableAt.isBigO_sub
        have h_lim : Tendsto (fun x : ℝ ↦ (((1 + x) / 2 : ℝ) : ℂ))
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
          have hr : Tendsto (fun x : ℝ ↦ (1 + x) / (2 : ℝ))
              (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
            have hc : Continuous fun x : ℝ ↦ (1 + x) / (2 : ℝ) :=
              (continuous_const.add continuous_id).div_const 2
            simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
          simpa only [Function.comp_def, Complex.ofReal_div, Complex.ofReal_add,
            Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_zero] using
            (Complex.continuous_ofReal.tendsto 0).comp hr
        have hbo := hbo0.congr' (Eventually.of_forall fun _ ↦ rfl)
          (Eventually.of_forall fun t ↦ sub_zero t)
        exact ((hbo.comp_tendsto h_lim).trans h_half_O).congr'
          (Eventually.of_forall fun x ↦ by dsimp only [Function.comp_apply]; rw [hgW10_apply])
          (Eventually.of_forall fun _ ↦ rfl)
      have h_re_O : (fun x : ℝ ↦ ((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re : ℂ) - 1)
          =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
        refine (IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans h_hg_O
        rw [one_mul]
        have hsub : ((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re : ℂ) - 1 =
            (((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2) - 1).re : ℝ) : ℂ) := by
          simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_sub, Complex.ofReal_one]
        rw [hsub, Complex.norm_real]
        exact Complex.abs_re_le_norm _
      have h_A_diff : DifferentiableAt ℝ (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ ((α : ℂ) + 1)) (-1) :=
        (((Complex.hasStrictDerivAt_cpow_const (c := (α : ℂ) + 1)
          (Complex.ofReal_mem_slitPlane.mpr (by norm_num : (0 : ℝ) < 1 - (-1)))).hasDerivAt
          ).comp_ofReal.scomp (-1) ((hasDerivAt_id (-1 : ℝ)).const_sub 1)).differentiableAt
      have h_A_O : (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1) - (2 : ℂ) ^ ((α : ℂ) + 1))
          =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
        have hsub := h_A_diff.isBigO_sub.mono
          (nhdsWithin_le_nhds : nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) ≤ 𝓝 (-1))
        refine hsub.congr' (Eventually.of_forall fun x ↦ ?_)
          (Eventually.of_forall fun x ↦ by ring)
        norm_num
      let B : ℝ → ℂ := fun x ↦
        (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
          ((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re : ℂ)
      let A : ℝ → ℂ := fun x ↦ ((1 - x : ℝ) : ℂ) ^ ((α : ℂ) + 1)
      have h_B_lim : Tendsto B (nhdsWithin (-1) (Set.Ioi (-1)))
          (𝓝 ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)) := by
        have h_re_lim : Tendsto (fun x : ℝ ↦ ((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re : ℂ))
            (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 1) := by
          have := (tendsto_const_nhds (x := (1 : ℂ))).add
            (h_re_O.trans_tendsto (tendsto_one_add_nhdsGT_neg_one.mono_right nhdsWithin_le_nhds))
          simpa using this
        simpa only [mul_one] using
          (tendsto_const_nhds (x := (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)).mul h_re_lim
      have h_B_O : (fun x : ℝ ↦ B x - (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)
          =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
        have h := h_re_O.const_mul_left ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹)
        exact h.congr' (Eventually.of_forall fun x ↦ by dsimp only [B]; ring)
          (Eventually.of_forall fun _ ↦ rfl)
      have h_A_lim : Tendsto A (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 ((2 : ℂ) ^ ((α : ℂ) + 1))) := by
        simpa only [Complex.ofReal_add, Complex.ofReal_one] using
          tendsto_one_sub_cpow_neg_one_loc (α + 1)
      have h2_id : (2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1) = 1 := by
        rw [← Complex.cpow_add _ _ two_ne_zero, neg_add_cancel, Complex.cpow_zero]
      have hβc : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ_pos.ne'
      have h_prod_O : (fun x : ℝ ↦ 1 - (β : ℂ) * B x * A x)
          =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
        have h1 : (fun x : ℝ ↦ (B x - (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) * A x)
            =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
          simpa using h_B_O.mul (h_A_lim.isBigO_one ℝ)
        have h2 : (fun x : ℝ ↦ ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹) *
            (A x - (2 : ℂ) ^ ((α : ℂ) + 1))) =O[nhdsWithin (-1) (Set.Ioi (-1))]
            fun x : ℝ ↦ 1 + x :=
          h_A_O.const_mul_left _
        have hsum := (h1.add h2).const_mul_left (-(β : ℂ))
        refine hsum.congr' (Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
        have hid : -(β : ℂ) * ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ *
            (2 : ℂ) ^ ((α : ℂ) + 1)) = -1 := by
          calc -(β : ℂ) * ((2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ * (2 : ℂ) ^ ((α : ℂ) + 1))
              = -(((2 : ℂ) ^ (-((α : ℂ) + 1)) * (2 : ℂ) ^ ((α : ℂ) + 1)) *
                  ((β : ℂ) * (β : ℂ)⁻¹)) := by ring
            _ = -1 := by rw [h2_id, mul_inv_cancel₀ hβc, mul_one]
        linear_combination -hid
      have h_brack_O : (fun x : ℝ ↦
          g x * (1 - (β : ℂ) * B x * A x) + B x * A x * ((1 + x : ℝ) : ℂ) * deriv g x)
          =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
        have ht1 : (fun x : ℝ ↦ g x * (1 - (β : ℂ) * B x * A x))
            =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
          simpa using (hg₀.isBigO_one ℝ).mul h_prod_O
        have ht2 : (fun x : ℝ ↦ (B x * A x * deriv g x) * ((1 + x : ℝ) : ℂ))
            =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ 1 + x := by
          have hba := ((h_B_lim.mul h_A_lim).mul hg₁).isBigO_one ℝ
          have hx_O : (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ)) =O[nhdsWithin (-1) (Set.Ioi (-1))]
              fun x : ℝ ↦ 1 + x :=
            IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ by rw [Complex.norm_real, one_mul])
          simpa using hba.mul hx_O
        exact (ht1.add ht2).congr' (Eventually.of_forall fun x ↦ by ring)
          (Eventually.of_forall fun _ ↦ rfl)
      have hpow_O : (fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)))
          =O[nhdsWithin (-1) (Set.Ioi (-1))] fun x : ℝ ↦ (1 + x : ℝ) ^ (-β) :=
        IsBigO.of_bound 1 (by
          filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
          rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow (by linarith [hx.1]), Complex.norm_real,
            one_mul])
      have hpow_lim : Tendsto (fun x : ℝ ↦ (1 + x) ^ (-β) * (1 + x))
          (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 0) := by
        have hr := (tendsto_rpow_nhdsGT_zero_loc (by linarith [hβ.2] : 0 < 1 - β)).comp
          tendsto_one_add_nhdsGT_neg_one
        refine hr.congr' ?_
        filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
        change (1 + x) ^ (1 - β) = (1 + x) ^ (-β) * (1 + x)
        rw [show (1 - β : ℝ) = -β + 1 by ring, Real.rpow_add (by linarith [hx.1]), Real.rpow_one]
      have h_tot := (hpow_O.mul h_brack_O).trans_tendsto hpow_lim
      refine h_tot.congr' ?_
      filter_upwards [eventually_Ioo_nhdsGT_neg_one] with x hx
      have hnp_eq : (jacobiNonprincipalNeg α β x : ℂ) =
          ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) * B x := by
        have hre_y2 : ((jacobiY2Neg α β 0 x).re : ℂ) =
            ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) *
              ((hgW10 a0 b0 (1 - (β : ℂ)) ((1 + x) / 2)).re : ℂ) := by
          have hpow_re : ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) = (((1 + x) ^ (-β) : ℝ) : ℂ) := by
            rw [Complex.ofReal_cpow (by linarith [hx.1]), Complex.ofReal_neg]
          rw [jacobiY2Neg_of_ne_zero hz, ← hgW10_apply, hpow_re, Complex.re_ofReal_mul,
            Complex.ofReal_mul]
        have h2c : (((2 : ℝ) ^ (-α - 1) * β⁻¹ : ℝ) : ℂ) =
            (2 : ℂ) ^ (-((α : ℂ) + 1)) * (β : ℂ)⁻¹ := by
          rw [Complex.ofReal_mul, Complex.ofReal_cpow two_pos.le, Complex.ofReal_inv,
            Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one,
            show -(α : ℂ) - 1 = -((α : ℂ) + 1) by ring]
        rw [jacobiNonprincipalNeg_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hβ0,
          ite_eq_right_iff.mpr fun h ↦ absurd h hz, ite_eq_left_iff.mpr fun h ↦ absurd hβ.2 h,
          Complex.ofReal_mul, h2c, hre_y2]
        dsimp only [B]; ring
      rw [jacobiWronskPrimeIntegrandNeg_apply,
        jacobiNonprincipalNegQuasi_eq_neg_one α hβ_pos.le hx, Complex.ofReal_neg,
        Complex.ofReal_one, hnp_eq,
        jacobiP_mul_deriv_cpow_neg_mul hx ((hg_on x hx).differentiableAt (isOpen_Ioo.mem_nhds hx))]
      dsimp only [A]; ring

/-! ### 2. Endpoint Generalized Boundary Values of Table 1 Eigensolutions -/

private lemma continuous_poly_ofReal (Q : ℝ[X]) :
    Continuous (fun x : ℝ ↦ Complex.ofReal (Q.eval x)) :=
  Complex.continuous_ofReal.comp
    (by simpa [Polynomial.aeval_def] using (Q.contDiff_aeval (𝕜 := ℝ) 0).continuous)

private lemma contDiffOn_one_add_cpow (c : ℂ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ c) (Set.Ioo (-1) 1) := fun t ht ↦
  let f : ℝ → ℂ := fun s ↦ ((1 + s : ℝ) : ℂ)
  have hf : ContDiffAt ℝ 2 f t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t (contDiff_const.add contDiff_id).contDiffAt
  have hcp : ContDiffAt ℝ 2 (fun z : ℂ ↦ z ^ c) (f t) :=
    (analyticAt_id.cpow analyticAt_const
      (Complex.ofReal_mem_slitPlane.mpr (by linarith [ht.1]))).contDiffAt.restrict_scalars ℝ
  (hcp.comp t hf).contDiffWithinAt

private lemma contDiffOn_one_sub_cpow (c : ℂ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ c) (Set.Ioo (-1) 1) := fun t ht ↦
  let f : ℝ → ℂ := fun s ↦ ((1 - s : ℝ) : ℂ)
  have hf : ContDiffAt ℝ 2 f t :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp t (contDiff_const.sub contDiff_id).contDiffAt
  have hcp : ContDiffAt ℝ 2 (fun z : ℂ ↦ z ^ c) (f t) :=
    (analyticAt_id.cpow analyticAt_const
      (Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr ht.2))).contDiffAt.restrict_scalars ℝ
  (hcp.comp t hf).contDiffWithinAt

private lemma poly_tendsto_eval (Q : ℝ[X]) (c : ℝ) :
    Tendsto (fun x : ℝ ↦ Complex.ofReal (Q.eval x)) (nhdsWithin c (Set.Ioi c))
      (𝓝 (Complex.ofReal (Q.eval c))) :=
  (continuous_poly_ofReal Q).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

private lemma differentiableWithinAt_jacobiPoly_ofReal (α β : ℝ) (n : ℕ) (x : ℝ) :
    DifferentiableWithinAt ℝ (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t))
      (Set.Ioo (-1) 1) x :=
  ((jacobiPoly ℝ α β n).hasDerivAt x).ofReal_comp.differentiableAt.differentiableWithinAt

private lemma poly_tendsto_deriv (Q : ℝ[X]) (c : ℝ) :
    Tendsto (deriv fun x : ℝ ↦ Complex.ofReal (Q.eval x)) (nhdsWithin c (Set.Ioi c))
      (𝓝 (Complex.ofReal (Q.derivative.eval c))) := by
  have hfn : deriv (fun x : ℝ ↦ Complex.ofReal (Q.eval x)) =
      fun x : ℝ ↦ Complex.ofReal (Q.derivative.eval x) :=
    funext fun t ↦ (Q.hasDerivAt t).ofReal_comp.deriv
  rw [hfn]
  exact poly_tendsto_eval Q.derivative c

private lemma differentiableAt_one_sub_cpow_mul_poly (α : ℝ) (Q : ℝ[X]) {x : ℝ} (hx : x < 1) :
    DifferentiableAt ℝ
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.eval t)) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx
  have hc0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-(α : ℂ)))
      (-(α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ) - 1)) (1 - x) :=
    (Complex.hasStrictDerivAt_cpow_const (c := -(α : ℂ))
      (Complex.ofReal_mem_slitPlane.mpr h1x)).hasDerivAt.comp_ofReal
  have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub 1
  exact ((hc0.scomp x hlin).differentiableAt.mul
    ((Q.hasDerivAt x).ofReal_comp).differentiableAt)

private lemma continuousOn_deriv_one_sub_cpow_mul_poly (α : ℝ) (Q : ℝ[X]) :
    ContinuousOn (deriv fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.eval t))
      (Set.Iio 1) := by
  have heq : EqOn (deriv fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.eval t))
      (fun x : ℝ ↦ (α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ) - 1) * Complex.ofReal (Q.eval x) +
        ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.derivative.eval x)) (Set.Iio 1) := by
    intro x hx
    have hc0 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ (-(α : ℂ)))
        (-(α : ℂ) * ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ) - 1)) (1 - x) :=
      (Complex.hasStrictDerivAt_cpow_const (c := -(α : ℂ))
        (Complex.ofReal_mem_slitPlane.mpr (sub_pos.mpr hx))).hasDerivAt.comp_ofReal
    have hlin : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) x := by
      simpa using (hasDerivAt_id x).const_sub 1
    have hpow := (hc0.scomp x hlin).congr_deriv (by rw [neg_one_smul, neg_mul, neg_neg])
    exact (hpow.mul (Q.hasDerivAt x).ofReal_comp).deriv
  refine ContinuousOn.congr ?_ heq
  have hcp : ∀ p : ℝ, ContinuousOn (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (p : ℂ)) (Set.Iio 1) := by
    intro p
    refine ContinuousOn.congr (f := fun x : ℝ ↦ (((1 - x) ^ p : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn
        (((continuous_const.sub continuous_id).continuousOn).rpow_const fun x hx ↦
          Or.inl (sub_pos.mpr hx).ne')) fun x hx ↦ ?_
    dsimp only; rw [Complex.ofReal_cpow (sub_pos.mpr hx).le]
  have hcp1 : ContinuousOn (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ) - 1)) (Set.Iio 1) := by
    simpa only [Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one] using hcp (-α - 1)
  have hcp0 : ContinuousOn (fun x : ℝ ↦ ((1 - x : ℝ) : ℂ) ^ (-(α : ℂ))) (Set.Iio 1) := by
    simpa only [Complex.ofReal_neg] using hcp (-α)
  exact ((continuousOn_const.mul hcp1).mul (continuous_poly_ofReal Q).continuousOn).add
    (hcp0.mul (continuous_poly_ofReal Q.derivative).continuousOn)

private lemma jacobiWronskIntegrandPos_const_mul_comp_neg (α β : ℝ) (c : ℂ) (y w : ℝ → ℂ)
    (heq : ∀ t : ℝ, y t = c * w (-t)) {L : ℂ}
    (hL : Tendsto (jacobiWronskIntegrandNeg β α w) (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 L)) :
    Tendsto (jacobiWronskIntegrandPos α β y) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (c * ((if α < 0 then (1 : ℂ) else -1) * L))) := by
  have hcomp := (tendsto_jacobiWronskIntegrandPos_comp_neg (α := α) (β := β) hL).const_mul c
  refine hcomp.congr fun x ↦ ?_
  have hfn : y = fun t : ℝ ↦ c * w (-t) := funext heq
  rw [hfn, jacobiWronskIntegrandPos_apply, jacobiWronskIntegrandPos_apply, deriv_const_mul_field]
  ring

private lemma jacobiWronskPrimeIntegrandPos_const_mul_comp_neg (α β : ℝ) (c : ℂ) (y w : ℝ → ℂ)
    (heq : ∀ t : ℝ, y t = c * w (-t)) {L : ℂ}
    (hL : Tendsto (jacobiWronskPrimeIntegrandNeg β α w)
      (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 L)) :
    Tendsto (jacobiWronskPrimeIntegrandPos α β y) (nhdsWithin 1 (Set.Iio 1))
      (𝓝 (c * ((if α < 0 then (-1 : ℂ) else 1) * L))) := by
  have hcomp := (tendsto_jacobiWronskPrimeIntegrandPos_comp_neg (α := α) (β := β) hL).const_mul c
  refine hcomp.congr fun x ↦ ?_
  have hfn : y = fun t : ℝ ↦ c * w (-t) := funext heq
  rw [hfn, jacobiWronskPrimeIntegrandPos_apply, jacobiWronskPrimeIntegrandPos_apply,
    deriv_const_mul_field]
  ring

private lemma jacobiPoly_eval_eq_neg_one_pow_comp_neg (α β : ℝ) (n : ℕ) (t : ℝ) :
    Complex.ofReal ((jacobiPoly ℝ α β n).eval t) =
      (-1 : ℂ) ^ n * Complex.ofReal ((jacobiPoly ℝ β α n).eval (-t)) := by
  have hr := jacobiPoly_eval_neg ℝ α β n (-t)
  rw [neg_neg] at hr
  exact_mod_cast hr

private lemma jacobiPoly_eval_one_eq_neg_one_pow (α β : ℝ) (n : ℕ) :
    ((-1 : ℂ) ^ n * Complex.ofReal ((jacobiPoly ℝ β α n).eval (-1))) =
      Complex.ofReal ((jacobiPoly ℝ α β n).eval 1) :=
  (jacobiPoly_eval_eq_neg_one_pow_comp_neg α β n 1).symm

private lemma tendsto_one_sub_cpow_mul_poly_neg_one (α : ℝ) (Q : ℝ[X]) :
    Tendsto (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.eval t))
      (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 ((2 : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.eval (-1)))) := by
  have hpow := (tendsto_one_sub_cpow_neg_one_loc (-α)).congr (fun _ ↦ by rw [Complex.ofReal_neg])
  rw [Complex.ofReal_neg] at hpow
  exact hpow.mul (poly_tendsto_eval Q (-1))

private lemma tendsto_deriv_one_sub_cpow_mul_poly_neg_one (α : ℝ) (Q : ℝ[X]) :
    Tendsto (deriv fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.eval t))
      (nhdsWithin (-1) (Set.Ioi (-1)))
      (𝓝 (deriv (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.ofReal (Q.eval t)) (-1))) :=
  ((continuousOn_deriv_one_sub_cpow_mul_poly α Q).continuousAt
    (IsOpen.mem_nhds isOpen_Iio (by norm_num : (-1 : ℝ) ∈ Set.Iio 1))).tendsto.mono_left
    nhdsWithin_le_nhds

/-- Left-endpoint generalized boundary value of `P_n^{α,β}` at `x = -1` for `-1 < β`. -/
theorem jacobiWronskTildeNeg_table1_first (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    jacobiWronskTildeNeg α β (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) =
      if β < 0 then Complex.ofReal ((jacobiPoly ℝ α β n).eval (-1)) else 0 :=
  jacobiWronskTildeNeg_eq_of_tendsto (tendsto_jacobiWronskIntegrandNeg_of_tendsto α hβ
    (poly_tendsto_eval (jacobiPoly ℝ α β n) (-1))
    (poly_tendsto_deriv (jacobiPoly ℝ α β n) (-1)))

/-- Left-endpoint generalized derivative of `P_n^{α,β}` at `x = -1` (`β ∈ (-1, 1)`), vanishing in
the Neumann regime `β ∈ (-1, 0)`. -/
theorem jacobiWronskTildePrimeNeg_table1_first (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (n : ℕ) :
    jacobiWronskTildePrimeNeg α β (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) =
      if β < 0 then 0 else Complex.ofReal ((jacobiPoly ℝ α β n).eval (-1)) :=
  jacobiWronskTildePrimeNeg_eq_of_tendsto (tendsto_jacobiWronskPrimeIntegrandNeg_of_tendsto α hβ
    (poly_tendsto_eval (jacobiPoly ℝ α β n) (-1))
    (poly_tendsto_deriv (jacobiPoly ℝ α β n) (-1)))

/-- Right-endpoint generalized boundary value of `P_n^{α,β}` at `x = +1` for `-1 < α`
(Friedrichs for `α ≥ 0`). -/
theorem jacobiWronskTildePos_table1_first {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePos α β (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) =
      if α < 0 then Complex.ofReal ((jacobiPoly ℝ α β n).eval 1) else 0 := by
  have hlim := jacobiWronskIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n)
    (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t))
    (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ β α n).eval t))
    (fun t ↦ jacobiPoly_eval_eq_neg_one_pow_comp_neg α β n t)
    (tendsto_jacobiWronskIntegrandNeg_of_tendsto β hα
      (poly_tendsto_eval (jacobiPoly ℝ β α n) (-1))
      (poly_tendsto_deriv (jacobiPoly ℝ β α n) (-1)))
  rw [jacobiWronskTildePos_eq_of_tendsto hlim]
  by_cases hlt : α < 0
  · simp only [hlt, ↓reduceIte, one_mul, jacobiPoly_eval_one_eq_neg_one_pow]
  · simp [hlt]

/-- Right-endpoint generalized derivative of `P_n^{α,β}` at `x = +1` for `α ∈ (-1, 1)`
(Neumann for `α ∈ (-1, 0)`). -/
theorem jacobiWronskTildePrimePos_table1_first {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePrimePos α β (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) =
      if α < 0 then 0 else Complex.ofReal ((jacobiPoly ℝ α β n).eval 1) := by
  have hlim := jacobiWronskPrimeIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n)
    (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t))
    (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ β α n).eval t))
    (fun t ↦ jacobiPoly_eval_eq_neg_one_pow_comp_neg α β n t)
    (tendsto_jacobiWronskPrimeIntegrandNeg_of_tendsto β hα
      (poly_tendsto_eval (jacobiPoly ℝ β α n) (-1))
      (poly_tendsto_deriv (jacobiPoly ℝ β α n) (-1)))
  rw [jacobiWronskTildePrimePos_eq_of_tendsto hlim]
  by_cases hlt : α < 0
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, one_mul, jacobiPoly_eval_one_eq_neg_one_pow]

/-- Left-endpoint generalized boundary value of `(1 - x)^{-α} P_n^{-α,β}` at `x = -1` for
`-1 < β` (Friedrichs for `β ≥ 0`). -/
theorem jacobiWronskTildeNeg_table1_second (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    jacobiWronskTildeNeg α β
        (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) =
      if β < 0 then (2 : ℂ) ^ (-(α : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval (-1))
      else 0 := by
  have hg₀ := tendsto_one_sub_cpow_mul_poly_neg_one α (jacobiPoly ℝ (-α) β n)
  have hg₁ := tendsto_deriv_one_sub_cpow_mul_poly_neg_one α (jacobiPoly ℝ (-α) β n)
  exact jacobiWronskTildeNeg_eq_of_tendsto
    (tendsto_jacobiWronskIntegrandNeg_of_tendsto α hβ hg₀ hg₁)

/-- Left-endpoint generalized derivative of `(1 - x)^{-α} P_n^{-α,β}` at `x = -1` for
`β ∈ (-1, 1)` (Neumann for `β ∈ (-1, 0)`). -/
theorem jacobiWronskTildePrimeNeg_table1_second (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (n : ℕ) :
    jacobiWronskTildePrimeNeg α β
        (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) =
      if β < 0 then 0
      else (2 : ℂ) ^ (-(α : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval (-1)) := by
  have hg₀ := tendsto_one_sub_cpow_mul_poly_neg_one α (jacobiPoly ℝ (-α) β n)
  have hg₁ := tendsto_deriv_one_sub_cpow_mul_poly_neg_one α (jacobiPoly ℝ (-α) β n)
  exact jacobiWronskTildePrimeNeg_eq_of_tendsto
    (tendsto_jacobiWronskPrimeIntegrandNeg_of_tendsto α hβ hg₀ hg₁)

/-- Right-endpoint generalized boundary value of `(1 - x)^{-α} P_n^{-α,β}` at `x = +1` for
`α ∈ (-1, 1)` (Friedrichs for `α ∈ (-1, 0]`). -/
theorem jacobiWronskTildePos_table1_second {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePos α β
        (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) =
      if α ≤ 0 then 0 else
        -(α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) * Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval 1) := by
  have heq : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t) = (-1 : ℂ) ^ n *
      (((1 + (-t) : ℝ) : ℂ) ^ (-(α : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ β (-α) n).eval (-t))) := fun t ↦ by
    rw [jacobiPoly_eval_eq_neg_one_pow_comp_neg (-α) β n t, show 1 + -t = 1 - t by ring]; ring
  have hlim := jacobiWronskIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n) _ _ heq
    (tendsto_jacobiWronskIntegrandNeg_cpow_neg_one_add β hα
      (fun x _ ↦ differentiableWithinAt_jacobiPoly_ofReal β (-α) n x)
      (poly_tendsto_eval (jacobiPoly ℝ β (-α) n) (-1))
      (poly_tendsto_deriv (jacobiPoly ℝ β (-α) n) (-1)))
  rw [jacobiWronskTildePos_eq_of_tendsto hlim]
  by_cases hle : α ≤ 0
  · simp [hle]
  · have hlt : ¬ α < 0 := fun h ↦ hle h.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    have hev1 := jacobiPoly_eval_one_eq_neg_one_pow (-α) β n
    linear_combination -((α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1)) * hev1

/-- Right-endpoint generalized derivative of `(1 - x)^{-α} P_n^{-α,β}` at `x = +1` for
`α ∈ (-1, 1)` (Neumann for `α ∈ (0, 1)`). -/
theorem jacobiWronskTildePrimePos_table1_second {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePrimePos α β
        (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) =
      if α < 0 then
        (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) * Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval 1)
      else if α = 0 then Complex.ofReal ((jacobiPoly ℝ 0 β n).eval 1)
      else 0 := by
  have heq : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t) = (-1 : ℂ) ^ n *
      (((1 + (-t) : ℝ) : ℂ) ^ (-(α : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ β (-α) n).eval (-t))) := fun t ↦ by
    rw [jacobiPoly_eval_eq_neg_one_pow_comp_neg (-α) β n t, show 1 + -t = 1 - t by ring]; ring
  have hlim := jacobiWronskPrimeIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n) _ _ heq
    (tendsto_jacobiWronskPrimeIntegrandNeg_cpow_neg_one_add β hα
      ((jacobiPoly ℝ β (-α) n).hasDerivAt (-1)).ofReal_comp.differentiableAt
      (fun x _ ↦ differentiableWithinAt_jacobiPoly_ofReal β (-α) n x)
      (poly_tendsto_deriv (jacobiPoly ℝ β (-α) n) (-1)))
  rw [jacobiWronskTildePrimePos_eq_of_tendsto hlim]
  by_cases hlt : α < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
    have hev1 := jacobiPoly_eval_one_eq_neg_one_pow (-α) β n
    linear_combination (α : ℂ) * (2 : ℂ) ^ ((β : ℂ) + 1) * hev1
  · by_cases hz : α = 0
    · subst hz
      simp only [hlt, ↓reduceIte, one_mul, neg_zero, jacobiPoly_eval_one_eq_neg_one_pow 0 β n]
    · simp [hlt, hz]

/-- Left-endpoint generalized boundary value of `(1 + x)^{-β} P_n^{α,-β}` at `x = -1` for
`β ∈ (-1, 1)` (Friedrichs for `β ∈ (-1, 0]`). -/
theorem jacobiWronskTildeNeg_table1_third (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (n : ℕ) :
    jacobiWronskTildeNeg α β
        (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) =
      if β ≤ 0 then 0 else
        (β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval (-1)) :=
  jacobiWronskTildeNeg_eq_of_tendsto (tendsto_jacobiWronskIntegrandNeg_cpow_neg_one_add α hβ
    (fun x _ ↦ differentiableWithinAt_jacobiPoly_ofReal α (-β) n x)
    (poly_tendsto_eval (jacobiPoly ℝ α (-β) n) (-1))
    (poly_tendsto_deriv (jacobiPoly ℝ α (-β) n) (-1)))

/-- Left-endpoint generalized derivative of `(1 + x)^{-β} P_n^{α,-β}` at `x = -1` for
`β ∈ (-1, 1)` (Neumann for `β ∈ (0, 1)`). -/
theorem jacobiWronskTildePrimeNeg_table1_third (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (n : ℕ) :
    jacobiWronskTildePrimeNeg α β
        (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) =
      if β < 0 then
        -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval (-1))
      else if β = 0 then Complex.ofReal ((jacobiPoly ℝ α 0 n).eval (-1))
      else 0 := by
  have hlim := tendsto_jacobiWronskPrimeIntegrandNeg_cpow_neg_one_add α hβ
    ((jacobiPoly ℝ α (-β) n).hasDerivAt (-1)).ofReal_comp.differentiableAt
    (fun x _ ↦ differentiableWithinAt_jacobiPoly_ofReal α (-β) n x)
    (poly_tendsto_deriv (jacobiPoly ℝ α (-β) n) (-1))
  rw [jacobiWronskTildePrimeNeg_eq_of_tendsto hlim]
  split_ifs with hlt hz
  · rfl
  · subst hz; simp
  · rfl

/-- Right-endpoint generalized boundary value of `(1 + x)^{-β} P_n^{α,-β}` at `x = +1` for
`-1 < α` (Friedrichs for `α ≥ 0`). -/
theorem jacobiWronskTildePos_table1_third {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePos α β
        (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) =
      if α < 0 then (2 : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval 1)
      else 0 := by
  have heq : ∀ t : ℝ, ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t) = (-1 : ℂ) ^ n *
      (((1 - (-t) : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-β) α n).eval (-t))) := fun t ↦ by
    rw [jacobiPoly_eval_eq_neg_one_pow_comp_neg α (-β) n t, show 1 - -t = 1 + t by ring]; ring
  have hg₀ := tendsto_one_sub_cpow_mul_poly_neg_one β (jacobiPoly ℝ (-β) α n)
  have hg₁ := tendsto_deriv_one_sub_cpow_mul_poly_neg_one β (jacobiPoly ℝ (-β) α n)
  have hlim := jacobiWronskIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n) _ _ heq
    (tendsto_jacobiWronskIntegrandNeg_of_tendsto β hα hg₀ hg₁)
  rw [jacobiWronskTildePos_eq_of_tendsto hlim]
  by_cases hlt : α < 0
  · simp only [hlt, ↓reduceIte, one_mul]
    have hev1 := jacobiPoly_eval_one_eq_neg_one_pow α (-β) n
    linear_combination (2 : ℂ) ^ (-(β : ℂ)) * hev1
  · simp [hlt]

/-- Right-endpoint generalized derivative of `(1 + x)^{-β} P_n^{α,-β}` at `x = +1` for
`α ∈ (-1, 1)` (Neumann for `α ∈ (-1, 0)`). -/
theorem jacobiWronskTildePrimePos_table1_third {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePrimePos α β
        (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
          Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) =
      if α < 0 then 0
      else (2 : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval 1) := by
  have heq : ∀ t : ℝ, ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t) = (-1 : ℂ) ^ n *
      (((1 - (-t) : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-β) α n).eval (-t))) := fun t ↦ by
    rw [jacobiPoly_eval_eq_neg_one_pow_comp_neg α (-β) n t, show 1 - -t = 1 + t by ring]; ring
  have hg₀ := tendsto_one_sub_cpow_mul_poly_neg_one β (jacobiPoly ℝ (-β) α n)
  have hg₁ := tendsto_deriv_one_sub_cpow_mul_poly_neg_one β (jacobiPoly ℝ (-β) α n)
  have hlim := jacobiWronskPrimeIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n) _ _ heq
    (tendsto_jacobiWronskPrimeIntegrandNeg_of_tendsto β hα hg₀ hg₁)
  rw [jacobiWronskTildePrimePos_eq_of_tendsto hlim]
  by_cases hlt : α < 0
  · simp [hlt]
  · simp only [hlt, ↓reduceIte, one_mul]
    have hev1 := jacobiPoly_eval_one_eq_neg_one_pow α (-β) n
    linear_combination (2 : ℂ) ^ (-(β : ℂ)) * hev1

private lemma two_cpow_add_one_mul_neg (α : ℝ) :
    (2 : ℂ) ^ ((α : ℂ) + 1) * (2 : ℂ) ^ (-(α : ℂ)) = 2 := by
  rw [← Complex.cpow_add _ _ two_ne_zero, show (α : ℂ) + 1 + -(α : ℂ) = 1 by ring, Complex.cpow_one]

/-- Left-endpoint generalized boundary value of `(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` at
`x = -1` for `β ∈ (-1, 1)` (Friedrichs for `β ∈ (-1, 0]`). -/
theorem jacobiWronskTildeNeg_table1_fourth (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (n : ℕ) :
    jacobiWronskTildeNeg α β (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) =
      if β ≤ 0 then 0 else 2 * (β : ℂ) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-1)) := by
  let g : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
    Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)
  have hg_diff : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ g t := fun t ht ↦
    differentiableAt_one_sub_cpow_mul_poly α (jacobiPoly ℝ (-α) (-β) n) ht.2
  have hg₀ : Tendsto g (nhdsWithin (-1) (Set.Ioi (-1))) _ :=
    tendsto_one_sub_cpow_mul_poly_neg_one α (jacobiPoly ℝ (-α) (-β) n)
  have hg₁ : Tendsto (deriv g) (nhdsWithin (-1) (Set.Ioi (-1))) _ :=
    tendsto_deriv_one_sub_cpow_mul_poly_neg_one α (jacobiPoly ℝ (-α) (-β) n)
  have hlim := tendsto_jacobiWronskIntegrandNeg_cpow_neg_one_add α hβ
    (fun t ht ↦ (hg_diff t ht).differentiableWithinAt) hg₀ hg₁
  rw [show (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t) = fun t : ℝ ↦
      ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t) from
      funext fun t ↦ by dsimp only [g]; ring] at hlim
  rw [jacobiWronskTildeNeg_eq_of_tendsto hlim]
  split_ifs with hle
  · rfl
  · linear_combination (β : ℂ) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-1)) *
      two_cpow_add_one_mul_neg α

/-- Left-endpoint generalized derivative of `(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` at
`x = -1` for `β ∈ (-1, 1)` (Neumann for `β ∈ (0, 1)`). -/
theorem jacobiWronskTildePrimeNeg_table1_fourth (α : ℝ) {β : ℝ} (hβ : β ∈ Set.Ioo (-1) 1) (n : ℕ) :
    jacobiWronskTildePrimeNeg α β (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) =
      if β < 0 then -2 * (β : ℂ) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-1))
      else if β = 0 then (2 : ℂ) ^ (-(α : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) 0 n).eval (-1))
      else 0 := by
  let g : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
    Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)
  have hg_diff : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ g t := fun t ht ↦
    differentiableAt_one_sub_cpow_mul_poly α (jacobiPoly ℝ (-α) (-β) n) ht.2
  have hg₁ := tendsto_deriv_one_sub_cpow_mul_poly_neg_one α (jacobiPoly ℝ (-α) (-β) n)
  have hlim := tendsto_jacobiWronskPrimeIntegrandNeg_cpow_neg_one_add α hβ
    (differentiableAt_one_sub_cpow_mul_poly α (jacobiPoly ℝ (-α) (-β) n) (by norm_num))
    (fun t ht ↦ (hg_diff t ht).differentiableWithinAt) hg₁
  rw [show (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t) = fun t : ℝ ↦
      ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t) from
      funext fun t ↦ by dsimp only [g]; ring] at hlim
  rw [jacobiWronskTildePrimeNeg_eq_of_tendsto hlim]
  have hg_val : g (-1) = (2 : ℂ) ^ (-(α : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-1)) := by
    dsimp only [g]; rw [show (1 - (-1 : ℝ) : ℝ) = 2 by norm_num]; push_cast; rfl
  split_ifs with hlt hz
  · change -(β : ℂ) * (2 : ℂ) ^ ((α : ℂ) + 1) * g (-1) =
        -2 * (β : ℂ) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-1))
    rw [hg_val]
    linear_combination -(β : ℂ) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-1)) *
      two_cpow_add_one_mul_neg α
  · subst hz; simp [one_add_one_eq_two]
  · rfl

/-- Right-endpoint generalized boundary value of `(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` at
`x = +1` for `α ∈ (-1, 1)` (Friedrichs for `α ∈ (-1, 0]`). -/
theorem jacobiWronskTildePos_table1_fourth {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePos α β (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) =
      if α ≤ 0 then 0 else -2 * (α : ℂ) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval 1) := by
  let g : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(β : ℂ)) *
    Complex.ofReal ((jacobiPoly ℝ (-β) (-α) n).eval t)
  let w : ℝ → ℂ := fun t ↦ ((1 + t : ℝ) : ℂ) ^ (-(α : ℂ)) * g t
  have heq : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t) = (-1 : ℂ) ^ n * w (-t) := fun t ↦ by
    dsimp only [w, g]
    rw [jacobiPoly_eval_eq_neg_one_pow_comp_neg (-α) (-β) n t, show 1 + -t = 1 - t by ring,
      show 1 - -t = 1 + t by ring]; ring
  have hg₀ : Tendsto g (nhdsWithin (-1) (Set.Ioi (-1))) _ :=
    tendsto_one_sub_cpow_mul_poly_neg_one β (jacobiPoly ℝ (-β) (-α) n)
  have hg₁ : Tendsto (deriv g) (nhdsWithin (-1) (Set.Ioi (-1))) _ :=
    tendsto_deriv_one_sub_cpow_mul_poly_neg_one β (jacobiPoly ℝ (-β) (-α) n)
  have hlim := jacobiWronskIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n) _ w heq
    (tendsto_jacobiWronskIntegrandNeg_cpow_neg_one_add β hα
      (fun t ht ↦ (differentiableAt_one_sub_cpow_mul_poly β _ ht.2).differentiableWithinAt)
      hg₀ hg₁)
  rw [jacobiWronskTildePos_eq_of_tendsto hlim]
  by_cases hle : α ≤ 0
  · simp [hle]
  · have hlt : ¬ α < 0 := fun h ↦ hle h.le
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle,
      ite_eq_right_iff.mpr fun h ↦ absurd h hlt, ite_eq_right_iff.mpr fun h ↦ absurd h hle]
    have hev1 := jacobiPoly_eval_one_eq_neg_one_pow (-α) (-β) n
    have hmul := two_cpow_add_one_mul_neg β
    linear_combination -((α : ℂ) * ((-1 : ℂ) ^ n * Complex.ofReal
      ((jacobiPoly ℝ (-β) (-α) n).eval (-1)))) * hmul - 2 * (α : ℂ) * hev1

/-- Right-endpoint generalized derivative of `(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` at
`x = +1` for `α ∈ (-1, 1)` (Neumann for `α ∈ (0, 1)`). -/
theorem jacobiWronskTildePrimePos_table1_fourth {α : ℝ} (hα : α ∈ Set.Ioo (-1) 1) (β : ℝ) (n : ℕ) :
    jacobiWronskTildePrimePos α β (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) =
      if α < 0 then 2 * (α : ℂ) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval 1)
      else if α = 0 then (2 : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ 0 (-β) n).eval 1)
      else 0 := by
  let g : ℝ → ℂ := fun t ↦ ((1 - t : ℝ) : ℂ) ^ (-(β : ℂ)) *
    Complex.ofReal ((jacobiPoly ℝ (-β) (-α) n).eval t)
  let w : ℝ → ℂ := fun t ↦ ((1 + t : ℝ) : ℂ) ^ (-(α : ℂ)) * g t
  have heq : ∀ t : ℝ, ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t) = (-1 : ℂ) ^ n * w (-t) := fun t ↦ by
    dsimp only [w, g]
    rw [jacobiPoly_eval_eq_neg_one_pow_comp_neg (-α) (-β) n t, show 1 + -t = 1 - t by ring,
      show 1 - -t = 1 + t by ring]; ring
  have hg₁ := tendsto_deriv_one_sub_cpow_mul_poly_neg_one β (jacobiPoly ℝ (-β) (-α) n)
  have hlim := jacobiWronskPrimeIntegrandPos_const_mul_comp_neg α β ((-1 : ℂ) ^ n) _ w heq
    (tendsto_jacobiWronskPrimeIntegrandNeg_cpow_neg_one_add β hα
      (differentiableAt_one_sub_cpow_mul_poly β (jacobiPoly ℝ (-β) (-α) n) (by norm_num))
      (fun t ht ↦ (differentiableAt_one_sub_cpow_mul_poly β _ ht.2).differentiableWithinAt) hg₁)
  rw [jacobiWronskTildePrimePos_eq_of_tendsto hlim]
  have hg_val : g (-1) = (2 : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-β) (-α) n).eval (-1)) := by
    dsimp only [g]; norm_num
  by_cases hlt : α < 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
      ite_eq_left_iff.mpr fun h ↦ absurd hlt h, hg_val]
    have hev1 := jacobiPoly_eval_one_eq_neg_one_pow (-α) (-β) n
    have hmul := two_cpow_add_one_mul_neg β
    linear_combination (α : ℂ) * ((-1 : ℂ) ^ n * Complex.ofReal
      ((jacobiPoly ℝ (-β) (-α) n).eval (-1))) * hmul + 2 * (α : ℂ) * hev1
  · by_cases hz : α = 0
    · subst hz
      simp only [lt_irrefl, ↓reduceIte, one_mul, neg_zero, hg_val]
      have hev1 := jacobiPoly_eval_one_eq_neg_one_pow 0 (-β) n
      linear_combination (2 : ℂ) ^ (-(β : ℂ)) * hev1
    · simp [hlt, hz]

/-! ### 3. `L²` Membership and `jacobiMaxOp` Eigensolutions for Table 1 Families -/

private lemma exists_cutoff_bound_near_neg_one {u : ℝ → ℂ} {u₀ : ℂ}
    (hlim : Tendsto u (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 u₀)) :
    ∃ c ∈ Set.Ioo (-1 : ℝ) 0, ∀ x ∈ Set.Ioo (-1 : ℝ) c, ‖u x‖ ≤ ‖u₀‖ + 1 := by
  have hmem : {x : ℝ | ‖u x‖ < ‖u₀‖ + 1} ∈ nhdsWithin (-1 : ℝ) (Set.Ioi (-1)) :=
    hlim.norm (Iio_mem_nhds (lt_add_one ‖u₀‖))
  obtain ⟨U, hU_nhds, hU_sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hmem
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let c : ℝ := min (-1 + δ / 2) (-1 / 2)
  refine ⟨c, ⟨lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num)⟩, fun x hx ↦ ?_⟩
  have hx_dist : x ∈ Metric.ball (-1 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hxc : x < -1 + δ / 2 := hx.2.trans_le (min_le_left _ _)
    exact ⟨by linarith [hx.1], by linarith⟩
  exact (hU_sub ⟨hball hx_dist, hx.1⟩).le

private lemma memLp_slMeasure_Ioo_neg_one_c_of_bound {α β s C : ℝ} {c : ℝ}
    (hc : c ∈ Set.Ioo (-1 : ℝ) 0) {u : ℝ → ℂ} (hu : ContinuousOn u (Set.Ioo (-1) 1))
    (hs : -1 < s) (hbd : ∀ x ∈ Set.Ioo (-1 : ℝ) c, ‖u x‖ ^ 2 ≤ C * (1 + x) ^ (s - β)) :
    MemLp u 2 (slMeasure ((-1 : ℝ) : EReal) (c : EReal) (jacobiR α β)) := by
  have hoo := openInterval_coe_coe (-1) c
  have hsub : Set.Ioo (-1 : ℝ) c ⊆ Set.Ioo (-1) 1 :=
    Ioo_subset_Ioo_right (hc.2.trans zero_lt_one).le
  have hu_c : ContinuousOn u (openInterval ((-1 : ℝ) : EReal) (c : EReal)) := hoo ▸ hu.mono hsub
  have hm_r : AEMeasurable (fun x ↦ ENNReal.ofReal (jacobiR α β x))
      (volume.restrict (openInterval ((-1 : ℝ) : EReal) (c : EReal))) :=
    hoo ▸ ((continuousOn_jacobiR α β).mono hsub).aestronglyMeasurable
      measurableSet_Ioo |>.aemeasurable.ennreal_ofReal
  have hm_u : AEStronglyMeasurable u (slMeasure ((-1 : ℝ) : EReal) (c : EReal) (jacobiR α β)) :=
    (hu_c.aestronglyMeasurable (MeasurableSet.openInterval ((-1 : ℝ) : EReal) (c : EReal))).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [memLp_two_iff_integrable_sq_norm hm_u, slMeasure_def,
    integrable_withDensity_iff_integrable_smul₀' hm_r
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_s : IntegrableOn (jacobiR α s) (Set.Ioo (-1) c) volume :=
    ((integrableOn_jacobiR_Ioo_neg_one_zero_iff α s).mpr hs).mono_set (Ioo_subset_Ioo_right hc.2.le)
  have hint_dom : IntegrableOn (fun x ↦ jacobiR α β x * ‖u x‖ ^ 2) (Set.Ioo (-1) c) volume := by
    refine (hint_s.norm.mul_const (max C 0)).mono'
      ((((continuousOn_jacobiR α β).mono hsub).mul (hu.mono hsub |>.norm.pow 2)
        ).aestronglyMeasurable measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx_oo := hsub hx
    have hrx : 0 < jacobiR α β x := jacobiR_pos α β hx_oo
    have hrs : 0 < jacobiR α s x := jacobiR_pos α s hx_oo
    have hmul_eq : jacobiR α β x * ((1 + x) ^ (s - β)) = jacobiR α s x := by
      rw [jacobiR_apply, jacobiR_apply, mul_assoc, ← Real.rpow_add (by linarith [hx.1]),
        add_sub_cancel]
    rw [Real.norm_of_nonneg (mul_nonneg hrx.le (sq_nonneg _)), Real.norm_of_nonneg hrs.le]
    calc jacobiR α β x * ‖u x‖ ^ 2
        ≤ jacobiR α β x * (C * (1 + x) ^ (s - β)) :=
          mul_le_mul_of_nonneg_left (hbd x hx) hrx.le
      _ = C * jacobiR α s x := by rw [← hmul_eq]; ring
      _ ≤ max C 0 * jacobiR α s x := mul_le_mul_of_nonneg_right (le_max_left C 0) hrs.le
      _ = jacobiR α s x * max C 0 := mul_comm _ _
  change Integrable _ (volume.restrict (openInterval ((-1 : ℝ) : EReal) (c : EReal)))
  rw [hoo]
  refine hint_dom.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [smul_eq_mul, ENNReal.toReal_ofReal (jacobiR_pos α β (hsub hx)).le]
/-- A function continuous on `(-1, 1)` with a finite limit as `x ↓ -1` satisfies
`MemL2NearLeft (-1) 1 (jacobiR α β)` whenever `-1 < β`. -/
theorem memL2NearLeft_of_tendsto_jacobiR (α : ℝ) {β : ℝ} (hβ : -1 < β) {u : ℝ → ℂ} {u₀ : ℂ}
    (hu : ContinuousOn u (Set.Ioo (-1) 1))
    (hlim : Tendsto u (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 u₀)) :
    MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β) u := by
  obtain ⟨c, hc, hbd⟩ := exists_cutoff_bound_near_neg_one hlim
  have hc_open : c ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [openInterval_coe_coe]; exact ⟨hc.1, hc.2.trans zero_lt_one⟩
  refine ⟨c, hc_open, memLp_slMeasure_Ioo_neg_one_c_of_bound (C := (‖u₀‖ + 1) ^ 2) hc hu hβ
    fun x hx ↦ ?_⟩
  rw [sub_self, Real.rpow_zero, mul_one]
  exact pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2
/-- A function `(1 + x)^{-β} g(x)` with `g` continuous on `(-1, 1)` and convergent as `x ↓ -1`
satisfies `MemL2NearLeft (-1) 1 (jacobiR α β)` whenever `β < 1`. -/
theorem memL2NearLeft_cpow_neg_one_add (α : ℝ) {β : ℝ} (hβ : β < 1) {g : ℝ → ℂ} {g₀ : ℂ}
    (hg : ContinuousOn g (Set.Ioo (-1) 1))
    (hlim : Tendsto g (nhdsWithin (-1) (Set.Ioi (-1))) (𝓝 g₀)) :
    MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t) := by
  obtain ⟨c, hc, hbd⟩ := exists_cutoff_bound_near_neg_one hlim
  have hc_open : c ∈ openInterval ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) := by
    rw [openInterval_coe_coe]; exact ⟨hc.1, hc.2.trans zero_lt_one⟩
  have hu_cont : ContinuousOn (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * g t)
      (Set.Ioo (-1) 1) := by
    have hcp : ContinuousOn (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ))) (Set.Ioo (-1) 1) := by
      refine ContinuousOn.congr (f := fun t : ℝ ↦ (((1 + t) ^ (-β) : ℝ) : ℂ))
        (Complex.continuous_ofReal.comp_continuousOn
          ((continuous_const.add continuous_id).continuousOn.rpow_const fun t
            (ht : t ∈ Set.Ioo (-1 : ℝ) 1) ↦ Or.inl (by change 1 + t ≠ 0; linarith [ht.1])))
        fun t ht ↦ ?_
      dsimp only; rw [Complex.ofReal_cpow (by linarith [ht.1]), Complex.ofReal_neg]
    exact hcp.mul hg
  refine ⟨c, hc_open, memLp_slMeasure_Ioo_neg_one_c_of_bound (C := (‖g₀‖ + 1) ^ 2) hc hu_cont
    (s := -β) (by linarith) fun x hx ↦ ?_⟩
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  rw [norm_mul, mul_pow, show ((1 + x : ℝ) : ℂ) ^ (-(β : ℂ)) = (((1 + x) ^ (-β) : ℝ) : ℂ) by
      rw [Complex.ofReal_cpow hx1.le, Complex.ofReal_neg],
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx1 _).le,
    ← Real.rpow_natCast ((1 + x) ^ (-β)) 2, ← Real.rpow_mul hx1.le,
    show -β * (2 : ℕ) = -β - β by push_cast; ring, mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbd x hx) 2)
    (Real.rpow_pos_of_pos hx1 _).le

private lemma memL2NearRight_jacobi_of_reflect {α β : ℝ} {u : ℝ → ℂ}
    (hL : MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR β α) (fun x ↦ u (-x))) :
    MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β) u := by
  obtain ⟨c, hc, hm⟩ := hL
  refine ⟨-c, by rw [openInterval_coe_coe] at hc ⊢; exact ⟨by linarith [hc.2], by linarith [hc.1]⟩,
    ?_⟩
  have hm' := hm.comp_measurePreserving
    (measurePreserving_neg_slMeasure ((-1 : ℝ) : EReal) (c : EReal) (jacobiR β α))
  rw [← EReal.coe_neg, ← EReal.coe_neg, neg_neg,
    congrArg (slMeasure _ _) (funext (jacobiR_neg β α))] at hm'
  exact hm'.ae_eq (Eventually.of_forall fun x ↦ by simp)

private lemma mem_jacobiMaxOp_domain_of_diffExpr {α β : ℝ} {u : ℝ → ℂ} (lam : ℂ)
    (hu_cont : ContDiffOn ℝ 2 u (Set.Ioo (-1) 1))
    (hode : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, jacobiDiffExpr α β u x = lam * u x)
    (hL : MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β) u)
    (hR : MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β) u) :
    ∃ hmem : MemLp u 2 (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)),
      (hmem.toLp u) ∈ (jacobiMaxOp α β).domain ∧
        ∀ hdom : (hmem.toLp u) ∈ (jacobiMaxOp α β).domain,
          jacobiMaxOp α β ⟨hmem.toLp u, hdom⟩ = lam • hmem.toLp u := by
  have hoo := openInterval_coe_coe (-1) 1
  have hmem : MemLp u 2 (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)) :=
    (memLp_slMeasure_iff_memL2NearLeft_and_memL2NearRight (jacobiHyp2_1 α β)
      (hoo ▸ hu_cont.continuousOn)).mpr ⟨hL, hR⟩
  let U : jacobiHilbert α β := hmem.toLp u
  have hsol : IsSLQuasiSol ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiP α β) (jacobiQ α β)
      (jacobiR α β) u (fun x ↦ (jacobiP α β x : ℂ) * deriv u x)
      ((lam • U : jacobiHilbert α β) : ℝ → ℂ) :=
    (isSLQuasiSol_of_jacobiDiffExpr hu_cont hode).congr_rhs (jacobiHyp2_1 α β) (by
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_smul lam U] with t ht1 ht2
      rw [ht2, Pi.smul_apply, smul_eq_mul, ht1])
  have hdom : U ∈ (jacobiMaxOp α β).domain := (mem_slMaxOp_domain_iff (jacobiHyp2_1 α β) U).mpr
    ⟨u, fun x ↦ (jacobiP α β x : ℂ) * deriv u x, lam • U, hsol, hmem.coeFn_toLp.symm⟩
  refine ⟨hmem, hdom, fun hdom' ↦ ?_⟩
  exact slMaxOp_apply_eq_of_isSLQuasiSol (jacobiHyp2_1 α β)
    (g := (⟨U, hdom'⟩ : (slMaxOp (jacobiHyp2_1 α β)).domain)) hsol hmem.coeFn_toLp.symm

private lemma continuousOn_one_sub_cpow_mul_poly (α : ℝ) (Q : ℝ[X]) :
    ContinuousOn (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * Complex.ofReal (Q.eval t))
      (Set.Ioo (-1) 1) := by
  have hcp : ContinuousOn (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ))) (Set.Ioo (-1) 1) := by
    refine ContinuousOn.congr (f := fun t : ℝ ↦ (((1 - t) ^ (-α) : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp_continuousOn
        ((continuous_const.sub continuous_id).continuousOn.rpow_const fun t
          (ht : t ∈ Set.Ioo (-1 : ℝ) 1) ↦ Or.inl (sub_pos.mpr ht.2).ne')) fun t ht ↦ ?_
    dsimp only; rw [Complex.ofReal_cpow (sub_pos.mpr ht.2).le, Complex.ofReal_neg]
  exact hcp.mul (continuous_poly_ofReal Q).continuousOn

private lemma contDiffOn_jacobiPoly_ofReal (α β : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) (Set.Ioo (-1) 1) :=
  (Complex.ofRealCLM.contDiff.comp (by
    simpa [Polynomial.aeval_def] using (jacobiPoly ℝ α β n).contDiff_aeval (𝕜 := ℝ) 2)).contDiffOn

private lemma contDiffOn_one_sub_cpow_mul_poly (α β : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) (Set.Ioo (-1) 1) :=
  (contDiffOn_one_sub_cpow (-(α : ℂ))).mul (contDiffOn_jacobiPoly_ofReal (-α) β n)

private lemma contDiffOn_one_add_cpow_mul_poly (α β : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) (Set.Ioo (-1) 1) :=
  (contDiffOn_one_add_cpow (-(β : ℂ))).mul (contDiffOn_jacobiPoly_ofReal α (-β) n)
private lemma contDiffOn_both_cpow_mul_poly (α β : ℝ) (n : ℕ) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) (Set.Ioo (-1) 1) :=
  ((contDiffOn_one_sub_cpow (-(α : ℂ))).mul (contDiffOn_one_add_cpow (-(β : ℂ)))).mul
    (contDiffOn_jacobiPoly_ofReal (-α) (-β) n)
/-- First Table 1 eigensolution `P_n^{α,β}` satisfies `MemL2NearLeft` for `-1 < β`. -/
theorem memL2NearLeft_table1_first (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) :=
  memL2NearLeft_of_tendsto_jacobiR α hβ
    (continuous_poly_ofReal (jacobiPoly ℝ α β n)).continuousOn
    (poly_tendsto_eval (jacobiPoly ℝ α β n) (-1))
/-- First Table 1 eigensolution `P_n^{α,β}` satisfies `MemL2NearRight` for `-1 < α`. -/
theorem memL2NearRight_table1_first {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) := by
  refine memL2NearRight_jacobi_of_reflect ?_
  rw [show (fun x : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval (-x))) =
      fun x : ℝ ↦ (-1 : ℂ) ^ n * Complex.ofReal ((jacobiPoly ℝ β α n).eval x) from
      funext fun x ↦ by exact_mod_cast jacobiPoly_eval_neg ℝ α β n x]
  exact memL2NearLeft_of_tendsto_jacobiR β hα
    (continuousOn_const.mul (continuous_poly_ofReal (jacobiPoly ℝ β α n)).continuousOn)
    ((poly_tendsto_eval (jacobiPoly ℝ β α n) (-1)).const_mul ((-1 : ℂ) ^ n))
/-- Second Table 1 eigensolution `(1 - x)^{-α} P_n^{-α,β}` satisfies `MemL2NearLeft` for
`-1 < β`. -/
theorem memL2NearLeft_table1_second (α : ℝ) {β : ℝ} (hβ : -1 < β) (n : ℕ) :
    MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) :=
  memL2NearLeft_of_tendsto_jacobiR α hβ
    (continuousOn_one_sub_cpow_mul_poly α (jacobiPoly ℝ (-α) β n))
    (((tendsto_one_sub_cpow_neg_one_loc (-α)).congr (fun _ ↦ by rw [Complex.ofReal_neg])).mul
      (poly_tendsto_eval (jacobiPoly ℝ (-α) β n) (-1)))
/-- Second Table 1 eigensolution `(1 - x)^{-α} P_n^{-α,β}` satisfies `MemL2NearRight` for
`α < 1`. -/
theorem memL2NearRight_table1_second {α : ℝ} (hα : α < 1) (β : ℝ) (n : ℕ) :
    MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) := by
  refine memL2NearRight_jacobi_of_reflect ?_
  rw [show (fun x : ℝ ↦ ((1 - (-x) : ℝ) : ℂ) ^ (-(α : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval (-x))) = fun x : ℝ ↦
      ((1 + x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((-1 : ℂ) ^ n *
      Complex.ofReal ((jacobiPoly ℝ β (-α) n).eval x)) from funext fun x ↦ by
    rw [show (1 - (-x) : ℝ) = 1 + x by ring]
    congr 1; exact_mod_cast jacobiPoly_eval_neg ℝ (-α) β n x]
  exact memL2NearLeft_cpow_neg_one_add β hα
    (continuousOn_const.mul (continuous_poly_ofReal (jacobiPoly ℝ β (-α) n)).continuousOn)
    ((poly_tendsto_eval (jacobiPoly ℝ β (-α) n) (-1)).const_mul ((-1 : ℂ) ^ n))

/-- Third Table 1 eigensolution `(1 + x)^{-β} P_n^{α,-β}` satisfies `MemL2NearLeft` for
`β < 1`. -/
theorem memL2NearLeft_table1_third (α : ℝ) {β : ℝ} (hβ : β < 1) (n : ℕ) :
    MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) :=
  memL2NearLeft_cpow_neg_one_add α hβ
    (continuous_poly_ofReal (jacobiPoly ℝ α (-β) n)).continuousOn
    (poly_tendsto_eval (jacobiPoly ℝ α (-β) n) (-1))

/-- Third Table 1 eigensolution `(1 + x)^{-β} P_n^{α,-β}` satisfies `MemL2NearRight` for
`-1 < α`. -/
theorem memL2NearRight_table1_third {α : ℝ} (hα : -1 < α) (β : ℝ) (n : ℕ) :
    MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) := by
  refine memL2NearRight_jacobi_of_reflect ?_
  rw [show (fun x : ℝ ↦ ((1 + (-x) : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval (-x))) = fun x : ℝ ↦ (-1 : ℂ) ^ n *
      (((1 - x : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-β) α n).eval x)) from
    funext fun x ↦ by
      rw [show (1 + (-x) : ℝ) = 1 - x by ring]
      have hp : Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval (-x)) =
          (-1 : ℂ) ^ n * Complex.ofReal ((jacobiPoly ℝ (-β) α n).eval x) := by
        exact_mod_cast jacobiPoly_eval_neg ℝ α (-β) n x
      rw [hp]; ring]
  exact memL2NearLeft_of_tendsto_jacobiR β hα
    (continuousOn_const.mul (continuousOn_one_sub_cpow_mul_poly β (jacobiPoly ℝ (-β) α n)))
    ((((tendsto_one_sub_cpow_neg_one_loc (-β)).congr (fun _ ↦ by rw [Complex.ofReal_neg])).mul
      (poly_tendsto_eval (jacobiPoly ℝ (-β) α n) (-1))).const_mul ((-1 : ℂ) ^ n))

/-- Fourth Table 1 eigensolution `(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` satisfies
`MemL2NearLeft` for `β < 1`. -/
theorem memL2NearLeft_table1_fourth (α : ℝ) {β : ℝ} (hβ : β < 1) (n : ℕ) :
    MemL2NearLeft ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) := by
  rw [show (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) = fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^
      (-(β : ℂ)) * (((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
      Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) from funext fun t ↦ by ring]
  exact memL2NearLeft_cpow_neg_one_add α hβ
    (continuousOn_one_sub_cpow_mul_poly α (jacobiPoly ℝ (-α) (-β) n))
    (((tendsto_one_sub_cpow_neg_one_loc (-α)).congr (fun _ ↦ by rw [Complex.ofReal_neg])).mul
      (poly_tendsto_eval (jacobiPoly ℝ (-α) (-β) n) (-1)))

/-- Fourth Table 1 eigensolution `(1 - x)^{-α} (1 + x)^{-β} P_n^{-α,-β}` satisfies
`MemL2NearRight` for `α < 1`. -/
theorem memL2NearRight_table1_fourth {α : ℝ} (hα : α < 1) (β : ℝ) (n : ℕ) :
    MemL2NearRight ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)
      (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) * ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) := by
  refine memL2NearRight_jacobi_of_reflect ?_
  rw [show (fun x : ℝ ↦ ((1 - (-x) : ℝ) : ℂ) ^ (-(α : ℂ)) *
      ((1 + (-x) : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-x))) =
      fun x : ℝ ↦ ((1 + x : ℝ) : ℂ) ^ (-(α : ℂ)) * ((-1 : ℂ) ^ n * (((1 - x : ℝ) : ℂ) ^
      (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-β) (-α) n).eval x))) from funext fun x ↦ by
    rw [show (1 - (-x) : ℝ) = 1 + x by ring, show (1 + (-x) : ℝ) = 1 - x by ring]
    have hp : Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval (-x)) =
        (-1 : ℂ) ^ n * Complex.ofReal ((jacobiPoly ℝ (-β) (-α) n).eval x) := by
      exact_mod_cast jacobiPoly_eval_neg ℝ (-α) (-β) n x
    rw [hp]; ring]
  exact memL2NearLeft_cpow_neg_one_add β hα
    (continuousOn_const.mul (continuousOn_one_sub_cpow_mul_poly β (jacobiPoly ℝ (-β) (-α) n)))
    ((((tendsto_one_sub_cpow_neg_one_loc (-β)).congr (fun _ ↦ by rw [Complex.ofReal_neg])).mul
      (poly_tendsto_eval (jacobiPoly ℝ (-β) (-α) n) (-1))).const_mul ((-1 : ℂ) ^ n))

/-- `jacobiMaxOp` eigensolution witness for the first Table 1 family (`-1 < α`, `-1 < β`). -/
theorem mem_jacobiMaxOp_table1_first {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (n : ℕ) :
    ∃ hmem : MemLp (fun t : ℝ ↦ Complex.ofReal ((jacobiPoly ℝ α β n).eval t)) 2
        (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)),
      (hmem.toLp _) ∈ (jacobiMaxOp α β).domain ∧
        ∀ hdom : (hmem.toLp _) ∈ (jacobiMaxOp α β).domain,
          jacobiMaxOp α β ⟨hmem.toLp _, hdom⟩ =
            (((n : ℝ) * ((n : ℝ) + 1 + α + β) : ℝ) : ℂ) • hmem.toLp _ :=
  mem_jacobiMaxOp_domain_of_diffExpr (((n : ℝ) * ((n : ℝ) + 1 + α + β) : ℝ) : ℂ)
    (contDiffOn_jacobiPoly_ofReal α β n) (fun x _ ↦ jacobiDiffExpr_table1_first α β n x)
    (memL2NearLeft_table1_first α hβ n) (memL2NearRight_table1_first hα β n)
/-- `jacobiMaxOp` eigensolution witness for the second Table 1 family (`α < 1`, `-1 < β`). -/
theorem mem_jacobiMaxOp_table1_second {α β : ℝ} (hα : α < 1) (hβ : -1 < β) (n : ℕ) :
    ∃ hmem : MemLp (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ (-α) β n).eval t)) 2
        (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)),
      (hmem.toLp _) ∈ (jacobiMaxOp α β).domain ∧
        ∀ hdom : (hmem.toLp _) ∈ (jacobiMaxOp α β).domain,
          jacobiMaxOp α β ⟨hmem.toLp _, hdom⟩ =
            (((n : ℝ) * ((n : ℝ) + 1 - α + β) - α * (1 + β) : ℝ) : ℂ) • hmem.toLp _ :=
  mem_jacobiMaxOp_domain_of_diffExpr (((n : ℝ) * ((n : ℝ) + 1 - α + β) - α * (1 + β) : ℝ) : ℂ)
    (contDiffOn_one_sub_cpow_mul_poly α β n) (fun _ hx ↦ jacobiDiffExpr_table1_second α β n hx)
    (memL2NearLeft_table1_second α hβ n) (memL2NearRight_table1_second hα β n)
/-- `jacobiMaxOp` eigensolution witness for the third Table 1 family (`-1 < α`, `β < 1`). -/
theorem mem_jacobiMaxOp_table1_third {α β : ℝ} (hα : -1 < α) (hβ : β < 1) (n : ℕ) :
    ∃ hmem : MemLp (fun t : ℝ ↦ ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) *
        Complex.ofReal ((jacobiPoly ℝ α (-β) n).eval t)) 2
        (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)),
      (hmem.toLp _) ∈ (jacobiMaxOp α β).domain ∧
        ∀ hdom : (hmem.toLp _) ∈ (jacobiMaxOp α β).domain,
          jacobiMaxOp α β ⟨hmem.toLp _, hdom⟩ =
            (((n : ℝ) * ((n : ℝ) + 1 + α - β) - β * (1 + α) : ℝ) : ℂ) • hmem.toLp _ :=
  mem_jacobiMaxOp_domain_of_diffExpr (((n : ℝ) * ((n : ℝ) + 1 + α - β) - β * (1 + α) : ℝ) : ℂ)
    (contDiffOn_one_add_cpow_mul_poly α β n) (fun _ hx ↦ jacobiDiffExpr_table1_third α β n hx)
    (memL2NearLeft_table1_third α hβ n) (memL2NearRight_table1_third hα β n)
/-- `jacobiMaxOp` eigensolution witness for the fourth Table 1 family (`α < 1`, `β < 1`). -/
theorem mem_jacobiMaxOp_table1_fourth {α β : ℝ} (hα : α < 1) (hβ : β < 1) (n : ℕ) :
    ∃ hmem : MemLp (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) ^ (-(α : ℂ)) *
        ((1 + t : ℝ) : ℂ) ^ (-(β : ℂ)) * Complex.ofReal ((jacobiPoly ℝ (-α) (-β) n).eval t)) 2
        (slMeasure ((-1 : ℝ) : EReal) ((1 : ℝ) : EReal) (jacobiR α β)),
      (hmem.toLp _) ∈ (jacobiMaxOp α β).domain ∧
        ∀ hdom : (hmem.toLp _) ∈ (jacobiMaxOp α β).domain,
          jacobiMaxOp α β ⟨hmem.toLp _, hdom⟩ =
            (((n : ℝ) * ((n : ℝ) + 1 - α - β) - (α + β) : ℝ) : ℂ) • hmem.toLp _ :=
  mem_jacobiMaxOp_domain_of_diffExpr (((n : ℝ) * ((n : ℝ) + 1 - α - β) - (α + β) : ℝ) : ℂ)
    (contDiffOn_both_cpow_mul_poly α β n) (fun _ hx ↦ jacobiDiffExpr_table1_fourth α β n hx)
    (memL2NearLeft_table1_fourth α hβ n) (memL2NearRight_table1_fourth hα β n)

end Papers.arxiv_2110_15913

end
