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

public import Papers.arxiv_2110_15913.FriedrichsBoundary

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Boundary Characterization of the Friedrichs Extension (Theorem 2.10)

This module formalizes Theorem 2.10 (`\lb{t2.15}`, `(2.26)`) of Gesztesy, Piorkowski, and Stanfill
(`arXiv:2110.15913v1`) under standard Lean axioms, together with its one-limit-circle counterpart
used in Sections 4 and 5.2:

1. **Two-limit-circle case (`slMinOp_friedrichsExtension_eq_slSepExt_zero`, `(2.26)`)**: when `τ`
   is quasi-regular on `(a, b)`, `T_min ≥ lam₀`, and `(v₁, v₂)` agrees with normalized
   principal/nonprincipal pairs near `a` and `b`, the Friedrichs extension `T_F` of `T_min` (and of
   `dotT_min`) coincides with `T_{0,0} = slSepExt h v₁ v₂ 0 0`
   (`dom(T_F) = {g ∈ dom(T_max) | g̃(a) = g̃(b) = 0}`).
2. **One-limit-circle / right-limit-point case (`slMinOp_friedrichsExtension_eq_slOneLCExt_zero`)**:
   when `τ` is limit circle at `a` and limit point at `b` with `T_min ≥ lam₀`, the Friedrichs
   extension `T_F` of `T_min` (and of `dotT_min`) coincides with `T_0 = slOneLCExt h v₁ v₂ 0`
   (`dom(T_F) = {g ∈ dom(T_max) | g̃(a) = 0}`).
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

section FriedrichsCharacterization

variable {a b : EReal} {p q r : ℝ → ℝ}

private def piconeXi (v₀ v₁ : ℝ → ℝ) (g₀ g₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  g₁ t - ((v₁ t / v₀ t : ℝ) : ℂ) * g₀ t

private lemma picone_exact_Icc (h : Hypothesis2_1 a b p q r) {lam : ℝ} {v₀ v₁ : ℝ → ℝ}
    (hv : IsRealSLHomSol a b p q r lam v₀ v₁) {g₀ g₁ : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ openInterval a b)
    (hs₂ : s₂ ∈ openInterval a b) (hle : s₁ ≤ s₂) (hv_ne : ∀ t ∈ Set.Icc s₁ s₂, v₀ t ≠ 0) :
    (∫ t in s₁..s₂, (p t)⁻¹ * ‖piconeXi v₀ v₁ g₀ g₁ t‖ ^ 2) +
        (‖g₀ s₂‖ ^ 2 * (v₁ s₂ / v₀ s₂) - ‖g₀ s₁‖ ^ 2 * (v₁ s₁ / v₀ s₁)) =
      ∫ t in s₁..s₂, ((p t)⁻¹ * ‖g₁ t‖ ^ 2 + (q t - lam * r t) * ‖g₀ t‖ ^ 2) := by
  have hsub := Icc_subset_openInterval hs₁ hs₂
  have hqr_i : IntegrableOn (fun t ↦ q t - lam * r t) (Set.Icc s₁ s₂) volume :=
    (h.integrableOn_q_Icc hs₁ hs₂).sub ((h.integrableOn_r_Icc hs₁ hs₂).const_mul lam)
  have hdg₀ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := g₀) hle (integrableOn_inv_p_mul_cont h hg.2.1 hs₁ hs₂)).mpr
      fun t ht ↦ by rw [← (hg.2.2 s₁ t hs₁ (hsub ht) ht.1).2]; abel
  have hdg₀c := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun t ↦ conj (g₀ t)) hle (integrableOn_inv_p_mul_cont h hg.conj.2.1 hs₁ hs₂)).mpr
      fun t ht ↦ by rw [← (hg.conj.2.2 s₁ t hs₁ (hsub ht) ht.1).2]; abel
  have hdv₀ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun t ↦ (v₀ t : ℂ)) hle (integrableOn_inv_p_mul_cont h hv.1.1.2.1 hs₁ hs₂)).mpr
      fun t ht ↦ by rw [← (hv.1.1.2.2 s₁ t hs₁ (hsub ht) ht.1).2]; abel
  have hdv₁ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun t ↦ (v₁ t : ℂ)) hle
    (g := fun t ↦ (q t : ℂ) * (v₀ t : ℂ) - (r t : ℂ) * ((lam : ℂ) * (v₀ t : ℂ)))
    ((integrableOn_q_mul_cont h hv.1.1.1 hs₁ hs₂).sub
      (hv.1.2.1.integrableOn_compact_subset hsub isCompact_Icc))).mpr
      fun t ht ↦ by rw [← (hv.1.2.2 s₁ t hs₁ (hsub ht) ht.1).2]; abel
  let W_fn : ℝ → ℂ := fun t ↦ (conj (g₀ t) * g₀ t) * ((v₁ t : ℂ) / (v₀ t : ℂ))
  have hN_ac : AbsolutelyContinuousOnInterval (fun t ↦ conj (g₀ t) * g₀ t) s₁ s₂ :=
    (hdg₀c.1.smul hdg₀.1).congr fun _ _ ↦ rfl
  have hQ_ac : AbsolutelyContinuousOnInterval (fun t ↦ (v₁ t : ℂ) / (v₀ t : ℂ)) s₁ s₂ :=
    hdv₁.1.div (K := ℂ) hdv₀.1 fun t ht ↦
      Complex.ofReal_ne_zero.mpr (hv_ne t (uIcc_of_le hle ▸ ht))
  have hW_ac : AbsolutelyContinuousOnInterval W_fn s₁ s₂ :=
    (hN_ac.smul hQ_ac).congr fun _ _ ↦ rfl
  let F_fn : ℝ → ℝ := fun t ↦ (p t)⁻¹ * ‖g₁ t‖ ^ 2 + (q t - lam * r t) * ‖g₀ t‖ ^ 2
  let P_fn : ℝ → ℝ := fun t ↦ F_fn t - (p t)⁻¹ * ‖piconeXi v₀ v₁ g₀ g₁ t‖ ^ 2
  have hder : ∀ᵐ t, t ∈ Set.uIoc s₁ s₂ → HasDerivAt W_fn (P_fn t : ℂ) t := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdg₀.2,
      (ae_restrict_iff' measurableSet_Icc).mp hdg₀c.2,
      (ae_restrict_iff' measurableSet_Icc).mp hdv₀.2,
      (ae_restrict_iff' measurableSet_Icc).mp hdv₁.2] with t htg₀ htg₀c htv₀ htv₁ hmem
    have ht_cc := Ioc_subset_Icc_self (uIoc_of_le hle ▸ hmem)
    have hv₀_ne_C : (v₀ t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_ne t ht_cc)
    refine (((htg₀c ht_cc).mul (htg₀ ht_cc)).mul
      ((htv₁ ht_cc).div (htv₀ ht_cc) hv₀_ne_C)).congr_deriv ?_
    have hc0 : conj (g₀ t) * g₀ t = (‖g₀ t‖ ^ 2 : ℂ) := Complex.conj_mul' (g₀ t)
    have hc1 : conj (g₁ t) * g₁ t = (‖g₁ t‖ ^ 2 : ℂ) := Complex.conj_mul' (g₁ t)
    have hcξ : (conj (g₁ t) - ((v₁ t / v₀ t : ℝ) : ℂ) * conj (g₀ t)) *
        (g₁ t - ((v₁ t / v₀ t : ℝ) : ℂ) * g₀ t) = (‖piconeXi v₀ v₁ g₀ g₁ t‖ ^ 2 : ℂ) := by
      simpa [piconeXi] using Complex.conj_mul' (piconeXi v₀ v₁ g₀ g₁ t)
    dsimp only [W_fn, P_fn, F_fn, Pi.mul_apply, Pi.div_apply]; push_cast
    rw [← hc0, ← hc1, ← hcξ]; push_cast; field_simp [hv₀_ne_C]; ring
  have hibp := hW_ac.integral_eq_sub_of_ae_hasDerivAt hder
  have hW_val : ∀ t, W_fn t = ((‖g₀ t‖ ^ 2 * (v₁ t / v₀ t) : ℝ) : ℂ) := fun t ↦ by
    dsimp [W_fn]; rw [Complex.conj_mul']; push_cast; rfl
  rw [hW_val s₂, hW_val s₁, ← Complex.ofReal_sub, intervalIntegral.integral_ofReal] at hibp
  have hibp_re := Complex.ofReal_injective hibp
  have hξ_cont : ContinuousOn (piconeXi v₀ v₁ g₀ g₁) (Set.Icc s₁ s₂) :=
    (hg.2.1.mono hsub).sub ((Complex.continuous_ofReal.comp_continuousOn
      ((hv.continuousOn.2.mono hsub).div (hv.continuousOn.1.mono hsub) hv_ne)).mul
        (hg.1.mono hsub))
  have hi_F : IntervalIntegrable F_fn volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr <|
      (integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hs₂) (f := fun t ↦ ‖g₁ t‖ ^ 2)
        ((continuous_norm.comp_continuousOn (hg.2.1.mono hsub)).pow 2)).add
        (integrableOn_mul_cont_Icc hqr_i (f := fun t ↦ ‖g₀ t‖ ^ 2)
          ((continuous_norm.comp_continuousOn (hg.1.mono hsub)).pow 2))
  have hi_ξ : IntervalIntegrable (fun t ↦ (p t)⁻¹ * ‖piconeXi v₀ v₁ g₀ g₁ t‖ ^ 2) volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr <|
      integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hs₂)
        (f := fun t ↦ ‖piconeXi v₀ v₁ g₀ g₁ t‖ ^ 2)
        ((continuous_norm.comp_continuousOn hξ_cont).pow 2)
  rw [show P_fn = fun t ↦ F_fn t - (p t)⁻¹ * ‖piconeXi v₀ v₁ g₀ g₁ t‖ ^ 2 from rfl,
    intervalIntegral.integral_sub hi_F hi_ξ] at hibp_re
  linarith

private lemma intervalIntegral_mono_sub {f : ℝ → ℝ} {x₁ x₂ α β : ℝ}
    (hx₁α : x₁ ≤ α) (hαβ : α ≤ β) (hβx₂ : β ≤ x₂) (hfi : IntegrableOn f (Set.Icc x₁ x₂) volume)
    (hf_nn : ∀ᵐ t ∂volume.restrict (Set.Icc x₁ x₂), 0 ≤ f t) :
    (∫ t in α..β, f t) ≤ ∫ t in x₁..x₂, f t := by
  rw [intervalIntegral.integral_of_le hαβ,
    intervalIntegral.integral_of_le (hx₁α.trans (hαβ.trans hβx₂))]
  exact setIntegral_mono_set (hfi.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf_nn)
    (Filter.Eventually.of_forall (Ioc_subset_Ioc hx₁α hβx₂))

private lemma quotient_norm_sq_le_on_Icc (h : Hypothesis2_1 a b p q r) {lam : ℝ}
    {v₀ v₁ : ℝ → ℝ} (hv : IsRealSLHomSol a b p q r lam v₀ v₁) {g₀ g₁ : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) {x₁ x₂ α β : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b)
    (hx₁α : x₁ ≤ α) (hαβ : α < β) (hβx₂ : β ≤ x₂)
    (hv_ne : ∀ t ∈ Set.Icc x₁ x₂, v₀ t ≠ 0) {t : ℝ} (ht : t ∈ Set.Icc x₁ x₂) :
    0 < (∫ s in α..β, r s * v₀ s ^ 2) ∧
    ‖g₀ t / (v₀ t : ℂ)‖ ^ 2 ≤
      (2 / ∫ s in α..β, r s * v₀ s ^ 2) * (∫ s in α..β, r s * ‖g₀ s‖ ^ 2) +
        2 * (∫ u in x₁..x₂, (p u)⁻¹ * (v₀ u)⁻¹ ^ 2) *
          ∫ u in x₁..x₂, (p u)⁻¹ * ‖piconeXi v₀ v₁ g₀ g₁ u‖ ^ 2 := by
  have hle : x₁ ≤ x₂ := hx₁α.trans (hαβ.le.trans hβx₂)
  have hsub := Icc_subset_openInterval hx₁ hx₂
  have hα : α ∈ openInterval a b := hsub ⟨hx₁α, hαβ.le.trans hβx₂⟩
  have hβ : β ∈ openInterval a b := hsub ⟨hx₁α.trans hαβ.le, hβx₂⟩
  have hsub_αβ := Icc_subset_openInterval hα hβ
  have hRv_pos : 0 < ∫ s in α..β, r s * v₀ s ^ 2 := by
    obtain ⟨m, hm_mem, hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hαβ.le)
      ((hv.continuousOn.1.mono hsub_αβ).pow 2)
    have hm_pos : 0 < v₀ m ^ 2 :=
      sq_pos_of_ne_zero (hv_ne m ⟨hx₁α.trans hm_mem.1, hm_mem.2.trans hβx₂⟩)
    have hri := h.integrableOn_r_Icc hα hβ
    have hle_int : (∫ s in α..β, r s * v₀ m ^ 2) ≤ ∫ s in α..β, r s * v₀ s ^ 2 := by
      refine intervalIntegral.integral_mono_ae_restrict hαβ.le
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hαβ.le).mpr hri).mul_const _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hαβ.le).mpr
          (integrableOn_mul_cont_Icc hri ((hv.continuousOn.1.mono hsub_αβ).pow 2))) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_αβ h.ae_r_pos,
        ae_restrict_mem measurableSet_Icc] with s hrs hs
      exact mul_le_mul_of_nonneg_left (hm hs) hrs.le
    rw [intervalIntegral.integral_mul_const] at hle_int
    exact (mul_pos (integral_r_pos h hα hβ hαβ) hm_pos).trans_le hle_int
  refine ⟨hRv_pos, ?_⟩
  have hpi := h.integrableOn_inv_p_Icc hx₁ hx₂
  have hξ_cont : ContinuousOn (piconeXi v₀ v₁ g₀ g₁) (Set.Icc x₁ x₂) :=
    (hg.2.1.mono hsub).sub ((Complex.continuous_ofReal.comp_continuousOn
      ((hv.continuousOn.2.mono hsub).div (hv.continuousOn.1.mono hsub) hv_ne)).mul
        (hg.1.mono hsub))
  have hvi_cont : ContinuousOn (fun u ↦ |(v₀ u)⁻¹|) (Set.Icc x₁ x₂) :=
    continuous_abs.comp_continuousOn ((hv.continuousOn.1.mono hsub).inv₀ hv_ne)
  let A := ∫ u in x₁..x₂, (p u)⁻¹ * (v₀ u)⁻¹ ^ 2
  let B := ∫ u in x₁..x₂, (p u)⁻¹ * (|(v₀ u)⁻¹| * ‖piconeXi v₀ v₁ g₀ g₁ u‖)
  let C := ∫ u in x₁..x₂, (p u)⁻¹ * ‖piconeXi v₀ v₁ g₀ g₁ u‖ ^ 2
  have hcs_sq : B ^ 2 ≤ A * C := by
    rcases hle.eq_or_lt with rfl | hlt
    · simp [B, A, C]
    · have hA_pos : 0 < A := by
        obtain ⟨M, hM_mem, hM⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hlt.le)
          ((hv.continuousOn.1.mono hsub).pow 2)
        have hM_pos : 0 < v₀ M ^ 2 := sq_pos_of_ne_zero (hv_ne M hM_mem)
        have h1 : (∫ u in x₁..x₂, (p u)⁻¹ * (v₀ M ^ 2)⁻¹) ≤ A := by
          refine intervalIntegral.integral_mono_ae_restrict hlt.le
            (((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hpi).mul_const _)
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
              (integrableOn_mul_cont_Icc hpi
                (((hv.continuousOn.1.mono hsub).inv₀ hv_ne).pow 2))) ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos,
            ae_restrict_mem measurableSet_Icc] with u hpu hu
          rw [inv_pow]
          exact mul_le_mul_of_nonneg_left
            (inv_anti₀ (sq_pos_of_ne_zero (hv_ne u hu)) (hM hu)) (inv_pos.mpr hpu).le
        rw [intervalIntegral.integral_mul_const] at h1
        exact (mul_pos (integral_inv_p_pos h hx₁ hx₂ hlt) (inv_pos.mpr hM_pos)).trans_le h1
      let τ₀ : ℝ := B / A
      have hnn : 0 ≤ ∫ u in x₁..x₂,
          (p u)⁻¹ * (‖piconeXi v₀ v₁ g₀ g₁ u‖ - τ₀ * |(v₀ u)⁻¹|) ^ 2 := by
        refine intervalIntegral.integral_nonneg_of_ae_restrict hlt.le ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos] with u hpu
        exact mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _)
      have hiC := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
        (integrableOn_mul_cont_Icc hpi (f := fun u ↦ ‖piconeXi v₀ v₁ g₀ g₁ u‖ ^ 2)
          ((continuous_norm.comp_continuousOn hξ_cont).pow 2))
      have hiB := ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
        (integrableOn_mul_cont_Icc hpi
          (f := fun u ↦ |(v₀ u)⁻¹| * ‖piconeXi v₀ v₁ g₀ g₁ u‖)
          (hvi_cont.mul (continuous_norm.comp_continuousOn hξ_cont)))).const_mul (2 * τ₀)
      have hiA := ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
        (integrableOn_mul_cont_Icc hpi (f := fun u ↦ (v₀ u)⁻¹ ^ 2)
          (((hv.continuousOn.1.mono hsub).inv₀ hv_ne).pow 2))).const_mul (τ₀ ^ 2)
      have hexp : (∫ u in x₁..x₂,
          (p u)⁻¹ * (‖piconeXi v₀ v₁ g₀ g₁ u‖ - τ₀ * |(v₀ u)⁻¹|) ^ 2) =
          C - 2 * τ₀ * B + τ₀ ^ 2 * A := by
        rw [show (fun u ↦ (p u)⁻¹ * (‖piconeXi v₀ v₁ g₀ g₁ u‖ - τ₀ * |(v₀ u)⁻¹|) ^ 2) =
          fun u ↦ ((p u)⁻¹ * ‖piconeXi v₀ v₁ g₀ g₁ u‖ ^ 2 -
            (2 * τ₀) * ((p u)⁻¹ * (|(v₀ u)⁻¹| * ‖piconeXi v₀ v₁ g₀ g₁ u‖))) +
            τ₀ ^ 2 * ((p u)⁻¹ * (v₀ u)⁻¹ ^ 2) from funext fun u ↦ by
              linear_combination τ₀ ^ 2 * (p u)⁻¹ * sq_abs (v₀ u)⁻¹,
          intervalIntegral.integral_add (hiC.sub hiB) hiA, intervalIntegral.integral_sub hiC hiB,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [hexp] at hnn
      have hcalc : (C - 2 * τ₀ * B + τ₀ ^ 2 * A) * A = A * C - B ^ 2 := by
        dsimp [τ₀]; field_simp [hA_pos.ne']; ring
      nlinarith [mul_nonneg hnn hA_pos.le, hcalc]
  have hdg₀ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := g₀) hle (integrableOn_inv_p_mul_cont h hg.2.1 hx₁ hx₂)).mpr
      fun u hu ↦ by rw [← (hg.2.2 x₁ u hx₁ (hsub hu) hu.1).2]; abel
  have hdv₀ := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun u ↦ (v₀ u : ℂ)) hle (integrableOn_inv_p_mul_cont h hv.1.1.2.1 hx₁ hx₂)).mpr
      fun u hu ↦ by rw [← (hv.1.1.2.2 x₁ u hx₁ (hsub hu) hu.1).2]; abel
  let Q : ℝ → ℂ := fun u ↦ g₀ u / (v₀ u : ℂ)
  have hdiff_le : ∀ {y z : ℝ}, y ∈ Set.Icc x₁ x₂ → z ∈ Set.Icc x₁ x₂ → y ≤ z →
      ‖Q z - Q y‖ ≤ B := by
    intro y z hy hz hyz
    have hQ_ac : AbsolutelyContinuousOnInterval Q y z :=
      (hdg₀.1.mono (uIcc_of_le hle ▸ uIcc_of_le hyz ▸ Icc_subset_Icc hy.1 hz.2)).div (K := ℂ)
        (hdv₀.1.mono (uIcc_of_le hle ▸ uIcc_of_le hyz ▸ Icc_subset_Icc hy.1 hz.2))
        fun u hu ↦ Complex.ofReal_ne_zero.mpr
          (hv_ne u (Icc_subset_Icc hy.1 hz.2 (uIcc_of_le hyz ▸ hu)))
    have hder : ∀ᵐ u, u ∈ Set.uIoc y z → HasDerivAt Q
        (((p u)⁻¹ : ℂ) * ((v₀ u)⁻¹ : ℂ) * piconeXi v₀ v₁ g₀ g₁ u) u := by
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdg₀.2,
        (ae_restrict_iff' measurableSet_Icc).mp hdv₀.2] with u h1 h2 hum
      have hu_cc := Icc_subset_Icc hy.1 hz.2 (Ioc_subset_Icc_self (uIoc_of_le hyz ▸ hum))
      have hv_ne_u : (v₀ u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_ne u hu_cc)
      refine ((h1 hu_cc).div (h2 hu_cc) hv_ne_u).congr_deriv ?_
      dsimp only [piconeXi]; simp only [Complex.ofReal_div]
      field_simp [hv_ne_u]
    rw [← hQ_ac.integral_eq_sub_of_ae_hasDerivAt hder]
    refine (intervalIntegral.norm_integral_le_integral_norm hyz).trans ?_
    have hcongr : (∫ u in y..z, ‖((p u)⁻¹ : ℂ) * ((v₀ u)⁻¹ : ℂ) * piconeXi v₀ v₁ g₀ g₁ u‖) =
        ∫ u in y..z, (p u)⁻¹ * (|(v₀ u)⁻¹| * ‖piconeXi v₀ v₁ g₀ g₁ u‖) := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (uIoc_of_le hyz ▸ Ioc_subset_Icc_self.trans ((Icc_subset_Icc hy.1 hz.2).trans hsub))
        h.ae_p_pos] with u hpu
      rw [norm_mul, norm_mul, ← Complex.ofReal_inv, Complex.norm_of_nonneg (inv_pos.mpr hpu).le,
        ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    rw [hcongr]
    exact intervalIntegral_mono_sub hy.1 hyz hz.2
      (integrableOn_mul_cont_Icc hpi (hvi_cont.mul (continuous_norm.comp_continuousOn hξ_cont)))
      ((ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos).mono fun _ hpu ↦
        mul_nonneg (inv_pos.mpr hpu).le (mul_nonneg (abs_nonneg _) (norm_nonneg _)))
  have hpt : ∀ s ∈ Set.Icc α β, ‖Q t‖ ^ 2 ≤ 2 * ‖Q s‖ ^ 2 + 2 * (A * C) := fun s hs ↦ by
    have hs_cc : s ∈ Set.Icc x₁ x₂ := ⟨hx₁α.trans hs.1, hs.2.trans hβx₂⟩
    have hd : ‖Q t - Q s‖ ≤ B := by
      rcases le_total s t with hst | hts
      · exact hdiff_le hs_cc ht hst
      · rw [norm_sub_rev]; exact hdiff_le ht hs_cc hts
    have htr : ‖Q t‖ ≤ ‖Q s‖ + B := by linarith [norm_sub_norm_le (Q t) (Q s), hd]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htr 2, sq_nonneg (‖Q s‖ - B), hcs_sq]
  have hri := h.integrableOn_r_Icc hα hβ
  have hrv_i : IntervalIntegrable (fun s ↦ r s * v₀ s ^ 2) volume α β :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ.le).mpr
      (integrableOn_mul_cont_Icc hri ((hv.continuousOn.1.mono hsub_αβ).pow 2))
  have hrg_i : IntervalIntegrable (fun s ↦ r s * ‖g₀ s‖ ^ 2) volume α β :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hαβ.le).mpr
      (integrableOn_mul_cont_Icc hri
        ((continuous_norm.comp_continuousOn (hg.1.mono hsub_αβ)).pow 2))
  have hint_le : (∫ s in α..β, (r s * v₀ s ^ 2) * ‖Q t‖ ^ 2) ≤
      ∫ s in α..β, (2 * (r s * ‖g₀ s‖ ^ 2) + (2 * (A * C)) * (r s * v₀ s ^ 2)) := by
    refine intervalIntegral.integral_mono_ae_restrict hαβ.le (hrv_i.mul_const _)
      ((hrg_i.const_mul 2).add (hrv_i.const_mul _)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_αβ h.ae_r_pos,
      ae_restrict_mem measurableSet_Icc] with s hrs hs
    have hv_ne_s := hv_ne s ⟨hx₁α.trans hs.1, hs.2.trans hβx₂⟩
    have hQs_eq : v₀ s ^ 2 * ‖Q s‖ ^ 2 = ‖g₀ s‖ ^ 2 := by
      dsimp [Q]; rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
        mul_div_cancel₀ _ (sq_pos_of_ne_zero hv_ne_s).ne']
    nlinarith [hpt s hs, mul_nonneg hrs.le (sq_nonneg (v₀ s)), hQs_eq]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add (hrg_i.const_mul 2) (hrv_i.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
  have hdiv : ((2 * ∫ s in α..β, r s * ‖g₀ s‖ ^ 2) +
      (2 * (A * C)) * ∫ s in α..β, r s * v₀ s ^ 2) / (∫ s in α..β, r s * v₀ s ^ 2) =
      (2 / ∫ s in α..β, r s * v₀ s ^ 2) * (∫ s in α..β, r s * ‖g₀ s‖ ^ 2) + 2 * A * C := by
    field_simp [hRv_pos.ne']
  rw [← hdiv, le_div_iff₀ hRv_pos]; linarith [hint_le]

private lemma inv_principal_integral_eq_ratio_sub (h : Hypothesis2_1 a b p q r) {c lam₀ : ℝ}
    {uL₀ uL₁ uHatL₀ uHatL₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₀ uL₀ uL₁ uHatL₀ uHatL₁)
    {t x : ℝ} (ht : t ∈ openInterval a b) (hx : x ∈ openInterval a b) (htx : t ≤ x) (hxc : x ≤ c) :
    (∫ u in t..x, (p u)⁻¹ * (uL₀ u)⁻¹ ^ 2) = uHatL₀ t / uL₀ t - uHatL₀ x / uL₀ x := by
  have hsub := Icc_subset_openInterval ht hx
  have hne : ∀ u ∈ Set.Icc t x, (uL₀ u : ℂ) ≠ 0 := fun u hu ↦
    Complex.ofReal_ne_zero.mpr (hpL.2.2.1 u (hsub hu) (hu.2.trans hxc)).1
  have hdu := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun u ↦ (uL₀ u : ℂ)) htx (integrableOn_inv_p_mul_cont h hpL.1.1.1.2.1 ht hx)).mpr
      fun u hu ↦ by rw [← (hpL.1.1.1.2.2 t u ht (hsub hu) hu.1).2]; abel
  have hduH := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    (x := fun u ↦ (uHatL₀ u : ℂ)) htx (integrableOn_inv_p_mul_cont h hpL.2.1.1.1.2.1 ht hx)).mpr
      fun u hu ↦ by rw [← (hpL.2.1.1.1.2.2 t u ht (hsub hu) hu.1).2]; abel
  have hQ_ac : AbsolutelyContinuousOnInterval (fun u ↦ (uHatL₀ u : ℂ) / (uL₀ u : ℂ)) t x :=
    hduH.1.div (K := ℂ) hdu.1 fun u hu ↦ hne u (uIcc_of_le htx ▸ hu)
  have hder : ∀ᵐ u, u ∈ Set.uIoc t x → HasDerivAt (fun τ ↦ (uHatL₀ τ : ℂ) / (uL₀ τ : ℂ))
      ((-((p u)⁻¹ * (uL₀ u)⁻¹ ^ 2) : ℝ) : ℂ) u := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hdu.2,
      (ae_restrict_iff' measurableSet_Icc).mp hduH.2] with u hu1 hu2 hum
    have hu_cc := Ioc_subset_Icc_self (uIoc_of_le htx ▸ hum)
    have hne_u := hne u hu_cc
    refine ((hu2 hu_cc).div (hu1 hu_cc) hne_u).congr_deriv ?_
    have hW : (uHatL₀ u : ℂ) * (uL₁ u : ℂ) - (uHatL₁ u : ℂ) * (uL₀ u : ℂ) = 1 := by
      exact_mod_cast hpL.2.2.2.1 u (hsub hu_cc)
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow,
      inv_pow]
    field_simp [hne_u]; linear_combination -(p u : ℂ)⁻¹ * hW
  have hibp := hQ_ac.integral_eq_sub_of_ae_hasDerivAt hder
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_neg,
    ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub] at hibp
  linarith [Complex.ofReal_injective hibp]

private lemma intervalIntegral_r_norm_sq_le (h : Hypothesis2_1 a b p q r)
    {α β : ℝ} (hα : α ∈ openInterval a b) (hβ : β ∈ openInterval a b) (hle : α ≤ β)
    (w : SLHilbert a b r) {w₀ : ℝ → ℂ} (hw₀ : w₀ =ᵐ[slMeasure a b r] (w : ℝ → ℂ)) :
    (∫ t in α..β, r t * ‖w₀ t‖ ^ 2) ≤ ‖w‖ ^ 2 := by
  have hm_ind : MemLp ((Set.Icc α β).indicator (w : ℝ → ℂ)) 2 (slMeasure a b r) :=
    (Lp.memLp w).indicator measurableSet_Icc.nullMeasurableSet
  have hin := inner_slHilbert_eq_integral_Icc h hα hβ hle w hm_ind
  have hae_v := (ae_slMeasure_eq h) ▸ hw₀
  have hcongr : (∫ t in α..β, (r t : ℂ) * conj ((w : ℝ → ℂ) t) * (w : ℝ → ℂ) t) =
      ∫ t in α..β, ((r t * ‖w₀ t‖ ^ 2 : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae_restrict ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (uIoc_of_le hle ▸ Ioc_subset_Icc_self.trans (Icc_subset_openInterval hα hβ)) hae_v] with t ht
    rw [← ht, mul_assoc, Complex.conj_mul']; push_cast; rfl
  rw [hcongr, intervalIntegral.integral_ofReal] at hin
  have hnorm_ind : ‖hm_ind.toLp ((Set.Icc α β).indicator (w : ℝ → ℂ))‖ ≤ ‖w‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp w).eLpNorm_lt_top.ne
      (eLpNorm_indicator_le (w : ℝ → ℂ) measurableSet_Icc.nullMeasurableSet)
  calc ∫ t in α..β, r t * ‖w₀ t‖ ^ 2
      = (⟪w, hm_ind.toLp ((Set.Icc α β).indicator (w : ℝ → ℂ))⟫_ℂ).re := by
          rw [hin, Complex.ofReal_re]
    _ ≤ ‖⟪w, hm_ind.toLp ((Set.Icc α β).indicator (w : ℝ → ℂ))⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖w‖ * ‖hm_ind.toLp ((Set.Icc α β).indicator (w : ℝ → ℂ))‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * ‖w‖ := mul_le_mul_of_nonneg_left hnorm_ind (norm_nonneg w)
    _ = ‖w‖ ^ 2 := (sq ‖w‖).symm

private lemma exists_piconeXi_integral_bound_of_premin (h : Hypothesis2_1 a b p q r)
    {c lam₁ M_q M_n : ℝ} (hc : c ∈ openInterval a b)
    {uL₀ uL₁ uHatL₀ uHatL₁ w₀ w₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₁ uL₀ uL₁ uHatL₀ uHatL₁)
    (hw : IsRealSLHomSol a b p q r lam₁ w₀ w₁)
    (hw_ne : ∀ x ∈ openInterval a b, c ≤ x → w₀ x ≠ 0)
    (φ : ℕ → (slPreminOp h).domain)
    (hMq : M_q ∈ upperBounds (Set.range fun n ↦
      RCLike.re ⟪(φ n : SLHilbert a b r), slPreminOp h (φ n)⟫_ℂ))
    (hMn : M_n ∈ upperBounds (Set.range fun n ↦ ‖(φ n : SLHilbert a b r)‖ ^ 2)) :
    ∃ K_unif : ℝ, 0 ≤ K_unif ∧ ∀ (n : ℕ) {t : ℝ}, t ∈ openInterval a b → t ≤ c →
      (∫ u in t..c, (p u)⁻¹ *
        ‖piconeXi uL₀ uL₁ (slMaxRep0 h ⟨φ n, slPreminDomain_le_slMaxDomain h (φ n).2⟩)
          (slMaxRep1 h ⟨φ n, slPreminDomain_le_slMaxDomain h (φ n).2⟩) u‖ ^ 2) ≤ K_unif := by
  obtain ⟨c₂, hc₂_cb⟩ := nonempty_openInterval hc.2
  have hc₂ : c₂ ∈ openInterval a b := ⟨hc.1.trans hc₂_cb.1, hc₂_cb.2⟩
  have hcc₂ : c < c₂ := EReal.coe_lt_coe_iff.mp hc₂_cb.1
  let K_c : ℝ := |w₁ c / w₀ c - uL₁ c / uL₀ c|
  have hpw_cc : IntegrableOn (fun u ↦ (p u)⁻¹ * (w₀ u)⁻¹ ^ 2) (Set.Icc c c₂) volume :=
    integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hc hc₂)
      (((hw.continuousOn.1.mono (Icc_subset_openInterval hc hc₂)).inv₀
        fun u hu ↦ hw_ne u (Icc_subset_openInterval hc hc₂ hu) hu.1).pow 2)
  have hpw_cont : ContinuousOn (fun t ↦ ∫ u in c..t, (p u)⁻¹ * (w₀ u)⁻¹ ^ 2) (Set.Icc c c₂) :=
    uIcc_of_le hcc₂.le ▸ (((intervalIntegrable_iff_integrableOn_Icc_of_le hcc₂.le).mpr
      hpw_cc).absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_of_le hcc₂.le]; exact left_mem_Icc.mpr hcc₂.le)).continuousOn
  have hc₁_ex : ∃ c₁ ∈ Set.Ioc c c₂,
      (K_c * w₀ c ^ 2) * (2 * ∫ u in c..c₁, (p u)⁻¹ * (w₀ u)⁻¹ ^ 2) ≤ 1 / 2 := by
    have hev := ((hpw_cont c (left_mem_Icc.mpr hcc₂.le)).const_mul
      (2 * (K_c * w₀ c ^ 2))).eventually (Iio_mem_nhds
        (by simp : (2 * (K_c * w₀ c ^ 2)) * ∫ u in c..c, (p u)⁻¹ * (w₀ u)⁻¹ ^ 2 < 1 / 2))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let c₁ : ℝ := c + min (δ / 2) ((c₂ - c) / 2)
    have hc₁_gt : c < c₁ := by
      dsimp [c₁]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hcc₂))]
    have hc₁_le : c₁ ≤ c₂ := by dsimp [c₁]; linarith [min_le_right (δ / 2) ((c₂ - c) / 2)]
    refine ⟨c₁, ⟨hc₁_gt, hc₁_le⟩, ?_⟩
    have hlt := hball (y := c₁) (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hc₁_gt)]
      dsimp [c₁]; linarith [min_le_left (δ / 2) ((c₂ - c) / 2)]) ⟨hc₁_gt.le, hc₁_le⟩
    linarith
  obtain ⟨c₁, ⟨hcc₁, hc₁c₂⟩, hc₁_bd⟩ := hc₁_ex
  have hc₁ : c₁ ∈ openInterval a b := Icc_subset_openInterval hc hc₂ ⟨hcc₁.le, hc₁c₂⟩
  have hRw_pos : 0 < ∫ s in c..c₁, r s * w₀ s ^ 2 := by
    obtain ⟨hpos, _⟩ := quotient_norm_sq_le_on_Icc h hw (IsQuasiDiffPair.zero a b p)
      hc hc₁ le_rfl hcc₁ le_rfl (fun u hu ↦ hw_ne u (Icc_subset_openInterval hc hc₁ hu) hu.1)
      (left_mem_Icc.mpr hcc₁.le)
    exact hpos
  let C_R : ℝ := (K_c * w₀ c ^ 2) * (2 / ∫ s in c..c₁, r s * w₀ s ^ 2)
  have hCR_nn : 0 ≤ C_R :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (div_nonneg zero_le_two hRw_pos.le)
  let K_unif : ℝ := max (M_q + |C_R - lam₁| * max M_n 1) 1
  refine ⟨K_unif, le_trans zero_le_one (le_max_right _ _), fun n {t} ht htc ↦ ?_⟩
  let Gn : (slMaxOp h).domain := ⟨φ n, slPreminDomain_le_slMaxDomain h (φ n).2⟩
  let g₀ := slMaxRep0 h Gn; let g₁ := slMaxRep1 h Gn
  have hqdG := (isSLQuasiSol_slMaxRep h Gn).1
  let ⟨_, cG, dG, hcG, hdG, _, hsupp⟩ := (φ n).2
  have hmL : (min cG t : ℝ) ∈ openInterval a b := by
    rcases min_cases cG t with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hmR : (max dG c₁ : ℝ) ∈ openInterval a b := by
    rcases max_cases dG c₁ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  obtain ⟨s₁, hs₁_m⟩ := nonempty_openInterval hmL.1
  obtain ⟨s₂, hs₂_m⟩ := nonempty_openInterval hmR.2
  have hs₁ : s₁ ∈ openInterval a b := ⟨hs₁_m.1, hs₁_m.2.trans hmL.2⟩
  have hs₂ : s₂ ∈ openInterval a b := ⟨hmR.1.trans hs₂_m.1, hs₂_m.2⟩
  have hs₁t : s₁ < t := (EReal.coe_lt_coe_iff.mp hs₁_m.2).trans_le (min_le_right cG t)
  have hs₁c : s₁ < c := hs₁t.trans_le htc
  have hc₁s₂ : c₁ < s₂ := (le_max_right dG c₁).trans_lt (EReal.coe_lt_coe_iff.mp hs₂_m.1)
  have hcs₂ : c < s₂ := hcc₁.trans hc₁s₂
  have hs₁s₂ : s₁ < s₂ := hs₁c.trans hcs₂
  have hout : ∀ u ∈ openInterval a b, u ∉ openInterval s₁ s₂ → g₀ u = 0 :=
    fun u hu hnot ↦ hsupp u hu fun hm ↦ hnot
      ⟨EReal.coe_lt_coe_iff.mpr (((EReal.coe_lt_coe_iff.mp hs₁_m.2).trans_le
          (min_le_left cG t)).trans_le hm.1),
        EReal.coe_lt_coe_iff.mpr (hm.2.trans_lt ((le_max_left dG c₁).trans_lt
          (EReal.coe_lt_coe_iff.mp hs₂_m.1)))⟩
  have hg_s₁ : slMaxRep0 h Gn s₁ = 0 :=
    hout s₁ hs₁ fun hm ↦ lt_irrefl s₁ (EReal.coe_lt_coe_iff.mp hm.1)
  have hg_s₂ : slMaxRep0 h Gn s₂ = 0 :=
    hout s₂ hs₂ fun hm ↦ lt_irrefl s₂ (EReal.coe_lt_coe_iff.mp hm.2)
  obtain ⟨hqG, hnG⟩ := premin_re_inner_and_norm_sq h hs₁ hs₂ hs₁s₂.le (φ n) hout
  have hpL_eq := picone_exact_Icc h hpL.1 hqdG hs₁ hc hs₁c.le
    fun u hu ↦ (hpL.2.2.1 u (Icc_subset_openInterval hs₁ hc hu) hu.2).1
  have hpR_eq := picone_exact_Icc h hw hqdG hc hs₂ hcs₂.le
    fun u hu ↦ hw_ne u (Icc_subset_openInterval hc hs₂ hu) hu.1
  rw [hg_s₁, norm_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at hpL_eq
  rw [hg_s₂, norm_zero, zero_pow two_ne_zero, zero_mul, zero_sub] at hpR_eq
  have hsub_tot := Icc_subset_openInterval hs₁ hs₂
  have hp_cc := integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hs₂)
    (f := fun u ↦ ‖g₁ u‖ ^ 2)
    ((continuous_norm.comp_continuousOn (hqdG.2.1.mono hsub_tot)).pow 2)
  have hq_cc := integrableOn_mul_cont_Icc (h.integrableOn_q_Icc hs₁ hs₂)
    (f := fun u ↦ ‖g₀ u‖ ^ 2)
    ((continuous_norm.comp_continuousOn (hqdG.1.mono hsub_tot)).pow 2)
  have hr_cc := integrableOn_mul_cont_Icc (h.integrableOn_r_Icc hs₁ hs₂)
    (f := fun u ↦ ‖g₀ u‖ ^ 2)
    ((continuous_norm.comp_continuousOn (hqdG.1.mono hsub_tot)).pow 2)
  let F_fn : ℝ → ℝ := fun u ↦ (p u)⁻¹ * ‖g₁ u‖ ^ 2 + (q u - lam₁ * r u) * ‖g₀ u‖ ^ 2
  have hF_cc : IntegrableOn F_fn (Set.Icc s₁ s₂) volume :=
    (hp_cc.add (hq_cc.sub (hr_cc.const_mul lam₁))).congr_fun
      (fun u _ ↦ by dsimp only [F_fn, Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Icc
  have hF_add := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₁c.le).mpr
      (hF_cc.mono_set (Icc_subset_Icc le_rfl hcs₂.le)))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hcs₂.le).mpr
      (hF_cc.mono_set (Icc_subset_Icc hs₁c.le le_rfl)))
  have hF_qform : ∫ u in s₁..s₂, F_fn u =
      (⟪(φ n : SLHilbert a b r), slPreminOp h (φ n)⟫_ℂ).re -
        lam₁ * ‖(φ n : SLHilbert a b r)‖ ^ 2 := by
    have h1 : F_fn = fun u ↦
        ((p u)⁻¹ * ‖g₁ u‖ ^ 2 + q u * ‖g₀ u‖ ^ 2) - lam₁ * (r u * ‖g₀ u‖ ^ 2) :=
      funext fun u ↦ by dsimp only [F_fn]; ring
    have hpq_i := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₁s₂.le).mpr hp_cc).add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₁s₂.le).mpr hq_cc)
    have hr_i := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₁s₂.le).mpr hr_cc).const_mul
      lam₁
    rw [h1, intervalIntegral.integral_sub hpq_i hr_i, intervalIntegral.integral_const_mul,
      hqG, hnG]
  obtain ⟨_, hqw_bd⟩ := quotient_norm_sq_le_on_Icc h hw hqdG hc hc₁ le_rfl hcc₁ le_rfl
    (fun u hu ↦ hw_ne u (Icc_subset_openInterval hc hc₁ hu) hu.1) (left_mem_Icc.mpr hcc₁.le)
  have hwc_ne : w₀ c ≠ 0 := hw_ne c hc le_rfl
  have hgc_eq : w₀ c ^ 2 * ‖g₀ c / (w₀ c : ℂ)‖ ^ 2 = ‖g₀ c‖ ^ 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
      mul_div_cancel₀ _ (sq_pos_of_ne_zero hwc_ne).ne']
  have hr_sub : (∫ s in c..c₁, r s * ‖g₀ s‖ ^ 2) ≤ ‖(φ n : SLHilbert a b r)‖ ^ 2 := by
    rw [hnG]
    exact intervalIntegral_mono_sub hs₁c.le hcc₁.le hc₁s₂.le hr_cc
      ((ae_restrict_of_ae_restrict_of_subset hsub_tot h.ae_r_pos).mono fun _ hru ↦
        mul_nonneg hru.le (sq_nonneg _))
  have hξw_cont : ContinuousOn (piconeXi w₀ w₁ g₀ g₁) (Set.Icc c s₂) :=
    (hqdG.2.1.mono (Icc_subset_openInterval hc hs₂)).sub
      ((Complex.continuous_ofReal.comp_continuousOn
        ((hw.continuousOn.2.mono (Icc_subset_openInterval hc hs₂)).div
          (hw.continuousOn.1.mono (Icc_subset_openInterval hc hs₂))
          fun u hu ↦ hw_ne u (Icc_subset_openInterval hc hs₂ hu) hu.1)).mul
        (hqdG.1.mono (Icc_subset_openInterval hc hs₂)))
  have hξw_sub : (∫ u in c..c₁, (p u)⁻¹ * ‖piconeXi w₀ w₁ g₀ g₁ u‖ ^ 2) ≤
      ∫ u in c..s₂, (p u)⁻¹ * ‖piconeXi w₀ w₁ g₀ g₁ u‖ ^ 2 :=
    intervalIntegral_mono_sub le_rfl hcc₁.le hc₁s₂.le
      (integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hc hs₂)
        ((continuous_norm.comp_continuousOn hξw_cont).pow 2))
      ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hc hs₂) h.ae_p_pos).mono
        fun _ hpu ↦ mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _))
  have hξw_nn : 0 ≤ ∫ u in c..s₂, (p u)⁻¹ * ‖piconeXi w₀ w₁ g₀ g₁ u‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_ae_restrict hcs₂.le
      ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hc hs₂) h.ae_p_pos).mono
        fun _ hpu ↦ mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _))
  have hξw_c₁_nn : 0 ≤ ∫ u in c..c₁, (p u)⁻¹ * ‖piconeXi w₀ w₁ g₀ g₁ u‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_ae_restrict hcc₁.le
      ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hc hc₁) h.ae_p_pos).mono
        fun _ hpu ↦ mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _))
  have hKc_bd : K_c * ‖g₀ c‖ ^ 2 ≤ C_R * ‖(φ n : SLHilbert a b r)‖ ^ 2 +
      (1 / 2) * ∫ u in c..s₂, (p u)⁻¹ * ‖piconeXi w₀ w₁ g₀ g₁ u‖ ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hqw_bd
      (show 0 ≤ K_c * w₀ c ^ 2 from mul_nonneg (abs_nonneg _) (sq_nonneg (w₀ c)))
    rw [mul_assoc, hgc_eq] at hm1
    dsimp only [C_R] at hr_sub ⊢
    nlinarith [hm1, mul_le_mul_of_nonneg_left hr_sub hCR_nn,
      mul_le_mul hc₁_bd hξw_sub hξw_c₁_nn (by norm_num : (0 : ℝ) ≤ 1 / 2), hξw_nn]
  have hξL_cont : ContinuousOn (piconeXi uL₀ uL₁ g₀ g₁) (Set.Icc s₁ c) :=
    (hqdG.2.1.mono (Icc_subset_openInterval hs₁ hc)).sub
      ((Complex.continuous_ofReal.comp_continuousOn
        ((hpL.1.continuousOn.2.mono (Icc_subset_openInterval hs₁ hc)).div
          (hpL.1.continuousOn.1.mono (Icc_subset_openInterval hs₁ hc))
          fun u hu ↦ (hpL.2.2.1 u (Icc_subset_openInterval hs₁ hc hu) hu.2).1)).mul
        (hqdG.1.mono (Icc_subset_openInterval hs₁ hc)))
  have hξL_sub : (∫ u in t..c, (p u)⁻¹ * ‖piconeXi uL₀ uL₁ g₀ g₁ u‖ ^ 2) ≤
      ∫ u in s₁..c, (p u)⁻¹ * ‖piconeXi uL₀ uL₁ g₀ g₁ u‖ ^ 2 :=
    intervalIntegral_mono_sub hs₁t.le htc le_rfl
      (integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hc)
        ((continuous_norm.comp_continuousOn hξL_cont).pow 2))
      ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval hs₁ hc) h.ae_p_pos).mono
        fun _ hpu ↦ mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _))
  have hjump_le : (w₁ c / w₀ c - uL₁ c / uL₀ c) * ‖g₀ c‖ ^ 2 ≤ K_c * ‖g₀ c‖ ^ 2 := by
    dsimp only [K_c]; nlinarith [le_abs_self (w₁ c / w₀ c - uL₁ c / uL₀ c), sq_nonneg ‖g₀ c‖]
  have hq_le : (⟪(φ n : SLHilbert a b r), slPreminOp h (φ n)⟫_ℂ).re ≤ M_q := by
    simpa [RCLike.re_to_complex] using hMq ⟨n, rfl⟩
  have hn_le : ‖(φ n : SLHilbert a b r)‖ ^ 2 ≤ max M_n 1 :=
    (hMn ⟨n, rfl⟩).trans (le_max_left _ _)
  have hcr_le : (C_R - lam₁) * ‖(φ n : SLHilbert a b r)‖ ^ 2 ≤ |C_R - lam₁| * max M_n 1 := by
    calc (C_R - lam₁) * ‖(φ n : SLHilbert a b r)‖ ^ 2
        ≤ |C_R - lam₁| * ‖(φ n : SLHilbert a b r)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      _ ≤ |C_R - lam₁| * max M_n 1 := mul_le_mul_of_nonneg_left hn_le (abs_nonneg _)
  have htot : (∫ u in s₁..c, (p u)⁻¹ * ‖piconeXi uL₀ uL₁ g₀ g₁ u‖ ^ 2) ≤
      M_q + |C_R - lam₁| * max M_n 1 := by
    linarith [hpL_eq, hpR_eq, hF_add, hF_qform, hjump_le, hKc_bd, hξw_nn, hq_le, hcr_le]
  exact hξL_sub.trans (htot.trans (le_max_left _ _))

private lemma bcVal1Left_eq_zero_of_nonvanishing_right (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) {c lam₁ : ℝ} (hc : c ∈ openInterval a b)
    {uL₀ uL₁ uHatL₀ uHatL₁ w₀ w₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₁ uL₀ uL₁ uHatL₀ uHatL₁)
    (hw : IsRealSLHomSol a b p q r lam₁ w₀ w₁)
    (hw_ne : ∀ x ∈ openInterval a b, c ≤ x → w₀ x ≠ 0)
    {v₁ v₂ : (slMaxOp h).domain}
    (hvL : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ))
    (y : (slMaxOp h).domain) (φ : ℕ → (slPreminOp h).domain)
    (hφ_lim : Tendsto (fun n ↦ (φ n : SLHilbert a b r)) atTop (𝓝 (y : SLHilbert a b r)))
    (hφ_qform : BddAbove (Set.range fun n ↦
      RCLike.re ⟪(φ n : SLHilbert a b r), slPreminOp h (φ n)⟫_ℂ)) :
    bcVal1Left h v₂ y = 0 := by
  obtain ⟨M_q, hMq⟩ := hφ_qform
  obtain ⟨M_n, hMn⟩ := ((hφ_lim.norm).pow 2).bddAbove_range
  obtain ⟨K_unif, hKunif_nn, hxi_unif⟩ :=
    exists_piconeXi_integral_bound_of_premin h hc hpL hw hw_ne φ hMq hMn
  obtain ⟨c₀, hc₀_ac⟩ := nonempty_openInterval hc.1
  have hc₀ : c₀ ∈ openInterval a b := ⟨hc₀_ac.1, hc₀_ac.2.trans hc.2⟩
  have hc₀c : c₀ < c := EReal.coe_lt_coe_iff.mp hc₀_ac.2
  have hRu_pos : 0 < ∫ s in c₀..c, r s * uL₀ s ^ 2 := by
    obtain ⟨hpos, _⟩ := quotient_norm_sq_le_on_Icc h hpL.1 (IsQuasiDiffPair.zero a b p)
      hc₀ hc le_rfl hc₀c le_rfl (fun u hu ↦ (hpL.2.2.1 u (Icc_subset_openInterval hc₀ hc hu)
        hu.2).1) (left_mem_Icc.mpr hc₀c.le)
    exact hpos
  let C₁ : ℝ := (2 / ∫ s in c₀..c, r s * uL₀ s ^ 2) * max M_n 1 +
    2 * K_unif * |uHatL₀ c / uL₀ c|
  have hy_pt_bd : ∀ t ∈ openInterval a c₀,
      ‖slMaxRep0 h y t‖ ^ 2 ≤ uL₀ t ^ 2 * (C₁ + 2 * K_unif * |uHatL₀ t / uL₀ t|) := by
    intro t₀ ht₀
    let y₀ := slMaxRep0 h y
    let Ψ : ℝ → ℝ := fun t ↦ uL₀ t ^ 2 * (C₁ + 2 * K_unif * |uHatL₀ t / uL₀ t|)
    by_contra hlt_neg
    push Not at hlt_neg
    let δ₀ : ℝ := (‖y₀ t₀‖ ^ 2 - Ψ t₀) / 2
    have hδ₀ : 0 < δ₀ := half_pos (sub_pos.mpr hlt_neg)
    have ht₀_ab : t₀ ∈ openInterval a b := ⟨ht₀.1, (ht₀.2.trans hc₀_ac.2).trans hc.2⟩
    have hcont_diff : ContinuousOn (fun t ↦ ‖y₀ t‖ ^ 2 - Ψ t) (openInterval a c₀) := by
      have hsub_ac₀ : openInterval a (c₀ : EReal) ⊆ openInterval a b :=
        fun _ hu ↦ ⟨hu.1, (hu.2.trans hc₀_ac.2).trans hc.2⟩
      refine (((continuous_norm.comp_continuousOn
        ((isSLQuasiSol_slMaxRep h y).1.1.mono hsub_ac₀)).pow 2).sub ?_)
      refine ((hpL.1.continuousOn.1.mono hsub_ac₀).pow 2).mul (continuousOn_const.add
        (continuousOn_const.mul (continuous_abs.comp_continuousOn
          ((hpL.2.1.continuousOn.1.mono hsub_ac₀).div (hpL.1.continuousOn.1.mono hsub_ac₀)
            fun u hu ↦ (hpL.2.2.1 u (hsub_ac₀ hu)
              ((EReal.coe_lt_coe_iff.mp hu.2).le.trans hc₀c.le)).1))))
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp <|
      (hcont_diff.continuousAt ((isOpen_openInterval a c₀).mem_nhds ht₀)).preimage_mem_nhds
        (Ioi_mem_nhds (show δ₀ < ‖y₀ t₀‖ ^ 2 - Ψ t₀ by dsimp [δ₀]; linarith))
    obtain ⟨ε₁, hε₁, hball_ac₀⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a c₀) t₀ ht₀
    let x₁ : ℝ := t₀ + min (ε / 2) (ε₁ / 2)
    have htx₁ : t₀ < x₁ := by dsimp [x₁]; linarith [lt_min (half_pos hε) (half_pos hε₁)]
    have hx₁_ac₀ : x₁ ∈ openInterval a c₀ := hball_ac₀ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr htx₁)]
      dsimp [x₁]; linarith [min_le_right (ε / 2) (ε₁ / 2)])
    have hx₁_ab : x₁ ∈ openInterval a b := ⟨hx₁_ac₀.1, (hx₁_ac₀.2.trans hc₀_ac.2).trans hc.2⟩
    have hsub_tx₁ : Set.Icc t₀ x₁ ⊆ openInterval a b := Icc_subset_openInterval ht₀_ab hx₁_ab
    have hΨ_cont_cc : ContinuousOn Ψ (Set.Icc t₀ x₁) := by
      refine ((hpL.1.continuousOn.1.mono hsub_tx₁).pow 2).mul (continuousOn_const.add
        (continuousOn_const.mul (continuous_abs.comp_continuousOn
          ((hpL.2.1.continuousOn.1.mono hsub_tx₁).div (hpL.1.continuousOn.1.mono hsub_tx₁)
            fun u hu ↦ (hpL.2.2.1 u (hsub_tx₁ hu) (hu.2.trans
              ((EReal.coe_lt_coe_iff.mp hx₁_ac₀.2).le.trans hc₀c.le))).1))))
    have h_int_n : ∀ n, (∫ t in t₀..x₁,
        r t * ‖slMaxRep0 h ⟨φ n, slPreminDomain_le_slMaxDomain h (φ n).2⟩ t‖ ^ 2) ≤
        ∫ t in t₀..x₁, r t * Ψ t := fun n ↦ by
      let Gn : (slMaxOp h).domain := ⟨φ n, slPreminDomain_le_slMaxDomain h (φ n).2⟩
      refine intervalIntegral.integral_mono_ae_restrict htx₁.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le htx₁.le).mpr
          (integrableOn_mul_cont_Icc (h.integrableOn_r_Icc ht₀_ab hx₁_ab)
            ((continuous_norm.comp_continuousOn
              ((isSLQuasiSol_slMaxRep h Gn).1.1.mono hsub_tx₁)).pow 2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le htx₁.le).mpr
          (integrableOn_mul_cont_Icc (h.integrableOn_r_Icc ht₀_ab hx₁_ab) hΨ_cont_cc)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_tx₁ h.ae_r_pos,
        ae_restrict_mem measurableSet_Icc] with t hrt ht_cc
      have ht_ab : t ∈ openInterval a b := hsub_tx₁ ht_cc
      have htc₀ : t ≤ c₀ := ht_cc.2.trans (EReal.coe_lt_coe_iff.mp hx₁_ac₀.2).le
      have htc : t ≤ c := htc₀.trans hc₀c.le
      obtain ⟨_, hqt⟩ := quotient_norm_sq_le_on_Icc h hpL.1 (isSLQuasiSol_slMaxRep h Gn).1
        ht_ab hc htc₀ hc₀c le_rfl
        (fun u hu ↦ (hpL.2.2.1 u (Icc_subset_openInterval ht_ab hc hu) hu.2).1)
        (left_mem_Icc.mpr htc)
      have hinv_eq := inv_principal_integral_eq_ratio_sub h hpL ht_ab hc htc le_rfl
      have hinv_le : ∫ u in t..c, (p u)⁻¹ * (uL₀ u)⁻¹ ^ 2 ≤
          |uHatL₀ t / uL₀ t| + |uHatL₀ c / uL₀ c| := by
        rw [hinv_eq]
        linarith [le_abs_self (uHatL₀ t / uL₀ t), neg_abs_le (uHatL₀ c / uL₀ c)]
      have hxi_le := hxi_unif n ht_ab htc
      have hr_le : (∫ s in c₀..c, r s * ‖slMaxRep0 h Gn s‖ ^ 2) ≤ max M_n 1 :=
        (intervalIntegral_r_norm_sq_le h hc₀ hc hc₀c.le (φ n)
          (slMaxRep0_ae_eq h Gn)).trans ((hMn ⟨n, rfl⟩).trans (le_max_left _ _))
      have hQ_le : ‖slMaxRep0 h Gn t / (uL₀ t : ℂ)‖ ^ 2 ≤
          C₁ + 2 * K_unif * |uHatL₀ t / uL₀ t| := by
        dsimp only [C₁]
        nlinarith [hqt, mul_le_mul_of_nonneg_left hr_le (div_nonneg zero_le_two hRu_pos.le),
          mul_le_mul hinv_le hxi_le (intervalIntegral.integral_nonneg_of_ae_restrict htc
            ((ae_restrict_of_ae_restrict_of_subset (Icc_subset_openInterval ht_ab hc)
              h.ae_p_pos).mono fun _ hpu ↦ mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _)))
            (add_nonneg (abs_nonneg _) (abs_nonneg _)), hKunif_nn]
      have huL_ne := (hpL.2.2.1 t ht_ab htc).1
      have hgt_eq : uL₀ t ^ 2 * ‖slMaxRep0 h Gn t / (uL₀ t : ℂ)‖ ^ 2 = ‖slMaxRep0 h Gn t‖ ^ 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
          mul_div_cancel₀ _ (sq_pos_of_ne_zero huL_ne).ne']
      have hm := mul_le_mul_of_nonneg_left hQ_le (sq_nonneg (uL₀ t))
      rw [hgt_eq] at hm
      exact mul_le_mul_of_nonneg_left hm hrt.le
    have hy_int_tend : Tendsto (fun n ↦ ∫ t in t₀..x₁,
        r t * ‖slMaxRep0 h ⟨φ n, slPreminDomain_le_slMaxDomain h (φ n).2⟩ t‖ ^ 2)
        atTop (𝓝 (∫ t in t₀..x₁, r t * ‖y₀ t‖ ^ 2)) := by
      let ind : SLHilbert a b r → SLHilbert a b r := fun w ↦
        ((Lp.memLp w).indicator measurableSet_Icc.nullMeasurableSet).toLp
          ((Set.Icc t₀ x₁).indicator (w : ℝ → ℂ))
      have hind_eq : ∀ g : (slMaxOp h).domain,
          (∫ t in t₀..x₁, r t * ‖slMaxRep0 h g t‖ ^ 2) = ‖ind g‖ ^ 2 := fun g ↦ by
        have hm_g : MemLp ((Set.Icc t₀ x₁).indicator (g : ℝ → ℂ)) 2 (slMeasure a b r) :=
          (Lp.memLp (g : SLHilbert a b r)).indicator measurableSet_Icc.nullMeasurableSet
        have hin := inner_slHilbert_eq_integral_Icc h ht₀_ab hx₁_ab htx₁.le (ind g) hm_g
        have hae_i := (ae_slMeasure_eq h) ▸ hm_g.coeFn_toLp
        have hae_g := (ae_slMeasure_eq h) ▸ slMaxRep0_ae_eq h g
        have hcg : (∫ t in t₀..x₁, (r t : ℂ) * conj ((ind g : ℝ → ℂ) t) * (g : ℝ → ℂ) t) =
            ∫ t in t₀..x₁, ((r t * ‖slMaxRep0 h g t‖ ^ 2 : ℝ) : ℂ) := by
          refine intervalIntegral.integral_congr_ae_restrict ?_
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (uIoc_of_le htx₁.le ▸ Ioc_subset_Icc_self.trans hsub_tx₁) hae_i,
            ae_restrict_of_ae_restrict_of_subset
              (uIoc_of_le htx₁.le ▸ Ioc_subset_Icc_self.trans hsub_tx₁) hae_g,
            ae_restrict_mem measurableSet_uIoc] with t hi hg_t hmem
          have ht_cc : t ∈ Set.Icc t₀ x₁ := Ioc_subset_Icc_self (uIoc_of_le htx₁.le ▸ hmem)
          rw [hi, Set.indicator_of_mem ht_cc, ← hg_t, mul_assoc, Complex.conj_mul']; push_cast; rfl
        rw [hcg, intervalIntegral.integral_ofReal] at hin
        have hre := congrArg Complex.re hin
        rw [Complex.ofReal_re, ← RCLike.re_to_complex,
          ← InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)] at hre
        exact hre.symm
      have hind_lip : ∀ w₁ w₂ : SLHilbert a b r, ‖ind w₁ - ind w₂‖ ≤ ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
        have hdiff_ae : ((ind w₁ - ind w₂ : SLHilbert a b r) : ℝ → ℂ) =ᵐ[slMeasure a b r]
            (Set.Icc t₀ x₁).indicator ((w₁ - w₂ : SLHilbert a b r) : ℝ → ℂ) := by
          filter_upwards [Lp.coeFn_sub (ind w₁) (ind w₂),
            ((Lp.memLp w₁).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp,
            ((Lp.memLp w₂).indicator measurableSet_Icc.nullMeasurableSet).coeFn_toLp,
            Lp.coeFn_sub w₁ w₂] with t h1 h2 h3 h4
          rw [h1, Pi.sub_apply, h2, h3]
          by_cases htm : t ∈ Set.Icc t₀ x₁
          · rw [Set.indicator_of_mem htm, Set.indicator_of_mem htm, Set.indicator_of_mem htm,
              h4, Pi.sub_apply]
          · simp [htm]
        rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hdiff_ae]
        exact ENNReal.toReal_mono (Lp.memLp (w₁ - w₂)).eLpNorm_lt_top.ne
          (eLpNorm_indicator_le _ measurableSet_Icc.nullMeasurableSet)
      have hind_tend : Tendsto (fun n ↦ ind (φ n)) atTop (𝓝 (ind y)) := by
        rw [Metric.tendsto_nhds]; intro ε' hε'
        filter_upwards [(Metric.tendsto_nhds.mp hφ_lim) ε' hε'] with n hn
        rw [dist_eq_norm] at hn ⊢
        exact (hind_lip (φ n) y).trans_lt hn
      have h1 : Tendsto (fun n ↦ ‖ind (φ n)‖ ^ 2) atTop (𝓝 (‖ind y‖ ^ 2)) :=
        (hind_tend.norm).pow 2
      rw [← hind_eq y] at h1
      exact h1.congr fun n ↦ (hind_eq ⟨φ n, slPreminDomain_le_slMaxDomain h (φ n).2⟩).symm
    have hy_int_le : (∫ t in t₀..x₁, r t * ‖y₀ t‖ ^ 2) ≤ ∫ t in t₀..x₁, r t * Ψ t :=
      le_of_tendsto hy_int_tend (Eventually.of_forall h_int_n)
    have hy_int_gt : (∫ t in t₀..x₁, r t * Ψ t) + δ₀ * (∫ t in t₀..x₁, r t) ≤
        ∫ t in t₀..x₁, r t * ‖y₀ t‖ ^ 2 := by
      have hiΨ := (intervalIntegrable_iff_integrableOn_Icc_of_le htx₁.le).mpr
        (integrableOn_mul_cont_Icc (h.integrableOn_r_Icc ht₀_ab hx₁_ab) hΨ_cont_cc)
      have hir := ((intervalIntegrable_iff_integrableOn_Icc_of_le htx₁.le).mpr
        (h.integrableOn_r_Icc ht₀_ab hx₁_ab)).const_mul δ₀
      have hiy := (intervalIntegrable_iff_integrableOn_Icc_of_le htx₁.le).mpr
        (integrableOn_mul_cont_Icc (h.integrableOn_r_Icc ht₀_ab hx₁_ab)
          ((continuous_norm.comp_continuousOn
            ((isSLQuasiSol_slMaxRep h y).1.1.mono hsub_tx₁)).pow 2))
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiΨ hir]
      refine intervalIntegral.integral_mono_ae_restrict htx₁.le (hiΨ.add hir) hiy ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_tx₁ h.ae_r_pos,
        ae_restrict_mem measurableSet_Icc] with t hrt ht_cc
      have hbt : t ∈ Metric.ball t₀ ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht_cc.1)]
        calc t - t₀ ≤ x₁ - t₀ := sub_le_sub_right ht_cc.2 t₀
          _ = min (ε / 2) (ε₁ / 2) := by dsimp [x₁]; ring
          _ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
      have hgt : δ₀ < ‖y₀ t‖ ^ 2 - Ψ t := hball hbt
      nlinarith [hrt.le]
    linarith [hy_int_le, hy_int_gt, mul_pos hδ₀ (integral_r_pos h ht₀_ab hx₁_ab htx₁)]
  obtain ⟨_, _, hq1, _⟩ := tendsto_bcValLeft_quotients h hLC hc hpL hvL y
  have := rightFilter_neBot h.lt
  have hratio0 := hpL.2.2.2.2.1.tendsto_div_nhds_zero
  have hrhs0 : Tendsto (fun t ↦ C₁ * (uL₀ t / uHatL₀ t) ^ 2 +
      2 * K_unif * |uL₀ t / uHatL₀ t|) (rightFilter a) (𝓝 0) := by
    simpa using ((hratio0.pow 2).const_mul C₁).add (hratio0.abs.const_mul (2 * K_unif))
  have hle0 : ‖bcVal1Left h v₂ y‖ ^ 2 ≤ 0 := by
    refine le_of_tendsto_of_tendsto ((hq1.norm).pow 2) hrhs0 ?_
    filter_upwards [openInterval_mem_rightFilter hc₀.1] with t ht
    have ht_ab : t ∈ openInterval a b := ⟨ht.1, (ht.2.trans hc₀_ac.2).trans hc.2⟩
    have htc : t ≤ c := ((EReal.coe_lt_coe_iff.mp ht.2).trans hc₀c).le
    obtain ⟨huL_ne, huH_ne⟩ := hpL.2.2.1 t ht_ab htc
    have hpt := hy_pt_bd t ht
    have hdiv := div_le_div_of_nonneg_right hpt (sq_nonneg (uHatL₀ t))
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
    refine hdiv.trans (le_of_eq ?_)
    have h_abs : |uHatL₀ t / uL₀ t| * (uL₀ t ^ 2 / uHatL₀ t ^ 2) = |uL₀ t / uHatL₀ t| := by
      have h1 : uL₀ t ^ 2 / uHatL₀ t ^ 2 = |uL₀ t / uHatL₀ t| ^ 2 := by rw [sq_abs, div_pow]
      have h2 : |uHatL₀ t / uL₀ t| = |uL₀ t / uHatL₀ t|⁻¹ := by rw [abs_div, abs_div, inv_div]
      rw [h1, h2, sq, inv_mul_cancel_left₀ (abs_ne_zero.mpr (div_ne_zero huL_ne huH_ne))]
    calc uL₀ t ^ 2 * (C₁ + 2 * K_unif * |uHatL₀ t / uL₀ t|) / uHatL₀ t ^ 2
        = C₁ * (uL₀ t ^ 2 / uHatL₀ t ^ 2) +
            2 * K_unif * (|uHatL₀ t / uL₀ t| * (uL₀ t ^ 2 / uHatL₀ t ^ 2)) := by ring
      _ = C₁ * (uL₀ t / uHatL₀ t) ^ 2 + 2 * K_unif * |uL₀ t / uHatL₀ t| := by rw [div_pow, h_abs]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))

private lemma bcVal1Left_eq_zero_of_premin_approx (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) {lam₀ c lam₁ : ℝ}
    (hmin : (slMinOp h).HasLowerBound lam₀) (hc : c ∈ openInterval a b) (hlam : lam₁ ≤ lam₀)
    {uL₀ uL₁ uHatL₀ uHatL₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₁ uL₀ uL₁ uHatL₀ uHatL₁)
    {v₁ v₂ : (slMaxOp h).domain}
    (hvL : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ))
    (y : (slMaxOp h).domain) (φ : ℕ → (slPreminOp h).domain)
    (hφ_lim : Tendsto (fun n ↦ (φ n : SLHilbert a b r)) atTop (𝓝 (y : SLHilbert a b r)))
    (hφ_qform : BddAbove (Set.range fun n ↦
      RCLike.re ⟪(φ n : SLHilbert a b r), slPreminOp h (φ n)⟫_ℂ)) :
    bcVal1Left h v₂ y = 0 := by
  obtain ⟨d₁, hd₁_ac⟩ := nonempty_openInterval hc.1
  have hd₁ : d₁ ∈ openInterval a b := ⟨hd₁_ac.1, hd₁_ac.2.trans hc.2⟩
  have hd₁c : d₁ < c := EReal.coe_lt_coe_iff.mp hd₁_ac.2
  obtain ⟨w₀, w₁, hw, hwd₁, _⟩ := exists_realSLHomSol_initial h lam₁ hd₁
    (α₀ := 0) (α₁ := 1) (Or.inr one_ne_zero)
  exact bcVal1Left_eq_zero_of_nonvanishing_right h hLC hc hpL hw
    (fun x hx hcx hw0 ↦ no_two_zeros_of_hasLowerBound_slMinOp h hmin hlam hw hd₁ hx
      (hd₁c.trans_le hcx) hwd₁ hw0) hvL y φ hφ_lim hφ_qform

private lemma slPreminOp_reflect (h : Hypothesis2_1 a b p q r) (φ : (slPreminOp h).domain) :
    ∃ φ_ref : (slPreminOp h.reflect).domain,
      (φ_ref : SLHilbert (-b) (-a) (fun x ↦ r (-x))) = reflectHilbert a b r φ ∧
      slPreminOp h.reflect φ_ref = reflectHilbert a b r (slPreminOp h φ) := by
  let ⟨hmax, c, d, hc, hd, hcd, hsupp⟩ := φ.2
  obtain ⟨f_ref, hf_val, hf_op, hf_rep⟩ := exists_slMaxOp_reflect h ⟨φ.1, hmax⟩
  have hnd : -d ∈ openInterval (-b) (-a) := neg_mem_openInterval_reflect.mpr hd
  have hnc : -c ∈ openInterval (-b) (-a) := neg_mem_openInterval_reflect.mpr hc
  have hpre_ref : (f_ref : SLHilbert (-b) (-a) (fun x ↦ r (-x))) ∈
      (slPreminOp h.reflect).domain := by
    refine ⟨f_ref.2, -d, -c, hnd, hnc, neg_le_neg hcd, fun x hx hnot ↦ ?_⟩
    rw [(hf_rep x hx).1]
    exact hsupp (-x) (neg_mem_openInterval hx) fun hm ↦
      hnot ⟨by linarith [hm.2], by linarith [hm.1]⟩
  exact ⟨⟨f_ref.1, hpre_ref⟩, hf_val, hf_op⟩

private lemma bcVal1Right_eq_zero_of_premin_approx (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtRight a b p q r) {lam₀ d lam₁ : ℝ}
    (hmin : (slMinOp h).HasLowerBound lam₀) (hd : d ∈ openInterval a b) (hlam : lam₁ ≤ lam₀)
    {uR₀ uR₁ uHatR₀ uHatR₁ : ℝ → ℝ}
    (hpR : IsPrincipalNonprincipalPairRight a b p q r d lam₁ uR₀ uR₁ uHatR₀ uHatR₁)
    {v₁ v₂ : (slMaxOp h).domain}
    (hvR : ∀ x ∈ openInterval a b, d ≤ x →
      slMaxRep0 h v₁ x = (uHatR₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatR₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uR₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uR₁ x : ℂ))
    (y : (slMaxOp h).domain) (φ : ℕ → (slPreminOp h).domain)
    (hφ_lim : Tendsto (fun n ↦ (φ n : SLHilbert a b r)) atTop (𝓝 (y : SLHilbert a b r)))
    (hφ_qform : BddAbove (Set.range fun n ↦
      RCLike.re ⟪(φ n : SLHilbert a b r), slPreminOp h (φ n)⟫_ℂ)) :
    bcVal1Right h v₂ y = 0 := by
  obtain ⟨v₁_ref, _, _, hv₁_r⟩ := exists_slMaxOp_reflect h v₁
  obtain ⟨v₂_ref, _, _, hv₂_r⟩ := exists_slMaxOp_reflect h v₂
  obtain ⟨y_ref, hy_val, _, hy_r⟩ := exists_slMaxOp_reflect h y
  choose φ_ref hφ_val hφ_op using fun n ↦ slPreminOp_reflect h (φ n)
  have hLC_ref := (isLimitCircleAtRight_iff_reflect h).mp hLC
  have hnd : -d ∈ openInterval (-b) (-a) := neg_mem_openInterval_reflect.mpr hd
  have hpL_ref := (isPrincipalNonprincipalPairRight_iff_reflect h d lam₁ uR₀ uR₁ uHatR₀ uHatR₁).mp
    hpR
  obtain ⟨d₁, hd₁_db⟩ := nonempty_openInterval hd.2
  have hd₁ : d₁ ∈ openInterval a b := ⟨hd.1.trans hd₁_db.1, hd₁_db.2⟩
  have hdd₁ : d < d₁ := EReal.coe_lt_coe_iff.mp hd₁_db.1
  obtain ⟨w₀, w₁, hw, hwd₁, _⟩ := exists_realSLHomSol_initial h lam₁ hd₁
    (α₀ := 0) (α₁ := 1) (Or.inr one_ne_zero)
  have hw_ref : IsRealSLHomSol (-b) (-a) (fun x ↦ p (-x)) (fun x ↦ q (-x)) (fun x ↦ r (-x)) lam₁
      (fun x ↦ w₀ (-x)) (fun x ↦ -w₁ (-x)) := hw.reflect h
  have hw_ref_ne : ∀ x ∈ openInterval (-b) (-a), -d ≤ x → w₀ (-x) ≠ 0 := fun x hx hxd hw0 ↦
    no_two_zeros_of_hasLowerBound_slMinOp h hmin hlam hw (neg_mem_openInterval hx) hd₁
      ((neg_le.mp hxd).trans_lt hdd₁) hw0 hwd₁
  have hv_eq_ref : ∀ x ∈ openInterval (-b) (-a), x ≤ -d →
      slMaxRep0 h.reflect (-v₁_ref) x = ((-uHatR₀ (-x) : ℝ) : ℂ) ∧
      slMaxRep1 h.reflect (-v₁_ref) x = (uHatR₁ (-x) : ℂ) ∧
        slMaxRep0 h.reflect v₂_ref x = (uR₀ (-x) : ℂ) ∧
        slMaxRep1 h.reflect v₂_ref x = ((-uR₁ (-x) : ℝ) : ℂ) := fun x hx hxd ↦ by
    obtain ⟨e10, e11, e20, e21⟩ := hvR (-x) (neg_mem_openInterval hx) (by linarith)
    have hneg_rep := slMaxRep_smul h.reflect (-1 : ℂ) v₁_ref
    have hn0 : slMaxRep0 h.reflect (-v₁_ref) x = -slMaxRep0 h.reflect v₁_ref x := by
      rw [← neg_one_smul ℂ v₁_ref, hneg_rep.1 hx]; simp
    have hn1 : slMaxRep1 h.reflect (-v₁_ref) x = -slMaxRep1 h.reflect v₁_ref x := by
      rw [← neg_one_smul ℂ v₁_ref, hneg_rep.2 hx]; simp
    rw [hn0, hn1, (hv₁_r x hx).1, (hv₁_r x hx).2, (hv₂_r x hx).1, (hv₂_r x hx).2,
      e10, e11, e20, e21]
    push_cast; exact ⟨rfl, neg_neg _, rfl, rfl⟩
  let U := reflectHilbert a b r
  have hφ_ref_lim : Tendsto (fun n ↦ (φ_ref n : SLHilbert (-b) (-a) (fun x ↦ r (-x))))
      atTop (𝓝 (y_ref : SLHilbert (-b) (-a) (fun x ↦ r (-x)))) := by
    rw [hy_val]
    exact (U.continuous.tendsto y |>.comp hφ_lim).congr fun n ↦ (hφ_val n).symm
  have hφ_ref_qf : BddAbove (Set.range fun n ↦
      RCLike.re ⟪(φ_ref n : SLHilbert (-b) (-a) (fun x ↦ r (-x))),
        slPreminOp h.reflect (φ_ref n)⟫_ℂ) := by
    obtain ⟨M, hM⟩ := hφ_qform
    refine ⟨M, ?_⟩; rintro _ ⟨n, rfl⟩
    dsimp only
    rw [hφ_val n, hφ_op n, U.inner_map_map]
    exact hM ⟨n, rfl⟩
  have h0 := bcVal1Left_eq_zero_of_nonvanishing_right h.reflect hLC_ref hnd hpL_ref hw_ref
    hw_ref_ne hv_eq_ref y_ref φ_ref hφ_ref_lim hφ_ref_qf
  rw [bcVal1Left_def, wronskianLeft_reflect_eq_neg_wronskianRight h v₂ y v₂_ref y_ref hv₂_r hy_r,
    neg_neg, ← neg_eq_zero] at h0
  exact h0

private lemma exists_premin_approx_of_mem_slMinOp_friedrichs (h : Hypothesis2_1 a b p q r)
    {lam₀ : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀)
    (y : ((slMinOp h).friedrichsExtension (slMinOp_isFormalAdjoint h) hmin).domain) :
    ∃ φ : ℕ → (slPreminOp h).domain,
      Tendsto (fun n ↦ (φ n : SLHilbert a b r)) atTop (𝓝 (y : SLHilbert a b r)) ∧
      BddAbove (Set.range fun n ↦
        RCLike.re ⟪(φ n : SLHilbert a b r), slPreminOp h (φ n)⟫_ℂ) := by
  obtain ⟨x, hx_lim, hx_qform, _⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
    (slMinOp h) (dense_slMinOp_domain h) (slMinOp_isFormalAdjoint h) hmin y
  have happrox : ∀ n : ℕ, ∃ φ : (slPreminOp h).domain,
      ‖(φ : SLHilbert a b r) - (x n : SLHilbert a b r)‖ < (n + 1 : ℝ)⁻¹ ∧
      |RCLike.re ⟪(φ : SLHilbert a b r), slPreminOp h φ⟫_ℂ -
        RCLike.re ⟪(x n : SLHilbert a b r), slMinOp h (x n)⟫_ℂ| < 1 := fun n ↦ by
    let p₀ : SLHilbert a b r × SLHilbert a b r := ((x n : SLHilbert a b r), slMinOp h (x n))
    have hp₀ : p₀ ∈ _root_.closure ((slPreminOp h).graph : Set _) := by
      rw [← Submodule.topologicalClosure_coe,
        (isClosable_slPreminOp h).graph_closure_eq_closure_graph, ← slMinOp_def]
      exact (slMinOp h).mem_graph (x n)
    let Ψ : SLHilbert a b r × SLHilbert a b r → ℝ := fun q ↦ RCLike.re ⟪q.1, q.2⟫_ℂ
    have hΨ_cont : Continuous Ψ := RCLike.continuous_re.comp (continuous_fst.inner continuous_snd)
    obtain ⟨δ₁, hδ₁, hb₁⟩ := Metric.mem_nhds_iff.mp <|
      hΨ_cont.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (Ψ p₀) zero_lt_one)
    let δ : ℝ := min ((n + 1 : ℝ)⁻¹) δ₁
    have hδ : 0 < δ := lt_min (inv_pos.mpr (by positivity)) hδ₁
    obtain ⟨⟨q₁, q₂⟩, hq_gr, hq_dist⟩ := Metric.mem_closure_iff.mp hp₀ δ hδ
    obtain ⟨φ, rfl, rfl⟩ := (slPreminOp h).mem_graph_iff.mp hq_gr
    refine ⟨φ, ?_, ?_⟩
    · calc ‖(φ : SLHilbert a b r) - (x n : SLHilbert a b r)‖
          = dist (φ : SLHilbert a b r) p₀.1 := (dist_eq_norm _ _).symm
        _ ≤ dist ((φ : SLHilbert a b r), slPreminOp h φ) p₀ := by
            rw [Prod.dist_eq]; exact le_max_left _ _
        _ < δ := by rwa [dist_comm]
        _ ≤ (n + 1 : ℝ)⁻¹ := min_le_left _ _
    · have hmem := hb₁ (lt_of_lt_of_le (by rwa [dist_comm] at hq_dist) (min_le_right _ _))
      simpa [Metric.mem_ball, Real.dist_eq, Ψ, p₀] using hmem
  choose φ hφ_dist hφ_qdiff using happrox
  have hφ_lim : Tendsto (fun n ↦ (φ n : SLHilbert a b r)) atTop (𝓝 (y : SLHilbert a b r)) := by
    have hinv0 : Tendsto (fun n : ℕ ↦ (n + 1 : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hdiff0 : Tendsto (fun n ↦ (φ n : SLHilbert a b r) - (x n : SLHilbert a b r))
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ (hφ_dist n).le) hinv0
    simpa using hdiff0.add hx_lim
  obtain ⟨M_x, hMx⟩ := hx_qform.bddAbove_range
  refine ⟨φ, hφ_lim, ⟨M_x + 1, ?_⟩⟩
  rintro _ ⟨n, rfl⟩
  linarith [(abs_lt.mp (hφ_qdiff n)).2, hMx ⟨n, rfl⟩]

/-- **Theorem 2.10 (one-limit-circle version)**: if `τ` is limit circle at `a` and limit point at
`b`, `T_min ≥ lam₀`, and `(v₁, v₂)` is a boundary frame at `a` agreeing near `a` with a normalized
principal/nonprincipal pair at `lam₁ ≤ lam₀`, then the Friedrichs extension of `T_min` coincides
with `T_0 = slOneLCExt h v₁ v₂ 0` (`dom(T_F) = {g ∈ dom(T_max) | g̃(a) = 0}`). -/
theorem slMinOp_friedrichsExtension_eq_slOneLCExt_zero (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) (hLP : IsLimitPointAtRight a b p q r)
    {lam₀ c lam₁ : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀) (hc : c ∈ openInterval a b)
    (hlam : lam₁ ≤ lam₀) {uL₀ uL₁ uHatL₀ uHatL₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₁ uL₀ uL₁ uHatL₀ uHatL₁)
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂)
    (hvL : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ)) :
    (slMinOp h).friedrichsExtension (slMinOp_isFormalAdjoint h) hmin =
      slOneLCExt h v₁ v₂ 0 := by
  let TF := (slMinOp h).friedrichsExtension (slMinOp_isFormalAdjoint h) hmin
  have hTF_sa : IsSelfAdjoint TF := LinearPMap.isSelfAdjoint_friedrichsExtension
    (slMinOp h) (dense_slMinOp_domain h) (slMinOp_isFormalAdjoint h) hmin
  have hT0_sa : IsSelfAdjoint (slOneLCExt h v₁ v₂ 0) := isSelfAdjoint_slOneLCExt hLP hv 0
  have hTF_le_max : TF ≤ slMaxOp h :=
    le_trans ((slMinOp h).friedrichsExtension_le_adjoint (slMinOp_isFormalAdjoint h) hmin)
      (le_of_eq (adjoint_slMinOp h))
  refine hTF_sa.eq_of_le hT0_sa ⟨fun g hg ↦ ?_, fun x z hxz ↦ ?_⟩
  · have hg_max : g ∈ (slMaxOp h).domain := hTF_le_max.1 hg
    obtain ⟨φ, hφ_lim, hφ_qform⟩ := exists_premin_approx_of_mem_slMinOp_friedrichs h hmin ⟨g, hg⟩
    exact (mem_slOneLCExt_zero_domain_iff h v₁ v₂ g).mpr
      ⟨hg_max, bcVal1Left_eq_zero_of_premin_approx h hLC hmin hc hlam hpL hvL
        ⟨g, hg_max⟩ φ hφ_lim hφ_qform⟩
  · exact (hTF_le_max.2 (x := x) (y := ⟨x.1, hTF_le_max.1 x.2⟩) rfl).trans
      ((slOneLCExt_le_slMaxOp h v₁ v₂ 0).2 (x := z)
        (y := ⟨x.1, hTF_le_max.1 x.2⟩) hxz.symm).symm

/-- Preminimal-operator counterpart of `slMinOp_friedrichsExtension_eq_slOneLCExt_zero`: the
Friedrichs extension of `dotT_min` also coincides with `T_0 = slOneLCExt h v₁ v₂ 0`. -/
theorem slPreminOp_friedrichsExtension_eq_slOneLCExt_zero (h : Hypothesis2_1 a b p q r)
    (hLC : IsLimitCircleAtLeft a b p q r) (hLP : IsLimitPointAtRight a b p q r)
    {lam₀ c lam₁ : ℝ} (hpre : (slPreminOp h).HasLowerBound lam₀) (hc : c ∈ openInterval a b)
    (hlam : lam₁ ≤ lam₀) {uL₀ uL₁ uHatL₀ uHatL₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₁ uL₀ uL₁ uHatL₀ uHatL₁)
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLLeftBoundaryFrame h v₁ v₂)
    (hvL : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ)) :
    (slPreminOp h).friedrichsExtension (slPreminOp_isFormalAdjoint h) hpre =
      slOneLCExt h v₁ v₂ 0 := by
  let TF := (slPreminOp h).friedrichsExtension (slPreminOp_isFormalAdjoint h) hpre
  have hmin : (slMinOp h).HasLowerBound lam₀ :=
    (hasLowerBound_slMinOp_iff_slPreminOp h lam₀).mpr hpre
  have hTF_sa : IsSelfAdjoint TF := LinearPMap.isSelfAdjoint_friedrichsExtension
    (slPreminOp h) (dense_slPreminOp_domain h) (slPreminOp_isFormalAdjoint h) hpre
  have hT0_sa : IsSelfAdjoint (slOneLCExt h v₁ v₂ 0) := isSelfAdjoint_slOneLCExt hLP hv 0
  have hTF_le_max : TF ≤ slMaxOp h :=
    le_trans ((slPreminOp h).friedrichsExtension_le_adjoint (slPreminOp_isFormalAdjoint h) hpre)
      (le_of_eq (adjoint_slPreminOp h))
  refine hTF_sa.eq_of_le hT0_sa ⟨fun g hg ↦ ?_, fun x z hxz ↦ ?_⟩
  · have hg_max : g ∈ (slMaxOp h).domain := hTF_le_max.1 hg
    obtain ⟨φ, hφ_lim, hφ_qf, _⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
      (slPreminOp h) (dense_slPreminOp_domain h) (slPreminOp_isFormalAdjoint h) hpre ⟨g, hg⟩
    exact (mem_slOneLCExt_zero_domain_iff h v₁ v₂ g).mpr
      ⟨hg_max, bcVal1Left_eq_zero_of_premin_approx h hLC hmin hc hlam hpL hvL
        ⟨g, hg_max⟩ φ hφ_lim hφ_qf.bddAbove_range⟩
  · exact (hTF_le_max.2 (x := x) (y := ⟨x.1, hTF_le_max.1 x.2⟩) rfl).trans
      ((slOneLCExt_le_slMaxOp h v₁ v₂ 0).2 (x := z)
        (y := ⟨x.1, hTF_le_max.1 x.2⟩) hxz.symm).symm

/-- **Theorem 2.10 (`\lb{t2.15}`, `(2.26)`, two-limit-circle version)**: if `τ` is quasi-regular on
`(a, b)`, `T_min ≥ lam₀`, and `(v₁, v₂)` is a two-endpoint boundary frame agreeing near `a` and `b`
with normalized principal/nonprincipal pairs at `lam₁ ≤ lam₀` and `lam₂ ≤ lam₀`, then the Friedrichs
extension of `T_min` coincides with `T_{0,0} = slSepExt h v₁ v₂ 0 0`
(`dom(T_F) = {g ∈ dom(T_max) | g̃(a) = g̃(b) = 0}`). -/
theorem slMinOp_friedrichsExtension_eq_slSepExt_zero (h : Hypothesis2_1 a b p q r)
    (hQR : IsQuasiRegular a b p q r) {lam₀ c d lam₁ lam₂ : ℝ}
    (hmin : (slMinOp h).HasLowerBound lam₀) (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hlam₁ : lam₁ ≤ lam₀) (hlam₂ : lam₂ ≤ lam₀)
    {uL₀ uL₁ uHatL₀ uHatL₁ uR₀ uR₁ uHatR₀ uHatR₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₁ uL₀ uL₁ uHatL₀ uHatL₁)
    (hpR : IsPrincipalNonprincipalPairRight a b p q r d lam₂ uR₀ uR₁ uHatR₀ uHatR₁)
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂)
    (hvL : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ))
    (hvR : ∀ x ∈ openInterval a b, d ≤ x →
      slMaxRep0 h v₁ x = (uHatR₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatR₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uR₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uR₁ x : ℂ)) :
    (slMinOp h).friedrichsExtension (slMinOp_isFormalAdjoint h) hmin =
      slSepExt h v₁ v₂ 0 0 := by
  obtain ⟨hLC_L, hLC_R⟩ := (isQuasiRegular_iff a b p q r).mp hQR
  let TF := (slMinOp h).friedrichsExtension (slMinOp_isFormalAdjoint h) hmin
  have hTF_sa : IsSelfAdjoint TF := LinearPMap.isSelfAdjoint_friedrichsExtension
    (slMinOp h) (dense_slMinOp_domain h) (slMinOp_isFormalAdjoint h) hmin
  have hT00_sa : IsSelfAdjoint (slSepExt h v₁ v₂ 0 0) := isSelfAdjoint_slSepExt hv 0 0
  have hTF_le_max : TF ≤ slMaxOp h :=
    le_trans ((slMinOp h).friedrichsExtension_le_adjoint (slMinOp_isFormalAdjoint h) hmin)
      (le_of_eq (adjoint_slMinOp h))
  refine hTF_sa.eq_of_le hT00_sa ⟨fun g hg ↦ ?_, fun x z hxz ↦ ?_⟩
  · have hg_max : g ∈ (slMaxOp h).domain := hTF_le_max.1 hg
    obtain ⟨φ, hφ_lim, hφ_qform⟩ := exists_premin_approx_of_mem_slMinOp_friedrichs h hmin ⟨g, hg⟩
    exact (mem_slSepExt_zero_domain_of_mem h v₁ v₂ ⟨g, hg_max⟩).mpr
      ⟨bcVal1Left_eq_zero_of_premin_approx h hLC_L hmin hc hlam₁ hpL hvL
          ⟨g, hg_max⟩ φ hφ_lim hφ_qform,
        bcVal1Right_eq_zero_of_premin_approx h hLC_R hmin hd hlam₂ hpR hvR
          ⟨g, hg_max⟩ φ hφ_lim hφ_qform⟩
  · exact (hTF_le_max.2 (x := x) (y := ⟨x.1, hTF_le_max.1 x.2⟩) rfl).trans
      ((slSepExt_le_slMaxOp h v₁ v₂ 0 0).2 (x := z)
        (y := ⟨x.1, hTF_le_max.1 x.2⟩) hxz.symm).symm

/-- Preminimal-operator counterpart of `slMinOp_friedrichsExtension_eq_slSepExt_zero`: the
Friedrichs extension of `dotT_min` also coincides with `T_{0,0} = slSepExt h v₁ v₂ 0 0`. -/
theorem slPreminOp_friedrichsExtension_eq_slSepExt_zero (h : Hypothesis2_1 a b p q r)
    (hQR : IsQuasiRegular a b p q r) {lam₀ c d lam₁ lam₂ : ℝ}
    (hpre : (slPreminOp h).HasLowerBound lam₀) (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hlam₁ : lam₁ ≤ lam₀) (hlam₂ : lam₂ ≤ lam₀)
    {uL₀ uL₁ uHatL₀ uHatL₁ uR₀ uR₁ uHatR₀ uHatR₁ : ℝ → ℝ}
    (hpL : IsPrincipalNonprincipalPairLeft a b p q r c lam₁ uL₀ uL₁ uHatL₀ uHatL₁)
    (hpR : IsPrincipalNonprincipalPairRight a b p q r d lam₂ uR₀ uR₁ uHatR₀ uHatR₁)
    {v₁ v₂ : (slMaxOp h).domain} (hv : IsSLBoundaryFrame h v₁ v₂)
    (hvL : ∀ x ∈ openInterval a b, x ≤ c →
      slMaxRep0 h v₁ x = (uHatL₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatL₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uL₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uL₁ x : ℂ))
    (hvR : ∀ x ∈ openInterval a b, d ≤ x →
      slMaxRep0 h v₁ x = (uHatR₀ x : ℂ) ∧ slMaxRep1 h v₁ x = (uHatR₁ x : ℂ) ∧
        slMaxRep0 h v₂ x = (uR₀ x : ℂ) ∧ slMaxRep1 h v₂ x = (uR₁ x : ℂ)) :
    (slPreminOp h).friedrichsExtension (slPreminOp_isFormalAdjoint h) hpre =
      slSepExt h v₁ v₂ 0 0 := by
  obtain ⟨hLC_L, hLC_R⟩ := (isQuasiRegular_iff a b p q r).mp hQR
  let TF := (slPreminOp h).friedrichsExtension (slPreminOp_isFormalAdjoint h) hpre
  have hmin : (slMinOp h).HasLowerBound lam₀ :=
    (hasLowerBound_slMinOp_iff_slPreminOp h lam₀).mpr hpre
  have hTF_sa : IsSelfAdjoint TF := LinearPMap.isSelfAdjoint_friedrichsExtension
    (slPreminOp h) (dense_slPreminOp_domain h) (slPreminOp_isFormalAdjoint h) hpre
  have hT00_sa : IsSelfAdjoint (slSepExt h v₁ v₂ 0 0) := isSelfAdjoint_slSepExt hv 0 0
  have hTF_le_max : TF ≤ slMaxOp h :=
    le_trans ((slPreminOp h).friedrichsExtension_le_adjoint (slPreminOp_isFormalAdjoint h) hpre)
      (le_of_eq (adjoint_slPreminOp h))
  refine hTF_sa.eq_of_le hT00_sa ⟨fun g hg ↦ ?_, fun x z hxz ↦ ?_⟩
  · have hg_max : g ∈ (slMaxOp h).domain := hTF_le_max.1 hg
    obtain ⟨φ, hφ_lim, hφ_qf, _⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
      (slPreminOp h) (dense_slPreminOp_domain h) (slPreminOp_isFormalAdjoint h) hpre ⟨g, hg⟩
    exact (mem_slSepExt_zero_domain_of_mem h v₁ v₂ ⟨g, hg_max⟩).mpr
      ⟨bcVal1Left_eq_zero_of_premin_approx h hLC_L hmin hc hlam₁ hpL hvL
          ⟨g, hg_max⟩ φ hφ_lim hφ_qf.bddAbove_range,
        bcVal1Right_eq_zero_of_premin_approx h hLC_R hmin hd hlam₂ hpR hvR
          ⟨g, hg_max⟩ φ hφ_lim hφ_qf.bddAbove_range⟩
  · exact (hTF_le_max.2 (x := x) (y := ⟨x.1, hTF_le_max.1 x.2⟩) rfl).trans
      ((slSepExt_le_slMaxOp h v₁ v₂ 0 0).2 (x := z)
        (y := ⟨x.1, hTF_le_max.1 x.2⟩) hxz.symm).symm

end FriedrichsCharacterization

end Papers.arxiv_2110_15913

end
