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

public import Papers.arxiv_2110_15913.PrincipalSolutions

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.List.TFAE
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Sturm Disconjugacy, Semiboundedness, and Nonoscillation Equivalence for $T_{\min}$

This module proves Sturm disconjugacy at and below a lower bound of `T_min`, constructs
normalized principal and nonprincipal solution pairs for all `λ ≤ λ₀`, proves Picone's inequality,
and establishes the full equivalence between semiboundedness of `T_min` (and its symmetric
extensions), endpoint nonoscillation, and existence of principal/nonprincipal solution pairs under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2110.15913».no_two_zeros_of_hasLowerBound_slMinOp`,
  `Papers.«arxiv-2110.15913».exists_principalNonprincipalPair_of_hasLowerBound`: Sturm disconjugacy
  and existence of principal/nonprincipal solution pairs for all `λ ≤ λ₀` when `T_min ≥ λ₀`.
* `Papers.«arxiv-2110.15913».slMinOp_semibounded_tfae`,
  `Papers.«arxiv-2110.15913».exists_hasLowerBound_slMinOp_iff_forall_isFormalAdjoint_extension`,
  `Papers.«arxiv-2110.15913».exists_hasLowerBound_slMinOp_iff_nonoscillatory`,
  `Papers.«arxiv-2110.15913».exists_hasLowerBound_slMinOp_iff_principalNonprincipalPair`:
  equivalence of semiboundedness, endpoint nonoscillation, and principal/nonprincipal pairs.
* `Papers.«arxiv-2110.15913».isNonoscillatoryAtLeft_iff_exists_isPrincipalAtLeft`,
  `Papers.«arxiv-2110.15913».isNonoscillatoryAtRight_iff_exists_isPrincipalAtRight`:
  single-parameter equivalence between nonoscillation and existence of a principal solution.

## Source correspondence

* `main.tex` (`arXiv:2110.15913v1`), Section 2 (lines 660–685):
  - Semiboundedness, nonoscillation, and principal/nonprincipal pairs (`\label{t2.11}`):
    `slMinOp_semibounded_tfae`, `no_two_zeros_of_hasLowerBound_slMinOp`,
    `exists_principalNonprincipalPair_of_hasLowerBound`.

## Formalization notes

None.
-/

public section

noncomputable section

open Asymptotics Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace LinearPMap NNReal Topology

namespace Papers.arxiv_2110_15913

section CoreTheory

variable {a b : EReal} {p q r : ℝ → ℝ}

private lemma setIntegral_Ioo_eq_intervalIntegral {F : ℝ → ℝ} {x c : ℝ} (hxc : x ≤ c) :
    (∫ t in Set.Ioo x c, F t) = ∫ t in x..c, F t := by
  rw [intervalIntegral.integral_of_le hxc]; exact setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc

private lemma sq_integral_inv_p_norm_le (h : Hypothesis2_1 a b p q r) {g₁ : ℝ → ℂ}
    (hg₁ : ContinuousOn g₁ (openInterval a b)) {α β : ℝ} (hα : α ∈ openInterval a b)
    (hβ : β ∈ openInterval a b) (hle : α ≤ β) :
    (∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖) ^ 2 ≤
      (∫ u in α..β, (p u)⁻¹) * ∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖ ^ 2 := by
  rcases hle.eq_or_lt with rfl | hlt
  · simp
  · have hsub := Icc_subset_openInterval hα hβ
    have hpi := h.integrableOn_inv_p_Icc hα hβ
    have hg_cont : ContinuousOn (fun u ↦ ‖g₁ u‖) (Set.Icc α β) :=
      continuous_norm.comp_continuousOn (hg₁.mono hsub)
    let A := ∫ u in α..β, (p u)⁻¹
    let B := ∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖
    let C := ∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖ ^ 2
    have hA : 0 < A := integral_inv_p_pos h hα hβ hlt
    let t₀ : ℝ := B / A
    have hnn : 0 ≤ ∫ u in α..β, (p u)⁻¹ * (‖g₁ u‖ - t₀) ^ 2 := by
      refine intervalIntegral.integral_nonneg_of_ae_restrict hlt.le ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos] with u hpu
      exact mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _)
    have hexp : (∫ u in α..β, (p u)⁻¹ * (‖g₁ u‖ - t₀) ^ 2) = C - 2 * t₀ * B + t₀ ^ 2 * A := by
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
        (integrableOn_mul_cont_Icc hpi (f := fun u ↦ ‖g₁ u‖ ^ 2) (hg_cont.pow 2))
      have hi2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
        (integrableOn_mul_cont_Icc hpi hg_cont)).const_mul (2 * t₀)
      have hi3 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hpi).const_mul
        (t₀ ^ 2)
      rw [show (fun u ↦ (p u)⁻¹ * (‖g₁ u‖ - t₀) ^ 2) =
        fun u ↦ ((p u)⁻¹ * ‖g₁ u‖ ^ 2 - (2 * t₀) * ((p u)⁻¹ * ‖g₁ u‖)) + t₀ ^ 2 * (p u)⁻¹ from
          funext fun _ ↦ by ring,
        intervalIntegral.integral_add (hi1.sub hi2) hi3, intervalIntegral.integral_sub hi1 hi2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hexp] at hnn
    have hcalc : (C - 2 * t₀ * B + t₀ ^ 2 * A) * A = A * C - B ^ 2 := by
      dsimp [t₀]; field_simp [hA.ne']; ring
    nlinarith [mul_nonneg hnn hA.le, hcalc]

private lemma intervalIntegral_mono_subinterval {f : ℝ → ℝ} {x₁ x₂ α β : ℝ}
    (hx₁α : x₁ ≤ α) (hαβ : α ≤ β) (hβx₂ : β ≤ x₂)
    (hfi : IntegrableOn f (Set.Icc x₁ x₂) volume)
    (hf_nn : ∀ᵐ t ∂volume.restrict (Set.Icc x₁ x₂), 0 ≤ f t) :
    (∫ t in α..β, f t) ≤ ∫ t in x₁..x₂, f t := by
  have hx₁x₂ : x₁ ≤ x₂ := hx₁α.trans (hαβ.trans hβx₂)
  rw [intervalIntegral.integral_of_le hαβ, intervalIntegral.integral_of_le hx₁x₂]
  have hsub : Set.Ioc α β ⊆ Set.Ioc x₁ x₂ := Ioc_subset_Ioc hx₁α hβx₂
  exact setIntegral_mono_set (hfi.mono_set Ioc_subset_Icc_self)
    (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hf_nn) hsub.eventuallySubset

private lemma norm_sq_le_on_Icc_of_isQuasiDiffPair (h : Hypothesis2_1 a b p q r) {g₀ g₁ : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) {α β : ℝ} (hα : α ∈ openInterval a b)
    (hβ : β ∈ openInterval a b) (hlt : α < β) {t : ℝ} (ht : t ∈ Set.Icc α β) :
    ‖g₀ t‖ ^ 2 ≤ (2 / ∫ s in α..β, r s) * (∫ s in α..β, r s * ‖g₀ s‖ ^ 2) +
      2 * (∫ u in α..β, (p u)⁻¹) * ∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖ ^ 2 := by
  have hsub := Icc_subset_openInterval hα hβ
  have hpi := h.integrableOn_inv_p_Icc hα hβ
  have hgi := integrableOn_mul_cont_Icc hpi (f := fun u ↦ ‖g₁ u‖)
    (continuous_norm.comp_continuousOn (hg.2.1.mono hsub))
  let I₁ := ∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖
  have hdiff_le : ∀ {x y : ℝ}, x ∈ Set.Icc α β → y ∈ Set.Icc α β → x ≤ y → ‖g₀ y - g₀ x‖ ≤ I₁ := by
    intro x y hx hy hxy
    rw [(hg.2.2 x y (hsub hx) (hsub hy) hxy).2]
    refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans ?_
    have hcongr : (∫ u in x..y, ‖((p u)⁻¹ : ℂ) * g₁ u‖) = ∫ u in x..y, (p u)⁻¹ * ‖g₁ u‖ := by
      refine intervalIntegral.integral_congr_ae_restrict ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (uIoc_of_le hxy ▸ Ioc_subset_Icc_self.trans ((Icc_subset_Icc hx.1 hy.2).trans hsub))
        h.ae_p_pos] with u hpu
      rw [norm_mul, ← Complex.ofReal_inv, Complex.norm_of_nonneg (inv_pos.mpr hpu).le]
    rw [hcongr]
    exact intervalIntegral_mono_subinterval hx.1 hxy hy.2 hgi
      ((ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos).mono fun _ hpu ↦
        mul_nonneg (inv_pos.mpr hpu).le (norm_nonneg _))
  have hpt : ∀ s ∈ Set.Icc α β, ‖g₀ t‖ ^ 2 ≤ 2 * ‖g₀ s‖ ^ 2 +
      2 * (∫ u in α..β, (p u)⁻¹) * ∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖ ^ 2 := fun s hs ↦ by
    have hd : ‖g₀ t - g₀ s‖ ≤ I₁ := by
      rcases le_total s t with hst | hts
      · exact hdiff_le hs ht hst
      · rw [norm_sub_rev]; exact hdiff_le ht hs hts
    have htr : ‖g₀ t‖ ≤ ‖g₀ s‖ + I₁ := by linarith [norm_sub_norm_le (g₀ t) (g₀ s), hd]
    have hsq : ‖g₀ t‖ ^ 2 ≤ (‖g₀ s‖ + I₁) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htr 2
    nlinarith [hsq, sq_nonneg (‖g₀ s‖ - I₁), sq_integral_inv_p_norm_le h hg.2.1 hα hβ hlt.le]
  have hri := h.integrableOn_r_Icc hα hβ
  have hrg_i : IntervalIntegrable (fun s ↦ r s * ‖g₀ s‖ ^ 2) volume α β :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
      (integrableOn_mul_cont_Icc hri (f := fun s ↦ ‖g₀ s‖ ^ 2)
        ((continuous_norm.comp_continuousOn (hg.1.mono hsub)).pow 2))
  have hr_int := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hri
  have hR_pos : 0 < ∫ s in α..β, r s := integral_r_pos h hα hβ hlt
  let K_term := 2 * (∫ u in α..β, (p u)⁻¹) * ∫ u in α..β, (p u)⁻¹ * ‖g₁ u‖ ^ 2
  have hint_le : (∫ s in α..β, r s * ‖g₀ t‖ ^ 2) ≤
      ∫ s in α..β, (2 * (r s * ‖g₀ s‖ ^ 2) + K_term * r s) := by
    refine intervalIntegral.integral_mono_ae_restrict hlt.le (hr_int.mul_const _)
      ((hrg_i.const_mul 2).add (hr_int.const_mul K_term)) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_r_pos,
      ae_restrict_mem measurableSet_Icc] with s hrs hs
    nlinarith [hpt s hs]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add (hrg_i.const_mul 2)
    (hr_int.const_mul K_term), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hint_le
  have hdiv : ((2 * ∫ s in α..β, r s * ‖g₀ s‖ ^ 2) + K_term * ∫ s in α..β, r s) /
      (∫ s in α..β, r s) =
      (2 / ∫ s in α..β, r s) * (∫ s in α..β, r s * ‖g₀ s‖ ^ 2) + K_term := by
    field_simp [hR_pos.ne']
  rw [← hdiv, le_div_iff₀ hR_pos]; linarith [hint_le]

private lemma exists_form_bound_Icc (h : Hypothesis2_1 a b p q r) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂)
    {V : ℝ → ℝ} (hVi : IntegrableOn V (Set.Icc x₁ x₂) volume) :
    ∃ C ≥ 0, ∀ {g₀ g₁ : ℝ → ℂ}, IsQuasiDiffPair a b p g₀ g₁ →
      (∫ t in x₁..x₂, |V t| * ‖g₀ t‖ ^ 2) ≤
        (1 / 2) * (∫ t in x₁..x₂, (p t)⁻¹ * ‖g₁ t‖ ^ 2) +
          C * ∫ t in x₁..x₂, r t * ‖g₀ t‖ ^ 2 := by
  have hsub := Icc_subset_openInterval hx₁ hx₂
  have hVi_abs : IntegrableOn (fun t ↦ |V t|) (Set.Icc x₁ x₂) volume := hVi.norm
  have hpi_cc := h.integrableOn_inv_p_Icc hx₁ hx₂
  have hpi := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hpi_cc
  let P : ℝ → ℝ := fun t ↦ ∫ u in x₁..t, (p u)⁻¹
  have hP_uc := isCompact_Icc.uniformContinuousOn_of_continuous (uIcc_of_le hlt.le ▸
    (hpi.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hlt.le]; exact left_mem_Icc.mpr hlt.le)).continuousOn)
  let Q_tot : ℝ := ∫ t in x₁..x₂, |V t|
  have hQ_nn : 0 ≤ Q_tot := intervalIntegral.integral_nonneg hlt.le fun t _ ↦ abs_nonneg (V t)
  let M_Q : ℝ := max Q_tot 1
  have hMQ_pos : 0 < M_Q := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp hP_uc ((4 * M_Q)⁻¹) (by positivity)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt ((x₂ - x₁) / δ)
  let N : ℕ := max n₀ 1
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n₀ 1))
  have hstep_pos : 0 < (x₂ - x₁) / N := div_pos (sub_pos.mpr hlt) hN_real
  have hstep_lt : (x₂ - x₁) / N < δ := by
    rw [div_lt_iff₀ hN_real]
    nlinarith [(div_lt_iff₀ hδ).mp (hn₀.trans_le (Nat.cast_le.mpr (le_max_left n₀ 1))), hδ]
  let pts : ℕ → ℝ := fun k ↦ x₁ + (k : ℝ) * ((x₂ - x₁) / N)
  have hpts0 : pts 0 = x₁ := by simp [pts]
  have hptsN : pts N = x₂ := by dsimp [pts]; field_simp [hN_real.ne']; ring
  have hpts_lt : ∀ k, pts k < pts (k + 1) := fun k ↦ by
    dsimp [pts]; push_cast; linarith [hstep_pos]
  have hpts_cc : ∀ k ≤ N, pts k ∈ Set.Icc x₁ x₂ := fun k hk ↦ ⟨by
      dsimp [pts]; nlinarith [Nat.cast_nonneg (α := ℝ) k, hstep_pos],
    by rw [← hptsN]; dsimp [pts]; nlinarith [(Nat.cast_le (α := ℝ)).mpr hk, hstep_pos]⟩
  have hP_sub : ∀ k < N, (∫ u in pts k..pts (k + 1), (p u)⁻¹) ≤ (4 * M_Q)⁻¹ := fun k hk ↦ by
    have h1 := hpts_cc k hk.le; have h2 := hpts_cc (k + 1) hk
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le h1.1).mpr
        (hpi_cc.mono_set (Icc_subset_Icc le_rfl h1.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le (hpts_lt k).le).mpr
        (hpi_cc.mono_set (Icc_subset_Icc h1.1 h2.2)))
    have hdist := huc (pts k) h1 (pts (k + 1)) h2 (by
      rw [Real.dist_eq, abs_of_neg (by linarith [hpts_lt k])]
      convert hstep_lt using 1; dsimp [pts]; push_cast; ring)
    rw [Real.dist_eq] at hdist
    have heq : ∫ u in pts k..pts (k + 1), (p u)⁻¹ = P (pts (k + 1)) - P (pts k) := by
      dsimp [P]; linarith [hadj]
    rw [heq]; linarith [le_abs_self (P (pts (k + 1)) - P (pts k)),
      abs_sub_comm (P (pts k)) (P (pts (k + 1))), hdist]
  let C : ℝ := ∑ k ∈ Finset.range N, (2 * Q_tot) / ∫ s in pts k..pts (k + 1), r s
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun k hk ↦ div_nonneg (by linarith)
    (integral_r_pos h (hsub (hpts_cc k (Finset.mem_range.mp hk).le))
      (hsub (hpts_cc (k + 1) (Finset.mem_range.mp hk))) (hpts_lt k)).le
  refine ⟨C, hC_nn, fun {g₀ g₁} hg ↦ ?_⟩
  have hVg_cc := integrableOn_mul_cont_Icc hVi_abs (f := fun t ↦ ‖g₀ t‖ ^ 2)
    ((continuous_norm.comp_continuousOn (hg.1.mono hsub)).pow 2)
  have hpg_cc := integrableOn_mul_cont_Icc hpi_cc (f := fun t ↦ ‖g₁ t‖ ^ 2)
    ((continuous_norm.comp_continuousOn (hg.2.1.mono hsub)).pow 2)
  have hrg_cc := integrableOn_mul_cont_Icc (h.integrableOn_r_Icc hx₁ hx₂)
    (f := fun t ↦ ‖g₀ t‖ ^ 2) ((continuous_norm.comp_continuousOn (hg.1.mono hsub)).pow 2)
  have hsum_V := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N)
    (μ := volume) (f := fun t ↦ |V t| * ‖g₀ t‖ ^ 2) fun k hk ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hpts_lt k).le).mpr
        (hVg_cc.mono_set (Icc_subset_Icc (hpts_cc k hk.le).1 (hpts_cc (k + 1) hk).2))
  have hsum_p := intervalIntegral.sum_integral_adjacent_intervals (a := pts) (n := N)
    (μ := volume) (f := fun t ↦ (p t)⁻¹ * ‖g₁ t‖ ^ 2) fun k hk ↦
      (intervalIntegrable_iff_integrableOn_Icc_of_le (hpts_lt k).le).mpr
        (hpg_cc.mono_set (Icc_subset_Icc (hpts_cc k hk.le).1 (hpts_cc (k + 1) hk).2))
  rw [hpts0, hptsN] at hsum_V hsum_p
  rw [← hsum_V, ← hsum_p, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkN : k < N := Finset.mem_range.mp hk
  have h1 := hpts_cc k hkN.le; have h2 := hpts_cc (k + 1) hkN; have hlt_k := hpts_lt k
  let M_k := (2 / ∫ s in pts k..pts (k + 1), r s) * (∫ s in pts k..pts (k + 1), r s * ‖g₀ s‖ ^ 2) +
    2 * (∫ u in pts k..pts (k + 1), (p u)⁻¹) * ∫ u in pts k..pts (k + 1), (p u)⁻¹ * ‖g₁ u‖ ^ 2
  have hle1 : (∫ t in pts k..pts (k + 1), |V t| * ‖g₀ t‖ ^ 2) ≤
      (∫ t in pts k..pts (k + 1), |V t|) * M_k := by
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_mono_ae_restrict hlt_k.le
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt_k.le).mpr
        (hVg_cc.mono_set (Icc_subset_Icc h1.1 h2.2)))
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hlt_k.le).mpr
        (hVi_abs.mono_set (Icc_subset_Icc h1.1 h2.2))).mul_const M_k) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_le_mul_of_nonneg_left
      (norm_sq_le_on_Icc_of_isQuasiDiffPair h hg (hsub h1) (hsub h2) hlt_k ht) (abs_nonneg (V t))
  have hVk_le : (∫ t in pts k..pts (k + 1), |V t|) ≤ Q_tot :=
    intervalIntegral_mono_subinterval h1.1 hlt_k.le h2.2 hVi_abs
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
  have hVk_nn : 0 ≤ ∫ t in pts k..pts (k + 1), |V t| :=
    intervalIntegral.integral_nonneg hlt_k.le fun _ _ ↦ abs_nonneg _
  have hrk_le : (∫ s in pts k..pts (k + 1), r s * ‖g₀ s‖ ^ 2) ≤ ∫ s in x₁..x₂, r s * ‖g₀ s‖ ^ 2 :=
    intervalIntegral_mono_subinterval h1.1 hlt_k.le h2.2 hrg_cc
      ((ae_restrict_of_ae_restrict_of_subset hsub h.ae_r_pos).mono fun _ hrs ↦
        mul_nonneg hrs.le (sq_nonneg _))
  have hrk_nn : 0 ≤ ∫ s in pts k..pts (k + 1), r s * ‖g₀ s‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_ae_restrict hlt_k.le <|
      (ae_restrict_of_ae_restrict_of_subset ((Icc_subset_Icc h1.1 h2.2).trans hsub)
        h.ae_r_pos).mono fun _ hrs ↦ mul_nonneg hrs.le (sq_nonneg _)
  have hpk_nn : 0 ≤ ∫ u in pts k..pts (k + 1), (p u)⁻¹ * ‖g₁ u‖ ^ 2 :=
    intervalIntegral.integral_nonneg_of_ae_restrict hlt_k.le <|
      (ae_restrict_of_ae_restrict_of_subset ((Icc_subset_Icc h1.1 h2.2).trans hsub)
        h.ae_p_pos).mono fun _ hpu ↦ mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _)
  have hR_pos := integral_r_pos h (hsub h1) (hsub h2) hlt_k
  have hcoef_p : (∫ t in pts k..pts (k + 1), |V t|) *
      (2 * ∫ u in pts k..pts (k + 1), (p u)⁻¹) ≤ 1 / 2 := by
    calc (∫ t in pts k..pts (k + 1), |V t|) * (2 * ∫ u in pts k..pts (k + 1), (p u)⁻¹)
        ≤ M_Q * (2 * (4 * M_Q)⁻¹) := mul_le_mul (hVk_le.trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_left (hP_sub k hkN) zero_le_two)
          (mul_nonneg zero_le_two (integral_inv_p_pos h (hsub h1) (hsub h2) hlt_k).le) hMQ_pos.le
      _ = 1 / 2 := by field_simp [hMQ_pos.ne']; ring
  have hcoef_r : (∫ t in pts k..pts (k + 1), |V t|) *
      (2 / ∫ s in pts k..pts (k + 1), r s) ≤ (2 * Q_tot) / ∫ s in pts k..pts (k + 1), r s := by
    rw [mul_div_assoc', mul_comm _ 2]; exact div_le_div_of_nonneg_right (by linarith) hR_pos.le
  dsimp only [M_k] at hle1
  nlinarith [hle1, mul_le_mul hcoef_r hrk_le hrk_nn (div_nonneg (by linarith) hR_pos.le),
    mul_le_mul_of_nonneg_right hcoef_p hpk_nn]

private lemma exists_global_ext_of_slMaxOp_subinterval (h : Hypothesis2_1 a b p q r) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂)
    (h₁₂ : Hypothesis2_1 x₁ x₂ p q r) (z : (slMaxOp h₁₂).domain) :
    ∃ Z₀ Z₁ : ℝ → ℂ, IsQuasiDiffPair a b p Z₀ Z₁ ∧
      EqOn (slMaxRep0 h₁₂ z) Z₀ (openInterval x₁ x₂) ∧
      EqOn (slMaxRep1 h₁₂ z) Z₁ (openInterval x₁ x₂) := by
  let x_mid : ℝ := (x₁ + x₂) / 2
  have hx_mid : x_mid ∈ openInterval (x₁ : EReal) x₂ := by
    rw [openInterval_coe_coe, mem_Ioo]; dsimp [x_mid]; constructor <;> linarith
  have hx_mid_ab : x_mid ∈ openInterval a b := ⟨hx₁.1.trans hx_mid.1, hx_mid.2.trans hx₂.2⟩
  let Fz : SLHilbert x₁ x₂ r := slMaxOp h₁₂ z
  let fz : ℝ → ℂ := (openInterval (x₁ : EReal) x₂).indicator (Fz : ℝ → ℂ)
  have hfz_loc : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * fz t) (openInterval a b) volume :=
    locallyIntegrableOn_r_mul_of_memLp h (memLp_extHilbert hx₁.1.le hx₂.2.le Fz)
  have hZ_sol := isSLQuasiSol_slInhomSol h hfz_loc hx_mid_ab
    (slMaxRep0 h₁₂ z x_mid) (slMaxRep1 h₁₂ z x_mid)
  have hae_fz : (Fz : ℝ → ℂ) =ᵐ[slMeasure x₁ x₂ r] fz := by
    rw [ae_slMeasure_eq h₁₂]
    filter_upwards [ae_restrict_mem (MeasurableSet.openInterval x₁ x₂)] with t ht
    exact (Set.indicator_of_mem ht _).symm
  have heq := eqOn_slInhomSol_of_isSLQuasiSol_subinterval h hx₁.1.le hx₂.2.le hfz_loc hx_mid
    ((isSLQuasiSol_slMaxRep h₁₂ z).congr_rhs h₁₂ hae_fz) rfl rfl
  exact ⟨_, _, hZ_sol.1, heq.1, heq.2⟩

private lemma green_eq_of_zero_endpoints_subinterval {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b)
    (h₁₂ : Hypothesis2_1 x₁ x₂ p q r) (f g : (slMaxOp h₁₂).domain)
    {F₀ F₁ G₀ G₁ : ℝ → ℂ} (hF₀ : ContinuousOn F₀ (openInterval a b))
    (hF₁ : ContinuousOn F₁ (openInterval a b)) (hG₀ : ContinuousOn G₀ (openInterval a b))
    (hG₁ : ContinuousOn G₁ (openInterval a b))
    (hf0 : EqOn (slMaxRep0 h₁₂ f) F₀ (openInterval x₁ x₂))
    (hf1 : EqOn (slMaxRep1 h₁₂ f) F₁ (openInterval x₁ x₂))
    (hg0 : EqOn (slMaxRep0 h₁₂ g) G₀ (openInterval x₁ x₂))
    (hg1 : EqOn (slMaxRep1 h₁₂ g) G₁ (openInterval x₁ x₂))
    (hFx₁ : F₀ x₁ = 0) (hFx₂ : F₀ x₂ = 0) (hGx₁ : G₀ x₁ = 0) (hGx₂ : G₀ x₂ = 0) :
    ⟪slMaxOp h₁₂ f, (g : SLHilbert x₁ x₂ r)⟫_ℂ = ⟪(f : SLHilbert x₁ x₂ r), slMaxOp h₁₂ g⟫_ℂ := by
  let W_glob : ℝ → ℂ := fun t ↦ conj (F₀ t) * G₁ t - conj (F₁ t) * G₀ t
  have hW_cont : ContinuousOn W_glob (openInterval a b) :=
    ((Complex.conjCLE.continuous.comp_continuousOn hF₀).mul hG₁).sub
      ((Complex.conjCLE.continuous.comp_continuousOn hF₁).mul hG₀)
  have hWL0 : wronskianConjLeft h₁₂ f g = 0 := by
    have := rightFilter_neBot h₁₂.lt
    have ht2 : Tendsto W_glob (rightFilter x₁) (𝓝 0) := by
      rw [rightFilter_coe, show (0 : ℂ) = W_glob x₁ by simp [W_glob, hFx₁, hGx₁]]
      exact (hW_cont.continuousAt ((isOpen_openInterval a b).mem_nhds hx₁)).tendsto.mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique (tendsto_wronskianConjLeft h₁₂ f g) (ht2.congr' ?_)
    filter_upwards [openInterval_mem_rightFilter h₁₂.lt] with t ht
    simp [W_glob, slWronskian_apply, hf0 ht, hf1 ht, hg0 ht, hg1 ht]
  have hWR0 : wronskianConjRight h₁₂ f g = 0 := by
    have := leftFilter_neBot h₁₂.lt
    have ht2 : Tendsto W_glob (leftFilter x₂) (𝓝 0) := by
      rw [leftFilter_coe, show (0 : ℂ) = W_glob x₂ by simp [W_glob, hFx₂, hGx₂]]
      exact (hW_cont.continuousAt ((isOpen_openInterval a b).mem_nhds hx₂)).tendsto.mono_left
        nhdsWithin_le_nhds
    refine tendsto_nhds_unique (tendsto_wronskianConjRight h₁₂ f g) (ht2.congr' ?_)
    filter_upwards [openInterval_mem_leftFilter h₁₂.lt] with t ht
    simp [W_glob, slWronskian_apply, hf0 ht, hf1 ht, hg0 ht, hg1 ht]
  have hgr := slMaxOp_green_formula h₁₂ f g
  rw [hWL0, hWR0, sub_zero] at hgr; exact sub_eq_zero.mp hgr

private lemma intervalIntegral_r_norm_sq_le_slHilbert (h : Hypothesis2_1 a b p q r)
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

private lemma zero_endpoints_of_inv_p_bound (h : Hypothesis2_1 a b p q r) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂)
    (h₁₂ : Hypothesis2_1 x₁ x₂ p q r) (K_tot : ℝ) {Y₀ : ℝ → ℂ}
    (hpt_bd : ∀ {α β t : ℝ}, x₁ ≤ α → α < β → β ≤ x₂ → t ∈ Set.Icc α β →
      (t = x₁ ∨ t = x₂) → ‖Y₀ t‖ ^ 2 ≤ 2 * (∫ u in α..β, (p u)⁻¹) * K_tot) :
    Y₀ x₁ = 0 ∧ Y₀ x₂ = 0 := by
  have hpi := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
    (h.integrableOn_inv_p_Icc hx₁ hx₂)
  have hP1_cont : ContinuousOn (fun t ↦ ∫ u in x₁..t, (p u)⁻¹) (Set.Icc x₁ x₂) :=
    uIcc_of_le hlt.le ▸ (hpi.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hlt.le]; exact left_mem_Icc.mpr hlt.le)).continuousOn
  have hP2_cont : ContinuousOn (fun t ↦ ∫ u in t..x₂, (p u)⁻¹) (Set.Icc x₁ x₂) := by
    have h1 : ContinuousOn (fun t ↦ ∫ u in x₂..t, (p u)⁻¹) (Set.Icc x₁ x₂) := by
      rw [← uIcc_of_le hlt.le, uIcc_comm]
      exact (hpi.symm.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_comm, uIcc_of_le hlt.le]; exact right_mem_Icc.mpr hlt.le)).continuousOn
    simpa only [Pi.neg_def, intervalIntegral.integral_symm x₂] using h1.neg
  constructor
  · have := rightFilter_neBot h₁₂.lt
    have ht_id : Tendsto id (rightFilter x₁) (𝓝[Set.Icc x₁ x₂] x₁) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
        (by rw [rightFilter_coe]; exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        (Filter.mem_of_superset (openInterval_mem_rightFilter h₁₂.lt) fun _ ht ↦
          Ioo_subset_Icc_self ⟨EReal.coe_lt_coe_iff.mp ht.1, EReal.coe_lt_coe_iff.mp ht.2⟩)
    have hc0 : Tendsto (fun β ↦ ∫ u in x₁..β, (p u)⁻¹) (rightFilter x₁) (𝓝 0) := by
      simpa using (hP1_cont x₁ (left_mem_Icc.mpr hlt.le)).tendsto.comp ht_id
    have hle0 : ‖Y₀ x₁‖ ^ 2 ≤ 0 := ge_of_tendsto
      (by simpa using (hc0.const_mul 2).mul_const K_tot)
      (Filter.Eventually.mono (openInterval_mem_rightFilter h₁₂.lt) fun β hβ ↦
        hpt_bd le_rfl (EReal.coe_lt_coe_iff.mp hβ.1) (EReal.coe_lt_coe_iff.mp hβ.2).le
          (left_mem_Icc.mpr (EReal.coe_lt_coe_iff.mp hβ.1).le) (Or.inl rfl))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))
  · have := leftFilter_neBot h₁₂.lt
    have ht_id : Tendsto id (leftFilter x₂) (𝓝[Set.Icc x₁ x₂] x₂) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within id
        (by rw [leftFilter_coe]; exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
        (Filter.mem_of_superset (openInterval_mem_leftFilter h₁₂.lt) fun _ ht ↦
          Ioo_subset_Icc_self ⟨EReal.coe_lt_coe_iff.mp ht.1, EReal.coe_lt_coe_iff.mp ht.2⟩)
    have hc0 : Tendsto (fun α ↦ ∫ u in α..x₂, (p u)⁻¹) (leftFilter x₂) (𝓝 0) := by
      simpa using (hP2_cont x₂ (right_mem_Icc.mpr hlt.le)).tendsto.comp ht_id
    have hle0 : ‖Y₀ x₂‖ ^ 2 ≤ 0 := ge_of_tendsto
      (by simpa using (hc0.const_mul 2).mul_const K_tot)
      (Filter.Eventually.mono (openInterval_mem_leftFilter h₁₂.lt) fun α hα ↦
        hpt_bd (EReal.coe_lt_coe_iff.mp hα.1).le (EReal.coe_lt_coe_iff.mp hα.2) le_rfl
          (right_mem_Icc.mpr (EReal.coe_lt_coe_iff.mp hα.2).le) (Or.inr rfl))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle0 (sq_nonneg _)))

private lemma friedrichs_zero_endpoints_subinterval (h : Hypothesis2_1 a b p q r) {lam₀ x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂)
    (h₁₂ : Hypothesis2_1 x₁ x₂ p q r) (hbound₁₂ : (slPreminOp h₁₂).HasLowerBound lam₀)
    (y : ((slPreminOp h₁₂).friedrichsExtension (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂).domain)
    (hy_max : (y : SLHilbert x₁ x₂ r) ∈ (slMaxOp h₁₂).domain) :
    ∃ Y₀ Y₁ : ℝ → ℂ, IsQuasiDiffPair a b p Y₀ Y₁ ∧
      EqOn (slMaxRep0 h₁₂ ⟨y, hy_max⟩) Y₀ (openInterval x₁ x₂) ∧
      EqOn (slMaxRep1 h₁₂ ⟨y, hy_max⟩) Y₁ (openInterval x₁ x₂) ∧ Y₀ x₁ = 0 ∧ Y₀ x₂ = 0 := by
  obtain ⟨Y₀, Y₁, hY_qd, hY₀_eq, hY₁_eq⟩ :=
    exists_global_ext_of_slMaxOp_subinterval h hx₁ hx₂ hlt h₁₂ ⟨y, hy_max⟩
  refine ⟨Y₀, Y₁, hY_qd, hY₀_eq, hY₁_eq, ?_⟩
  have hsub := Icc_subset_openInterval hx₁ hx₂
  obtain ⟨g, hg_lim, hg_qform, _⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
    (slPreminOp h₁₂) (dense_slPreminOp_domain h₁₂) (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂ y
  obtain ⟨C_q, _, hform_q⟩ := exists_form_bound_Icc h hx₁ hx₂ hlt (h.integrableOn_q_Icc hx₁ hx₂)
  choose G hG_val hG_op hG_on hG_off using fun n ↦
    extHilbert_mem_slPreminOp h h₁₂ hx₁.1.le hx₂.2.le (g n)
  obtain ⟨B, hB⟩ :=
    ((hg_qform.add (((hg_lim.norm).pow 2).const_mul C_q)).const_mul 2).bddAbove_range
  let K : ℝ := max B 1
  have hkin : ∀ n, (∫ u in x₁..x₂, (p u)⁻¹ *
      ‖slMaxRep1 h ⟨G n, slPreminDomain_le_slMaxDomain h (G n).2⟩ u‖ ^ 2) ≤ K := fun n ↦ by
    let Gn_max : (slMaxOp h).domain := ⟨G n, slPreminDomain_le_slMaxDomain h (G n).2⟩
    obtain ⟨hqG, hnG⟩ := premin_re_inner_and_norm_sq h hx₁ hx₂ hlt.le (G n) (hG_off n)
    have hinner_eq : (⟪(G n : SLHilbert a b r), slPreminOp h (G n)⟫_ℂ).re =
        (⟪(g n : SLHilbert x₁ x₂ r), slPreminOp h₁₂ (g n)⟫_ℂ).re := by
      rw [hG_val n, hG_op n, (extHilbert hx₁.1.le hx₂.2.le).inner_map_map]
    have hnorm_eq : ‖(G n : SLHilbert a b r)‖ ^ 2 = ‖(g n : SLHilbert x₁ x₂ r)‖ ^ 2 := by
      rw [hG_val n, (extHilbert hx₁.1.le hx₂.2.le).norm_map]
    rw [hinner_eq] at hqG; rw [hnorm_eq] at hnG
    have hsolG := isSLQuasiSol_slMaxRep h Gn_max
    have hfq := hform_q hsolG.1
    have hp_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
      (integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hx₁ hx₂)
        (f := fun u ↦ ‖slMaxRep1 h Gn_max u‖ ^ 2)
        ((continuous_norm.comp_continuousOn (hsolG.1.2.1.mono hsub)).pow 2))
    have hq_i := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
      (integrableOn_mul_cont_Icc (h.integrableOn_q_Icc hx₁ hx₂)
        (f := fun u ↦ ‖slMaxRep0 h Gn_max u‖ ^ 2)
        ((continuous_norm.comp_continuousOn (hsolG.1.1.mono hsub)).pow 2))
    have hq_abs : -(∫ t in x₁..x₂, |q t| * ‖slMaxRep0 h Gn_max t‖ ^ 2) ≤
        ∫ t in x₁..x₂, q t * ‖slMaxRep0 h Gn_max t‖ ^ 2 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_mono_ae_restrict hlt.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
          (integrableOn_mul_cont_Icc (h.integrableOn_q_Icc hx₁ hx₂).norm
            (f := fun u ↦ ‖slMaxRep0 h Gn_max u‖ ^ 2)
            ((continuous_norm.comp_continuousOn (hsolG.1.1.mono hsub)).pow 2))).neg hq_i ?_
      filter_upwards with t
      nlinarith [neg_abs_le (q t), sq_nonneg ‖slMaxRep0 h Gn_max t‖]
    rw [intervalIntegral.integral_add hp_i hq_i] at hqG
    have hBn : 2 * ((⟪(g n : SLHilbert x₁ x₂ r), slPreminOp h₁₂ (g n)⟫_ℂ).re +
        C_q * ‖(g n : SLHilbert x₁ x₂ r)‖ ^ 2) ≤ K := (hB ⟨n, rfl⟩).trans (le_max_left B 1)
    dsimp only [Gn_max] at hqG hnG hfq hq_abs ⊢
    rw [hnG] at hBn
    linarith [hqG, hfq, hq_abs, hBn]
  have hY₁_cc := integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hx₁ hx₂)
    (f := fun u ↦ ‖Y₁ u‖ ^ 2) ((continuous_norm.comp_continuousOn (hY_qd.2.1.mono hsub)).pow 2)
  let K_tot : ℝ := 2 * (∫ u in x₁..x₂, (p u)⁻¹ * ‖Y₁ u‖ ^ 2) + 2 * K
  refine zero_endpoints_of_inv_p_bound h hx₁ hx₂ hlt h₁₂ K_tot fun {α β t} hx₁α hαβ hβx₂ ht htx ↦ ?_
  have hα_ab := hsub ⟨hx₁α, hαβ.le.trans hβx₂⟩
  have hβ_ab := hsub ⟨hx₁α.trans hαβ.le, hβx₂⟩
  have htend0 : Tendsto (fun n ↦ (2 / ∫ s in α..β, r s) *
      ‖(y : SLHilbert x₁ x₂ r) - (g n : SLHilbert x₁ x₂ r)‖ ^ 2 +
        2 * (∫ u in α..β, (p u)⁻¹) * K_tot) atTop (𝓝 (2 * (∫ u in α..β, (p u)⁻¹) * K_tot)) := by
    have h0 : Tendsto (fun n ↦ (y : SLHilbert x₁ x₂ r) - (g n : SLHilbert x₁ x₂ r))
        atTop (𝓝 0) := by
      simpa only [sub_self] using (tendsto_const_nhds (x := (y : SLHilbert x₁ x₂ r))).sub hg_lim
    simpa using (((h0.norm.pow 2).const_mul (2 / ∫ s in α..β, r s)).add_const _)
  refine ge_of_tendsto htend0 (Filter.Eventually.of_forall fun n ↦ ?_)
  let Gn_max : (slMaxOp h).domain := ⟨G n, slPreminDomain_le_slMaxDomain h (G n).2⟩
  have hsolG := isSLQuasiSol_slMaxRep h Gn_max
  let d₀ : ℝ → ℂ := fun s ↦ Y₀ s + (-1 : ℂ) * slMaxRep0 h Gn_max s
  let d₁ : ℝ → ℂ := fun s ↦ Y₁ s + (-1 : ℂ) * slMaxRep1 h Gn_max s
  have hd_qd : IsQuasiDiffPair a b p d₀ d₁ := hY_qd.add h (hsolG.1.smul (-1))
  have hdt : ‖d₀ t‖ = ‖Y₀ t‖ := by
    have hG0 : slMaxRep0 h Gn_max t = 0 := htx.elim
      (fun h1 ↦ h1 ▸ hG_off n x₁ hx₁ fun hm ↦ lt_irrefl x₁ (EReal.coe_lt_coe_iff.mp hm.1))
      (fun h2 ↦ h2 ▸ hG_off n x₂ hx₂ fun hm ↦ lt_irrefl x₂ (EReal.coe_lt_coe_iff.mp hm.2))
    simp [d₀, hG0]
  have hd₁_le : (∫ u in α..β, (p u)⁻¹ * ‖d₁ u‖ ^ 2) ≤ K_tot := by
    have hd₁_cc := integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hx₁ hx₂)
      (f := fun u ↦ ‖d₁ u‖ ^ 2) ((continuous_norm.comp_continuousOn (hd_qd.2.1.mono hsub)).pow 2)
    have hG₁_cc := integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hx₁ hx₂)
      (f := fun u ↦ ‖slMaxRep1 h Gn_max u‖ ^ 2)
      ((continuous_norm.comp_continuousOn (hsolG.1.2.1.mono hsub)).pow 2)
    have hmono1 := intervalIntegral_mono_subinterval hx₁α hαβ.le hβx₂ hd₁_cc
      ((ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos).mono fun _ hpu ↦
        mul_nonneg (inv_pos.mpr hpu).le (sq_nonneg _))
    have hiY := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hY₁_cc
    have hiG := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hG₁_cc
    have hmono2 : (∫ u in x₁..x₂, (p u)⁻¹ * ‖d₁ u‖ ^ 2) ≤
        ∫ u in x₁..x₂, (2 * ((p u)⁻¹ * ‖Y₁ u‖ ^ 2) +
          2 * ((p u)⁻¹ * ‖slMaxRep1 h Gn_max u‖ ^ 2)) := by
      refine intervalIntegral.integral_mono_ae_restrict hlt.le
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr hd₁_cc)
        ((hiY.const_mul 2).add (hiG.const_mul 2)) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos] with u hpu
      have htr : ‖d₁ u‖ ≤ ‖Y₁ u‖ + ‖slMaxRep1 h Gn_max u‖ := by
        simpa [d₁] using norm_add_le (Y₁ u) ((-1 : ℂ) * slMaxRep1 h Gn_max u)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htr 2
      nlinarith [hsq, sq_nonneg (‖Y₁ u‖ - ‖slMaxRep1 h Gn_max u‖), inv_pos.mpr hpu]
    rw [intervalIntegral.integral_add (hiY.const_mul 2) (hiG.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono2
    linarith [hmono1, hmono2, hkin n]
  let w_ext := extHilbert hx₁.1.le hx₂.2.le
    ((y : SLHilbert x₁ x₂ r) - (g n : SLHilbert x₁ x₂ r))
  have hd₀_le : (∫ s in α..β, r s * ‖d₀ s‖ ^ 2) ≤
      ‖(y : SLHilbert x₁ x₂ r) - (g n : SLHilbert x₁ x₂ r)‖ ^ 2 := by
    have hcongr : (∫ s in α..β, r s * ‖d₀ s‖ ^ 2) =
        ∫ s in α..β, r s * ‖(openInterval (x₁ : EReal) x₂).indicator d₀ s‖ ^ 2 := by
      rw [← setIntegral_Ioo_eq_intervalIntegral hαβ.le,
        ← setIntegral_Ioo_eq_intervalIntegral hαβ.le]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hs_oo : s ∈ openInterval (x₁ : EReal) x₂ :=
        ⟨EReal.coe_lt_coe_iff.mpr (hx₁α.trans_lt hs.1),
          EReal.coe_lt_coe_iff.mpr (hs.2.trans_le hβx₂)⟩
      rw [Set.indicator_of_mem hs_oo]
    have hae_w : (openInterval (x₁ : EReal) x₂).indicator d₀ =ᵐ[slMeasure a b r]
        (w_ext : ℝ → ℂ) := by
      filter_upwards [coeFn_extHilbert hx₁.1.le hx₂.2.le
        ((y : SLHilbert x₁ x₂ r) - (g n : SLHilbert x₁ x₂ r)),
        ae_slMeasure_subinterval hx₁.1.le hx₂.2.le (slMaxRep0_ae_eq h₁₂ ⟨y, hy_max⟩),
        ae_slMeasure_subinterval hx₁.1.le hx₂.2.le
          (slMaxRep0_ae_eq h₁₂ ⟨g n, slPreminDomain_le_slMaxDomain h₁₂ (g n).2⟩),
        ae_slMeasure_subinterval hx₁.1.le hx₂.2.le
          (Lp.coeFn_sub (y : SLHilbert x₁ x₂ r) (g n : SLHilbert x₁ x₂ r))]
        with s hext hys hgns hsubs
      rw [hext]
      by_cases hs : s ∈ openInterval (x₁ : EReal) x₂
      · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, hsubs hs, Pi.sub_apply]
        dsimp [d₀]; rw [← hY₀_eq hs, hys hs, hG_on n s hs, hgns hs]; ring
      · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
    rw [hcongr, ← (extHilbert hx₁.1.le hx₂.2.le).norm_map
      ((y : SLHilbert x₁ x₂ r) - (g n : SLHilbert x₁ x₂ r))]
    exact intervalIntegral_r_norm_sq_le_slHilbert h hα_ab hβ_ab hαβ.le w_ext hae_w
  have hnsq := norm_sq_le_on_Icc_of_isQuasiDiffPair h hd_qd hα_ab hβ_ab hαβ ht
  rw [hdt] at hnsq
  have hR_pos := integral_r_pos h hα_ab hβ_ab hαβ
  have hP_pos := integral_inv_p_pos h hα_ab hβ_ab hαβ
  nlinarith [hnsq, mul_le_mul_of_nonneg_left hd₀_le (div_nonneg zero_le_two hR_pos.le),
    mul_le_mul_of_nonneg_left hd₁_le (mul_nonneg zero_le_two hP_pos.le)]

private lemma inner_sub_smul_eq_zero_of_tendsto_energy_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {T : E →ₗ.[ℂ] E} (hsym : T.IsFormalAdjoint T) {lam : ℝ}
    (hbound : T.HasLowerBound lam) {G : ℕ → T.domain} {w : E}
    (hG_lim : Tendsto (fun n ↦ (G n : E)) atTop (𝓝 w))
    (hG_energy0 : Tendsto (fun n ↦ (⟪(G n : E), T (G n) - (lam : ℂ) • (G n : E)⟫_ℂ).re)
      atTop (𝓝 0))
    (φ : T.domain) : ⟪w, T φ - (lam : ℂ) • (φ : E)⟫_ℂ = 0 := by
  let Φ : E := φ
  let TΦ : E := T φ - (lam : ℂ) • Φ
  let Z : ℂ := ⟪w, TΦ⟫_ℂ
  let C_φ : ℝ := (⟪Φ, TΦ⟫_ℂ).re
  have hineq : ∀ t : ℝ, 0 ≤ -2 * t * ‖Z‖ ^ 2 + t ^ 2 * ‖Z‖ ^ 2 * C_φ := fun t ↦ by
    let c₀ : ℂ := (-t : ℂ) * conj Z
    have ht_re : Tendsto (fun n ↦ (c₀ * ⟪(G n : E), TΦ⟫_ℂ).re) atTop (𝓝 (c₀ * Z).re) :=
      Complex.continuous_re.continuousAt.tendsto.comp
        ((hG_lim.inner tendsto_const_nhds).const_mul c₀)
    have ht_lim : Tendsto (fun n ↦ (⟪(G n : E), T (G n) - (lam : ℂ) • (G n : E)⟫_ℂ).re +
        2 * (c₀ * ⟪(G n : E), TΦ⟫_ℂ).re + ‖c₀‖ ^ 2 * C_φ) atTop
        (𝓝 (0 + 2 * (c₀ * Z).re + ‖c₀‖ ^ 2 * C_φ)) :=
      (hG_energy0.add (ht_re.const_mul 2)).add tendsto_const_nhds
    have hval : 0 + 2 * (c₀ * Z).re + ‖c₀‖ ^ 2 * C_φ =
        -2 * t * ‖Z‖ ^ 2 + t ^ 2 * ‖Z‖ ^ 2 * C_φ := by
      have hcz : c₀ * Z = ((-t * ‖Z‖ ^ 2 : ℝ) : ℂ) := by
        dsimp [c₀]; rw [mul_assoc, Complex.conj_mul']; push_cast; ring
      have hcn : ‖c₀‖ ^ 2 = t ^ 2 * ‖Z‖ ^ 2 := by
        dsimp [c₀]
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj,
          mul_pow, sq_abs]
      rw [hcz, Complex.ofReal_re, hcn]; ring
    rw [hval] at ht_lim
    refine ge_of_tendsto ht_lim (Filter.Eventually.of_forall fun n ↦ ?_)
    let ψ : T.domain := G n + c₀ • φ
    have hlb_ψ : 0 ≤ (⟪(ψ : E), T ψ - (lam : ℂ) • (ψ : E)⟫_ℂ).re := by
      have h1 := hbound ψ
      rw [RCLike.re_to_complex] at h1
      have h2 : (⟪(ψ : E), (ψ : E)⟫_ℂ).re = ‖(ψ : E)‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (ψ : E)).symm
      rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, h2]
      linarith
    let Xn : E := G n
    let TXn : E := T (G n) - (lam : ℂ) • Xn
    have hψ_val : (ψ : E) = Xn + c₀ • Φ := rfl
    have hTψ_val : T ψ - (lam : ℂ) • (ψ : E) = TXn + c₀ • TΦ := by
      change T (G n + c₀ • φ) - (lam : ℂ) • (Xn + c₀ • Φ) =
        (T (G n) - (lam : ℂ) • Xn) + c₀ • (T φ - (lam : ℂ) • Φ)
      rw [T.map_add, T.map_smul]; module
    have hsym_n : ⟪Φ, TXn⟫_ℂ = conj ⟪Xn, TΦ⟫_ℂ := by
      rw [inner_conj_symm]; dsimp only [Xn, TXn, Φ, TΦ]
      rw [inner_sub_left, inner_sub_right, hsym φ (G n), inner_smul_left, inner_smul_right,
        Complex.conj_ofReal]
    have hexp : (⟪Xn + c₀ • Φ, TXn + c₀ • TΦ⟫_ℂ).re =
        (⟪Xn, TXn⟫_ℂ).re + 2 * (c₀ * ⟪Xn, TΦ⟫_ℂ).re + ‖c₀‖ ^ 2 * C_φ := by
      rw [inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_left,
        inner_smul_right, inner_smul_right, hsym_n, ← mul_assoc, Complex.conj_mul',
        ← Complex.ofReal_pow]
      have hpair : c₀ * ⟪Xn, TΦ⟫_ℂ + conj c₀ * conj ⟪Xn, TΦ⟫_ℂ =
          2 * ((c₀ * ⟪Xn, TΦ⟫_ℂ).re : ℂ) := by
        rw [← map_mul, Complex.add_conj]; push_cast; ring
      have hre_add : (⟪Xn, TXn⟫_ℂ + c₀ * ⟪Xn, TΦ⟫_ℂ +
          (conj c₀ * conj ⟪Xn, TΦ⟫_ℂ + ((‖c₀‖ ^ 2 : ℝ) : ℂ) * ⟪Φ, TΦ⟫_ℂ)).re =
          (⟪Xn, TXn⟫_ℂ + (c₀ * ⟪Xn, TΦ⟫_ℂ + conj c₀ * conj ⟪Xn, TΦ⟫_ℂ) +
            ((‖c₀‖ ^ 2 : ℝ) : ℂ) * ⟪Φ, TΦ⟫_ℂ).re := by congr 1; ring
      rw [hre_add, hpair, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.add_re,
        Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]
    rwa [hTψ_val, hψ_val, hexp] at hlb_ψ
  let M : ℝ := max C_φ 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have htM := hineq M⁻¹
  have hMC : M⁻¹ ^ 2 * C_φ ≤ M⁻¹ := by
    rw [sq, mul_assoc]
    exact mul_le_of_le_one_right (inv_pos.mpr hM_pos).le
      ((inv_mul_le_iff₀ hM_pos).mpr (by linarith [le_max_left C_φ 1]))
  have hZ0 : ‖Z‖ ^ 2 ≤ 0 := by
    by_contra hpos; push Not at hpos
    have h1 : 0 ≤ (-2 * M⁻¹ + M⁻¹ ^ 2 * C_φ) * ‖Z‖ ^ 2 := by linarith [htM]
    have h2 : -2 * M⁻¹ + M⁻¹ ^ 2 * C_φ ≤ -M⁻¹ := by linarith [hMC]
    nlinarith [inv_pos.mpr hM_pos]
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hZ0 (sq_nonneg _)))

private lemma mem_selfAdjoint_sub_slMaxOp_of_zero_endpoints (h : Hypothesis2_1 a b p q r)
    {lam : ℝ} {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂)
    (hu₁ : u₀ x₁ = 0) (hu₂ : u₀ x₂ = 0) (h₁₂ : Hypothesis2_1 x₁ x₂ p q r)
    {S : SLHilbert x₁ x₂ r →ₗ.[ℂ] SLHilbert x₁ x₂ r}
    (hS_sa : S† = S) (hS_dense : Dense (S.domain : Set (SLHilbert x₁ x₂ r)))
    (hS_le_max : S ≤ slMaxOp h₁₂)
    (hS_zero : ∀ (y : S.domain) (hy : (y : SLHilbert x₁ x₂ r) ∈ (slMaxOp h₁₂).domain),
      ∃ Y₀ Y₁ : ℝ → ℂ, IsQuasiDiffPair a b p Y₀ Y₁ ∧
        EqOn (slMaxRep0 h₁₂ ⟨y, hy⟩) Y₀ (openInterval x₁ x₂) ∧
        EqOn (slMaxRep1 h₁₂ ⟨y, hy⟩) Y₁ (openInterval x₁ x₂) ∧ Y₀ x₁ = 0 ∧ Y₀ x₂ = 0) :
    ∃ u_lp : SLHilbert x₁ x₂ r, u_lp ≠ 0 ∧ ∃ hu_S : u_lp ∈ S.domain,
      S ⟨u_lp, hu_S⟩ = (lam : ℂ) • u_lp := by
  have hu_mem : MemLp (fun t ↦ (u₀ t : ℂ)) 2 (slMeasure x₁ x₂ r) := by
    have hm_cc := (memLp_indicator_Icc_of_continuousOn h hx₁ hx₂
      ((Complex.continuous_ofReal.comp_continuousOn hu.continuousOn.1).mono
        (Icc_subset_openInterval hx₁ hx₂))).indicator
          (MeasurableSet.openInterval x₁ x₂).nullMeasurableSet
    rw [Set.indicator_indicator, Set.inter_eq_left.mpr
      (by rw [openInterval_coe_coe]; exact Ioo_subset_Icc_self),
      memLp_indicator_iff_restrict (MeasurableSet.openInterval x₁ x₂).nullMeasurableSet,
      slMeasure_restrict_subinterval (r := r) hx₁.1.le hx₂.2.le] at hm_cc
    exact hm_cc
  let u_lp : SLHilbert x₁ x₂ r := hu_mem.toLp (fun t ↦ (u₀ t : ℂ))
  have hu_ne_zero : u_lp ≠ 0 := fun h0 ↦ by
    have hae0 : (fun t ↦ (u₀ t : ℂ)) =ᵐ[slMeasure x₁ x₂ r] fun _ ↦ (0 : ℂ) :=
      hu_mem.coeFn_toLp.symm.trans (by
        change (u_lp : ℝ → ℂ) =ᵐ[slMeasure x₁ x₂ r] fun _ ↦ (0 : ℂ)
        rw [h0]; exact Lp.coeFn_zero ℂ 2 (slMeasure x₁ x₂ r))
    obtain ⟨heq0, heq1⟩ := (hu.1.mono hx₁.1.le hx₂.2.le).1.eqOn_of_ae_eq h₁₂
      (IsQuasiDiffPair.zero x₁ x₂ p) hae0
    let xm : ℝ := (x₁ + x₂) / 2
    have hxm : xm ∈ openInterval (x₁ : EReal) x₂ := by
      rw [openInterval_coe_coe, mem_Ioo]; exact ⟨by dsimp [xm]; linarith [hlt],
        by dsimp [xm]; linarith [hlt]⟩
    exact quasiDeriv_ne_zero_of_eq_zero h hu ⟨hx₁.1.trans hxm.1, hxm.2.trans hx₂.2⟩
      (Complex.ofReal_eq_zero.mp (heq0 hxm)) (Complex.ofReal_eq_zero.mp (heq1 hxm))
  have hu_sol₁₂ : IsSLQuasiSol x₁ x₂ p q r (fun t ↦ (u₀ t : ℂ)) (fun t ↦ (u₁ t : ℂ))
      (((lam : ℂ) • u_lp : SLHilbert x₁ x₂ r) : ℝ → ℂ) := by
    refine (hu.1.mono hx₁.1.le hx₂.2.le).congr_rhs h₁₂ ?_
    filter_upwards [Lp.coeFn_smul (lam : ℂ) u_lp, hu_mem.coeFn_toLp] with t hsm ht
    rw [hsm, Pi.smul_apply, smul_eq_mul, ht]
  have hu_max : u_lp ∈ (slMaxOp h₁₂).domain :=
    (mem_slMaxOp_domain_iff h₁₂ u_lp).mpr
      ⟨_, _, (lam : ℂ) • u_lp, hu_sol₁₂, hu_mem.coeFn_toLp.symm⟩
  let u_max : (slMaxOp h₁₂).domain := ⟨u_lp, hu_max⟩
  have hu_act : slMaxOp h₁₂ u_max = (lam : ℂ) • u_lp :=
    slMaxOp_apply_eq_of_isSLQuasiSol h₁₂ hu_sol₁₂ hu_mem.coeFn_toLp.symm
  have hu_rep := eqOn_slMaxRep_of_isSLQuasiSol h₁₂ (g := u_max) hu_sol₁₂ hu_mem.coeFn_toLp.symm
  have hu_orth : ∀ y : S.domain, ⟪u_lp, S y - (lam : ℂ) • (y : SLHilbert x₁ x₂ r)⟫_ℂ = 0 :=
    fun y ↦ by
      have hy_max : (y : SLHilbert x₁ x₂ r) ∈ (slMaxOp h₁₂).domain := hS_le_max.1 y.2
      let y_max : (slMaxOp h₁₂).domain := ⟨(y : SLHilbert x₁ x₂ r), hy_max⟩
      obtain ⟨Y₀, Y₁, hY_qd, hY0, hY1, hYx₁, hYx₂⟩ := hS_zero y hy_max
      have hgr := green_eq_of_zero_endpoints_subinterval hx₁ hx₂ h₁₂ u_max y_max
        hu.1.1.1 hu.1.1.2.1 hY_qd.1 hY_qd.2.1 hu_rep.1.symm hu_rep.2.1.symm hY0 hY1
        (by simp [hu₁]) (by simp [hu₂]) hYx₁ hYx₂
      have hy_act : S y = slMaxOp h₁₂ y_max :=
        hS_le_max.2 (x := y) (y := y_max) rfl
      rw [inner_sub_right, hy_act, ← hgr, hu_act, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, sub_self]
  obtain ⟨hu_adj, hu_eq⟩ :=
    (LinearPMap.forall_inner_sub_smul_eq_zero_iff hS_dense lam u_lp).mp hu_orth
  have hu_S : u_lp ∈ S.domain := (le_of_eq hS_sa).1 hu_adj
  have h1 : S ⟨u_lp, hu_S⟩ = S† ⟨u_lp, hu_adj⟩ :=
    (le_of_eq hS_sa.symm).2 (x := ⟨u_lp, hu_S⟩) (y := ⟨u_lp, hu_adj⟩) rfl
  exact ⟨u_lp, hu_ne_zero, hu_S, h1.trans hu_eq⟩

/-- **Disconjugacy at and below a lower bound of `T_min`.** If `(slMinOp h).HasLowerBound lam₀`
and `lam ≤ lam₀`, no nontrivial real solution of `(τ - lam) u = 0` has two distinct zeros in
`openInterval a b`. -/
theorem no_two_zeros_of_hasLowerBound_slMinOp (h : Hypothesis2_1 a b p q r) {lam₀ lam : ℝ}
    (hmin : (slMinOp h).HasLowerBound lam₀) (hlam : lam ≤ lam₀) {u₀ u₁ : ℝ → ℝ}
    (hu : IsRealSLHomSol a b p q r lam u₀ u₁) {x₁ x₂ : ℝ}
    (hx₁ : x₁ ∈ openInterval a b) (hx₂ : x₂ ∈ openInterval a b) (hlt : x₁ < x₂)
    (hu₁ : u₀ x₁ = 0) (hu₂ : u₀ x₂ = 0) : False := by
  have h₁₂ : Hypothesis2_1 x₁ x₂ p q r := h.mono (EReal.coe_lt_coe_iff.mpr hlt) hx₁.1.le hx₂.2.le
  have hbound₁₂ : (slPreminOp h₁₂).HasLowerBound lam₀ :=
    (hasLowerBound_slMinOp_iff_slPreminOp h₁₂ lam₀).mp
      (hasLowerBound_slMinOp_mono h h₁₂ hx₁.1.le hx₂.2.le hmin)
  have hTF_lb := LinearPMap.hasLowerBound_friedrichsExtension
    (slPreminOp h₁₂) (dense_slPreminOp_domain h₁₂) (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂
  obtain ⟨u_lp, hu_ne_zero, hu_TF, hTF_u⟩ := mem_selfAdjoint_sub_slMaxOp_of_zero_endpoints
    h hu hx₁ hx₂ hlt hu₁ hu₂ h₁₂
    (LinearPMap.isSelfAdjoint_friedrichsExtension
      (slPreminOp h₁₂) (dense_slPreminOp_domain h₁₂) (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂)
    (LinearPMap.dense_friedrichsExtension_domain
      (slPreminOp h₁₂) (dense_slPreminOp_domain h₁₂) (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂)
    (le_trans ((slPreminOp h₁₂).friedrichsExtension_le_adjoint
      (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂) (le_of_eq (adjoint_slPreminOp h₁₂)))
    (friedrichs_zero_endpoints_subinterval h hx₁ hx₂ hlt h₁₂ hbound₁₂)
  have hlam_eq : lam = lam₀ := by
    have hlb_u := hTF_lb ⟨u_lp, hu_TF⟩
    rw [hTF_u, Subtype.coe_mk, inner_smul_right, RCLike.re_to_complex, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hlb_u
    have hn : (⟪u_lp, u_lp⟫_ℂ).re = ‖u_lp‖ ^ 2 := by
      simpa [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) u_lp).symm
    rw [hn] at hlb_u
    exact le_antisymm hlam
      (le_of_mul_le_mul_right hlb_u (sq_pos_of_pos (norm_pos_iff.mpr hu_ne_zero)))
  subst hlam_eq
  obtain ⟨x₃, hx₃⟩ := nonempty_openInterval hx₂.2
  have hx₂x₃ : x₂ < x₃ := EReal.coe_lt_coe_iff.mp hx₃.1
  have h₁₃ : Hypothesis2_1 x₁ x₃ p q r :=
    h.mono (EReal.coe_lt_coe_iff.mpr (hlt.trans hx₂x₃)) hx₁.1.le hx₃.2.le
  have hbound₁₃ : (slPreminOp h₁₃).HasLowerBound lam :=
    (hasLowerBound_slMinOp_iff_slPreminOp h₁₃ lam).mp
      (hasLowerBound_slMinOp_mono h h₁₃ hx₁.1.le hx₃.2.le hmin)
  obtain ⟨g, hg_lim, hg_qform, _⟩ := LinearPMap.exists_seq_tendsto_energy_friedrichsExtension
    (slPreminOp h₁₂) (dense_slPreminOp_domain h₁₂) (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂
    ⟨u_lp, hu_TF⟩
  choose G hG_val hG_op _ _ using fun n ↦
    extHilbert_mem_slPreminOp h₁₃ h₁₂ le_rfl (EReal.coe_le_coe_iff.mpr hx₂x₃.le) (g n)
  let ι := extHilbert (a := (x₁ : EReal)) (b := (x₃ : EReal)) (r := r) le_rfl
    (EReal.coe_le_coe_iff.mpr hx₂x₃.le)
  let w : SLHilbert x₁ x₃ r := ι u_lp
  have hG_lim : Tendsto (fun n ↦ (G n : SLHilbert x₁ x₃ r)) atTop (𝓝 w) :=
    (ι.continuous.tendsto u_lp |>.comp hg_lim).congr fun n ↦ (hG_val n).symm
  have hG_energy0 : Tendsto (fun n ↦ (⟪(G n : SLHilbert x₁ x₃ r),
      slPreminOp h₁₃ (G n) - (lam : ℂ) • (G n : SLHilbert x₁ x₃ r)⟫_ℂ).re) atTop (𝓝 0) := by
    have hlim_u : RCLike.re ⟪(⟨u_lp, hu_TF⟩ : ((slPreminOp h₁₂).friedrichsExtension
        (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂).domain).1,
        (slPreminOp h₁₂).friedrichsExtension
          (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂ ⟨u_lp, hu_TF⟩⟫_ℂ -
        lam * ‖(⟨u_lp, hu_TF⟩ : ((slPreminOp h₁₂).friedrichsExtension
          (slPreminOp_isFormalAdjoint h₁₂) hbound₁₂).domain).1‖ ^ 2 = 0 := by
      rw [hTF_u, Subtype.coe_mk, inner_smul_right, RCLike.re_to_complex, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex, sub_self]
    have ht := hg_qform.sub (((hg_lim.norm).pow 2).const_mul lam)
    rw [hlim_u] at ht
    refine ht.congr fun n ↦ ?_
    rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.re_ofReal_mul, hG_val n,
      hG_op n, ι.inner_map_map, ι.inner_map_map, RCLike.re_to_complex,
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex]
  have hw_orth : ∀ φ : (slPreminOp h₁₃).domain,
      ⟪w, slPreminOp h₁₃ φ - (lam : ℂ) • (φ : SLHilbert x₁ x₃ r)⟫_ℂ = 0 :=
    inner_sub_smul_eq_zero_of_tendsto_energy_zero (slPreminOp_isFormalAdjoint h₁₃) hbound₁₃
      hG_lim hG_energy0
  obtain ⟨hw_adj, hw_eq⟩ :=
    (LinearPMap.forall_inner_sub_smul_eq_zero_iff (dense_slPreminOp_domain h₁₃) lam w).mp hw_orth
  have hw_max : w ∈ (slMaxOp h₁₃).domain := (le_of_eq (adjoint_slPreminOp h₁₃)).1 hw_adj
  let w_max : (slMaxOp h₁₃).domain := ⟨w, hw_max⟩
  have hw_act : slMaxOp h₁₃ w_max = (lam : ℂ) • w :=
    ((le_of_eq (adjoint_slPreminOp h₁₃).symm).2 rfl).trans hw_eq
  have hw_sol : IsSLQuasiSol x₁ x₃ p q r (slMaxRep0 h₁₃ w_max) (slMaxRep1 h₁₃ w_max)
      (fun t ↦ (lam : ℂ) * slMaxRep0 h₁₃ w_max t) := by
    refine (isSLQuasiSol_slMaxRep h₁₃ w_max).congr_rhs h₁₃ ?_
    filter_upwards [Lp.coeFn_smul (lam : ℂ) w, slMaxRep0_ae_eq h₁₃ w_max] with t hsm ht0
    rw [hw_act, hsm, Pi.smul_apply, smul_eq_mul, ht0]
  have hx₂_13 : x₂ ∈ openInterval (x₁ : EReal) x₃ := by
    rw [openInterval_coe_coe, mem_Ioo]; exact ⟨hlt, hx₂x₃⟩
  have h₂₃ : Hypothesis2_1 x₂ x₃ p q r :=
    h₁₃.mono (EReal.coe_lt_coe_iff.mpr hx₂x₃) hx₂_13.1.le le_rfl
  have hae_w23 : slMaxRep0 h₁₃ w_max =ᵐ[slMeasure x₂ x₃ r] fun _ ↦ (0 : ℂ) := by
    change ∀ᵐ t ∂slMeasure x₂ x₃ r, slMaxRep0 h₁₃ w_max t = 0
    rw [← slMeasure_restrict_subinterval (a := (x₁ : EReal)) (b := (x₃ : EReal))
      hx₂_13.1.le le_rfl, ae_restrict_iff' (MeasurableSet.openInterval x₂ x₃)]
    filter_upwards [slMaxRep0_ae_eq h₁₃ w_max,
      coeFn_extHilbert (a := (x₁ : EReal)) (b := (x₃ : EReal)) (r := r) le_rfl
        (EReal.coe_le_coe_iff.mpr hx₂x₃.le) u_lp] with t hrep hext ht23
    rw [hrep, hext, Set.indicator_of_notMem]
    intro ht12; exact lt_irrefl x₂ ((EReal.coe_lt_coe_iff.mp ht23.1).trans
      (EReal.coe_lt_coe_iff.mp ht12.2))
  obtain ⟨hw0_23, hw1_23⟩ := (hw_sol.mono hx₂_13.1.le le_rfl).1.eqOn_of_ae_eq h₂₃
    (IsQuasiDiffPair.zero x₂ x₃ p) hae_w23
  let xr : ℝ := (x₂ + x₃) / 2
  have hxr_23 : xr ∈ openInterval (x₂ : EReal) x₃ := by
    rw [openInterval_coe_coe, mem_Ioo]; dsimp [xr]; constructor <;> linarith
  have hxr_13 : xr ∈ openInterval (x₁ : EReal) x₃ := ⟨hx₂_13.1.trans hxr_23.1, hxr_23.2⟩
  have h0_hom : IsSLQuasiSol x₁ x₃ p q r (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ (lam : ℂ) * 0) := by
    simpa only [mul_zero] using IsSLQuasiSol.zero x₁ x₃ p q r
  have heq_w := eqOn_slHomSol_of_isSLQuasiSol h₁₃ (lam : ℂ) hxr_13 hw_sol
    (α₀ := 0) (α₁ := 0) (hw0_23 hxr_23) (hw1_23 hxr_23)
  have heq_0 := eqOn_slHomSol_of_isSLQuasiSol h₁₃ (lam : ℂ) hxr_13 h0_hom
    (α₀ := 0) (α₁ := 0) rfl rfl
  have hw_eq_zero : w = 0 := Lp.ext <| by
    have hae_m : ∀ᵐ t ∂slMeasure x₁ x₃ r, t ∈ openInterval (x₁ : EReal) x₃ := by
      rw [ae_slMeasure_eq h₁₃]; exact ae_restrict_mem (MeasurableSet.openInterval x₁ x₃)
    filter_upwards [hae_m, (slMaxRep0_ae_eq h₁₃ w_max).symm,
      Lp.coeFn_zero ℂ 2 (slMeasure x₁ x₃ r)] with t ht hrep h0t
    rw [hrep, h0t]; exact (heq_w.1 ht).trans (heq_0.1 ht).symm
  have hnorm0 : ‖u_lp‖ = 0 := by rw [← ι.norm_map u_lp, show ι u_lp = 0 from hw_eq_zero, norm_zero]
  exact hu_ne_zero (norm_eq_zero.mp hnorm0)

/-- Existence of a normalized left-endpoint principal/nonprincipal pair on `(a, c]` for every
`lam ≤ lam₀` when `(slMinOp h).HasLowerBound lam₀`. -/
theorem exists_principalNonprincipalPairLeft_of_hasLowerBound (h : Hypothesis2_1 a b p q r)
    {lam₀ c lam : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀) (hc : c ∈ openInterval a b)
    (hlam : lam ≤ lam₀) :
    ∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
      IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁ := by
  obtain ⟨c₁, hc₁⟩ := nonempty_openInterval hc.2
  have hc₁_ab : c₁ ∈ openInterval a b := ⟨hc.1.trans hc₁.1, hc₁.2⟩
  obtain ⟨w₀, w₁, hw, hwc₁, _⟩ := exists_realSLHomSol_initial h lam hc₁_ab
    (α₀ := 0) (α₁ := -1) (Or.inr (by norm_num))
  exact exists_principalNonprincipalPairLeft_of_nonvanishing h hc hw fun x hx hxc hw0 ↦
    no_two_zeros_of_hasLowerBound_slMinOp h hmin hlam hw hx hc₁_ab
      (hxc.trans_lt (EReal.coe_lt_coe_iff.mp hc₁.1)) hw0 hwc₁

/-- Existence of a normalized right-endpoint principal/nonprincipal pair on `[d, b)` for every
`lam ≤ lam₀` when `(slMinOp h).HasLowerBound lam₀`. -/
theorem exists_principalNonprincipalPairRight_of_hasLowerBound (h : Hypothesis2_1 a b p q r)
    {lam₀ d lam : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀) (hd : d ∈ openInterval a b)
    (hlam : lam ≤ lam₀) :
    ∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
      IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁ := by
  obtain ⟨d₁, hd₁⟩ := nonempty_openInterval hd.1
  have hd₁_ab : d₁ ∈ openInterval a b := ⟨hd₁.1, hd₁.2.trans hd.2⟩
  obtain ⟨w₀, w₁, hw, hwd₁, _⟩ := exists_realSLHomSol_initial h lam hd₁_ab
    (α₀ := 0) (α₁ := 1) (Or.inr one_ne_zero)
  exact exists_principalNonprincipalPairRight_of_nonvanishing h hd hw fun x hx hdx hw0 ↦
    no_two_zeros_of_hasLowerBound_slMinOp h hmin hlam hw hd₁_ab hx
      ((EReal.coe_lt_coe_iff.mp hd₁.2).trans_le hdx) hwd₁ hw0

/-- Simultaneous existence of normalized left and right principal/nonprincipal solution pairs for
every `lam ≤ lam₀` when `(slMinOp h).HasLowerBound lam₀`. -/
theorem exists_principalNonprincipalPair_of_hasLowerBound (h : Hypothesis2_1 a b p q r)
    {lam₀ c d lam : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀) (hc : c ∈ openInterval a b)
    (hd : d ∈ openInterval a b) (hlam : lam ≤ lam₀) :
    (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
      IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) ∧
    (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
      IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁) :=
  ⟨exists_principalNonprincipalPairLeft_of_hasLowerBound h hmin hc hlam,
    exists_principalNonprincipalPairRight_of_hasLowerBound h hmin hd hlam⟩

/-- Pure `o`-asymptotic characterization of left principal solutions at `lam ≤ lam₀` when
`(slMinOp h).HasLowerBound lam₀`. -/
theorem isPrincipalAtLeft_iff_forall_isLittleO_of_hasLowerBound (h : Hypothesis2_1 a b p q r)
    {lam₀ lam : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀) (hlam : lam ≤ lam₀)
    {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    IsPrincipalAtLeft a b p q r lam u₀ u₁ ↔
      ∀ v₀ v₁ : ℝ → ℝ, IsNonprincipalAtLeft a b p q r lam v₀ v₁ → u₀ =o[rightFilter a] v₀ := by
  rw [isPrincipalAtLeft_iff_forall_isLittleO h hu]
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  obtain ⟨_, _, uHat₀, uHat₁, hp⟩ :=
    exists_principalNonprincipalPairLeft_of_hasLowerBound h hmin hc hlam
  exact and_iff_right ⟨uHat₀, uHat₁, hp.isNonprincipalAtLeft hc⟩

/-- Pure `o`-asymptotic characterization of right principal solutions at `lam ≤ lam₀` when
`(slMinOp h).HasLowerBound lam₀`. -/
theorem isPrincipalAtRight_iff_forall_isLittleO_of_hasLowerBound (h : Hypothesis2_1 a b p q r)
    {lam₀ lam : ℝ} (hmin : (slMinOp h).HasLowerBound lam₀) (hlam : lam ≤ lam₀)
    {u₀ u₁ : ℝ → ℝ} (hu : IsRealSLHomSol a b p q r lam u₀ u₁) :
    IsPrincipalAtRight a b p q r lam u₀ u₁ ↔
      ∀ v₀ v₁ : ℝ → ℝ, IsNonprincipalAtRight a b p q r lam v₀ v₁ → u₀ =o[leftFilter b] v₀ := by
  rw [isPrincipalAtRight_iff_forall_isLittleO h hu]
  obtain ⟨d, hd⟩ := nonempty_openInterval h.lt
  obtain ⟨_, _, uHat₀, uHat₁, hp⟩ :=
    exists_principalNonprincipalPairRight_of_hasLowerBound h hmin hd hlam
  exact and_iff_right ⟨uHat₀, uHat₁, hp.isNonprincipalAtRight hd⟩

/-! ### 3. Picone's Inequality and Equivalence of Semiboundedness and Nonoscillation -/

private lemma exists_nonvanishing_of_isNonoscillatory_left (h : Hypothesis2_1 a b p q r)
    {c lam : ℝ} (hc : c ∈ openInterval a b) (hno : IsNonoscillatoryAtLeft a b p q r c lam) :
    ∃ c' ∈ openInterval a b, ∃ v₀ v₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam v₀ v₁ ∧
      ∀ x ∈ openInterval a b, x ≤ c' → v₀ x ≠ 0 := by
  obtain ⟨v₀, v₁, hv, _, _⟩ := exists_realSLHomSol_initial h lam hc
    (α₀ := 1) (α₁ := 0) (Or.inl one_ne_zero)
  have hfin := hno v₀ v₁ hv
  by_cases hne : {x ∈ openInterval a c | v₀ x = 0}.Nonempty
  · let s := hfin.toFinset
    have hs_ne : s.Nonempty := hfin.toFinset_nonempty.mpr hne
    let m : ℝ := s.min' hs_ne
    have hm_mem : m ∈ {x ∈ openInterval a c | v₀ x = 0} := hfin.mem_toFinset.mp (s.min'_mem hs_ne)
    obtain ⟨c', hc'⟩ := nonempty_openInterval hm_mem.1.1
    refine ⟨c', ⟨hc'.1, (hc'.2.trans hm_mem.1.2).trans hc.2⟩, v₀, v₁, hv, fun x hx hxc' hv0 ↦ ?_⟩
    have hx_ac : x ∈ openInterval a c :=
      ⟨hx.1, ((EReal.coe_le_coe_iff.mpr hxc').trans_lt hc'.2).trans hm_mem.1.2⟩
    have hm_le : m ≤ x := s.min'_le x (hfin.mem_toFinset.mpr ⟨hx_ac, hv0⟩)
    exact (EReal.coe_lt_coe_iff.mp hc'.2).not_ge (hm_le.trans hxc')
  · obtain ⟨c', hc'⟩ := nonempty_openInterval hc.1
    refine ⟨c', ⟨hc'.1, hc'.2.trans hc.2⟩, v₀, v₁, hv, fun x hx hxc' hv0 ↦ hne ⟨x, ⟨hx.1,
      (EReal.coe_le_coe_iff.mpr hxc').trans_lt hc'.2⟩, hv0⟩⟩

private lemma exists_nonvanishing_of_isNonoscillatory_right (h : Hypothesis2_1 a b p q r)
    {d lam : ℝ} (hd : d ∈ openInterval a b) (hno : IsNonoscillatoryAtRight a b p q r d lam) :
    ∃ d' ∈ openInterval a b, ∃ v₀ v₁ : ℝ → ℝ, IsRealSLHomSol a b p q r lam v₀ v₁ ∧
      ∀ x ∈ openInterval a b, d' ≤ x → v₀ x ≠ 0 := by
  obtain ⟨c', hc', v₀, v₁, hv, hne⟩ := exists_nonvanishing_of_isNonoscillatory_left h.reflect
    (neg_mem_openInterval_symm hd) ((isNonoscillatoryAtRight_iff_reflect h d lam).mp hno)
  refine ⟨-c', neg_mem_openInterval hc', fun x ↦ v₀ (-x), fun x ↦ -v₁ (-x),
    by simpa only [neg_neg] using hv.reflect h.reflect, fun x hx hdx ↦ ?_⟩
  exact hne (-x) (neg_mem_openInterval_symm hx) (neg_le.mp hdx)

private lemma picone_ineq_Icc (h : Hypothesis2_1 a b p q r) {lam : ℝ} {v₀ v₁ : ℝ → ℝ}
    (hv : IsRealSLHomSol a b p q r lam v₀ v₁) {g₀ g₁ : ℝ → ℂ}
    (hg : IsQuasiDiffPair a b p g₀ g₁) {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ openInterval a b)
    (hs₂ : s₂ ∈ openInterval a b) (hle : s₁ ≤ s₂) (hv_ne : ∀ t ∈ Set.Icc s₁ s₂, v₀ t ≠ 0) :
    ‖g₀ s₂‖ ^ 2 * (v₁ s₂ / v₀ s₂) - ‖g₀ s₁‖ ^ 2 * (v₁ s₁ / v₀ s₁) ≤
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
  let N_fn : ℝ → ℂ := fun t ↦ conj (g₀ t) * g₀ t
  let Q_fn : ℝ → ℂ := fun t ↦ (v₁ t : ℂ) / (v₀ t : ℂ)
  let W_fn : ℝ → ℂ := fun t ↦ N_fn t * Q_fn t
  have hN_ac : AbsolutelyContinuousOnInterval N_fn s₁ s₂ :=
    (hdg₀c.1.smul hdg₀.1).congr fun _ _ ↦ rfl
  have hQ_ac : AbsolutelyContinuousOnInterval Q_fn s₁ s₂ :=
    hdv₁.1.div (K := ℂ) hdv₀.1 fun t ht ↦
      Complex.ofReal_ne_zero.mpr (hv_ne t (uIcc_of_le hle ▸ ht))
  have hW_ac : AbsolutelyContinuousOnInterval W_fn s₁ s₂ :=
    (hN_ac.smul hQ_ac).congr fun _ _ ↦ rfl
  let ξ_fn : ℝ → ℂ := fun t ↦ g₁ t - ((v₁ t / v₀ t : ℝ) : ℂ) * g₀ t
  let P_fn : ℝ → ℝ := fun t ↦
    (p t)⁻¹ * (‖g₁ t‖ ^ 2 - ‖ξ_fn t‖ ^ 2) + (q t - lam * r t) * ‖g₀ t‖ ^ 2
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
        (g₁ t - ((v₁ t / v₀ t : ℝ) : ℂ) * g₀ t) = (‖ξ_fn t‖ ^ 2 : ℂ) := by
      simpa [ξ_fn] using Complex.conj_mul' (ξ_fn t)
    dsimp only [N_fn, Q_fn, P_fn, Pi.mul_apply, Pi.div_apply]
    push_cast
    rw [← hc0, ← hc1, ← hcξ]
    push_cast
    field_simp [hv₀_ne_C]
    ring
  have hibp := hW_ac.integral_eq_sub_of_ae_hasDerivAt hder
  have hW_val : ∀ t, W_fn t = ((‖g₀ t‖ ^ 2 * (v₁ t / v₀ t) : ℝ) : ℂ) := fun t ↦ by
    dsimp [W_fn, N_fn, Q_fn]; rw [Complex.conj_mul']; push_cast; rfl
  rw [hW_val s₂, hW_val s₁, ← Complex.ofReal_sub, intervalIntegral.integral_ofReal] at hibp
  have hibp_re : ∫ t in s₁..s₂, P_fn t =
      ‖g₀ s₂‖ ^ 2 * (v₁ s₂ / v₀ s₂) - ‖g₀ s₁‖ ^ 2 * (v₁ s₁ / v₀ s₁) :=
    Complex.ofReal_injective hibp
  rw [← hibp_re]
  have hξ_cont : ContinuousOn ξ_fn (Set.Icc s₁ s₂) :=
    (hg.2.1.mono hsub).sub ((Complex.continuous_ofReal.comp_continuousOn
      ((hv.continuousOn.2.mono hsub).div (hv.continuousOn.1.mono hsub) hv_ne)).mul
        (hg.1.mono hsub))
  have hi_P : IntervalIntegrable P_fn volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr <|
      (integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hs₂)
        (f := fun t ↦ ‖g₁ t‖ ^ 2 - ‖ξ_fn t‖ ^ 2)
        (((continuous_norm.comp_continuousOn (hg.2.1.mono hsub)).pow 2).sub
          ((continuous_norm.comp_continuousOn hξ_cont).pow 2))).add
        (integrableOn_mul_cont_Icc hqr_i (f := fun t ↦ ‖g₀ t‖ ^ 2)
          ((continuous_norm.comp_continuousOn (hg.1.mono hsub)).pow 2))
  have hi_R : IntervalIntegrable
      (fun t ↦ (p t)⁻¹ * ‖g₁ t‖ ^ 2 + (q t - lam * r t) * ‖g₀ t‖ ^ 2) volume s₁ s₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle).mpr <|
      (integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hs₂) (f := fun t ↦ ‖g₁ t‖ ^ 2)
        ((continuous_norm.comp_continuousOn (hg.2.1.mono hsub)).pow 2)).add
        (integrableOn_mul_cont_Icc hqr_i (f := fun t ↦ ‖g₀ t‖ ^ 2)
          ((continuous_norm.comp_continuousOn (hg.1.mono hsub)).pow 2))
  refine intervalIntegral.integral_mono_ae_restrict hle hi_P hi_R ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub h.ae_p_pos] with t hpt
  dsimp only [P_fn]; nlinarith [inv_pos.mpr hpt, sq_nonneg ‖ξ_fn t‖]

private lemma picone_gluing_bound (h : Hypothesis2_1 a b p q r) {lam₁ c' d' α β C_mid : ℝ}
    {vL₀ vL₁ vR₀ vR₁ : ℝ → ℝ} (hvL : IsRealSLHomSol a b p q r lam₁ vL₀ vL₁)
    (hvR : IsRealSLHomSol a b p q r lam₁ vR₀ vR₁)
    (hc' : c' ∈ openInterval a b) (hd' : d' ∈ openInterval a b) (hc'd' : c' < d')
    (hvL_c' : ∀ x ∈ openInterval a b, x ≤ c' → vL₀ x ≠ 0)
    (hvR_d' : ∀ x ∈ openInterval a b, d' ≤ x → vR₀ x ≠ 0)
    (hα_gt : c' < α) (hα_le : α ≤ d') (hβ_ge : c' ≤ β) (hβ_lt : β < d')
    (hα_bd : |vL₁ c' / vL₀ c'| * (2 * ∫ u in c'..α, (p u)⁻¹) ≤ 1 / 4)
    (hβ_bd : |vR₁ d' / vR₀ d'| * (2 * ∫ u in β..d', (p u)⁻¹) ≤ 1 / 4)
    (hCmid_nn : 0 ≤ C_mid)
    (hform_mid : ∀ {g₀ g₁ : ℝ → ℂ}, IsQuasiDiffPair a b p g₀ g₁ →
      (∫ t in c'..d', |q t - lam₁ * r t| * ‖g₀ t‖ ^ 2) ≤
        (1 / 2) * (∫ t in c'..d', (p t)⁻¹ * ‖g₁ t‖ ^ 2) +
          C_mid * ∫ t in c'..d', r t * ‖g₀ t‖ ^ 2)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ openInterval a b) (hs₂ : s₂ ∈ openInterval a b)
    (hs₁c' : s₁ < c') (hd's₂ : d' < s₂) {g₀ g₁ : ℝ → ℂ} (hqdG : IsQuasiDiffPair a b p g₀ g₁)
    (hg₀_s₁ : g₀ s₁ = 0) (hg₀_s₂ : g₀ s₂ = 0) :
    let K_L := |vL₁ c' / vL₀ c'|; let K_R := |vR₁ d' / vR₀ d'|
    let C_tot := C_mid + K_L * (2 / ∫ s in c'..α, r s) + K_R * (2 / ∫ s in β..d', r s)
    (lam₁ - C_tot) * (∫ t in s₁..s₂, r t * ‖g₀ t‖ ^ 2) ≤
      ∫ t in s₁..s₂, ((p t)⁻¹ * ‖g₁ t‖ ^ 2 + q t * ‖g₀ t‖ ^ 2) := by
  intro K_L K_R C_tot
  have hs₁s₂ : s₁ < s₂ := hs₁c'.trans (hc'd'.trans hd's₂)
  have hα_ab : α ∈ openInterval a b := Icc_subset_openInterval hc' hd' ⟨hα_gt.le, hα_le⟩
  have hβ_ab : β ∈ openInterval a b := Icc_subset_openInterval hc' hd' ⟨hβ_ge, hβ_lt.le⟩
  let C_L : ℝ := K_L * (2 / ∫ s in c'..α, r s)
  let C_R : ℝ := K_R * (2 / ∫ s in β..d', r s)
  have hCL_nn : 0 ≤ C_L := mul_nonneg (abs_nonneg _)
    (div_nonneg zero_le_two (integral_r_pos h hc' hα_ab hα_gt).le)
  have hCR_nn : 0 ≤ C_R := mul_nonneg (abs_nonneg _)
    (div_nonneg zero_le_two (integral_r_pos h hβ_ab hd' hβ_lt).le)
  have hCtot_nn : 0 ≤ C_tot := add_nonneg (add_nonneg hCmid_nn hCL_nn) hCR_nn
  have hsub_tot := Icc_subset_openInterval hs₁ hs₂
  have hp_cc := integrableOn_mul_cont_Icc (h.integrableOn_inv_p_Icc hs₁ hs₂)
    (f := fun t ↦ ‖g₁ t‖ ^ 2) ((continuous_norm.comp_continuousOn (hqdG.2.1.mono hsub_tot)).pow 2)
  have hq_cc := integrableOn_mul_cont_Icc (h.integrableOn_q_Icc hs₁ hs₂)
    (f := fun t ↦ ‖g₀ t‖ ^ 2) ((continuous_norm.comp_continuousOn (hqdG.1.mono hsub_tot)).pow 2)
  have hr_cc := integrableOn_mul_cont_Icc (h.integrableOn_r_Icc hs₁ hs₂)
    (f := fun t ↦ ‖g₀ t‖ ^ 2) ((continuous_norm.comp_continuousOn (hqdG.1.mono hsub_tot)).pow 2)
  let F_fn : ℝ → ℝ := fun t ↦ (p t)⁻¹ * ‖g₁ t‖ ^ 2 + (q t - lam₁ * r t) * ‖g₀ t‖ ^ 2
  have hF_cc : IntegrableOn F_fn (Set.Icc s₁ s₂) volume :=
    (hp_cc.add (hq_cc.sub (hr_cc.const_mul lam₁))).congr_fun
      (fun t _ ↦ by dsimp only [F_fn, Pi.add_apply, Pi.sub_apply]; ring) measurableSet_Icc
  have hF_int : ∀ {u v : ℝ}, s₁ ≤ u → u ≤ v → v ≤ s₂ → IntervalIntegrable F_fn volume u v :=
    fun hu huv hv ↦ (intervalIntegrable_iff_integrableOn_Icc_of_le huv).mpr
      (hF_cc.mono_set (Icc_subset_Icc hu hv))
  have hform_eq : (∫ t in s₁..s₂, ((p t)⁻¹ * ‖g₁ t‖ ^ 2 + q t * ‖g₀ t‖ ^ 2)) -
      lam₁ * (∫ t in s₁..s₂, r t * ‖g₀ t‖ ^ 2) = ∫ t in s₁..s₂, F_fn t := by
    have hi1 : IntervalIntegrable (fun t ↦ (p t)⁻¹ * ‖g₁ t‖ ^ 2 + q t * ‖g₀ t‖ ^ 2)
        volume s₁ s₂ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs₁s₂.le).mpr (hp_cc.add hq_cc)
    have hi2 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hs₁s₂.le).mpr hr_cc).const_mul lam₁
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
    exact intervalIntegral.integral_congr fun t _ ↦ by dsimp only [F_fn]; ring
  have hsplit : ∫ t in s₁..s₂, F_fn t =
      (∫ t in s₁..c', F_fn t) + (∫ t in c'..d', F_fn t) + ∫ t in d'..s₂, F_fn t := by
    rw [intervalIntegral.integral_add_adjacent_intervals
        (hF_int le_rfl hs₁c'.le (hc'd'.trans hd's₂).le) (hF_int hs₁c'.le hc'd'.le hd's₂.le),
      intervalIntegral.integral_add_adjacent_intervals
        (hF_int le_rfl (hs₁c'.trans hc'd').le hd's₂.le)
        (hF_int (hs₁c'.trans hc'd').le hd's₂.le le_rfl)]
  have hpic_L : -K_L * ‖g₀ c'‖ ^ 2 ≤ ∫ t in s₁..c', F_fn t := by
    have hpL := picone_ineq_Icc h hvL hqdG hs₁ hc' hs₁c'.le
      fun t ht ↦ hvL_c' t (Icc_subset_openInterval hs₁ hc' ht) ht.2
    rw [hg₀_s₁, norm_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at hpL
    have hge : -K_L * ‖g₀ c'‖ ^ 2 ≤ ‖g₀ c'‖ ^ 2 * (vL₁ c' / vL₀ c') := by
      dsimp only [K_L]; nlinarith [neg_abs_le (vL₁ c' / vL₀ c'), sq_nonneg ‖g₀ c'‖]
    exact hge.trans hpL
  have hpic_R : -K_R * ‖g₀ d'‖ ^ 2 ≤ ∫ t in d'..s₂, F_fn t := by
    have hpR := picone_ineq_Icc h hvR hqdG hd' hs₂ hd's₂.le
      fun t ht ↦ hvR_d' t (Icc_subset_openInterval hd' hs₂ ht) ht.1
    rw [hg₀_s₂, norm_zero, zero_pow two_ne_zero, zero_mul, zero_sub] at hpR
    have hge : -K_R * ‖g₀ d'‖ ^ 2 ≤ -(‖g₀ d'‖ ^ 2 * (vR₁ d' / vR₀ d')) := by
      dsimp only [K_R]; nlinarith [le_abs_self (vR₁ d' / vR₀ d'), sq_nonneg ‖g₀ d'‖]
    exact hge.trans hpR
  have hhr_pos : ∀ᵐ t ∂volume.restrict (Set.Icc s₁ s₂), 0 ≤ r t * ‖g₀ t‖ ^ 2 :=
    (ae_restrict_of_ae_restrict_of_subset hsub_tot h.ae_r_pos).mono fun _ hrt ↦
      mul_nonneg hrt.le (sq_nonneg _)
  have hhp_pos : ∀ᵐ t ∂volume.restrict (Set.Icc s₁ s₂), 0 ≤ (p t)⁻¹ * ‖g₁ t‖ ^ 2 :=
    (ae_restrict_of_ae_restrict_of_subset hsub_tot h.ae_p_pos).mono fun _ hpt ↦
      mul_nonneg (inv_pos.mpr hpt).le (sq_nonneg _)
  have hbd_c' : K_L * ‖g₀ c'‖ ^ 2 ≤ C_L * (∫ t in c'..d', r t * ‖g₀ t‖ ^ 2) +
      (1 / 4) * ∫ t in c'..d', (p t)⁻¹ * ‖g₁ t‖ ^ 2 := by
    have hns := mul_le_mul_of_nonneg_left
      (norm_sq_le_on_Icc_of_isQuasiDiffPair h hqdG hc' hα_ab hα_gt (left_mem_Icc.mpr hα_gt.le))
      (abs_nonneg (vL₁ c' / vL₀ c'))
    have hr_sub := intervalIntegral_mono_subinterval le_rfl hα_gt.le hα_le
      (hr_cc.mono_set (Icc_subset_Icc hs₁c'.le hd's₂.le))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs₁c'.le hd's₂.le) hhr_pos)
    have hp_sub := intervalIntegral_mono_subinterval le_rfl hα_gt.le hα_le
      (hp_cc.mono_set (Icc_subset_Icc hs₁c'.le hd's₂.le))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs₁c'.le hd's₂.le) hhp_pos)
    have hp_nn : 0 ≤ ∫ t in c'..d', (p t)⁻¹ * ‖g₁ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_ae_restrict hc'd'.le
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs₁c'.le hd's₂.le) hhp_pos)
    have hpα_nn : 0 ≤ ∫ t in c'..α, (p t)⁻¹ * ‖g₁ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_ae_restrict hα_gt.le
        (ae_restrict_of_ae_restrict_of_subset
          ((Icc_subset_Icc le_rfl hα_le).trans (Icc_subset_Icc hs₁c'.le hd's₂.le)) hhp_pos)
    dsimp only [C_L, K_L] at hns hα_bd ⊢
    nlinarith [hns, mul_le_mul_of_nonneg_left hr_sub hCL_nn,
      mul_le_mul hα_bd hp_sub hpα_nn (by norm_num : (0 : ℝ) ≤ 1 / 4), hp_nn]
  have hbd_d' : K_R * ‖g₀ d'‖ ^ 2 ≤ C_R * (∫ t in c'..d', r t * ‖g₀ t‖ ^ 2) +
      (1 / 4) * ∫ t in c'..d', (p t)⁻¹ * ‖g₁ t‖ ^ 2 := by
    have hns := mul_le_mul_of_nonneg_left
      (norm_sq_le_on_Icc_of_isQuasiDiffPair h hqdG hβ_ab hd' hβ_lt (right_mem_Icc.mpr hβ_lt.le))
      (abs_nonneg (vR₁ d' / vR₀ d'))
    have hr_sub := intervalIntegral_mono_subinterval hβ_ge hβ_lt.le le_rfl
      (hr_cc.mono_set (Icc_subset_Icc hs₁c'.le hd's₂.le))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs₁c'.le hd's₂.le) hhr_pos)
    have hp_sub := intervalIntegral_mono_subinterval hβ_ge hβ_lt.le le_rfl
      (hp_cc.mono_set (Icc_subset_Icc hs₁c'.le hd's₂.le))
      (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs₁c'.le hd's₂.le) hhp_pos)
    have hp_nn : 0 ≤ ∫ t in c'..d', (p t)⁻¹ * ‖g₁ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_ae_restrict hc'd'.le
        (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs₁c'.le hd's₂.le) hhp_pos)
    have hpβ_nn : 0 ≤ ∫ t in β..d', (p t)⁻¹ * ‖g₁ t‖ ^ 2 :=
      intervalIntegral.integral_nonneg_of_ae_restrict hβ_lt.le
        (ae_restrict_of_ae_restrict_of_subset
          ((Icc_subset_Icc hβ_ge le_rfl).trans (Icc_subset_Icc hs₁c'.le hd's₂.le)) hhp_pos)
    dsimp only [C_R, K_R] at hns hβ_bd ⊢
    nlinarith [hns, mul_le_mul_of_nonneg_left hr_sub hCR_nn,
      mul_le_mul hβ_bd hp_sub hpβ_nn (by norm_num : (0 : ℝ) ≤ 1 / 4), hp_nn]
  have hV_cc := (h.integrableOn_q_Icc hc' hd').sub ((h.integrableOn_r_Icc hc' hd').const_mul lam₁)
  have hg₀_sq_c := (continuous_norm.comp_continuousOn
    (hqdG.1.mono (Icc_subset_openInterval hc' hd'))).pow 2
  have hi_raw : IntervalIntegrable (fun t ↦ (q t - lam₁ * r t) * ‖g₀ t‖ ^ 2) volume c' d' :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc'd'.le).mpr
      (integrableOn_mul_cont_Icc (w := fun t ↦ q t - lam₁ * r t) hV_cc
        (f := fun t ↦ ‖g₀ t‖ ^ 2) hg₀_sq_c)
  have hi_abs : IntervalIntegrable (fun t ↦ -(|q t - lam₁ * r t| * ‖g₀ t‖ ^ 2)) volume c' d' :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hc'd'.le).mpr
      (integrableOn_mul_cont_Icc (w := fun t ↦ |q t - lam₁ * r t|) hV_cc.norm
        (f := fun t ↦ ‖g₀ t‖ ^ 2) hg₀_sq_c)).neg
  have hmid_bd : -(∫ t in c'..d', |q t - lam₁ * r t| * ‖g₀ t‖ ^ 2) ≤
      ∫ t in c'..d', (q t - lam₁ * r t) * ‖g₀ t‖ ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_ae_restrict hc'd'.le hi_abs hi_raw ?_
    filter_upwards with t
    nlinarith [neg_abs_le (q t - lam₁ * r t), sq_nonneg ‖g₀ t‖]
  have hmid_split : ∫ t in c'..d', F_fn t =
      (∫ t in c'..d', (p t)⁻¹ * ‖g₁ t‖ ^ 2) + ∫ t in c'..d', (q t - lam₁ * r t) * ‖g₀ t‖ ^ 2 :=
    intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hc'd'.le).mpr
        (hp_cc.mono_set (Icc_subset_Icc hs₁c'.le hd's₂.le))) hi_raw
  have hfm := hform_mid hqdG
  have hr_tot_le := intervalIntegral_mono_subinterval hs₁c'.le hc'd'.le hd's₂.le hr_cc hhr_pos
  have hmid_ineq : K_L * ‖g₀ c'‖ ^ 2 + K_R * ‖g₀ d'‖ ^ 2 -
      C_tot * (∫ t in c'..d', r t * ‖g₀ t‖ ^ 2) ≤ ∫ t in c'..d', F_fn t := by
    dsimp only [C_tot, C_L, C_R]; linarith [hmid_split, hmid_bd, hfm, hbd_c', hbd_d']
  have hCtot_mul := mul_le_mul_of_nonneg_left hr_tot_le hCtot_nn
  rw [sub_mul]
  linarith [hform_eq, hsplit, hpic_L, hpic_R, hmid_ineq, hCtot_mul]

private lemma exists_hasLowerBound_slMinOp_of_nonoscillatory (h : Hypothesis2_1 a b p q r)
    {c d lam₁ : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b)
    (hL : IsNonoscillatoryAtLeft a b p q r c lam₁)
    (hR : IsNonoscillatoryAtRight a b p q r d lam₁) :
    ∃ lam₀ : ℝ, (slMinOp h).HasLowerBound lam₀ := by
  obtain ⟨c₀, hc₀, vL₀, vL₁, hvL, hvL_ne⟩ := exists_nonvanishing_of_isNonoscillatory_left h hc hL
  obtain ⟨d₀, hd₀, vR₀, vR₁, hvR, hvR_ne⟩ := exists_nonvanishing_of_isNonoscillatory_right h hd hR
  obtain ⟨c', hc'_ac₀⟩ := nonempty_openInterval hc₀.1
  have hc' : c' ∈ openInterval a b := ⟨hc'_ac₀.1, hc'_ac₀.2.trans hc₀.2⟩
  have hmax_ab : (max c' d₀ : ℝ) ∈ openInterval a b := by
    rcases max_cases c' d₀ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  obtain ⟨d', hd'_mb⟩ := nonempty_openInterval hmax_ab.2
  have hd' : d' ∈ openInterval a b := ⟨hmax_ab.1.trans hd'_mb.1, hd'_mb.2⟩
  have hc'd' : c' < d' := (le_max_left c' d₀).trans_lt (EReal.coe_lt_coe_iff.mp hd'_mb.1)
  have hd₀d' : d₀ ≤ d' := (le_max_right c' d₀).trans (EReal.coe_lt_coe_iff.mp hd'_mb.1).le
  have hvL_c' : ∀ x ∈ openInterval a b, x ≤ c' → vL₀ x ≠ 0 :=
    fun x hx hxc' ↦ hvL_ne x hx (hxc'.trans (EReal.coe_lt_coe_iff.mp hc'_ac₀.2).le)
  have hvR_d' : ∀ x ∈ openInterval a b, d' ≤ x → vR₀ x ≠ 0 :=
    fun x hx hd'x ↦ hvR_ne x hx (hd₀d'.trans hd'x)
  let K_L : ℝ := |vL₁ c' / vL₀ c'|; let K_R : ℝ := |vR₁ d' / vR₀ d'|
  have hpi_cd := (intervalIntegrable_iff_integrableOn_Icc_of_le hc'd'.le).mpr
    (h.integrableOn_inv_p_Icc hc' hd')
  have hPL_cont : ContinuousOn (fun t ↦ ∫ u in c'..t, (p u)⁻¹) (Set.Icc c' d') :=
    uIcc_of_le hc'd'.le ▸ (hpi_cd.absolutelyContinuousOnInterval_intervalIntegral
      (by rw [uIcc_of_le hc'd'.le]; exact left_mem_Icc.mpr hc'd'.le)).continuousOn
  have hPR_cont : ContinuousOn (fun t ↦ ∫ u in t..d', (p u)⁻¹) (Set.Icc c' d') := by
    have h1 : ContinuousOn (fun t ↦ ∫ u in d'..t, (p u)⁻¹) (Set.Icc c' d') := by
      rw [← uIcc_of_le hc'd'.le, uIcc_comm]
      exact (hpi_cd.symm.absolutelyContinuousOnInterval_intervalIntegral
        (by rw [uIcc_comm, uIcc_of_le hc'd'.le]; exact right_mem_Icc.mpr hc'd'.le)).continuousOn
    simpa only [Pi.neg_def, intervalIntegral.integral_symm d'] using h1.neg
  have hα_ex : ∃ α ∈ Set.Ioc c' d', K_L * (2 * ∫ u in c'..α, (p u)⁻¹) ≤ 1 / 4 := by
    have hev := ((hPL_cont c' (left_mem_Icc.mpr hc'd'.le)).const_mul (2 * K_L)).eventually
      (Iio_mem_nhds (by simp : (2 * K_L) * ∫ u in c'..c', (p u)⁻¹ < 1 / 4))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let α : ℝ := c' + min (δ / 2) ((d' - c') / 2)
    have hα_gt : c' < α := by
      dsimp [α]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hc'd'))]
    have hα_le : α ≤ d' := by dsimp [α]; linarith [min_le_right (δ / 2) ((d' - c') / 2)]
    refine ⟨α, ⟨hα_gt, hα_le⟩, ?_⟩
    have hlt := hball (y := α) (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hα_gt)]
      dsimp [α]; linarith [min_le_left (δ / 2) ((d' - c') / 2)]) ⟨hα_gt.le, hα_le⟩
    linarith
  have hβ_ex : ∃ β ∈ Set.Ico c' d', K_R * (2 * ∫ u in β..d', (p u)⁻¹) ≤ 1 / 4 := by
    have hev := ((hPR_cont d' (right_mem_Icc.mpr hc'd'.le)).const_mul (2 * K_R)).eventually
      (Iio_mem_nhds (by simp : (2 * K_R) * ∫ u in d'..d', (p u)⁻¹ < 1 / 4))
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    let β : ℝ := d' - min (δ / 2) ((d' - c') / 2)
    have hβ_lt : β < d' := by
      dsimp [β]; linarith [lt_min (half_pos hδ) (half_pos (sub_pos.mpr hc'd'))]
    have hβ_ge : c' ≤ β := by dsimp [β]; linarith [min_le_right (δ / 2) ((d' - c') / 2)]
    refine ⟨β, ⟨hβ_ge, hβ_lt⟩, ?_⟩
    have hlt := hball (y := β) (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hβ_lt)]
      dsimp [β]; linarith [min_le_left (δ / 2) ((d' - c') / 2)]) ⟨hβ_ge, hβ_lt.le⟩
    linarith
  obtain ⟨α, ⟨hα_gt, hα_le⟩, hα_bd⟩ := hα_ex
  obtain ⟨β, ⟨hβ_ge, hβ_lt⟩, hβ_bd⟩ := hβ_ex
  obtain ⟨C_mid, hCmid_nn, hform_mid⟩ := exists_form_bound_Icc h hc' hd' hc'd'
    (V := fun t ↦ q t - lam₁ * r t)
    ((h.integrableOn_q_Icc hc' hd').sub ((h.integrableOn_r_Icc hc' hd').const_mul lam₁))
  let C_tot : ℝ := C_mid + K_L * (2 / ∫ s in c'..α, r s) + K_R * (2 / ∫ s in β..d', r s)
  refine ⟨lam₁ - C_tot, (hasLowerBound_slMinOp_iff_slPreminOp h (lam₁ - C_tot)).mpr fun G ↦ ?_⟩
  let ⟨_, cG, dG, hcG, hdG, _, hsupp⟩ := G.2
  have hmL_ab : (min cG c' : ℝ) ∈ openInterval a b := by
    rcases min_cases cG c' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  have hmR_ab : (max dG d' : ℝ) ∈ openInterval a b := by
    rcases max_cases dG d' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
  obtain ⟨s₁, hs₁_m⟩ := nonempty_openInterval hmL_ab.1
  obtain ⟨s₂, hs₂_m⟩ := nonempty_openInterval hmR_ab.2
  have hs₁ : s₁ ∈ openInterval a b := ⟨hs₁_m.1, hs₁_m.2.trans hmL_ab.2⟩
  have hs₂ : s₂ ∈ openInterval a b := ⟨hmR_ab.1.trans hs₂_m.1, hs₂_m.2⟩
  have hs₁c' : s₁ < c' := (EReal.coe_lt_coe_iff.mp hs₁_m.2).trans_le (min_le_right cG c')
  have hd's₂ : d' < s₂ := (le_max_right dG d').trans_lt (EReal.coe_lt_coe_iff.mp hs₂_m.1)
  have hs₁cG : s₁ < cG := (EReal.coe_lt_coe_iff.mp hs₁_m.2).trans_le (min_le_left cG c')
  have hdGs₂ : dG < s₂ := (le_max_left dG d').trans_lt (EReal.coe_lt_coe_iff.mp hs₂_m.1)
  have hs₁s₂ : s₁ < s₂ := hs₁c'.trans (hc'd'.trans hd's₂)
  let G_max : (slMaxOp h).domain := ⟨G, slPreminDomain_le_slMaxDomain h G.2⟩
  have hout : ∀ t ∈ openInterval a b, t ∉ openInterval s₁ s₂ → slMaxRep0 h G_max t = 0 :=
    fun t ht hnot ↦ hsupp t ht fun hm ↦ hnot
      ⟨EReal.coe_lt_coe_iff.mpr (hs₁cG.trans_le hm.1),
        EReal.coe_lt_coe_iff.mpr (hm.2.trans_lt hdGs₂)⟩
  obtain ⟨hqG, hnG⟩ := premin_re_inner_and_norm_sq h hs₁ hs₂ hs₁s₂.le G hout
  rw [RCLike.re_to_complex, hqG, hnG]
  exact picone_gluing_bound h hvL hvR hc' hd' hc'd' hvL_c' hvR_d' hα_gt hα_le hβ_ge hβ_lt
    hα_bd hβ_bd hCmid_nn hform_mid hs₁ hs₂ hs₁c' hd's₂ (isSLQuasiSol_slMaxRep h G_max).1
    (hout s₁ hs₁ fun hm ↦ lt_irrefl s₁ (EReal.coe_lt_coe_iff.mp hm.1))
    (hout s₂ hs₂ fun hm ↦ lt_irrefl s₂ (EReal.coe_lt_coe_iff.mp hm.2))

/-- **Equivalence of semiboundedness, endpoint nonoscillation, and existence of principal and
nonprincipal solutions.** -/
theorem slMinOp_semibounded_tfae (h : Hypothesis2_1 a b p q r) {c d : ℝ}
    (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    [ (∃ lam₀ : ℝ, (slMinOp h).HasLowerBound lam₀),
      (∀ S : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r,
        slMinOp h ≤ S → S.IsFormalAdjoint S → ∃ γ : ℝ, S.HasLowerBound γ),
      (∃ ν₀ : ℝ, ∀ lam < ν₀,
        IsNonoscillatoryAtLeft a b p q r c lam ∧ IsNonoscillatoryAtRight a b p q r d lam),
      (∃ ν₀ : ℝ, ∀ lam < ν₀,
        (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
          IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) ∧
        (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
          IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁)) ].TFAE := by
  tfae_have 1 → 2 := fun ⟨lam₀, hmin⟩ S hTS hSsym ↦
    hasLowerBound_of_isFormalAdjoint_extension_slMinOp h hmin hTS hSsym
  tfae_have 2 → 1 := fun hall ↦ hall (slMinOp h) le_rfl (slMinOp_isFormalAdjoint h)
  tfae_have 1 → 4 := fun ⟨lam₀, hmin⟩ ↦
    ⟨lam₀, fun _ hlt ↦ exists_principalNonprincipalPair_of_hasLowerBound h hmin hc hd hlt.le⟩
  tfae_have 4 → 3 := fun ⟨ν₀, hpair⟩ ↦ ⟨ν₀, fun lam hlt ↦ by
    obtain ⟨⟨uL₀, uL₁, _, _, hpL⟩, ⟨uR₀, uR₁, _, _, hpR⟩⟩ := hpair lam hlt
    exact ⟨isNonoscillatoryAtLeft_of_exists_nonvanishing h hc hpL.1
        fun x hx hxc ↦ (hpL.2.2.1 x hx hxc).1,
      isNonoscillatoryAtRight_of_exists_nonvanishing h hd hpR.1
        fun x hx hdx ↦ (hpR.2.2.1 x hx hdx).1⟩⟩
  tfae_have 3 → 1 := fun ⟨ν₀, hno⟩ ↦ by
    obtain ⟨hL, hR⟩ := hno (ν₀ - 1) (by linarith)
    exact exists_hasLowerBound_slMinOp_of_nonoscillatory h hc hd hL hR
  tfae_finish

/-- `T_min` is bounded from below if and only if every symmetric extension of `T_min` is bounded
from below. -/
theorem exists_hasLowerBound_slMinOp_iff_forall_isFormalAdjoint_extension
    (h : Hypothesis2_1 a b p q r) :
    (∃ lam₀ : ℝ, (slMinOp h).HasLowerBound lam₀) ↔
      ∀ S : SLHilbert a b r →ₗ.[ℂ] SLHilbert a b r,
        slMinOp h ≤ S → S.IsFormalAdjoint S → ∃ γ : ℝ, S.HasLowerBound γ := by
  obtain ⟨c, hc⟩ := nonempty_openInterval h.lt
  exact (slMinOp_semibounded_tfae h hc hc).out 1 2

/-- `T_min` is bounded from below if and only if `τ - lam` is nonoscillatory at `a` and `b` for
all `lam` below some threshold `ν₀`. -/
theorem exists_hasLowerBound_slMinOp_iff_nonoscillatory (h : Hypothesis2_1 a b p q r)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    (∃ lam₀ : ℝ, (slMinOp h).HasLowerBound lam₀) ↔
      ∃ ν₀ : ℝ, ∀ lam < ν₀,
        IsNonoscillatoryAtLeft a b p q r c lam ∧ IsNonoscillatoryAtRight a b p q r d lam :=
  (slMinOp_semibounded_tfae h hc hd).out 1 3

/-- `T_min` is bounded from below if and only if normalized left and right principal/nonprincipal
solution pairs exist on `(a, c]` and `[d, b)` for all `lam` below some threshold `ν₀`. -/
theorem exists_hasLowerBound_slMinOp_iff_principalNonprincipalPair (h : Hypothesis2_1 a b p q r)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    (∃ lam₀ : ℝ, (slMinOp h).HasLowerBound lam₀) ↔
      ∃ ν₀ : ℝ, ∀ lam < ν₀,
        (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
          IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) ∧
        (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
          IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁) :=
  (slMinOp_semibounded_tfae h hc hd).out 1 4

/-- Endpoint nonoscillation below a threshold `ν₀` is equivalent to the existence of normalized
left and right principal/nonprincipal solution pairs below a threshold `ν₀`. -/
theorem nonoscillatory_iff_principalNonprincipalPair (h : Hypothesis2_1 a b p q r)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) :
    (∃ ν₀ : ℝ, ∀ lam < ν₀,
      IsNonoscillatoryAtLeft a b p q r c lam ∧ IsNonoscillatoryAtRight a b p q r d lam) ↔
    (∃ ν₀ : ℝ, ∀ lam < ν₀,
      (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
        IsPrincipalNonprincipalPairLeft a b p q r c lam u₀ u₁ uHat₀ uHat₁) ∧
      (∃ u₀ u₁ uHat₀ uHat₁ : ℝ → ℝ,
        IsPrincipalNonprincipalPairRight a b p q r d lam u₀ u₁ uHat₀ uHat₁)) :=
  (slMinOp_semibounded_tfae h hc hd).out 3 4

/-- At a single spectral parameter `lam : ℝ`, `τ - lam` is nonoscillatory at `a` if and only if a
principal solution exists at `a`. -/
theorem isNonoscillatoryAtLeft_iff_exists_isPrincipalAtLeft (h : Hypothesis2_1 a b p q r)
    {c lam : ℝ} (hc : c ∈ openInterval a b) :
    IsNonoscillatoryAtLeft a b p q r c lam ↔
      ∃ u₀ u₁ : ℝ → ℝ, IsPrincipalAtLeft a b p q r lam u₀ u₁ := by
  constructor
  · intro hno
    obtain ⟨c', hc', v₀, v₁, hv, hv_ne⟩ := exists_nonvanishing_of_isNonoscillatory_left h hc hno
    obtain ⟨u₀, u₁, _, _, hp⟩ := exists_principalNonprincipalPairLeft_of_nonvanishing h hc' hv hv_ne
    exact ⟨u₀, u₁, hp.isPrincipalAtLeft hc'⟩
  · rintro ⟨u₀, u₁, hu, c', hc', hu_ne, _⟩
    exact (isNonoscillatoryAtLeft_iff_of_mem h hc' hc lam).mp
      (isNonoscillatoryAtLeft_of_exists_nonvanishing h hc' hu hu_ne)

/-- At a single spectral parameter `lam : ℝ`, `τ - lam` is nonoscillatory at `b` if and only if a
principal solution exists at `b`. -/
theorem isNonoscillatoryAtRight_iff_exists_isPrincipalAtRight (h : Hypothesis2_1 a b p q r)
    {d lam : ℝ} (hd : d ∈ openInterval a b) :
    IsNonoscillatoryAtRight a b p q r d lam ↔
      ∃ u₀ u₁ : ℝ → ℝ, IsPrincipalAtRight a b p q r lam u₀ u₁ := by
  rw [isNonoscillatoryAtRight_iff_reflect h d lam,
    isNonoscillatoryAtLeft_iff_exists_isPrincipalAtLeft h.reflect (neg_mem_openInterval_symm hd)]
  exact ⟨fun ⟨u₀, u₁, hu⟩ ↦ ⟨fun x ↦ u₀ (-x), fun x ↦ -u₁ (-x),
      (isPrincipalAtRight_iff_reflect h lam _ _).mpr (by simpa only [neg_neg] using hu)⟩,
    fun ⟨u₀, u₁, hu⟩ ↦ ⟨fun x ↦ u₀ (-x), fun x ↦ -u₁ (-x),
      (isPrincipalAtRight_iff_reflect h lam u₀ u₁).mp hu⟩⟩

end CoreTheory

end Papers.arxiv_2110_15913
