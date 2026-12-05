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

public import Papers.arxiv_2110_15913.SturmLiouvilleQuasi
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Singular Sturm–Liouville Carathéodory IVPs, Variation of Parameters, and Solution Space

This module constructs global Carathéodory inhomogeneous and homogeneous solutions on `(a, b)`
under `Hypothesis2_1` under standard Lean axioms, proves subinterval and global uniqueness,
linearity, conjugation symmetry, real-valuedness, variation of parameters, and establishes the
2-dimensional linear isomorphism `(ℂ × ℂ) ≃ₗ[ℂ] slSolSpace h z`.

## Main declarations

* `Papers.«arxiv-2110.15913».slInhomSol`, `Papers.«arxiv-2110.15913».slInhomQuasiDeriv`,
  `Papers.«arxiv-2110.15913».isSLQuasiSol_slInhomSol`,
  `Papers.«arxiv-2110.15913».eqOn_slInhomSol_of_isSLQuasiSol`: global Carathéodory solution of
  `τ g = f` with prescribed initial quasi-derivative data.
* `Papers.«arxiv-2110.15913».slHomSol`, `Papers.«arxiv-2110.15913».slHomQuasiDeriv`,
  `Papers.«arxiv-2110.15913».isSLQuasiSol_slHomSol`,
  `Papers.«arxiv-2110.15913».variation_of_parameters`, `Papers.«arxiv-2110.15913».slSolSpace`,
  `Papers.«arxiv-2110.15913».slSolSpaceEquiv`, `Papers.«arxiv-2110.15913».finrank_slSolSpace`:
  global homogeneous solutions of `(τ - z) u = 0`, variation of parameters, and the 2-dimensional
  solution space.

## Source correspondence

* `main.tex`, Section 2 (lines 496–535):
  Carathéodory IVPs, variation of parameters, and the 2-dimensional solution space `ker(τ - z)`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Set
open scoped ComplexConjugate ENNReal Topology

namespace Papers.arxiv_2110_15913

/-! ### Carathéodory Vector Field, Global IVPs, Variation of Parameters, and `slSolSpace` -/

private lemma mem_ball_sub_half' {x ε : ℝ} (hε : 0 < ε) : x - ε / 2 ∈ Metric.ball x ε := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

private lemma mem_ball_add_half' {x ε : ℝ} (hε : 0 < ε) : x + ε / 2 ∈ Metric.ball x ε := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Carathéodory first-order system vector field on `ℂ × ℂ` for `(τ - z) y = g`. -/
@[expose] def slVecField (p q r : ℝ → ℝ) (z : ℂ) (g : ℝ → ℂ) (t : ℝ) (y : ℂ × ℂ) : ℂ × ℂ :=
  (((p t)⁻¹ : ℂ) * y.2, ((q t : ℂ) - z * (r t : ℂ)) * y.1 - (r t : ℂ) * g t)

/-- Pointwise Carathéodory–Lipschitz bound `|(p t)⁻¹| + (|q t| + ‖z‖ |r t|)` for `slVecField`. -/
@[expose] def slLipBound (p q r : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  |(p t)⁻¹| + (|q t| + ‖z‖ * |r t|)

lemma isCaratheodoryLipschitzOn_slVecField {p q r : ℝ → ℝ} {z : ℂ} {g : ℝ → ℂ}
    {c d : ℝ} (hcd : c ≤ d)
    (hpi : IntegrableOn (fun t ↦ (p t)⁻¹) (Set.Icc c d) volume)
    (hqi : IntegrableOn q (Set.Icc c d) volume)
    (hri : IntegrableOn r (Set.Icc c d) volume)
    (hgi : IntegrableOn (fun t ↦ (r t : ℂ) * g t) (Set.Icc c d) volume) :
    ODE.IsCaratheodoryLipschitzOn (slVecField p q r z g) c d (slLipBound p q r z) := by
  refine ⟨hcd, hpi.norm.add (hqi.norm.add (hri.norm.const_mul ‖z‖)),
    Eventually.of_forall fun t ↦ by dsimp only [slLipBound]; positivity, fun y ↦ ?_, ?_,
    Eventually.of_forall fun t x y ↦ ?_⟩
  · have hm1 : AEStronglyMeasurable (fun t ↦ ((p t)⁻¹ : ℂ) * y.2)
        (volume.restrict (Set.Icc c d)) :=
      ((Complex.continuous_ofReal.comp_aestronglyMeasurable hpi.aestronglyMeasurable).mul_const
        y.2).congr (Eventually.of_forall fun t ↦ by simp)
    have hm2 : AEStronglyMeasurable
        (fun t ↦ ((q t : ℂ) - z * (r t : ℂ)) * y.1 - (r t : ℂ) * g t)
        (volume.restrict (Set.Icc c d)) :=
      (((Complex.continuous_ofReal.comp_aestronglyMeasurable hqi.aestronglyMeasurable).sub
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hri.aestronglyMeasurable).const_mul
          z)).mul_const y.1).sub hgi.aestronglyMeasurable
    exact hm1.prodMk hm2
  · have hzero : (fun t ↦ slVecField p q r z g t 0) =
        fun t ↦ ((ContinuousLinearMap.inr ℝ ℂ ℂ) (-(r t : ℂ) * g t)) := by
      ext t <;> simp [slVecField]
    rw [hzero]
    exact (ContinuousLinearMap.inr ℝ ℂ ℂ).integrable_comp (hgi.neg.congr (Eventually.of_forall
      fun t ↦ by dsimp only [Pi.neg_apply]; ring))
  · rw [Prod.norm_def]
    have h1 : ‖(slVecField p q r z g t x - slVecField p q r z g t y).1‖ ≤
        slLipBound p q r z t * ‖x - y‖ := by
      change ‖((p t)⁻¹ : ℂ) * x.2 - ((p t)⁻¹ : ℂ) * y.2‖ ≤ _
      rw [← mul_sub, norm_mul, ← Complex.ofReal_inv, Complex.norm_real, Real.norm_eq_abs]
      calc |(p t)⁻¹| * ‖(x - y).2‖
          ≤ |(p t)⁻¹| * ‖x - y‖ :=
            mul_le_mul_of_nonneg_left (norm_snd_le (x - y)) (abs_nonneg _)
        _ ≤ slLipBound p q r z t * ‖x - y‖ := by
            dsimp only [slLipBound]
            exact mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_right (by positivity)) (norm_nonneg _)
    have h2 : ‖(slVecField p q r z g t x - slVecField p q r z g t y).2‖ ≤
        slLipBound p q r z t * ‖x - y‖ := by
      have heq : (slVecField p q r z g t x - slVecField p q r z g t y).2 =
          ((q t : ℂ) - z * (r t : ℂ)) * (x - y).1 := by
        dsimp only [slVecField, Prod.fst_sub, Prod.snd_sub]; ring
      rw [heq, norm_mul]
      have hqr : ‖(q t : ℂ) - z * (r t : ℂ)‖ ≤ |q t| + ‖z‖ * |r t| := by
        calc ‖(q t : ℂ) - z * (r t : ℂ)‖
            ≤ ‖(q t : ℂ)‖ + ‖z * (r t : ℂ)‖ := norm_sub_le _ _
          _ = |q t| + ‖z‖ * |r t| := by
              rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_eq_abs]
      calc ‖(q t : ℂ) - z * (r t : ℂ)‖ * ‖(x - y).1‖
          ≤ (|q t| + ‖z‖ * |r t|) * ‖x - y‖ :=
            mul_le_mul hqr (norm_fst_le (x - y)) (norm_nonneg _) (by positivity)
        _ ≤ slLipBound p q r z t * ‖x - y‖ := by
            dsimp only [slLipBound]
            exact mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_left (abs_nonneg _)) (norm_nonneg _)
    exact max_le h1 h2

lemma isCaratheodoryLipschitzOn_slVecField_of_mem {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (z : ℂ) {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume)
    {c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b) (hcd : c ≤ d) :
    ODE.IsCaratheodoryLipschitzOn (slVecField p q r z g) c d (slLipBound p q r z) :=
  isCaratheodoryLipschitzOn_slVecField hcd (h.integrableOn_inv_p_Icc hc hd)
    (h.integrableOn_q_Icc hc hd) (h.integrableOn_r_Icc hc hd)
    (hg.integrableOn_compact_subset (Icc_subset_openInterval hc hd) isCompact_Icc)

private lemma intervalIntegral_fst {F : ℝ → ℂ × ℂ} {c d : ℝ}
    (hF : IntervalIntegrable F volume c d) :
    (∫ s in c..d, F s).1 = ∫ s in c..d, (F s).1 := by
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, Prod.smul_fst]
  congr 1
  exact ((ContinuousLinearMap.fst ℝ ℂ ℂ).integral_comp_comm (intervalIntegrable_iff.mp hF)).symm

private lemma intervalIntegral_snd {F : ℝ → ℂ × ℂ} {c d : ℝ}
    (hF : IntervalIntegrable F volume c d) :
    (∫ s in c..d, F s).2 = ∫ s in c..d, (F s).2 := by
  simp only [intervalIntegral.intervalIntegral_eq_integral_uIoc, Prod.smul_snd]
  congr 1
  exact ((ContinuousLinearMap.snd ℝ ℂ ℂ).integral_comp_comm (intervalIntegrable_iff.mp hF)).symm

/-- Unique Carathéodory solution pair `(y, p y')` of `(τ - z) y = g` with `(y(x₀), (p y')(x₀)) =
(α₀, α₁)` on `openInterval a b` (and `(0, 0)` outside). -/
@[expose] def slGenPair {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) (g : ℝ → ℂ) (x₀ : ℝ) (α₀ α₁ : ℂ) (x : ℝ) : ℂ × ℂ := by
  classical
  exact if hv : x₀ ∈ openInterval a b ∧ x ∈ openInterval a b ∧
      LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume then
    if hle : x ≤ x₀ then
      (isCaratheodoryLipschitzOn_slVecField_of_mem h z hv.2.2 hv.2.1 hv.1 hle).backwardSol
        (α₀, α₁) x
    else
      (isCaratheodoryLipschitzOn_slVecField_of_mem h z hv.2.2 hv.1 hv.2.1
        (le_of_not_ge hle)).forwardSol (α₀, α₁) x
  else (0, 0)

private lemma slGenPair_initial {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    slGenPair h z g x₀ α₀ α₁ x₀ = (α₀, α₁) := by
  unfold slGenPair
  have hv : x₀ ∈ openInterval a b ∧ x₀ ∈ openInterval a b ∧
      LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume := ⟨hx₀, hx₀, hg⟩
  rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true le_rfl)]
  exact ODE.IsCaratheodoryLipschitzOn.backwardSol_terminal _ _

private lemma slGenPair_on_Icc {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume)
    {x₀ c d : ℝ} (hc : c ∈ openInterval a b) (hd : d ∈ openInterval a b)
    (hx₀_cd : x₀ ∈ Set.Icc c d) (α₀ α₁ : ℂ) :
    ContinuousOn (slGenPair h z g x₀ α₀ α₁) (Set.Icc c d) ∧
      ∀ t ∈ Set.Icc c d, slGenPair h z g x₀ α₀ α₁ t = (α₀, α₁) +
        ∫ s in x₀..t, slVecField p q r z g s (slGenPair h z g x₀ α₀ α₁ s) := by
  have hx₀ : x₀ ∈ openInterval a b := Icc_subset_openInterval hc hd hx₀_cd
  have hsub := Icc_subset_openInterval hc hd
  have hfL := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hc hx₀ hx₀_cd.1
  have hfR := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hx₀ hd hx₀_cd.2
  let yL := hfL.backwardSol (α₀, α₁)
  let yR := hfR.forwardSol (α₀, α₁)
  have heqL : ∀ t ∈ Set.Icc c x₀, slGenPair h z g x₀ α₀ α₁ t = yL t := by
    intro t ht
    have ht_mem : t ∈ openInterval a b := hsub ⟨ht.1, ht.2.trans hx₀_cd.2⟩
    have hv : x₀ ∈ openInterval a b ∧ t ∈ openInterval a b ∧
        LocallyIntegrableOn (fun s ↦ (r s : ℂ) * g s) (openInterval a b) volume :=
      ⟨hx₀, ht_mem, hg⟩
    have hft := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg ht_mem hx₀ ht.2
    have huniq := hft.eqOn_backwardSol_of_eq_sub_intervalIntegral
      ((hfL.continuousOn_backwardSol (α₀, α₁)).mono (Icc_subset_Icc_left ht.1))
      (fun r hr ↦ hfL.backwardSol_eq_sub_intervalIntegral (α₀, α₁) r ⟨ht.1.trans hr.1, hr.2⟩)
      ⟨le_rfl, ht.2⟩
    unfold slGenPair
    rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true ht.2)]
    exact huniq.symm
  have heqR : ∀ t ∈ Set.Icc x₀ d, slGenPair h z g x₀ α₀ α₁ t = yR t := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · rw [slGenPair_initial h z hg hx₀]; exact (hfR.forwardSol_initial (α₀, α₁)).symm
    · have ht_mem : t ∈ openInterval a b := hsub ⟨hx₀_cd.1.trans ht.1, ht.2⟩
      have hv : x₀ ∈ openInterval a b ∧ t ∈ openInterval a b ∧
          LocallyIntegrableOn (fun s ↦ (r s : ℂ) * g s) (openInterval a b) volume :=
        ⟨hx₀, ht_mem, hg⟩
      have hft := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hx₀ ht_mem ht.1
      have huniq := hft.eqOn_forwardSol_of_eq_add_intervalIntegral
        ((hfR.continuousOn_forwardSol (α₀, α₁)).mono (Icc_subset_Icc_right ht.2))
        (fun r hr ↦ hfR.forwardSol_eq_add_intervalIntegral (α₀, α₁) r ⟨hr.1, hr.2.trans ht.2⟩)
        ⟨ht.1, le_rfl⟩
      have hnle : ¬ t ≤ x₀ := not_le_of_gt hlt
      unfold slGenPair
      rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_right_of_eq_false (eq_false hnle)]
      exact huniq.symm
  have hcont : ContinuousOn (slGenPair h z g x₀ α₀ α₁) (Set.Icc c d) := by
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rcases lt_trichotomy t x₀ with hlt | rfl | hgt
    · obtain ⟨δ, hδ, hbL⟩ := Metric.continuousWithinAt_iff.mp
        (hfL.continuousOn_backwardSol (α₀, α₁) t ⟨ht.1, hlt.le⟩) ε hε
      refine ⟨min δ (x₀ - t), lt_min hδ (sub_pos.mpr hlt), fun s hs hsd ↦ ?_⟩
      have hdist : |s - t| < x₀ - t :=
        Real.dist_eq s t ▸ lt_of_lt_of_le hsd (min_le_right _ _)
      have hsL : s ∈ Set.Icc c x₀ := ⟨hs.1, by linarith [(abs_lt.mp hdist).2]⟩
      rw [heqL s hsL, heqL t ⟨ht.1, hlt.le⟩]
      exact hbL hsL (lt_of_lt_of_le hsd (min_le_left _ _))
    · obtain ⟨δ₁, hδ₁, hbL⟩ := Metric.continuousWithinAt_iff.mp
        (hfL.continuousOn_backwardSol (α₀, α₁) t ⟨hx₀_cd.1, le_rfl⟩) ε hε
      obtain ⟨δ₂, hδ₂, hbR⟩ := Metric.continuousWithinAt_iff.mp
        (hfR.continuousOn_forwardSol (α₀, α₁) t ⟨le_rfl, hx₀_cd.2⟩) ε hε
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs hsd ↦ ?_⟩
      rw [slGenPair_initial h z hg hx₀]
      rcases le_total s t with hsl | hsr
      · rw [heqL s ⟨hs.1, hsl⟩]
        simpa only [yL, hfL.backwardSol_terminal] using
          hbL ⟨hs.1, hsl⟩ (lt_of_lt_of_le hsd (min_le_left _ _))
      · rw [heqR s ⟨hsr, hs.2⟩]
        simpa only [yR, hfR.forwardSol_initial] using
          hbR ⟨hsr, hs.2⟩ (lt_of_lt_of_le hsd (min_le_right _ _))
    · obtain ⟨δ, hδ, hbR⟩ := Metric.continuousWithinAt_iff.mp
        (hfR.continuousOn_forwardSol (α₀, α₁) t ⟨hgt.le, ht.2⟩) ε hε
      refine ⟨min δ (t - x₀), lt_min hδ (sub_pos.mpr hgt), fun s hs hsd ↦ ?_⟩
      have hdist : |s - t| < t - x₀ :=
        Real.dist_eq s t ▸ lt_of_lt_of_le hsd (min_le_right _ _)
      have hsR : s ∈ Set.Icc x₀ d := ⟨by linarith [(abs_lt.mp hdist).1], hs.2⟩
      rw [heqR s hsR, heqR t ⟨hgt.le, ht.2⟩]
      exact hbR hsR (lt_of_lt_of_le hsd (min_le_left _ _))
  refine ⟨hcont, fun t ht ↦ ?_⟩
  rcases le_total t x₀ with hle | hge
  · rw [heqL t ⟨ht.1, hle⟩]
    change hfL.backwardSol (α₀, α₁) t = _
    rw [hfL.backwardSol_eq_sub_intervalIntegral (α₀, α₁) t ⟨ht.1, hle⟩,
      intervalIntegral.integral_symm, sub_eq_add_neg, neg_neg]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_ge hle] at hs
    rw [heqL s ⟨ht.1.trans hs.1, hs.2⟩]
  · rw [heqR t ⟨hge, ht.2⟩]
    change hfR.forwardSol (α₀, α₁) t = _
    rw [hfR.forwardSol_eq_add_intervalIntegral (α₀, α₁) t ⟨hge, ht.2⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hge] at hs
    rw [heqR s ⟨hs.1, hs.2.trans ht.2⟩]

private lemma isSLQuasiSol_slGenPair {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (z : ℂ) {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    let Y := slGenPair h z g x₀ α₀ α₁
    IsSLQuasiSol a b p q r (fun t ↦ (Y t).1) (fun t ↦ (Y t).2)
      (fun t ↦ z * (Y t).1 + g t) := by
  intro Y
  have hY_cont : ContinuousOn Y (openInterval a b) := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) x hx
    have hc : min (x - ε / 2) x₀ ∈ openInterval a b := by
      rcases min_cases (x - ε / 2) x₀ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      exacts [hball (mem_ball_sub_half' hε), hx₀]
    have hd : max (x + ε / 2) x₀ ∈ openInterval a b := by
      rcases max_cases (x + ε / 2) x₀ with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      exacts [hball (mem_ball_add_half' hε), hx₀]
    have hcont_Icc := (slGenPair_on_Icc h z hg hc hd ⟨min_le_right _ _, le_max_right _ _⟩ α₀ α₁).1
    have hnhds : Set.Icc (min (x - ε / 2) x₀) (max (x + ε / 2) x₀) ∈ 𝓝 x :=
      Icc_mem_nhds (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        (lt_of_lt_of_le (by linarith) (le_max_left _ _))
    exact (hcont_Icc.continuousAt hnhds).continuousWithinAt
  have hY0_cont : ContinuousOn (fun t ↦ (Y t).1) (openInterval a b) :=
    continuous_fst.comp_continuousOn hY_cont
  have hY1_cont : ContinuousOn (fun t ↦ (Y t).2) (openInterval a b) :=
    continuous_snd.comp_continuousOn hY_cont
  have hstep : ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      Y d - Y c = ∫ s in c..d, slVecField p q r z g s (Y s) := by
    intro c d hc hd hcd
    let c' := min c x₀
    let d' := max d x₀
    have hc' : c' ∈ openInterval a b := by
      rcases min_cases c x₀ with ⟨h1, _⟩ | ⟨h1, _⟩
      · change min c x₀ ∈ _; rw [h1]; exact hc
      · change min c x₀ ∈ _; rw [h1]; exact hx₀
    have hd' : d' ∈ openInterval a b := by
      rcases max_cases d x₀ with ⟨h1, _⟩ | ⟨h1, _⟩
      · change max d x₀ ∈ _; rw [h1]; exact hd
      · change max d x₀ ∈ _; rw [h1]; exact hx₀
    have hc'd' : c' ≤ d' := (min_le_right c x₀).trans (le_max_right d x₀)
    obtain ⟨hcont', hint'⟩ := slGenPair_on_Icc h z hg hc' hd'
      ⟨min_le_right c x₀, le_max_right d x₀⟩ α₀ α₁
    have hf' := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hc' hd' hc'd'
    have hFi : IntegrableOn (fun s ↦ slVecField p q r z g s (Y s)) (Set.Icc c' d') volume :=
      hf'.integrableOn_comp hcont'
    have hF_iv : ∀ u v, u ∈ Set.Icc c' d' → v ∈ Set.Icc c' d' →
        IntervalIntegrable (fun s ↦ slVecField p q r z g s (Y s)) volume u v := by
      intro u v hu hv
      rw [intervalIntegrable_iff]
      refine hFi.mono_set (uIoc_subset_uIcc.trans (Icc_subset_Icc ?_ ?_))
      · exact le_min hu.1 hv.1
      · exact max_le hu.2 hv.2
    have hc_mem : c ∈ Set.Icc c' d' := ⟨min_le_left c x₀, hcd.trans (le_max_left d x₀)⟩
    have hd_mem : d ∈ Set.Icc c' d' := ⟨(min_le_left c x₀).trans hcd, le_max_left d x₀⟩
    have hx₀_mem : x₀ ∈ Set.Icc c' d' := ⟨min_le_right c x₀, le_max_right d x₀⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hF_iv x₀ c hx₀_mem hc_mem) (hF_iv c d hc_mem hd_mem)
    have hYd := hint' d hd_mem
    have hYc := hint' c hc_mem
    change Y d = (α₀, α₁) + _ at hYd
    change Y c = (α₀, α₁) + _ at hYc
    rw [hYd, hYc, ← hadj]
    abel
  have hstep1 : ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      (Y d).1 - (Y c).1 = ∫ s in c..d, ((p s)⁻¹ : ℂ) * (Y s).2 := by
    intro c d hc hd hcd
    have hf := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hc hd hcd
    have hFi := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hf.integrableOn_comp (hY_cont.mono (Icc_subset_openInterval hc hd)))
    have h1 := congrArg Prod.fst (hstep c d hc hd hcd)
    rw [Prod.fst_sub, intervalIntegral_fst hFi] at h1
    exact h1
  have hstep2 : ∀ c d, c ∈ openInterval a b → d ∈ openInterval a b → c ≤ d →
      (Y d).2 - (Y c).2 = ∫ s in c..d, ((q s : ℂ) * (Y s).1 -
        (r s : ℂ) * (z * (Y s).1 + g s)) := by
    intro c d hc hd hcd
    have hf := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hc hd hcd
    have hFi := (intervalIntegrable_iff_integrableOn_Icc_of_le hcd).mpr
      (hf.integrableOn_comp (hY_cont.mono (Icc_subset_openInterval hc hd)))
    have h2 := congrArg Prod.snd (hstep c d hc hd hcd)
    rw [Prod.snd_sub, intervalIntegral_snd hFi] at h2
    refine h2.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    dsimp only [slVecField]; ring
  have hloc_rhs : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (z * (Y t).1 + g t))
      (openInterval a b) volume := by
    intro x hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (isOpen_openInterval a b) x hx
    have hc := hball (mem_ball_sub_half' hε)
    have hd := hball (mem_ball_add_half' hε)
    have hsub := Icc_subset_openInterval hc hd
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hY0_cont.mono hsub)
    have hri := h.integrableOn_r_Icc hc hd
    have hrzY : IntegrableOn (fun t ↦ (r t : ℂ) * (z * (Y t).1)) (Set.Icc (x - ε / 2) (x + ε / 2))
        volume := by
      refine (hri.norm.mul_const (‖z‖ * max M 0)).mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable hri.aestronglyMeasurable).mul
          (((hY0_cont.mono hsub).aestronglyMeasurable measurableSet_Icc).const_mul z)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real]
      have h1 : ‖z‖ * ‖(Y t).1‖ ≤ ‖z‖ * max M 0 :=
        mul_le_mul_of_nonneg_left ((hM t ht).trans (le_max_left M 0)) (norm_nonneg z)
      exact mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    refine ⟨Set.Icc (x - ε / 2) (x + ε / 2),
      nhdsWithin_le_nhds (Icc_mem_nhds (by linarith) (by linarith)), ?_⟩
    refine (hrzY.add (hg.integrableOn_compact_subset hsub isCompact_Icc)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Icc
    dsimp only [Pi.add_apply]; ring
  refine ⟨⟨hY0_cont, hY1_cont, fun c d hc hd hcd ↦ ?_⟩, hloc_rhs, fun c d hc hd hcd ↦ ?_⟩
  · have h1i := integrableOn_inv_p_mul_cont h hY1_cont hc hd
    have hac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ (Y t).1) hcd h1i).mpr fun t ht ↦ by
        rw [← hstep1 c t hc (Icc_subset_openInterval hc hd ht) ht.1]; abel).1
    exact ⟨hac, hstep1 c d hc hd hcd⟩
  · have hsub := Icc_subset_openInterval hc hd
    have h2i : IntegrableOn (fun t ↦ (q t : ℂ) * (Y t).1 - (r t : ℂ) * (z * (Y t).1 + g t))
        (Set.Icc c d) volume :=
      (integrableOn_q_mul_cont h hY0_cont hc hd).sub
        (hloc_rhs.integrableOn_compact_subset hsub isCompact_Icc)
    have hac := ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := fun t ↦ (Y t).2) hcd h2i).mpr fun t ht ↦ by
        rw [← hstep2 c t hc (hsub ht) ht.1]; abel).1
    exact ⟨hac, hstep2 c d hc hd hcd⟩

private lemma eqOn_slGenPair_of_isSLQuasiSol_subinterval {a b c d : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (ha : a ≤ c) (hb : d ≤ b)
    (z : ℂ) {g : ℝ → ℂ}
    (hg : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval c d) {α₀ α₁ : ℂ} {u₀ u₁ : ℝ → ℂ}
    (hu : IsSLQuasiSol c d p q r u₀ u₁ (fun t ↦ z * u₀ t + g t))
    (hu₀ : u₀ x₀ = α₀) (hu₁ : u₁ x₀ = α₁) :
    EqOn u₀ (fun t ↦ (slGenPair h z g x₀ α₀ α₁ t).1) (openInterval c d) ∧
      EqOn u₁ (fun t ↦ (slGenPair h z g x₀ α₀ α₁ t).2) (openInterval c d) := by
  have hsub_ab : openInterval c d ⊆ openInterval a b :=
    fun _ ⟨hx1, hx2⟩ ↦ ⟨ha.trans_lt hx1, hx2.trans_le hb⟩
  have hx₀_ab : x₀ ∈ openInterval a b := hsub_ab hx₀
  have hpair : ∀ x ∈ openInterval c d, (u₀ x, u₁ x) = slGenPair h z g x₀ α₀ α₁ x := by
    intro x hx
    have hx_ab : x ∈ openInterval a b := hsub_ab hx
    have hu_vec : ∀ s₁ s₂, s₁ ∈ openInterval c d → s₂ ∈ openInterval c d → s₁ ≤ s₂ →
        (u₀ s₂, u₁ s₂) - (u₀ s₁, u₁ s₁) =
          ∫ s in s₁..s₂, slVecField p q r z g s (u₀ s, u₁ s) := by
      intro s₁ s₂ hs₁ hs₂ hsle
      have hf := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg
        (hsub_ab hs₁) (hsub_ab hs₂) hsle
      have hu_cont : ContinuousOn (fun s ↦ (u₀ s, u₁ s)) (Set.Icc s₁ s₂) :=
        (hu.1.1.prodMk hu.1.2.1).mono (Icc_subset_openInterval hs₁ hs₂)
      have hFi := (intervalIntegrable_iff_integrableOn_Icc_of_le hsle).mpr
        (hf.integrableOn_comp hu_cont)
      apply Prod.ext
      · rw [Prod.fst_sub, intervalIntegral_fst hFi]
        exact (hu.1.2.2 s₁ s₂ hs₁ hs₂ hsle).2
      · rw [Prod.snd_sub, intervalIntegral_snd hFi]
        refine (hu.2.2 s₁ s₂ hs₁ hs₂ hsle).2.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
        dsimp only [slVecField]; ring
    rcases le_total x x₀ with hle | hge
    · have hf := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hx_ab hx₀_ab hle
      have huniq := hf.eqOn_backwardSol_of_eq_sub_intervalIntegral
        ((hu.1.1.prodMk hu.1.2.1).mono (Icc_subset_openInterval hx hx₀))
        (fun t ht ↦ by
          have ht_cd := Icc_subset_openInterval hx hx₀ ht
          have heq := hu_vec t x₀ ht_cd hx₀ ht.2
          rw [hu₀, hu₁] at heq
          exact eq_sub_of_add_eq' (by rw [← heq]; abel))
        ⟨le_rfl, hle⟩
      have hv : x₀ ∈ openInterval a b ∧ x ∈ openInterval a b ∧
          LocallyIntegrableOn (fun s ↦ (r s : ℂ) * g s) (openInterval a b) volume :=
        ⟨hx₀_ab, hx_ab, hg⟩
      unfold slGenPair
      rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_left_of_eq_true (eq_true hle)]
      exact huniq
    · rcases hge.eq_or_lt with rfl | hlt
      · rw [hu₀, hu₁, slGenPair_initial h z hg hx₀_ab]
      · have hf := isCaratheodoryLipschitzOn_slVecField_of_mem h z hg hx₀_ab hx_ab hge
        have huniq := hf.eqOn_forwardSol_of_eq_add_intervalIntegral
          ((hu.1.1.prodMk hu.1.2.1).mono (Icc_subset_openInterval hx₀ hx))
          (fun t ht ↦ by
            have ht_cd := Icc_subset_openInterval hx₀ hx ht
            have heq := hu_vec x₀ t hx₀ ht_cd ht.1
            rw [hu₀, hu₁] at heq
            rw [← heq]; abel)
          ⟨hge, le_rfl⟩
        have hv : x₀ ∈ openInterval a b ∧ x ∈ openInterval a b ∧
            LocallyIntegrableOn (fun s ↦ (r s : ℂ) * g s) (openInterval a b) volume :=
          ⟨hx₀_ab, hx_ab, hg⟩
        have hnle : ¬ x ≤ x₀ := not_le_of_gt hlt
        unfold slGenPair
        rw [dite_eq_left_of_eq_true (eq_true hv), dite_eq_right_of_eq_false (eq_false hnle)]
        exact huniq
  exact ⟨fun x hx ↦ congrArg Prod.fst (hpair x hx), fun x hx ↦ congrArg Prod.snd (hpair x hx)⟩

/-- Global Carathéodory solution `g₀` on `openInterval a b` of the inhomogeneous Sturm–Liouville
initial-value problem `τ g = f`, `g(x₀) = α₀`, `g^{[1]}(x₀) = α₁`. -/
@[expose] def slInhomSol {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (f : ℝ → ℂ) (x₀ : ℝ) (α₀ α₁ : ℂ) (x : ℝ) : ℂ :=
  (slGenPair h 0 f x₀ α₀ α₁ x).1

/-- Quasi-derivative `g₁ = p g₀'` on `openInterval a b` of `slInhomSol h f x₀ α₀ α₁`. -/
@[expose] def slInhomQuasiDeriv {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (f : ℝ → ℂ) (x₀ : ℝ) (α₀ α₁ : ℂ) (x : ℝ) : ℂ :=
  (slGenPair h 0 f x₀ α₀ α₁ x).2

/-- Global Carathéodory solution predicate for `(slInhomSol, slInhomQuasiDeriv)`. -/
theorem isSLQuasiSol_slInhomSol {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    IsSLQuasiSol a b p q r (slInhomSol h f x₀ α₀ α₁) (slInhomQuasiDeriv h f x₀ α₀ α₁) f := by
  have hsol := isSLQuasiSol_slGenPair h 0 hf hx₀ α₀ α₁
  exact hsol.congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring)

@[simp, grind =]
theorem slInhomSol_initial {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {f : ℝ → ℂ} (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    slInhomSol h f x₀ α₀ α₁ x₀ = α₀ :=
  congrArg Prod.fst (slGenPair_initial h 0 hf hx₀ α₀ α₁)

@[simp, grind =]
theorem slInhomQuasiDeriv_initial {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {f : ℝ → ℂ} (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    slInhomQuasiDeriv h f x₀ α₀ α₁ x₀ = α₁ :=
  congrArg Prod.snd (slGenPair_initial h 0 hf hx₀ α₀ α₁)

/-- **Subinterval uniqueness for `slInhomSol`.** Any Carathéodory solution `(u₀, u₁)` of `τ u = f`
on a subinterval `openInterval c d ⊆ openInterval a b` containing `x₀` with `(u₀ x₀, u₁ x₀) =
(α₀, α₁)` agrees with `(slInhomSol, slInhomQuasiDeriv)` on `openInterval c d`. -/
theorem eqOn_slInhomSol_of_isSLQuasiSol_subinterval {a b c d : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (ha : a ≤ c) (hb : d ≤ b) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval c d) {α₀ α₁ : ℂ} {u₀ u₁ : ℝ → ℂ}
    (hu : IsSLQuasiSol c d p q r u₀ u₁ f) (hu₀ : u₀ x₀ = α₀) (hu₁ : u₁ x₀ = α₁) :
    EqOn u₀ (slInhomSol h f x₀ α₀ α₁) (openInterval c d) ∧
      EqOn u₁ (slInhomQuasiDeriv h f x₀ α₀ α₁) (openInterval c d) := by
  have hcd : c < d := hx₀.1.trans hx₀.2
  exact eqOn_slGenPair_of_isSLQuasiSol_subinterval h ha hb 0 hf hx₀
    (hu.congr_rhs (h.mono hcd ha hb) (Eventually.of_forall fun _ ↦ by dsimp only; ring)) hu₀ hu₁

/-- **Global uniqueness for `slInhomSol` on `openInterval a b`.** -/
theorem eqOn_slInhomSol_of_isSLQuasiSol {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {f : ℝ → ℂ}
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) {α₀ α₁ : ℂ} {u₀ u₁ : ℝ → ℂ}
    (hu : IsSLQuasiSol a b p q r u₀ u₁ f) (hu₀ : u₀ x₀ = α₀) (hu₁ : u₁ x₀ = α₁) :
    EqOn u₀ (slInhomSol h f x₀ α₀ α₁) (openInterval a b) ∧
      EqOn u₁ (slInhomQuasiDeriv h f x₀ α₀ α₁) (openInterval a b) :=
  eqOn_slInhomSol_of_isSLQuasiSol_subinterval h le_rfl le_rfl hu.2.1 hx₀ hu hu₀ hu₁

/-- **Linearity of `(slInhomSol, slInhomQuasiDeriv)` in `(f, α₀, α₁)`.** -/
theorem slInhomSol_linear {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (c₁ c₂ : ℂ) {f g : ℝ → ℂ}
    (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    (hg : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ β₀ β₁ : ℂ) :
    EqOn (fun x ↦ c₁ * slInhomSol h f x₀ α₀ α₁ x + c₂ * slInhomSol h g x₀ β₀ β₁ x)
        (slInhomSol h (fun t ↦ c₁ * f t + c₂ * g t) x₀ (c₁ * α₀ + c₂ * β₀) (c₁ * α₁ + c₂ * β₁))
        (openInterval a b) ∧
      EqOn (fun x ↦ c₁ * slInhomQuasiDeriv h f x₀ α₀ α₁ x + c₂ * slInhomQuasiDeriv h g x₀ β₀ β₁ x)
        (slInhomQuasiDeriv h (fun t ↦ c₁ * f t + c₂ * g t) x₀
          (c₁ * α₀ + c₂ * β₀) (c₁ * α₁ + c₂ * β₁))
        (openInterval a b) := by
  have hsol := ((isSLQuasiSol_slInhomSol h hf hx₀ α₀ α₁).smul c₁).add h
    ((isSLQuasiSol_slInhomSol h hg hx₀ β₀ β₁).smul c₂)
  exact eqOn_slInhomSol_of_isSLQuasiSol h hx₀ hsol
    (by simp [slInhomSol_initial h hf hx₀, slInhomSol_initial h hg hx₀])
    (by simp [slInhomQuasiDeriv_initial h hf hx₀, slInhomQuasiDeriv_initial h hg hx₀])

/-- **Conjugation equivariance of `(slInhomSol, slInhomQuasiDeriv)`.** -/
theorem conj_slInhomSol {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {f : ℝ → ℂ} (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    EqOn (fun x ↦ conj (slInhomSol h f x₀ α₀ α₁ x))
        (slInhomSol h (fun t ↦ conj (f t)) x₀ (conj α₀) (conj α₁)) (openInterval a b) ∧
      EqOn (fun x ↦ conj (slInhomQuasiDeriv h f x₀ α₀ α₁ x))
        (slInhomQuasiDeriv h (fun t ↦ conj (f t)) x₀ (conj α₀) (conj α₁)) (openInterval a b) :=
  eqOn_slInhomSol_of_isSLQuasiSol h hx₀ (isSLQuasiSol_slInhomSol h hf hx₀ α₀ α₁).conj
    (by simp [slInhomSol_initial h hf hx₀]) (by simp [slInhomQuasiDeriv_initial h hf hx₀])

/-- **Real-valuedness of `(slInhomSol, slInhomQuasiDeriv)` for real data.** -/
theorem im_slInhomSol_eq_zero {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {f : ℝ → ℂ} (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    (hf_im : ∀ᵐ t ∂volume.restrict (openInterval a b), (f t).im = 0)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) {α₀ α₁ : ℂ}
    (hα₀ : α₀.im = 0) (hα₁ : α₁.im = 0) {x : ℝ} (hx : x ∈ openInterval a b) :
    (slInhomSol h f x₀ α₀ α₁ x).im = 0 ∧ (slInhomQuasiDeriv h f x₀ α₀ α₁ x).im = 0 := by
  have hae_conj : (fun t ↦ conj (f t)) =ᵐ[slMeasure a b r] f := by
    rw [ae_slMeasure_eq h]
    exact hf_im.mono fun t ht ↦ Complex.conj_eq_iff_im.mpr ht
  have hsol_conj := ((isSLQuasiSol_slInhomSol h hf hx₀ α₀ α₁).conj).congr_rhs h hae_conj
  obtain ⟨h0, h1⟩ := eqOn_slInhomSol_of_isSLQuasiSol h hx₀ hsol_conj
    (show conj (slInhomSol h f x₀ α₀ α₁ x₀) = α₀ by
      rw [slInhomSol_initial h hf hx₀, Complex.conj_eq_iff_im.mpr hα₀])
    (show conj (slInhomQuasiDeriv h f x₀ α₀ α₁ x₀) = α₁ by
      rw [slInhomQuasiDeriv_initial h hf hx₀, Complex.conj_eq_iff_im.mpr hα₁])
  exact ⟨Complex.conj_eq_iff_im.mp (h0 hx), Complex.conj_eq_iff_im.mp (h1 hx)⟩

/-! #### Homogeneous solutions, fundamental basis, variation of parameters, and `slSolSpace` -/

/-- Global Carathéodory solution `u` on `openInterval a b` of the homogeneous Sturm–Liouville
equation `(τ - z) u = 0` with `u(x₀) = α₀`, `u^{[1]}(x₀) = α₁`. -/
@[expose] def slHomSol {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) (x₀ : ℝ) (α₀ α₁ : ℂ) (x : ℝ) : ℂ :=
  (slGenPair h z (fun _ ↦ 0) x₀ α₀ α₁ x).1

/-- Quasi-derivative `u^{[1]} = p u'` on `openInterval a b` of `slHomSol h z x₀ α₀ α₁`. -/
@[expose] def slHomQuasiDeriv {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) (x₀ : ℝ) (α₀ α₁ : ℂ) (x : ℝ) : ℂ :=
  (slGenPair h z (fun _ ↦ 0) x₀ α₀ α₁ x).2

/-- Global Carathéodory solution predicate for `(slHomSol, slHomQuasiDeriv)`. -/
theorem isSLQuasiSol_slHomSol {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (z : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    IsSLQuasiSol a b p q r (slHomSol h z x₀ α₀ α₁) (slHomQuasiDeriv h z x₀ α₀ α₁)
      (fun t ↦ z * slHomSol h z x₀ α₀ α₁ t) := by
  have hg0 : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (0 : ℂ)) (openInterval a b) volume := by
    simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ)
  exact (isSLQuasiSol_slGenPair h z hg0 hx₀ α₀ α₁).congr_rhs h
    (Eventually.of_forall fun _ ↦ add_zero _)

@[simp, grind =]
theorem slHomSol_initial {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    slHomSol h z x₀ α₀ α₁ x₀ = α₀ := by
  have hg0 : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (0 : ℂ)) (openInterval a b) volume := by
    simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ)
  exact congrArg Prod.fst (slGenPair_initial h z hg0 hx₀ α₀ α₁)

@[simp, grind =]
theorem slHomQuasiDeriv_initial {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    slHomQuasiDeriv h z x₀ α₀ α₁ x₀ = α₁ := by
  have hg0 : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (0 : ℂ)) (openInterval a b) volume := by
    simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ)
  exact congrArg Prod.snd (slGenPair_initial h z hg0 hx₀ α₀ α₁)

/-- **Uniqueness for homogeneous Sturm–Liouville IVPs on subintervals.** -/
theorem eqOn_slHomSol_of_isSLQuasiSol_subinterval {a b c d : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (ha : a ≤ c) (hb : d ≤ b) (z : ℂ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval c d) {α₀ α₁ : ℂ} {u₀ u₁ : ℝ → ℂ}
    (hu : IsSLQuasiSol c d p q r u₀ u₁ (fun t ↦ z * u₀ t))
    (hu₀ : u₀ x₀ = α₀) (hu₁ : u₁ x₀ = α₁) :
    EqOn u₀ (slHomSol h z x₀ α₀ α₁) (openInterval c d) ∧
      EqOn u₁ (slHomQuasiDeriv h z x₀ α₀ α₁) (openInterval c d) := by
  have hg0 : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * (0 : ℂ)) (openInterval a b) volume := by
    simpa only [mul_zero] using locallyIntegrableOn_const (0 : ℂ)
  have hcd : c < d := hx₀.1.trans hx₀.2
  exact eqOn_slGenPair_of_isSLQuasiSol_subinterval h ha hb z hg0 hx₀
    (hu.congr_rhs (h.mono hcd ha hb) (Eventually.of_forall fun _ ↦ (add_zero _).symm)) hu₀ hu₁

/-- **Global uniqueness for homogeneous Sturm–Liouville IVPs on `openInterval a b`.** -/
theorem eqOn_slHomSol_of_isSLQuasiSol {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (z : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b)
    {α₀ α₁ : ℂ} {u₀ u₁ : ℝ → ℂ} (hu : IsSLQuasiSol a b p q r u₀ u₁ (fun t ↦ z * u₀ t))
    (hu₀ : u₀ x₀ = α₀) (hu₁ : u₁ x₀ = α₁) :
    EqOn u₀ (slHomSol h z x₀ α₀ α₁) (openInterval a b) ∧
      EqOn u₁ (slHomQuasiDeriv h z x₀ α₀ α₁) (openInterval a b) :=
  eqOn_slHomSol_of_isSLQuasiSol_subinterval h le_rfl le_rfl z hx₀ hu hu₀ hu₁

/-- **Linearity of `(slHomSol, slHomQuasiDeriv)` in `(α₀, α₁)`.** -/
theorem slHomSol_linear {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z c₁ c₂ : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ β₀ β₁ : ℂ) :
    EqOn (fun x ↦ c₁ * slHomSol h z x₀ α₀ α₁ x + c₂ * slHomSol h z x₀ β₀ β₁ x)
        (slHomSol h z x₀ (c₁ * α₀ + c₂ * β₀) (c₁ * α₁ + c₂ * β₁)) (openInterval a b) ∧
      EqOn (fun x ↦ c₁ * slHomQuasiDeriv h z x₀ α₀ α₁ x + c₂ * slHomQuasiDeriv h z x₀ β₀ β₁ x)
        (slHomQuasiDeriv h z x₀ (c₁ * α₀ + c₂ * β₀) (c₁ * α₁ + c₂ * β₁)) (openInterval a b) := by
  have hsol := (((isSLQuasiSol_slHomSol h z hx₀ α₀ α₁).smul c₁).add h
    ((isSLQuasiSol_slHomSol h z hx₀ β₀ β₁).smul c₂)).congr_rhs h
    (Eventually.of_forall (p := fun t ↦
      c₁ * (z * slHomSol h z x₀ α₀ α₁ t) + c₂ * (z * slHomSol h z x₀ β₀ β₁ t) =
        z * (c₁ * slHomSol h z x₀ α₀ α₁ t + c₂ * slHomSol h z x₀ β₀ β₁ t))
      fun t ↦ by ring)
  exact eqOn_slHomSol_of_isSLQuasiSol h z hx₀ hsol
    (by simp [slHomSol_initial h z hx₀]) (by simp [slHomQuasiDeriv_initial h z hx₀])

/-- **Conjugation equivariance of `(slHomSol, slHomQuasiDeriv)`.** -/
theorem conj_slHomSol {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) (α₀ α₁ : ℂ) :
    EqOn (fun x ↦ conj (slHomSol h z x₀ α₀ α₁ x))
        (slHomSol h (conj z) x₀ (conj α₀) (conj α₁)) (openInterval a b) ∧
      EqOn (fun x ↦ conj (slHomQuasiDeriv h z x₀ α₀ α₁ x))
        (slHomQuasiDeriv h (conj z) x₀ (conj α₀) (conj α₁)) (openInterval a b) := by
  have hsol := ((isSLQuasiSol_slHomSol h z hx₀ α₀ α₁).conj).congr_rhs h
    (Eventually.of_forall fun _ ↦ map_mul _ _ _)
  exact eqOn_slHomSol_of_isSLQuasiSol h (conj z) hx₀ hsol
    (by simp [slHomSol_initial h z hx₀]) (by simp [slHomQuasiDeriv_initial h z hx₀])

/-- **Real-valuedness of `(slHomSol, slHomQuasiDeriv)` for real `z, α₀, α₁`.** -/
theorem im_slHomSol_eq_zero {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {z : ℂ} (hz : z.im = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) {α₀ α₁ : ℂ}
    (hα₀ : α₀.im = 0) (hα₁ : α₁.im = 0) {x : ℝ} (hx : x ∈ openInterval a b) :
    (slHomSol h z x₀ α₀ α₁ x).im = 0 ∧ (slHomQuasiDeriv h z x₀ α₀ α₁ x).im = 0 := by
  obtain ⟨h0, h1⟩ := conj_slHomSol h z hx₀ α₀ α₁
  rw [Complex.conj_eq_iff_im.mpr hz, Complex.conj_eq_iff_im.mpr hα₀,
    Complex.conj_eq_iff_im.mpr hα₁] at h0 h1
  exact ⟨Complex.conj_eq_iff_im.mp (h0 hx), Complex.conj_eq_iff_im.mp (h1 hx)⟩

/-- **Unit Wronskian of the canonical fundamental basis `(u₁, u₂)` at `x₀`.** -/
theorem wronskian_slHomSol_basis {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) {x₀ x : ℝ} (hx₀ : x₀ ∈ openInterval a b) (hx : x ∈ openInterval a b) :
    slWronskian (slHomSol h z x₀ 1 0) (slHomQuasiDeriv h z x₀ 1 0)
      (slHomSol h z x₀ 0 1) (slHomQuasiDeriv h z x₀ 0 1) x = 1 := by
  rw [slWronskian_eq_const_of_hom h (isSLQuasiSol_slHomSol h z hx₀ 1 0)
    (isSLQuasiSol_slHomSol h z hx₀ 0 1) hx₀ hx]
  simp [slHomSol_initial h z hx₀, slHomQuasiDeriv_initial h z hx₀]

/-- **Variation of parameters.** For any Wronskian-1 pair `(u₁, u₂)` of homogeneous solutions of
`(τ - z) u = 0` on `openInterval a b` and any solution `(v₀, v₁)` of `(τ - z) v = g` on
`openInterval a b`, for all `x₀, x ∈ openInterval a b`,
`v₀ x = W(u₁, v)(x₀) u₂ x - W(u₂, v)(x₀) u₁ x + ∫ t in x₀..x, r t (u₁ x u₂ t - u₂ x u₁ t) g t`
and analogously for `v₁ x`. -/
theorem variation_of_parameters {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    {z : ℂ} {u₁ u₁' u₂ u₂' v₀ v₁ g : ℝ → ℂ}
    (hu₁ : IsSLQuasiSol a b p q r u₁ u₁' (fun t ↦ z * u₁ t))
    (hu₂ : IsSLQuasiSol a b p q r u₂ u₂' (fun t ↦ z * u₂ t))
    (hW : ∀ t ∈ openInterval a b, slWronskian u₁ u₁' u₂ u₂' t = 1)
    (hg : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * g t) (openInterval a b) volume)
    (hv : IsSLQuasiSol a b p q r v₀ v₁ (fun t ↦ z * v₀ t + g t))
    {x₀ x : ℝ} (hx₀ : x₀ ∈ openInterval a b) (hx : x ∈ openInterval a b) :
    v₀ x = slWronskian u₁ u₁' v₀ v₁ x₀ * u₂ x - slWronskian u₂ u₂' v₀ v₁ x₀ * u₁ x +
        (∫ t in x₀..x, (r t : ℂ) * (u₁ x * u₂ t - u₂ x * u₁ t) * g t) ∧
      v₁ x = slWronskian u₁ u₁' v₀ v₁ x₀ * u₂' x - slWronskian u₂ u₂' v₀ v₁ x₀ * u₁' x +
        (∫ t in x₀..x, (r t : ℂ) * (u₁' x * u₂ t - u₂' x * u₁ t) * g t) := by
  have hW1 : slWronskian u₁ u₁' v₀ v₁ x = slWronskian u₁ u₁' v₀ v₁ x₀ -
      ∫ t in x₀..x, (r t : ℂ) * u₁ t * g t := by
    have hsub := slWronskian_sub_eq_integral h hu₁ hv hx₀ hx
    have heq : (∫ t in x₀..x, (r t : ℂ) * (z * u₁ t * v₀ t - u₁ t * (z * v₀ t + g t))) =
        -∫ t in x₀..x, (r t : ℂ) * u₁ t * g t := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    linear_combination hsub + heq
  have hW2 : slWronskian u₂ u₂' v₀ v₁ x = slWronskian u₂ u₂' v₀ v₁ x₀ -
      ∫ t in x₀..x, (r t : ℂ) * u₂ t * g t := by
    have hsub := slWronskian_sub_eq_integral h hu₂ hv hx₀ hx
    have heq : (∫ t in x₀..x, (r t : ℂ) * (z * u₂ t * v₀ t - u₂ t * (z * v₀ t + g t))) =
        -∫ t in x₀..x, (r t : ℂ) * u₂ t * g t := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    linear_combination hsub + heq
  have hsub_uIcc : Set.uIcc x₀ x ⊆ openInterval a b := by
    rcases le_total x₀ x with hle | hge
    · rw [uIcc_of_le hle]; exact Icc_subset_openInterval hx₀ hx
    · rw [uIcc_of_ge hge]; exact Icc_subset_openInterval hx hx₀
  have hgi_uIcc : IntegrableOn (fun t ↦ (r t : ℂ) * g t) (Set.uIcc x₀ x) volume :=
    hg.integrableOn_compact_subset hsub_uIcc isCompact_uIcc
  have hi_cont : ∀ {w : ℝ → ℂ}, ContinuousOn w (openInterval a b) →
      IntervalIntegrable (fun t ↦ (r t : ℂ) * w t * g t) volume x₀ x := by
    intro w hw
    rw [intervalIntegrable_iff]
    obtain ⟨M, hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn (hw.mono hsub_uIcc)
    have hdom : IntegrableOn (fun t ↦ ‖(r t : ℂ) * g t‖ * max M 0) (Set.uIoc x₀ x) volume :=
      (hgi_uIcc.mono_set uIoc_subset_uIcc).norm.mul_const (max M 0)
    refine hdom.mono'
      ((((hw.mono (uIoc_subset_uIcc.trans hsub_uIcc)).aestronglyMeasurable
        measurableSet_uIoc).mul
        (hgi_uIcc.mono_set uIoc_subset_uIcc).aestronglyMeasurable).congr
        (Eventually.of_forall fun t ↦ by dsimp only [Pi.mul_apply]; ring)) ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
    calc ‖(r t : ℂ) * w t * g t‖
        = ‖(r t : ℂ) * g t‖ * ‖w t‖ := by
          rw [norm_mul, norm_mul, norm_mul]; ring
      _ ≤ ‖(r t : ℂ) * g t‖ * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM t (uIoc_subset_uIcc ht)).trans (le_max_left M 0))
            (norm_nonneg _)
  have hi1 := hi_cont hu₁.1.1
  have hi2 := hi_cont hu₂.1.1
  have hWx := hW x hx
  have hv0_alg : v₀ x = slWronskian u₁ u₁' v₀ v₁ x * u₂ x -
      slWronskian u₂ u₂' v₀ v₁ x * u₁ x := by
    calc v₀ x = (slWronskian u₁ u₁' u₂ u₂' x) * v₀ x := by rw [hWx, one_mul]
      _ = slWronskian u₁ u₁' v₀ v₁ x * u₂ x - slWronskian u₂ u₂' v₀ v₁ x * u₁ x := by
          simp only [slWronskian_apply]; ring
  have hv1_alg : v₁ x = slWronskian u₁ u₁' v₀ v₁ x * u₂' x -
      slWronskian u₂ u₂' v₀ v₁ x * u₁' x := by
    calc v₁ x = (slWronskian u₁ u₁' u₂ u₂' x) * v₁ x := by rw [hWx, one_mul]
      _ = slWronskian u₁ u₁' v₀ v₁ x * u₂' x - slWronskian u₂ u₂' v₀ v₁ x * u₁' x := by
          simp only [slWronskian_apply]; ring
  constructor
  · rw [hv0_alg, hW1, hW2]
    have hint_eq : (∫ t in x₀..x, (r t : ℂ) * (u₁ x * u₂ t - u₂ x * u₁ t) * g t) =
        u₁ x * (∫ t in x₀..x, (r t : ℂ) * u₂ t * g t) -
          u₂ x * (∫ t in x₀..x, (r t : ℂ) * u₁ t * g t) := by
      have hcongr : (fun t ↦ (r t : ℂ) * (u₁ x * u₂ t - u₂ x * u₁ t) * g t) =
          fun t ↦ u₁ x * ((r t : ℂ) * u₂ t * g t) - u₂ x * ((r t : ℂ) * u₁ t * g t) :=
        funext fun _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_eq]; ring
  · rw [hv1_alg, hW1, hW2]
    have hint_eq : (∫ t in x₀..x, (r t : ℂ) * (u₁' x * u₂ t - u₂' x * u₁ t) * g t) =
        u₁' x * (∫ t in x₀..x, (r t : ℂ) * u₂ t * g t) -
          u₂' x * (∫ t in x₀..x, (r t : ℂ) * u₁ t * g t) := by
      have hcongr : (fun t ↦ (r t : ℂ) * (u₁' x * u₂ t - u₂' x * u₁ t) * g t) =
          fun t ↦ u₁' x * ((r t : ℂ) * u₂ t * g t) - u₂' x * ((r t : ℂ) * u₁ t * g t) :=
        funext fun _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_sub (hi2.const_mul _) (hi1.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hint_eq]; ring

/-- Variation-of-parameters formula specialized to `slInhomSol` at `z = 0` in terms of the
canonical fundamental basis at `x₀`. -/
theorem slInhomSol_eq_variation_of_parameters {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) {f : ℝ → ℂ}
    (hf : LocallyIntegrableOn (fun t ↦ (r t : ℂ) * f t) (openInterval a b) volume)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ openInterval a b) (hx : x ∈ openInterval a b) (α₀ α₁ : ℂ) :
    let u₁ := slHomSol h 0 x₀ 1 0
    let u₂ := slHomSol h 0 x₀ 0 1
    slInhomSol h f x₀ α₀ α₁ x = α₀ * u₁ x + α₁ * u₂ x +
      ∫ t in x₀..x, (r t : ℂ) * (u₁ x * u₂ t - u₂ x * u₁ t) * f t := by
  intro u₁ u₂
  have hvop := (variation_of_parameters h (isSLQuasiSol_slHomSol h 0 hx₀ 1 0)
    (isSLQuasiSol_slHomSol h 0 hx₀ 0 1) (fun t ht ↦ wronskian_slHomSol_basis h 0 hx₀ ht) hf
    ((isSLQuasiSol_slInhomSol h hf hx₀ α₀ α₁).congr_rhs h
      (Eventually.of_forall fun _ ↦ by simp)) hx₀ hx).1
  rw [hvop]
  simp only [slWronskian_apply, slHomSol_initial h 0 hx₀, slHomQuasiDeriv_initial h 0 hx₀,
    slInhomSol_initial h hf hx₀, slInhomQuasiDeriv_initial h hf hx₀]
  ring

/-- The 2-dimensional global homogeneous solution submodule on `openInterval a b` of
`(τ - z) u = 0`. -/
@[expose] def slSolSpace {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    Submodule ℂ (openInterval a b → ℂ) where
  carrier := {u | ∃ g₀ g₁ : ℝ → ℂ,
    IsSLQuasiSol a b p q r g₀ g₁ (fun t ↦ z * g₀ t) ∧ ∀ x : openInterval a b, u x = g₀ x}
  zero_mem' := ⟨fun _ ↦ 0, fun _ ↦ 0, by
    simpa only [mul_zero] using IsSLQuasiSol.zero a b p q r, fun _ ↦ rfl⟩
  add_mem' := by
    rintro u v ⟨f₀, f₁, hf, hfu⟩ ⟨g₀, g₁, hg, hgv⟩
    exact ⟨fun t ↦ f₀ t + g₀ t, fun t ↦ f₁ t + g₁ t,
      (hf.add h hg).congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring),
      fun x ↦ by simp [hfu x, hgv x]⟩
  smul_mem' := by
    rintro c₀ u ⟨g₀, g₁, hg, hgu⟩
    exact ⟨fun t ↦ c₀ * g₀ t, fun t ↦ c₀ * g₁ t,
      (hg.smul c₀).congr_rhs h (Eventually.of_forall fun _ ↦ by dsimp only; ring),
      fun x ↦ by simp [hgu x]⟩

/-- Definitional carrier characterization of `slSolSpace`. -/
theorem slSolSpace_def {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    (slSolSpace h z : Set (openInterval a b → ℂ)) =
      {u | ∃ g₀ g₁ : ℝ → ℂ,
        IsSLQuasiSol a b p q r g₀ g₁ (fun t ↦ z * g₀ t) ∧ ∀ x : openInterval a b, u x = g₀ x} :=
  rfl

@[simp, grind =]
theorem mem_slSolSpace_iff {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r)
    (z : ℂ) (u : openInterval a b → ℂ) :
    u ∈ slSolSpace h z ↔ ∃ g₀ g₁ : ℝ → ℂ,
      IsSLQuasiSol a b p q r g₀ g₁ (fun t ↦ z * g₀ t) ∧ ∀ x : openInterval a b, u x = g₀ x :=
  Iff.rfl

/-- Linear isomorphism `(ℂ × ℂ) ≃ₗ[ℂ] slSolSpace h z` sending initial data `(α₀, α₁)` at `x₀` to
the global homogeneous solution `slHomSol h z x₀ α₀ α₁`. -/
def slSolSpaceEquiv {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r) (z : ℂ)
    {x₀ : ℝ} (hx₀ : x₀ ∈ openInterval a b) :
    (ℂ × ℂ) ≃ₗ[ℂ] slSolSpace h z :=
  LinearEquiv.ofBijective
    ({ toFun := fun α : ℂ × ℂ ↦ ⟨fun x ↦ slHomSol h z x₀ α.1 α.2 x,
        ⟨slHomSol h z x₀ α.1 α.2, slHomQuasiDeriv h z x₀ α.1 α.2,
          isSLQuasiSol_slHomSol h z hx₀ α.1 α.2, fun _ ↦ rfl⟩⟩
       map_add' := fun α β ↦ Subtype.ext <| funext fun x ↦ by
         have hlin := (slHomSol_linear h z 1 1 hx₀ α.1 α.2 β.1 β.2).1 x.2
         change slHomSol h z x₀ (α.1 + β.1) (α.2 + β.2) x =
           slHomSol h z x₀ α.1 α.2 x + slHomSol h z x₀ β.1 β.2 x
         simpa only [one_mul] using hlin.symm
       map_smul' := fun c₀ α ↦ Subtype.ext <| funext fun x ↦ by
         have hlin := (slHomSol_linear h z c₀ 0 hx₀ α.1 α.2 0 0).1 x.2
         change slHomSol h z x₀ (c₀ * α.1) (c₀ * α.2) x = c₀ * slHomSol h z x₀ α.1 α.2 x
         simpa only [zero_mul, add_zero] using hlin.symm } :
      (ℂ × ℂ) →ₗ[ℂ] slSolSpace h z)
    ⟨fun α β hαβ ↦ by
      have h0_eq : EqOn (slHomSol h z x₀ α.1 α.2) (slHomSol h z x₀ β.1 β.2)
          (openInterval a b) := fun x hx ↦
        congrArg (fun u : slSolSpace h z ↦ (u : openInterval a b → ℂ) ⟨x, hx⟩) hαβ
      have hae : slHomSol h z x₀ α.1 α.2 =ᵐ[slMeasure a b r] slHomSol h z x₀ β.1 β.2 := by
        rw [ae_slMeasure_eq h]
        filter_upwards [ae_restrict_mem (MeasurableSet.openInterval a b)] with x hx
        exact h0_eq hx
      obtain ⟨h0, h1⟩ := (isSLQuasiSol_slHomSol h z hx₀ α.1 α.2).1.eqOn_of_ae_eq h
        (isSLQuasiSol_slHomSol h z hx₀ β.1 β.2).1 hae
      have heq0 := h0 hx₀
      have heq1 := h1 hx₀
      simp only [slHomSol_initial h z hx₀, slHomQuasiDeriv_initial h z hx₀] at heq0 heq1
      exact Prod.ext heq0 heq1,
    fun ⟨u, hu_mem⟩ ↦ by
      rcases hu_mem with ⟨g₀, g₁, hg, hu⟩
      refine ⟨(g₀ x₀, g₁ x₀), Subtype.ext <| funext fun x ↦ ?_⟩
      change slHomSol h z x₀ (g₀ x₀) (g₁ x₀) x = u x
      rw [hu x, ((eqOn_slHomSol_of_isSLQuasiSol h z hx₀ hg rfl rfl).1 x.2)]⟩

instance finiteDimensional_slSolSpace {a b : EReal} {p q r : ℝ → ℝ}
    (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    FiniteDimensional ℂ (slSolSpace h z) := by
  obtain ⟨x₀, hx₀⟩ := nonempty_openInterval h.lt
  exact (slSolSpaceEquiv h z hx₀).finiteDimensional

/-- The homogeneous solution space `slSolSpace h z` has complex dimension `2`. -/
@[simp]
theorem finrank_slSolSpace {a b : EReal} {p q r : ℝ → ℝ} (h : Hypothesis2_1 a b p q r) (z : ℂ) :
    Module.finrank ℂ (slSolSpace h z) = 2 := by
  obtain ⟨x₀, hx₀⟩ := nonempty_openInterval h.lt
  rw [← (slSolSpaceEquiv h z hx₀).finrank_eq, Module.finrank_prod, Module.finrank_self]

end Papers.arxiv_2110_15913
