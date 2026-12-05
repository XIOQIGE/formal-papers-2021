module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00045.GreensFunction
public import Papers.arxiv_2106_00045.Preliminaries

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Auxiliary Lemmas for Linear Boundary Value Problem Equivalence

Provides helper definitions and analytic lemmas supporting the equivalence between classical
solutions of the linear $\varphi$-Riemann–Liouville boundary value problem and its Green's
function integral representation (`` of `arXiv:2106.00045v1`):

- `Papers.arxiv_2106_00045.bvpCoeffOne`, `Papers.arxiv_2106_00045.bvpCoeffOne_def`.
- `Papers.arxiv_2106_00045.integral_greensFun_eq_neg_integral_add_c1`.
- `Papers.arxiv_2106_00045.hasDerivWithinAt_psiRiemannLiouvilleIntegral_Icc`,
  `Papers.arxiv_2106_00045.hasDerivWithinAt_phiShift_rpow_Icc`.
- `Papers.arxiv_2106_00045.psiRiemannLiouvilleDeriv_eq_order_three`.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2106_00045

section BvpHelpers

/-- Boundary coefficient $c_1$ appearing in the Green's representation of the linear BVP. -/
noncomputable def bvpCoeffOne (φ : ℝ → ℝ) (α β η : ℝ) (h : ℝ → ℝ) : ℝ :=
  (1 / (muConst φ α β η * Real.Gamma α)) *
    ((α - 1) * deriv φ 1 *
        (∫ s in Ioo 0 1, deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s) -
      β * (∫ s in Ioo 0 η, deriv φ s * (φ η - φ s) ^ (α - 1) * h s))

/-- Definitional unfolding of `bvpCoeffOne`. -/
lemma bvpCoeffOne_def (φ : ℝ → ℝ) (α β η : ℝ) (h : ℝ → ℝ) :
    bvpCoeffOne φ α β η h =
      (1 / (muConst φ α β η * Real.Gamma α)) *
        ((α - 1) * deriv φ 1 *
            (∫ s in Ioo 0 1, deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s) -
          β * (∫ s in Ioo 0 η, deriv φ s * (φ η - φ s) ^ (α - 1) * h s)) := by
  rw [bvpCoeffOne]

/-- Representation of the Green's function integral
$\int_0^1 \mathcal{G}(t, s) \varphi'(s) h(s)\,ds$ in terms of the fractional integral
$I_{0^+}^{\alpha, \varphi} h(t)$ and the boundary coefficient $c_1$. -/
lemma integral_greensFun_eq_neg_integral_add_c1
    {φ : ℝ → ℝ} {α β η : ℝ} {h : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1)
    (hμ : muConst φ α β η ≠ 0) (hh : ContinuousOn h (Icc 0 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ s in (0 : ℝ)..1, greensFun φ α β η t s * deriv φ s * h s) =
        -psiRiemannLiouvilleIntegral φ α 0 h t +
          bvpCoeffOne φ α β η h * (phiShift φ t) ^ (α - 1) := by
  intro t ht
  have hGam_ne : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hcont_t1 : ContinuousOn (fun s : ℝ ↦ (φ 1 - φ s) ^ (α - 2) * deriv φ s * h s) (Icc 0 1) :=
    (((continuousOn_const.sub hφ.continuousOn).rpow_const fun _ _ ↦ Or.inr (by linarith)).mul
      hφ.continuousOn_deriv).mul hh
  have hint1 : IntegrableOn (fun s : ℝ ↦ deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s) (Ioo 0 1) := by
    have heq : EqOn (fun s : ℝ ↦ deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s)
        (fun s : ℝ ↦ (φ 1 - φ s) ^ (α - 2) * deriv φ s * h s) (Ioo 0 1) := fun s _ ↦ by ring
    exact (hcont_t1.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun heq.symm
      measurableSet_Ioo
  have hcont_tη :
      ContinuousOn (fun s : ℝ ↦ (φ η - φ s) ^ (α - 1) * deriv φ s * h s) (Icc 0 η) := by
    have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) hη.2
    refine (((continuousOn_const.sub (hφ.continuousOn.mono hsub)).rpow_const
      fun _ _ ↦ Or.inr (by linarith)).mul (hφ.continuousOn_deriv.mono hsub)).mul (hh.mono hsub)
  have hint2 : IntegrableOn (fun s : ℝ ↦ deriv φ s * (φ η - φ s) ^ (α - 1) * h s) (Ioo 0 η) := by
    have heq : EqOn (fun s : ℝ ↦ deriv φ s * (φ η - φ s) ^ (α - 1) * h s)
        (fun s : ℝ ↦ (φ η - φ s) ^ (α - 1) * deriv φ s * h s) (Ioo 0 η) := fun s _ ↦ by ring
    exact (hcont_tη.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun heq.symm
      measurableSet_Ioo
  have hcont_tt :
      ContinuousOn (fun s : ℝ ↦ (φ t - φ s) ^ (α - 1) * deriv φ s * h s) (Icc 0 t) := by
    have hsub := Icc_subset_Icc (le_refl (0 : ℝ)) ht.2
    refine (((continuousOn_const.sub (hφ.continuousOn.mono hsub)).rpow_const
      fun _ _ ↦ Or.inr (by linarith)).mul (hφ.continuousOn_deriv.mono hsub)).mul (hh.mono hsub)
  have hint3 : IntegrableOn (fun s : ℝ ↦ deriv φ s * (φ t - φ s) ^ (α - 1) * h s) (Ioo 0 t) := by
    have heq : EqOn (fun s : ℝ ↦ deriv φ s * (φ t - φ s) ^ (α - 1) * h s)
        (fun s : ℝ ↦ (φ t - φ s) ^ (α - 1) * deriv φ s * h s) (Ioo 0 t) := fun s _ ↦ by ring
    exact (hcont_tt.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun heq.symm
      measurableSet_Ioo
  have hterm1_int : IntegrableOn (fun s : ℝ ↦
      (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) *
        deriv φ s * h s) (Ioo 0 1) := by
    have heq : EqOn (fun s : ℝ ↦
          (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) *
            deriv φ s * h s)
        (fun s : ℝ ↦ ((phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1)) *
          (deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s)) (Ioo 0 1) := fun s _ ↦ by ring
    have hmul : IntegrableOn
        (fun s : ℝ ↦ ((phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1)) *
          (deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s)) (Ioo 0 1) := hint1.const_mul _
    exact hmul.congr_fun heq.symm measurableSet_Ioo
  have hterm2_int : IntegrableOn (fun s : ℝ ↦
      if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
        deriv φ s * h s else 0) (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo (f := fun s : ℝ ↦
      if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
        deriv φ s * h s else 0) (a := 0) (b := 1)]
    have hpart : (Ioc (0 : ℝ) 1) = Ioc (0 : ℝ) η ∪ Ioc η 1 :=
      (Ioc_union_Ioc_eq_Ioc hη.1.le hη.2).symm
    rw [hpart]
    refine IntegrableOn.union ?_ ?_
    · have heq : EqOn (fun s : ℝ ↦
            if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
              deriv φ s * h s else 0)
          (fun s : ℝ ↦ ((phiShift φ t) ^ (α - 1) * β) *
            (deriv φ s * (φ η - φ s) ^ (α - 1) * h s)) (Ioc 0 η) := fun s hs ↦ by
        dsimp only
        rw [ite_eq_left_iff.mpr fun h_not ↦ (h_not hs.2).elim]
        ring
      have hint2_ioc : IntegrableOn (fun s : ℝ ↦ deriv φ s * (φ η - φ s) ^ (α - 1) * h s)
          (Ioc 0 η) :=
        (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun s : ℝ ↦
          deriv φ s * (φ η - φ s) ^ (α - 1) * h s) (a := 0) (b := η)).mpr hint2
      have hmul : IntegrableOn (fun s : ℝ ↦ ((phiShift φ t) ^ (α - 1) * β) *
          (deriv φ s * (φ η - φ s) ^ (α - 1) * h s)) (Ioc 0 η) := hint2_ioc.const_mul _
      exact hmul.congr_fun heq.symm measurableSet_Ioc
    · have heq : EqOn (fun s : ℝ ↦
            if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
              deriv φ s * h s else 0)
          (fun _ : ℝ ↦ (0 : ℝ)) (Ioc η 1) := fun s hs ↦ by
        dsimp only
        exact ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hs.1 hle).elim
      exact (integrableOn_zero (μ := volume) (s := Ioc η 1)).congr_fun heq.symm measurableSet_Ioc
  have hterm3_int : IntegrableOn (fun s : ℝ ↦
      if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) * deriv φ s * h s else 0)
      (Ioo 0 1) := by
    rw [← integrableOn_Ioc_iff_integrableOn_Ioo (f := fun s : ℝ ↦
      if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) *
        deriv φ s * h s else 0) (a := 0) (b := 1)]
    have hpart : (Ioc (0 : ℝ) 1) = Ioc (0 : ℝ) t ∪ Ioc t 1 :=
      (Ioc_union_Ioc_eq_Ioc ht.1 ht.2).symm
    rw [hpart]
    refine IntegrableOn.union ?_ ?_
    · have heq : EqOn (fun s : ℝ ↦
            if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) *
              deriv φ s * h s else 0)
          (fun s : ℝ ↦ muConst φ α β η * (deriv φ s * (φ t - φ s) ^ (α - 1) * h s))
          (Ioc 0 t) := fun s hs ↦ by
        dsimp only
        rw [ite_eq_left_iff.mpr fun h_not ↦ (h_not hs.2).elim]
        ring
      have hint3_ioc : IntegrableOn (fun s : ℝ ↦ deriv φ s * (φ t - φ s) ^ (α - 1) * h s)
          (Ioc 0 t) :=
        (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun s : ℝ ↦
          deriv φ s * (φ t - φ s) ^ (α - 1) * h s) (a := 0) (b := t)).mpr hint3
      have hmul : IntegrableOn
          (fun s : ℝ ↦ muConst φ α β η * (deriv φ s * (φ t - φ s) ^ (α - 1) * h s))
          (Ioc 0 t) := hint3_ioc.const_mul _
      exact hmul.congr_fun heq.symm measurableSet_Ioc
    · have heq : EqOn (fun s : ℝ ↦
            if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) *
              deriv φ s * h s else 0)
          (fun _ : ℝ ↦ (0 : ℝ)) (Ioc t 1) := fun s hs ↦ by
        dsimp only
        exact ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hs.1 hle).elim
      exact (integrableOn_zero (μ := volume) (s := Ioc t 1)).congr_fun heq.symm measurableSet_Ioc
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hfun_eq : EqOn (fun s : ℝ ↦ greensFun φ α β η t s * deriv φ s * h s)
      (fun s : ℝ ↦ (1 / (muConst φ α β η * Real.Gamma α)) *
        (((phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) *
            deriv φ s * h s -
          (if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
            deriv φ s * h s else 0)) -
          (if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) *
            deriv φ s * h s else 0)))
      (Ioo 0 1) := fun s _ ↦ by
    dsimp only
    rw [greensFun_eq_sum]
    split_ifs <;> ring
  rw [setIntegral_congr_fun measurableSet_Ioo hfun_eq, integral_const_mul]
  let f1 : ℝ → ℝ := fun s ↦
    (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) * deriv φ s * h s
  let f2 : ℝ → ℝ := fun s ↦
    if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
      deriv φ s * h s else 0
  let f3 : ℝ → ℝ := fun s ↦
    if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) * deriv φ s * h s else 0
  have hint_sub12 :
      (∫ s in Ioo (0 : ℝ) 1, (f1 s - f2 s) - f3 s) =
        ((∫ s in Ioo (0 : ℝ) 1, f1 s) - (∫ s in Ioo (0 : ℝ) 1, f2 s)) -
          ∫ s in Ioo (0 : ℝ) 1, f3 s := by
    rw [integral_sub (f := fun s ↦ f1 s - f2 s) (g := f3) (hterm1_int.sub hterm2_int) hterm3_int,
      integral_sub (f := f1) (g := f2) hterm1_int hterm2_int]
  change (1 / (muConst φ α β η * Real.Gamma α)) *
      (∫ s in Ioo (0 : ℝ) 1, (f1 s - f2 s) - f3 s) = _
  rw [hint_sub12]
  have hi1 : (∫ s in Ioo (0 : ℝ) 1,
      (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) *
        deriv φ s * h s) =
      (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1) *
        ∫ s in Ioo (0 : ℝ) 1, deriv φ s * (φ 1 - φ s) ^ (α - 2) * h s := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hi2 : (∫ s in Ioo (0 : ℝ) 1,
      if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
        deriv φ s * h s else 0) =
      (phiShift φ t) ^ (α - 1) * β *
        ∫ s in Ioo (0 : ℝ) η, deriv φ s * (φ η - φ s) ^ (α - 1) * h s := by
    have hcongr_ind : (∫ s in Ioc (0 : ℝ) 1,
        if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) *
          deriv φ s * h s else 0) =
        ∫ s in Ioc (0 : ℝ) 1, (Iic η).indicator (fun s ↦ (phiShift φ t) ^ (α - 1) *
          (β * (φ η - φ s) ^ (α - 1)) * deriv φ s * h s) s :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        by_cases hle : s ≤ η <;> simp [hle]
    rw [← integral_Ioc_eq_integral_Ioo, hcongr_ind,
      setIntegral_indicator measurableSet_Iic,
      Ioc_inter_Iic, min_eq_right hη.2, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by ring
  have hi3 : (∫ s in Ioo (0 : ℝ) 1,
      if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) * deriv φ s * h s else 0) =
      muConst φ α β η * Real.Gamma α * psiRiemannLiouvilleIntegral φ α 0 h t := by
    have hcongr_ind : (∫ s in Ioc (0 : ℝ) 1,
        if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) *
          deriv φ s * h s else 0) =
        ∫ s in Ioc (0 : ℝ) 1, (Iic t).indicator (fun s ↦ muConst φ α β η *
          (φ t - φ s) ^ (α - 1) * deriv φ s * h s) s :=
      setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by
        by_cases hle : s ≤ t <;> simp [hle]
    rw [← integral_Ioc_eq_integral_Ioo, hcongr_ind,
      setIntegral_indicator measurableSet_Iic,
      Ioc_inter_Iic, min_eq_right ht.2, integral_Ioc_eq_integral_Ioo,
      psiRiemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [smul_eq_mul]
    field_simp [hGam_ne]
  rw [hi1, hi2, hi3, bvpCoeffOne_def]
  field_simp [hμ, hGam_ne]
  ring

private lemma continuousOn_Icc_riemannLiouvilleIntegral_one_aux
    {c d : ℝ} (hcd : c < d) {v : ℝ → ℝ} (hv : ContinuousOn v (Icc c d)) :
    ∀ w ∈ Icc c d, HasDerivWithinAt (riemannLiouvilleIntegral 1 c v) (v w) (Icc c d) w := by
  let clamp : ℝ → ℝ := fun z ↦ max c (min d z)
  have hmem : ∀ z, clamp z ∈ Icc c d := fun z ↦ ⟨le_max_left _ _, max_le hcd.le (min_le_left _ _)⟩
  have hv_ext_cont : Continuous fun z ↦ v (clamp z) :=
    hv.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hmem
  have hv_ext_eq : EqOn (fun z ↦ v (clamp z)) v (Icc c d) := fun z hz ↦ by
    simp [clamp, min_eq_right hz.2, max_eq_right hz.1]
  have hrl_eq : EqOn (riemannLiouvilleIntegral 1 c v) (fun y ↦ ∫ z in c..y, v (clamp z))
      (Icc c d) := fun y hy ↦ by
    rw [riemannLiouvilleIntegral_one, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hy.1]
    exact intervalIntegral.integral_congr fun z hz ↦ by
      rw [uIcc_of_le hy.1] at hz
      exact (hv_ext_eq ⟨hz.1, hz.2.trans hy.2⟩).symm
  intro w hw
  have hderiv_ext : HasDerivWithinAt (fun y ↦ ∫ z in c..y, v (clamp z))
      (v (clamp w)) (Icc c d) w := by
    rcases hw.1.eq_or_lt with hcw_eq | _
    · rw [← hcw_eq]
      exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Ici c) (t := Ioi c)
        (hv_ext_cont.intervalIntegrable c c)
        hv_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
        hv_ext_cont.continuousAt.continuousWithinAt).mono Icc_subset_Ici_self
    · rcases hw.2.eq_or_lt with hwd_eq | _
      · rw [hwd_eq]
        exact (intervalIntegral.integral_hasDerivWithinAt_right (s := Iic d) (t := Iic d)
          (hv_ext_cont.intervalIntegrable c d)
          hv_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hv_ext_cont.continuousAt.continuousWithinAt).mono Icc_subset_Iic_self
      · exact (intervalIntegral.integral_hasDerivAt_right
          (hv_ext_cont.intervalIntegrable c w)
          hv_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
          hv_ext_cont.continuousAt).hasDerivWithinAt
  have hvw : v (clamp w) = v w := hv_ext_eq hw
  rw [hvw] at hderiv_ext
  exact hderiv_ext.congr hrl_eq (hrl_eq hw)

private lemma contDiffOn_Icc_riemannLiouvilleIntegral_nat_aux
    {c d : ℝ} (hcd : c < d) :
    ∀ (m : ℕ) {v : ℝ → ℝ}, ContinuousOn v (Icc c d) →
      ContDiffOn ℝ (m + 1 : ℕ) (riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) c v) (Icc c d)
  | 0, v, hv => by
    simp only [zero_add, Nat.cast_one]
    rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hcd)]
    have hd := continuousOn_Icc_riemannLiouvilleIntegral_one_aux hcd hv
    refine ⟨fun w hw ↦ (hd w hw).differentiableWithinAt, ?_⟩
    exact hv.congr fun w hw ↦ (hd w hw).derivWithin (uniqueDiffOn_Icc hcd w hw)
  | m + 1, v, hv => by
    have ih := contDiffOn_Icc_riemannLiouvilleIntegral_nat_aux hcd m hv
    let G : ℝ → ℝ := riemannLiouvilleIntegral ((m + 1 : ℕ) : ℝ) c v
    have hG_cont : ContinuousOn G (Icc c d) :=
      continuousOn_riemannLiouvilleIntegral (by positivity) hcd.le hv
    have hG1_eq : EqOn (riemannLiouvilleIntegral ((m + 1 + 1 : ℕ) : ℝ) c v)
        (riemannLiouvilleIntegral 1 c G) (Icc c d) := fun y hy ↦ by
      rw [show ((m + 1 + 1 : ℕ) : ℝ) = 1 + ((m + 1 : ℕ) : ℝ) by push_cast; ring,
        ← riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos (by positivity) hv hy]
    have hd1 := continuousOn_Icc_riemannLiouvilleIntegral_one_aux hcd hG_cont
    have hd : ∀ w ∈ Icc c d,
        HasDerivWithinAt (riemannLiouvilleIntegral ((m + 1 + 1 : ℕ) : ℝ) c v)
          (G w) (Icc c d) w :=
      fun w hw ↦ (hd1 w hw).congr hG1_eq (hG1_eq hw)
    rw [show (((m + 1 + 1 : ℕ) : ℕ∞ω)) = ((m + 1 : ℕ) : ℕ∞ω) + 1 by norm_cast,
      contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hcd)]
    refine ⟨fun w hw ↦ (hd w hw).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    exact ih.congr fun w hw ↦ (hd w hw).derivWithin (uniqueDiffOn_Icc hcd w hw)

/-- Smoothness of integer-order Riemann–Liouville integrals on closed intervals $[c, d]$. -/
lemma contDiffOn_Icc_riemannLiouvilleIntegral_nat
    {n : ℕ} {c d : ℝ} {v : ℝ → ℝ}
    (hn : 1 ≤ n) (hcd : c < d) (hv : ContinuousOn v (Icc c d)) :
    ContDiffOn ℝ n (riemannLiouvilleIntegral (n : ℝ) c v) (Icc c d) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact contDiffOn_Icc_riemannLiouvilleIntegral_nat_aux hcd m hv

/-- Differentiation within $[0, 1]$ of the $\varphi$-Riemann–Liouville integral
$I_{0^+}^{\alpha, \varphi} h$ for $\alpha > 2$ and $h \in C([0, 1])$. -/
lemma hasDerivWithinAt_psiRiemannLiouvilleIntegral_Icc
    {φ : ℝ → ℝ} {α : ℝ} {h : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hh : ContinuousOn h (Icc 0 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (psiRiemannLiouvilleIntegral φ α 0 h)
        (deriv φ t * psiRiemannLiouvilleIntegral φ (α - 1) 0 h t) (Icc 0 1) t := by
  have hα1 : 0 < α - 1 := by linarith
  have hh_inv : ContinuousOn (h ∘ IsPsiScale.invFun φ 0 1) (Icc (φ 0) (φ 1)) :=
    hh.comp hφ.continuousOn_invFun fun _ hw ↦ hφ.invFun_mem_Icc hw
  have hI_cont : ContinuousOn (riemannLiouvilleIntegral (α - 1) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1))
      (Icc (φ 0) (φ 1)) :=
    continuousOn_riemannLiouvilleIntegral hα1 hφ.map_lt.le hh_inv
  have h_eq : EqOn (psiRiemannLiouvilleIntegral φ α 0 h)
      (riemannLiouvilleIntegral 1 (φ 0)
        (riemannLiouvilleIntegral (α - 1) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1)) ∘ φ)
      (Icc 0 1) := fun t ht ↦ by
    rw [Function.comp_apply,
      psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht,
      riemannLiouvilleIntegral_riemannLiouvilleIntegral one_pos hα1 hh_inv
        (hφ.image_Icc ▸ mem_image_of_mem φ ht),
      show 1 + (α - 1) = α by ring]
  have h_deriv1 : ∀ w ∈ Icc (φ 0) (φ 1),
      HasDerivWithinAt
        (riemannLiouvilleIntegral 1 (φ 0)
          (riemannLiouvilleIntegral (α - 1) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1)))
        (riemannLiouvilleIntegral (α - 1) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) w)
        (Icc (φ 0) (φ 1)) w :=
    continuousOn_Icc_riemannLiouvilleIntegral_one_aux hφ.map_lt hI_cont
  intro t ht
  have hφt : φ t ∈ Icc (φ 0) (φ 1) := hφ.image_Icc ▸ mem_image_of_mem φ ht
  have hcomp := (h_deriv1 (φ t) hφt).comp t (hφ.hasDerivWithinAt t ht) fun _ hs ↦
    hφ.image_Icc ▸ mem_image_of_mem φ hs
  have hcomm : riemannLiouvilleIntegral (α - 1) (φ 0) (h ∘ IsPsiScale.invFun φ 0 1) (φ t) *
      deriv φ t = deriv φ t * psiRiemannLiouvilleIntegral φ (α - 1) 0 h t := by
    rw [← psiRiemannLiouvilleIntegral_eq_riemannLiouvilleIntegral_comp_invFun hφ ht, mul_comm]
  rw [hcomm] at hcomp
  exact hcomp.congr h_eq (h_eq ht)

/-- Differentiation within $[0, 1]$ of the shifted scale power $(\varphi(t) - \varphi(0))^\gamma$
for $\gamma > 1$. -/
lemma hasDerivWithinAt_phiShift_rpow_Icc
    {φ : ℝ → ℝ} {γ : ℝ} (hφ : IsPsiScale φ 0 1) (hγ : 1 < γ) :
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ (phiShift φ s) ^ γ)
        (γ * deriv φ t * (phiShift φ t) ^ (γ - 1)) (Icc 0 1) t := by
  intro t ht
  have hΦ_deriv : HasDerivWithinAt (phiShift φ) (deriv φ t) (Icc 0 1) t :=
    ((hφ.hasDerivWithinAt t ht).sub_const (φ 0)).congr
      (fun s _ ↦ phiShift_def φ s) (phiShift_def φ t)
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [phiShift_zero, Real.zero_rpow (by linarith), mul_zero]
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hφ_slope : Tendsto (fun s : ℝ ↦ (φ s - φ 0) / (s - 0))
        (𝓝[Icc 0 1 \ {0}] 0) (nhds (deriv φ 0)) := by
      have hs := hasDerivWithinAt_iff_tendsto_slope.mp (hφ.hasDerivWithinAt 0 h0_cc)
      refine hs.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      rw [slope_def_field, div_eq_inv_mul]
    have hΦ_rpow_lim : Tendsto (fun s : ℝ ↦ (phiShift φ s) ^ (γ - 1))
        (𝓝[Icc 0 1 \ {0}] 0) (nhds 0) := by
      have h0 : (0 : ℝ) ^ (γ - 1) = 0 := Real.zero_rpow (by linarith)
      have hcont_rpow : ContinuousAt (fun x : ℝ ↦ x ^ (γ - 1)) 0 :=
        Real.continuousAt_rpow_const _ _ (Or.inr (by linarith))
      have htend_rpow : Tendsto (fun x : ℝ ↦ x ^ (γ - 1)) (nhds 0) (nhds 0) := by
        simpa only [h0] using hcont_rpow.tendsto
      have hΦ_cont : ContinuousWithinAt (phiShift φ) (Icc 0 1) 0 := by
        have hsub : ContinuousWithinAt (fun s : ℝ ↦ φ s - φ 0) (Icc 0 1) 0 :=
          (hφ.continuousOn 0 h0_cc).sub continuousWithinAt_const
        exact hsub.congr (fun s _ ↦ phiShift_def φ s) (phiShift_def φ 0)
      have hΦ_lim0 : Tendsto (phiShift φ) (𝓝[Icc 0 1 \ {0}] 0) (nhds 0) := by
        simpa only [phiShift_zero] using hΦ_cont.tendsto.mono_left (nhdsWithin_mono _ sdiff_subset)
      exact htend_rpow.comp hΦ_lim0
    have hmul_lim : Tendsto (slope (fun s ↦ (phiShift φ s) ^ γ) 0)
        (𝓝[Icc 0 1 \ {0}] 0) (nhds (deriv φ 0 * 0)) := by
      have hslope_eq : slope (fun s ↦ (phiShift φ s) ^ γ) 0 =ᶠ[𝓝[Icc 0 1 \ {0}] 0]
          fun s ↦ ((φ s - φ 0) / (s - 0)) * (phiShift φ s) ^ (γ - 1) := by
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs0 : s ≠ 0 := hs.2
        have hs_pos : 0 < s := lt_of_le_of_ne hs.1.1 (Ne.symm hs0)
        have hΦs_pos : 0 < phiShift φ s := by
          rw [phiShift_def]
          exact sub_pos.mpr (hφ.strictMonoOn h0_cc hs.1 hs_pos)
        have hpow : (phiShift φ s) ^ γ = phiShift φ s * (phiShift φ s) ^ (γ - 1) := by
          conv_lhs => rw [show γ = 1 + (γ - 1) by ring]
          rw [Real.rpow_add hΦs_pos, Real.rpow_one]
        rw [slope_def_field, phiShift_zero, Real.zero_rpow (by linarith), sub_zero, hpow,
          div_eq_inv_mul, phiShift_def]
        ring
      exact (hφ_slope.mul hΦ_rpow_lim).congr' hslope_eq.symm
    rwa [mul_zero] at hmul_lim
  · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
    have hΦt_pos : 0 < phiShift φ t := by
      rw [phiShift_def]
      exact sub_pos.mpr (hφ.strictMonoOn ⟨le_rfl, zero_le_one⟩ ht ht_pos)
    exact ((Real.hasDerivAt_rpow_const (p := γ) (Or.inl hΦt_pos.ne')).comp_hasDerivWithinAt t
      hΦ_deriv).congr_deriv (by ring)

/-- Agreement between the floor-based $\varphi$-Riemann–Liouville derivative and the order-3
formulation across the full range $\alpha \in (2, 3]$, including the endpoint $\alpha = 3$. -/
lemma psiRiemannLiouvilleDeriv_eq_order_three
    {φ : ℝ → ℝ} {α : ℝ} {u : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1))
    (hα_lo : 2 < α) (hα_hi : α ≤ 3)
    (hcd0 : ContDiffOn ℝ 2
      (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
      (Icc (φ 0) (φ 1)))
    (hcdn : ContDiffOn ℝ 3
      (unitalPsiRiemannLiouvilleIntegral φ (3 - α) 0 u ∘ IsPsiScale.invFun φ 0 1)
      (Ioo (φ 0) (φ 1))) :
    ∀ t ∈ Ioo 0 1,
      psiRiemannLiouvilleDeriv φ α 0 u t = psiRiemannLiouvilleDerivOrder φ 3 α 0 u t := by
  intro t ht
  rcases hα_hi.eq_or_lt with rfl | hα_lt
  · have hfl : Nat.floor (3 : ℝ) + 1 = 4 := by norm_num
    rw [psiRiemannLiouvilleDeriv_def, hfl]
    have hΨt : φ t ∈ Ioo (φ 0) (φ 1) :=
      hφ.image_Ioo ⟨zero_le_one, le_rfl⟩ ▸ mem_image_of_mem φ ht
    have hu_inv_cd : ContDiffOn ℝ 2 (u ∘ IsPsiScale.invFun φ 0 1) (Icc (φ 0) (φ 1)) := by
      simpa [sub_self, unitalPsiRiemannLiouvilleIntegral_zero_order_fun] using hcd0
    have hu_inv_cdn : ContDiffOn ℝ 3 (u ∘ IsPsiScale.invFun φ 0 1) (Ioo (φ 0) (φ 1)) := by
      simpa [sub_self, unitalPsiRiemannLiouvilleIntegral_zero_order_fun] using hcdn
    have hu_inv_cont : ContinuousOn (u ∘ IsPsiScale.invFun φ 0 1) (Icc (φ 0) (φ 1)) :=
      hu_inv_cd.continuousOn
    have h_int_eq : ∀ w ∈ Ioo (φ 0) (φ 1),
        HasDerivAt (riemannLiouvilleIntegral 1 (φ 0) (u ∘ IsPsiScale.invFun φ 0 1))
          ((u ∘ IsPsiScale.invFun φ 0 1) w) w := by
      intro w hw
      have hint : IntervalIntegrable (u ∘ IsPsiScale.invFun φ 0 1) volume (φ 0) w :=
        (hu_inv_cont.mono (by
          rw [uIcc_of_le hw.1.le]; exact Icc_subset_Icc_right hw.2.le)).intervalIntegrable
      have hsm : StronglyMeasurableAtFilter (u ∘ IsPsiScale.invFun φ 0 1) (nhds w) volume :=
        ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo
          (hu_inv_cont.mono Ioo_subset_Icc_self) w hw
      have hd := intervalIntegral.integral_hasDerivAt_right hint hsm
        (hu_inv_cont.continuousAt (Icc_mem_nhds hw.1 hw.2))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with y hy
      rw [riemannLiouvilleIntegral_one, intervalIntegral.integral_of_le hy.1.le,
        integral_Ioc_eq_integral_Ioo]
    have hexp : (((4 : ℕ) : ℝ) - (3 : ℝ)) = 1 := by norm_num
    have hfun1 : unitalRiemannLiouvilleIntegral (((4 : ℕ) : ℝ) - (3 : ℝ)) (φ 0)
          (u ∘ IsPsiScale.invFun φ 0 1) =
        riemannLiouvilleIntegral 1 (φ 0) (u ∘ IsPsiScale.invFun φ 0 1) := by
      ext w
      rw [hexp, unitalRiemannLiouvilleIntegral_of_pos one_pos]
    have hfun0 : unitalRiemannLiouvilleIntegral (((3 : ℕ) : ℝ) - (3 : ℝ)) (φ 0)
          (u ∘ IsPsiScale.invFun φ 0 1) = u ∘ IsPsiScale.invFun φ 0 1 := by
      ext w
      have h33 : ((3 : ℕ) : ℝ) - (3 : ℝ) = 0 := by norm_num
      rw [h33, unitalRiemannLiouvilleIntegral_zero_order]
    have hcd4 : ContDiffAt ℝ 4
        (unitalRiemannLiouvilleIntegral (((4 : ℕ) : ℝ) - (3 : ℝ)) (φ 0)
          (u ∘ IsPsiScale.invFun φ 0 1)) (φ t) := by
      rw [hfun1]
      rw [show (4 : ℕ∞ω) = (3 : ℕ) + 1 by rfl, contDiffAt_succ_iff_hasFDerivAt]
      have hcd3_w : ContDiffAt ℝ 3 (u ∘ IsPsiScale.invFun φ 0 1) (φ t) :=
        hu_inv_cdn.contDiffAt (isOpen_Ioo.mem_nhds hΨt)
      have hev_fd : ∀ᶠ y in 𝓝 (φ t),
          HasFDerivAt (riemannLiouvilleIntegral 1 (φ 0) (u ∘ IsPsiScale.invFun φ 0 1))
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (u (IsPsiScale.invFun φ 0 1 y))) y := by
        filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
        exact (h_int_eq w hw).hasFDerivAt
      obtain ⟨U, hU_mem, hU_fd⟩ := hev_fd.exists_mem
      exact ⟨fun y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (u (IsPsiScale.invFun φ 0 1 y)), ⟨U, hU_mem, hU_fd⟩, contDiffAt_const.smulRight hcd3_w⟩
    have hcd3_t : ContDiffAt ℝ 3
        (unitalRiemannLiouvilleIntegral (((3 : ℕ) : ℝ) - (3 : ℝ)) (φ 0)
          (u ∘ IsPsiScale.invFun φ 0 1)) (φ t) := by
      rw [hfun0]
      exact hu_inv_cdn.contDiffAt (isOpen_Ioo.mem_nhds hΨt)
    have hφcd4 : ContDiffOn ℝ 4 φ (Icc 0 1) := by
      change ContDiffOn ℝ ((Nat.floor (3 : ℝ) + 1 : ℕ) : ℕ∞ω) φ (Icc 0 1) at hφcd
      rwa [hfl] at hφcd
    have hφcd3 : ContDiffOn ℝ 3 φ (Icc 0 1) := hφcd4.of_le (by norm_num)
    rw [psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hφ hφcd4 ht hcd4,
      psiRiemannLiouvilleDerivOrder_eq_iteratedDeriv_comp_invFun hφ hφcd3 ht hcd3_t,
      hfun1, hfun0, iteratedDeriv_succ']
    have hderiv_ev :
        deriv (riemannLiouvilleIntegral 1 (φ 0) (u ∘ IsPsiScale.invFun φ 0 1)) =ᶠ[𝓝 (φ t)]
        u ∘ IsPsiScale.invFun φ 0 1 := by
      filter_upwards [isOpen_Ioo.mem_nhds hΨt] with w hw
      exact (h_int_eq w hw).deriv
    exact hderiv_ev.iteratedDeriv_eq 3
  · have hfl : Nat.floor α + 1 = 3 := by
      have hfl2 : Nat.floor α = 2 :=
        (Nat.floor_eq_iff (by linarith)).mpr ⟨by norm_num; linarith, by norm_num; exact hα_lt⟩
      omega
    rw [psiRiemannLiouvilleDeriv_def, hfl]

end BvpHelpers

end Papers.arxiv_2106_00045
