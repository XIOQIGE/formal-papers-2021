module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amanda Gute, Xingjie Helen Li, "Maximum
   Principle Preserving Finite Difference Scheme for 1-D Nonlocal-to-Local Diffusion Problems",
   arXiv:2105.00601, https://arxiv.org/abs/2105.00601. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Nonlocal Kernel, Continuous QNL Coupling Operator, and Finite-Difference Operators

Formalization of the isotropic rescaled nonlocal diffusion kernel, the continuous quasi-nonlocal
(QNL) coupling operator and initial-boundary value problem, the spatial-temporal grid and index
sets, the integral weights, the discrete maximum-principle-preserving finite-difference operator
and its Section 4 and Section 7 variants, and the discrete QNL evolution problem from
Amanda Gute and Xingjie Helen Li, *Maximum Principle Preserving Finite Difference Scheme for 1-D
Nonlocal-to-Local Diffusion Problems* (`arXiv:2105.00601`, 2021-05-02 snapshot).

## Main declarations

- **Nonlocal kernel (`\eqref{NLKer}`)**:
  - `Papers.arxiv_2105_00601.IsQNLProfile`, `Papers.arxiv_2105_00601.rescaledKernel`,
    `Papers.arxiv_2105_00601.rescaledKernel_neg`,
    `Papers.arxiv_2105_00601.rescaledKernel_nonneg`,
    `Papers.arxiv_2105_00601.rescaledKernel_eq_zero_of_lt_abs`.
  - `Papers.arxiv_2105_00601.intervalIntegrable_mul_rescaledKernel`,
    `Papers.arxiv_2105_00601.intervalIntegrable_sq_mul_rescaledKernel`,
    `Papers.arxiv_2105_00601.integral_zero_horizon_sq_mul_rescaledKernel`,
    `Papers.arxiv_2105_00601.integral_neg_horizon_horizon_sq_mul_rescaledKernel`,
    `Papers.arxiv_2105_00601.integral_zero_pos_sq_mul_rescaledKernel`.
  - `Papers.arxiv_2105_00601.constKernelProfile`,
    `Papers.arxiv_2105_00601.isQNLProfile_constKernelProfile`,
    `Papers.arxiv_2105_00601.rescaledKernel_constKernelProfile_eq`,
    `Papers.arxiv_2105_00601.linearKernelProfile`,
    `Papers.arxiv_2105_00601.isQNLProfile_linearKernelProfile`.
- **Continuous QNL operator and PDE (`\eqref{QNL_op}`, `\eqref{QNL_Cont}`)**:
  - `Papers.arxiv_2105_00601.nonlocalOp`, `Papers.arxiv_2105_00601.transitionalOp`,
    `Papers.arxiv_2105_00601.qnlOp`, `Papers.arxiv_2105_00601.IsQNLSolution`,
    `Papers.arxiv_2105_00601.nonlocalOp_const`, `Papers.arxiv_2105_00601.transitionalOp_const`,
    `Papers.arxiv_2105_00601.qnlOp_const`, `Papers.arxiv_2105_00601.isQNLSolution_zero`.
- **Grid, index sets, weights, and discrete operators**:
  - `Papers.arxiv_2105_00601.Δx`, `Papers.arxiv_2105_00601.Δx_def`,
    `Papers.arxiv_2105_00601.horizon`, `Papers.arxiv_2105_00601.Δt`,
    `Papers.arxiv_2105_00601.Δt_def`, `Papers.arxiv_2105_00601.gridPt`,
    `Papers.arxiv_2105_00601.timePt`.
  - `Papers.arxiv_2105_00601.interiorIdx`, `Papers.arxiv_2105_00601.nonlocalBdryIdx`,
    `Papers.arxiv_2105_00601.localBdryIdx`, `Papers.arxiv_2105_00601.bdryIdx`,
    `Papers.arxiv_2105_00601.totalIdx`, `Papers.arxiv_2105_00601.totalIdx_eq_Icc`,
    `Papers.arxiv_2105_00601.disjoint_interiorIdx_bdryIdx`.
  - `Papers.arxiv_2105_00601.weight2`, `Papers.arxiv_2105_00601.weight1`,
    `Papers.arxiv_2105_00601.weight1_nonneg`, `Papers.arxiv_2105_00601.weight2_nonneg`,
    `Papers.arxiv_2105_00601.weight2_pos_one`, `Papers.arxiv_2105_00601.weight2_ge_mul_weight1`,
    `Papers.arxiv_2105_00601.weight2_le_mul_weight1`,
    `Papers.arxiv_2105_00601.sum_weight2_eq_one`,
    `Papers.arxiv_2105_00601.sum_weight1_eq_integral_gridPt_horizon`,
    `Papers.arxiv_2105_00601.sum_weight2_eq_integral_zero_gridPt`.
  - `Papers.arxiv_2105_00601.discreteQNLOp`, `Papers.arxiv_2105_00601.discreteQNLOpSec4`,
    `Papers.arxiv_2105_00601.origDiscreteQNLOp`,
    `Papers.arxiv_2105_00601.discreteQNLOp_transitional_eq_simplified`,
    `Papers.arxiv_2105_00601.discreteQNLOpSec4_transitional_le_discreteQNLOp`,
    `Papers.arxiv_2105_00601.discreteQNLOp_add`, `Papers.arxiv_2105_00601.discreteQNLOp_smul`,
    `Papers.arxiv_2105_00601.discreteQNLOp_const`,
    `Papers.arxiv_2105_00601.discreteQNLOp_add_const`,
    `Papers.arxiv_2105_00601.discreteQNLOp_eq_of_eqOn`,
    `Papers.arxiv_2105_00601.IsDiscreteQNLSolution`.

## Source correspondence

- Section 1 (`\eqref{NLKer}`, lines 89–99) and Section 7 (`lines 888–891`):
  `IsQNLProfile`, `rescaledKernel`, `constKernelProfile`, `linearKernelProfile`.
- Section 2 (`\eqref{QNL_Cont}`, `\eqref{QNL_op}`, `\eqref{QNL_FDM}`, `\eqref{QNL_scheme}`,
  lines 150–196): `nonlocalOp`, `transitionalOp`, `qnlOp`, `IsQNLSolution`, `Δx`, `horizon`,
  `Δt`, `gridPt`, `timePt`, `interiorIdx`, `nonlocalBdryIdx`, `localBdryIdx`, `bdryIdx`,
  `totalIdx`, `weight2`, `weight1`, `discreteQNLOp`.
- Section 4 (`\eqref{TMaxP}`, `\eqref{TMaxP_2}`, `\eqref{discLtNDiffEq}`, `\eqref{DMP_5}`,
  lines 470–618): `weight2_ge_mul_weight1`, `discreteQNLOpSec4`, `IsDiscreteQNLSolution`.
- Section 7 (`\eqref{QNL_FDM2}`, lines 948–961): `origDiscreteQNLOp`.

## Formalization Notes

- In `\eqref{NLKer}` (line 96), the second-moment normalization is written with `γ(|s|)` over
  `[-δ, δ]`, whereas the rescaled normalization used throughout the paper (`\eqref{DMP_2}`,
  Section 7) is `∫_0^δ s^2 γ_δ(s) ds = 1` (equivalently `∫_0^1 s^2 γ(s) ds = 1` and
  `∫_{-δ}^δ s^2 γ_δ(s) ds = 2`).
- In `\eqref{QNL_FDM}` (line 182) and `\eqref{QNL_FDM2}` (line 951), the case split is written
  as `x_i < 0` vs `x_i ∈ [0, δ]`, which at `x_N = 0` would produce a zero denominator `j - 1 = 0`
  or `j = 0`; the proofs throughout Sections 3, 4, and 6 consistently assign `i = N` (`x_N = 0`)
  to the nonlocal branch (`i ≤ N`) and start the transitional branch at `i = N + 1`
  (`N < i ≤ N + r`).
- In `\eqref{QNL_FDM}` (line 184), the first transitional sum has denominator `2(j - 1) Δx` and
  first-moment weight `∫ s γ_δ(s) ds`, whereas Section 4 (`\eqref{TMaxP_2}`, `\eqref{DMP_5}`)
  uses `2(k - 1)^2 (Δx)^2` and second-moment weight `∫ s^2 γ_δ(s) ds`; both variants are
  formalized separately as `discreteQNLOp` and `discreteQNLOpSec4`.
- In `\eqref{QNL_FDM2}` (lines 951–956), the nonlocal and transitional branches retain factors of
  `2` relative to the `∫_0^δ s^2 γ_δ(s) ds = 1` normalization.
-/

@[expose] public section

namespace Papers.arxiv_2105_00601

open MeasureTheory Set
open scoped Interval

/-! ### 1. Nonlocal Diffusion Kernel Profile and Rescaling -/

section Kernel

/-- Admissible profile `γ : ℝ → ℝ` for an isotropic rescaled nonlocal diffusion kernel:
nonnegative everywhere, antitone on `(0, 1)`, supported in `[0, 1]`, with integrable first moment
and unit second moment on `[0, 1]`. -/
structure IsQNLProfile (γ : ℝ → ℝ) : Prop where
  /-- Nonnegativity of the kernel profile everywhere on `ℝ`. -/
  nonneg : ∀ s, 0 ≤ γ s
  /-- Monotone nonincreasing property on the open unit interval `(0, 1)`. -/
  antitoneOn : AntitoneOn γ (Ioo 0 1)
  /-- Support contained in the closed unit interval `[0, 1]`. -/
  support_subset : ∀ s, s ∉ Icc 0 1 → γ s = 0
  /-- Interval integrability of the first moment `s ↦ s * γ s` on `[0, 1]`. -/
  moment_one_integrable : IntervalIntegrable (fun s ↦ s * γ s) volume 0 1
  /-- Unit second moment normalization on `[0, 1]`. -/
  moment_two_integral : ∫ s in (0 : ℝ)..1, s ^ 2 * γ s = 1

/-- Interval integrability of the second moment `s ↦ s ^ 2 * γ s` on `[0, 1]`. -/
theorem IsQNLProfile.moment_two_integrable {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) :
    IntervalIntegrable (fun s ↦ s ^ 2 * γ s) volume 0 1 := by
  have h : (fun s ↦ s ^ 2 * γ s) = fun s ↦ s * (s * γ s) := by ext s; ring
  rw [h]
  exact hγ.moment_one_integrable.continuousOn_mul continuousOn_id

/-- Interval integrability of `s ↦ s * γ s` on any subinterval `[a, b] ⊆ [0, 1]`. -/
theorem IsQNLProfile.moment_one_integrable_on {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun s ↦ s * γ s) volume a b :=
  hγ.moment_one_integrable.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)

/-- Interval integrability of `s ↦ s ^ 2 * γ s` on any subinterval `[a, b] ⊆ [0, 1]`. -/
theorem IsQNLProfile.moment_two_integrable_on {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IntervalIntegrable (fun s ↦ s ^ 2 * γ s) volume a b :=
  hγ.moment_two_integrable.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le zero_le_one]; exact Icc_subset_Icc ha hb)

/-- Rescaled isotropic nonlocal kernel `γ_δ(s) = δ⁻¹ ^ 3 * γ (|s| / δ)` with horizon `δ`. -/
noncomputable def rescaledKernel (δ : ℝ) (γ : ℝ → ℝ) (s : ℝ) : ℝ := δ⁻¹ ^ 3 * γ (|s| / δ)

/-- Definitional characterization of `rescaledKernel`. -/
theorem rescaledKernel_def (δ : ℝ) (γ : ℝ → ℝ) :
    rescaledKernel δ γ = fun s ↦ δ⁻¹ ^ 3 * γ (|s| / δ) := rfl

@[simp, grind =]
theorem rescaledKernel_apply (δ : ℝ) (γ : ℝ → ℝ) (s : ℝ) :
    rescaledKernel δ γ s = δ⁻¹ ^ 3 * γ (|s| / δ) := rfl

/-- Even symmetry of the rescaled kernel `rescaledKernel δ γ (-s) = rescaledKernel δ γ s`. -/
theorem rescaledKernel_neg (δ : ℝ) (γ : ℝ → ℝ) (s : ℝ) :
    rescaledKernel δ γ (-s) = rescaledKernel δ γ s := by simp [rescaledKernel_apply]

/-- Nonnegativity of `rescaledKernel δ γ` for nonnegative horizon `δ`. -/
theorem rescaledKernel_nonneg {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℝ) :
    0 ≤ rescaledKernel δ γ s :=
  mul_nonneg (pow_nonneg (inv_nonneg.mpr hδ) 3) (hγ.nonneg _)

/-- Vanishing of `rescaledKernel δ γ s` outside the horizon ball `|s| ≤ δ`. -/
theorem rescaledKernel_eq_zero_of_lt_abs {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {δ s : ℝ}
    (hδ : 0 < δ) (hs : δ < |s|) :
    rescaledKernel δ γ s = 0 := by
  have hnot : |s| / δ ∉ Icc 0 1 :=
    fun hmem ↦ ((lt_div_iff₀ hδ).mpr (by simpa using hs)).not_ge hmem.2
  simp [rescaledKernel_apply, hγ.support_subset _ hnot]

/-- Interval integrability of `s ↦ s * rescaledKernel δ γ s` on `[a, b] ⊆ [0, δ]`. -/
theorem intervalIntegrable_mul_rescaledKernel {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {δ a b : ℝ}
    (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) :
    IntervalIntegrable (fun s ↦ s * rescaledKernel δ γ s) volume a b := by
  have h0δ : IntervalIntegrable (fun s ↦ s * rescaledKernel δ γ s) volume 0 δ := by
    have hcomp :
        IntervalIntegrable (fun s ↦ (δ⁻¹ * s) * γ (δ⁻¹ * s)) volume (0 / δ⁻¹) (1 / δ⁻¹) :=
      hγ.moment_one_integrable.comp_mul_left (c := δ⁻¹)
    rw [zero_div, div_inv_eq_mul, one_mul] at hcomp
    have hscaled : IntervalIntegrable
        (fun s ↦ δ⁻¹ ^ 2 * ((δ⁻¹ * s) * γ (δ⁻¹ * s))) volume 0 δ :=
      hcomp.const_mul (δ⁻¹ ^ 2)
    refine (intervalIntegrable_congr ?_).mp hscaled
    intro s hs
    rw [uIoc_of_le hδ.le] at hs
    simp only [rescaledKernel_apply, abs_of_nonneg hs.1.le, div_eq_inv_mul]
    ring
  exact h0δ.mono_set (by
    rw [uIcc_of_le hab, uIcc_of_le hδ.le]; exact Icc_subset_Icc ha hb)

/-- Interval integrability of `s ↦ s ^ 2 * rescaledKernel δ γ s` on `[a, b] ⊆ [0, δ]`. -/
theorem intervalIntegrable_sq_mul_rescaledKernel {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {δ a b : ℝ}
    (hδ : 0 < δ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ δ) :
    IntervalIntegrable (fun s ↦ s ^ 2 * rescaledKernel δ γ s) volume a b := by
  have h : (fun s ↦ s ^ 2 * rescaledKernel δ γ s) = fun s ↦ s * (s * rescaledKernel δ γ s) := by
    ext s; ring
  rw [h]
  exact (intervalIntegrable_mul_rescaledKernel hγ hδ ha hab hb).continuousOn_mul continuousOn_id

private lemma intervalIntegrable_sq_mul_rescaledKernel_neg {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable (fun s ↦ s ^ 2 * rescaledKernel δ γ s) volume (-δ) 0 := by
  have hpos := intervalIntegrable_sq_mul_rescaledKernel hγ hδ le_rfl hδ.le le_rfl
  have hneg_comp : IntervalIntegrable
      (fun s ↦ (-s) ^ 2 * rescaledKernel δ γ (-s)) volume (-δ) 0 := by
    simpa [neg_zero] using
      ((IntervalIntegrable.iff_comp_neg
        (f := fun s ↦ s ^ 2 * rescaledKernel δ γ s) (a := 0) (b := δ)).mp hpos).symm
  exact (intervalIntegrable_congr (fun s _ ↦ by simp)).mp hneg_comp

/-- Interval integrability of `s ↦ s ^ 2 * rescaledKernel δ γ s` on `[-δ, δ]`. -/
theorem intervalIntegrable_sq_mul_rescaledKernel_symm {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {δ : ℝ}
    (hδ : 0 < δ) :
    IntervalIntegrable (fun s ↦ s ^ 2 * rescaledKernel δ γ s) volume (-δ) δ :=
  (intervalIntegrable_sq_mul_rescaledKernel_neg hγ hδ).trans
    (intervalIntegrable_sq_mul_rescaledKernel hγ hδ le_rfl hδ.le le_rfl)

private lemma integral_zero_dx_sq_mul_rescaledKernel {γ : ℝ → ℝ} {δ dx : ℝ}
    (hδ : 0 < δ) (hdx_nonneg : 0 ≤ dx) :
    ∫ s in (0 : ℝ)..dx, s ^ 2 * rescaledKernel δ γ s =
      ∫ u in (0 : ℝ)..(dx / δ), u ^ 2 * γ u := by
  have hcongr : ∫ s in (0 : ℝ)..dx, s ^ 2 * rescaledKernel δ γ s =
      ∫ s in (0 : ℝ)..dx, δ⁻¹ * ((s / δ) ^ 2 * γ (s / δ)) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hdx_nonneg] at hs
    simp only [rescaledKernel_apply, abs_of_nonneg hs.1]
    field_simp [hδ.ne']
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_div (f := fun u ↦ u ^ 2 * γ u) hδ.ne', zero_div]
  simp [hδ.ne']

/-- Half-horizon second moment normalization `∫_0^δ s^2 γ_δ(s) ds = 1`. -/
theorem integral_zero_horizon_sq_mul_rescaledKernel {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∫ s in (0 : ℝ)..δ, s ^ 2 * rescaledKernel δ γ s = 1 := by
  rw [integral_zero_dx_sq_mul_rescaledKernel hδ hδ.le, div_self hδ.ne', hγ.moment_two_integral]

/-- Full-horizon second moment normalization `∫_{-δ}^δ s^2 γ_δ(s) ds = 2`. -/
theorem integral_neg_horizon_horizon_sq_mul_rescaledKernel {γ : ℝ → ℝ} (hγ : IsQNLProfile γ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in (-δ)..δ, s ^ 2 * rescaledKernel δ γ s = 2 := by
  have hpos := intervalIntegrable_sq_mul_rescaledKernel hγ hδ le_rfl hδ.le le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_sq_mul_rescaledKernel_neg hγ hδ) hpos]
  have hcomp := intervalIntegral.integral_comp_neg (a := -δ) (b := 0)
    (f := fun s ↦ s ^ 2 * rescaledKernel δ γ s)
  simp only [neg_zero, neg_neg] at hcomp
  have hleft : ∫ s in (-δ)..0, s ^ 2 * rescaledKernel δ γ s =
      ∫ s in (0 : ℝ)..δ, s ^ 2 * rescaledKernel δ γ s :=
    (intervalIntegral.integral_congr fun s _ ↦ by simp).trans hcomp
  rw [hleft, integral_zero_horizon_sq_mul_rescaledKernel hγ hδ]
  norm_num

/-- Strict positivity of the truncated second moment `∫_0^{dx} s^2 γ_δ(s) ds` for `0 < dx ≤ δ`,
using antitonicity of `γ` on `(0, 1)` and `∫_0^1 s^2 γ(s) ds = 1`. -/
theorem integral_zero_pos_sq_mul_rescaledKernel {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {δ dx : ℝ}
    (hdx : 0 < dx) (hdx_le : dx ≤ δ) :
    0 < ∫ s in (0 : ℝ)..dx, s ^ 2 * rescaledKernel δ γ s := by
  have hδ : 0 < δ := hdx.trans_le hdx_le
  rw [integral_zero_dx_sq_mul_rescaledKernel hδ hdx.le]
  set a : ℝ := dx / δ
  have ha_pos : 0 < a := div_pos hdx hδ
  have ha_le : a ≤ 1 := (div_le_one hδ).mpr hdx_le
  by_cases hzero : ∃ c ∈ Ioo 0 a, γ c = 0
  · obtain ⟨c, hc, hγc⟩ := hzero
    have hc_mem : c ∈ Ioo 0 1 := ⟨hc.1, hc.2.trans_le ha_le⟩
    have htail_zero : EqOn (fun u ↦ u ^ 2 * γ u) (fun _ ↦ 0) (Ioo a 1) := by
      intro u hu
      have hu_mem : u ∈ Ioo 0 1 := ⟨ha_pos.trans hu.1, hu.2⟩
      have hγu : γ u = 0 :=
        le_antisymm ((hγ.antitoneOn hc_mem hu_mem (hc.2.trans hu.1).le).trans_eq hγc)
          (hγ.nonneg u)
      simp [hγu]
    have hint_tail : ∫ u in a..1, u ^ 2 * γ u = 0 := by
      rw [intervalIntegral.integral_congr_Ioo_of_le ha_le htail_zero]; simp
    have hsplit : (∫ u in (0 : ℝ)..a, u ^ 2 * γ u) + ∫ u in a..1, u ^ 2 * γ u =
        ∫ u in (0 : ℝ)..1, u ^ 2 * γ u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hγ.moment_two_integrable_on le_rfl ha_pos.le ha_le)
        (hγ.moment_two_integrable_on ha_pos.le ha_le le_rfl)
    rw [hint_tail, add_zero, hγ.moment_two_integral] at hsplit
    linarith
  · push Not at hzero
    have hpos_on : ∀ u ∈ Ioo 0 a, 0 < u ^ 2 * γ u := fun u hu ↦
      mul_pos (sq_pos_of_pos hu.1) (lt_of_le_of_ne (hγ.nonneg u) (hzero u hu).symm)
    exact intervalIntegral.intervalIntegral_pos_of_pos_on
      (hγ.moment_two_integrable_on le_rfl ha_pos.le ha_le) hpos_on ha_pos

/-- Constant kernel profile `γ(s) = 3` on `[0, 1]` and `0` elsewhere. -/
noncomputable def constKernelProfile (s : ℝ) : ℝ := if s ∈ Icc 0 1 then 3 else 0

/-- Definitional characterization of `constKernelProfile`. -/
theorem constKernelProfile_def :
    constKernelProfile = fun s ↦ if s ∈ Icc 0 1 then 3 else 0 := rfl

@[simp, grind =]
theorem constKernelProfile_apply (s : ℝ) :
    constKernelProfile s = if s ∈ Icc 0 1 then 3 else 0 := rfl

/-- `constKernelProfile` satisfies `IsQNLProfile`. -/
theorem isQNLProfile_constKernelProfile : IsQNLProfile constKernelProfile where
  nonneg s := by rw [constKernelProfile_apply]; split_ifs <;> norm_num
  antitoneOn x hx y hy _ := by
    simp [constKernelProfile_apply, Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy]
  support_subset s hs := by simp [constKernelProfile_apply, hs]
  moment_one_integrable := by
    have hcont : ContinuousOn (fun s : ℝ ↦ s * (3 : ℝ)) (Icc 0 1) :=
      continuousOn_id.mul continuousOn_const
    refine (intervalIntegrable_congr ?_).mp (hcont.intervalIntegrable_of_Icc zero_le_one)
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    simp [constKernelProfile_apply, Ioc_subset_Icc_self hs]
  moment_two_integral := by
    have hcongr : ∫ s in (0 : ℝ)..1, s ^ 2 * constKernelProfile s =
        ∫ s in (0 : ℝ)..1, (3 : ℝ) * s ^ 2 := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      simp [constKernelProfile_apply, hs, mul_comm]
    rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; norm_num

/-- Rescaling `constKernelProfile` yields `3 / δ ^ 3` on `[-δ, δ]` and `0` outside. -/
theorem rescaledKernel_constKernelProfile_eq {δ s : ℝ} (hδ : 0 < δ) :
    rescaledKernel δ constKernelProfile s = if s ∈ Icc (-δ) δ then 3 / δ ^ 3 else 0 := by
  have hiff : |s| / δ ∈ Icc 0 1 ↔ s ∈ Icc (-δ) δ :=
    ⟨fun h ↦ abs_le.mp ((div_le_one hδ).mp h.2),
      fun h ↦ ⟨div_nonneg (abs_nonneg s) hδ.le, (div_le_one hδ).mpr (abs_le.mpr h)⟩⟩
  simp only [rescaledKernel_apply, constKernelProfile_apply, hiff]
  split_ifs <;> [ring; simp]

/-- Linearly decaying kernel profile `γ(s) = 12 * (1 - s)` on `[0, 1]` and `0` elsewhere. -/
noncomputable def linearKernelProfile (s : ℝ) : ℝ := if s ∈ Icc 0 1 then 12 * (1 - s) else 0

/-- Definitional characterization of `linearKernelProfile`. -/
theorem linearKernelProfile_def :
    linearKernelProfile = fun s ↦ if s ∈ Icc 0 1 then 12 * (1 - s) else 0 := rfl

@[simp, grind =]
theorem linearKernelProfile_apply (s : ℝ) :
    linearKernelProfile s = if s ∈ Icc 0 1 then 12 * (1 - s) else 0 := rfl

/-- `linearKernelProfile` satisfies `IsQNLProfile`. -/
theorem isQNLProfile_linearKernelProfile : IsQNLProfile linearKernelProfile where
  nonneg s := by
    rw [linearKernelProfile_apply]; split_ifs with hs <;> [linarith [hs.1, hs.2]; exact le_rfl]
  antitoneOn x hx y hy hxy := by
    simp only [linearKernelProfile_apply, Ioo_subset_Icc_self hx, Ioo_subset_Icc_self hy,
      ↓reduceIte]
    linarith
  support_subset s hs := by simp [linearKernelProfile_apply, hs]
  moment_one_integrable := by
    have hcont : ContinuousOn (fun s : ℝ ↦ s * (12 * (1 - s))) (uIcc 0 1) :=
      continuousOn_id.mul (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
    refine (intervalIntegrable_congr ?_).mp hcont.intervalIntegrable
    intro s hs
    rw [uIoc_of_le zero_le_one] at hs
    simp [linearKernelProfile_apply, Ioc_subset_Icc_self hs]
  moment_two_integral := by
    have hcongr : ∫ s in (0 : ℝ)..1, s ^ 2 * linearKernelProfile s =
        ∫ s in (0 : ℝ)..1, ((12 : ℝ) * s ^ 2 - (12 : ℝ) * s ^ 3) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le zero_le_one] at hs
      simp only [linearKernelProfile_apply, hs, ↓reduceIte]; ring
    rw [hcongr, intervalIntegral.integral_sub
      (f := fun s ↦ (12 : ℝ) * s ^ 2) (g := fun s ↦ (12 : ℝ) * s ^ 3)
      ((continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1)
      ((continuous_const.mul (continuous_pow 3)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_pow, integral_pow]
    norm_num

end Kernel

/-! ### 2. Continuous QNL Coupling Operator and PDE -/

section ContinuousOperator

/-- Nonlocal diffusion operator `∫_{-δ}^{δ} (u(x + s) - u(x)) γ_δ(s) ds`. -/
noncomputable def nonlocalOp (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (-δ)..δ, (u (x + s) - u x) * γ_δ s

/-- Definitional characterization of `nonlocalOp`. -/
theorem nonlocalOp_def (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) :
    nonlocalOp δ γ_δ u = fun x ↦ ∫ s in (-δ)..δ, (u (x + s) - u x) * γ_δ s := rfl

@[simp] theorem nonlocalOp_const (δ : ℝ) (γ_δ : ℝ → ℝ) (c x : ℝ) :
    nonlocalOp δ γ_δ (fun _ ↦ c) x = 0 := by simp [nonlocalOp]

/-- Transitional quasi-nonlocal coupling operator over `[0, δ]`. -/
noncomputable def transitionalOp (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ s in x..δ, γ_δ s * (u (x - s) - u x)) +
    (∫ s in x..δ, s * γ_δ s) * deriv u x +
    ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
      iteratedDeriv 2 u x

/-- Definitional characterization of `transitionalOp`. -/
theorem transitionalOp_def (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) :
    transitionalOp δ γ_δ u = fun x ↦
      (∫ s in x..δ, γ_δ s * (u (x - s) - u x)) +
        (∫ s in x..δ, s * γ_δ s) * deriv u x +
        ((∫ s in (0 : ℝ)..x, s ^ 2 * γ_δ s) + x * ∫ s in x..δ, s * γ_δ s) *
          iteratedDeriv 2 u x := rfl

@[simp] theorem transitionalOp_const (δ : ℝ) (γ_δ : ℝ → ℝ) (c x : ℝ) :
    transitionalOp δ γ_δ (fun _ ↦ c) x = 0 := by
  simp [transitionalOp, deriv_const, iteratedDeriv_const]

/-- Piecewise continuous quasi-nonlocal coupling operator `L^{qnl}_δ`. -/
noncomputable def qnlOp (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < 0 then nonlocalOp δ γ_δ u x
  else if x ≤ δ then transitionalOp δ γ_δ u x
  else iteratedDeriv 2 u x

/-- Definitional characterization of `qnlOp`. -/
theorem qnlOp_def (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) :
    qnlOp δ γ_δ u = fun x ↦
      if x < 0 then nonlocalOp δ γ_δ u x
      else if x ≤ δ then transitionalOp δ γ_δ u x
      else iteratedDeriv 2 u x := rfl

@[simp, grind =]
theorem qnlOp_of_lt_zero (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) {x : ℝ} (hx : x < 0) :
    qnlOp δ γ_δ u x = nonlocalOp δ γ_δ u x := by simp [qnlOp_def, hx]

@[simp, grind =]
theorem qnlOp_of_nonneg_of_le (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hxδ : x ≤ δ) :
    qnlOp δ γ_δ u x = transitionalOp δ γ_δ u x := by simp [qnlOp_def, not_lt.mpr hx0, hxδ]

@[simp, grind =]
theorem qnlOp_of_gt (δ : ℝ) (γ_δ : ℝ → ℝ) (u : ℝ → ℝ) {x : ℝ}
    (hx0 : 0 ≤ x) (hxδ : δ < x) :
    qnlOp δ γ_δ u x = iteratedDeriv 2 u x := by
  simp [qnlOp_def, not_lt.mpr hx0, not_le.mpr hxδ]

@[simp]
theorem qnlOp_const (δ : ℝ) (γ_δ : ℝ → ℝ) (c x : ℝ) :
    qnlOp δ γ_δ (fun _ ↦ c) x = 0 := by
  simp only [qnlOp_def]; split_ifs
  · exact nonlocalOp_const δ γ_δ c x
  · exact transitionalOp_const δ γ_δ c x
  · simp [iteratedDeriv_const]

/-- Classical solution predicate for the continuous QNL initial-boundary value problem
`u_t = L^{qnl}_δ u + f` on `(-1, 1) × (0, T)` with initial datum `u₀` and homogeneous
volumetric/Dirichlet boundary conditions on `[-1 - δ, -1] ∪ {1}`. -/
structure IsQNLSolution (δ T : ℝ) (γ_δ : ℝ → ℝ) (u f : ℝ → ℝ → ℝ) (u₀ : ℝ → ℝ) : Prop where
  /-- Evolution PDE on `(-1, 1) × (0, T)`. -/
  pde : ∀ x ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) T,
    HasDerivAt (fun τ ↦ u x τ) (qnlOp δ γ_δ (fun y ↦ u y t) x + f x t) t
  /-- Initial condition at `t = 0` on `(-1, 1)`. -/
  ic : ∀ x ∈ Ioo (-1 : ℝ) 1, u x 0 = u₀ x
  /-- Homogeneous nonlocal volumetric and local boundary conditions on `[0, T]`. -/
  bc : ∀ t ∈ Icc (0 : ℝ) T, (∀ x ∈ Icc (-1 - δ) (-1), u x t = 0) ∧ u 1 t = 0

/-- The identically zero function satisfies `IsQNLSolution` for zero data. -/
theorem isQNLSolution_zero (δ T : ℝ) (γ_δ : ℝ → ℝ) :
    IsQNLSolution δ T γ_δ (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0) where
  pde _ _ t _ := by simpa [qnlOp_const] using hasDerivAt_const t (0 : ℝ)
  ic _ _ := rfl
  bc _ _ := ⟨fun _ _ ↦ rfl, rfl⟩

end ContinuousOperator

/-! ### 3. Spatial-Temporal Grid, Index Sets, Integral Weights, and Discrete Operators -/

section GridAndIndices

/-- Spatial grid spacing `Δx = 1 / N`. -/
noncomputable def Δx (N : ℕ) : ℝ := (N : ℝ)⁻¹

/-- Definitional characterization of `Δx`. -/
theorem Δx_def (N : ℕ) : Δx N = (N : ℝ)⁻¹ := rfl

/-- Nonnegativity of `Δx N`. -/
theorem Δx_nonneg (N : ℕ) : 0 ≤ Δx N := inv_nonneg.mpr (Nat.cast_nonneg N)
/-- Strict positivity of `Δx N` for `1 ≤ N`. -/
theorem Δx_pos {N : ℕ} (hN : 1 ≤ N) : 0 < Δx N := inv_pos.mpr (Nat.cast_pos.mpr hN)
/-- Nonzeroness of `Δx N` for `1 ≤ N`. -/
theorem Δx_ne_zero {N : ℕ} (hN : 1 ≤ N) : Δx N ≠ 0 := (Δx_pos hN).ne'

/-- Discrete horizon `δ = r * Δx`. -/
noncomputable def horizon (N r : ℕ) : ℝ := (r : ℝ) * Δx N

/-- Definitional characterization of `horizon`. -/
theorem horizon_def (N r : ℕ) : horizon N r = (r : ℝ) * Δx N := rfl

/-- Nonnegativity of `horizon N r`. -/
theorem horizon_nonneg (N r : ℕ) : 0 ≤ horizon N r := mul_nonneg (Nat.cast_nonneg r) (Δx_nonneg N)
/-- Strict positivity of `horizon N r` for `1 ≤ N` and `1 ≤ r`. -/
theorem horizon_pos {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) : 0 < horizon N r :=
  mul_pos (Nat.cast_pos.mpr hr) (Δx_pos hN)
/-- Nonzeroness of `horizon N r` for `1 ≤ N` and `1 ≤ r`. -/
theorem horizon_ne_zero {N r : ℕ} (hN : 1 ≤ N) (hr : 1 ≤ r) : horizon N r ≠ 0 :=
  (horizon_pos hN hr).ne'

/-- Temporal step size `Δt = T / N_T`. -/
noncomputable def Δt (T : ℝ) (N_T : ℕ) : ℝ := T / (N_T : ℝ)

/-- Definitional characterization of `Δt`. -/
theorem Δt_def (T : ℝ) (N_T : ℕ) : Δt T N_T = T / (N_T : ℝ) := rfl

/-- Nonnegativity of `Δt T N_T` for `0 ≤ T`. -/
theorem Δt_nonneg {T : ℝ} (hT : 0 ≤ T) (N_T : ℕ) : 0 ≤ Δt T N_T :=
  div_nonneg hT (Nat.cast_nonneg N_T)
/-- Strict positivity of `Δt T N_T` for `0 < T` and `1 ≤ N_T`. -/
theorem Δt_pos {T : ℝ} {N_T : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) : 0 < Δt T N_T :=
  div_pos hT (Nat.cast_pos.mpr hNT)
/-- Nonzeroness of `Δt T N_T` for `0 < T` and `1 ≤ N_T`. -/
theorem Δt_ne_zero {T : ℝ} {N_T : ℕ} (hT : 0 < T) (hNT : 1 ≤ N_T) : Δt T N_T ≠ 0 :=
  (Δt_pos hT hNT).ne'

/-- Spatial grid node `x_i = (i - N) * Δx`, placing the nonlocal-to-local interface at `i = N`. -/
noncomputable def gridPt (N : ℕ) (i : ℤ) : ℝ := ((i - N : ℤ) : ℝ) * Δx N

/-- Definitional characterization of `gridPt`. -/
theorem gridPt_def (N : ℕ) : gridPt N = fun i ↦ ((i - N : ℤ) : ℝ) * Δx N := rfl

@[simp, grind =]
theorem gridPt_apply (N : ℕ) (i : ℤ) : gridPt N i = ((i - N : ℤ) : ℝ) * Δx N := rfl

/-- Evaluation of the interface grid point `gridPt N N = 0`. -/
theorem gridPt_self (N : ℕ) : gridPt N N = 0 := by simp [gridPt_apply]
/-- Left domain endpoint `gridPt N 0 = -1` for `1 ≤ N`. -/
theorem gridPt_zero {N : ℕ} (hN : 1 ≤ N) : gridPt N 0 = -1 := by
  simp [gridPt_apply, Δx_def, (Nat.cast_pos.mpr hN).ne']
/-- Right domain endpoint `gridPt N (2 * N) = 1` for `1 ≤ N`. -/
theorem gridPt_two_mul {N : ℕ} (hN : 1 ≤ N) : gridPt N (2 * (N : ℤ)) = 1 := by
  simp only [gridPt_apply, Δx_def]
  push_cast
  have hcast : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
  field_simp [hcast]; ring
/-- Horizon grid point `gridPt N (N + r) = horizon N r`. -/
theorem gridPt_add_nat_eq_horizon (N r : ℕ) : gridPt N ((N : ℤ) + r) = horizon N r := by
  simp [gridPt_apply, horizon_def]
/-- Nonnegativity of `gridPt N i` for `N ≤ i`. -/
theorem gridPt_nonneg_of_le {N : ℕ} {i : ℤ} (hi : (N : ℤ) ≤ i) : 0 ≤ gridPt N i := by
  rw [gridPt_apply]
  exact mul_nonneg (by exact_mod_cast sub_nonneg.mpr hi) (Δx_nonneg N)
/-- Upper horizon bound `gridPt N i ≤ horizon N r` for `i ≤ N + r`. -/
theorem gridPt_le_horizon_of_le {N r : ℕ} {i : ℤ} (hi : i ≤ (N : ℤ) + r) :
    gridPt N i ≤ horizon N r := by
  rw [gridPt_apply, horizon_def]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (sub_le_iff_le_add'.mpr hi : i - (N : ℤ) ≤ r)) (Δx_nonneg N)

/-- Temporal grid node `t_n = n * Δt`. -/
noncomputable def timePt (T : ℝ) (N_T : ℕ) (n : ℕ) : ℝ := (n : ℝ) * Δt T N_T

/-- Definitional characterization of `timePt`. -/
theorem timePt_def (T : ℝ) (N_T : ℕ) : timePt T N_T = fun n : ℕ ↦ (n : ℝ) * Δt T N_T := rfl

@[simp, grind =]
theorem timePt_apply (T : ℝ) (N_T : ℕ) (n : ℕ) : timePt T N_T n = (n : ℝ) * Δt T N_T := rfl

/-- Initial time node `timePt T N_T 0 = 0`. -/
theorem timePt_zero (T : ℝ) (N_T : ℕ) : timePt T N_T 0 = 0 := by simp [timePt_apply]
/-- Final time node `timePt T N_T N_T = T` for `1 ≤ N_T`. -/
theorem timePt_self (T : ℝ) {N_T : ℕ} (hNT : 1 ≤ N_T) : timePt T N_T N_T = T := by
  simp only [timePt_apply, Δt_def]; field_simp [(Nat.cast_pos.mpr hNT).ne']

/-- Interior spatial grid index set `I_Ω = {1, ..., 2N - 1}`. -/
def interiorIdx (N : ℕ) : Finset ℤ := Finset.Icc 1 (2 * (N : ℤ) - 1)

/-- Definitional characterization of `interiorIdx`. -/
theorem interiorIdx_def (N : ℕ) : interiorIdx N = Finset.Icc 1 (2 * (N : ℤ) - 1) := rfl

@[simp, grind =]
theorem mem_interiorIdx (N : ℕ) (i : ℤ) :
    i ∈ interiorIdx N ↔ 1 ≤ i ∧ i ≤ 2 * (N : ℤ) - 1 := by simp [interiorIdx]

/-- Nonlocal volumetric boundary index set `I_{Ω_n} = {1 - r, ..., 0}`. -/
def nonlocalBdryIdx (r : ℕ) : Finset ℤ := Finset.Icc (1 - (r : ℤ)) 0

/-- Definitional characterization of `nonlocalBdryIdx`. -/
theorem nonlocalBdryIdx_def (r : ℕ) : nonlocalBdryIdx r = Finset.Icc (1 - (r : ℤ)) 0 := rfl

@[simp, grind =]
theorem mem_nonlocalBdryIdx (r : ℕ) (i : ℤ) :
    i ∈ nonlocalBdryIdx r ↔ 1 - (r : ℤ) ≤ i ∧ i ≤ 0 := by simp [nonlocalBdryIdx]

/-- Local Dirichlet boundary index set `I_{Ω_c} = {2N}`. -/
def localBdryIdx (N : ℕ) : Finset ℤ := {2 * (N : ℤ)}

/-- Definitional characterization of `localBdryIdx`. -/
theorem localBdryIdx_def (N : ℕ) : localBdryIdx N = {2 * (N : ℤ)} := rfl

@[simp, grind =]
theorem mem_localBdryIdx (N : ℕ) (i : ℤ) :
    i ∈ localBdryIdx N ↔ i = 2 * (N : ℤ) := by simp [localBdryIdx]

/-- Combined boundary index set `I_B = I_{Ω_n} ∪ I_{Ω_c}`. -/
def bdryIdx (N r : ℕ) : Finset ℤ := nonlocalBdryIdx r ∪ localBdryIdx N

/-- Definitional characterization of `bdryIdx`. -/
theorem bdryIdx_def (N r : ℕ) : bdryIdx N r = nonlocalBdryIdx r ∪ localBdryIdx N := rfl

@[simp, grind =]
theorem mem_bdryIdx (N r : ℕ) (i : ℤ) :
    i ∈ bdryIdx N r ↔ (1 - (r : ℤ) ≤ i ∧ i ≤ 0) ∨ i = 2 * (N : ℤ) := by simp [bdryIdx]

/-- Total computational stencil index set `I = I_Ω ∪ I_B`. -/
def totalIdx (N r : ℕ) : Finset ℤ := interiorIdx N ∪ bdryIdx N r

/-- Definitional characterization of `totalIdx`. -/
theorem totalIdx_def (N r : ℕ) : totalIdx N r = interiorIdx N ∪ bdryIdx N r := rfl

@[simp, grind =]
theorem mem_totalIdx (N r : ℕ) (i : ℤ) :
    i ∈ totalIdx N r ↔ i ∈ interiorIdx N ∨ i ∈ bdryIdx N r := by simp [totalIdx]

/-- Inclusion of interior indices `I_Ω` into `totalIdx N r`. -/
theorem interiorIdx_subset_totalIdx (N r : ℕ) : interiorIdx N ⊆ totalIdx N r :=
  Finset.subset_union_left
/-- Inclusion of boundary indices `I_B` into `totalIdx N r`. -/
theorem bdryIdx_subset_totalIdx (N r : ℕ) : bdryIdx N r ⊆ totalIdx N r := Finset.subset_union_right
/-- Inclusion of nonlocal boundary indices `I_{Ω_n}` into `bdryIdx N r`. -/
theorem nonlocalBdryIdx_subset_bdryIdx (N r : ℕ) : nonlocalBdryIdx r ⊆ bdryIdx N r :=
  Finset.subset_union_left
/-- Inclusion of local boundary index `I_{Ω_c}` into `bdryIdx N r`. -/
theorem localBdryIdx_subset_bdryIdx (N r : ℕ) : localBdryIdx N ⊆ bdryIdx N r :=
  Finset.subset_union_right

/-- For `1 ≤ N`, `totalIdx N r` coincides with `Finset.Icc (1 - r) (2N)`. -/
theorem totalIdx_eq_Icc {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    totalIdx N r = Finset.Icc (1 - (r : ℤ)) (2 * (N : ℤ)) := by
  ext i; simp only [mem_totalIdx, mem_interiorIdx, mem_bdryIdx, Finset.mem_Icc]; omega

/-- The interior and boundary index sets are disjoint. -/
theorem disjoint_interiorIdx_bdryIdx (N r : ℕ) : Disjoint (interiorIdx N) (bdryIdx N r) := by
  rw [Finset.disjoint_left]; intro i hi hb
  simp only [mem_interiorIdx] at hi; simp only [mem_bdryIdx] at hb; omega

/-- Nonemptiness of `interiorIdx N` for `1 ≤ N`. -/
theorem nonempty_interiorIdx {N : ℕ} (hN : 1 ≤ N) : (interiorIdx N).Nonempty :=
  ⟨1, by simp only [mem_interiorIdx]; omega⟩
/-- Nonemptiness of `nonlocalBdryIdx r` for `1 ≤ r`. -/
theorem nonempty_nonlocalBdryIdx {r : ℕ} (hr : 1 ≤ r) : (nonlocalBdryIdx r).Nonempty :=
  ⟨0, by simp only [mem_nonlocalBdryIdx]; omega⟩
/-- Nonemptiness of `localBdryIdx N`. -/
theorem nonempty_localBdryIdx (N : ℕ) : (localBdryIdx N).Nonempty := ⟨2 * (N : ℤ), by simp⟩
/-- Nonemptiness of `bdryIdx N r`. -/
theorem nonempty_bdryIdx (N r : ℕ) : (bdryIdx N r).Nonempty := ⟨2 * (N : ℤ), by simp⟩
/-- Nonemptiness of `totalIdx N r`. -/
theorem nonempty_totalIdx (N r : ℕ) : (totalIdx N r).Nonempty := ⟨2 * (N : ℤ), by simp⟩

private lemma one_le_of_mem_interiorIdx {N : ℕ} {i : ℤ} (hi : i ∈ interiorIdx N) : 1 ≤ N := by
  simp only [mem_interiorIdx] at hi; omega

/-- Stencil closure for the right nonlocal neighbor `i + j` (`1 ≤ j ≤ r`, `r ≤ N`). -/
theorem add_mem_totalIdx_of_nonlocal {N r : ℕ} (hrN : r ≤ N) {i : ℤ}
    (hi : i ∈ interiorIdx N) (hiN : i ≤ N) {j : ℕ} (hj : j ∈ Finset.Icc 1 r) :
    i + (j : ℤ) ∈ totalIdx N r := by
  rw [totalIdx_eq_Icc (one_le_of_mem_interiorIdx hi), Finset.mem_Icc]
  simp only [mem_interiorIdx] at hi
  simp only [Finset.mem_Icc] at hj
  omega

/-- Stencil closure for the left nonlocal neighbor `i - j` (`1 ≤ j ≤ r`). -/
theorem sub_mem_totalIdx_of_nonlocal {N r : ℕ} {i : ℤ}
    (hi : i ∈ interiorIdx N) {j : ℕ} (hj : j ∈ Finset.Icc 1 r) :
    i - (j : ℤ) ∈ totalIdx N r := by
  rw [totalIdx_eq_Icc (one_le_of_mem_interiorIdx hi), Finset.mem_Icc]
  simp only [mem_interiorIdx] at hi
  simp only [Finset.mem_Icc] at hj
  omega

/-- Stencil closure for the right nearest neighbor `i + 1` of any interior node (`1 ≤ r`). -/
theorem add_one_mem_totalIdx_of_interior {N r : ℕ} (hr : 1 ≤ r) {i : ℤ}
    (hi : i ∈ interiorIdx N) :
    i + 1 ∈ totalIdx N r := by
  rw [totalIdx_eq_Icc (one_le_of_mem_interiorIdx hi), Finset.mem_Icc]
  simp only [mem_interiorIdx] at hi
  omega

/-- Stencil closure for the left nearest neighbor `i - 1` of any interior node (`1 ≤ r`). -/
theorem sub_one_mem_totalIdx_of_interior {N r : ℕ} (hr : 1 ≤ r) {i : ℤ}
    (hi : i ∈ interiorIdx N) :
    i - 1 ∈ totalIdx N r := by
  rw [totalIdx_eq_Icc (one_le_of_mem_interiorIdx hi), Finset.mem_Icc]
  simp only [mem_interiorIdx] at hi
  omega

/-- Stencil closure for the right transitional neighbor `i + j - 1` under `2 * r ≤ N + 2`. -/
theorem add_sub_one_mem_totalIdx_of_transitional {N r : ℕ} (h2r : 2 * r ≤ N + 2) {i : ℤ}
    (hi : i ∈ interiorIdx N) (hi_gt : (N : ℤ) < i) {j : ℕ}
    (hj : j ∈ Finset.Icc ((i - N).toNat + 1) r) :
    i + (j : ℤ) - 1 ∈ totalIdx N r := by
  rw [totalIdx_eq_Icc (one_le_of_mem_interiorIdx hi), Finset.mem_Icc]
  simp only [mem_interiorIdx] at hi
  simp only [Finset.mem_Icc] at hj
  omega

/-- Stencil closure for the left transitional neighbor `i - j + 1` under `r ≤ N`. -/
theorem sub_add_one_mem_totalIdx_of_transitional {N r : ℕ} (hrN : r ≤ N) {i : ℤ}
    (hi : i ∈ interiorIdx N) (hi_gt : (N : ℤ) < i) {j : ℕ}
    (hj : j ∈ Finset.Icc ((i - N).toNat + 1) r) :
    i - (j : ℤ) + 1 ∈ totalIdx N r := by
  rw [totalIdx_eq_Icc (one_le_of_mem_interiorIdx hi), Finset.mem_Icc]
  simp only [mem_interiorIdx] at hi
  simp only [Finset.mem_Icc] at hj
  omega

end GridAndIndices

/-! ### 4. Integral Weights on Subintervals -/

section Weights

/-- Second-moment subinterval weight `∫_{(j-1)Δx}^{jΔx} s^2 γ_δ(s) ds`. -/
noncomputable def weight2 (N : ℕ) (γ_δ : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), s ^ 2 * γ_δ s

/-- Definitional characterization of `weight2`. -/
theorem weight2_def (N : ℕ) (γ_δ : ℝ → ℝ) (j : ℕ) :
    weight2 N γ_δ j = ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), s ^ 2 * γ_δ s := rfl

@[simp] theorem weight2_zero (N : ℕ) (γ_δ : ℝ → ℝ) : weight2 N γ_δ 0 = 0 := by simp [weight2]

/-- First-moment subinterval weight `∫_{(j-1)Δx}^{jΔx} s γ_δ(s) ds`. -/
noncomputable def weight1 (N : ℕ) (γ_δ : ℝ → ℝ) (j : ℕ) : ℝ :=
  ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), s * γ_δ s

/-- Definitional characterization of `weight1`. -/
theorem weight1_def (N : ℕ) (γ_δ : ℝ → ℝ) (j : ℕ) :
    weight1 N γ_δ j = ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), s * γ_δ s := rfl

@[simp] theorem weight1_zero (N : ℕ) (γ_δ : ℝ → ℝ) : weight1 N γ_δ 0 = 0 := by simp [weight1]

private lemma subinterval_endpoints_le (N j : ℕ) :
    ((j - 1 : ℕ) : ℝ) * Δx N ≤ (j : ℝ) * Δx N :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) (Δx_nonneg N)

/-- Nonnegativity of `weight1` for any nonnegative kernel `γ_δ`. -/
theorem weight1_nonneg {γ_δ : ℝ → ℝ} (hγ : ∀ s, 0 ≤ γ_δ s) (N j : ℕ) :
    0 ≤ weight1 N γ_δ j := by
  rw [weight1_def]
  refine intervalIntegral.integral_nonneg (subinterval_endpoints_le N j) fun s hs ↦ ?_
  exact mul_nonneg ((mul_nonneg (Nat.cast_nonneg _) (Δx_nonneg N)).trans hs.1) (hγ s)

/-- Nonnegativity of `weight2` for any nonnegative kernel `γ_δ`. -/
theorem weight2_nonneg {γ_δ : ℝ → ℝ} (hγ : ∀ s, 0 ≤ γ_δ s) (N j : ℕ) :
    0 ≤ weight2 N γ_δ j := by
  rw [weight2_def]
  exact intervalIntegral.integral_nonneg (subinterval_endpoints_le N j) fun s _ ↦
    mul_nonneg (sq_nonneg s) (hγ s)

/-- Strict positivity of `weight2 N (rescaledKernel (horizon N r) γ) 1`. -/
theorem weight2_pos_one {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {N r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) :
    0 < weight2 N (rescaledKernel (horizon N r) γ) 1 := by
  have hdx_pos : 0 < Δx N := Δx_pos hN
  have hdx_le : Δx N ≤ horizon N r :=
    horizon_def N r ▸ le_mul_of_one_le_left hdx_pos.le (by exact_mod_cast hr)
  simpa [weight2_def] using integral_zero_pos_sq_mul_rescaledKernel hγ hdx_pos hdx_le

/-- Lower comparison `((j - 1 : ℕ) : ℝ) * Δx N * weight1 N γ_δ j ≤ weight2 N γ_δ j`. -/
theorem weight2_ge_mul_weight1_of_integrable {γ_δ : ℝ → ℝ} (hγ : ∀ s, 0 ≤ γ_δ s) {N j : ℕ}
    (h1 : IntervalIntegrable (fun s ↦ s * γ_δ s) volume
      (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N))
    (h2 : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume
      (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N)) :
    ((j - 1 : ℕ) : ℝ) * Δx N * weight1 N γ_δ j ≤ weight2 N γ_δ j := by
  rw [weight1_def, weight2_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (subinterval_endpoints_le N j)
    (h1.const_mul _) h2 fun s hs ↦ ?_
  have hs_nonneg : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) (Δx_nonneg N)).trans hs.1
  calc
    ((j - 1 : ℕ) : ℝ) * Δx N * (s * γ_δ s) ≤ s * (s * γ_δ s) :=
      mul_le_mul_of_nonneg_right hs.1 (mul_nonneg hs_nonneg (hγ s))
    _ = s ^ 2 * γ_δ s := by ring

/-- Lower comparison `((j - 1 : ℕ) : ℝ) * Δx N * weight1 ≤ weight2` for a rescaled QNL profile. -/
theorem weight2_ge_mul_weight1 {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {N r j : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hj : j ≤ r) :
    ((j - 1 : ℕ) : ℝ) * Δx N * weight1 N (rescaledKernel (horizon N r) γ) j ≤
      weight2 N (rescaledKernel (horizon N r) γ) j :=
  weight2_ge_mul_weight1_of_integrable
    (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s)
    (intervalIntegrable_mul_rescaledKernel hγ (horizon_pos hN hr)
      (mul_nonneg (Nat.cast_nonneg _) (Δx_nonneg N)) (subinterval_endpoints_le N j)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Δx_nonneg N)))
    (intervalIntegrable_sq_mul_rescaledKernel hγ (horizon_pos hN hr)
      (mul_nonneg (Nat.cast_nonneg _) (Δx_nonneg N)) (subinterval_endpoints_le N j)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Δx_nonneg N)))

/-- Upper comparison `weight2 N γ_δ j ≤ (j : ℝ) * Δx N * weight1 N γ_δ j`. -/
theorem weight2_le_mul_weight1_of_integrable {γ_δ : ℝ → ℝ} (hγ : ∀ s, 0 ≤ γ_δ s) {N j : ℕ}
    (h1 : IntervalIntegrable (fun s ↦ s * γ_δ s) volume
      (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N))
    (h2 : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume
      (((j - 1 : ℕ) : ℝ) * Δx N) ((j : ℝ) * Δx N)) :
    weight2 N γ_δ j ≤ (j : ℝ) * Δx N * weight1 N γ_δ j := by
  rw [weight1_def, weight2_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (subinterval_endpoints_le N j)
    h2 (h1.const_mul _) fun s hs ↦ ?_
  have hs_nonneg : 0 ≤ s := (mul_nonneg (Nat.cast_nonneg _) (Δx_nonneg N)).trans hs.1
  calc
    s ^ 2 * γ_δ s = s * (s * γ_δ s) := by ring
    _ ≤ (j : ℝ) * Δx N * (s * γ_δ s) :=
      mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hs_nonneg (hγ s))

/-- Upper comparison `weight2 ≤ (j : ℝ) * Δx N * weight1` for a rescaled QNL profile. -/
theorem weight2_le_mul_weight1 {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {N r j : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) (hj : j ≤ r) :
    weight2 N (rescaledKernel (horizon N r) γ) j ≤
      (j : ℝ) * Δx N * weight1 N (rescaledKernel (horizon N r) γ) j :=
  weight2_le_mul_weight1_of_integrable
    (fun s ↦ rescaledKernel_nonneg hγ (horizon_nonneg N r) s)
    (intervalIntegrable_mul_rescaledKernel hγ (horizon_pos hN hr)
      (mul_nonneg (Nat.cast_nonneg _) (Δx_nonneg N)) (subinterval_endpoints_le N j)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Δx_nonneg N)))
    (intervalIntegrable_sq_mul_rescaledKernel hγ (horizon_pos hN hr)
      (mul_nonneg (Nat.cast_nonneg _) (Δx_nonneg N)) (subinterval_endpoints_le N j)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (Δx_nonneg N)))

private lemma sum_Icc_succ_eq_sum_Ico {α : Type*} [AddCommMonoid α] (m n : ℕ) (f : ℕ → α) :
    ∑ j ∈ Finset.Icc (m + 1) n, f j = ∑ k ∈ Finset.Ico m n, f (k + 1) := by
  refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
  · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ico]; omega
  · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
  · intro k hk; simp only [Finset.mem_Ico] at hk; exact ⟨k + 1, by simp [hk.1, hk.2], by omega⟩
  · intro j hj; simp only [Finset.mem_Icc] at hj; exact congrArg f (by omega)

private lemma sum_integral_subintervals {f : ℝ → ℝ} {N m n : ℕ} (hmn : m ≤ n)
    (hint : IntervalIntegrable f volume ((m : ℝ) * Δx N) ((n : ℝ) * Δx N)) :
    ∑ j ∈ Finset.Icc (m + 1) n,
        ∫ s in (((j - 1 : ℕ) : ℝ) * Δx N)..((j : ℝ) * Δx N), f s =
      ∫ s in ((m : ℝ) * Δx N)..((n : ℝ) * Δx N), f s := by
  rw [sum_Icc_succ_eq_sum_Ico]
  have hcongr : ∑ k ∈ Finset.Ico m n,
      ∫ s in (((k + 1 - 1 : ℕ) : ℝ) * Δx N)..(((k + 1 : ℕ) : ℝ) * Δx N), f s =
      ∑ k ∈ Finset.Ico m n, ∫ s in ((k : ℝ) * Δx N)..(((k + 1 : ℕ) : ℝ) * Δx N), f s :=
    Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hcongr]
  refine intervalIntegral.sum_integral_adjacent_intervals_Ico hmn (a := fun k ↦ (k : ℝ) * Δx N) ?_
  intro k hk
  refine hint.mono_set ?_
  rw [uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) (Δx_nonneg N)),
    uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (Δx_nonneg N))]
  exact Icc_subset_Icc (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.1) (Δx_nonneg N))
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.2) (Δx_nonneg N))

/-- Total second-moment weight sum equals `1`: `∑_{j=1}^r weight2 N (rescaledKernel δ γ) j = 1`. -/
theorem sum_weight2_eq_one {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {N r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) :
    ∑ j ∈ Finset.Icc 1 r, weight2 N (rescaledKernel (horizon N r) γ) j = 1 := by
  have hδ : 0 < horizon N r := horizon_pos hN hr
  have hint : IntervalIntegrable (fun s ↦ s ^ 2 * rescaledKernel (horizon N r) γ s)
      volume (((0 : ℕ) : ℝ) * Δx N) ((r : ℝ) * Δx N) := by
    simpa [horizon_def] using intervalIntegrable_sq_mul_rescaledKernel hγ hδ le_rfl hδ.le le_rfl
  calc
    ∑ j ∈ Finset.Icc 1 r, weight2 N (rescaledKernel (horizon N r) γ) j
      = ∫ s in (((0 : ℕ) : ℝ) * Δx N)..((r : ℝ) * Δx N),
          s ^ 2 * rescaledKernel (horizon N r) γ s := sum_integral_subintervals (Nat.zero_le r) hint
    _ = ∫ s in (0 : ℝ)..(horizon N r), s ^ 2 * rescaledKernel (horizon N r) γ s := by
      simp [horizon_def]
    _ = 1 := integral_zero_horizon_sq_mul_rescaledKernel hγ hδ

private lemma gridPt_eq_toNat_mul {N : ℕ} {i : ℤ} (hiN : (N : ℤ) ≤ i) :
    ((i - (N : ℤ)).toNat : ℝ) * Δx N = gridPt N i := by
  rw [gridPt_apply]; congr 1; exact_mod_cast Int.toNat_of_nonneg (sub_nonneg.mpr hiN)

/-- Sum of transitional first-moment weights equals `∫_{x_i}^δ s γ_δ(s) ds`. -/
theorem sum_weight1_eq_integral_gridPt_horizon_of_integrable {N r : ℕ} {γ_δ : ℝ → ℝ}
    {i : ℤ} (hiN : (N : ℤ) ≤ i) (hir : i ≤ (N : ℤ) + r)
    (hint : IntervalIntegrable (fun s ↦ s * γ_δ s) volume (gridPt N i) (horizon N r)) :
    ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r, weight1 N γ_δ j =
      ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s := by
  have hgrid := gridPt_eq_toNat_mul hiN
  have hint' : IntervalIntegrable (fun s ↦ s * γ_δ s) volume
      (((i - (N : ℤ)).toNat : ℝ) * Δx N) ((r : ℝ) * Δx N) := by
    rw [hgrid, ← horizon_def]; exact hint
  rw [← hgrid, horizon_def]
  exact sum_integral_subintervals (by omega) hint'

/-- Sum of transitional first-moment weights for a rescaled QNL kernel. -/
theorem sum_weight1_eq_integral_gridPt_horizon {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {N r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {i : ℤ} (hiN : (N : ℤ) ≤ i) (hir : i ≤ (N : ℤ) + r) :
    ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r, weight1 N (rescaledKernel (horizon N r) γ) j =
      ∫ s in (gridPt N i)..(horizon N r), s * rescaledKernel (horizon N r) γ s :=
  sum_weight1_eq_integral_gridPt_horizon_of_integrable hiN hir
    (intervalIntegrable_mul_rescaledKernel hγ (horizon_pos hN hr)
      (gridPt_nonneg_of_le hiN) (gridPt_le_horizon_of_le hir) le_rfl)

/-- Sum of lower second-moment weights equals `∫_0^{x_i} s^2 γ_δ(s) ds`. -/
theorem sum_weight2_eq_integral_zero_gridPt_of_integrable {N : ℕ} {γ_δ : ℝ → ℝ}
    {i : ℤ} (hiN : (N : ℤ) ≤ i)
    (hint : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume 0 (gridPt N i)) :
    ∑ j ∈ Finset.Icc 1 (i - N).toNat, weight2 N γ_δ j =
      ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s := by
  have hgrid := gridPt_eq_toNat_mul hiN
  have hint' : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume
      (((0 : ℕ) : ℝ) * Δx N) (((i - (N : ℤ)).toNat : ℝ) * Δx N) := by
    rw [Nat.cast_zero, zero_mul, hgrid]; exact hint
  have hres := sum_integral_subintervals (Nat.zero_le (i - (N : ℤ)).toNat) hint'
  rw [Nat.cast_zero, zero_mul, hgrid] at hres
  exact hres

/-- Sum of lower second-moment weights for a rescaled QNL kernel. -/
theorem sum_weight2_eq_integral_zero_gridPt {γ : ℝ → ℝ} (hγ : IsQNLProfile γ) {N r : ℕ}
    (hN : 1 ≤ N) (hr : 1 ≤ r) {i : ℤ} (hiN : (N : ℤ) ≤ i) (hir : i ≤ (N : ℤ) + r) :
    ∑ j ∈ Finset.Icc 1 (i - N).toNat, weight2 N (rescaledKernel (horizon N r) γ) j =
      ∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * rescaledKernel (horizon N r) γ s :=
  sum_weight2_eq_integral_zero_gridPt_of_integrable hiN
    (intervalIntegrable_sq_mul_rescaledKernel hγ (horizon_pos hN hr)
      le_rfl (gridPt_nonneg_of_le hiN) (gridPt_le_horizon_of_le hir))

/-- Sum of upper second-moment weights equals `∫_{x_i}^δ s^2 γ_δ(s) ds`. -/
theorem sum_weight2_eq_integral_gridPt_horizon_of_integrable {N r : ℕ} {γ_δ : ℝ → ℝ}
    {i : ℤ} (hiN : (N : ℤ) ≤ i) (hir : i ≤ (N : ℤ) + r)
    (hint : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume (gridPt N i) (horizon N r)) :
    ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r, weight2 N γ_δ j =
      ∫ s in (gridPt N i)..(horizon N r), s ^ 2 * γ_δ s := by
  have hgrid := gridPt_eq_toNat_mul hiN
  have hint' : IntervalIntegrable (fun s ↦ s ^ 2 * γ_δ s) volume
      (((i - (N : ℤ)).toNat : ℝ) * Δx N) ((r : ℝ) * Δx N) := by
    rw [hgrid, ← horizon_def]; exact hint
  rw [← hgrid, horizon_def]
  exact sum_integral_subintervals (by omega) hint'

end Weights

/-! ### 5. Discrete QNL Finite-Difference Operators and Discrete Evolution Problem -/

section DiscreteOperators

private lemma sum_add_trans (s : Finset ℕ) (a₁ a₂ b₁ b₂ c₁ c₂ d w : ℕ → ℝ) :
    ∑ j ∈ s, ((a₁ j + a₂ j - 2 * (b₁ j + b₂ j) + (c₁ j + c₂ j)) / d j * w j) =
      ∑ j ∈ s, ((a₁ j - 2 * b₁ j + c₁ j) / d j * w j) +
        ∑ j ∈ s, ((a₂ j - 2 * b₂ j + c₂ j) / d j * w j) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_add_anti (s : Finset ℕ) (a₁ a₂ c₁ c₂ d w : ℕ → ℝ) :
    ∑ j ∈ s, ((a₁ j + a₂ j - (c₁ j + c₂ j)) / d j * w j) =
      ∑ j ∈ s, ((a₁ j - c₁ j) / d j * w j) + ∑ j ∈ s, ((a₂ j - c₂ j) / d j * w j) := by
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_smul_trans (s : Finset ℕ) (k : ℝ) (a b c d w : ℕ → ℝ) :
    ∑ j ∈ s, ((k * a j - 2 * (k * b j) + k * c j) / d j * w j) =
      k * ∑ j ∈ s, ((a j - 2 * b j + c j) / d j * w j) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

private lemma sum_smul_anti (s : Finset ℕ) (k : ℝ) (a c d w : ℕ → ℝ) :
    ∑ j ∈ s, ((k * a j - k * c j) / d j * w j) =
      k * ∑ j ∈ s, ((a j - c j) / d j * w j) := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Maximum-principle-preserving discrete QNL finite-difference operator `L^{qnl}_{δ,Δx}`
(with `i ≤ N` in the nonlocal branch and `N < i ≤ N + r` in the transitional branch). -/
noncomputable def discreteQNLOp (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ≤ N then
    ∑ j ∈ Finset.Icc 1 r,
      (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j
  else if i ≤ N + r then
    ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
        (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
    - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
        (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
    + (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
    + ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
        gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
        ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2)
  else
    (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2

/-- Definitional characterization of `discreteQNLOp`. -/
theorem discreteQNLOp_def (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) :
    discreteQNLOp N r γ_δ v i =
      if i ≤ N then
        ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
            weight2 N γ_δ j
      else if i ≤ N + r then
        ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
        - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
        + (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
        + ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
            gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
            ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2)
      else
        (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2 :=
  rfl

@[simp, grind =]
theorem discreteQNLOp_of_le (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ} (hi : i ≤ N) :
    discreteQNLOp N r γ_δ v i =
      ∑ j ∈ Finset.Icc 1 r,
        (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
          weight2 N γ_δ j := by
  simp [discreteQNLOp_def, hi]

@[simp, grind =]
theorem discreteQNLOp_of_gt_of_le (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ}
    (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    discreteQNLOp N r γ_δ v i =
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
          (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
      - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
          (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
      + (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
      + ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
          gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
          ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2) := by
  simp [discreteQNLOp_def, not_le.mpr hi1, hi2]

@[simp, grind =]
theorem discreteQNLOp_of_gt (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ}
    (hi : (N : ℤ) + r < i) :
    discreteQNLOp N r γ_δ v i = (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2 := by
  have hiN : ¬ i ≤ N := by omega
  simp [discreteQNLOp_def, hiN, not_le.mpr hi]

/-- Cancellation of the forward nonlocal shifts in the transitional branch of `discreteQNLOp`,
leaving only nonnegative-coefficient backward shifts `v (i - j + 1) - v i`. -/
theorem discreteQNLOp_transitional_eq_simplified (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ}
    (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    discreteQNLOp N r γ_δ v i =
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i - (j : ℤ) + 1) - v i) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
      + (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
      + ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
          gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
          ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2) := by
  rw [discreteQNLOp_of_gt_of_le N r γ_δ v hi1 hi2]
  have hsum :
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j -
        ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j =
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i - (j : ℤ) + 1) - v i) / (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hnum :
        (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) -
          (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) =
        2 * (v (i - (j : ℤ) + 1) - v i) := by ring
    rw [← sub_mul, ← sub_div, hnum]
    have hden : 2 * ((j : ℝ) - 1) * Δx N = 2 * (((j : ℝ) - 1) * Δx N) := by ring
    rw [hden, mul_div_mul_left _ _ two_ne_zero]
  rw [hsum]

/-- Additivity of `discreteQNLOp` in the grid function. -/
theorem discreteQNLOp_add (N r : ℕ) (γ_δ : ℝ → ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    discreteQNLOp N r γ_δ (v + w) i =
      discreteQNLOp N r γ_δ v i + discreteQNLOp N r γ_δ w i := by
  simp only [discreteQNLOp_def, Pi.add_apply]
  split_ifs
  · exact sum_add_trans _ (fun j ↦ v (i + j)) (fun j ↦ w (i + j)) (fun _ ↦ v i) (fun _ ↦ w i)
      (fun j ↦ v (i - j)) (fun j ↦ w (i - j)) (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ)
  · rw [sum_add_trans _ (fun j ↦ v (i + j - 1)) (fun j ↦ w (i + j - 1)) (fun _ ↦ v i)
        (fun _ ↦ w i) (fun j ↦ v (i - j + 1)) (fun j ↦ w (i - j + 1))
        (fun j ↦ 2 * ((j : ℝ) - 1) * Δx N) (weight1 N γ_δ),
      sum_add_anti _ (fun j ↦ v (i + j - 1)) (fun j ↦ w (i + j - 1))
        (fun j ↦ v (i - j + 1)) (fun j ↦ w (i - j + 1))
        (fun j ↦ 2 * ((j : ℝ) - 1) * Δx N) (weight1 N γ_δ)]
    ring
  · ring

/-- Scalar homogeneity of `discreteQNLOp` in the grid function. -/
theorem discreteQNLOp_smul (N r : ℕ) (γ_δ : ℝ → ℝ) (c : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    discreteQNLOp N r γ_δ (c • v) i = c * discreteQNLOp N r γ_δ v i := by
  simp only [discreteQNLOp_def, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact sum_smul_trans _ c (fun j ↦ v (i + j)) (fun _ ↦ v i) (fun j ↦ v (i - j))
      (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ)
  · rw [sum_smul_trans _ c (fun j ↦ v (i + j - 1)) (fun _ ↦ v i) (fun j ↦ v (i - j + 1))
        (fun j ↦ 2 * ((j : ℝ) - 1) * Δx N) (weight1 N γ_δ),
      sum_smul_anti _ c (fun j ↦ v (i + j - 1)) (fun j ↦ v (i - j + 1))
        (fun j ↦ 2 * ((j : ℝ) - 1) * Δx N) (weight1 N γ_δ)]
    ring
  · ring

@[simp]
theorem discreteQNLOp_const (N r : ℕ) (γ_δ : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    discreteQNLOp N r γ_δ (fun _ ↦ c) i = 0 := by
  have h0 : c - 2 * c + c = 0 := by ring
  rw [discreteQNLOp_def]; split_ifs <;> simp [h0]

/-- Invariance of `discreteQNLOp` under shifting a grid function by a constant. -/
theorem discreteQNLOp_add_const (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    discreteQNLOp N r γ_δ (fun k ↦ v k + c) i = discreteQNLOp N r γ_δ v i := by
  have hfn : (fun k ↦ v k + c) = v + (fun _ ↦ c) := rfl
  rw [hfn, discreteQNLOp_add, discreteQNLOp_const, add_zero]

/-- Linearity of `discreteQNLOp` with respect to subtraction of grid functions. -/
theorem discreteQNLOp_sub (N r : ℕ) (γ_δ : ℝ → ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    discreteQNLOp N r γ_δ (v - w) i =
      discreteQNLOp N r γ_δ v i - discreteQNLOp N r γ_δ w i := by
  have hfn : v - w = v + ((-1 : ℝ) • w) := by ext k; simp [sub_eq_add_neg]
  rw [hfn, discreteQNLOp_add, discreteQNLOp_smul]; ring

/-- `discreteQNLOp` at any interior node `i ∈ interiorIdx N` depends only on values of `v` on
`totalIdx N r` (provided `1 ≤ r`, `r ≤ N`, and `2 * r ≤ N + 2`). -/
theorem discreteQNLOp_eq_of_eqOn {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) (h2r : 2 * r ≤ N + 2)
    (γ_δ : ℝ → ℝ) {v w : ℤ → ℝ} (hvw : EqOn v w (totalIdx N r : Set ℤ)) {i : ℤ}
    (hi : i ∈ interiorIdx N) :
    discreteQNLOp N r γ_δ v i = discreteQNLOp N r γ_δ w i := by
  have hi_tot := hvw (interiorIdx_subset_totalIdx N r hi)
  have hi_p1 := hvw (add_one_mem_totalIdx_of_interior hr hi)
  have hi_m1 := hvw (sub_one_mem_totalIdx_of_interior hr hi)
  rw [discreteQNLOp_def, discreteQNLOp_def]
  split_ifs with h1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hvw (add_mem_totalIdx_of_nonlocal hrN hi h1 hj), hi_tot,
      hvw (sub_mem_totalIdx_of_nonlocal hi hj)]
  · have hi_gt : (N : ℤ) < i := not_le.mp h1
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hvw (add_sub_one_mem_totalIdx_of_transitional h2r hi hi_gt hj), hi_tot,
          hvw (sub_add_one_mem_totalIdx_of_transitional hrN hi hi_gt hj)]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hvw (add_sub_one_mem_totalIdx_of_transitional h2r hi hi_gt hj),
          hvw (sub_add_one_mem_totalIdx_of_transitional hrN hi hi_gt hj)]
    · rw [hi_p1, hi_tot]
    · rw [hi_p1, hi_tot, hi_m1]
  · rw [hi_p1, hi_tot, hi_m1]

/-- Second-moment variant of the discrete QNL finite-difference operator, using second-moment
weights `weight2` and denominator `2 * ((j - 1) * Δx)^2` in the first transitional sum. -/
noncomputable def discreteQNLOpSec4 (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ≤ N then
    ∑ j ∈ Finset.Icc 1 r,
      (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j
  else if i ≤ N + r then
    ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
        (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j
    - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
        (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
    + (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
    + ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
        gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
        ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2)
  else
    (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2

/-- Definitional characterization of `discreteQNLOpSec4`. -/
theorem discreteQNLOpSec4_def (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) :
    discreteQNLOpSec4 N r γ_δ v i =
      if i ≤ N then
        ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
            weight2 N γ_δ j
      else if i ≤ N + r then
        ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
            (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j
        - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
          (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
        + (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
        + ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
            gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
            ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2)
      else
        (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2 :=
  rfl

@[simp, grind =]
theorem discreteQNLOpSec4_of_le (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ} (hi : i ≤ N) :
    discreteQNLOpSec4 N r γ_δ v i =
      ∑ j ∈ Finset.Icc 1 r,
        (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
          weight2 N γ_δ j := by
  simp [discreteQNLOpSec4_def, hi]

@[simp, grind =]
theorem discreteQNLOpSec4_of_gt_of_le (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ}
    (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    discreteQNLOpSec4 N r γ_δ v i =
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
          (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j
      - ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i + (j : ℤ) - 1) - v (i - (j : ℤ) + 1)) /
          (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j
      + (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
      + ((∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
          gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
          ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2) := by
  simp [discreteQNLOpSec4_def, not_le.mpr hi1, hi2]

@[simp, grind =]
theorem discreteQNLOpSec4_of_gt (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ}
    (hi : (N : ℤ) + r < i) :
    discreteQNLOpSec4 N r γ_δ v i = (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2 := by
  have hiN : ¬ i ≤ N := by omega
  simp [discreteQNLOpSec4_def, hiN, not_le.mpr hi]

/-- Additivity of `discreteQNLOpSec4` in the grid function. -/
theorem discreteQNLOpSec4_add (N r : ℕ) (γ_δ : ℝ → ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    discreteQNLOpSec4 N r γ_δ (v + w) i =
      discreteQNLOpSec4 N r γ_δ v i + discreteQNLOpSec4 N r γ_δ w i := by
  simp only [discreteQNLOpSec4_def, Pi.add_apply]
  split_ifs
  · exact sum_add_trans _ (fun j ↦ v (i + j)) (fun j ↦ w (i + j)) (fun _ ↦ v i) (fun _ ↦ w i)
      (fun j ↦ v (i - j)) (fun j ↦ w (i - j)) (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ)
  · rw [sum_add_trans _ (fun j ↦ v (i + j - 1)) (fun j ↦ w (i + j - 1)) (fun _ ↦ v i)
        (fun _ ↦ w i) (fun j ↦ v (i - j + 1)) (fun j ↦ w (i - j + 1))
        (fun j ↦ 2 * (((j : ℝ) - 1) * Δx N) ^ 2) (weight2 N γ_δ),
      sum_add_anti _ (fun j ↦ v (i + j - 1)) (fun j ↦ w (i + j - 1))
        (fun j ↦ v (i - j + 1)) (fun j ↦ w (i - j + 1))
        (fun j ↦ 2 * ((j : ℝ) - 1) * Δx N) (weight1 N γ_δ)]
    ring
  · ring

/-- Scalar homogeneity of `discreteQNLOpSec4` in the grid function. -/
theorem discreteQNLOpSec4_smul (N r : ℕ) (γ_δ : ℝ → ℝ) (c : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    discreteQNLOpSec4 N r γ_δ (c • v) i = c * discreteQNLOpSec4 N r γ_δ v i := by
  simp only [discreteQNLOpSec4_def, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · exact sum_smul_trans _ c (fun j ↦ v (i + j)) (fun _ ↦ v i) (fun j ↦ v (i - j))
      (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ)
  · rw [sum_smul_trans _ c (fun j ↦ v (i + j - 1)) (fun _ ↦ v i) (fun j ↦ v (i - j + 1))
        (fun j ↦ 2 * (((j : ℝ) - 1) * Δx N) ^ 2) (weight2 N γ_δ),
      sum_smul_anti _ c (fun j ↦ v (i + j - 1)) (fun j ↦ v (i - j + 1))
        (fun j ↦ 2 * ((j : ℝ) - 1) * Δx N) (weight1 N γ_δ)]
    ring
  · ring

@[simp]
theorem discreteQNLOpSec4_const (N r : ℕ) (γ_δ : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    discreteQNLOpSec4 N r γ_δ (fun _ ↦ c) i = 0 := by
  have h0 : c - 2 * c + c = 0 := by ring
  rw [discreteQNLOpSec4_def]; split_ifs <;> simp [h0]

/-- Invariance of `discreteQNLOpSec4` under shifting a grid function by a constant. -/
theorem discreteQNLOpSec4_add_const (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    discreteQNLOpSec4 N r γ_δ (fun k ↦ v k + c) i = discreteQNLOpSec4 N r γ_δ v i := by
  have hfn : (fun k ↦ v k + c) = v + (fun _ ↦ c) := rfl
  rw [hfn, discreteQNLOpSec4_add, discreteQNLOpSec4_const, add_zero]

/-- Linearity of `discreteQNLOpSec4` with respect to subtraction of grid functions. -/
theorem discreteQNLOpSec4_sub (N r : ℕ) (γ_δ : ℝ → ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    discreteQNLOpSec4 N r γ_δ (v - w) i =
      discreteQNLOpSec4 N r γ_δ v i - discreteQNLOpSec4 N r γ_δ w i := by
  have hfn : v - w = v + ((-1 : ℝ) • w) := by ext k; simp [sub_eq_add_neg]
  rw [hfn, discreteQNLOpSec4_add, discreteQNLOpSec4_smul]; ring

/-- `discreteQNLOpSec4` at any interior node `i ∈ interiorIdx N` depends only on values of `v`
on `totalIdx N r` (provided `1 ≤ r`, `r ≤ N`, and `2 * r ≤ N + 2`). -/
theorem discreteQNLOpSec4_eq_of_eqOn {N r : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N) (h2r : 2 * r ≤ N + 2)
    (γ_δ : ℝ → ℝ) {v w : ℤ → ℝ} (hvw : EqOn v w (totalIdx N r : Set ℤ)) {i : ℤ}
    (hi : i ∈ interiorIdx N) :
    discreteQNLOpSec4 N r γ_δ v i = discreteQNLOpSec4 N r γ_δ w i := by
  have hi_tot := hvw (interiorIdx_subset_totalIdx N r hi)
  have hi_p1 := hvw (add_one_mem_totalIdx_of_interior hr hi)
  have hi_m1 := hvw (sub_one_mem_totalIdx_of_interior hr hi)
  rw [discreteQNLOpSec4_def, discreteQNLOpSec4_def]
  split_ifs with h1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [hvw (add_mem_totalIdx_of_nonlocal hrN hi h1 hj), hi_tot,
      hvw (sub_mem_totalIdx_of_nonlocal hi hj)]
  · have hi_gt : (N : ℤ) < i := not_le.mp h1
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hvw (add_sub_one_mem_totalIdx_of_transitional h2r hi hi_gt hj), hi_tot,
          hvw (sub_add_one_mem_totalIdx_of_transitional hrN hi hi_gt hj)]
    · exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hvw (add_sub_one_mem_totalIdx_of_transitional h2r hi hi_gt hj),
          hvw (sub_add_one_mem_totalIdx_of_transitional hrN hi hi_gt hj)]
    · rw [hi_p1, hi_tot]
    · rw [hi_p1, hi_tot, hi_m1]
  · rw [hi_p1, hi_tot, hi_m1]

/-- At any transitional point `N < i ≤ N + r` where all discrete second differences
`v (i + j - 1) - 2 * v i + v (i - j + 1)` are nonpositive and the weight comparison
`((j - 1 : ℕ) : ℝ) * Δx N * weight1 ≤ weight2` holds, `discreteQNLOpSec4` is bounded above by
`discreteQNLOp`. -/
theorem discreteQNLOpSec4_transitional_le_discreteQNLOp {N r : ℕ} (hN : 1 ≤ N)
    {γ_δ : ℝ → ℝ} {v : ℤ → ℝ} {i : ℤ} (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r)
    (hdiff : ∀ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1) ≤ 0)
    (hwt : ∀ j ∈ Finset.Icc ((i - N).toNat + 1) r,
      ((j - 1 : ℕ) : ℝ) * Δx N * weight1 N γ_δ j ≤ weight2 N γ_δ j) :
    discreteQNLOpSec4 N r γ_δ v i ≤ discreteQNLOp N r γ_δ v i := by
  rw [discreteQNLOpSec4_of_gt_of_le N r γ_δ v hi1 hi2,
    discreteQNLOp_of_gt_of_le N r γ_δ v hi1 hi2]
  have hsum :
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
          (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j ≤
      ∑ j ∈ Finset.Icc ((i - N).toNat + 1) r,
        (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
          (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j := by
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hj_ge2 : 2 ≤ j := by simp only [Finset.mem_Icc] at hj; omega
    have hj1_pos : (0 : ℝ) < (j : ℝ) - 1 := by
      have : (2 : ℝ) ≤ j := by exact_mod_cast hj_ge2
      linarith
    have hd_pos : 0 < ((j : ℝ) - 1) * Δx N := mul_pos hj1_pos (Δx_pos hN)
    have hden_pos : 0 < 2 * (((j : ℝ) - 1) * Δx N) ^ 2 := by positivity
    have hcoeff_nonpos :
        (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
          (2 * (((j : ℝ) - 1) * Δx N) ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (hdiff j hj) hden_pos.le
    have hj_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hwt' : (((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j ≤ weight2 N γ_δ j := by
      simpa [hj_cast] using hwt j hj
    calc
      (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
          (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * weight2 N γ_δ j
        ≤ (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
            (2 * (((j : ℝ) - 1) * Δx N) ^ 2) * ((((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j) :=
          mul_le_mul_of_nonpos_left hwt' hcoeff_nonpos
      _ = (v (i + (j : ℤ) - 1) - 2 * v i + v (i - (j : ℤ) + 1)) /
            (2 * ((j : ℝ) - 1) * Δx N) * weight1 N γ_δ j := by
          field_simp [hd_pos.ne']
  linarith

/-- Alternative discrete QNL finite-difference operator `\tilde{L}^{qnl}_{δ,Δx}` using
symmetric nonlocal differences in the transitional zone (`i ≤ N` nonlocal, `N < i ≤ N + r`
transitional). -/
noncomputable def origDiscreteQNLOp (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i ≤ N then
    2 * ∑ j ∈ Finset.Icc 1 r,
      (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j
  else if i ≤ N + r then
    ∑ j ∈ Finset.Icc (i - N).toNat r,
      (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 * weight2 N γ_δ j
    - ∑ j ∈ Finset.Icc (i - N).toNat r,
      (v (i + (j : ℤ)) - v (i - (j : ℤ))) / ((j : ℝ) * Δx N) * weight1 N γ_δ j
    + 2 * (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
    + (2 * (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
        2 * gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
        ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2)
  else
    (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2

/-- Definitional characterization of `origDiscreteQNLOp`. -/
theorem origDiscreteQNLOp_def (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (i : ℤ) :
    origDiscreteQNLOp N r γ_δ v i =
      if i ≤ N then
        2 * ∑ j ∈ Finset.Icc 1 r,
          (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
            weight2 N γ_δ j
      else if i ≤ N + r then
        ∑ j ∈ Finset.Icc (i - N).toNat r,
          (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
            weight2 N γ_δ j
        - ∑ j ∈ Finset.Icc (i - N).toNat r,
          (v (i + (j : ℤ)) - v (i - (j : ℤ))) / ((j : ℝ) * Δx N) * weight1 N γ_δ j
        + 2 * (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
        + (2 * (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
            2 * gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
            ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2)
      else
        (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2 :=
  rfl

@[simp, grind =]
theorem origDiscreteQNLOp_of_le (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ} (hi : i ≤ N) :
    origDiscreteQNLOp N r γ_δ v i =
      2 * ∑ j ∈ Finset.Icc 1 r,
        (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
          weight2 N γ_δ j := by
  simp [origDiscreteQNLOp_def, hi]

@[simp, grind =]
theorem origDiscreteQNLOp_of_gt_of_le (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ}
    (hi1 : (N : ℤ) < i) (hi2 : i ≤ (N : ℤ) + r) :
    origDiscreteQNLOp N r γ_δ v i =
      ∑ j ∈ Finset.Icc (i - N).toNat r,
        (v (i + (j : ℤ)) - 2 * v i + v (i - (j : ℤ))) / ((j : ℝ) * Δx N) ^ 2 *
          weight2 N γ_δ j
      - ∑ j ∈ Finset.Icc (i - N).toNat r,
        (v (i + (j : ℤ)) - v (i - (j : ℤ))) / ((j : ℝ) * Δx N) * weight1 N γ_δ j
      + 2 * (∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) * ((v (i + 1) - v i) / Δx N)
      + (2 * (∫ s in (0 : ℝ)..(gridPt N i), s ^ 2 * γ_δ s) +
          2 * gridPt N i * ∫ s in (gridPt N i)..(horizon N r), s * γ_δ s) *
          ((v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2) := by
  simp [origDiscreteQNLOp_def, not_le.mpr hi1, hi2]

@[simp, grind =]
theorem origDiscreteQNLOp_of_gt (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) {i : ℤ}
    (hi : (N : ℤ) + r < i) :
    origDiscreteQNLOp N r γ_δ v i = (v (i + 1) - 2 * v i + v (i - 1)) / (Δx N) ^ 2 := by
  have hiN : ¬ i ≤ N := by omega
  simp [origDiscreteQNLOp_def, hiN, not_le.mpr hi]

@[simp]
theorem origDiscreteQNLOp_const (N r : ℕ) (γ_δ : ℝ → ℝ) (c : ℝ) (i : ℤ) :
    origDiscreteQNLOp N r γ_δ (fun _ ↦ c) i = 0 := by
  have h0 : c - 2 * c + c = 0 := by ring
  rw [origDiscreteQNLOp_def]; split_ifs <;> simp [h0]

/-- Additivity of `origDiscreteQNLOp` in the grid function. -/
theorem origDiscreteQNLOp_add (N r : ℕ) (γ_δ : ℝ → ℝ) (v w : ℤ → ℝ) (i : ℤ) :
    origDiscreteQNLOp N r γ_δ (v + w) i =
      origDiscreteQNLOp N r γ_δ v i + origDiscreteQNLOp N r γ_δ w i := by
  simp only [origDiscreteQNLOp_def, Pi.add_apply]
  split_ifs
  · rw [sum_add_trans _ (fun j ↦ v (i + j)) (fun j ↦ w (i + j)) (fun _ ↦ v i) (fun _ ↦ w i)
      (fun j ↦ v (i - j)) (fun j ↦ w (i - j)) (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ)]
    ring
  · rw [sum_add_trans _ (fun j ↦ v (i + j)) (fun j ↦ w (i + j)) (fun _ ↦ v i) (fun _ ↦ w i)
        (fun j ↦ v (i - j)) (fun j ↦ w (i - j)) (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ),
      sum_add_anti _ (fun j ↦ v (i + j)) (fun j ↦ w (i + j)) (fun j ↦ v (i - j))
        (fun j ↦ w (i - j)) (fun j ↦ (j : ℝ) * Δx N) (weight1 N γ_δ)]
    ring
  · ring

/-- Scalar homogeneity of `origDiscreteQNLOp` in the grid function. -/
theorem origDiscreteQNLOp_smul (N r : ℕ) (γ_δ : ℝ → ℝ) (c : ℝ) (v : ℤ → ℝ) (i : ℤ) :
    origDiscreteQNLOp N r γ_δ (c • v) i = c * origDiscreteQNLOp N r γ_δ v i := by
  simp only [origDiscreteQNLOp_def, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [sum_smul_trans _ c (fun j ↦ v (i + j)) (fun _ ↦ v i) (fun j ↦ v (i - j))
      (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ)]
    ring
  · rw [sum_smul_trans _ c (fun j ↦ v (i + j)) (fun _ ↦ v i) (fun j ↦ v (i - j))
        (fun j ↦ ((j : ℝ) * Δx N) ^ 2) (weight2 N γ_δ),
      sum_smul_anti _ c (fun j ↦ v (i + j)) (fun j ↦ v (i - j))
        (fun j ↦ (j : ℝ) * Δx N) (weight1 N γ_δ)]
    ring
  · ring

/-- Invariance of `origDiscreteQNLOp` under shifting a grid function by a constant. -/
theorem origDiscreteQNLOp_add_const (N r : ℕ) (γ_δ : ℝ → ℝ) (v : ℤ → ℝ) (c : ℝ) (i : ℤ) :
    origDiscreteQNLOp N r γ_δ (fun k ↦ v k + c) i = origDiscreteQNLOp N r γ_δ v i := by
  have hfn : (fun k ↦ v k + c) = v + (fun _ ↦ c) := rfl
  rw [hfn, origDiscreteQNLOp_add, origDiscreteQNLOp_const, add_zero]

/-- Full space-time discrete QNL evolution scheme using `discreteQNLOp`. -/
structure IsDiscreteQNLSolution (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ)
    (u : ℤ → ℕ → ℝ) (f : ℤ → ℕ → ℝ) (g : ℤ → ℝ) (q : ℤ → ℕ → ℝ) : Prop where
  /-- Explicit Euler time-stepping equation on interior nodes `i ∈ I_Ω` for `0 ≤ n < N_T`. -/
  step : ∀ i ∈ interiorIdx N, ∀ n < N_T,
    (u i (n + 1) - u i n) / Δt T N_T = discreteQNLOp N r γ_δ (fun k ↦ u k n) i + f i n
  /-- Initial condition at `n = 0` on the total computational stencil `I`. -/
  ic : ∀ i ∈ totalIdx N r, u i 0 = g i
  /-- Boundary condition on `I_B` for all time levels `n : ℕ`. -/
  bc : ∀ i ∈ bdryIdx N r, ∀ n, u i n = q i n

/-- Explicit time-step update equation `u_i^{n+1} = u_i^n + Δt * (L^{qnl}_{δ,Δx} u_i^n + f_i^n)`
for `IsDiscreteQNLSolution` when `0 < T` and `1 ≤ N_T`. -/
theorem IsDiscreteQNLSolution.step_eq {N r N_T : ℕ} {T : ℝ} {γ_δ : ℝ → ℝ}
    {u : ℤ → ℕ → ℝ} {f : ℤ → ℕ → ℝ} {g : ℤ → ℝ} {q : ℤ → ℕ → ℝ}
    (hu : IsDiscreteQNLSolution N r N_T T γ_δ u f g q) (hT : 0 < T) (hNT : 1 ≤ N_T)
    {i : ℤ} (hi : i ∈ interiorIdx N) {n : ℕ} (hn : n < N_T) :
    u i (n + 1) = u i n + Δt T N_T * (discreteQNLOp N r γ_δ (fun k ↦ u k n) i + f i n) := by
  have hdt : Δt T N_T ≠ 0 := Δt_ne_zero hT hNT
  have hstep := hu.step i hi n hn
  field_simp [hdt] at hstep
  linarith

/-- The identically zero grid function satisfies `IsDiscreteQNLSolution` for zero data. -/
theorem isDiscreteQNLSolution_zero (N r N_T : ℕ) (T : ℝ) (γ_δ : ℝ → ℝ) :
    IsDiscreteQNLSolution N r N_T T γ_δ (fun _ _ ↦ 0) (fun _ _ ↦ 0) (fun _ ↦ 0)
      (fun _ _ ↦ 0) where
  step _ _ _ _ := by simp
  ic _ _ := rfl
  bc _ _ _ := rfl

end DiscreteOperators

end Papers.arxiv_2105_00601
