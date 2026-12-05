module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sansit Patnaik, Sai Sidhardh, Fabio
   Semperlotti, "Displacement-Driven Approach to Nonlocal Elasticity", arXiv:2104.05818,
   https://arxiv.org/abs/2104.05818, DOI: https://doi.org/10.1016/j.euromechsol.2021.104434.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_05818.FrameInvariance

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Horizon Truncation, Local Recovery Limits, and Multiplier Symmetry

Boundary horizon truncation limits (`l_- → 0⁺`, `l_+ → 0⁺`), vanishing-horizon (`l_f → 0⁺`)
and exponential attenuation-length (`l₀ → 0⁺`) local recovery limits, and multiplier symmetry
characterization with a 3D counterexample for asymmetric decaying kernels.

## Main declarations

- Boundary & local limits: `tendsto_nonlocalPartDeriv_lMinus_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_lPlus_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_symmHorizon_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_expNonlocalKernel_lMinus_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_expNonlocalKernel_lPlus_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_expNonlocalKernel_symmHorizon_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_powerLawNonlocalKernel_lMinus_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_powerLawNonlocalKernel_lPlus_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_powerLawNonlocalKernel_symmHorizon_nhdsGT_zero`,
  `tendsto_nonlocalPartDeriv_expNonlocalKernel_l0_nhdsGT_zero`.
- Multiplier symmetry & counterexample: `frameInvMultiplier_eq_of_symm_eq_horizon`,
  `frameInvMultiplier_eq_iff_eq_horizon_of_symm_pos`,
  `exists_asymmetric_decaying_kernel_frameInvMultiplier_eq_ne_horizon`.

## Source correspondence

- `arXiv:2104.05818v1`, `Main.tex`, Section 3:
  - Eqs. (17)–(20) (`Main.tex:264–288`), `Main.tex:503`, `Main.tex:525`: boundary
    truncation (`l_- → 0⁺`, `l_+ → 0⁺`), horizon vanishing (`l_f → 0⁺`), and Dirac-delta
    (`l₀ → 0⁺`) local recovery limits.
  - `Main.tex:289–290`: multiplier symmetry characterization and 3D asymmetric counterexample.
    The remark at `Main.tex:289` states that `c_{-_j}^* = c_{+_j}^*` holds if and only if the
    nonlocal kernel is symmetric and `l_{-_j} = l_{+_j}`. Sufficiency holds
    (`frameInvMultiplier_eq_of_symm_eq_horizon`), and under a symmetric strictly positive integrable
    kernel `c_{-_j}^* = c_{+_j}^*` is equivalent to `l_{-_j} = l_{+_j}`
    (`frameInvMultiplier_eq_iff_eq_horizon_of_symm_pos`), whereas varying kernel asymmetry and
    horizon length simultaneously admits counterexamples with `l_- ≠ l_+` and
    `c_-^* = c_+^* = 1` (`exists_asymmetric_decaying_kernel_frameInvMultiplier_eq_ne_horizon`).
-/

public section

namespace Papers.arxiv_2104_05818

open Elasticity Filter Matrix MeasureTheory
open scoped Topology Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### Boundary Horizon Truncation and Local Recovery Limits -/

private lemma intervalIntegrable_of_integral_ne_zero {f : ℝ → ℝ} {a b : ℝ}
    (h : (∫ s in a..b, f s) ≠ 0) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]; by_contra hni; apply h
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, MeasureTheory.integral_undef hni,
    smul_zero]

private lemma abs_weighted_intervalIntegral_le {w g : ℝ → ℝ} {a b M : ℝ}
    (hab : a ≤ b) (hM : 0 ≤ M) (hw : ∀ s ∈ Set.Icc a b, 0 ≤ w s)
    (hwPos : 0 < ∫ s in a..b, w s) (hg : ∀ s ∈ Set.Icc a b, |g s| ≤ M) :
    |∫ s in a..b, w s * g s| ≤ (∫ s in a..b, w s) * M := by
  have hwInt := intervalIntegrable_of_integral_ne_zero hwPos.ne'
  by_cases hInt : IntervalIntegrable (fun s ↦ w s * g s) volume a b
  · exact (intervalIntegral.abs_integral_le_integral_abs hab).trans
      ((intervalIntegral.integral_mono_on hab hInt.abs (hwInt.mul_const M) fun s hs ↦ by
        rw [abs_mul, abs_of_nonneg (hw s hs)]
        exact mul_le_mul_of_nonneg_left (hg s hs) (hw s hs)).trans_eq
        (intervalIntegral.integral_mul_const M w))
  · rw [intervalIntegrable_iff] at hInt
    rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, MeasureTheory.integral_undef hInt,
      smul_zero, abs_zero]
    exact mul_nonneg hwPos.le hM

private lemma intervalIntegrable_expNonlocalKernel {d : ℕ} (l₀ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ expNonlocalKernel l₀ x (updateCoord x j s)) volume a b := by
  have hcont : Continuous (fun s : ℝ ↦ expNonlocalKernel l₀ x (updateCoord x j s)) := by
    simp only [expNonlocalKernel_updateCoord_right]
    exact Real.continuous_exp.comp (((continuous_const.sub continuous_id).abs.neg).div_const l₀)
  exact hcont.intervalIntegrable a b

private lemma integral_exp_abs_zero_to_L {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 ≤ L) :
    (∫ u in (0 : ℝ)..L, Real.exp (-|u| / l₀)) = l₀ * (1 - Real.exp (-L / l₀)) := by
  let F : ℝ → ℝ := fun u ↦ -l₀ * Real.exp (-u / l₀)
  have hderiv : ∀ u ∈ Set.uIcc 0 L, HasDerivAt F (Real.exp (-u / l₀)) u := fun u _ ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ -t / l₀) (-l₀⁻¹) u :=
      (((hasDerivAt_id' u).neg).div_const l₀).congr_deriv (by ring)
    exact (((Real.hasDerivAt_exp (-u / l₀)).comp u hd).const_mul (-l₀)).congr_deriv
      (by field_simp [hl₀.ne'])
  have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u / l₀)) :=
    Real.continuous_exp.comp (continuous_neg.div_const l₀)
  have hcongr : (∫ u in (0 : ℝ)..L, Real.exp (-|u| / l₀)) =
      ∫ u in (0 : ℝ)..L, Real.exp (-u / l₀) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hL] at hu; rw [abs_of_nonneg hu.1]
  rw [hcongr, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  simp only [F, neg_zero, zero_div, Real.exp_zero, mul_one]; ring

private lemma exp_int_left_pos {d : ℕ} {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j - L)..(x j), expNonlocalKernel l₀ x (updateCoord x j s) := by
  rw [integral_expNonlocalKernel_left hl₀ hL.le]
  exact mul_pos hl₀ (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (div_pos hL hl₀))))

private lemma exp_int_right_pos {d : ℕ} {l₀ L : ℝ} (hl₀ : 0 < l₀) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j)..(x j + L), expNonlocalKernel l₀ x (updateCoord x j s) := by
  rw [integral_expNonlocalKernel_right hl₀ hL.le]
  exact mul_pos hl₀ (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (by rw [neg_div]; exact neg_neg_of_pos (div_pos hL hl₀))))

private lemma intervalIntegrable_powerLawNonlocalKernel {d : ℕ} {α : ℝ} (hα : α < 1)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ powerLawNonlocalKernel α x (updateCoord x j s)) volume a b := by
  have h0 : ∀ c : ℝ, IntervalIntegrable (fun u : ℝ ↦ |u| ^ (-α)) volume 0 c := fun c ↦ by
    rcases le_total 0 c with hc | hc
    · have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 c :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hc] at hr ⊢
      exact hr.congr_fun (fun u hu ↦ by rw [abs_of_pos hu.1]) measurableSet_Ioc
    · rw [IntervalIntegrable.iff_comp_neg, neg_zero]
      have hr : IntervalIntegrable (fun u : ℝ ↦ u ^ (-α)) volume 0 (-c) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (neg_nonneg.mpr hc)] at hr ⊢
      exact hr.congr_fun (fun u hu ↦ by rw [abs_neg, abs_of_pos hu.1]) measurableSet_Ioc
  simp only [powerLawNonlocalKernel_updateCoord_right]
  have hsub := ((h0 (x j - a)).symm.trans (h0 (x j - b))).comp_sub_left (x j)
  rw [sub_sub_cancel, sub_sub_cancel] at hsub; exact hsub.div_const (Real.Gamma (1 - α))

private lemma pl_int_left_pos {d : ℕ} {α L : ℝ} (hα : α < 1) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j - L)..(x j), powerLawNonlocalKernel α x (updateCoord x j s) := by
  rw [integral_powerLawNonlocalKernel_left hα hL.le]
  exact div_pos (Real.rpow_pos_of_pos hL (1 - α)) (Real.Gamma_pos_of_pos (by linarith))

private lemma pl_int_right_pos {d : ℕ} {α L : ℝ} (hα : α < 1) (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    0 < ∫ s in (x j)..(x j + L), powerLawNonlocalKernel α x (updateCoord x j s) := by
  rw [integral_powerLawNonlocalKernel_right hα hL.le]
  exact div_pos (Real.rpow_pos_of_pos hL (1 - α)) (Real.Gamma_pos_of_pos (by linarith))

section BoundaryAndLocalLimits

variable {d : ℕ} {j : Fin d} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
  {x₀ : EuclideanSpace ℝ (Fin d)} {δ : ℝ}

private lemma half_weighted_sub_eq {w g : ℝ → ℝ} {a b v : ℝ}
    (hwPos : 0 < ∫ s in a..b, w s) (hgInt : IntervalIntegrable (fun s ↦ w s * g s) volume a b) :
    (2 * ∫ s in a..b, w s)⁻¹ * (∫ s in a..b, w s * g s) - (1 / 2 : ℝ) * v =
      (2 * ∫ s in a..b, w s)⁻¹ * ∫ s in a..b, w s * (g s - v) := by
  have hwInt := intervalIntegrable_of_integral_ne_zero hwPos.ne'
  have hfn : (fun s ↦ w s * (g s - v)) = fun s ↦ w s * g s - w s * v := funext fun _ ↦ by ring
  have hcMul : (2 * ∫ s in a..b, w s)⁻¹ * (∫ s in a..b, w s) = 1 / 2 := by field_simp [hwPos.ne']
  rw [hfn, intervalIntegral.integral_sub hgInt (hwInt.mul_const v),
    intervalIntegral.integral_mul_const, mul_sub, ← mul_assoc, hcMul]

private lemma half_weighted_dist_lt {w g : ℝ → ℝ} {a b v ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hw : ∀ s ∈ Set.Icc a b, 0 ≤ w s) (hwPos : 0 < ∫ s in a..b, w s)
    (hgInt : IntervalIntegrable (fun s ↦ w s * g s) volume a b)
    (hgClose : ∀ s ∈ Set.Icc a b, |g s - v| ≤ ε) :
    dist ((2 * ∫ s in a..b, w s)⁻¹ * ∫ s in a..b, w s * g s) ((1 / 2 : ℝ) * v) < ε := by
  have hcPos : 0 < (2 * ∫ s in a..b, w s)⁻¹ := by positivity
  have hcMul : (2 * ∫ s in a..b, w s)⁻¹ * (∫ s in a..b, w s) = 1 / 2 := by field_simp [hwPos.ne']
  rw [Real.dist_eq, half_weighted_sub_eq hwPos hgInt, abs_mul, abs_of_pos hcPos]
  have hle := mul_le_mul_of_nonneg_left
    (abs_weighted_intervalIntegral_le hab hε.le hw hwPos hgClose) hcPos.le
  rw [← mul_assoc, hcMul] at hle; linarith

private lemma tendsto_left_weighted_half_nhdsGT_zero
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hδ : 0 < δ)
    (hK : ∀ s ∈ Set.Icc (x₀ j - δ) (x₀ j), 0 ≤ K x₀ (updateCoord x₀ j s))
    (hKPos : ∀ l ∈ Set.Ioo 0 δ, 0 < ∫ s in (x₀ j - l)..(x₀ j), K x₀ (updateCoord x₀ j s))
    (hInt : ∀ l ∈ Set.Ioo 0 δ, IntervalIntegrable
      (fun s ↦ K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      volume (x₀ j - l) (x₀ j))
    (hCont : ContinuousWithinAt (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Iic (x₀ j)) (x₀ j)) :
    Tendsto (fun l : ℝ ↦ frameInvMultiplierMinus K (fun _ ↦ l) j x₀ *
        ∫ s in (x₀ j - l)..(x₀ j),
          K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * coordDeriv j φ x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  rcases Metric.continuousWithinAt_iff.mp hCont ε hε with ⟨η, hη, hClose⟩
  refine ⟨min δ η, lt_min hδ hη, fun l hl0 hldist ↦ ?_⟩
  rw [Set.mem_Ioi] at hl0; rw [Real.dist_eq, sub_zero, abs_of_pos hl0] at hldist
  have hlMem : l ∈ Set.Ioo 0 δ := ⟨hl0, hldist.trans_le (min_le_left δ η)⟩
  have hlη : l < η := hldist.trans_le (min_le_right δ η)
  rw [frameInvMultiplierMinus_def]
  refine half_weighted_dist_lt (by linarith) hε
    (fun s hs ↦ hK s ⟨(by linarith [hlMem.2] : x₀ j - δ ≤ x₀ j - l).trans hs.1, hs.2⟩)
    (hKPos l hlMem) (hInt l hlMem) fun s hs ↦ ?_
  have hd : dist s (x₀ j) < η := by
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]; linarith [hs.1]
  have hc := (hClose hs.2 hd).le; rwa [Real.dist_eq, updateCoord_self] at hc

private lemma tendsto_right_weighted_half_nhdsGT_zero
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hδ : 0 < δ)
    (hK : ∀ s ∈ Set.Icc (x₀ j) (x₀ j + δ), 0 ≤ K x₀ (updateCoord x₀ j s))
    (hKPos : ∀ l ∈ Set.Ioo 0 δ, 0 < ∫ s in (x₀ j)..(x₀ j + l), K x₀ (updateCoord x₀ j s))
    (hInt : ∀ l ∈ Set.Ioo 0 δ, IntervalIntegrable
      (fun s ↦ K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      volume (x₀ j) (x₀ j + l))
    (hCont : ContinuousWithinAt (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Ici (x₀ j)) (x₀ j)) :
    Tendsto (fun l : ℝ ↦ frameInvMultiplierPlus K (fun _ ↦ l) j x₀ *
        ∫ s in (x₀ j)..(x₀ j + l),
          K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * coordDeriv j φ x₀)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  rcases Metric.continuousWithinAt_iff.mp hCont ε hε with ⟨η, hη, hClose⟩
  refine ⟨min δ η, lt_min hδ hη, fun l hl0 hldist ↦ ?_⟩
  rw [Set.mem_Ioi] at hl0; rw [Real.dist_eq, sub_zero, abs_of_pos hl0] at hldist
  have hlMem : l ∈ Set.Ioo 0 δ := ⟨hl0, hldist.trans_le (min_le_left δ η)⟩
  have hlη : l < η := hldist.trans_le (min_le_right δ η)
  rw [frameInvMultiplierPlus_def]
  refine half_weighted_dist_lt (by linarith) hε
    (fun s hs ↦ hK s ⟨hs.1, hs.2.trans (by linarith [hlMem.2])⟩)
    (hKPos l hlMem) (hInt l hlMem) fun s hs ↦ ?_
  have hd : dist s (x₀ j) < η := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]; linarith [hs.2]
  have hc := (hClose hs.1 hd).le; rwa [Real.dist_eq, updateCoord_self] at hc

/-- Left-boundary horizon truncation limit (`l_- → 0⁺`): as `l → 0⁺` with fixed right horizon
`lPlus₀`, `nonlocalPartDeriv` converges to `(1 / 2) * coordDeriv j φ x₀` plus the remaining
right-sided nonlocal interaction. -/
theorem tendsto_nonlocalPartDeriv_lMinus_nhdsGT_zero
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (lPlus₀ : ℝ) (hδ : 0 < δ)
    (hK : ∀ s ∈ Set.Icc (x₀ j - δ) (x₀ j), 0 ≤ K x₀ (updateCoord x₀ j s))
    (hKPos : ∀ l ∈ Set.Ioo 0 δ, 0 < ∫ s in (x₀ j - l)..(x₀ j), K x₀ (updateCoord x₀ j s))
    (hInt : ∀ l ∈ Set.Ioo 0 δ, IntervalIntegrable
      (fun s ↦ K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      volume (x₀ j - l) (x₀ j))
    (hCont : ContinuousWithinAt (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Iic (x₀ j)) (x₀ j)) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv K (fun _ ↦ l) (fun _ ↦ lPlus₀)
        (frameInvMultiplierMinus K (fun _ ↦ l) j)
        (frameInvMultiplierPlus K (fun _ ↦ lPlus₀) j) j φ x₀) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * coordDeriv j φ x₀ + frameInvMultiplierPlus K (fun _ ↦ lPlus₀) j x₀ *
        ∫ s in (x₀ j)..(x₀ j + lPlus₀),
          K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))) := by
  simp only [nonlocalPartDeriv_def]
  exact (tendsto_left_weighted_half_nhdsGT_zero hδ hK hKPos hInt hCont).add tendsto_const_nhds

/-- Right-boundary horizon truncation limit (`l_+ → 0⁺`): as `l → 0⁺` with fixed left horizon
`lMinus₀`, `nonlocalPartDeriv` converges to the remaining left-sided nonlocal interaction plus
`(1 / 2) * coordDeriv j φ x₀`. -/
theorem tendsto_nonlocalPartDeriv_lPlus_nhdsGT_zero
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (lMinus₀ : ℝ) (hδ : 0 < δ)
    (hK : ∀ s ∈ Set.Icc (x₀ j) (x₀ j + δ), 0 ≤ K x₀ (updateCoord x₀ j s))
    (hKPos : ∀ l ∈ Set.Ioo 0 δ, 0 < ∫ s in (x₀ j)..(x₀ j + l), K x₀ (updateCoord x₀ j s))
    (hInt : ∀ l ∈ Set.Ioo 0 δ, IntervalIntegrable
      (fun s ↦ K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      volume (x₀ j) (x₀ j + l))
    (hCont : ContinuousWithinAt (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Ici (x₀ j)) (x₀ j)) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv K (fun _ ↦ lMinus₀) (fun _ ↦ l)
        (frameInvMultiplierMinus K (fun _ ↦ lMinus₀) j)
        (frameInvMultiplierPlus K (fun _ ↦ l) j) j φ x₀) (𝓝[>] 0)
      (𝓝 (frameInvMultiplierMinus K (fun _ ↦ lMinus₀) j x₀ *
        (∫ s in (x₀ j - lMinus₀)..(x₀ j),
          K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s)) +
        (1 / 2 : ℝ) * coordDeriv j φ x₀)) := by
  simp only [nonlocalPartDeriv_def]
  exact tendsto_const_nhds.add (tendsto_right_weighted_half_nhdsGT_zero hδ hK hKPos hInt hCont)

/-- Simultaneous two-sided vanishing-horizon limit (`l_f → 0⁺`): when `lMinus = lPlus = l → 0⁺`,
`nonlocalPartDeriv` recovers `coordDeriv j φ x₀`. -/
theorem tendsto_nonlocalPartDeriv_symmHorizon_nhdsGT_zero
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ} (hδ : 0 < δ)
    (hK : ∀ s ∈ Set.Icc (x₀ j - δ) (x₀ j + δ), 0 ≤ K x₀ (updateCoord x₀ j s))
    (hKPosMinus : ∀ l ∈ Set.Ioo 0 δ, 0 < ∫ s in (x₀ j - l)..(x₀ j), K x₀ (updateCoord x₀ j s))
    (hKPosPlus : ∀ l ∈ Set.Ioo 0 δ, 0 < ∫ s in (x₀ j)..(x₀ j + l), K x₀ (updateCoord x₀ j s))
    (hIntMinus : ∀ l ∈ Set.Ioo 0 δ, IntervalIntegrable
      (fun s ↦ K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      volume (x₀ j - l) (x₀ j))
    (hIntPlus : ∀ l ∈ Set.Ioo 0 δ, IntervalIntegrable
      (fun s ↦ K x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      volume (x₀ j) (x₀ j + l))
    (hCont : ContinuousAt (fun s ↦ coordDeriv j φ (updateCoord x₀ j s)) (x₀ j)) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv K (fun _ ↦ l) (fun _ ↦ l)
        (frameInvMultiplierMinus K (fun _ ↦ l) j)
        (frameInvMultiplierPlus K (fun _ ↦ l) j) j φ x₀) (𝓝[>] 0) (𝓝 (coordDeriv j φ x₀)) := by
  simp only [nonlocalPartDeriv_def]
  have hsum := (tendsto_left_weighted_half_nhdsGT_zero hδ
    (fun s hs ↦ hK s ⟨hs.1, hs.2.trans (by linarith)⟩) hKPosMinus hIntMinus
    hCont.continuousWithinAt).add
    (tendsto_right_weighted_half_nhdsGT_zero hδ
      (fun s hs ↦ hK s ⟨(by linarith : x₀ j - δ ≤ x₀ j).trans hs.1, hs.2⟩) hKPosPlus hIntPlus
      hCont.continuousWithinAt)
  simpa only [← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] using hsum

private lemma mul_cont_left {w g : ℝ → ℝ} {a δ l : ℝ} (hl : l ∈ Set.Ioo 0 δ)
    (hw : IntervalIntegrable w volume (a - l) a) (hg : ContinuousOn g (Set.Icc (a - δ) a)) :
    IntervalIntegrable (fun s ↦ w s * g s) volume (a - l) a :=
  hw.mul_continuousOn (hg.mono (by
    rw [Set.uIcc_of_le (by linarith [hl.1])]; exact Set.Icc_subset_Icc_left (by linarith [hl.2])))

private lemma mul_cont_right {w g : ℝ → ℝ} {a δ l : ℝ} (hl : l ∈ Set.Ioo 0 δ)
    (hw : IntervalIntegrable w volume a (a + l)) (hg : ContinuousOn g (Set.Icc a (a + δ))) :
    IntervalIntegrable (fun s ↦ w s * g s) volume a (a + l) :=
  hw.mul_continuousOn (hg.mono (by
    rw [Set.uIcc_of_le (by linarith [hl.1])]; exact Set.Icc_subset_Icc_right (by linarith [hl.2])))

private lemma powerLaw_nonneg {α : ℝ} (hα : α < 1) (s : ℝ) :
    0 ≤ powerLawNonlocalKernel α x₀ (updateCoord x₀ j s) := by
  rw [powerLawNonlocalKernel_updateCoord_right]
  exact div_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.Gamma_pos_of_pos (by linarith)).le

/-- Left-boundary truncation limit (`l_- → 0⁺`) for `expNonlocalKernel l₀` (`0 < l₀`). -/
theorem tendsto_nonlocalPartDeriv_expNonlocalKernel_lMinus_nhdsGT_zero
    {l₀ : ℝ} (hl₀ : 0 < l₀) (lPlus₀ : ℝ) (hδ : 0 < δ)
    (hCont : ContinuousOn (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Icc (x₀ j - δ) (x₀ j))) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv (expNonlocalKernel l₀) (fun _ ↦ l) (fun _ ↦ lPlus₀)
        (frameInvMultiplierMinus (expNonlocalKernel l₀) (fun _ ↦ l) j)
        (frameInvMultiplierPlus (expNonlocalKernel l₀) (fun _ ↦ lPlus₀) j) j φ x₀) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * coordDeriv j φ x₀ +
        frameInvMultiplierPlus (expNonlocalKernel l₀) (fun _ ↦ lPlus₀) j x₀ *
          ∫ s in (x₀ j)..(x₀ j + lPlus₀),
            expNonlocalKernel l₀ x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))) :=
  tendsto_nonlocalPartDeriv_lMinus_nhdsGT_zero lPlus₀ hδ
    (fun s _ ↦ (expNonlocalKernel_pos l₀ x₀ (updateCoord x₀ j s)).le)
    (fun _ hl ↦ exp_int_left_pos hl₀ hl.1 x₀ j)
    (fun _ hl ↦ mul_cont_left hl (intervalIntegrable_expNonlocalKernel l₀ x₀ j _ _) hCont)
    ((hCont (x₀ j) ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith)))

/-- Right-boundary truncation limit (`l_+ → 0⁺`) for `expNonlocalKernel l₀` (`0 < l₀`). -/
theorem tendsto_nonlocalPartDeriv_expNonlocalKernel_lPlus_nhdsGT_zero
    {l₀ : ℝ} (hl₀ : 0 < l₀) (lMinus₀ : ℝ) (hδ : 0 < δ)
    (hCont : ContinuousOn (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Icc (x₀ j) (x₀ j + δ))) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv (expNonlocalKernel l₀) (fun _ ↦ lMinus₀) (fun _ ↦ l)
        (frameInvMultiplierMinus (expNonlocalKernel l₀) (fun _ ↦ lMinus₀) j)
        (frameInvMultiplierPlus (expNonlocalKernel l₀) (fun _ ↦ l) j) j φ x₀) (𝓝[>] 0)
      (𝓝 (frameInvMultiplierMinus (expNonlocalKernel l₀) (fun _ ↦ lMinus₀) j x₀ *
          (∫ s in (x₀ j - lMinus₀)..(x₀ j),
            expNonlocalKernel l₀ x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s)) +
        (1 / 2 : ℝ) * coordDeriv j φ x₀)) :=
  tendsto_nonlocalPartDeriv_lPlus_nhdsGT_zero lMinus₀ hδ
    (fun s _ ↦ (expNonlocalKernel_pos l₀ x₀ (updateCoord x₀ j s)).le)
    (fun _ hl ↦ exp_int_right_pos hl₀ hl.1 x₀ j)
    (fun _ hl ↦ mul_cont_right hl (intervalIntegrable_expNonlocalKernel l₀ x₀ j _ _) hCont)
    ((hCont (x₀ j) ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith)))

/-- Simultaneous vanishing-horizon limit (`l_f → 0⁺`) for `expNonlocalKernel l₀` (`0 < l₀`). -/
theorem tendsto_nonlocalPartDeriv_expNonlocalKernel_symmHorizon_nhdsGT_zero
    {l₀ : ℝ} (hl₀ : 0 < l₀) (hδ : 0 < δ)
    (hCont : ContinuousOn (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Icc (x₀ j - δ) (x₀ j + δ))) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv (expNonlocalKernel l₀) (fun _ ↦ l) (fun _ ↦ l)
        (frameInvMultiplierMinus (expNonlocalKernel l₀) (fun _ ↦ l) j)
        (frameInvMultiplierPlus (expNonlocalKernel l₀) (fun _ ↦ l) j) j φ x₀)
      (𝓝[>] 0) (𝓝 (coordDeriv j φ x₀)) :=
  tendsto_nonlocalPartDeriv_symmHorizon_nhdsGT_zero hδ
    (fun s _ ↦ (expNonlocalKernel_pos l₀ x₀ (updateCoord x₀ j s)).le)
    (fun _ hl ↦ exp_int_left_pos hl₀ hl.1 x₀ j) (fun _ hl ↦ exp_int_right_pos hl₀ hl.1 x₀ j)
    (fun _ hl ↦ mul_cont_left hl (intervalIntegrable_expNonlocalKernel l₀ x₀ j _ _)
      (hCont.mono (Set.Icc_subset_Icc_right (by linarith))))
    (fun _ hl ↦ mul_cont_right hl (intervalIntegrable_expNonlocalKernel l₀ x₀ j _ _)
      (hCont.mono (Set.Icc_subset_Icc_left (by linarith))))
    (hCont.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))

/-- Left-boundary truncation limit (`l_- → 0⁺`) for `powerLawNonlocalKernel α` (`α < 1`). -/
theorem tendsto_nonlocalPartDeriv_powerLawNonlocalKernel_lMinus_nhdsGT_zero
    {α : ℝ} (hα : α < 1) (lPlus₀ : ℝ) (hδ : 0 < δ)
    (hCont : ContinuousOn (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Icc (x₀ j - δ) (x₀ j))) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv (powerLawNonlocalKernel α) (fun _ ↦ l) (fun _ ↦ lPlus₀)
        (frameInvMultiplierMinus (powerLawNonlocalKernel α) (fun _ ↦ l) j)
        (frameInvMultiplierPlus (powerLawNonlocalKernel α) (fun _ ↦ lPlus₀) j) j φ x₀) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * coordDeriv j φ x₀ +
        frameInvMultiplierPlus (powerLawNonlocalKernel α) (fun _ ↦ lPlus₀) j x₀ *
          ∫ s in (x₀ j)..(x₀ j + lPlus₀), powerLawNonlocalKernel α x₀ (updateCoord x₀ j s) *
            coordDeriv j φ (updateCoord x₀ j s))) :=
  tendsto_nonlocalPartDeriv_lMinus_nhdsGT_zero lPlus₀ hδ (fun s _ ↦ powerLaw_nonneg hα s)
    (fun _ hl ↦ pl_int_left_pos hα hl.1 x₀ j)
    (fun _ hl ↦ mul_cont_left hl (intervalIntegrable_powerLawNonlocalKernel hα x₀ j _ _) hCont)
    ((hCont (x₀ j) ⟨by linarith, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by linarith)))

/-- Right-boundary truncation limit (`l_+ → 0⁺`) for `powerLawNonlocalKernel α` (`α < 1`). -/
theorem tendsto_nonlocalPartDeriv_powerLawNonlocalKernel_lPlus_nhdsGT_zero
    {α : ℝ} (hα : α < 1) (lMinus₀ : ℝ) (hδ : 0 < δ)
    (hCont : ContinuousOn (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Icc (x₀ j) (x₀ j + δ))) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv (powerLawNonlocalKernel α) (fun _ ↦ lMinus₀) (fun _ ↦ l)
        (frameInvMultiplierMinus (powerLawNonlocalKernel α) (fun _ ↦ lMinus₀) j)
        (frameInvMultiplierPlus (powerLawNonlocalKernel α) (fun _ ↦ l) j) j φ x₀) (𝓝[>] 0)
      (𝓝 (frameInvMultiplierMinus (powerLawNonlocalKernel α) (fun _ ↦ lMinus₀) j x₀ *
          (∫ s in (x₀ j - lMinus₀)..(x₀ j), powerLawNonlocalKernel α x₀ (updateCoord x₀ j s) *
            coordDeriv j φ (updateCoord x₀ j s)) + (1 / 2 : ℝ) * coordDeriv j φ x₀)) :=
  tendsto_nonlocalPartDeriv_lPlus_nhdsGT_zero lMinus₀ hδ (fun s _ ↦ powerLaw_nonneg hα s)
    (fun _ hl ↦ pl_int_right_pos hα hl.1 x₀ j)
    (fun _ hl ↦ mul_cont_right hl (intervalIntegrable_powerLawNonlocalKernel hα x₀ j _ _) hCont)
    ((hCont (x₀ j) ⟨le_rfl, by linarith⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith)))

/-- Simultaneous vanishing-horizon limit (`l_f → 0⁺`) for `powerLawNonlocalKernel α` (`α < 1`). -/
theorem tendsto_nonlocalPartDeriv_powerLawNonlocalKernel_symmHorizon_nhdsGT_zero
    {α : ℝ} (hα : α < 1) (hδ : 0 < δ)
    (hCont : ContinuousOn (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Icc (x₀ j - δ) (x₀ j + δ))) :
    Tendsto (fun l : ℝ ↦ nonlocalPartDeriv (powerLawNonlocalKernel α) (fun _ ↦ l) (fun _ ↦ l)
        (frameInvMultiplierMinus (powerLawNonlocalKernel α) (fun _ ↦ l) j)
        (frameInvMultiplierPlus (powerLawNonlocalKernel α) (fun _ ↦ l) j) j φ x₀)
      (𝓝[>] 0) (𝓝 (coordDeriv j φ x₀)) :=
  tendsto_nonlocalPartDeriv_symmHorizon_nhdsGT_zero hδ (fun s _ ↦ powerLaw_nonneg hα s)
    (fun _ hl ↦ pl_int_left_pos hα hl.1 x₀ j) (fun _ hl ↦ pl_int_right_pos hα hl.1 x₀ j)
    (fun _ hl ↦ mul_cont_left hl (intervalIntegrable_powerLawNonlocalKernel hα x₀ j _ _)
      (hCont.mono (Set.Icc_subset_Icc_right (by linarith))))
    (fun _ hl ↦ mul_cont_right hl (intervalIntegrable_powerLawNonlocalKernel hα x₀ j _ _)
      (hCont.mono (Set.Icc_subset_Icc_left (by linarith))))
    (hCont.continuousAt (Icc_mem_nhds (by linarith) (by linarith)))

private lemma tendsto_exp_half_weighted_l0_nhdsGT_zero {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ContinuousOn f (Set.Icc 0 L)) :
    Tendsto (fun l₀ : ℝ ↦ (2 * ∫ u in (0 : ℝ)..L, Real.exp (-|u| / l₀))⁻¹ *
        ∫ u in (0 : ℝ)..L, Real.exp (-|u| / l₀) * f u) (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * f 0)) := by
  have hfSub : ContinuousOn (fun u ↦ f u - f 0) (Set.Icc 0 L) := hf.sub continuousOn_const
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hfSub
  set M := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ u ∈ Set.Icc 0 L, |f u - f 0| ≤ M := fun u hu ↦ by
    simpa only [Real.norm_eq_abs] using (hM₀ u hu).trans (le_max_left M₀ 0)
  rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  rcases Metric.continuousWithinAt_iff.mp (hf 0 ⟨le_rfl, hL.le⟩) (ε / 2) (half_pos hε) with
    ⟨η₀, hη₀, hClose⟩
  set η := min (η₀ / 2) (L / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₀) (half_pos hL)
  have hη_lt_η₀ : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀)
  refine ⟨min L (η ^ 2 * ε / (8 * (M * L + 1))),
    lt_min hL (div_pos (mul_pos (pow_pos hη_pos 2) hε) (by positivity)), fun l₀ hl₀ hldist ↦ ?_⟩
  rw [Set.mem_Ioi] at hl₀; rw [Real.dist_eq, sub_zero, abs_of_pos hl₀] at hldist
  have hl₀_le_L : l₀ ≤ L := hldist.le.trans (min_le_left _ _)
  have hl₀_small : l₀ < η ^ 2 * ε / (8 * (M * L + 1)) := hldist.trans_le (min_le_right _ _)
  let w : ℝ → ℝ := fun u ↦ Real.exp (-|u| / l₀)
  have hw_int : IntervalIntegrable w volume 0 L :=
    (Real.continuous_exp.comp ((continuous_abs.neg).div_const l₀)).intervalIntegrable 0 L
  have hw_intL := integral_exp_abs_zero_to_L (l₀ := l₀) (L := L) hl₀ hL.le
  have h1 : (2 : ℝ) ≤ Real.exp (L / l₀) := by
    linarith [Real.add_one_le_exp (L / l₀), (one_le_div hl₀).mpr hl₀_le_L]
  have hexpL : Real.exp (-L / l₀) ≤ 1 / 2 := by
    rw [neg_div, Real.exp_neg]; exact (inv_anti₀ two_pos h1).trans_eq (one_div 2).symm
  have hw_ge : l₀ ≤ 2 * ∫ u in (0 : ℝ)..L, w u := by rw [hw_intL]; nlinarith
  have hw_posL : 0 < ∫ u in (0 : ℝ)..L, w u := by linarith
  have hcPos : 0 < (2 * ∫ u in (0 : ℝ)..L, w u)⁻¹ := by positivity
  have hcMul : (2 * ∫ u in (0 : ℝ)..L, w u)⁻¹ * (∫ u in (0 : ℝ)..L, w u) = 1 / 2 := by
    field_simp [hw_posL.ne']
  have hIntSub : IntervalIntegrable (fun u ↦ w u * (f u - f 0)) volume 0 L :=
    hw_int.mul_continuousOn (by rw [Set.uIcc_of_le hL.le]; exact hfSub)
  have hpt : ∀ u ∈ Set.Icc 0 L, |w u * (f u - f 0)| ≤
      (ε / 2) * w u + M * Real.exp (-η / l₀) := fun u hu ↦ by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    by_cases huη : u ≤ η
    · have hd : dist u 0 < η₀ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hu.1]; exact huη.trans_lt hη_lt_η₀
      have hc : |f u - f 0| ≤ ε / 2 := (Real.dist_eq (f u) (f 0) ▸ hClose hu hd).le
      nlinarith [Real.exp_pos (-|u| / l₀), Real.exp_pos (-η / l₀)]
    · have hexp_le : w u ≤ Real.exp (-η / l₀) := by
        dsimp only [w]; rw [abs_of_nonneg hu.1]
        exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) hl₀.le)
      nlinarith [hM_bd u hu, Real.exp_pos (-|u| / l₀)]
  have hIntBd : |∫ u in (0 : ℝ)..L, w u * (f u - f 0)| ≤
      (ε / 2) * (∫ u in (0 : ℝ)..L, w u) + L * (M * Real.exp (-η / l₀)) := by
    have hm := (intervalIntegral.abs_integral_le_integral_abs hL.le).trans
      (intervalIntegral.integral_mono_on hL.le hIntSub.abs
        ((hw_int.const_mul (ε / 2)).add intervalIntegrable_const) hpt)
    rwa [intervalIntegral.integral_add (hw_int.const_mul _) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul] at hm
  have hexp_quad : Real.exp (-η / l₀) < 4 * l₀ ^ 2 / η ^ 2 := by
    have ht : 0 < η / (2 * l₀) := div_pos hη_pos (by positivity)
    have hsq : (η / (2 * l₀)) ^ 2 < Real.exp (η / l₀) := by
      have hle : η / (2 * l₀) < Real.exp (η / (2 * l₀)) :=
        by linarith [Real.add_one_le_exp (η / (2 * l₀))]
      calc (η / (2 * l₀)) ^ 2 < (Real.exp (η / (2 * l₀))) ^ 2 :=
            pow_lt_pow_left₀ hle ht.le two_ne_zero
        _ = Real.exp (η / l₀) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
    rw [neg_div, Real.exp_neg]
    exact (inv_strictAnti₀ (pow_pos ht 2) hsq).trans_eq (by field_simp [hη_pos.ne', hl₀.ne']; ring)
  have hTailLt : (2 * ∫ u in (0 : ℝ)..L, w u)⁻¹ * (L * (M * Real.exp (-η / l₀))) < ε / 2 := by
    have hML1 : M * L + 1 ≠ 0 := by positivity
    calc (2 * ∫ u in (0 : ℝ)..L, w u)⁻¹ * (L * (M * Real.exp (-η / l₀)))
        ≤ l₀⁻¹ * (L * (M * Real.exp (-η / l₀))) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hl₀ hw_ge) (by positivity)
      _ ≤ l₀⁻¹ * ((M * L + 1) * Real.exp (-η / l₀)) :=
          mul_le_mul_of_nonneg_left (by nlinarith [Real.exp_pos (-η / l₀)]) (inv_nonneg.mpr hl₀.le)
      _ < l₀⁻¹ * ((M * L + 1) * (4 * l₀ ^ 2 / η ^ 2)) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hexp_quad (by positivity))
            (inv_pos.mpr hl₀)
      _ = (4 * (M * L + 1) / η ^ 2) * l₀ := by field_simp [hl₀.ne', hη_pos.ne']
      _ < (4 * (M * L + 1) / η ^ 2) * (η ^ 2 * ε / (8 * (M * L + 1))) :=
          mul_lt_mul_of_pos_left hl₀_small (by positivity)
      _ = ε / 2 := by field_simp [hη_pos.ne', hML1]; ring
  rw [Real.dist_eq, half_weighted_sub_eq (v := f 0) hw_posL
    (hw_int.mul_continuousOn (by rw [Set.uIcc_of_le hL.le]; exact hf)),
    abs_mul, abs_of_pos hcPos]
  have hle := mul_le_mul_of_nonneg_left hIntBd hcPos.le
  have hlin : (2 * ∫ u in (0 : ℝ)..L, w u)⁻¹ *
      ((ε / 2) * (∫ u in (0 : ℝ)..L, w u) + L * (M * Real.exp (-η / l₀))) =
      (ε / 2) * ((2 * ∫ u in (0 : ℝ)..L, w u)⁻¹ * ∫ u in (0 : ℝ)..L, w u) +
        (2 * ∫ u in (0 : ℝ)..L, w u)⁻¹ * (L * (M * Real.exp (-η / l₀))) := by ring
  rw [hlin, hcMul] at hle; linarith

/-- Dirac-delta attenuation-length local limit (`l₀ → 0⁺`) for `expNonlocalKernel l₀`. -/
theorem tendsto_nonlocalPartDeriv_expNonlocalKernel_l0_nhdsGT_zero
    {lMinus lPlus : EuclideanSpace ℝ (Fin d) → ℝ}
    (hlMinus : 0 < lMinus x₀) (hlPlus : 0 < lPlus x₀)
    (hCont : ContinuousOn (fun s ↦ coordDeriv j φ (updateCoord x₀ j s))
      (Set.Icc (x₀ j - lMinus x₀) (x₀ j + lPlus x₀))) :
    Tendsto (fun l₀ : ℝ ↦ nonlocalPartDeriv (expNonlocalKernel l₀) lMinus lPlus
        (frameInvMultiplierMinus (expNonlocalKernel l₀) lMinus j)
        (frameInvMultiplierPlus (expNonlocalKernel l₀) lPlus j) j φ x₀)
      (𝓝[>] 0) (𝓝 (coordDeriv j φ x₀)) := by
  let fL : ℝ → ℝ := fun u ↦ coordDeriv j φ (updateCoord x₀ j (x₀ j - u))
  let fR : ℝ → ℝ := fun u ↦ coordDeriv j φ (updateCoord x₀ j (x₀ j + u))
  have hfL : ContinuousOn fL (Set.Icc 0 (lMinus x₀)) :=
    hCont.comp (continuous_const.sub continuous_id).continuousOn fun u hu ↦
      ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hfR : ContinuousOn fR (Set.Icc 0 (lPlus x₀)) :=
    hCont.comp (continuous_const.add continuous_id).continuousOn fun u hu ↦
      ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hLeft : Tendsto
      (fun l₀ : ℝ ↦ frameInvMultiplierMinus (expNonlocalKernel l₀) lMinus j x₀ *
        ∫ s in (x₀ j - lMinus x₀)..(x₀ j),
          expNonlocalKernel l₀ x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * fL 0)) :=
    (tendsto_exp_half_weighted_l0_nhdsGT_zero hlMinus hfL).congr fun l₀ ↦ by
      have h1 := intervalIntegral.integral_comp_sub_left (fun u ↦ Real.exp (-|u| / l₀)) (x₀ j)
        (a := x₀ j - lMinus x₀) (b := x₀ j)
      have h2 := intervalIntegral.integral_comp_sub_left
        (fun u ↦ Real.exp (-|u| / l₀) * fL u) (x₀ j) (a := x₀ j - lMinus x₀) (b := x₀ j)
      simp only [fL, sub_self, sub_sub_cancel] at h1 h2
      rw [frameInvMultiplierMinus_def, ← h1, ← h2]; simp only [expNonlocalKernel_updateCoord_right]
  have hRight : Tendsto
      (fun l₀ : ℝ ↦ frameInvMultiplierPlus (expNonlocalKernel l₀) lPlus j x₀ *
        ∫ s in (x₀ j)..(x₀ j + lPlus x₀),
          expNonlocalKernel l₀ x₀ (updateCoord x₀ j s) * coordDeriv j φ (updateCoord x₀ j s))
      (𝓝[>] 0) (𝓝 ((1 / 2 : ℝ) * fR 0)) :=
    (tendsto_exp_half_weighted_l0_nhdsGT_zero hlPlus hfR).congr fun l₀ ↦ by
      have h1 := intervalIntegral.integral_comp_sub_right (fun u ↦ Real.exp (-|u| / l₀)) (x₀ j)
        (a := x₀ j) (b := x₀ j + lPlus x₀)
      have h2 := intervalIntegral.integral_comp_sub_right
        (fun u ↦ Real.exp (-|u| / l₀) * fR u) (x₀ j) (a := x₀ j) (b := x₀ j + lPlus x₀)
      simp only [fR, sub_self, add_sub_cancel_left, add_sub_cancel] at h2
      simp only [sub_self, add_sub_cancel_left] at h1
      rw [frameInvMultiplierPlus_def, ← h1, ← h2]
      simp only [expNonlocalKernel_updateCoord_right, abs_sub_comm (x₀ j)]
  have hf0L : fL 0 = coordDeriv j φ x₀ := by simp only [fL, sub_zero, updateCoord_self]
  have hf0R : fR 0 = coordDeriv j φ x₀ := by simp only [fR, add_zero, updateCoord_self]
  rw [hf0L] at hLeft; rw [hf0R] at hRight; simp only [nonlocalPartDeriv_def]
  simpa only [← add_mul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_mul] using
    hLeft.add hRight

end BoundaryAndLocalLimits

/-! ### Multiplier Symmetry Characterization and Asymmetric-Kernel Counterexample -/

section MultiplierSymmetryAndCounterexample

variable {d : ℕ}

/-- Sufficiency of kernel symmetry and equal horizons for multiplier equality: if `K` is symmetric
along coordinate `j` on `[0, L]` (`0 ≤ L`) and `lMinus x = L = lPlus x`, then
`frameInvMultiplierMinus K lMinus j x = frameInvMultiplierPlus K lPlus j x`. -/
theorem frameInvMultiplier_eq_of_symm_eq_horizon
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d}
    {x : EuclideanSpace ℝ (Fin d)} {L : ℝ} (hL : 0 ≤ L)
    (hSymm : ∀ u ∈ Set.Icc 0 L,
      K x (updateCoord x j (x j - u)) = K x (updateCoord x j (x j + u)))
    (hlMinus : lMinus x = L) (hlPlus : lPlus x = L) :
    frameInvMultiplierMinus K lMinus j x = frameInvMultiplierPlus K lPlus j x := by
  rw [frameInvMultiplierMinus_def, frameInvMultiplierPlus_def, hlMinus, hlPlus]
  have h1 : (∫ s in (x j - L)..(x j), K x (updateCoord x j s)) =
      ∫ u in (0 : ℝ)..L, K x (updateCoord x j (x j - u)) := by
    simpa only [sub_sub_cancel, sub_self] using intervalIntegral.integral_comp_sub_left
      (fun u ↦ K x (updateCoord x j (x j - u))) (x j) (a := x j - L) (b := x j)
  have h2 : (∫ s in (x j)..(x j + L), K x (updateCoord x j s)) =
      ∫ u in (0 : ℝ)..L, K x (updateCoord x j (x j + u)) := by
    simpa only [add_sub_cancel, sub_self, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_right
        (fun u ↦ K x (updateCoord x j (x j + u))) (x j) (a := x j) (b := x j + L)
  have hIntEq : (∫ u in (0 : ℝ)..L, K x (updateCoord x j (x j - u))) =
      ∫ u in (0 : ℝ)..L, K x (updateCoord x j (x j + u)) :=
    intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hL] at hu; exact hSymm u hu
  rw [h1, h2, hIntEq]

/-- Sharp symmetric converse: when `K` is symmetric along direction `j`, strictly positive away
from `x j`, and interval-integrable on both positive horizon segments `0 < lMinus x`,
`0 < lPlus x`, `frameInvMultiplierMinus = frameInvMultiplierPlus` iff `lMinus x = lPlus x`. -/
theorem frameInvMultiplier_eq_iff_eq_horizon_of_symm_pos
    {K : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {lMinus lPlus : EuclideanSpace ℝ (Fin d) → ℝ} {j : Fin d} {x : EuclideanSpace ℝ (Fin d)}
    (hlMinus : 0 < lMinus x) (hlPlus : 0 < lPlus x)
    (hSymm : ∀ u : ℝ, 0 ≤ u →
      K x (updateCoord x j (x j - u)) = K x (updateCoord x j (x j + u)))
    (hPos : ∀ s : ℝ, s ≠ x j → 0 < K x (updateCoord x j s))
    (hIntMinus : IntervalIntegrable (fun s ↦ K x (updateCoord x j s))
      volume (x j - lMinus x) (x j))
    (hIntPlus : IntervalIntegrable (fun s ↦ K x (updateCoord x j s))
      volume (x j) (x j + lPlus x)) :
    frameInvMultiplierMinus K lMinus j x = frameInvMultiplierPlus K lPlus j x ↔
      lMinus x = lPlus x := by
  refine ⟨fun hEq ↦ ?_, fun hEq ↦
    frameInvMultiplier_eq_of_symm_eq_horizon hlPlus.le (fun u hu ↦ hSymm u hu.1) hEq rfl⟩
  let f : ℝ → ℝ := fun u ↦ K x (updateCoord x j (x j + u))
  have hf_pos : ∀ u : ℝ, 0 < u → 0 < f u := fun u hu ↦ hPos (x j + u) (by linarith)
  have hIM : (∫ s in (x j - lMinus x)..(x j), K x (updateCoord x j s)) =
      ∫ u in (0 : ℝ)..(lMinus x), f u := by
    have hc := intervalIntegral.integral_comp_sub_left
      (fun u ↦ K x (updateCoord x j (x j - u))) (x j) (a := x j - lMinus x) (b := x j)
    simp only [sub_sub_cancel, sub_self] at hc; rw [hc]
    exact intervalIntegral.integral_congr fun u hu ↦ by
      rw [Set.uIcc_of_le hlMinus.le] at hu; exact hSymm u hu.1
  have hIP : (∫ s in (x j)..(x j + lPlus x), K x (updateCoord x j s)) =
      ∫ u in (0 : ℝ)..(lPlus x), f u := by
    simpa only [f, add_sub_cancel, sub_self, add_sub_cancel_left] using
      intervalIntegral.integral_comp_sub_right f (x j) (a := x j) (b := x j + lPlus x)
  have hfIntM : IntervalIntegrable f volume 0 (lMinus x) := by
    have hc := (hIntMinus.comp_sub_left (x j)).symm
    simp only [sub_self, sub_sub_cancel] at hc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlMinus.le] at hc ⊢
    exact hc.congr_fun (fun u hu ↦ hSymm u hu.1.le) measurableSet_Ioc
  have hfIntP : IntervalIntegrable f volume 0 (lPlus x) := by
    simpa only [f, sub_self, add_sub_cancel_left] using hIntPlus.comp_add_left (x j)
  rw [frameInvMultiplierMinus_def, frameInvMultiplierPlus_def, hIM, hIP, _root_.inv_inj] at hEq
  rcases lt_trichotomy (lMinus x) (lPlus x) with hlt | heq | hgt
  · have hfTail := hfIntP.mono_set (by
      rw [Set.uIcc_of_le hlt.le, Set.uIcc_of_le hlPlus.le]
      exact Set.Icc_subset_Icc_left hlMinus.le)
    linarith [intervalIntegral.integral_add_adjacent_intervals hfIntM hfTail,
      intervalIntegral.intervalIntegral_pos_of_pos_on hfTail
        (fun u hu ↦ hf_pos u (hlMinus.trans hu.1)) hlt]
  · exact heq
  · have hfTail := hfIntM.mono_set (by
      rw [Set.uIcc_of_le hgt.le, Set.uIcc_of_le hlMinus.le]
      exact Set.Icc_subset_Icc_left hlPlus.le)
    linarith [intervalIntegral.integral_add_adjacent_intervals hfIntP hfTail,
      intervalIntegral.intervalIntegral_pos_of_pos_on hfTail
        (fun u hu ↦ hf_pos u (hlPlus.trans hu.1)) hgt]

/-- Explicit 3D counterexample to the unrestricted converse of multiplier symmetry: there exist a
strictly positive heterogeneous nonlocal kernel `K` on `EuclideanSpace ℝ (Fin 3)` that strictly
decreases with distance along both sides of axis `0` yet is spatially asymmetric, together with
positive unequal horizons `lMinus x ≠ lPlus x`, such that
`frameInvMultiplierMinus K lMinus 0 x = frameInvMultiplierPlus K lPlus 0 x = 1` everywhere. -/
theorem exists_asymmetric_decaying_kernel_frameInvMultiplier_eq_ne_horizon :
    ∃ (K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
      (lMinus lPlus : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ x x', 0 < K x x') ∧
      (∀ x {u₁ u₂ : ℝ}, 0 ≤ u₁ → u₁ < u₂ →
        K x (updateCoord x 0 (x 0 - u₂)) < K x (updateCoord x 0 (x 0 - u₁)) ∧
          K x (updateCoord x 0 (x 0 + u₂)) < K x (updateCoord x 0 (x 0 + u₁))) ∧
      (∃ x u, 0 < u ∧ K x (updateCoord x 0 (x 0 - u)) ≠ K x (updateCoord x 0 (x 0 + u))) ∧
      (∀ x, 0 < lMinus x ∧ 0 < lPlus x ∧ lMinus x ≠ lPlus x) ∧
      (∀ x, frameInvMultiplierMinus K lMinus 0 x = 1 ∧
        frameInvMultiplierPlus K lPlus 0 x = 1 ∧
        frameInvMultiplierMinus K lMinus 0 x = frameInvMultiplierPlus K lPlus 0 x) := by
  let K : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun x x' ↦ if x' 0 ≤ x 0 then expNonlocalKernel 1 x x' else expNonlocalKernel 2 x x'
  let lMinus : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ Real.log 2
  let lPlus : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 2 * Real.log (4 / 3)
  have hLeftEq : ∀ (x : EuclideanSpace ℝ (Fin 3)) {s : ℝ}, s ≤ x 0 →
      K x (updateCoord x 0 s) = expNonlocalKernel 1 x (updateCoord x 0 s) := fun x {_} hs ↦ by
    simp only [K, updateCoord_apply_same, hs, ↓reduceIte]
  have hRightEq : ∀ (x : EuclideanSpace ℝ (Fin 3)) {s : ℝ}, x 0 ≤ s →
      K x (updateCoord x 0 s) = expNonlocalKernel 2 x (updateCoord x 0 s) := fun x {s} hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · simp only [K, updateCoord_self, le_rfl, ↓reduceIte, expNonlocalKernel_self]
    · simp only [K, updateCoord_apply_same, not_le.mpr hlt, ↓reduceIte]
  have hlM_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlP_pos : 0 < 2 * Real.log (4 / 3) :=
    mul_pos two_pos (Real.log_pos (by norm_num : (1 : ℝ) < 4 / 3))
  have hl_ne : Real.log 2 ≠ 2 * Real.log (4 / 3) := fun heq ↦ by
    have hexp := congrArg Real.exp heq
    rw [Real.exp_log two_pos, show (2 : ℝ) * Real.log (4 / 3) =
      Real.log (4 / 3) + Real.log (4 / 3) by ring, Real.exp_add,
      Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at hexp
    norm_num at hexp
  refine ⟨K, lMinus, lPlus,
    fun x x' ↦ by dsimp only [K]; split_ifs <;> exact expNonlocalKernel_pos _ x x',
    ?_, ?_, fun _ ↦ ⟨hlM_pos, hlP_pos, hl_ne⟩, ?_⟩
  · intro x u₁ u₂ hu₁ hu; refine ⟨?_, ?_⟩
    · rw [hLeftEq x (by linarith), hLeftEq x (by linarith)]
      simp only [expNonlocalKernel_updateCoord_right, sub_sub_cancel, abs_of_nonneg hu₁,
        abs_of_nonneg (hu₁.trans hu.le), div_one]
      exact Real.exp_lt_exp.mpr (neg_lt_neg hu)
    · rw [hRightEq x (by linarith), hRightEq x (by linarith)]
      simp only [expNonlocalKernel_updateCoord_right, abs_sub_comm (x 0), add_sub_cancel_left,
        abs_of_nonneg hu₁, abs_of_nonneg (hu₁.trans hu.le)]
      exact Real.exp_lt_exp.mpr (div_lt_div_of_pos_right (neg_lt_neg hu) two_pos)
  · refine ⟨0, 2, two_pos, ?_⟩
    rw [hLeftEq 0 (by simp), hRightEq 0 (by simp)]
    simp only [expNonlocalKernel_updateCoord_right, PiLp.zero_apply, zero_sub, zero_add, abs_neg]
    intro heq; have hinj := Real.exp_injective heq; norm_num at hinj
  · intro x
    have hIM : (∫ s in (x 0 - Real.log 2)..(x 0), K x (updateCoord x 0 s)) =
        ∫ s in (x 0 - Real.log 2)..(x 0), expNonlocalKernel 1 x (updateCoord x 0 s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (sub_le_self (x 0) hlM_pos.le)] at hs; exact hLeftEq x hs.2
    have hIP : (∫ s in (x 0)..(x 0 + 2 * Real.log (4 / 3)), K x (updateCoord x 0 s)) =
        ∫ s in (x 0)..(x 0 + 2 * Real.log (4 / 3)), expNonlocalKernel 2 x (updateCoord x 0 s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [Set.uIcc_of_le (le_add_of_nonneg_right hlP_pos.le)] at hs; exact hRightEq x hs.1
    have hcM : frameInvMultiplierMinus K lMinus 0 x = 1 := by
      rw [frameInvMultiplierMinus_def]; dsimp only [lMinus]
      rw [hIM, integral_expNonlocalKernel_left zero_lt_one hlM_pos.le, one_mul, div_one,
        Real.exp_neg, Real.exp_log two_pos]; norm_num
    have hcP : frameInvMultiplierPlus K lPlus 0 x = 1 := by
      rw [frameInvMultiplierPlus_def]; dsimp only [lPlus]
      rw [hIP, integral_expNonlocalKernel_right two_pos hlP_pos.le,
        show -(2 * Real.log (4 / 3)) / 2 = -Real.log (4 / 3) by ring,
        Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)]; norm_num
    exact ⟨hcM, hcP, hcM.trans hcP.symm⟩

end MultiplierSymmetryAndCounterexample


end Papers.arxiv_2104_05818
