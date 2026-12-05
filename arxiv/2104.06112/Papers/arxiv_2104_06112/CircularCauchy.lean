module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuichi Akaoka, Kazuki Okamura, Yoshiki
   Otobe, "Bahadur efficiency of the maximum likelihood estimator and one-step estimator for
   quasi-arithmetic means of the Cauchy distribution", arXiv:2104.06112 (v2),
   https://arxiv.org/abs/2104.06112, DOI: https://doi.org/10.1007/s10463-021-00818-y. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_06112.CircularCauchyKL
public import Papers.arxiv_2104_06112.Defs
public import Papers.arxiv_2104_06112.OneStepBahadur
import Mathlib.Probability.ProductMeasure
import Papers.arxiv_2104_06112.MedianAdjusted
import Papers.arxiv_2104_06112.OneStepTail

/-!
# Clamping Geometry, Tail Positivity, and Circular Bahadur Upper Bound

This module proves the clamping estimates, Section 6.4 derivative-bound erratum, strict circular
tail positivity, and the Bahadur upper bound for both the raw and UHP-clamped circular one-step
estimators in Section 5 and Section 6.4 of `arXiv:2104.06112v2` under standard Lean axioms
(the circular Bahadur–Gupta–Zabell lower bound and Theorem 5.2 are proved in
`CircularCauchyBahadur`, and Theorem 5.3 is proved in `CircularCauchyVariance`):

* **Clamping geometry (`TauCeti.closedUpperHalfPlaneModel.symm`)**: Proves contractive and
  local remainder properties of the closed upper-half-plane projection,
  `‖clampedCircularOneStep ...‖ ≤ 1`, measurability, and unconditional
  `MemLp (clampedCircularOneStep ...) 2 P`.
* **Section 6.4 derivative-bound erratum**: Disproves the printed bounds
  `sup_{z ∈ ℍ} ‖φ_α'(z)‖ ≤ 2 Im(α)` and `sup_{z ∈ ℍ} ‖φ_α''(z)‖ ≤ 4 Im(α)` on lines 932–934
  at `α = (1/2) i`, `z = (1/4) i`.
* **Circular tail positivity & Bahadur upper bound**: Strict tail positivity for `0 ≤ ε < 1 - ‖w‖`
  and the eventually-small-radius, eventually-large-`n` Bahadur upper bound (`< -1 + η`) for both
  `circularOneStepEstimator` (`W_n`) and `clampedCircularOneStep` (`Ŵ_n`).

## Main declarations

* `Papers.«arxiv-2104.06112».norm_clampedCircularOneStep_le_one`
* `Papers.«arxiv-2104.06112».memLp_clampedCircularOneStep`
* `Papers.«arxiv-2104.06112».norm_clampedCircularOneStep_sub_deriv_mul_le_global`
* `Papers.«arxiv-2104.06112».norm_clampedCircularOneStep_sub_deriv_mul_le_of_le`
* `Papers.«arxiv-2104.06112».circularOneStepEstimator_tail_prob_pos`
* `Papers.«arxiv-2104.06112».clampedCircularOneStep_tail_prob_pos`
* `Papers.«arxiv-2104.06112».eventually_circular_bahadur_ratio_lt`
* `Papers.«arxiv-2104.06112».norm_deriv_mobiusToDisc_gt_two_mul_im_example`
* `Papers.«arxiv-2104.06112».norm_deriv2_mobiusToDisc_gt_four_mul_im_example`

## Source correspondence

* Section 5 (`2-LDP-GM-revision.tex`, lines 432–449): setup and statements for Theorem 5.2.
* Section 6.4 (`2-LDP-GM-revision.tex`, lines 907–925): Bahadur upper bound and formalization
  notes for lines 932–934.
-/

public section

namespace Papers.arxiv_2104_06112

open MeasureTheory ProbabilityTheory Complex UpperHalfPlane Filter Topology Set
open scoped ENNReal NNReal Real

/-! ### 1. UHP clamping contractivity, boundedness, measurability, and Section 6.4 erratum -/

private noncomputable def uhpClamp (z : ℂ) : ℂ :=
  (TauCeti.closedUpperHalfPlaneModel.symm z : ℂ)

private theorem uhpClamp_eq (z : ℂ) :
    uhpClamp z = (z.re : ℂ) + ((max z.im 0 : ℝ) : ℂ) * Complex.I :=
  TauCeti.closedUpperHalfPlaneModel_symm_apply z

private theorem uhpClamp_mem_closedUHP (z : ℂ) : uhpClamp z ∈ closedUHP := by
  rw [mem_closedUHP_iff]
  exact TauCeti.ClosedUpperHalfPlane.im_nonneg (TauCeti.closedUpperHalfPlaneModel.symm z)

private theorem uhpClamp_eq_self_of_im_nonneg {z : ℂ} (hz : 0 ≤ z.im) : uhpClamp z = z :=
  TauCeti.coe_closedUpperHalfPlaneModel_symm_of_im_nonneg hz

private theorem uhpClamp_eq_self_of_norm_sub_le (θ : ℍ) {z : ℂ} (hz : ‖z - (θ : ℂ)‖ ≤ θ.im) :
    uhpClamp z = z := by
  have him : |z.im - θ.im| ≤ ‖z - (θ : ℂ)‖ := by
    have h : (z - (θ : ℂ)).im = z.im - θ.im := by simp
    rw [← h]
    exact Complex.abs_im_le_norm _
  have hz_im : 0 ≤ z.im := by linarith [(abs_le.mp (him.trans hz)).1]
  exact uhpClamp_eq_self_of_im_nonneg hz_im

theorem norm_uhpClamp_sub_le (θ : ℍ) (z : ℂ) :
    ‖(TauCeti.closedUpperHalfPlaneModel.symm z : ℂ) - (θ : ℂ)‖ ≤ ‖z - (θ : ℂ)‖ := by
  have hsq :
      ‖(TauCeti.closedUpperHalfPlaneModel.symm z : ℂ) - (θ : ℂ)‖ ^ 2 ≤ ‖z - (θ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      TauCeti.closedUpperHalfPlaneModel_symm_apply z]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, mul_zero, sub_zero, add_zero, zero_add,
      mul_one]
    have him : (max z.im 0 - θ.im) * (max z.im 0 - θ.im) ≤ (z.im - θ.im) * (z.im - θ.im) := by
      rcases le_total 0 z.im with hz | hz
      · rw [max_eq_left hz]
      · rw [max_eq_right hz]
        have hpos : 0 < θ.im := θ.im_pos
        nlinarith
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

theorem norm_uhpClamp_sub_self_le (θ : ℍ) (z : ℂ) :
    ‖(TauCeti.closedUpperHalfPlaneModel.symm z : ℂ) - z‖ ≤ ‖z - (θ : ℂ)‖ := by
  have hsq : ‖(TauCeti.closedUpperHalfPlaneModel.symm z : ℂ) - z‖ ^ 2 ≤ ‖z - (θ : ℂ)‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply,
      TauCeti.closedUpperHalfPlaneModel_symm_apply z]
    simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      UpperHalfPlane.coe_re, UpperHalfPlane.coe_im, mul_zero, add_zero, zero_add, mul_one,
      sub_self]
    have him : (max z.im 0 - z.im) * (max z.im 0 - z.im) ≤ (z.im - θ.im) * (z.im - θ.im) := by
      rcases le_total 0 z.im with hz | hz
      · rw [max_eq_left hz, sub_self, zero_mul]
        exact mul_self_nonneg _
      · rw [max_eq_right hz, zero_sub]
        have hpos : 0 < θ.im := θ.im_pos
        nlinarith
    have hre : 0 ≤ (z.re - θ.re) * (z.re - θ.re) := mul_self_nonneg _
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

private theorem continuous_uhpClamp : Continuous uhpClamp := by
  rw [show uhpClamp = fun z : ℂ ↦ (z.re : ℂ) + ((max z.im 0 : ℝ) : ℂ) * Complex.I from
    funext uhpClamp_eq]
  exact (Complex.continuous_ofReal.comp Complex.continuous_re).add
    ((Complex.continuous_ofReal.comp ((Complex.continuous_im).max continuous_const)).mul
      continuous_const)

theorem measurable_mobiusToDisc (α : ℍ) : Measurable (mobiusToDisc α) := by
  rw [show mobiusToDisc α = fun z : ℂ ↦ (z - (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) from
    funext (mobiusToDisc_apply α)]
  exact (continuous_id.sub continuous_const).measurable.div
    (continuous_id.sub continuous_const).measurable

/-- Universal unit-disc bound `‖clampedCircularOneStep α U f Xtilde n ω‖ ≤ 1`. -/
theorem norm_clampedCircularOneStep_le_one {Ω : Type*} (α : ℍ) (U : Set ℂ) (f : ℂ → ℂ)
    (Xtilde : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    ‖clampedCircularOneStep α U f Xtilde n ω‖ ≤ 1 := by
  rw [clampedCircularOneStep_apply]
  exact norm_mobiusToDisc_le_one α (uhpClamp_mem_closedUHP _)

/-- Almost-everywhere measurability of `circularOneStepEstimator`. -/
theorem aemeasurable_circularOneStepEstimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α_f U f)
    {Xtilde : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (Xtilde k) P) (n : ℕ) :
    AEMeasurable (circularOneStepEstimator α U f Xtilde n) P := by
  have hX' : ∀ k, AEMeasurable (fun ω ↦ circularToRealObs α (Xtilde k ω)) P := fun k ↦
    (measurable_circularToRealObs α).comp_aemeasurable (hX k)
  rw [show circularOneStepEstimator α U f Xtilde n = fun ω ↦ mobiusToDisc α (oneStepEstimator U f
      (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω) from
    funext fun ω ↦ circularOneStepEstimator_apply α U f Xtilde n ω]
  exact (measurable_mobiusToDisc α).comp_aemeasurable (aemeasurable_oneStepEstimator hf hX' n)

/-- Almost-everywhere measurability of `clampedCircularOneStep`. -/
theorem aemeasurable_clampedCircularOneStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α_f U f)
    {Xtilde : ℕ → Ω → ℝ} (hX : ∀ k, AEMeasurable (Xtilde k) P) (n : ℕ) :
    AEMeasurable (clampedCircularOneStep α U f Xtilde n) P := by
  have hX' : ∀ k, AEMeasurable (fun ω ↦ circularToRealObs α (Xtilde k ω)) P := fun k ↦
    (measurable_circularToRealObs α).comp_aemeasurable (hX k)
  rw [show clampedCircularOneStep α U f Xtilde n = fun ω ↦ mobiusToDisc α (uhpClamp
      (oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω)) from
    funext fun ω ↦ clampedCircularOneStep_apply α U f Xtilde n ω]
  exact ((measurable_mobiusToDisc α).comp continuous_uhpClamp.measurable).comp_aemeasurable
    (aemeasurable_oneStepEstimator hf hX' n)

/-- Unconditional square-integrability `MemLp (clampedCircularOneStep α U f Xtilde n) 2 P` on any
probability space. -/
theorem memLp_clampedCircularOneStep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ}
    (hf : IsQuasiArithmeticGenerator α_f U f) {Xtilde : ℕ → Ω → ℝ}
    (hX : ∀ k, AEMeasurable (Xtilde k) P) (n : ℕ) :
    MemLp (clampedCircularOneStep α U f Xtilde n) 2 P :=
  MemLp.of_bound (aemeasurable_clampedCircularOneStep α hf hX n).aestronglyMeasurable 1
    (ae_of_all _ (norm_clampedCircularOneStep_le_one α U f Xtilde n))

/-- Global remainder bound for `clampedCircularOneStep` around `θ = mobiusFromDiscUHP α hw`, used
to dominate linearization tail integrals on `{ε < ‖Z_n - θ‖}` in Theorem 5.3. -/
theorem norm_clampedCircularOneStep_sub_deriv_mul_le_global {Ω : Type*} (α : ℍ) (U : Set ℂ)
    (f : ℂ → ℂ) (Xtilde : ℕ → Ω → ℝ) {w : ℂ} (hw : w ∈ openUnitDisc) (n : ℕ) (ω : Ω) :
    let θ : ℍ := mobiusFromDiscUHP α hw
    let Z : ℂ := oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω
    ‖clampedCircularOneStep α U f Xtilde n ω - w -
        deriv (mobiusToDisc α) (θ : ℂ) * (Z - (θ : ℂ))‖ ≤
      ((4 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ +
          2 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2) +
        ‖deriv (mobiusToDisc α) (θ : ℂ)‖) * ‖Z - (θ : ℂ)‖ := by
  intro θ Z
  let Zhat : ℂ := (TauCeti.closedUpperHalfPlaneModel.symm Z : ℂ)
  have hZhat_uhp : Zhat ∈ closedUHP := uhpClamp_mem_closedUHP Z
  have hmob_θ : mobiusToDisc α (θ : ℂ) = w := mobiusToDisc_mobiusFromDiscUHP α hw
  have hrem := norm_mobiusToDisc_sub_deriv_mul_le α θ hZhat_uhp
  have hmin : min 1 ‖Zhat - (θ : ℂ)‖ ≤ 1 := min_le_left _ _
  have hz1 : ‖Zhat - (θ : ℂ)‖ ≤ ‖Z - (θ : ℂ)‖ := norm_uhpClamp_sub_le θ Z
  have hz2 : ‖Zhat - Z‖ ≤ ‖Z - (θ : ℂ)‖ := norm_uhpClamp_sub_self_le θ Z
  let K : ℝ := 4 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ +
    2 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2
  let L : ℝ := ‖deriv (mobiusToDisc α) (θ : ℂ)‖
  have hK_nn : 0 ≤ K := by positivity
  have h1 : ‖mobiusToDisc α Zhat - w - deriv (mobiusToDisc α) (θ : ℂ) * (Zhat - (θ : ℂ))‖ ≤
      K * ‖Z - (θ : ℂ)‖ := by
    rw [← hmob_θ]
    calc ‖mobiusToDisc α Zhat - mobiusToDisc α (θ : ℂ) -
            deriv (mobiusToDisc α) (θ : ℂ) * (Zhat - (θ : ℂ))‖
      _ ≤ K * ‖Zhat - (θ : ℂ)‖ * min 1 ‖Zhat - (θ : ℂ)‖ := hrem
      _ ≤ K * ‖Zhat - (θ : ℂ)‖ * 1 :=
        mul_le_mul_of_nonneg_left hmin (mul_nonneg hK_nn (norm_nonneg _))
      _ = K * ‖Zhat - (θ : ℂ)‖ := mul_one _
      _ ≤ K * ‖Z - (θ : ℂ)‖ := mul_le_mul_of_nonneg_left hz1 hK_nn
  have h2 : ‖deriv (mobiusToDisc α) (θ : ℂ) * (Zhat - Z)‖ ≤ L * ‖Z - (θ : ℂ)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hz2 (norm_nonneg _)
  have hid : clampedCircularOneStep α U f Xtilde n ω - w -
        deriv (mobiusToDisc α) (θ : ℂ) * (Z - (θ : ℂ)) =
      (mobiusToDisc α Zhat - w - deriv (mobiusToDisc α) (θ : ℂ) * (Zhat - (θ : ℂ))) +
        deriv (mobiusToDisc α) (θ : ℂ) * (Zhat - Z) := by
    rw [clampedCircularOneStep_apply]
    change mobiusToDisc α Zhat - w - deriv (mobiusToDisc α) (θ : ℂ) * (Z - (θ : ℂ)) = _
    ring
  rw [hid]
  exact (norm_add_le _ _).trans (by linarith only [h1, h2, show K * ‖Z - (θ : ℂ)‖ +
    L * ‖Z - (θ : ℂ)‖ = (K + L) * ‖Z - (θ : ℂ)‖ by ring])

/-- Local quadratic remainder bound for `clampedCircularOneStep` whenever `‖Z - θ‖ ≤ θ.im`. -/
theorem norm_clampedCircularOneStep_sub_deriv_mul_le_of_le {Ω : Type*} (α : ℍ) (U : Set ℂ)
    (f : ℂ → ℂ) (Xtilde : ℕ → Ω → ℝ) {w : ℂ} (hw : w ∈ openUnitDisc) (n : ℕ) (ω : Ω)
    (hZ : ‖oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω -
        (mobiusFromDiscUHP α hw : ℂ)‖ ≤ (mobiusFromDiscUHP α hw).im) :
    let θ : ℍ := mobiusFromDiscUHP α hw
    let Z : ℂ := oneStepEstimator U f (fun k ω' ↦ circularToRealObs α (Xtilde k ω')) n ω
    ‖clampedCircularOneStep α U f Xtilde n ω - w -
        deriv (mobiusToDisc α) (θ : ℂ) * (Z - (θ : ℂ))‖ ≤
      (4 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ +
          2 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2) *
        ‖Z - (θ : ℂ)‖ * min 1 ‖Z - (θ : ℂ)‖ := by
  intro θ Z
  have hclamp : uhpClamp Z = Z := uhpClamp_eq_self_of_norm_sub_le θ hZ
  have hZ_uhp : Z ∈ closedUHP := by
    rw [← hclamp]
    exact uhpClamp_mem_closedUHP Z
  have hmob_θ : mobiusToDisc α (θ : ℂ) = w := mobiusToDisc_mobiusFromDiscUHP α hw
  rw [clampedCircularOneStep_apply]
  change ‖mobiusToDisc α (uhpClamp Z) - w - deriv (mobiusToDisc α) (θ : ℂ) * (Z - (θ : ℂ))‖ ≤ _
  rw [hclamp, ← hmob_θ]
  exact norm_mobiusToDisc_sub_deriv_mul_le α θ hZ_uhp

/-- **Section 6.4 derivative-bound erratum (line 932)**: at `α = (1/2) i` and `z = (1/4) i ∈ ℍ`,
`‖deriv (mobiusToDisc α) z‖ = 16 / 9 > 1 = 2 Im(α)`, refuting the printed bound `2 Im(α)` (the
sharp uniform bound on `closedUHP` is `2 / Im(α)` in `norm_deriv_mobiusToDisc_le`). -/
theorem norm_deriv_mobiusToDisc_gt_two_mul_im_example :
    let α : ℍ := ⟨(1 / 2 : ℝ) * Complex.I, by simp⟩
    let z : ℍ := ⟨(1 / 4 : ℝ) * Complex.I, by simp⟩
    2 * α.im < ‖deriv (mobiusToDisc α) (z : ℂ)‖ := by
  intro α z
  have hne : (z : ℂ) ≠ starRingEnd ℂ (α : ℂ) :=
    sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg z.im_pos.le α)
  rw [deriv_mobiusToDisc α hne, norm_div, norm_pow, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg α.im_pos.le]
  have hα_im : α.im = 1 / 2 := by simp [α]
  have hsub : (z : ℂ) - starRingEnd ℂ (α : ℂ) = ((3 / 4 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z, α]
    · simp [z, α]; norm_num
  rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), hα_im]
  norm_num

/-- **Section 6.4 second-derivative-bound erratum (lines 934, 937, 942)**: at `α = (1/2) i` and
`z = (1/4) i ∈ ℍ`, `‖deriv (deriv (mobiusToDisc α)) z‖ = 128 / 27 > 2 = 4 Im(α)`, refuting the
printed bound `4 Im(α)`. -/
theorem norm_deriv2_mobiusToDisc_gt_four_mul_im_example :
    let α : ℍ := ⟨(1 / 2 : ℝ) * Complex.I, by simp⟩
    let z : ℍ := ⟨(1 / 4 : ℝ) * Complex.I, by simp⟩
    4 * α.im < ‖deriv (deriv (mobiusToDisc α)) (z : ℂ)‖ := by
  intro α z
  let c : ℂ := 2 * Complex.I * (α.im : ℂ)
  have hev : deriv (mobiusToDisc α) =ᶠ[𝓝 (z : ℂ)]
      fun u : ℂ ↦ c / (u - starRingEnd ℂ (α : ℂ)) ^ 2 := by
    have hopen : IsOpen {u : ℂ | u ≠ starRingEnd ℂ (α : ℂ)} := isOpen_ne
    have hmem : (z : ℂ) ∈ {u : ℂ | u ≠ starRingEnd ℂ (α : ℂ)} :=
      sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg z.im_pos.le α)
    filter_upwards [hopen.mem_nhds hmem] with u hu
    exact deriv_mobiusToDisc α hu
  have hne : (z : ℂ) - starRingEnd ℂ (α : ℂ) ≠ 0 :=
    sub_conj_ne_zero_of_im_nonneg z.im_pos.le α
  have hpow : HasDerivAt (fun u : ℂ ↦ (u - starRingEnd ℂ (α : ℂ)) ^ 2)
      (2 * ((z : ℂ) - starRingEnd ℂ (α : ℂ))) (z : ℂ) := by
    have h1 := ((hasDerivAt_id (z : ℂ)).sub_const (starRingEnd ℂ (α : ℂ))).fun_pow 2
    simpa [pow_one] using h1
  have hd : HasDerivAt (fun u : ℂ ↦ c / (u - starRingEnd ℂ (α : ℂ)) ^ 2)
      (-(c * (2 * ((z : ℂ) - starRingEnd ℂ (α : ℂ)))) /
        ((z : ℂ) - starRingEnd ℂ (α : ℂ)) ^ 4) (z : ℂ) := by
    have hq := (hasDerivAt_const (z : ℂ) c).div hpow (pow_ne_zero 2 hne)
    refine hq.congr_deriv ?_
    ring
  rw [(hd.congr_of_eventuallyEq hev).deriv, norm_div, norm_neg, norm_mul, norm_pow,
    norm_mul (2 : ℂ), Complex.norm_ofNat]
  simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg α.im_pos.le]
  have hα_im : α.im = 1 / 2 := by simp [α]
  have hsub : (z : ℂ) - starRingEnd ℂ (α : ℂ) = ((3 / 4 : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp [z, α]
    · simp [z, α]; norm_num
  rw [hsub, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4), hα_im]
  norm_num

/-! ### 2. Strict tail positivity and Theorem 5.2 (`\label{Bahadur-cc}`) -/

private theorem exists_circular_tail_ge_pow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α_f U f)
    {w : ℂ} (hw : w ∈ openUnitDisc) {ε : ℝ} (_hε0 : 0 ≤ ε) (hε1 : ε < 1 - ‖w‖)
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {n : ℕ}, 1 ≤ n →
      p₀ ^ n ≤ P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖} ∧
      p₀ ^ n ≤ P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖} := by
  have : IsProbabilityMeasure (circularCauchyMeasure w) :=
    isProbabilityMeasure_circularCauchyMeasure hw
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  have hind_X : iIndepFun X P :=
    hind.comp (fun _ ↦ circularToRealObs α) (fun _ ↦ measurable_circularToRealObs α)
  have hlaw_X : ∀ k, HasLaw (X k) (cauchyUHP θ) P := fun k ↦ hasLaw_circularToRealObs α hw (hlaw k)
  let x₀ : ℝ := if (0 : ℂ) = α_f then 1 else 0
  have hx₀_ne : (x₀ : ℂ) ≠ α_f := by
    dsimp [x₀]
    split_ifs with h
    · intro hEq
      have hre : (1 : ℝ) = 0 := by
        have h1 := congrArg Complex.re h
        have h2 := congrArg Complex.re hEq
        simp at h1 h2
        linarith
      norm_num at hre
    · exact fun hEq ↦ h (by simpa using hEq)
  have hx₀_U : (x₀ : ℂ) ∈ U :=
    hf.subset_domain (mem_closedUHPSlit_iff.mpr ⟨by simp, hx₀_ne⟩)
  have hmob_x₀_norm : ‖mobiusToDisc α (x₀ : ℂ)‖ = 1 := by
    rw [mobiusToDisc_eq_cayleyKernel, norm_cayleyKernel_ofReal]
  have hmob_x₀_dist : 1 - ‖w‖ ≤ ‖mobiusToDisc α (x₀ : ℂ) - w‖ := by
    have htri := norm_add_le (mobiusToDisc α (x₀ : ℂ) - w) w
    rw [sub_add_cancel, hmob_x₀_norm] at htri
    linarith
  let r_mob : ℝ := ‖mobiusToDisc α (x₀ : ℂ) - w‖ - ε
  have hr_mob_pos : 0 < r_mob := by dsimp [r_mob]; linarith
  have hmob_cont : ContinuousAt (mobiusToDisc α) (x₀ : ℂ) := by
    rw [show mobiusToDisc α = fun z : ℂ ↦ (z - (α : ℂ)) / (z - starRingEnd ℂ (α : ℂ)) from
      funext (mobiusToDisc_apply α)]
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.sub continuousAt_const)
      (ofReal_sub_conj_ne_zero x₀ α)
  have hclamp_x₀ : uhpClamp (x₀ : ℂ) = (x₀ : ℂ) :=
    uhpClamp_eq_self_of_im_nonneg (by simp)
  have hcmob_cont : ContinuousAt (fun z : ℂ ↦ mobiusToDisc α (uhpClamp z)) (x₀ : ℂ) := by
    refine ContinuousAt.comp ?_ continuous_uhpClamp.continuousAt
    simpa [hclamp_x₀] using hmob_cont
  rcases Metric.continuousAt_iff.mp hmob_cont r_mob hr_mob_pos with ⟨r₁, hr₁_pos, hr₁_ball⟩
  rcases Metric.continuousAt_iff.mp hcmob_cont r_mob hr_mob_pos with ⟨r₂, hr₂_pos, hr₂_ball⟩
  let r₀ : ℝ := min r₁ r₂
  have hr₀_pos : 0 < r₀ := lt_min hr₁_pos hr₂_pos
  have hinv_cont : ContinuousAt (genInv U f) (f (x₀ : ℂ)) :=
    hf.continuousOn_genInv.continuousAt (hf.isOpen_image.mem_nhds ⟨(x₀ : ℂ), hx₀_U, rfl⟩)
  have hinv_val : genInv U f (f (x₀ : ℂ)) = (x₀ : ℂ) := genInv_apply_image hf.injOn hx₀_U
  rcases Metric.continuousAt_iff.mp hinv_cont (r₀ / 4) (by positivity) with
    ⟨η_f, hη_f_pos, hinv_ball⟩
  have hf_cont_R : ContinuousAt (fun t : ℝ ↦ f (t : ℂ)) x₀ :=
    (hf.continuousOn.continuousAt (hf.isOpen_domain.mem_nhds hx₀_U)).comp
      Complex.continuous_ofReal.continuousAt
  rcases Metric.continuousAt_iff.mp hf_cont_R η_f hη_f_pos with ⟨δ, hδ_pos, hf_ball⟩
  let I : Set ℝ := Set.Ioo (x₀ - δ) (x₀ + δ)
  have hI_pos : 0 < cauchyUHP θ I := by
    have him : 0 < θ.im := θ.im_pos
    let M : ℝ := max (|(x₀ - δ) - θ.re|) (|(x₀ + δ) - θ.re|)
    let c₀ : ℝ := θ.im / (Real.pi * (M ^ 2 + θ.im ^ 2))
    have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
    have hvol_pos : (0 : ℝ≥0∞) < volume I := by
      dsimp [I]; rw [Real.volume_Ioo, ENNReal.ofReal_pos]; linarith
    rw [cauchyUHP_eq_withDensity θ, withDensity_apply _ measurableSet_Ioo]
    calc (0 : ℝ≥0∞)
      _ < ENNReal.ofReal c₀ * volume I :=
        ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc₀_pos).ne' hvol_pos.ne'
      _ = ∫⁻ _ in I, ENNReal.ofReal c₀ ∂volume := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ x in I, cauchyUHPPDF θ x ∂volume := by
        refine setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun x hx ↦ ?_)
        rw [cauchyUHPPDF_apply]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [cauchyUHPPDFReal_apply,
          show Real.pi⁻¹ * θ.im * ((x - θ.re) ^ 2 + θ.im ^ 2)⁻¹ =
            θ.im / (Real.pi * ((x - θ.re) ^ 2 + θ.im ^ 2)) by field_simp]
        have hx_le : |x - θ.re| ≤ M := by
          rw [abs_le]
          have ha_le : -M ≤ (x₀ - δ) - θ.re := neg_le.mp ((neg_le_abs _).trans (le_max_left _ _))
          have hb_le : (x₀ + δ) - θ.re ≤ M := (le_abs_self _).trans (le_max_right _ _)
          constructor <;> linarith [hx.1, hx.2]
        have hsq_le : (x - θ.re) ^ 2 ≤ M ^ 2 := by
          rw [← sq_abs (x - θ.re)]
          exact sq_le_sq' (by linarith [abs_nonneg (x - θ.re)]) hx_le
        exact div_le_div_of_nonneg_left him.le (by positivity)
          (mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le)
  let p₀ : ℝ := (cauchyUHP θ).real I
  have hp₀_pos : 0 < p₀ := ENNReal.toReal_pos hI_pos.ne' (measure_ne_top _ _)
  refine ⟨p₀, hp₀_pos, fun {n} hn ↦ ?_⟩
  have hopen_r₀ : IsOpen {z : ℂ | ‖z - (x₀ : ℂ)‖ < r₀} :=
    isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
  let E_good : Set Ω := {ω | ‖oneStepEstimator U f X n ω - (x₀ : ℂ)‖ < r₀}
  have hsub_W : E_good ⊆ {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖} := by
    intro ω hω
    have hZ_r1 : dist (oneStepEstimator U f X n ω) (x₀ : ℂ) < r₁ := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hω (min_le_left _ _)
    have hdist_mob := hr₁_ball hZ_r1
    rw [dist_eq_norm] at hdist_mob
    have htri := norm_add_le (mobiusToDisc α (oneStepEstimator U f X n ω) - w)
      (mobiusToDisc α (x₀ : ℂ) - mobiusToDisc α (oneStepEstimator U f X n ω))
    have hid : mobiusToDisc α (oneStepEstimator U f X n ω) - w +
        (mobiusToDisc α (x₀ : ℂ) - mobiusToDisc α (oneStepEstimator U f X n ω)) =
        mobiusToDisc α (x₀ : ℂ) - w := by ring
    rw [hid, norm_sub_rev (mobiusToDisc α (x₀ : ℂ))
      (mobiusToDisc α (oneStepEstimator U f X n ω))] at htri
    dsimp [r_mob] at hdist_mob
    change ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖
    rw [circularOneStepEstimator_apply]
    change ε < ‖mobiusToDisc α (oneStepEstimator U f X n ω) - w‖
    linarith only [htri, hdist_mob, hmob_x₀_dist]
  have hsub_What : E_good ⊆ {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖} := by
    intro ω hω
    have hZ_r2 : dist (oneStepEstimator U f X n ω) (x₀ : ℂ) < r₂ := by
      rw [dist_eq_norm]
      exact lt_of_lt_of_le hω (min_le_right _ _)
    have hdist_mob := hr₂_ball hZ_r2
    rw [dist_eq_norm, hclamp_x₀] at hdist_mob
    have htri := norm_add_le (mobiusToDisc α (uhpClamp (oneStepEstimator U f X n ω)) - w)
      (mobiusToDisc α (x₀ : ℂ) - mobiusToDisc α (uhpClamp (oneStepEstimator U f X n ω)))
    have hid : mobiusToDisc α (uhpClamp (oneStepEstimator U f X n ω)) - w +
        (mobiusToDisc α (x₀ : ℂ) - mobiusToDisc α (uhpClamp (oneStepEstimator U f X n ω))) =
        mobiusToDisc α (x₀ : ℂ) - w := by ring
    rw [hid, norm_sub_rev (mobiusToDisc α (x₀ : ℂ))
      (mobiusToDisc α (uhpClamp (oneStepEstimator U f X n ω)))] at htri
    dsimp [r_mob] at hdist_mob
    change ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖
    rw [clampedCircularOneStep_apply]
    change ε < ‖mobiusToDisc α (uhpClamp (oneStepEstimator U f X n ω)) - w‖
    linarith only [htri, hdist_mob, hmob_x₀_dist]
  have hE_good_pow : p₀ ^ n ≤ P.real E_good := by
    change p₀ ^ n ≤ P.real {ω | oneStepEstimator U f X n ω ∈ {z : ℂ | ‖z - (x₀ : ℂ)‖ < r₀}}
    rw [oneStep_measureReal_eq_pi hf θ n hind_X hlaw_X hopen_r₀.measurableSet]
    let Box : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ I
    have hsub_Box :
        Box ⊆ {x : Fin n → ℝ | oneStepTuple U f x ∈ {z : ℂ | ‖z - (x₀ : ℂ)‖ < r₀}} := by
      intro x hxBox
      have hx_mem : ∀ j : Fin n, x j ∈ I := fun j ↦ hxBox j (mem_univ j)
      have hx_dist : ∀ j : Fin n, dist (x j) x₀ < δ := fun j ↦ by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [(hx_mem j).1, (hx_mem j).2]
      have hmean_ball : dist (sampleGenMean f x) (f (x₀ : ℂ)) < η_f := by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hdiff : sampleGenMean f x - f (x₀ : ℂ) =
            (n : ℂ)⁻¹ * ∑ j : Fin n, (f (x j : ℂ) - f (x₀ : ℂ)) := by
          rw [sampleGenMean_apply, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hn_ne]
        rw [dist_eq_norm, hdiff, norm_mul, norm_inv, Complex.norm_natCast]
        calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, (f (x j : ℂ) - f (x₀ : ℂ))‖
          _ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖f (x j : ℂ) - f (x₀ : ℂ)‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
          _ < (n : ℝ)⁻¹ * ∑ _ : Fin n, η_f := by
            refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hn_pos)
            refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ fun j _ ↦ ?_
            simpa [dist_eq_norm] using hf_ball (hx_dist j)
          _ = η_f := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hn_pos.ne']
      have hy_ball : ‖quasiArithTuple U f x - (x₀ : ℂ)‖ < r₀ / 4 := by
        rw [quasiArithTuple_apply, ← hinv_val, ← dist_eq_norm]
        exact hinv_ball hmean_ball
      have hy_im : |(quasiArithTuple U f x).im| < r₀ / 4 := by
        have him_eq : (quasiArithTuple U f x - (x₀ : ℂ)).im = (quasiArithTuple U f x).im := by simp
        rw [← him_eq]
        exact (Complex.abs_im_le_norm _).trans_lt hy_ball
      have hstep_le :
          ‖oneStepTuple U f x - quasiArithTuple U f x‖ ≤ 2 * |(quasiArithTuple U f x).im| := by
        rw [oneStepTuple_apply, oneStepFrom_apply, add_sub_cancel_left]
        by_cases him : (quasiArithTuple U f x).im = 0
        · rw [him]; simp
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
          have hraw_norm : ∀ j : Fin n, ‖rawCayley (x j) (quasiArithTuple U f x)‖ = 1 := fun j ↦ by
            rw [rawCayley_apply, norm_div]
            have hconj : (x j : ℂ) - starRingEnd ℂ (quasiArithTuple U f x) =
                starRingEnd ℂ ((x j : ℂ) - quasiArithTuple U f x) := by simp
            rw [hconj, Complex.norm_conj]
            have hne : ‖(x j : ℂ) - quasiArithTuple U f x‖ ≠ 0 := by
              rw [norm_ne_zero_iff, sub_ne_zero]
              intro hEq
              have h0 : ((x j : ℂ)).im = (quasiArithTuple U f x).im := congrArg Complex.im hEq
              simp only [Complex.ofReal_im] at h0
              exact him h0.symm
            exact div_self hne
          rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one, Complex.norm_natCast]
          calc (2 * |(quasiArithTuple U f x).im| / (n : ℝ)) *
                ‖∑ j : Fin n, rawCayley (x j) (quasiArithTuple U f x)‖
            _ ≤ (2 * |(quasiArithTuple U f x).im| / (n : ℝ)) *
                ∑ j : Fin n, ‖rawCayley (x j) (quasiArithTuple U f x)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
            _ = 2 * |(quasiArithTuple U f x).im| := by
              simp only [hraw_norm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, mul_one]
              field_simp [hn_pos.ne']
      have htri := norm_add_le (oneStepTuple U f x - quasiArithTuple U f x)
        (quasiArithTuple U f x - (x₀ : ℂ))
      rw [sub_add_sub_cancel] at htri
      change ‖oneStepTuple U f x - (x₀ : ℂ)‖ < r₀
      linarith
    have hpi_box : (Measure.pi fun _ : Fin n ↦ cauchyUHP θ).real Box = p₀ ^ n := by
      simp only [Measure.real, Box, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ENNReal.toReal_pow, p₀]
    rw [← hpi_box]
    exact measureReal_mono hsub_Box
  exact ⟨hE_good_pow.trans (measureReal_mono hsub_W),
    hE_good_pow.trans (measureReal_mono hsub_What)⟩

/-- Strict tail positivity for `circularOneStepEstimator` (`W_n`) whenever `0 ≤ ε < 1 - ‖w‖`
and `1 ≤ n`. -/
theorem circularOneStepEstimator_tail_prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α_f U f)
    {w : ℂ} (hw : w ∈ openUnitDisc) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 - ‖w‖) {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    0 < P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖} := by
  obtain ⟨p₀, hp₀_pos, hpow⟩ :=
    exists_circular_tail_ge_pow α hf hw hε0 hε1 hind hlaw
  exact lt_of_lt_of_le (pow_pos hp₀_pos n) (hpow hn).1

/-- Strict tail positivity for `clampedCircularOneStep` (`Ŵ_n`) whenever `0 ≤ ε < 1 - ‖w‖` and
`1 ≤ n`. -/
theorem clampedCircularOneStep_tail_prob_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α_f U f)
    {w : ℂ} (hw : w ∈ openUnitDisc) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε1 : ε < 1 - ‖w‖) {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) :
    0 < P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖} := by
  obtain ⟨p₀, hp₀_pos, hpow⟩ :=
    exists_circular_tail_ge_pow α hf hw hε0 hε1 hind hlaw
  exact lt_of_lt_of_le (pow_pos hp₀_pos n) (hpow hn).2

/-- Eventually-small-radius and eventually-large-`n` Bahadur upper bound for both raw
`circularOneStepEstimator` (`W_n`) and UHP-clamped `clampedCircularOneStep` (`Ŵ_n`). -/
theorem eventually_circular_bahadur_ratio_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (α : ℍ) {α_f : ℂ} {U : Set ℂ} {f : ℂ → ℂ} (hf : IsQuasiArithmeticGenerator α_f U f)
    {w : ℂ} (hw : w ∈ openUnitDisc) (hexp : HasExpMoment (mobiusFromDiscUHP α hw) f)
    {Xtilde : ℕ → Ω → ℝ} (hind : iIndepFun Xtilde P)
    (hlaw : ∀ k, HasLaw (Xtilde k) (circularCauchyMeasure w) P) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w) < -1 + η ∧
      Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w) < -1 + η := by
  have : IsProbabilityMeasure (circularCauchyMeasure w) :=
    isProbabilityMeasure_circularCauchyMeasure hw
  have : IsProbabilityMeasure P := (hlaw 0).isProbabilityMeasure
  let θ : ℍ := mobiusFromDiscUHP α hw
  let X : ℕ → Ω → ℝ := fun k ω ↦ circularToRealObs α (Xtilde k ω)
  have hind_X : iIndepFun X P :=
    hind.comp (fun _ ↦ circularToRealObs α) (fun _ ↦ measurable_circularToRealObs α)
  have hlaw_X : ∀ k, HasLaw (X k) (cauchyUHP θ) P := fun k ↦ hasLaw_circularToRealObs α hw (hlaw k)
  let L : ℝ := ‖deriv (mobiusToDisc α) (θ : ℂ)‖
  let K : ℝ := 4 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ +
    2 / ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ ^ 2
  have hθ_ne : (θ : ℂ) ≠ starRingEnd ℂ (α : ℂ) :=
    sub_ne_zero.mp (sub_conj_ne_zero_of_im_nonneg θ.im_pos.le α)
  have hL_pos : 0 < L := by
    dsimp [L]
    rw [deriv_mobiusToDisc α hθ_ne, norm_div, norm_pow]
    have hnum : (2 * Complex.I * (α.im : ℂ)) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero two_ne_zero Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr α.im_pos.ne')
    exact div_pos (norm_pos_iff.mpr hnum)
      (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hθ_ne)) 2)
  have hK_pos : 0 < K := by
    have hd_pos : 0 < ‖(θ : ℂ) - starRingEnd ℂ (α : ℂ)‖ :=
      norm_pos_iff.mpr (sub_ne_zero.mpr hθ_ne)
    dsimp [K]; positivity
  let r : ℝ → ℝ := fun ε ↦ ε / (L + (K / L) * ε)
  have hr_pos : ∀ {ε : ℝ}, 0 < ε → 0 < r ε := fun hε ↦ by dsimp [r]; positivity
  have hr_tend : Tendsto r (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : ContinuousAt r 0 := by
        dsimp [r]
        refine ContinuousAt.div continuousAt_id ?_ (by simpa using hL_pos.ne')
        exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have hr0 : r 0 = 0 := by simp [r]
      conv_rhs => rw [← hr0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact hr_pos hε
  have hconf : 4 * θ.im ^ 2 * L ^ 2 = (1 - ‖w‖ ^ 2) ^ 2 := by
    dsimp [θ, L]
    rw [coe_mobiusFromDiscUHP α hw]
    exact four_mul_im_sq_mul_norm_deriv_mobiusToDisc_sq α hw
  have hw_lt : ‖w‖ < 1 := mem_openUnitDisc_iff.mp hw
  have h1w_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hq_lim : Tendsto
      (fun ε : ℝ ↦ bahadurSlopeReal (r ε) θ / circularBahadurSlopeReal ε w)
      (𝓝[>] 0) (𝓝 1) := by
    have hnum := (tendsto_bahadurSlopeReal_div_sq θ).comp hr_tend
    have hden := tendsto_circularBahadurSlopeReal_div_sq hw
    have hden_ne : (1 : ℝ) / (1 - ‖w‖ ^ 2) ^ 2 ≠ 0 := by positivity
    have hdiv := hnum.div hden hden_ne
    have hr_div_lim : Tendsto (fun ε : ℝ ↦ (r ε / ε) ^ 2) (𝓝[>] 0) (𝓝 (1 / L ^ 2)) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ (1 / (L + (K / L) * ε)) ^ 2) 0 := by
        refine (ContinuousAt.div continuousAt_const ?_ (by simpa using hL_pos.ne')).pow 2
        exact continuousAt_const.add (continuousAt_const.mul continuousAt_id)
      have ht : Tendsto (fun ε : ℝ ↦ (1 / (L + (K / L) * ε)) ^ 2) (𝓝[>] 0) (𝓝 (1 / L ^ 2)) := by
        have h0 : (1 / (L + (K / L) * 0)) ^ 2 = 1 / L ^ 2 := by ring
        rw [← h0]
        exact hcont.tendsto.mono_left nhdsWithin_le_nhds
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp [r]
      field_simp [hε.ne', hL_pos.ne']
    have hprod := hdiv.mul hr_div_lim
    have hlim_eq : ((1 / (4 * θ.im ^ 2)) / (1 / (1 - ‖w‖ ^ 2) ^ 2)) * (1 / L ^ 2) = 1 := by
      field_simp [θ.im_pos.ne', h1w_pos.ne', hL_pos.ne']
      linarith only [hconf]
    rw [hlim_eq] at hprod
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hrε_ne : r ε ≠ 0 := (hr_pos hε).ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    simp only [Pi.div_apply, Function.comp_apply]
    field_simp [hrε_ne, hε_ne]
  let η₀ : ℝ := min η 1
  have hη₀_pos : 0 < η₀ := lt_min hη one_pos
  let δ : ℝ := η₀ / 4
  have hδ_pos : 0 < δ := by positivity
  have hq_lb := hq_lim.eventually (lt_mem_nhds (by linarith : 1 - δ < 1))
  have h1s := hr_tend.eventually
    (eventually_oneStepEstimator_bahadur_ratio_lt hf θ hexp hind_X hlaw_X (half_pos hη₀_pos))
  let ε_cap : ℝ := min (1 - ‖w‖) (min (1 + ‖w‖) (L * min 1 (θ.im / 2)))
  have hε_cap_pos : 0 < ε_cap := lt_min (by linarith) (lt_min (by linarith [norm_nonneg w])
    (mul_pos hL_pos (lt_min one_pos (half_pos θ.im_pos))))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hε_cap_pos),
    hq_lb, h1s] with ε (hε_pos : 0 < ε) hε_lt hq_gt h1s_n
  have hε_lt_1w : ε < 1 - ‖w‖ := hε_lt.trans_le (min_le_left _ _)
  have hε_lt_1pw : ε < 1 + ‖w‖ := hε_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_L : ε < L * min 1 (θ.im / 2) :=
    hε_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hr_lt_div : r ε < ε / L := by
    dsimp [r]
    refine div_lt_div_of_pos_left hε_pos hL_pos ?_
    have : 0 < (K / L) * ε := by positivity
    linarith
  have hr_lt_min : r ε < min 1 (θ.im / 2) := by
    have hdiv_lt : ε / L < min 1 (θ.im / 2) := (div_lt_iff₀' hL_pos).mpr hε_lt_L
    exact hr_lt_div.trans hdiv_lt
  have hr_lt_im : r ε < θ.im :=
    hr_lt_min.trans_le ((min_le_right _ _).trans (by linarith [θ.im_pos]))
  have hcb_pos : 0 < circularBahadurSlopeReal ε w := by
    rw [circularBahadurSlopeReal_eq hw ⟨hε_pos, hε_lt_1pw⟩]
    have hden2 : 0 < 1 - (‖w‖ - ε) ^ 2 := by
      nlinarith [norm_nonneg w, hε_pos, hε_lt_1w, hε_lt_1pw]
    have hden_pos : 0 < (1 - ‖w‖ ^ 2) * (1 - (‖w‖ - ε) ^ 2) := mul_pos h1w_pos hden2
    exact Real.log_pos (lt_add_of_pos_right 1 (div_pos (sq_pos_of_pos hε_pos) hden_pos))
  have hb_pos : 0 < bahadurSlopeReal (r ε) θ := by
    rw [bahadurSlopeReal_eq θ (hr_pos hε_pos).le]
    exact Real.log_pos (lt_add_of_pos_right 1 (by positivity))
  have hq_pos : 0 < bahadurSlopeReal (r ε) θ / circularBahadurSlopeReal ε w :=
    div_pos hb_pos hcb_pos
  have hprod_lt : (-1 + η₀ / 2) * (bahadurSlopeReal (r ε) θ / circularBahadurSlopeReal ε w) <
      -1 + η := by
    have hneg : -1 + η₀ / 2 < 0 := by linarith [min_le_right η 1]
    have hmul : (-1 + η₀ / 2) * (bahadurSlopeReal (r ε) θ / circularBahadurSlopeReal ε w) <
        (-1 + η₀ / 2) * (1 - δ) :=
      mul_lt_mul_of_neg_left hq_gt hneg
    have hη₀_le : η₀ ≤ η := min_le_left _ _
    have hηδ : (-1 + η₀ / 2) * (1 - δ) = -1 + η₀ / 2 + η₀ / 4 - η₀ ^ 2 / 8 := by
      dsimp [δ]; ring
    have hsq_pos : 0 < η₀ ^ 2 / 8 := by positivity
    linarith
  filter_upwards [eventually_ge_atTop 1, h1s_n] with n hn h1s_ratio
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hncb_pos : 0 < (n : ℝ) * circularBahadurSlopeReal ε w := mul_pos hn_pos hcb_pos
  have hnb_pos : 0 < (n : ℝ) * bahadurSlopeReal (r ε) θ := mul_pos hn_pos hb_pos
  have hsub_W : {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖} ⊆
      {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} := by
    intro ω hω
    by_contra hnot
    rw [mem_ofPred_eq, not_lt] at hnot
    have hZ_im : 0 ≤ (oneStepEstimator U f X n ω).im := by
      have him : |(oneStepEstimator U f X n ω - (θ : ℂ)).im| ≤ r ε :=
        (Complex.abs_im_le_norm _).trans hnot
      rw [show (oneStepEstimator U f X n ω - (θ : ℂ)).im =
          (oneStepEstimator U f X n ω).im - θ.im by simp] at him
      linarith [(abs_le.mp him).1, hr_lt_im]
    have hrem := norm_mobiusToDisc_sub_deriv_mul_le α θ (mem_closedUHP_iff.mpr hZ_im)
    have hmob_θ : mobiusToDisc α (θ : ℂ) = w := mobiusToDisc_mobiusFromDiscUHP α hw
    rw [hmob_θ] at hrem
    change ‖mobiusToDisc α (oneStepEstimator U f X n ω) - w -
        deriv (mobiusToDisc α) (θ : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))‖ ≤
      K * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ *
        min 1 ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ at hrem
    have htri := norm_add_le
      (mobiusToDisc α (oneStepEstimator U f X n ω) - w -
        deriv (mobiusToDisc α) (θ : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ)))
      (deriv (mobiusToDisc α) (θ : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ)))
    rw [sub_add_cancel, norm_mul] at htri
    change ‖mobiusToDisc α (oneStepEstimator U f X n ω) - w‖ ≤
      ‖mobiusToDisc α (oneStepEstimator U f X n ω) - w -
        deriv (mobiusToDisc α) (θ : ℂ) * (oneStepEstimator U f X n ω - (θ : ℂ))‖ +
      L * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ at htri
    have hmin_le : min 1 ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ≤ r ε :=
      (min_le_right _ _).trans hnot
    have hbound1 : K * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ *
        min 1 ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ≤ K * r ε * r ε := by
      have hk1 : K * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ≤ K * r ε :=
        mul_le_mul_of_nonneg_left hnot hK_pos.le
      exact mul_le_mul hk1 hmin_le (le_min zero_le_one (norm_nonneg _)) (by positivity)
    have hbound2 : L * ‖oneStepEstimator U f X n ω - (θ : ℂ)‖ ≤ L * r ε :=
      mul_le_mul_of_nonneg_left hnot hL_pos.le
    have hlt_eps : L * r ε + K * r ε * r ε < ε := by
      have h1 : K * r ε * r ε < K * (ε / L) * r ε :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hr_lt_div hK_pos) (hr_pos hε_pos)
      have heq : L * r ε + K * (ε / L) * r ε = (L + (K / L) * ε) * r ε := by ring
      have heq2 : (L + (K / L) * ε) * r ε = ε := by
        dsimp [r]
        have hne : L + K / L * ε ≠ 0 := by positivity
        field_simp [hne]
      linarith
    have hω' : ε < ‖mobiusToDisc α (oneStepEstimator U f X n ω) - w‖ := by
      change ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖ at hω
      rw [circularOneStepEstimator_apply] at hω
      exact hω
    linarith only [htri, hrem, hbound1, hbound2, hlt_eps, hω']
  have hsub_What : {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖} ⊆
      {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} := by
    intro ω hω
    by_contra hnot
    rw [mem_ofPred_eq, not_lt] at hnot
    have hclamp : uhpClamp (oneStepEstimator U f X n ω) = oneStepEstimator U f X n ω :=
      uhpClamp_eq_self_of_norm_sub_le θ (hnot.trans hr_lt_im.le)
    have hW_eq : clampedCircularOneStep α U f Xtilde n ω =
        circularOneStepEstimator α U f Xtilde n ω := by
      rw [clampedCircularOneStep_apply, circularOneStepEstimator_apply]
      change mobiusToDisc α (uhpClamp (oneStepEstimator U f X n ω)) =
        mobiusToDisc α (oneStepEstimator U f X n ω)
      rw [hclamp]
    have hω' : ω ∈ {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖} := by
      change ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖ at hω
      change ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖
      rwa [← hW_eq]
    exact absurd (hsub_W hω') (not_lt.mpr hnot)
  have hW_pos : 0 < P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖} :=
    circularOneStepEstimator_tail_prob_pos α hf hw hn hε_pos.le hε_lt_1w hind hlaw
  have hWhat_pos : 0 < P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖} :=
    clampedCircularOneStep_tail_prob_pos α hf hw hn hε_pos.le hε_lt_1w hind hlaw
  have hZ_pos : 0 < P.real {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖} :=
    oneStepEstimator_tail_prob_pos hf θ hn (hr_pos hε_pos).le hind_X hlaw_X
  have hlog_W : Real.log (P.real {ω | ε < ‖circularOneStepEstimator α U f Xtilde n ω - w‖}) ≤
      Real.log (P.real {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) :=
    Real.log_le_log hW_pos (measureReal_mono hsub_W)
  have hlog_What : Real.log (P.real {ω | ε < ‖clampedCircularOneStep α U f Xtilde n ω - w‖}) ≤
      Real.log (P.real {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) :=
    Real.log_le_log hWhat_pos (measureReal_mono hsub_What)
  have hrhs_lt :
      Real.log (P.real {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w) < -1 + η := by
    have heq : Real.log (P.real {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
          ((n : ℝ) * circularBahadurSlopeReal ε w) =
        (Real.log (P.real {ω | r ε < ‖oneStepEstimator U f X n ω - (θ : ℂ)‖}) /
            ((n : ℝ) * bahadurSlopeReal (r ε) θ)) *
          (bahadurSlopeReal (r ε) θ / circularBahadurSlopeReal ε w) := by
      field_simp [hn_pos.ne', hcb_pos.ne', hb_pos.ne']
    rw [heq]
    exact (mul_lt_mul_of_pos_right h1s_ratio hq_pos).trans hprod_lt
  exact ⟨(div_le_div_of_nonneg_right hlog_W hncb_pos.le).trans_lt hrhs_lt,
    (div_le_div_of_nonneg_right hlog_What hncb_pos.le).trans_lt hrhs_lt⟩

end Papers.arxiv_2104_06112
