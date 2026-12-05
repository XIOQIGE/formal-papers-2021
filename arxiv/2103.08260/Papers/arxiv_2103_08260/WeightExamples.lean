module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter I. Kogut, Olha P. Kupenko, Günter
   Leugering, "On Boundary Exact Controllability of One-Dimensional Wave Equations with Weak and
   Strong Interior Degeneration", arXiv:2103.08260, https://arxiv.org/abs/2103.08260, DOI:
   https://doi.org/10.1002/mma.7811. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_08260.Weights

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Concrete Degenerate Weights and Sharpness of the Order Bound

This module constructs concrete interior-degenerate weight functions satisfying `(i)`–`(iii)` and
`(0.0a)`–`(0.0b)` of `arXiv:2103.08260`, together with the borderline counterexample for
Proposition `Prop 1.0a`.

## Main declarations

* `Papers.«arxiv-2103.08260».DegenerateWeight.smul`: positive scalar rescaling `k * a` preserving
  all weight hypotheses and degeneracy orders `μ_{i,a}`, `κ_{i,a}`.
* `Papers.«arxiv-2103.08260».powerWeight`: two-sided power weight `(1.0.01)` with
  `a(x) = (1 - x)^(2p₁)` on `[c, 1]` and `(x - 1)^(2p₂)` on `(1, d]` (`0 < p₁, p₂ < 1`),
  having `μ_{1,a} = 2p₁`, `μ_{2,a} = 2p₂`, and `κ_{1,a} = κ_{2,a} = 1`.
* `Papers.«arxiv-2103.08260».symmPowerWeight`: symmetric power weight `a(x) = |x - 1|^p`
  (`0 < p < 2`) used in Example `Ex 4.1` and strong-degeneration examples (`p = 7/4`, `4/3`).
* `Papers.«arxiv-2103.08260».logBorderlineWeight`: explicit borderline weight
  `a(x) = (x - 1)^2 (2 - \ln |x - 1|)^2` on `[0, 2]` satisfying all assumptions `(i)`–`(iii)`
  and `(0.0a)`–`(0.0b)` with `μ_{1,a} = μ_{2,a} = 2`, disproving the strict upper bound
  `μ_{i,a} < 2` claimed in `Prop 1.0a`.

## Source correspondence

* `main.tex`:
  * Example `(1.0.01)` (lines 75–89): `powerWeight`.
  * Proposition `\label{Prop 1.0a}` (`(1.0.4a)`, lines 218–291): refutation of strict `< 2` via
    `logBorderlineWeight` and `exists_degenerateWeight_mu_eq_two`.
  * Proof rescaling `â = k a` (lines 229–235): `DegenerateWeight.smul`.

## Formalization notes

* `Prop 1.0a` (`(1.0.4a)`, `main.tex:218-291`) asserts `0 < μ_{1,a} < 2` and `0 < μ_{2,a} < 2`
  under hypotheses `(i)`–`(iii)` and `(0.0a)`–`(0.0b)`. The weight `logBorderlineWeight` satisfies
  all of those hypotheses on `[0, 2]` and achieves `μ_{1,a} = μ_{2,a} = 2`
  (`not_forall_mu_lt_two`).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_08260

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Shared helpers for unboundedness in `L^∞` and pointwise positivity -/

private lemma not_memLp_top_of_unboundedOn {D : SpatialDomain} {F : ℝ → ℝ}
    (hF : ContinuousOn F (Ioo D.c 1)) (hunb : ∀ M : ℝ, ∃ x ∈ Ioo D.c 1, M < |F x|) :
    ¬ MemLp F ⊤ (volume.restrict D.omega) := by
  intro hmem
  have hlt : eLpNormEssSup F (volume.restrict D.omega) < ⊤ := by
    rw [← eLpNorm_exponent_top hmem.aestronglyMeasurable]
    exact hmem.eLpNorm_lt_top
  let M : ℝ := (eLpNormEssSup F (volume.restrict D.omega)).toReal
  obtain ⟨x, hx, hMx⟩ := hunb M
  let U : Set ℝ := Ioo D.c 1 ∩ F ⁻¹' {y | M < |y|}
  have hUopen : IsOpen U :=
    hF.isOpen_inter_preimage isOpen_Ioo (isOpen_lt continuous_const continuous_abs)
  have hUne : U.Nonempty := ⟨x, hx, hMx⟩
  have hpos : 0 < volume U := hUopen.measure_pos volume hUne
  have hae : ∀ᵐ y ∂volume.restrict (Ioo D.c 1), |F y| ≤ M := by
    have hle : ∀ᵐ y ∂volume.restrict D.omega,
        ‖F y‖ₑ ≤ eLpNormEssSup F (volume.restrict D.omega) := ae_le_eLpNormEssSup
    have hres := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right D.one_lt_hd.le) le_rfl) hle
    filter_upwards [hres] with y hy
    have h1 := ENNReal.toReal_mono hlt.ne hy
    rwa [eNorm_eq_nnNorm, ENNReal.coe_toReal, coe_nnNorm, Real.norm_eq_abs] at h1
  have hzero : volume U = 0 := by
    rw [ae_restrict_iff' measurableSet_Ioo, ae_iff] at hae
    have hsub : U ⊆ {y | ¬ (y ∈ Ioo D.c 1 → |F y| ≤ M)} := fun y hy ↦ by
      simp only [mem_ofPred_eq, not_forall, not_le]
      exact ⟨hy.1, hy.2⟩
    exact measure_mono_null hsub hae
  exact hpos.ne' hzero

private lemma inv_memLp_top_of_abs_ge {D : SpatialDomain} {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hF_meas : AEStronglyMeasurable (fun x ↦ (F x)⁻¹) (volume.restrict D.omega))
    (hleft : ∀ x ∈ Ioo D.c 1, c ≤ |F x|) (hright : ∀ x ∈ Ioo 1 D.d, c ≤ |F x|) :
    MemLp (fun x ↦ (F x)⁻¹) ⊤ (volume.restrict D.omega) := by
  refine memLp_top_of_bound hF_meas c⁻¹ ?_
  have hsplit : ∀ᵐ x ∂volume.restrict D.omega, x ∈ D.omega0 := by
    rw [SpatialDomain.omega_def, ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [volume.ae_ne (1 : ℝ)] with x hx hmem
    exact ⟨hmem, hx⟩
  filter_upwards [hsplit] with x hx
  have hge : c ≤ |F x| := by
    rcases lt_trichotomy x 1 with h | rfl | h
    · exact hleft x ⟨hx.1.1, h⟩
    · exact False.elim (hx.2 rfl)
    · exact hright x ⟨h, hx.1.2⟩
  rw [Real.norm_eq_abs, abs_inv]
  exact inv_anti₀ hc hge

private lemma ae_ne_zero_of_abs_ge {D : SpatialDomain} {F : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hleft : ∀ x ∈ Ioo D.c 1, c ≤ |F x|) (hright : ∀ x ∈ Ioo 1 D.d, c ≤ |F x|) :
    ∀ᵐ x ∂volume.restrict D.omega, F x ≠ 0 := by
  rw [SpatialDomain.omega_def, ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [volume.ae_ne (1 : ℝ)] with x hx hmem h0
  have hge : c ≤ |F x| := by
    rcases lt_trichotomy x 1 with h | rfl | h
    · exact hleft x ⟨hmem.1, h⟩
    · exact False.elim (hx rfl)
    · exact hright x ⟨h, hmem.2⟩
  rw [h0, abs_zero] at hge
  linarith

/-! ### Positive scalar rescaling of DegenerateWeight (`â = k a`) -/

namespace DegenerateWeight

private lemma leftWeightRatio_const_mul {D : SpatialDomain} (W : DegenerateWeight D) {k : ℝ}
    (hk : 0 < k) {x : ℝ} (hx : x ∈ D.omega1) :
    leftWeightRatio D (fun y ↦ k * W.a y) x = leftWeightRatio D W.a x := by
  simp only [leftWeightRatio_def, weightDeriv_def, derivWithin_const_mul_field k,
    abs_mul, abs_of_pos hk]
  have ha : W.a x ≠ 0 := (W.a_pos x (D.omega1_subset_omegaClosure hx) hx.2.ne).ne'
  field_simp

private lemma rightWeightRatio_const_mul {D : SpatialDomain} (W : DegenerateWeight D) {k : ℝ}
    (hk : 0 < k) {x : ℝ} (hx : x ∈ D.omega2) :
    rightWeightRatio D (fun y ↦ k * W.a y) x = rightWeightRatio D W.a x := by
  simp only [rightWeightRatio_def, weightDeriv_def, derivWithin_const_mul_field k,
    abs_mul, abs_of_pos hk]
  have ha : W.a x ≠ 0 := (W.a_pos x (D.omega2_subset_omegaClosure hx) hx.1.ne').ne'
  field_simp

private lemma image_leftWeightRatio_const_mul {D : SpatialDomain} (W : DegenerateWeight D) {k : ℝ}
    (hk : 0 < k) {s : Set ℝ} (hs : s ⊆ D.omega1) :
    leftWeightRatio D (fun y ↦ k * W.a y) '' s = leftWeightRatio D W.a '' s := by
  ext y
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
  · exact (W.leftWeightRatio_const_mul hk (hs hx)).symm
  · exact W.leftWeightRatio_const_mul hk (hs hx)

private lemma image_rightWeightRatio_const_mul {D : SpatialDomain} (W : DegenerateWeight D) {k : ℝ}
    (hk : 0 < k) {s : Set ℝ} (hs : s ⊆ D.omega2) :
    rightWeightRatio D (fun y ↦ k * W.a y) '' s = rightWeightRatio D W.a '' s := by
  ext y
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> refine ⟨x, hx, ?_⟩
  · exact (W.rightWeightRatio_const_mul hk (hs hx)).symm
  · exact W.rightWeightRatio_const_mul hk (hs hx)

/-- Positive scalar rescaling `k * a` of a degenerate weight (`main.tex:229-235`). -/
@[expose] def smul {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) :
    DegenerateWeight D where
  a x := k * W.a x
  x1Star := W.x1Star
  x2Star := W.x2Star
  hx1Star := W.hx1Star
  hx2Star := W.hx2Star
  a_one := by rw [W.a_one, mul_zero]
  a_pos x hx hx1 := mul_pos hk (W.a_pos x hx hx1)
  a_antitone x hx y hy hxy := mul_le_mul_of_nonneg_left (W.a_antitone hx hy hxy) hk.le
  a_monotone x hx y hy hxy := mul_le_mul_of_nonneg_left (W.a_monotone hx hy hxy) hk.le
  a_continuousOn := continuousOn_const.mul W.a_continuousOn
  a_contDiff_left := by exact contDiffOn_const.mul W.a_contDiff_left
  a_contDiff_right := by exact contDiffOn_const.mul W.a_contDiff_right
  leftRatio_bdd := by
    rw [W.image_leftWeightRatio_const_mul hk (Ico_subset_Ico_left W.hx1Star.1)]
    exact W.leftRatio_bdd
  leftRatio_tendsto := by
    have heq : (fun x ↦ leftWeightRatio D (fun y ↦ k * W.a y) x) =ᶠ[𝓝[<] 1]
        leftWeightRatio D W.a := by
      filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
      exact W.leftWeightRatio_const_mul hk ⟨hx.1.le, hx.2⟩
    rw [W.image_leftWeightRatio_const_mul hk (Ico_subset_Ico_left W.hx1Star.1)]
    exact W.leftRatio_tendsto.congr' heq.symm
  leftRatio_pos := by
    rw [W.image_leftWeightRatio_const_mul hk (Ico_subset_Ico_left W.hx1Star.1)]
    exact W.leftRatio_pos
  rightRatio_bdd := by
    rw [W.image_rightWeightRatio_const_mul hk (Ioc_subset_Ioc_right W.hx2Star.2)]
    exact W.rightRatio_bdd
  rightRatio_tendsto := by
    have heq : (fun x ↦ rightWeightRatio D (fun y ↦ k * W.a y) x) =ᶠ[𝓝[>] 1]
        rightWeightRatio D W.a := by
      filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
      exact W.rightWeightRatio_const_mul hk ⟨hx.1, hx.2.le⟩
    rw [W.image_rightWeightRatio_const_mul hk (Ioc_subset_Ioc_right W.hx2Star.2)]
    exact W.rightRatio_tendsto.congr' heq.symm
  rightRatio_pos := by
    rw [W.image_rightWeightRatio_const_mul hk (Ioc_subset_Ioc_right W.hx2Star.2)]
    exact W.rightRatio_pos
  sqrt_deriv_not_memLp_top := by
    intro hmem
    apply W.sqrt_deriv_not_memLp_top
    have hfun : (fun x ↦ deriv (fun y ↦ Real.sqrt (k * W.a y)) x) =
        fun x ↦ Real.sqrt k * deriv (fun y ↦ Real.sqrt (W.a y)) x := by
      ext x
      simp only [Real.sqrt_mul hk.le, deriv_const_mul_field]
    rw [hfun] at hmem
    refine (hmem.const_smul (Real.sqrt k)⁻¹).ae_eq (Eventually.of_forall fun x ↦ ?_)
    simp [smul_eq_mul, (Real.sqrt_pos.mpr hk).ne']
  sqrt_deriv_ae_ne_zero := by
    filter_upwards [W.sqrt_deriv_ae_ne_zero] with x hx
    simp only [Real.sqrt_mul hk.le, deriv_const_mul_field]
    exact mul_ne_zero (Real.sqrt_pos.mpr hk).ne' hx
  sqrt_deriv_inv_memLp_top := by
    have hfun : (fun x ↦ (deriv (fun y ↦ Real.sqrt (k * W.a y)) x)⁻¹) =
        fun x ↦ (Real.sqrt k)⁻¹ * (deriv (fun y ↦ Real.sqrt (W.a y)) x)⁻¹ := by
      ext x
      simp only [Real.sqrt_mul hk.le, deriv_const_mul_field, mul_inv]
    rw [hfun]
    exact W.sqrt_deriv_inv_memLp_top.const_smul (Real.sqrt k)⁻¹

@[simp]
lemma smul_a {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) (x : ℝ) :
    (W.smul k hk).a x = k * W.a x := rfl

@[simp]
lemma smul_x1Star {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) :
    (W.smul k hk).x1Star = W.x1Star := rfl

@[simp]
lemma smul_x2Star {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) :
    (W.smul k hk).x2Star = W.x2Star := rfl

@[simp]
lemma smul_mu1 {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) :
    (W.smul k hk).mu1 = W.mu1 := by
  simp only [mu1_def, smul_x1Star]
  change sSup (leftWeightRatio D (fun y ↦ k * W.a y) '' Ico W.x1Star 1) = W.mu1
  rw [W.image_leftWeightRatio_const_mul hk (Ico_subset_Ico_left W.hx1Star.1)]
  rfl

@[simp]
lemma smul_mu2 {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) :
    (W.smul k hk).mu2 = W.mu2 := by
  simp only [mu2_def, smul_x2Star]
  change sSup (rightWeightRatio D (fun y ↦ k * W.a y) '' Ioc 1 W.x2Star) = W.mu2
  rw [W.image_rightWeightRatio_const_mul hk (Ioc_subset_Ioc_right W.hx2Star.2)]
  rfl

@[simp]
lemma smul_kappa1 {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) :
    (W.smul k hk).kappa1 = W.kappa1 := by
  simp only [kappa1_def, smul_mu1]
  change sSup (leftWeightRatio D (fun y ↦ k * W.a y) '' D.omega1) / W.mu1 = W.kappa1
  rw [W.image_leftWeightRatio_const_mul hk le_rfl]
  rfl

@[simp]
lemma smul_kappa2 {D : SpatialDomain} (W : DegenerateWeight D) (k : ℝ) (hk : 0 < k) :
    (W.smul k hk).kappa2 = W.kappa2 := by
  simp only [kappa2_def, smul_mu2]
  change sSup (rightWeightRatio D (fun y ↦ k * W.a y) '' D.omega2) / W.mu2 = W.kappa2
  rw [W.image_rightWeightRatio_const_mul hk le_rfl]
  rfl

end DegenerateWeight

/-! ### Example `(1.0.01)`: two-sided power weight -/

/-- Piecewise power weight function `(1 - x)^(2p₁)` for `x ≤ 1` and `(x - 1)^(2p₂)` for `1 < x`
from Example `(1.0.01)`. -/
@[expose] def powerWeightFun (p₁ p₂ x : ℝ) : ℝ :=
  if x ≤ 1 then (1 - x) ^ (2 * p₁) else (x - 1) ^ (2 * p₂)

lemma powerWeightFun_def (p₁ p₂ x : ℝ) :
    powerWeightFun p₁ p₂ x = if x ≤ 1 then (1 - x) ^ (2 * p₁) else (x - 1) ^ (2 * p₂) := rfl

lemma powerWeightFun_of_le {p₁ p₂ x : ℝ} (hx : x ≤ 1) :
    powerWeightFun p₁ p₂ x = (1 - x) ^ (2 * p₁) := by
  simp [powerWeightFun_def, hx]

lemma powerWeightFun_of_gt {p₁ p₂ x : ℝ} (hx : 1 < x) :
    powerWeightFun p₁ p₂ x = (x - 1) ^ (2 * p₂) := by
  simp [powerWeightFun_def, hx.not_ge]

lemma continuous_powerWeightFun {p₁ p₂ : ℝ} (hp₁ : 0 < p₁) (hp₂ : 0 < p₂) :
    Continuous (powerWeightFun p₁ p₂) := by
  have h1 : Continuous fun x : ℝ ↦ (1 - x) ^ (2 * p₁) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by linarith)
  have h2 : Continuous fun x : ℝ ↦ (x - 1) ^ (2 * p₂) :=
    (continuous_id.sub continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
  change Continuous fun x ↦ if x ≤ 1 then (1 - x) ^ (2 * p₁) else (x - 1) ^ (2 * p₂)
  refine Continuous.if_le h1 h2 continuous_id continuous_const fun x hx ↦ ?_
  subst hx
  simp [Real.zero_rpow (by linarith : 2 * p₁ ≠ 0), Real.zero_rpow (by linarith : 2 * p₂ ≠ 0)]

private lemma powerWeightFun_contDiffOn_left {p₁ p₂ : ℝ} (a b : ℝ) (hb : b < 1) :
    ContDiffOn ℝ 1 (powerWeightFun p₁ p₂) (Ico a b) := by
  have heq : EqOn (powerWeightFun p₁ p₂) (fun x ↦ (1 - x) ^ (2 * p₁)) (Iio 1) :=
    fun x hx ↦ powerWeightFun_of_le hx.le
  have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ (1 - x) ^ (2 * p₁)) (Iio 1) :=
    (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun x hx ↦ (sub_pos.2 hx).ne'
  exact (hcd.congr heq).mono (Ico_subset_Iio_self.trans (Iio_subset_Iio hb.le))

private lemma powerWeightFun_contDiffOn_right {p₁ p₂ : ℝ} (a b : ℝ) (ha : 1 < a) :
    ContDiffOn ℝ 1 (powerWeightFun p₁ p₂) (Ioc a b) := by
  have heq : EqOn (powerWeightFun p₁ p₂) (fun x ↦ (x - 1) ^ (2 * p₂)) (Ioi 1) :=
    fun x hx ↦ powerWeightFun_of_gt hx
  have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ (x - 1) ^ (2 * p₂)) (Ioi 1) :=
    (contDiffOn_id.sub contDiffOn_const).rpow_const_of_ne fun x hx ↦ (sub_pos.2 hx).ne'
  exact (hcd.congr heq).mono ((Ioc_subset_Ioi_self).trans (Ioi_subset_Ioi ha.le))

private lemma hasDerivAt_powerWeightFun_left {p₁ p₂ x : ℝ} (hx : x < 1) :
    HasDerivAt (powerWeightFun p₁ p₂) (-2 * p₁ * (1 - x) ^ (2 * p₁ - 1)) x := by
  have heq : powerWeightFun p₁ p₂ =ᶠ[𝓝 x] fun y ↦ (1 - y) ^ (2 * p₁) := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact powerWeightFun_of_le hy.le
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hpow := (Real.hasDerivAt_rpow_const (p := 2 * p₁) (Or.inl (sub_pos.2 hx).ne')).comp x hlin
  refine (hpow.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

private lemma hasDerivAt_powerWeightFun_right {p₁ p₂ x : ℝ} (hx : 1 < x) :
    HasDerivAt (powerWeightFun p₁ p₂) (2 * p₂ * (x - 1) ^ (2 * p₂ - 1)) x := by
  have heq : powerWeightFun p₁ p₂ =ᶠ[𝓝 x] fun y ↦ (y - 1) ^ (2 * p₂) := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact powerWeightFun_of_gt hy
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hpow := (Real.hasDerivAt_rpow_const (p := 2 * p₂) (Or.inl (sub_pos.2 hx).ne')).comp x hlin
  refine (hpow.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

private lemma leftWeightRatio_powerWeightFun {D : SpatialDomain} {p₁ p₂ : ℝ} (hp₁ : 0 < p₁)
    {x : ℝ} (hx : x ∈ D.omega1) :
    leftWeightRatio D (powerWeightFun p₁ p₂) x = 2 * p₁ := by
  have hd := (hasDerivAt_powerWeightFun_left (p₁ := p₁) (p₂ := p₂) hx.2).hasDerivWithinAt
    (s := D.omegaClosure)
  have hu : UniqueDiffWithinAt ℝ D.omegaClosure x :=
    uniqueDiffOn_Icc D.c_lt_d x (D.omega1_subset_omegaClosure hx)
  have hdw : weightDeriv D (powerWeightFun p₁ p₂) x = -2 * p₁ * (1 - x) ^ (2 * p₁ - 1) := by
    rw [weightDeriv_def, hd.derivWithin hu]
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  rw [leftWeightRatio_def, hdw, powerWeightFun_of_le hx.2.le]
  have habs : |-2 * p₁ * (1 - x) ^ (2 * p₁ - 1)| = 2 * p₁ * (1 - x) ^ (2 * p₁ - 1) := by
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.rpow_nonneg h1x.le _))]
    ring
  rw [habs]
  have hpow : (1 - x) ^ (2 * p₁) = (1 - x) * (1 - x) ^ (2 * p₁ - 1) := by
    rw [← Real.rpow_one_add' h1x.le (by linarith)]
    congr 1; ring
  have hne : (1 - x) ^ (2 * p₁ - 1) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
  have h1xne : 1 - x ≠ 0 := h1x.ne'
  rw [hpow]
  field_simp

private lemma rightWeightRatio_powerWeightFun {D : SpatialDomain} {p₁ p₂ : ℝ} (hp₂ : 0 < p₂)
    {x : ℝ} (hx : x ∈ D.omega2) :
    rightWeightRatio D (powerWeightFun p₁ p₂) x = 2 * p₂ := by
  have hd := (hasDerivAt_powerWeightFun_right (p₁ := p₁) (p₂ := p₂) hx.1).hasDerivWithinAt
    (s := D.omegaClosure)
  have hu : UniqueDiffWithinAt ℝ D.omegaClosure x :=
    uniqueDiffOn_Icc D.c_lt_d x (D.omega2_subset_omegaClosure hx)
  have hdw : weightDeriv D (powerWeightFun p₁ p₂) x = 2 * p₂ * (x - 1) ^ (2 * p₂ - 1) := by
    rw [weightDeriv_def, hd.derivWithin hu]
  have h1x : 0 < x - 1 := sub_pos.2 hx.1
  rw [rightWeightRatio_def, hdw, powerWeightFun_of_gt hx.1]
  have habs : |2 * p₂ * (x - 1) ^ (2 * p₂ - 1)| = 2 * p₂ * (x - 1) ^ (2 * p₂ - 1) :=
    abs_of_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg h1x.le _))
  rw [habs]
  have hpow : (x - 1) ^ (2 * p₂) = (x - 1) * (x - 1) ^ (2 * p₂ - 1) := by
    rw [← Real.rpow_one_add' h1x.le (by linarith)]
    congr 1; ring
  have hne : (x - 1) ^ (2 * p₂ - 1) ≠ 0 := (Real.rpow_pos_of_pos h1x _).ne'
  have h1xne : x - 1 ≠ 0 := h1x.ne'
  rw [hpow]
  field_simp

private lemma hasDerivAt_sqrt_powerWeightFun_left {p₁ p₂ x : ℝ} (hx : x < 1) :
    HasDerivAt (fun y ↦ Real.sqrt (powerWeightFun p₁ p₂ y)) (-p₁ * (1 - x) ^ (p₁ - 1)) x := by
  have heq : (fun y ↦ Real.sqrt (powerWeightFun p₁ p₂ y)) =ᶠ[𝓝 x] fun y ↦ (1 - y) ^ p₁ := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    rw [powerWeightFun_of_le hy.le, show (2 * p₁ : ℝ) = p₁ * 2 by ring,
      Real.rpow_mul (sub_nonneg.2 hy.le), Real.rpow_two,
      Real.sqrt_sq (Real.rpow_nonneg (sub_nonneg.2 hy.le) _)]
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hpow := (Real.hasDerivAt_rpow_const (p := p₁) (Or.inl (sub_pos.2 hx).ne')).comp x hlin
  refine (hpow.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

private lemma hasDerivAt_sqrt_powerWeightFun_right {p₁ p₂ x : ℝ} (hx : 1 < x) :
    HasDerivAt (fun y ↦ Real.sqrt (powerWeightFun p₁ p₂ y)) (p₂ * (x - 1) ^ (p₂ - 1)) x := by
  have heq : (fun y ↦ Real.sqrt (powerWeightFun p₁ p₂ y)) =ᶠ[𝓝 x] fun y ↦ (y - 1) ^ p₂ := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    rw [powerWeightFun_of_gt hy, show (2 * p₂ : ℝ) = p₂ * 2 by ring,
      Real.rpow_mul (sub_nonneg.2 hy.le), Real.rpow_two,
      Real.sqrt_sq (Real.rpow_nonneg (sub_nonneg.2 hy.le) _)]
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hpow := (Real.hasDerivAt_rpow_const (p := p₂) (Or.inl (sub_pos.2 hx).ne')).comp x hlin
  refine (hpow.congr_of_eventuallyEq heq).congr_deriv ?_
  ring

/-- Example `(1.0.01)`: `powerWeight D p₁ p₂` with `a(x) = (1 - x)^(2p₁)` on `[c, 1]` and
`(x - 1)^(2p₂)` on `(1, d]`, for `0 < p₁ < 1` and `0 < p₂ < 1`. -/
@[expose] def powerWeight (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) : DegenerateWeight D where
  a := powerWeightFun p₁ p₂
  x1Star := D.c
  x2Star := D.d
  hx1Star := ⟨le_rfl, D.hc_lt_one⟩
  hx2Star := ⟨D.one_lt_hd, le_rfl⟩
  a_one := by simp [powerWeightFun_of_le le_rfl, Real.zero_rpow (by linarith : 2 * p₁ ≠ 0)]
  a_pos x _ hx1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · rw [powerWeightFun_of_le h.le]
      exact Real.rpow_pos_of_pos (sub_pos.2 h) _
    · rw [powerWeightFun_of_gt h]
      exact Real.rpow_pos_of_pos (sub_pos.2 h) _
  a_antitone x hx y hy hxy := by
    rw [powerWeightFun_of_le hx.2, powerWeightFun_of_le hy.2]
    exact Real.rpow_le_rpow (sub_nonneg.2 hy.2) (by linarith) (by linarith)
  a_monotone x hx y hy hxy := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx1
    · rw [powerWeightFun_of_le le_rfl, sub_self, Real.zero_rpow (by linarith : 2 * p₁ ≠ 0)]
      rcases eq_or_lt_of_le hy.1 with rfl | hy1
      · rw [powerWeightFun_of_le le_rfl, sub_self, Real.zero_rpow (by linarith : 2 * p₁ ≠ 0)]
      · rw [powerWeightFun_of_gt hy1]
        exact Real.rpow_nonneg (sub_nonneg.2 hy1.le) _
    · rw [powerWeightFun_of_gt hx1, powerWeightFun_of_gt (hx1.trans_le hxy)]
      exact Real.rpow_le_rpow (sub_nonneg.2 hx1.le) (by linarith) (by linarith)
  a_continuousOn := (continuous_powerWeightFun hp₁0 hp₂0).continuousOn
  a_contDiff_left := by
    have heq : EqOn (powerWeightFun p₁ p₂) (fun x ↦ (1 - x) ^ (2 * p₁)) (Iio 1) :=
      fun x hx ↦ powerWeightFun_of_le hx.le
    have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ (1 - x) ^ (2 * p₁)) (Iio 1) :=
      (contDiffOn_const.sub contDiffOn_id).rpow_const_of_ne fun x hx ↦ (sub_pos.2 hx).ne'
    exact (hcd.congr heq).mono (fun _ hx ↦ hx.2)
  a_contDiff_right := by
    have heq : EqOn (powerWeightFun p₁ p₂) (fun x ↦ (x - 1) ^ (2 * p₂)) (Ioi 1) :=
      fun x hx ↦ powerWeightFun_of_gt hx
    have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ (x - 1) ^ (2 * p₂)) (Ioi 1) :=
      (contDiffOn_id.sub contDiffOn_const).rpow_const_of_ne fun x hx ↦ (sub_pos.2 hx).ne'
    exact (hcd.congr heq).mono (fun _ hx ↦ hx.1)
  leftRatio_bdd := by
    refine ⟨2 * p₁, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact (leftWeightRatio_powerWeightFun hp₁0 hx).le
  leftRatio_tendsto := by
    have himg : leftWeightRatio D (powerWeightFun p₁ p₂) '' Ico D.c 1 = {2 * p₁} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_singleton_iff.2 (leftWeightRatio_powerWeightFun hp₁0 hx)
      · rintro rfl
        exact ⟨D.c, ⟨le_rfl, D.hc_lt_one⟩,
          leftWeightRatio_powerWeightFun hp₁0 ⟨le_rfl, D.hc_lt_one⟩⟩
    rw [himg, csSup_singleton]
    have hev : leftWeightRatio D (powerWeightFun p₁ p₂) =ᶠ[𝓝[<] 1] fun _ ↦ 2 * p₁ := by
      filter_upwards [Ioo_mem_nhdsLT D.hc_lt_one] with x hx
      exact leftWeightRatio_powerWeightFun hp₁0 ⟨hx.1.le, hx.2⟩
    exact tendsto_const_nhds.congr' hev.symm
  leftRatio_pos := by
    have himg : leftWeightRatio D (powerWeightFun p₁ p₂) '' Ico D.c 1 = {2 * p₁} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_singleton_iff.2 (leftWeightRatio_powerWeightFun hp₁0 hx)
      · rintro rfl
        exact ⟨D.c, ⟨le_rfl, D.hc_lt_one⟩,
          leftWeightRatio_powerWeightFun hp₁0 ⟨le_rfl, D.hc_lt_one⟩⟩
    rw [himg, csSup_singleton]
    positivity
  rightRatio_bdd := by
    refine ⟨2 * p₂, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact (rightWeightRatio_powerWeightFun hp₂0 hx).le
  rightRatio_tendsto := by
    have himg : rightWeightRatio D (powerWeightFun p₁ p₂) '' Ioc 1 D.d = {2 * p₂} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_singleton_iff.2 (rightWeightRatio_powerWeightFun hp₂0 hx)
      · rintro rfl
        exact ⟨D.d, ⟨D.one_lt_hd, le_rfl⟩,
          rightWeightRatio_powerWeightFun hp₂0 ⟨D.one_lt_hd, le_rfl⟩⟩
    rw [himg, csSup_singleton]
    have hev : rightWeightRatio D (powerWeightFun p₁ p₂) =ᶠ[𝓝[>] 1] fun _ ↦ 2 * p₂ := by
      filter_upwards [Ioo_mem_nhdsGT D.one_lt_hd] with x hx
      exact rightWeightRatio_powerWeightFun hp₂0 ⟨hx.1, hx.2.le⟩
    exact tendsto_const_nhds.congr' hev.symm
  rightRatio_pos := by
    have himg : rightWeightRatio D (powerWeightFun p₁ p₂) '' Ioc 1 D.d = {2 * p₂} := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact mem_singleton_iff.2 (rightWeightRatio_powerWeightFun hp₂0 hx)
      · rintro rfl
        exact ⟨D.d, ⟨D.one_lt_hd, le_rfl⟩,
          rightWeightRatio_powerWeightFun hp₂0 ⟨D.one_lt_hd, le_rfl⟩⟩
    rw [himg, csSup_singleton]
    positivity
  sqrt_deriv_not_memLp_top := by
    have hcont : ContinuousOn (fun x ↦ deriv (fun y ↦ Real.sqrt (powerWeightFun p₁ p₂ y)) x)
        (Ioo D.c 1) := by
      have heq : EqOn (fun x ↦ deriv (fun y ↦ Real.sqrt (powerWeightFun p₁ p₂ y)) x)
          (fun x ↦ -p₁ * (1 - x) ^ (p₁ - 1)) (Ioo D.c 1) := fun x hx ↦
        (hasDerivAt_sqrt_powerWeightFun_left hx.2).deriv
      refine ContinuousOn.congr ?_ heq
      exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦
        Or.inl (sub_pos.2 hx.2).ne')
    refine not_memLp_top_of_unboundedOn hcont fun M ↦ ?_
    let q : ℝ := 1 - p₁
    have hq : 0 < q := sub_pos.2 hp₁1
    have h1c : 0 < 1 - D.c := sub_pos.2 D.hc_lt_one
    have hMpos : 0 < max M 0 + 1 := by positivity
    let t : ℝ := min ((1 - D.c) / 2) ((p₁ / (max M 0 + 1)) ^ q⁻¹ / 2)
    have ht0 : 0 < t := lt_min (by positivity) (by positivity)
    have ht1 : t < 1 - D.c := (min_le_left _ _).trans_lt (half_lt_self h1c)
    refine ⟨1 - t, ⟨by linarith, by linarith⟩, ?_⟩
    rw [(hasDerivAt_sqrt_powerWeightFun_left (by linarith)).deriv, show 1 - (1 - t) = t by ring,
      abs_mul, abs_neg, abs_of_pos hp₁0, abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
    have hpow_le : t ≤ (p₁ / (max M 0 + 1)) ^ q⁻¹ / 2 := min_le_right _ _
    have hbase : 0 < p₁ / (max M 0 + 1) := by positivity
    have hlt_base : t < (p₁ / (max M 0 + 1)) ^ q⁻¹ :=
      hpow_le.trans_lt (half_lt_self (Real.rpow_pos_of_pos hbase _))
    have htq : t ^ q < p₁ / (max M 0 + 1) := by
      have := Real.rpow_lt_rpow ht0.le hlt_base hq
      rwa [← Real.rpow_mul hbase.le, inv_mul_cancel₀ hq.ne', Real.rpow_one] at this
    rw [show p₁ - 1 = -q by ring, Real.rpow_neg ht0.le, ← div_eq_mul_inv,
      lt_div_iff₀ (Real.rpow_pos_of_pos ht0 q)]
    have hM : M < max M 0 + 1 := lt_of_le_of_lt (le_max_left M 0) (lt_add_one _)
    calc
      M * t ^ q < (max M 0 + 1) * t ^ q :=
        mul_lt_mul_of_pos_right hM (Real.rpow_pos_of_pos ht0 q)
      _ < (max M 0 + 1) * (p₁ / (max M 0 + 1)) :=
        mul_lt_mul_of_pos_left htq (by positivity)
      _ = p₁ := mul_div_cancel₀ _ (by positivity)
  sqrt_deriv_ae_ne_zero := by
    let c₀ : ℝ := min (p₁ * (1 - D.c) ^ (p₁ - 1)) (p₂ * (D.d - 1) ^ (p₂ - 1))
    have hc₀ : 0 < c₀ := lt_min
      (mul_pos hp₁0 (Real.rpow_pos_of_pos (sub_pos.2 D.hc_lt_one) _))
      (mul_pos hp₂0 (Real.rpow_pos_of_pos (sub_pos.2 D.one_lt_hd) _))
    refine ae_ne_zero_of_abs_ge hc₀ (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [(hasDerivAt_sqrt_powerWeightFun_left hx.2).deriv, abs_mul, abs_neg, abs_of_pos hp₁0,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.2 hx.2) _)]
      refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ?_ hp₁0.le)
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.2 hx.2) (by linarith [hx.1]) (by linarith)
    · rw [(hasDerivAt_sqrt_powerWeightFun_right hx.1).deriv, abs_mul, abs_of_pos hp₂0,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.2 hx.1) _)]
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ hp₂0.le)
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.2 hx.1) (by linarith [hx.2]) (by linarith)
  sqrt_deriv_inv_memLp_top := by
    let c₀ : ℝ := min (p₁ * (1 - D.c) ^ (p₁ - 1)) (p₂ * (D.d - 1) ^ (p₂ - 1))
    have hc₀ : 0 < c₀ := lt_min
      (mul_pos hp₁0 (Real.rpow_pos_of_pos (sub_pos.2 D.hc_lt_one) _))
      (mul_pos hp₂0 (Real.rpow_pos_of_pos (sub_pos.2 D.one_lt_hd) _))
    refine inv_memLp_top_of_abs_ge hc₀ (measurable_deriv _).inv.aestronglyMeasurable
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [(hasDerivAt_sqrt_powerWeightFun_left hx.2).deriv, abs_mul, abs_neg, abs_of_pos hp₁0,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.2 hx.2) _)]
      refine (min_le_left _ _).trans (mul_le_mul_of_nonneg_left ?_ hp₁0.le)
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.2 hx.2) (by linarith [hx.1]) (by linarith)
    · rw [(hasDerivAt_sqrt_powerWeightFun_right hx.1).deriv, abs_mul, abs_of_pos hp₂0,
        abs_of_pos (Real.rpow_pos_of_pos (sub_pos.2 hx.1) _)]
      refine (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ?_ hp₂0.le)
      exact Real.rpow_le_rpow_of_nonpos (sub_pos.2 hx.1) (by linarith [hx.2]) (by linarith)

@[simp]
lemma powerWeight_a (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) (x : ℝ) :
    (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).a x = powerWeightFun p₁ p₂ x := rfl

@[simp]
lemma powerWeight_x1Star (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).x1Star = D.c := rfl

@[simp]
lemma powerWeight_x2Star (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).x2Star = D.d := rfl

@[simp]
lemma powerWeight_mu1 (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).mu1 = 2 * p₁ := by
  rw [DegenerateWeight.mu1_def, powerWeight_x1Star]
  have himg : leftWeightRatio D (powerWeightFun p₁ p₂) '' Ico D.c 1 = {2 * p₁} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_singleton_iff.2 (leftWeightRatio_powerWeightFun hp₁0 hx)
    · rintro rfl
      exact ⟨D.c, ⟨le_rfl, D.hc_lt_one⟩, leftWeightRatio_powerWeightFun hp₁0 ⟨le_rfl, D.hc_lt_one⟩⟩
  rw [show leftWeightRatio D (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).a =
      leftWeightRatio D (powerWeightFun p₁ p₂) from rfl, himg, csSup_singleton]

@[simp]
lemma powerWeight_mu2 (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).mu2 = 2 * p₂ := by
  rw [DegenerateWeight.mu2_def, powerWeight_x2Star]
  have himg : rightWeightRatio D (powerWeightFun p₁ p₂) '' Ioc 1 D.d = {2 * p₂} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_singleton_iff.2 (rightWeightRatio_powerWeightFun hp₂0 hx)
    · rintro rfl
      exact ⟨D.d, ⟨D.one_lt_hd, le_rfl⟩,
        rightWeightRatio_powerWeightFun hp₂0 ⟨D.one_lt_hd, le_rfl⟩⟩
  rw [show rightWeightRatio D (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).a =
      rightWeightRatio D (powerWeightFun p₁ p₂) from rfl, himg, csSup_singleton]

@[simp]
lemma powerWeight_kappa1 (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).kappa1 = 1 := by
  rw [DegenerateWeight.kappa1_def, powerWeight_mu1]
  have himg : leftWeightRatio D (powerWeightFun p₁ p₂) '' D.omega1 = {2 * p₁} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_singleton_iff.2 (leftWeightRatio_powerWeightFun hp₁0 hx)
    · rintro rfl
      exact ⟨D.c, ⟨le_rfl, D.hc_lt_one⟩, leftWeightRatio_powerWeightFun hp₁0 ⟨le_rfl, D.hc_lt_one⟩⟩
  rw [show leftWeightRatio D (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).a =
      leftWeightRatio D (powerWeightFun p₁ p₂) from rfl, himg, csSup_singleton,
    div_self (by positivity)]

@[simp]
lemma powerWeight_kappa2 (D : SpatialDomain) (p₁ p₂ : ℝ) (hp₁0 : 0 < p₁) (hp₁1 : p₁ < 1)
    (hp₂0 : 0 < p₂) (hp₂1 : p₂ < 1) :
    (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).kappa2 = 1 := by
  rw [DegenerateWeight.kappa2_def, powerWeight_mu2]
  have himg : rightWeightRatio D (powerWeightFun p₁ p₂) '' D.omega2 = {2 * p₂} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact mem_singleton_iff.2 (rightWeightRatio_powerWeightFun hp₂0 hx)
    · rintro rfl
      exact ⟨D.d, ⟨D.one_lt_hd, le_rfl⟩,
        rightWeightRatio_powerWeightFun hp₂0 ⟨D.one_lt_hd, le_rfl⟩⟩
  rw [show rightWeightRatio D (powerWeight D p₁ p₂ hp₁0 hp₁1 hp₂0 hp₂1).a =
      rightWeightRatio D (powerWeightFun p₁ p₂) from rfl, himg, csSup_singleton,
    div_self (by positivity)]

/-- Symmetric power weight `a(x) = |x - 1|^p` for `0 < p < 2`, used in `Ex 4.1` and strong
degeneration examples. -/
@[expose] def symmPowerWeight (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    DegenerateWeight D :=
  powerWeight D (p / 2) (p / 2) (half_pos hp0) (by linarith) (half_pos hp0) (by linarith)

lemma symmPowerWeight_a (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) (x : ℝ) :
    (symmPowerWeight D p hp0 hp2).a x = |x - 1| ^ p := by
  dsimp only [symmPowerWeight]
  rw [powerWeight_a, powerWeightFun_def, show 2 * (p / 2) = p by ring]
  split_ifs with h
  · rw [abs_of_nonpos (sub_nonpos.2 h), neg_sub]
  · rw [abs_of_pos (sub_pos.2 (lt_of_not_ge h))]

@[simp]
lemma symmPowerWeight_x1Star (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    (symmPowerWeight D p hp0 hp2).x1Star = D.c := rfl

@[simp]
lemma symmPowerWeight_x2Star (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    (symmPowerWeight D p hp0 hp2).x2Star = D.d := rfl

@[simp]
lemma symmPowerWeight_mu1 (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    (symmPowerWeight D p hp0 hp2).mu1 = p := by
  dsimp only [symmPowerWeight]
  rw [powerWeight_mu1]
  ring

@[simp]
lemma symmPowerWeight_mu2 (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    (symmPowerWeight D p hp0 hp2).mu2 = p := by
  dsimp only [symmPowerWeight]
  rw [powerWeight_mu2]
  ring

@[simp]
lemma symmPowerWeight_kappa1 (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    (symmPowerWeight D p hp0 hp2).kappa1 = 1 :=
  powerWeight_kappa1 _ _ _ _ _ _ _

@[simp]
lemma symmPowerWeight_kappa2 (D : SpatialDomain) (p : ℝ) (hp0 : 0 < p) (hp2 : p < 2) :
    (symmPowerWeight D p hp0 hp2).kappa2 = 1 :=
  powerWeight_kappa2 _ _ _ _ _ _ _

/-! ### Borderline counterexample to Proposition 1.0a (`μ_{1,a} = μ_{2,a} = 2`) -/

/-- Borderline weight function `a(x) = (x - 1)^2 (2 - \ln |x - 1|)^2` (`0` at `x = 1`) on
`[0, 2]`, satisfying `(i)`–`(iii)` and `(0.0a)`–`(0.0b)` with `μ_{1,a} = μ_{2,a} = 2`. -/
@[expose] def logBorderlineFun (x : ℝ) : ℝ :=
  if x = 1 then 0 else (x - 1) ^ 2 * (2 - Real.log |x - 1|) ^ 2

lemma logBorderlineFun_def (x : ℝ) :
    logBorderlineFun x = if x = 1 then 0 else (x - 1) ^ 2 * (2 - Real.log |x - 1|) ^ 2 := rfl

lemma logBorderlineFun_one : logBorderlineFun 1 = 0 := by
  simp [logBorderlineFun_def]

lemma logBorderlineFun_of_lt {x : ℝ} (hx : x < 1) :
    logBorderlineFun x = (1 - x) ^ 2 * (2 - Real.log (1 - x)) ^ 2 := by
  rw [logBorderlineFun_def]
  split_ifs with h
  · exact absurd h hx.ne
  · rw [abs_of_neg (sub_neg.2 hx), neg_sub]
    ring_nf

lemma logBorderlineFun_of_gt {x : ℝ} (hx : 1 < x) :
    logBorderlineFun x = (x - 1) ^ 2 * (2 - Real.log (x - 1)) ^ 2 := by
  rw [logBorderlineFun_def]
  split_ifs with h
  · exact absurd h hx.ne'
  · rw [abs_of_pos (sub_pos.2 hx)]

lemma logBorderlineFun_eq_sq (x : ℝ) :
    logBorderlineFun x = (2 * |x - 1| - |x - 1| * Real.log |x - 1|) ^ 2 := by
  rw [logBorderlineFun_def]
  split_ifs with h
  · subst h; simp
  · rw [← sq_abs (x - 1), ← mul_pow]
    congr 1
    ring

lemma continuous_logBorderlineFun : Continuous logBorderlineFun := by
  have heq : logBorderlineFun = fun x ↦ (2 * |x - 1| - |x - 1| * Real.log |x - 1|) ^ 2 :=
    funext logBorderlineFun_eq_sq
  rw [heq]
  have h1 : Continuous fun x : ℝ ↦ 2 * |x - 1| :=
    continuous_const.mul (continuous_id.sub continuous_const).abs
  have h2 : Continuous fun x : ℝ ↦ |x - 1| * Real.log |x - 1| :=
    Real.continuous_mul_log.comp (continuous_id.sub continuous_const).abs
  exact (h1.sub h2).pow 2

private lemma hasDerivAt_logBorderlineFun_left {x : ℝ} (hx : x < 1) :
    HasDerivAt logBorderlineFun
      (-2 * (1 - x) * (2 - Real.log (1 - x)) * (1 - Real.log (1 - x))) x := by
  have h1x : 0 < 1 - x := sub_pos.2 hx
  have heq : logBorderlineFun =ᶠ[𝓝 x] fun y ↦ (1 - y) ^ 2 * (2 - Real.log (1 - y)) ^ 2 := by
    filter_upwards [Iio_mem_nhds hx] with y hy
    exact logBorderlineFun_of_lt hy
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hlog : HasDerivAt (fun y : ℝ ↦ 2 - Real.log (1 - y)) ((1 - x)⁻¹) x := by
    have hl := ((Real.hasDerivAt_log h1x.ne').comp x hlin).const_sub 2
    refine hl.congr_deriv ?_
    ring
  have hsq1 : HasDerivAt (fun y : ℝ ↦ (1 - y) ^ 2) (2 * (1 - x) * (-1)) x := by
    refine (hlin.fun_pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  have hsq2 : HasDerivAt (fun y : ℝ ↦ (2 - Real.log (1 - y)) ^ 2)
      (2 * (2 - Real.log (1 - x)) * (1 - x)⁻¹) x := by
    refine (hlog.fun_pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  have hprod := hsq1.mul hsq2
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hne : 1 - x ≠ 0 := h1x.ne'
  field_simp
  ring

private lemma hasDerivAt_logBorderlineFun_right {x : ℝ} (hx : 1 < x) :
    HasDerivAt logBorderlineFun
      (2 * (x - 1) * (2 - Real.log (x - 1)) * (1 - Real.log (x - 1))) x := by
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  have heq : logBorderlineFun =ᶠ[𝓝 x] fun y ↦ (y - 1) ^ 2 * (2 - Real.log (y - 1)) ^ 2 := by
    filter_upwards [Ioi_mem_nhds hx] with y hy
    exact logBorderlineFun_of_gt hy
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hlog : HasDerivAt (fun y : ℝ ↦ 2 - Real.log (y - 1)) (-(x - 1)⁻¹) x := by
    have hl := ((Real.hasDerivAt_log hx1.ne').comp x hlin).const_sub 2
    refine hl.congr_deriv ?_
    ring
  have hsq1 : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x := by
    refine (hlin.fun_pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    ring
  have hsq2 : HasDerivAt (fun y : ℝ ↦ (2 - Real.log (y - 1)) ^ 2)
      (2 * (2 - Real.log (x - 1)) * (-(x - 1)⁻¹)) x := by
    refine (hlog.fun_pow 2).congr_deriv ?_
    simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
  have hprod := hsq1.mul hsq2
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hne : x - 1 ≠ 0 := hx1.ne'
  field_simp
  ring

private lemma hasDerivAt_sqrt_logBorderlineFun_left {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasDerivAt (fun y ↦ Real.sqrt (logBorderlineFun y)) (-(1 - Real.log (1 - x))) x := by
  have h1x : 0 < 1 - x := sub_pos.2 hx1
  have hlog_le : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x.le (by linarith)
  have hlin : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hlog : HasDerivAt (fun y : ℝ ↦ 2 - Real.log (1 - y)) ((1 - x)⁻¹) x := by
    have hl := ((Real.hasDerivAt_log h1x.ne').comp x hlin).const_sub 2
    refine hl.congr_deriv ?_
    ring
  have heq : (fun y ↦ Real.sqrt (logBorderlineFun y)) =ᶠ[𝓝 x]
      fun y ↦ (1 - y) * (2 - Real.log (1 - y)) := by
    have hpos : ∀ᶠ y in 𝓝 x, y < 1 ∧ 0 < 2 - Real.log (1 - y) :=
      Eventually.and (Iio_mem_nhds hx1) (hlog.continuousAt.eventually (lt_mem_nhds (by linarith)))
    filter_upwards [hpos] with y hy
    rw [logBorderlineFun_of_lt hy.1, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (sub_nonneg.2 hy.1.le) hy.2.le)]
  have hprod := hlin.mul hlog
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hne : 1 - x ≠ 0 := h1x.ne'
  field_simp
  ring

private lemma hasDerivAt_sqrt_logBorderlineFun_right {x : ℝ} (hx1 : 1 < x) (hx2 : x ≤ 2) :
    HasDerivAt (fun y ↦ Real.sqrt (logBorderlineFun y)) (1 - Real.log (x - 1)) x := by
  have hx1_pos : 0 < x - 1 := sub_pos.2 hx1
  have hlog_le : Real.log (x - 1) ≤ 0 := Real.log_nonpos hx1_pos.le (by linarith)
  have hlin : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := (hasDerivAt_id x).sub_const 1
  have hlog : HasDerivAt (fun y : ℝ ↦ 2 - Real.log (y - 1)) (-(x - 1)⁻¹) x := by
    have hl := ((Real.hasDerivAt_log hx1_pos.ne').comp x hlin).const_sub 2
    refine hl.congr_deriv ?_
    ring
  have heq : (fun y ↦ Real.sqrt (logBorderlineFun y)) =ᶠ[𝓝 x]
      fun y ↦ (y - 1) * (2 - Real.log (y - 1)) := by
    have hpos : ∀ᶠ y in 𝓝 x, 1 < y ∧ 0 < 2 - Real.log (y - 1) :=
      Eventually.and (Ioi_mem_nhds hx1)
        (hlog.continuousAt.eventually (lt_mem_nhds (by linarith)))
    filter_upwards [hpos] with y hy
    rw [logBorderlineFun_of_gt hy.1, ← mul_pow,
      Real.sqrt_sq (mul_nonneg (sub_nonneg.2 hy.1.le) hy.2.le)]
  have hprod := hlin.mul hlog
  refine (hprod.congr_of_eventuallyEq heq).congr_deriv ?_
  have hne : x - 1 ≠ 0 := hx1_pos.ne'
  field_simp
  ring

private lemma leftWeightRatio_logBorderline {x : ℝ} (hx : x ∈ SpatialDomain.unitSymm.omega1) :
    leftWeightRatio SpatialDomain.unitSymm logBorderlineFun x =
      2 - 2 / (2 - Real.log (1 - x)) := by
  have hx_le : x ∈ SpatialDomain.unitSymm.omegaClosure :=
    SpatialDomain.unitSymm.omega1_subset_omegaClosure hx
  have hd := (hasDerivAt_logBorderlineFun_left hx.2).hasDerivWithinAt
    (s := SpatialDomain.unitSymm.omegaClosure)
  have hu := uniqueDiffOn_Icc SpatialDomain.unitSymm.c_lt_d x hx_le
  have hdw : weightDeriv SpatialDomain.unitSymm logBorderlineFun x =
      -2 * (1 - x) * (2 - Real.log (1 - x)) * (1 - Real.log (1 - x)) := by
    rw [weightDeriv_def, hd.derivWithin hu]
  have h1x : 0 < 1 - x := sub_pos.2 hx.2
  have hlog_le : Real.log (1 - x) ≤ 0 :=
    Real.log_nonpos h1x.le (by linarith [hx.1, SpatialDomain.unitSymm_c])
  have h2m : 0 < 2 - Real.log (1 - x) := by linarith
  have h1m : 0 < 1 - Real.log (1 - x) := by linarith
  rw [leftWeightRatio_def, hdw, logBorderlineFun_of_lt hx.2]
  have habs : |-2 * (1 - x) * (2 - Real.log (1 - x)) * (1 - Real.log (1 - x))| =
      2 * (1 - x) * (2 - Real.log (1 - x)) * (1 - Real.log (1 - x)) := by
    have hnn : 0 ≤ (1 - x) * (2 - Real.log (1 - x)) * (1 - Real.log (1 - x)) := by positivity
    rw [abs_of_nonpos (by linarith)]
    ring
  rw [habs]
  have h1ne : 1 - x ≠ 0 := h1x.ne'
  have h2ne : 2 - Real.log (1 - x) ≠ 0 := h2m.ne'
  field_simp
  ring

private lemma rightWeightRatio_logBorderline {x : ℝ} (hx : x ∈ SpatialDomain.unitSymm.omega2) :
    rightWeightRatio SpatialDomain.unitSymm logBorderlineFun x =
      2 - 2 / (2 - Real.log (x - 1)) := by
  have hx_le : x ∈ SpatialDomain.unitSymm.omegaClosure :=
    SpatialDomain.unitSymm.omega2_subset_omegaClosure hx
  have hd := (hasDerivAt_logBorderlineFun_right hx.1).hasDerivWithinAt
    (s := SpatialDomain.unitSymm.omegaClosure)
  have hu := uniqueDiffOn_Icc SpatialDomain.unitSymm.c_lt_d x hx_le
  have hdw : weightDeriv SpatialDomain.unitSymm logBorderlineFun x =
      2 * (x - 1) * (2 - Real.log (x - 1)) * (1 - Real.log (x - 1)) := by
    rw [weightDeriv_def, hd.derivWithin hu]
  have hx1 : 0 < x - 1 := sub_pos.2 hx.1
  have hlog_le : Real.log (x - 1) ≤ 0 :=
    Real.log_nonpos hx1.le (by linarith [hx.2, SpatialDomain.unitSymm_d])
  have h2m : 0 < 2 - Real.log (x - 1) := by linarith
  have h1m : 0 < 1 - Real.log (x - 1) := by linarith
  rw [rightWeightRatio_def, hdw, logBorderlineFun_of_gt hx.1]
  have habs : |2 * (x - 1) * (2 - Real.log (x - 1)) * (1 - Real.log (x - 1))| =
      2 * (x - 1) * (2 - Real.log (x - 1)) * (1 - Real.log (x - 1)) := by
    have hnn : 0 ≤ 2 * (x - 1) * (2 - Real.log (x - 1)) * (1 - Real.log (x - 1)) := by positivity
    exact abs_of_nonneg hnn
  rw [habs]
  have h1ne : x - 1 ≠ 0 := hx1.ne'
  have h2ne : 2 - Real.log (x - 1) ≠ 0 := h2m.ne'
  field_simp
  ring

private lemma leftWeightRatio_logBorderline_le_two {x : ℝ}
    (hx : x ∈ SpatialDomain.unitSymm.omega1) :
    leftWeightRatio SpatialDomain.unitSymm logBorderlineFun x ≤ 2 := by
  rw [leftWeightRatio_logBorderline hx]
  have hlog : Real.log (1 - x) ≤ 0 :=
    Real.log_nonpos (sub_pos.2 hx.2).le (by linarith [hx.1, SpatialDomain.unitSymm_c])
  linarith [div_nonneg zero_le_two (by linarith : 0 ≤ 2 - Real.log (1 - x))]

private lemma rightWeightRatio_logBorderline_le_two {x : ℝ}
    (hx : x ∈ SpatialDomain.unitSymm.omega2) :
    rightWeightRatio SpatialDomain.unitSymm logBorderlineFun x ≤ 2 := by
  rw [rightWeightRatio_logBorderline hx]
  have hlog : Real.log (x - 1) ≤ 0 :=
    Real.log_nonpos (sub_pos.2 hx.1).le (by linarith [hx.2, SpatialDomain.unitSymm_d])
  linarith [div_nonneg zero_le_two (by linarith : 0 ≤ 2 - Real.log (x - 1))]

/-- Counterexample weight to `Prop 1.0a`: `a(x) = (x - 1)^2 (2 - \ln |x - 1|)^2` on `[0, 2]`,
satisfying all hypotheses `(i)`–`(iii)` and `(0.0a)`–`(0.0b)` with `μ_{1,a} = μ_{2,a} = 2`. -/
@[expose] def logBorderlineWeight : DegenerateWeight SpatialDomain.unitSymm where
  a := logBorderlineFun
  x1Star := 0
  x2Star := 2
  hx1Star := ⟨le_rfl, zero_lt_one⟩
  hx2Star := ⟨one_lt_two, le_rfl⟩
  a_one := logBorderlineFun_one
  a_pos x hx hx1 := by
    rcases lt_or_gt_of_ne hx1 with h | h
    · rw [logBorderlineFun_of_lt h]
      have h1x : 0 < 1 - x := sub_pos.2 h
      have hlog : Real.log (1 - x) ≤ 0 :=
        Real.log_nonpos h1x.le (by linarith [hx.1, SpatialDomain.unitSymm_c])
      have h2m : 0 < 2 - Real.log (1 - x) := by linarith
      positivity
    · rw [logBorderlineFun_of_gt h]
      have hx1p : 0 < x - 1 := sub_pos.2 h
      have hlog : Real.log (x - 1) ≤ 0 :=
        Real.log_nonpos hx1p.le (by linarith [hx.2, SpatialDomain.unitSymm_d])
      have h2m : 0 < 2 - Real.log (x - 1) := by linarith
      positivity
  a_antitone := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      continuous_logBorderlineFun.continuousOn ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (hasDerivAt_logBorderlineFun_left hx.2).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_logBorderlineFun_left hx.2).deriv]
      have h1x : 0 < 1 - x := sub_pos.2 hx.2
      have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos h1x.le (by linarith [hx.1])
      have h2m : 0 < 2 - Real.log (1 - x) := by linarith
      have h1m : 0 < 1 - Real.log (1 - x) := by linarith
      have hnn : 0 ≤ (1 - x) * (2 - Real.log (1 - x)) * (1 - Real.log (1 - x)) := by positivity
      linarith
  a_monotone := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 2)
      continuous_logBorderlineFun.continuousOn ?_ ?_
    · rw [interior_Icc]
      intro x hx
      exact (hasDerivAt_logBorderlineFun_right hx.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hasDerivAt_logBorderlineFun_right hx.1).deriv]
      have hx1p : 0 < x - 1 := sub_pos.2 hx.1
      have hlog : Real.log (x - 1) ≤ 0 := Real.log_nonpos hx1p.le (by linarith [hx.2])
      have h2m : 0 < 2 - Real.log (x - 1) := by linarith
      have h1m : 0 < 1 - Real.log (x - 1) := by linarith
      positivity
  a_continuousOn := continuous_logBorderlineFun.continuousOn
  a_contDiff_left := by
    have heq : EqOn logBorderlineFun (fun x ↦ (1 - x) ^ 2 * (2 - Real.log (1 - x)) ^ 2)
        (Ico 0 1) := fun x hx ↦ logBorderlineFun_of_lt hx.2
    refine ContDiffOn.congr ?_ heq
    refine (contDiffOn_const.sub contDiffOn_id).pow 2 |>.mul ?_
    refine (contDiffOn_const.sub ?_).pow 2
    exact (contDiffOn_const.sub contDiffOn_id).log fun x hx ↦ (sub_pos.2 hx.2).ne'
  a_contDiff_right := by
    have heq : EqOn logBorderlineFun (fun x ↦ (x - 1) ^ 2 * (2 - Real.log (x - 1)) ^ 2)
        (Ioc 1 2) := fun x hx ↦ logBorderlineFun_of_gt hx.1
    refine ContDiffOn.congr ?_ heq
    refine (contDiffOn_id.sub contDiffOn_const).pow 2 |>.mul ?_
    refine (contDiffOn_const.sub ?_).pow 2
    exact (contDiffOn_id.sub contDiffOn_const).log fun x hx ↦ (sub_pos.2 hx.1).ne'
  leftRatio_bdd := by
    refine ⟨2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact leftWeightRatio_logBorderline_le_two hx
  leftRatio_tendsto := by
    have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝 1) (𝓝 0) := by
          simpa only [sub_self, id_eq] using
            (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 hx
    have hlog_bot : Tendsto (fun x : ℝ ↦ Real.log (1 - x)) (𝓝[<] 1) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hsub
    have hden_top : Tendsto (fun x : ℝ ↦ 2 - Real.log (1 - x)) (𝓝[<] 1) atTop := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog_bot)
    have hdiv_zero : Tendsto (fun x : ℝ ↦ 2 / (2 - Real.log (1 - x))) (𝓝[<] 1) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hlim : Tendsto (fun x : ℝ ↦ 2 - 2 / (2 - Real.log (1 - x))) (𝓝[<] 1) (𝓝 2) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv_zero
    have hev : leftWeightRatio SpatialDomain.unitSymm logBorderlineFun =ᶠ[𝓝[<] 1]
        fun x ↦ 2 - 2 / (2 - Real.log (1 - x)) := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact leftWeightRatio_logBorderline ⟨hx.1.le, hx.2⟩
    have hsup : sSup (leftWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ico 0 1) = 2 := by
      have hbdd :
          BddAbove (leftWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ico 0 1) := by
        refine ⟨2, ?_⟩
        rintro y ⟨x, hx, rfl⟩
        exact leftWeightRatio_logBorderline_le_two hx
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩⟩ ?_
        rintro y ⟨x, hx, rfl⟩
        exact leftWeightRatio_logBorderline_le_two hx
      · have hev_lt : ∀ ε > 0,
            2 - ε ≤ sSup (leftWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ico 0 1) := by
          intro ε hε
          have h1 : ∀ᶠ x in 𝓝[<] 1,
              2 - ε < leftWeightRatio SpatialDomain.unitSymm logBorderlineFun x :=
            (hlim.congr' hev.symm).eventually (lt_mem_nhds (by linarith))
          have h2 : ∀ᶠ x in 𝓝[<] 1, x ∈ Ico (0 : ℝ) 1 := by
            filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
            exact ⟨hx.1.le, hx.2⟩
          obtain ⟨x, hx_lt, hx_mem⟩ := (h1.and h2).exists
          exact hx_lt.le.trans (le_csSup hbdd ⟨x, hx_mem, rfl⟩)
        exact le_of_forall_pos_lt_add fun ε hε ↦ by linarith [hev_lt (ε / 2) (half_pos hε)]
    rw [hsup]
    exact hlim.congr' hev.symm
  leftRatio_pos := by
    have hev_mem : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
    have hbdd :
        BddAbove (leftWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ico 0 1) := by
      refine ⟨2, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact leftWeightRatio_logBorderline_le_two hx
    have h0 : leftWeightRatio SpatialDomain.unitSymm logBorderlineFun 0 = 1 := by
      rw [leftWeightRatio_logBorderline hev_mem]
      norm_num
    calc
      (0 : ℝ) < 1 := zero_lt_one
      _ = leftWeightRatio SpatialDomain.unitSymm logBorderlineFun 0 := h0.symm
      _ ≤ sSup (leftWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ico 0 1) :=
        le_csSup hbdd ⟨0, hev_mem, rfl⟩
  rightRatio_bdd := by
    refine ⟨2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    exact rightWeightRatio_logBorderline_le_two hx
  rightRatio_tendsto := by
    have hsub : Tendsto (fun x : ℝ ↦ x - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : Tendsto (fun x : ℝ ↦ x - 1) (𝓝 1) (𝓝 0) := by
          simpa only [sub_self, id_eq] using
            (tendsto_id (x := 𝓝 (1 : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)))
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact sub_pos.2 hx
    have hlog_bot : Tendsto (fun x : ℝ ↦ Real.log (x - 1)) (𝓝[>] 1) atBot :=
      Real.tendsto_log_nhdsGT_zero.comp hsub
    have hden_top : Tendsto (fun x : ℝ ↦ 2 - Real.log (x - 1)) (𝓝[>] 1) atTop := by
      simpa only [sub_eq_add_neg, Function.comp_apply] using
        tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog_bot)
    have hdiv_zero : Tendsto (fun x : ℝ ↦ 2 / (2 - Real.log (x - 1))) (𝓝[>] 1) (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden_top
    have hlim : Tendsto (fun x : ℝ ↦ 2 - 2 / (2 - Real.log (x - 1))) (𝓝[>] 1) (𝓝 2) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (2 : ℝ))).sub hdiv_zero
    have hev : rightWeightRatio SpatialDomain.unitSymm logBorderlineFun =ᶠ[𝓝[>] 1]
        fun x ↦ 2 - 2 / (2 - Real.log (x - 1)) := by
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with x hx
      exact rightWeightRatio_logBorderline ⟨hx.1, hx.2.le⟩
    have hsup : sSup (rightWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ioc 1 2) = 2 := by
      have hbdd :
          BddAbove (rightWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ioc 1 2) := by
        refine ⟨2, ?_⟩
        rintro y ⟨x, hx, rfl⟩
        exact rightWeightRatio_logBorderline_le_two hx
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨_, ⟨2, ⟨one_lt_two, le_rfl⟩, rfl⟩⟩ ?_
        rintro y ⟨x, hx, rfl⟩
        exact rightWeightRatio_logBorderline_le_two hx
      · have hev_lt : ∀ ε > 0,
            2 - ε ≤ sSup (rightWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ioc 1 2) := by
          intro ε hε
          have h1 : ∀ᶠ x in 𝓝[>] 1,
              2 - ε < rightWeightRatio SpatialDomain.unitSymm logBorderlineFun x :=
            (hlim.congr' hev.symm).eventually (lt_mem_nhds (by linarith))
          have h2 : ∀ᶠ x in 𝓝[>] 1, x ∈ Ioc (1 : ℝ) 2 := by
            filter_upwards [Ioo_mem_nhdsGT one_lt_two] with x hx
            exact ⟨hx.1, hx.2.le⟩
          obtain ⟨x, hx_lt, hx_mem⟩ := (h1.and h2).exists
          exact hx_lt.le.trans (le_csSup hbdd ⟨x, hx_mem, rfl⟩)
        exact le_of_forall_pos_lt_add fun ε hε ↦ by linarith [hev_lt (ε / 2) (half_pos hε)]
    rw [hsup]
    exact hlim.congr' hev.symm
  rightRatio_pos := by
    have hev_mem : (2 : ℝ) ∈ Ioc (1 : ℝ) 2 := ⟨one_lt_two, le_rfl⟩
    have hbdd :
        BddAbove (rightWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ioc 1 2) := by
      refine ⟨2, ?_⟩
      rintro y ⟨x, hx, rfl⟩
      exact rightWeightRatio_logBorderline_le_two hx
    have h2 : rightWeightRatio SpatialDomain.unitSymm logBorderlineFun 2 = 1 := by
      rw [rightWeightRatio_logBorderline hev_mem]
      norm_num
    calc
      (0 : ℝ) < 1 := zero_lt_one
      _ = rightWeightRatio SpatialDomain.unitSymm logBorderlineFun 2 := h2.symm
      _ ≤ sSup (rightWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ioc 1 2) :=
        le_csSup hbdd ⟨2, hev_mem, rfl⟩
  sqrt_deriv_not_memLp_top := by
    have hcont : ContinuousOn (fun x ↦ deriv (fun y ↦ Real.sqrt (logBorderlineFun y)) x)
        (Ioo 0 1) := by
      have heq : EqOn (fun x ↦ deriv (fun y ↦ Real.sqrt (logBorderlineFun y)) x)
          (fun x ↦ -(1 - Real.log (1 - x))) (Ioo 0 1) := fun x hx ↦
        (hasDerivAt_sqrt_logBorderlineFun_left hx.1.le hx.2).deriv
      refine ContinuousOn.congr ?_ heq
      refine (continuousOn_const.sub ?_).neg
      exact ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun x hx ↦
        (sub_pos.2 hx.2).ne'
    refine not_memLp_top_of_unboundedOn hcont fun M ↦ ?_
    let K : ℝ := max M 0 + 1
    let t : ℝ := Real.exp (-K)
    have ht_pos : 0 < t := Real.exp_pos _
    have ht_lt : t < 1 := by
      rw [Real.exp_lt_one_iff]
      linarith [le_max_right M 0]
    refine ⟨1 - t, ⟨by linarith [SpatialDomain.unitSymm_c], by linarith⟩, ?_⟩
    rw [(hasDerivAt_sqrt_logBorderlineFun_left (by linarith) (by linarith)).deriv,
      abs_neg, show 1 - (1 - t) = t by ring, Real.log_exp]
    have hge : 1 ≤ 1 - (-K) := by linarith [le_max_right M 0]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - (-K))]
    linarith [le_max_left M 0]
  sqrt_deriv_ae_ne_zero := by
    refine ae_ne_zero_of_abs_ge zero_lt_one (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [SpatialDomain.unitSymm_c] at hx
      rw [(hasDerivAt_sqrt_logBorderlineFun_left hx.1.le hx.2).deriv, abs_neg]
      have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos (sub_pos.2 hx.2).le (by linarith [hx.1])
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [SpatialDomain.unitSymm_d] at hx
      rw [(hasDerivAt_sqrt_logBorderlineFun_right hx.1 hx.2.le).deriv]
      have hlog : Real.log (x - 1) ≤ 0 := Real.log_nonpos (sub_pos.2 hx.1).le (by linarith [hx.2])
      rw [abs_of_nonneg (by linarith)]
      linarith
  sqrt_deriv_inv_memLp_top := by
    refine inv_memLp_top_of_abs_ge zero_lt_one (measurable_deriv _).inv.aestronglyMeasurable
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [SpatialDomain.unitSymm_c] at hx
      rw [(hasDerivAt_sqrt_logBorderlineFun_left hx.1.le hx.2).deriv, abs_neg]
      have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos (sub_pos.2 hx.2).le (by linarith [hx.1])
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [SpatialDomain.unitSymm_d] at hx
      rw [(hasDerivAt_sqrt_logBorderlineFun_right hx.1 hx.2.le).deriv]
      have hlog : Real.log (x - 1) ≤ 0 := Real.log_nonpos (sub_pos.2 hx.1).le (by linarith [hx.2])
      rw [abs_of_nonneg (by linarith)]
      linarith

@[simp]
lemma logBorderlineWeight_a (x : ℝ) : logBorderlineWeight.a x = logBorderlineFun x := rfl

lemma logBorderlineWeight_mu1 : logBorderlineWeight.mu1 = 2 := by
  rw [DegenerateWeight.mu1_def]
  change sSup (leftWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ico 0 1) = 2
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨0, ⟨le_rfl, zero_lt_one⟩, rfl⟩⟩ ?_
    rintro y ⟨x, hx, rfl⟩
    exact leftWeightRatio_logBorderline_le_two hx
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hbdd : BddAbove (leftWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ico 0 1) :=
      logBorderlineWeight.leftRatio_bdd
    have hev_lt : ∀ᶠ x in 𝓝[<] 1,
        2 - ε / 2 < leftWeightRatio SpatialDomain.unitSymm logBorderlineFun x := by
      have hsub : Tendsto (fun x : ℝ ↦ 1 - x) (𝓝[<] 1) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          simpa only [sub_self, id_eq] using
            ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_id (x := 𝓝 (1 : ℝ)))).mono_left
              nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun _ hx ↦ sub_pos.2 hx⟩
      have hlog_bot : Tendsto (fun x : ℝ ↦ Real.log (1 - x)) (𝓝[<] 1) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp hsub
      have hden_top : Tendsto (fun x : ℝ ↦ 2 - Real.log (1 - x)) (𝓝[<] 1) atTop := by
        simpa only [sub_eq_add_neg, Function.comp_apply] using
          tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog_bot)
      have hlim : Tendsto (fun x : ℝ ↦ 2 - 2 / (2 - Real.log (1 - x))) (𝓝[<] 1) (𝓝 2) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_const_nhds.div_atTop hden_top)
      have hev_eq : leftWeightRatio SpatialDomain.unitSymm logBorderlineFun =ᶠ[𝓝[<] 1]
          fun x ↦ 2 - 2 / (2 - Real.log (1 - x)) := by
        filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
        exact leftWeightRatio_logBorderline ⟨hx.1.le, hx.2⟩
      exact (hlim.congr' hev_eq.symm).eventually (lt_mem_nhds (by linarith))
    have hev_mem : ∀ᶠ x in 𝓝[<] 1, x ∈ Ico (0 : ℝ) 1 := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
      exact ⟨hx.1.le, hx.2⟩
    obtain ⟨x, hx_lt, hx_mem⟩ := (hev_lt.and hev_mem).exists
    linarith [le_csSup hbdd ⟨x, hx_mem, rfl⟩]

lemma logBorderlineWeight_mu2 : logBorderlineWeight.mu2 = 2 := by
  rw [DegenerateWeight.mu2_def]
  change sSup (rightWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ioc 1 2) = 2
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨_, ⟨2, ⟨one_lt_two, le_rfl⟩, rfl⟩⟩ ?_
    rintro y ⟨x, hx, rfl⟩
    exact rightWeightRatio_logBorderline_le_two hx
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hbdd : BddAbove (rightWeightRatio SpatialDomain.unitSymm logBorderlineFun '' Ioc 1 2) :=
      logBorderlineWeight.rightRatio_bdd
    have hev_lt : ∀ᶠ x in 𝓝[>] 1,
        2 - ε / 2 < rightWeightRatio SpatialDomain.unitSymm logBorderlineFun x := by
      have hsub : Tendsto (fun x : ℝ ↦ x - 1) (𝓝[>] 1) (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨by
          simpa only [sub_self, id_eq] using
            ((tendsto_id (x := 𝓝 (1 : ℝ))).sub (tendsto_const_nhds (x := (1 : ℝ)))).mono_left
              nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun _ hx ↦ sub_pos.2 hx⟩
      have hlog_bot : Tendsto (fun x : ℝ ↦ Real.log (x - 1)) (𝓝[>] 1) atBot :=
        Real.tendsto_log_nhdsGT_zero.comp hsub
      have hden_top : Tendsto (fun x : ℝ ↦ 2 - Real.log (x - 1)) (𝓝[>] 1) atTop := by
        simpa only [sub_eq_add_neg, Function.comp_apply] using
          tendsto_const_nhds.add_atTop (tendsto_neg_atBot_atTop.comp hlog_bot)
      have hlim : Tendsto (fun x : ℝ ↦ 2 - 2 / (2 - Real.log (x - 1))) (𝓝[>] 1) (𝓝 2) := by
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := (2 : ℝ))).sub (tendsto_const_nhds.div_atTop hden_top)
      have hev_eq : rightWeightRatio SpatialDomain.unitSymm logBorderlineFun =ᶠ[𝓝[>] 1]
          fun x ↦ 2 - 2 / (2 - Real.log (x - 1)) := by
        filter_upwards [Ioo_mem_nhdsGT one_lt_two] with x hx
        exact rightWeightRatio_logBorderline ⟨hx.1, hx.2.le⟩
      exact (hlim.congr' hev_eq.symm).eventually (lt_mem_nhds (by linarith))
    have hev_mem : ∀ᶠ x in 𝓝[>] 1, x ∈ Ioc (1 : ℝ) 2 := by
      filter_upwards [Ioo_mem_nhdsGT one_lt_two] with x hx
      exact ⟨hx.1, hx.2.le⟩
    obtain ⟨x, hx_lt, hx_mem⟩ := (hev_lt.and hev_mem).exists
    linarith [le_csSup hbdd ⟨x, hx_mem, rfl⟩]

/-- Refutation of the strict upper bound `μ_{i,a} < 2` in `Prop 1.0a` (`(1.0.4a)`). -/
theorem exists_degenerateWeight_mu_eq_two :
    ∃ (D : SpatialDomain) (W : DegenerateWeight D), W.mu1 = 2 ∧ W.mu2 = 2 :=
  ⟨SpatialDomain.unitSymm, logBorderlineWeight, logBorderlineWeight_mu1, logBorderlineWeight_mu2⟩

/-- Explicit negation of the literal strict inequality `∀ D W, W.mu1 < 2 ∧ W.mu2 < 2`
claimed in `Prop 1.0a` (`(1.0.4a)`). -/
theorem not_forall_mu_lt_two :
    ¬ (∀ (D : SpatialDomain) (W : DegenerateWeight D), W.mu1 < 2 ∧ W.mu2 < 2) := by
  intro h
  have h1 := (h SpatialDomain.unitSymm logBorderlineWeight).1
  rw [logBorderlineWeight_mu1] at h1
  exact lt_irrefl 2 h1

end Papers.arxiv_2103_08260

