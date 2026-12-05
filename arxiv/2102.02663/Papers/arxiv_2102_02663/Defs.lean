module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.LaplaceMethod
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Ratio
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
public import Mathlib.Analysis.Calculus.Taylor

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.LargeArg
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Core Integrals, Convergence Domains, and Analytic/Laplace Bridges

This module defines the three modified-Bessel integrals `\mathcal{I}_n`, `\hat{\mathcal{I}}_n`,
and `\mathcal{K}_n` studied in Sections 2 and 3 of R. B. Paris, *Asymptotics of some integrals
involving modified Bessel and hyper-Bessel functions* (`arXiv:2102.02663`), establishes sharp
integrability characterizations together with counterexamples refuting the overly broad convergence
claims in the source paper, and proves reusable finite-sum fractional Watson and analytic/smooth
local-inverse bridges for Sections 2, 3, and 4.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.«arxiv-2102.02663».mathcalIIntegrand`, `Papers.«arxiv-2102.02663».mathcalI`,
  `Papers.«arxiv-2102.02663».mathcalIHatIntegrand`, `Papers.«arxiv-2102.02663».mathcalIHat`,
  `Papers.«arxiv-2102.02663».mathcalKIntegrand`, `Papers.«arxiv-2102.02663».mathcalK`:
  the integrands and half-line integrals `\mathcal{I}_n`, `\hat{\mathcal{I}}_n`, and
  `\mathcal{K}_n`.
- `Papers.«arxiv-2102.02663».integrableOn_mathcalI_iff`,
  `Papers.«arxiv-2102.02663».not_integrableOn_mathcalI_zero_one`,
  `Papers.«arxiv-2102.02663».integrableOn_mathcalIHat`,
  `Papers.«arxiv-2102.02663».integrableOn_mathcalK_iff`,
  `Papers.«arxiv-2102.02663».not_integrableOn_mathcalK_two_thirds_one`:
  sharp `IntegrableOn` characterizations on `(0, ∞)` and convergence errata witnesses.
- `Papers.«arxiv-2102.02663».watson_laplace_interval`,
  `Papers.«arxiv-2102.02663».watson_laplace_Ioi`:
  finite-sum fractional Watson's lemma on `(0, T]` and `(0, ∞)`.
- `Papers.«arxiv-2102.02663».localInverse_sub_polynomial_isBigO`,
  `Papers.«arxiv-2102.02663».localInverse_deriv_sub_polynomial_isBigO`,
  `Papers.«arxiv-2102.02663».localInverse_iteratedDeriv_deriv_eq`,
  `Papers.«arxiv-2102.02663».rightInverse_deriv_sub_polynomial_isBigO_nhdsGT`:
  `AnalyticAt` local-inverse polynomial matching and derivative Taylor coefficient extraction.
- `Papers.«arxiv-2102.02663».integral_exp_neg_mul_eq_inverse`,
  `Papers.«arxiv-2102.02663».integral_Ioi_exp_neg_mul_rpow_mul`:
  change-of-variables reductions for monotone `HasDerivAt` phase maps and fractional power scales.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

namespace Papers.arxiv_2102_02663

/-! ### 1. Modified Bessel Integrals `\mathcal{I}_n`, `\hat{\mathcal{I}}_n`, `\mathcal{K}_n` -/

/-- Base integrand `e^{-x} Γ(1 + ν) I_ν(x) / (x / 2)^ν` of `\mathcal{I}_n`. -/
def mathcalIIntegrand (ν x : ℝ) : ℝ :=
  Real.exp (-x) * (Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν)

/-- Unfolds `mathcalIIntegrand`. -/
theorem mathcalIIntegrand_def :
    mathcalIIntegrand = fun ν x ↦
      Real.exp (-x) * (Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν) := by rfl

/-- Pointwise evaluation of `mathcalIIntegrand`. -/
@[simp, grind =]
theorem mathcalIIntegrand_apply (ν x : ℝ) :
    mathcalIIntegrand ν x =
      Real.exp (-x) * (Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν) := by rfl

/-- The integral `\mathcal{I}_n = \int_0^\infty (e^{-x} Γ(1 + ν) I_ν(x) / (x / 2)^ν)^n dx`. -/
def mathcalI (ν n : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (mathcalIIntegrand ν x) ^ n

/-- Unfolds `mathcalI`. -/
theorem mathcalI_def :
    mathcalI = fun ν n ↦ ∫ x in Set.Ioi (0 : ℝ), (mathcalIIntegrand ν x) ^ n := by rfl

/-- Pointwise evaluation of `mathcalI`. -/
theorem mathcalI_apply (ν n : ℝ) :
    mathcalI ν n = ∫ x in Set.Ioi (0 : ℝ), (mathcalIIntegrand ν x) ^ n := by rfl

/-- Expanded integral formula for `mathcalI`. -/
theorem mathcalI_eq_integral (ν n : ℝ) :
    mathcalI ν n = ∫ x in Set.Ioi (0 : ℝ),
      (Real.exp (-x) * (Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν)) ^ n := by rfl

/-- Base integrand `Γ(1 + ν) I_ν(x) / (x / 2)^ν` of `\hat{\mathcal{I}}_n`. -/
def mathcalIHatIntegrand (ν x : ℝ) : ℝ :=
  Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν

/-- Unfolds `mathcalIHatIntegrand`. -/
theorem mathcalIHatIntegrand_def :
    mathcalIHatIntegrand = fun ν x ↦
      Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν := by rfl

/-- Pointwise evaluation of `mathcalIHatIntegrand`. -/
@[simp, grind =]
theorem mathcalIHatIntegrand_apply (ν x : ℝ) :
    mathcalIHatIntegrand ν x = Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν := by rfl

/-- The integral `\hat{\mathcal{I}}_n = \int_0^\infty (Γ(1 + ν) I_ν(x) / (x / 2)^ν)^{-n} dx`. -/
def mathcalIHat (ν n : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (mathcalIHatIntegrand ν x) ^ (-n)

/-- Unfolds `mathcalIHat`. -/
theorem mathcalIHat_def :
    mathcalIHat = fun ν n ↦ ∫ x in Set.Ioi (0 : ℝ), (mathcalIHatIntegrand ν x) ^ (-n) := by rfl

/-- Pointwise evaluation of `mathcalIHat`. -/
theorem mathcalIHat_apply (ν n : ℝ) :
    mathcalIHat ν n = ∫ x in Set.Ioi (0 : ℝ), (mathcalIHatIntegrand ν x) ^ (-n) := by rfl

/-- Expanded integral formula for `mathcalIHat`. -/
theorem mathcalIHat_eq_integral (ν n : ℝ) :
    mathcalIHat ν n = ∫ x in Set.Ioi (0 : ℝ),
      (Real.Gamma (1 + ν) * Real.besselI ν x / (x / 2) ^ ν) ^ (-n) := by rfl

/-- Base integrand `2 e^x (x / 2)^ν K_ν(x) / Γ(ν)` of `\mathcal{K}_n`. -/
def mathcalKIntegrand (ν x : ℝ) : ℝ :=
  2 * Real.exp x * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν

/-- Unfolds `mathcalKIntegrand`. -/
theorem mathcalKIntegrand_def :
    mathcalKIntegrand = fun ν x ↦
      2 * Real.exp x * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν := by rfl

/-- Pointwise evaluation of `mathcalKIntegrand`. -/
@[simp, grind =]
theorem mathcalKIntegrand_apply (ν x : ℝ) :
    mathcalKIntegrand ν x =
      2 * Real.exp x * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν := by rfl

/-- The integral `\mathcal{K}_n = \int_0^\infty (2 e^x (x / 2)^ν K_ν(x) / Γ(ν))^{-n} dx`. -/
def mathcalK (ν n : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), (mathcalKIntegrand ν x) ^ (-n)

/-- Unfolds `mathcalK`. -/
theorem mathcalK_def :
    mathcalK = fun ν n ↦ ∫ x in Set.Ioi (0 : ℝ), (mathcalKIntegrand ν x) ^ (-n) := by rfl

/-- Pointwise evaluation of `mathcalK`. -/
theorem mathcalK_apply (ν n : ℝ) :
    mathcalK ν n = ∫ x in Set.Ioi (0 : ℝ), (mathcalKIntegrand ν x) ^ (-n) := by rfl

/-- Expanded integral formula for `mathcalK`. -/
theorem mathcalK_eq_integral (ν n : ℝ) :
    mathcalK ν n = ∫ x in Set.Ioi (0 : ℝ),
      (2 * Real.exp x * (x / 2) ^ ν * Real.besselK ν x / Real.Gamma ν) ^ (-n) := by rfl

/-- Positivity of `mathcalIIntegrand ν x` for `-1 < ν` and `0 < x`. -/
theorem mathcalIIntegrand_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    0 < mathcalIIntegrand ν x := by
  have hG : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
  have hI : 0 < Real.besselI ν x := Real.besselI_pos hν hx
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hx) ν
  rw [mathcalIIntegrand_apply]
  positivity

/-- Positivity of `mathcalIHatIntegrand ν x` for `-1 < ν` and `0 < x`. -/
theorem mathcalIHatIntegrand_pos {ν x : ℝ} (hν : -1 < ν) (hx : 0 < x) :
    0 < mathcalIHatIntegrand ν x := by
  have hG : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
  have hI : 0 < Real.besselI ν x := Real.besselI_pos hν hx
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hx) ν
  rw [mathcalIHatIntegrand_apply]
  positivity

/-- Positivity of `mathcalKIntegrand ν x` for `0 < ν` and `0 < x`. -/
theorem mathcalKIntegrand_pos {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    0 < mathcalKIntegrand ν x := by
  have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  have hK : 0 < Real.besselK ν x := Real.besselK_pos ν hx
  have hp : 0 < (x / 2) ^ ν := Real.rpow_pos_of_pos (half_pos hx) ν
  rw [mathcalKIntegrand_apply]
  positivity

/-- Continuity of `mathcalIIntegrand ν` on `(0, ∞)`. -/
theorem continuousOn_mathcalIIntegrand (ν : ℝ) :
    ContinuousOn (mathcalIIntegrand ν) (Set.Ioi 0) := by
  intro x hx
  have hne : x ≠ 0 := (mem_Ioi.mp hx).ne'
  have hhalf : x / 2 ≠ 0 := div_ne_zero hne two_ne_zero
  have hb : ContinuousAt (Real.besselI ν) x :=
    (Real.continuousAt_besselI (Or.inl hne)).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hp : ContinuousAt (fun t : ℝ ↦ (t / 2) ^ ν) x :=
    (continuousAt_id.div_const 2).rpow_const (Or.inl hhalf)
  have hc : ContinuousAt (mathcalIIntegrand ν) x := by
    simp_rw [mathcalIIntegrand_def]
    exact (Real.continuous_exp.comp continuous_neg).continuousAt.mul
      ((continuousAt_const.mul hb).div hp
        (Real.rpow_pos_of_pos (half_pos (mem_Ioi.mp hx)) ν).ne')
  exact hc.continuousWithinAt

/-- Continuity of `mathcalIHatIntegrand ν` on `(0, ∞)`. -/
theorem continuousOn_mathcalIHatIntegrand (ν : ℝ) :
    ContinuousOn (mathcalIHatIntegrand ν) (Set.Ioi 0) := by
  intro x hx
  have hne : x ≠ 0 := (mem_Ioi.mp hx).ne'
  have hhalf : x / 2 ≠ 0 := div_ne_zero hne two_ne_zero
  have hb : ContinuousAt (Real.besselI ν) x :=
    (Real.continuousAt_besselI (Or.inl hne)).comp
      (continuous_const.prodMk continuous_id).continuousAt
  have hp : ContinuousAt (fun t : ℝ ↦ (t / 2) ^ ν) x :=
    (continuousAt_id.div_const 2).rpow_const (Or.inl hhalf)
  have hc : ContinuousAt (mathcalIHatIntegrand ν) x := by
    simp_rw [mathcalIHatIntegrand_def]
    exact (continuousAt_const.mul hb).div hp
      (Real.rpow_pos_of_pos (half_pos (mem_Ioi.mp hx)) ν).ne'
  exact hc.continuousWithinAt

/-- Continuity of `mathcalKIntegrand ν` on `(0, ∞)`. -/
theorem continuousOn_mathcalKIntegrand (ν : ℝ) :
    ContinuousOn (mathcalKIntegrand ν) (Set.Ioi 0) := by
  have hb : ContinuousOn (Real.besselK ν) (Set.Ioi 0) :=
    (Real.contDiffOn_besselK_Ioi ν).continuousOn
  have hp : ContinuousOn (fun t : ℝ ↦ (t / 2) ^ ν) (Set.Ioi 0) :=
    (continuousOn_id.div_const 2).rpow_const fun x hx ↦
      Or.inl (div_ne_zero (mem_Ioi.mp hx).ne' two_ne_zero)
  simp_rw [mathcalKIntegrand_def]
  exact (((continuousOn_const.mul (Real.continuous_exp.continuousOn)).mul hp).mul hb).div_const _

/-- Right limit at `0`: `mathcalIHatIntegrand ν x → 1` as `x → 0⁺` for `-1 < ν`. -/
theorem tendsto_mathcalIHatIntegrand_nhdsGT_zero {ν : ℝ} (hν : -1 < ν) :
    Tendsto (mathcalIHatIntegrand ν) (𝓝[>] 0) (𝓝 1) := by
  have hG : Real.Gamma (1 + ν) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hlim := (Real.tendsto_rpow_neg_mul_besselI_nhdsGT_zero ν).const_mul (Real.Gamma (1 + ν))
  rw [add_comm ν 1, mul_inv_cancel₀ hG] at hlim
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  rw [mathcalIHatIntegrand_apply, Real.rpow_neg (half_pos hx).le, div_eq_mul_inv]
  ring

/-- Right limit at `0`: `mathcalIIntegrand ν x → 1` as `x → 0⁺` for `-1 < ν`. -/
theorem tendsto_mathcalIIntegrand_nhdsGT_zero {ν : ℝ} (hν : -1 < ν) :
    Tendsto (mathcalIIntegrand ν) (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x)) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((by fun_prop : Continuous (fun x : ℝ ↦ Real.exp (-x))).tendsto 0).mono_left
      nhdsWithin_le_nhds
  simpa using (hexp.mul (tendsto_mathcalIHatIntegrand_nhdsGT_zero hν)).congr fun x ↦ by
    rw [mathcalIIntegrand_apply, mathcalIHatIntegrand_apply]

/-- Right limit at `0`: `mathcalKIntegrand ν x → 1` as `x → 0⁺` for `0 < ν`. -/
theorem tendsto_mathcalKIntegrand_nhdsGT_zero {ν : ℝ} (hν : 0 < ν) :
    Tendsto (mathcalKIntegrand ν) (𝓝[>] 0) (𝓝 1) := by
  have hG : Real.Gamma ν ≠ 0 := (Real.Gamma_pos_of_pos hν).ne'
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp x) (𝓝[>] 0) (𝓝 1) := by
    simpa using (Real.continuous_exp.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hK :=
    (Real.tendsto_rpow_mul_besselK_nhdsGT_zero hν).const_mul ((2 : ℝ) ^ (1 - ν) / Real.Gamma ν)
  have hconst : (2 : ℝ) ^ (1 - ν) / Real.Gamma ν * ((2 : ℝ) ^ (ν - 1) * Real.Gamma ν) = 1 := by
    calc (2 : ℝ) ^ (1 - ν) / Real.Gamma ν * ((2 : ℝ) ^ (ν - 1) * Real.Gamma ν)
        = ((2 : ℝ) ^ (1 - ν) * (2 : ℝ) ^ (ν - 1)) * (Real.Gamma ν / Real.Gamma ν) := by ring
      _ = (2 : ℝ) ^ ((1 - ν) + (ν - 1)) * 1 := by
          rw [← Real.rpow_add zero_lt_two, div_self hG]
      _ = 1 := by simp
  rw [hconst] at hK
  have hmul := hexp.mul hK
  rw [one_mul] at hmul
  refine hmul.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
  rw [mathcalKIntegrand_apply, Real.div_rpow hx.le zero_le_two,
    show (2 : ℝ) ^ (1 - ν) = 2 * (2 ^ ν)⁻¹ by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]]
  ring

/-! ### 2. Sharp `IntegrableOn` Characterizations and Convergence Errata Witnesses -/

private lemma integrableOn_Ioc_of_tendsto_nhdsGT_zero {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 1)) :
    ∃ δ > 0, IntegrableOn g (Set.Ioc 0 δ) volume := by
  obtain ⟨δ, hδ, hδ_lt⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (hg0.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2)))
  refine ⟨δ, hδ, ?_⟩
  have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc 0 δ)) :=
    (hg_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc
  refine Integrable.mono' ((integrableOn_const_iff).mpr (Or.inr measure_Ioc_lt_top) :
    IntegrableOn (fun _ : ℝ ↦ (2 : ℝ)) (Set.Ioc 0 δ) volume) hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (hg_nn x hx.1)]
  exact (hδ_lt hx).le

private lemma integrableOn_Ioi_iff_of_tendsto_zero_of_tendsto_atTop_rpow {g : ℝ → ℝ} {α L : ℝ}
    (hg_cont : ContinuousOn g (Set.Ioi 0)) (hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x)
    (hg0 : Tendsto g (𝓝[>] 0) (𝓝 1)) (hL : 0 < L)
    (hginf : Tendsto (fun x : ℝ ↦ g x * x ^ α) atTop (𝓝 L)) :
    IntegrableOn g (Set.Ioi 0) volume ↔ 1 < α := by
  obtain ⟨δ, hδ, hIoc_δ⟩ := integrableOn_Ioc_of_tendsto_nhdsGT_zero hg_cont hg_nn hg0
  obtain ⟨R', hR'⟩ := eventually_atTop.mp
    (hginf.eventually (Ioo_mem_nhds (by linarith : L / 2 < L) (by linarith : L < 2 * L)))
  let R : ℝ := max (max δ 1) R'
  have hδR : δ ≤ R := (le_max_left δ 1).trans (le_max_left _ _)
  have hR_pos : 0 < R := hδ.trans_le hδR
  have hIoc_δR : IntegrableOn g (Set.Ioc δ R) volume :=
    (hg_cont.mono (fun x hx ↦ hδ.trans_le hx.1) :
      ContinuousOn g (Set.Icc δ R)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoc_R : IntegrableOn g (Set.Ioc 0 R) volume := by
    rw [← Ioc_union_Ioc_eq_Ioc hδ.le hδR, integrableOn_union]
    exact ⟨hIoc_δ, hIoc_δR⟩
  have hsplit : IntegrableOn g (Set.Ioi 0) volume ↔ IntegrableOn g (Set.Ioi R) volume := by
    rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le, integrableOn_union, and_iff_right hIoc_R]
  have hrpow_iff : IntegrableOn g (Set.Ioi R) volume ↔
      IntegrableOn (fun x : ℝ ↦ x ^ (-α)) (Set.Ioi R) volume := by
    have hmeas_g : AEStronglyMeasurable g (volume.restrict (Set.Ioi R)) :=
      (hg_cont.mono (Ioi_subset_Ioi hR_pos.le)).aestronglyMeasurable measurableSet_Ioi
    have hmeas_p : AEStronglyMeasurable (fun x : ℝ ↦ x ^ (-α)) (volume.restrict (Set.Ioi R)) :=
      (Measurable.aestronglyMeasurable (by fun_prop))
    constructor
    · intro hg_int
      refine Integrable.mono' (hg_int.const_mul (2 / L)) hmeas_p ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : R < x)
      have hx0 : 0 < x := hR_pos.trans hx
      have hx_inf := (hR' x ((le_max_right _ _).trans hx.le)).1
      have h1 : (L / 2) * (x ^ α)⁻¹ ≤ g x := by
        calc (L / 2) * (x ^ α)⁻¹
            ≤ (g x * x ^ α) * (x ^ α)⁻¹ :=
              mul_le_mul_of_nonneg_right hx_inf.le
                (inv_nonneg.mpr (Real.rpow_nonneg hx0.le α))
          _ = g x := by
              rw [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx0 α).ne', mul_one]
      calc ‖x ^ (-α)‖
          = (x ^ α)⁻¹ := by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _), Real.rpow_neg hx0.le]
        _ = (2 / L) * ((L / 2) * (x ^ α)⁻¹) := by field_simp [hL.ne']
        _ ≤ (2 / L) * g x := mul_le_mul_of_nonneg_left h1 (by positivity)
    · intro hp_int
      refine Integrable.mono' (hp_int.const_mul (2 * L)) hmeas_g ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : R < x)
      have hx0 : 0 < x := hR_pos.trans hx
      have hx_inf := (hR' x ((le_max_right _ _).trans hx.le)).2
      rw [Real.norm_of_nonneg (hg_nn x hx0), Real.rpow_neg hx0.le]
      have : g x * x ^ α * (x ^ α)⁻¹ ≤ (2 * L) * (x ^ α)⁻¹ :=
        mul_le_mul_of_nonneg_right hx_inf.le (inv_nonneg.mpr (Real.rpow_nonneg hx0.le α))
      rwa [mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hx0 α).ne', mul_one] at this
  rw [hsplit, hrpow_iff, integrableOn_Ioi_rpow_iff hR_pos]
  constructor <;> intro h <;> linarith

/-- Sharp integrability characterization of `\mathcal{I}_n` on `(0, ∞)` for `-1/2 < ν`:
the integrand belongs to `L^1((0, ∞))` if and only if `1 < n * (ν + 1 / 2)`. -/
theorem integrableOn_mathcalI_iff {ν n : ℝ} (hν : -1 / 2 < ν) :
    IntegrableOn (fun x ↦ (mathcalIIntegrand ν x) ^ n) (Set.Ioi 0) volume ↔
      1 < n * (ν + 1 / 2) := by
  have hν1 : -1 < ν := by linarith
  let g : ℝ → ℝ := fun x ↦ (mathcalIIntegrand ν x) ^ n
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuousOn_mathcalIIntegrand ν).rpow_const fun x hx ↦
      Or.inl (mathcalIIntegrand_pos hν1 hx).ne'
  have hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    (Real.rpow_pos_of_pos (mathcalIIntegrand_pos hν1 hx) n).le
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    simpa [g] using ((tendsto_mathcalIIntegrand_nhdsGT_zero hν1).rpow_const
      (Or.inl one_ne_zero))
  let C₀ : ℝ := Real.Gamma (1 + ν) * (2 : ℝ) ^ ν / Real.sqrt (2 * Real.pi)
  have hC₀ : 0 < C₀ := by
    have hG : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hlim_base :
      Tendsto (fun x : ℝ ↦ mathcalIIntegrand ν x * x ^ (ν + 1 / 2)) atTop (𝓝 C₀) := by
    have hmul := (Real.tendsto_sqrt_mul_exp_neg_mul_besselI ν).const_mul C₀
    rw [mul_one] at hmul
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [C₀]
    rw [mathcalIIntegrand_apply, Real.div_rpow hx.le zero_le_two,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_eq_rpow x,
      show ν + 1 / 2 = ν + (1 / 2 : ℝ) by ring, Real.rpow_add hx]
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hxν : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx ν).ne'
    have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two ν).ne'
    field_simp [hs, hxν, h2ν]
  have hginf : Tendsto (fun x : ℝ ↦ g x * x ^ (n * (ν + 1 / 2))) atTop (𝓝 (C₀ ^ n)) := by
    have hr := hlim_base.rpow_const (p := n) (Or.inl hC₀.ne')
    refine hr.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [g]
    rw [Real.mul_rpow (mathcalIIntegrand_pos hν1 hx).le (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le, mul_comm (ν + 1 / 2) n]
  exact integrableOn_Ioi_iff_of_tendsto_zero_of_tendsto_atTop_rpow hg_cont hg_nn hg0
    (Real.rpow_pos_of_pos hC₀ n) hginf

/-- Convergence erratum witness for Section 2 (`main.tex:88,108`): at `ν = 0` and `n = 1`, the
integral `\mathcal{I}_1` diverges despite `ν > -1 / 2`. -/
theorem not_integrableOn_mathcalI_zero_one :
    ¬ IntegrableOn (fun x ↦ (mathcalIIntegrand 0 x) ^ (1 : ℝ)) (Set.Ioi 0) volume := by
  rw [integrableOn_mathcalI_iff (by norm_num)]
  norm_num

/-- Integrability of `\hat{\mathcal{I}}_n` on `(0, ∞)` for `-1 < ν` and `0 < n`. -/
theorem integrableOn_mathcalIHat {ν n : ℝ} (hν : -1 < ν) (hn : 0 < n) :
    IntegrableOn (fun x ↦ (mathcalIHatIntegrand ν x) ^ (-n)) (Set.Ioi 0) volume := by
  let g : ℝ → ℝ := fun x ↦ (mathcalIHatIntegrand ν x) ^ (-n)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuousOn_mathcalIHatIntegrand ν).rpow_const fun x hx ↦
      Or.inl (mathcalIHatIntegrand_pos hν hx).ne'
  have hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    (Real.rpow_pos_of_pos (mathcalIHatIntegrand_pos hν hx) (-n)).le
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    simpa [g] using ((tendsto_mathcalIHatIntegrand_nhdsGT_zero hν).rpow_const
      (Or.inl one_ne_zero))
  obtain ⟨δ, hδ, hIoc_δ⟩ := integrableOn_Ioc_of_tendsto_nhdsGT_zero hg_cont hg_nn hg0
  let C₀ : ℝ := Real.Gamma (1 + ν) * (2 : ℝ) ^ ν / Real.sqrt (2 * Real.pi)
  have hC₀ : 0 < C₀ := by
    have hG : 0 < Real.Gamma (1 + ν) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hlim_base :
      Tendsto (fun x : ℝ ↦ mathcalIHatIntegrand ν x * Real.exp (-x) * x ^ (ν + 1 / 2))
        atTop (𝓝 C₀) := by
    have hmul := (Real.tendsto_sqrt_mul_exp_neg_mul_besselI ν).const_mul C₀
    rw [mul_one] at hmul
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [C₀]
    rw [mathcalIHatIntegrand_apply, Real.div_rpow hx.le zero_le_two,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi), Real.sqrt_eq_rpow x,
      show ν + 1 / 2 = ν + (1 / 2 : ℝ) by ring, Real.rpow_add hx]
    have hs : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hxν : x ^ ν ≠ 0 := (Real.rpow_pos_of_pos hx ν).ne'
    have h2ν : (2 : ℝ) ^ ν ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two ν).ne'
    field_simp [hs, hxν, h2ν]
  have hdecay : Tendsto (fun x : ℝ ↦ g x * Real.exp ((n / 2) * x)) atTop (𝓝 0) := by
    have h1 : Tendsto
        (fun x : ℝ ↦ (mathcalIHatIntegrand ν x * Real.exp (-x) * x ^ (ν + 1 / 2)) ^ (-n))
        atTop (𝓝 (C₀ ^ (-n))) :=
      hlim_base.rpow_const (Or.inl hC₀.ne')
    have h2 : Tendsto
        (fun x : ℝ ↦ x ^ (n * (ν + 1 / 2)) * Real.exp (-(n / 2) * x)) atTop (𝓝 0) := by
      have ho := (isLittleO_rpow_exp_atTop (n * (ν + 1 / 2))).comp_tendsto
        (tendsto_id.const_mul_atTop (half_pos hn))
      have ho' := ho.tendsto_div_nhds_zero.const_mul ((n / 2) ^ (-(n * (ν + 1 / 2))))
      rw [mul_zero] at ho'
      refine ho'.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
      dsimp only [Function.comp_apply, id_eq]
      rw [Real.mul_rpow (half_pos hn).le hx.le, Real.rpow_neg (half_pos hn).le, neg_mul]
      have hn2 : (n / 2) ^ (n * (ν + 1 / 2)) ≠ 0 :=
        (Real.rpow_pos_of_pos (half_pos hn) _).ne'
      field_simp [hn2, (Real.exp_pos _).ne']
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := h1.mul h2
    rw [mul_zero] at hmul
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [g]
    have hpos1 : 0 ≤ mathcalIHatIntegrand ν x * Real.exp (-x) :=
      mul_nonneg (mathcalIHatIntegrand_pos hν hx).le (Real.exp_pos _).le
    rw [Real.mul_rpow hpos1 (Real.rpow_nonneg hx.le _),
      Real.mul_rpow (mathcalIHatIntegrand_pos hν hx).le (Real.exp_pos _).le,
      ← Real.rpow_mul hx.le, ← Real.exp_mul]
    have hpow : x ^ ((ν + 1 / 2) * -n) * x ^ (n * (ν + 1 / 2)) = 1 := by
      rw [← Real.rpow_add hx,
        show (ν + 1 / 2) * -n + n * (ν + 1 / 2) = 0 by ring, Real.rpow_zero]
    have hexp : Real.exp (-x * -n) * Real.exp (-(n / 2) * x) = Real.exp (n / 2 * x) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (mathcalIHatIntegrand ν x) ^ (-n) * Real.exp (-x * -n) * x ^ ((ν + 1 / 2) * -n) *
          (x ^ (n * (ν + 1 / 2)) * Real.exp (-(n / 2) * x))
        = (mathcalIHatIntegrand ν x) ^ (-n) *
            (x ^ ((ν + 1 / 2) * -n) * x ^ (n * (ν + 1 / 2))) *
            (Real.exp (-x * -n) * Real.exp (-(n / 2) * x)) := by ring
      _ = (mathcalIHatIntegrand ν x) ^ (-n) * Real.exp ((n / 2) * x) := by
          rw [hpow, mul_one, hexp]
  obtain ⟨R', hR'⟩ := eventually_atTop.mp (hdecay.eventually (Iio_mem_nhds zero_lt_one))
  let R : ℝ := max δ R'
  have hδR : δ ≤ R := le_max_left _ _
  have hR_pos : 0 < R := hδ.trans_le hδR
  have hIoc_δR : IntegrableOn g (Set.Ioc δ R) volume :=
    (hg_cont.mono (fun x hx ↦ hδ.trans_le hx.1) :
      ContinuousOn g (Set.Icc δ R)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hIoi_R : IntegrableOn g (Set.Ioi R) volume := by
    have hmeas : AEStronglyMeasurable g (volume.restrict (Set.Ioi R)) :=
      (hg_cont.mono (Ioi_subset_Ioi hR_pos.le)).aestronglyMeasurable measurableSet_Ioi
    refine Integrable.mono' (integrableOn_exp_mul_Ioi (a := -(n / 2)) (by linarith) R) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : R < x)
    have hx0 : 0 < x := hR_pos.trans hx
    have hlt := hR' x ((le_max_right δ R').trans hx.le)
    rw [Real.norm_of_nonneg (hg_nn x hx0)]
    calc g x = g x * Real.exp ((n / 2) * x) * Real.exp (-(n / 2) * x) := by
          rw [mul_assoc, ← Real.exp_add, show n / 2 * x + -(n / 2) * x = 0 by ring,
            Real.exp_zero, mul_one]
      _ ≤ 1 * Real.exp (-(n / 2) * x) :=
          mul_le_mul_of_nonneg_right hlt.le (Real.exp_pos _).le
      _ = Real.exp (-(n / 2) * x) := one_mul _
  rw [← Ioc_union_Ioi_eq_Ioi hR_pos.le, ← Ioc_union_Ioc_eq_Ioc hδ.le hδR,
    integrableOn_union, integrableOn_union]
  exact ⟨⟨hIoc_δ, hIoc_δR⟩, hIoi_R⟩

/-- Sharp integrability characterization of `\mathcal{K}_n` on `(0, ∞)` for `1/2 < ν`:
the integrand belongs to `L^1((0, ∞))` if and only if `1 < n * (ν - 1 / 2)`. -/
theorem integrableOn_mathcalK_iff {ν n : ℝ} (hν : 1 / 2 < ν) :
    IntegrableOn (fun x ↦ (mathcalKIntegrand ν x) ^ (-n)) (Set.Ioi 0) volume ↔
      1 < n * (ν - 1 / 2) := by
  have hν0 : 0 < ν := by linarith
  let g : ℝ → ℝ := fun x ↦ (mathcalKIntegrand ν x) ^ (-n)
  have hg_cont : ContinuousOn g (Set.Ioi 0) :=
    (continuousOn_mathcalKIntegrand ν).rpow_const fun x hx ↦
      Or.inl (mathcalKIntegrand_pos hν0 hx).ne'
  have hg_nn : ∀ x ∈ Set.Ioi (0 : ℝ), 0 ≤ g x := fun x hx ↦
    (Real.rpow_pos_of_pos (mathcalKIntegrand_pos hν0 hx) (-n)).le
  have hg0 : Tendsto g (𝓝[>] 0) (𝓝 1) := by
    simpa [g] using ((tendsto_mathcalKIntegrand_nhdsGT_zero hν0).rpow_const
      (Or.inl one_ne_zero))
  let C₁ : ℝ := (2 : ℝ) ^ (1 - ν) * Real.sqrt (Real.pi / 2) / Real.Gamma ν
  have hC₁ : 0 < C₁ := by
    have hG : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν0
    positivity
  have hlim_base :
      Tendsto (fun x : ℝ ↦ mathcalKIntegrand ν x * x ^ (-(ν - 1 / 2))) atTop (𝓝 C₁) := by
    have hmul := (Real.tendsto_sqrt_mul_exp_mul_besselK ν).const_mul C₁
    rw [mul_one] at hmul
    refine hmul.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [C₁]
    rw [mathcalKIntegrand_apply, Real.div_rpow hx.le zero_le_two]
    have hs : Real.sqrt (Real.pi / 2) * Real.sqrt (2 * x / Real.pi) = Real.sqrt x := by
      rw [← Real.sqrt_mul (by positivity : 0 ≤ Real.pi / 2),
        show Real.pi / 2 * (2 * x / Real.pi) = x by field_simp [Real.pi_ne_zero]]
    have hpow : x ^ (-(ν - 1 / 2)) * Real.sqrt x = x ^ (1 - ν) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx]; congr 1; ring
    have h2 : (2 : ℝ) ^ (1 - ν) = 2 * (2 ^ ν)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add zero_lt_two, Real.rpow_one, Real.rpow_neg zero_le_two]
    have hxpow : x ^ ν * x ^ (-(ν - 1 / 2)) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx]; congr 1; ring
    calc (2 : ℝ) ^ (1 - ν) * Real.sqrt (Real.pi / 2) / Real.Gamma ν *
          (Real.sqrt (2 * x / Real.pi) * Real.exp x * Real.besselK ν x)
        = (2 * (2 ^ ν)⁻¹ / Real.Gamma ν) *
            (Real.sqrt (Real.pi / 2) * Real.sqrt (2 * x / Real.pi)) *
            Real.exp x * Real.besselK ν x := by rw [h2]; ring
      _ = (2 * (2 ^ ν)⁻¹ / Real.Gamma ν) * x ^ (1 / 2 : ℝ) * Real.exp x * Real.besselK ν x := by
          rw [hs, Real.sqrt_eq_rpow]
      _ = (2 * (2 ^ ν)⁻¹ / Real.Gamma ν) * (x ^ ν * x ^ (-(ν - 1 / 2))) *
            Real.exp x * Real.besselK ν x := by rw [hxpow]
      _ = 2 * Real.exp x * (x ^ ν / 2 ^ ν) * Real.besselK ν x / Real.Gamma ν *
            x ^ (-(ν - 1 / 2)) := by ring
  have hginf : Tendsto (fun x : ℝ ↦ g x * x ^ (n * (ν - 1 / 2))) atTop (𝓝 (C₁ ^ (-n))) := by
    have hr := hlim_base.rpow_const (p := -n) (Or.inl hC₁.ne')
    refine hr.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx ↦ ?_)
    dsimp only [g]
    rw [Real.mul_rpow (mathcalKIntegrand_pos hν0 hx).le (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hx.le]
    congr 2; ring
  exact integrableOn_Ioi_iff_of_tendsto_zero_of_tendsto_atTop_rpow hg_cont hg_nn hg0
    (Real.rpow_pos_of_pos hC₁ (-n)) hginf

/-- Convergence erratum witness for Section 3 (`main.tex:93,208`): at `ν = 2 / 3` and `n = 1`,
the integral `\mathcal{K}_1` diverges despite `ν > 1 / 2`. -/
theorem not_integrableOn_mathcalK_two_thirds_one :
    ¬ IntegrableOn (fun x ↦ (mathcalKIntegrand (2 / 3) x) ^ (-(1 : ℝ))) (Set.Ioi 0) volume := by
  rw [integrableOn_mathcalK_iff (by norm_num)]
  norm_num

/-! ### 3. Finite-Sum Fractional Watson's Lemma on `(0, T]` and `(0, ∞)` -/

/-- **Finite-sum fractional Watson's lemma on `(0, T]`**: works for arbitrary positive real
exponents `p 0, ..., p (M - 1) > 0` and remainder exponent `p M > 0` (including non-arithmetic
Puiseux scales). -/
theorem watson_laplace_interval {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ} {p c : ℕ → ℝ} {M : ℕ}
    (hf_int : IntegrableOn f (Set.Ioc 0 T) volume)
    (hp_pos : ∀ k < M, 0 < p k) (hpM_pos : 0 < p M)
    (hf_exp : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range M, c k * t ^ (p k - 1)) =O[𝓝[>] 0]
      (fun t ↦ t ^ (p M - 1))) :
    (fun lam : ℝ ↦
      (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * f t) -
        ∑ k ∈ Finset.range M, c k * Real.Gamma (p k) * lam ^ (-p k)) =O[atTop]
      (fun lam ↦ lam ^ (-p M)) := by
  let S : ℝ → ℝ := fun t ↦ ∑ k ∈ Finset.range M, c k * t ^ (p k - 1)
  let R : ℝ → ℝ := fun t ↦ f t - S t
  have hpow_int : ∀ k ∈ Finset.range M,
      IntegrableOn (fun t : ℝ ↦ c k * t ^ (p k - 1)) (Set.Ioc 0 T) volume := fun k hk ↦ by
    have hpk : -1 < p k - 1 := by linarith [hp_pos k (Finset.mem_range.mp hk)]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
      (intervalIntegral.intervalIntegrable_rpow' hpk)).const_mul (c k)
  have hS_int : IntegrableOn S (Set.Ioc 0 T) volume := by
    have hsum : ∀ n ≤ M, IntegrableOn
        (fun t : ℝ ↦ ∑ k ∈ Finset.range n, c k * t ^ (p k - 1)) (Set.Ioc 0 T) volume := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        simp_rw [Finset.sum_range_succ]
        exact (ih (Nat.le_of_succ_le hn)).add (hpow_int n (Finset.mem_range.mpr hn))
    exact hsum M le_rfl
  have hR_int : IntegrableOn R (Set.Ioc 0 T) volume := hf_int.sub hS_int
  have hR_exp : Asymptotics.HasPoincareExpansion (𝓝[>] (0 : ℝ))
      (fun k t ↦ t ^ (p M + 1 * (k : ℝ) - 1)) R (fun _ ↦ 0) 0 := by
    rw [Asymptotics.hasPoincareExpansion_zero]
    simpa [R, S] using hf_exp
  have hR_lap : (fun lam : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * R t) =O[atTop]
      (fun lam ↦ lam ^ (-p M)) := by
    have hw :=
      Asymptotics.hasPoincareExpansion_laplace_interval hpM_pos zero_lt_one hT hR_int hR_exp
    rw [Asymptotics.hasPoincareExpansion_zero] at hw
    simpa [smul_eq_mul] using hw
  have htail_k : ∀ k ∈ Finset.range M,
      (fun lam : ℝ ↦
        (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (c k * t ^ (p k - 1))) -
          c k * Real.Gamma (p k) * lam ^ (-p k)) =O[atTop] (fun lam ↦ lam ^ (-p M)) := by
    intro k hk
    have hpk := hp_pos k (Finset.mem_range.mp hk)
    have ho_tail : (fun lam : ℝ ↦ ∫ t in Set.Ioi T, Real.exp (-lam * t) * t ^ (p k - 1)) =o[atTop]
        (fun lam ↦ lam ^ (-p M)) := by
      have hint_1 : IntegrableOn (fun t : ℝ ↦ Real.exp (-1 * t) * t ^ (p k - 1))
          (Set.Ioi T) volume := by
        have h1 := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hpk zero_lt_one).mono_set
          (Ioi_subset_Ioi hT.le)
        exact h1.congr_fun
          (fun t _ ↦ by dsimp only; rw [neg_mul, one_mul, mul_comm]) measurableSet_Ioi
      have ho := Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Ioi
        measurable_id.aemeasurable hT (ϕ₀ := 0)
        (fun t (ht : T < t) ↦ by simpa using ht.le) hint_1 (p M)
      exact ho.congr_left fun lam ↦ by simp [smul_eq_mul]
    have hneg_tail := (ho_tail.const_mul_left (-c k)).isBigO
    refine hneg_tail.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam hlam
    have hIoi_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * t ^ (p k - 1))
        (Set.Ioi 0) volume := by
      refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hpk hlam).congr_fun
        (fun t _ ↦ by rw [neg_mul, mul_comm]) measurableSet_Ioi
    have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hIoi_int.mono_set Ioc_subset_Ioi_self) (hIoi_int.mono_set (Ioi_subset_Ioi hT.le))
    rw [Ioc_union_Ioi_eq_Ioi hT.le, ← intervalIntegral.integral_of_le hT.le] at hsplit
    have hgamma : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * t ^ (p k - 1) =
        Real.Gamma (p k) * lam ^ (-p k) := by
      have hcongr : (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * t ^ (p k - 1)) =
          ∫ t in Set.Ioi (0 : ℝ), t ^ (p k - 1) * Real.exp (-(lam * t)) :=
        setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by rw [neg_mul, mul_comm]
      rw [hcongr, Real.integral_rpow_mul_exp_neg_mul_Ioi hpk hlam, one_div,
        Real.inv_rpow hlam.le, ← Real.rpow_neg hlam.le]
      ring
    have hconst : (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (c k * t ^ (p k - 1))) =
        c k * ∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * t ^ (p k - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hconst, eq_sub_of_add_eq hsplit.symm, hgamma]
    ring
  have hsum_big : (fun lam : ℝ ↦
      ∑ k ∈ Finset.range M, ((∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * (c k * t ^ (p k - 1))) -
        c k * Real.Gamma (p k) * lam ^ (-p k))) =O[atTop] (fun lam ↦ lam ^ (-p M)) :=
    Asymptotics.IsBigO.fun_sum htail_k
  refine (hR_lap.add hsum_big).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with lam _
  have hR_ii0 : IntervalIntegrable R volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr hR_int
  have hR_ii : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * R t) volume 0 T :=
    hR_ii0.continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hk_ii : ∀ k ∈ Finset.range M,
      IntervalIntegrable (fun t : ℝ ↦ Real.exp (-lam * t) * (c k * t ^ (p k - 1)))
        volume 0 T := fun k hk ↦
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mpr
      (hpow_int k hk)).continuousOn_mul (Continuous.continuousOn (by fun_prop))
  have hsum_ii : IntervalIntegrable
      (fun t : ℝ ↦ ∑ k ∈ Finset.range M, Real.exp (-lam * t) * (c k * t ^ (p k - 1)))
      volume 0 T := by
    have hfun : (∑ k ∈ Finset.range M,
        fun t : ℝ ↦ Real.exp (-lam * t) * (c k * t ^ (p k - 1))) =
        fun t ↦ ∑ k ∈ Finset.range M, Real.exp (-lam * t) * (c k * t ^ (p k - 1)) := by
      ext t; simp [Finset.sum_apply]
    exact hfun ▸ IntervalIntegrable.sum (Finset.range M) hk_ii
  have hf_eq : (fun t : ℝ ↦ Real.exp (-lam * t) * f t) = fun t ↦
      Real.exp (-lam * t) * R t +
        ∑ k ∈ Finset.range M, Real.exp (-lam * t) * (c k * t ^ (p k - 1)) := by
    ext t; dsimp only [R, S]; rw [← Finset.mul_sum]; ring
  rw [Finset.sum_sub_distrib, hf_eq, intervalIntegral.integral_add hR_ii hsum_ii,
    intervalIntegral.integral_finsetSum hk_ii]
  ring

/-- **Finite-sum fractional Watson's lemma on `(0, ∞)`**: works for arbitrary positive real
exponents `p 0, ..., p (M - 1) > 0` and remainder exponent `p M > 0`. -/
theorem watson_laplace_Ioi {σ₀ : ℝ} {f : ℝ → ℝ} {p c : ℕ → ℝ} {M : ℕ}
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-σ₀ * t) * f t) (Set.Ioi 0) volume)
    (hp_pos : ∀ k < M, 0 < p k) (hpM_pos : 0 < p M)
    (hf_exp : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range M, c k * t ^ (p k - 1)) =O[𝓝[>] 0]
      (fun t ↦ t ^ (p M - 1))) :
    (fun lam : ℝ ↦
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * f t) -
        ∑ k ∈ Finset.range M, c k * Real.Gamma (p k) * lam ^ (-p k)) =O[atTop]
      (fun lam ↦ lam ^ (-p M)) := by
  have hf_Ioc1 : IntegrableOn f (Set.Ioc 0 1) volume := by
    have hbase : IntegrableOn (fun t ↦ Real.exp (-σ₀ * t) * f t) (Set.Ioc 0 1) volume :=
      hf_int.mono_set Ioc_subset_Ioi_self
    have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 1)) := by
      have h1 := hbase.aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (σ₀ * t))
          (volume.restrict (Set.Ioc 0 1)) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      refine (h2.mul h1).congr ?_
      filter_upwards with t
      rw [Pi.mul_apply, ← mul_assoc, ← Real.exp_add,
        show σ₀ * t + -σ₀ * t = 0 by ring, Real.exp_zero, one_mul]
    refine Integrable.mono' (hbase.norm.const_mul (Real.exp |σ₀|)) hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hbd : Real.exp (σ₀ * t) ≤ Real.exp |σ₀| :=
      Real.exp_le_exp.mpr ((le_abs_self (σ₀ * t)).trans (by
        rw [abs_mul, abs_of_pos ht.1]
        exact mul_le_of_le_one_right (abs_nonneg σ₀) ht.2))
    calc ‖f t‖ = Real.exp (σ₀ * t) * ‖Real.exp (-σ₀ * t) * f t‖ := by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, ← mul_assoc, ← Real.exp_add,
            show σ₀ * t + -σ₀ * t = 0 by ring, Real.exp_zero, one_mul]
      _ ≤ Real.exp |σ₀| * ‖Real.exp (-σ₀ * t) * f t‖ :=
          mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hhead := watson_laplace_interval zero_lt_one hf_Ioc1 hp_pos hpM_pos hf_exp
  let σ₁ : ℝ := max σ₀ 0
  have hf_smul : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ₀ * t) • f t) (Set.Ioi 0) volume :=
    hf_int.congr_fun (fun t _ ↦ by dsimp only; rw [smul_eq_mul]) measurableSet_Ioi
  have hσ₁_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-σ₁ * t) • f t) (Set.Ioi 1) volume := by
    have hfull := Asymptotics.integrableOn_exp_neg_mul_smul_of_le measurableSet_Ioi
      measurable_id.aemeasurable (ϕ₀ := -1) (η := 1)
      (fun t (ht : 0 < t) ↦ by dsimp; linarith) hf_smul (le_max_left σ₀ 0)
    exact (hfull.mono_set (Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun t _ ↦ by dsimp only [id_eq]) measurableSet_Ioi
  have htail : (fun lam : ℝ ↦ ∫ t in Set.Ioi (1 : ℝ), Real.exp (-lam * t) * f t) =O[atTop]
      (fun lam ↦ lam ^ (-p M)) := by
    have ho := Asymptotics.isLittleO_exp_mul_smul_setIntegral_rpow_neg measurableSet_Ioi
      measurable_id.aemeasurable zero_lt_one (ϕ₀ := 0)
      (fun t (ht : 1 < t) ↦ by simpa using ht.le) hσ₁_int (p M)
    refine (ho.congr_left fun lam ↦ ?_).isBigO
    rw [mul_zero, Real.exp_zero, one_smul]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [smul_eq_mul, id_eq]
  refine (hhead.add htail).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop σ₁] with lam hlam
  have hfull : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam * t) * f t) (Set.Ioi 0) volume := by
    have h1 := Asymptotics.integrableOn_exp_neg_mul_smul_of_le measurableSet_Ioi
      measurable_id.aemeasurable (ϕ₀ := -1) (η := 1)
      (fun t (ht : 0 < t) ↦ by dsimp; linarith) hf_smul ((le_max_left σ₀ 0).trans hlam)
    exact h1.congr_fun (fun t _ ↦ by dsimp only [id_eq]; rw [smul_eq_mul])
      measurableSet_Ioi
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hfull.mono_set Ioc_subset_Ioi_self) (hfull.mono_set (Ioi_subset_Ioi zero_le_one))
  rw [Ioc_union_Ioi_eq_Ioi zero_le_one, ← intervalIntegral.integral_of_le zero_le_one] at hsplit
  rw [hsplit]
  ring

/-- `HasPoincareExpansion` version of `watson_laplace_Ioi` for strictly increasing positive
scales. -/
theorem hasPoincareExpansion_rpow_laplace_Ioi {σ₀ : ℝ} {f : ℝ → ℝ} {p c : ℕ → ℝ} {M : ℕ}
    (hp_pos : 0 < p 0) (hp_mono : StrictMono p)
    (hf_int : IntegrableOn (fun t ↦ Real.exp (-σ₀ * t) * f t) (Set.Ioi 0) volume)
    (hf_exp : (fun t : ℝ ↦ f t - ∑ k ∈ Finset.range M, c k * t ^ (p k - 1)) =O[𝓝[>] 0]
      (fun t ↦ t ^ (p M - 1))) :
    Asymptotics.HasPoincareExpansion atTop (fun k (lam : ℝ) ↦ lam ^ (-p k))
      (fun lam ↦ ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * f t)
      (fun k ↦ c k * Real.Gamma (p k)) M := by
  rw [Asymptotics.hasPoincareExpansion_iff]
  have hp_all : ∀ k, 0 < p k := fun k ↦ by
    rcases k with _ | k
    · exact hp_pos
    · exact hp_pos.trans (hp_mono (Nat.succ_pos k))
  have hw := watson_laplace_Ioi hf_int (fun k _ ↦ hp_all k) (hp_all M) hf_exp
  refine hw.congr_left fun lam ↦ ?_
  refine congrArg (_ - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [smul_eq_mul, mul_comm (lam ^ (-p k))]

/-- Helper for upgrading `=O[atTop] (lam ^ (-b))` to `=o[atTop] (lam ^ (-a))` when `a < b`. -/
theorem isLittleO_rpow_neg_of_lt {a b : ℝ} (hab : a < b) :
    (fun lam : ℝ ↦ lam ^ (-b)) =o[atTop] (fun lam ↦ lam ^ (-a)) := by
  refine Asymptotics.isLittleO_of_tendsto'
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam h0 ↦
      absurd h0 (Real.rpow_pos_of_pos hlam _).ne') ?_
  refine (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).congr'
    ((eventually_gt_atTop (0 : ℝ)).mono fun lam hlam ↦ ?_)
  dsimp only
  rw [← Real.rpow_sub hlam]
  congr 1; ring

/-! ### 4. Analytic Local-Inverse Polynomial Matching and Change-of-Variables Reductions -/

private lemma polynomial_eval_sub_sum_range_isBigO (P : Polynomial ℝ) (N : ℕ) :
    (fun x : ℝ ↦ P.eval x - ∑ k ∈ Finset.range N, P.coeff k * x ^ k) =O[𝓝 0]
      (fun x ↦ x ^ N) := by
  let M : ℕ := max N (P.natDegree + 1)
  have hdeg : P.natDegree < M := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  have hNM : N ≤ M := le_max_left _ _
  have hsplit : (fun x : ℝ ↦ P.eval x - ∑ k ∈ Finset.range N, P.coeff k * x ^ k) =
      fun x ↦ ∑ k ∈ Finset.Ico N M, P.coeff k * x ^ k := by
    ext x
    rw [P.eval_eq_sum_range' hdeg, ← Finset.sum_range_add_sum_Ico _ hNM, add_sub_cancel_left]
  rw [hsplit]
  refine Asymptotics.IsBigO.fun_sum fun k hk ↦ ?_
  have hNk : N ≤ k := (Finset.mem_Ico.mp hk).1
  refine Asymptotics.IsBigO.const_mul_left ?_ (P.coeff k)
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, eventually_of_mem (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
  exact pow_le_pow_of_le_one (abs_nonneg x) hx.le hNk

/-- Uniqueness of Taylor coefficients for an `AnalyticAt` function matching a polynomial `P` up to
`O(x ^ N)` at `0`. -/
theorem analyticAt_coeff_eq_of_sub_eval_isBigO {f : ℝ → ℝ} {P : Polynomial ℝ} {N : ℕ}
    (hf : AnalyticAt ℝ f 0)
    (hO : (fun x : ℝ ↦ f x - P.eval x) =O[𝓝 0] (fun x ↦ x ^ N)) :
    ∀ k < N, iteratedDeriv k f 0 / (k ! : ℝ) = P.coeff k := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · intro k hk; exact (Nat.not_lt_zero k hk).elim
  obtain ⟨F, hFa, hF⟩ := hf.exists_eventuallyEq_sum_add_pow_mul N
  have hF_big :
      (fun x : ℝ ↦ f x - ∑ k ∈ Finset.range N, (x ^ k / (k ! : ℝ)) * iteratedDeriv k f 0)
        =O[𝓝 0] (fun x ↦ x ^ N) := by
    have hFb : (fun x : ℝ ↦ x ^ N * F x) =O[𝓝 0] (fun x ↦ x ^ N) := by
      simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ N) (𝓝 0)).mul
        (Asymptotics.isBigO_const_of_tendsto hFa.continuousAt.tendsto one_ne_zero)
    refine hFb.congr' (hF.mono fun x hx ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [hx]
    simp only [smul_eq_mul, add_sub_cancel_left]
  have hscale : Asymptotics.IsAsymptoticScale (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ x ^ k) :=
    fun k ↦ (Asymptotics.isAsymptoticScale_pow_nhds_zero k).mono nhdsWithin_le_nhds
  have hne : ∀ k ≤ N - 1, ∀ᶠ x in 𝓝[>] (0 : ℝ), x ^ k ≠ 0 := fun k _ ↦
    eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ pow_ne_zero k hx.ne'
  have h1 : Asymptotics.HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ x ^ k) f
      (fun k ↦ iteratedDeriv k f 0 / (k ! : ℝ)) N := by
    rw [Asymptotics.hasPoincareExpansion_iff]
    refine (hF_big.mono nhdsWithin_le_nhds).congr_left fun x ↦ ?_
    refine congrArg (f x - ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [smul_eq_mul]; ring
  have h2 : Asymptotics.HasPoincareExpansion (𝓝[>] (0 : ℝ)) (fun k (x : ℝ) ↦ x ^ k) f
      (fun k ↦ P.coeff k) N := by
    rw [Asymptotics.hasPoincareExpansion_iff]
    refine ((hO.add (polynomial_eval_sub_sum_range_isBigO P N)).mono
      nhdsWithin_le_nhds).congr_left fun x ↦ ?_
    simp only [smul_eq_mul, mul_comm (x ^ _)]
    ring
  rw [show N = (N - 1) + 1 by omega] at h1 h2
  have huniq := h1.coeff_unique hscale hne h2
  intro k hk
  exact huniq k (by omega)

/-- Derivative polynomial remainder bound for an `AnalyticAt` function matching `P` up to
`O(x ^ (K + 1))` at `0`. -/
theorem analyticAt_deriv_sub_polynomial_isBigO {f : ℝ → ℝ} {P : Polynomial ℝ} {K : ℕ}
    (hf : AnalyticAt ℝ f 0)
    (hO : (fun x : ℝ ↦ f x - P.eval x) =O[𝓝 0] (fun x ↦ x ^ (K + 1))) :
    (fun x : ℝ ↦ deriv f x - (Polynomial.derivative P).eval x) =O[𝓝 0] (fun x ↦ x ^ K) := by
  have hcoeff := analyticAt_coeff_eq_of_sub_eval_isBigO hf hO
  obtain ⟨G, hGa, hG⟩ := hf.deriv.exists_eventuallyEq_sum_add_pow_mul K
  have hG_big : (fun x : ℝ ↦
      deriv f x - ∑ j ∈ Finset.range K, (x ^ j / (j ! : ℝ)) * iteratedDeriv j (deriv f) 0)
      =O[𝓝 0] (fun x ↦ x ^ K) := by
    have hGb : (fun x : ℝ ↦ x ^ K * G x) =O[𝓝 0] (fun x ↦ x ^ K) := by
      simpa using (Asymptotics.isBigO_refl (fun x : ℝ ↦ x ^ K) (𝓝 0)).mul
        (Asymptotics.isBigO_const_of_tendsto hGa.continuousAt.tendsto one_ne_zero)
    refine hGb.congr' (hG.mono fun x hx ↦ ?_) EventuallyEq.rfl
    dsimp only
    rw [hx]
    simp only [smul_eq_mul, add_sub_cancel_left]
  have hsum_eq : ∀ x : ℝ,
      ∑ j ∈ Finset.range K, (x ^ j / (j ! : ℝ)) * iteratedDeriv j (deriv f) 0 =
        ∑ j ∈ Finset.range K, (Polynomial.derivative P).coeff j * x ^ j := by
    intro x
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjK : j < K := Finset.mem_range.mp hj
    have hc := hcoeff (j + 1) (Nat.add_lt_add_right hjK 1)
    rw [iteratedDeriv_succ'] at hc
    rw [Polynomial.coeff_derivative]
    have hj1 : (j + 1 : ℝ) ≠ 0 := by positivity
    have hfac : ((j + 1)! : ℝ) = (j + 1 : ℝ) * (j ! : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hiter : iteratedDeriv j (deriv f) 0 / (j ! : ℝ) =
        P.coeff (j + 1) * (j + 1 : ℝ) := by
      rw [← hc, hfac]
      field_simp [hj1, (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))]
    rw [← hiter]
    ring
  simp_rw [hsum_eq] at hG_big
  refine (hG_big.sub
    (polynomial_eval_sub_sum_range_isBigO (Polynomial.derivative P) K)).congr_left fun x ↦ ?_
  ring

private lemma continuous_polynomial_eval (P : Polynomial ℝ) :
    Continuous (fun x : ℝ ↦ P.eval x) := by
  simp_rw [Polynomial.eval_eq_sum_range]
  fun_prop

/-- **Analytic local-inverse polynomial matching**: if `ψ` is analytic at `0` with `ψ 0 = 0 < ψ' 0`,
`ψ(x) - Q(x) = O(x^(K+1))`, and `(Q ∘ P)(τ) - τ` has vanishing coefficients through degree `K`,
then the analytic local inverse `g` satisfies `g(τ) - P(τ) = O(τ^(K+1))`. -/
theorem localInverse_sub_polynomial_isBigO {ψ : ℝ → ℝ} {Q P : Polynomial ℝ} {K : ℕ}
    (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0) (hψ' : 0 < deriv ψ 0) (hP0 : P.eval 0 = 0)
    (hψQ : (fun x : ℝ ↦ ψ x - Q.eval x) =O[𝓝 0] (fun x ↦ x ^ (K + 1)))
    (hQP : ∀ k ≤ K, (Q.comp P - Polynomial.X).coeff k = 0) :
    (fun τ : ℝ ↦
      hψ.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'.ne' τ - P.eval τ) =O[𝓝 0]
      (fun τ ↦ τ ^ (K + 1)) := by
  let g := hψ.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'.ne'
  have hg_an : AnalyticAt ℝ g 0 := by
    have h := hψ.analyticAt_localInverse hψ'.ne'
    rwa [hψ0] at h
  have hg0 : g 0 = 0 := by
    have h := (hψ.hasStrictDerivAt.eventually_left_inverse hψ'.ne').self_of_nhds
    simpa [g, hψ0] using h
  have hg_right : ∀ᶠ τ in 𝓝 (0 : ℝ), ψ (g τ) = τ := by
    simpa [hψ0] using hψ.hasStrictDerivAt.eventually_right_inverse hψ'.ne'
  obtain ⟨δ, hδ, hδ_an⟩ := Metric.mem_nhds_iff.mp hψ.eventually_analyticAt
  have hderiv_cont : ContinuousAt (deriv ψ) 0 := hψ.deriv.continuousAt
  obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := Metric.mem_nhds_iff.mp
    (hderiv_cont.eventually (Ici_mem_nhds (half_lt_self hψ')))
  let r : ℝ := min δ δ₁
  have hr : 0 < r := lt_min hδ hδ₁
  have h_inv_bound : ∀ a ∈ Metric.ball (0 : ℝ) r, ∀ b ∈ Metric.ball (0 : ℝ) r,
      (deriv ψ 0 / 2) * |a - b| ≤ |ψ a - ψ b| := by
    intro a ha b hb
    rcases lt_trichotomy a b with hab | rfl | hba
    · have hsub : Icc a b ⊆ Metric.ball (0 : ℝ) r := (convex_ball (0 : ℝ) r).ordConnected.out ha hb
      have hd : ∀ x ∈ Ioo a b, HasDerivAt ψ (deriv ψ x) x := fun x hx ↦
        (hδ_an (Metric.ball_subset_ball (min_le_left _ _)
          (hsub (Ioo_subset_Icc_self hx)))).differentiableAt.hasDerivAt
      have hc : ContinuousOn ψ (Icc a b) := fun x hx ↦
        (hδ_an (Metric.ball_subset_ball (min_le_left _ _)
          (hsub hx))).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hab hc hd
      have hderiv_c : deriv ψ 0 / 2 ≤ deriv ψ c :=
        hδ₁_bd (Metric.ball_subset_ball (min_le_right _ _) (hsub (Ioo_subset_Icc_self hc_mem)))
      have hpos : 0 < b - a := sub_pos.mpr hab
      have hmul : deriv ψ 0 / 2 * (b - a) ≤ ψ b - ψ a := by
        rw [eq_div_iff hpos.ne'] at hc_eq
        nlinarith [hc_eq, hderiv_c]
      rw [abs_sub_comm a b, abs_of_pos hpos, abs_sub_comm (ψ a) (ψ b),
        abs_of_nonneg ((mul_pos (half_pos hψ') hpos).le.trans hmul)]
      exact hmul
    · simp
    · have hsub : Icc b a ⊆ Metric.ball (0 : ℝ) r := (convex_ball (0 : ℝ) r).ordConnected.out hb ha
      have hd : ∀ x ∈ Ioo b a, HasDerivAt ψ (deriv ψ x) x := fun x hx ↦
        (hδ_an (Metric.ball_subset_ball (min_le_left _ _)
          (hsub (Ioo_subset_Icc_self hx)))).differentiableAt.hasDerivAt
      have hc : ContinuousOn ψ (Icc b a) := fun x hx ↦
        (hδ_an (Metric.ball_subset_ball (min_le_left _ _)
          (hsub hx))).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) hba hc hd
      have hderiv_c : deriv ψ 0 / 2 ≤ deriv ψ c :=
        hδ₁_bd (Metric.ball_subset_ball (min_le_right _ _) (hsub (Ioo_subset_Icc_self hc_mem)))
      have hpos : 0 < a - b := sub_pos.mpr hba
      have hmul : deriv ψ 0 / 2 * (a - b) ≤ ψ a - ψ b := by
        rw [eq_div_iff hpos.ne'] at hc_eq
        nlinarith [hc_eq, hderiv_c]
      rw [abs_of_pos hpos, abs_of_nonneg ((mul_pos (half_pos hψ') hpos).le.trans hmul)]
      exact hmul
  have hP_ten : Tendsto (fun τ : ℝ ↦ P.eval τ) (𝓝 0) (𝓝 0) := by
    simpa [hP0] using (continuous_polynomial_eval P).tendsto 0
  have hP_big : (fun τ : ℝ ↦ P.eval τ) =O[𝓝 0] (fun τ ↦ τ) := by
    have hdvdP : Polynomial.X ∣ P :=
      Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero, hP0])
    obtain ⟨R, hR⟩ := hdvdP
    have hR_big : (fun τ : ℝ ↦ R.eval τ) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_of_tendsto (continuous_polynomial_eval R).continuousAt.tendsto
        one_ne_zero
    have hP_eq : (fun τ : ℝ ↦ P.eval τ) = fun τ ↦ τ * R.eval τ := by
      ext τ
      rw [hR, Polynomial.eval_mul, Polynomial.eval_X]
    rw [hP_eq]
    simpa using (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ) (𝓝 0)).mul hR_big
  have hQP_big :
      (fun τ : ℝ ↦ (Q.comp P - Polynomial.X).eval τ) =O[𝓝 0] (fun τ ↦ τ ^ (K + 1)) := by
    have hdvd : Polynomial.X ^ (K + 1) ∣ (Q.comp P - Polynomial.X) :=
      Polynomial.X_pow_dvd_iff.mpr fun k hk ↦ hQP k (Nat.lt_succ_iff.mp hk)
    obtain ⟨S, hS⟩ := hdvd
    have hS_big : (fun τ : ℝ ↦ S.eval τ) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) :=
      Asymptotics.isBigO_const_of_tendsto (continuous_polynomial_eval S).continuousAt.tendsto
        one_ne_zero
    have hQP_eq : (fun τ : ℝ ↦ (Q.comp P - Polynomial.X).eval τ) =
        fun τ ↦ τ ^ (K + 1) * S.eval τ := by
      ext τ
      rw [hS, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
    rw [hQP_eq]
    simpa using (Asymptotics.isBigO_refl (fun τ : ℝ ↦ τ ^ (K + 1)) (𝓝 0)).mul hS_big
  have hψP_big : (fun τ : ℝ ↦ τ - ψ (P.eval τ)) =O[𝓝 0] (fun τ ↦ τ ^ (K + 1)) := by
    have hcomp : (fun τ : ℝ ↦ Q.eval (P.eval τ) - ψ (P.eval τ)) =O[𝓝 0]
        (fun τ ↦ (P.eval τ) ^ (K + 1)) :=
      ((hψQ.neg_left).comp_tendsto hP_ten).congr_left fun τ ↦ by
        dsimp only [Function.comp_apply]; ring
    have hpow : (fun τ : ℝ ↦ (P.eval τ) ^ (K + 1)) =O[𝓝 0] (fun τ ↦ τ ^ (K + 1)) :=
      hP_big.pow (K + 1)
    refine ((hcomp.trans hpow).sub hQP_big).congr_left fun τ ↦ ?_
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X]
    ring
  have hg_ten : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [hg0] using hg_an.continuousAt.tendsto
  have hg_ball : ∀ᶠ τ in 𝓝 (0 : ℝ), g τ ∈ Metric.ball (0 : ℝ) r :=
    hg_ten (Metric.ball_mem_nhds 0 hr)
  have hP_ball : ∀ᶠ τ in 𝓝 (0 : ℝ), P.eval τ ∈ Metric.ball (0 : ℝ) r :=
    hP_ten (Metric.ball_mem_nhds 0 hr)
  have hdiff_big : (fun τ : ℝ ↦ g τ - P.eval τ) =O[𝓝 0] (fun τ ↦ τ - ψ (P.eval τ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨(deriv ψ 0 / 2)⁻¹, (hg_ball.and (hP_ball.and hg_right)).mono fun τ ⟨h1, h2, h3⟩ ↦ ?_⟩
    have hbd := h_inv_bound (g τ) h1 (P.eval τ) h2
    rw [h3] at hbd
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (le_inv_mul_iff₀ (half_pos hψ')).mpr hbd
  exact hdiff_big.trans hψP_big

/-- Derivative polynomial remainder bound for the analytic local inverse `g`. -/
theorem localInverse_deriv_sub_polynomial_isBigO {ψ : ℝ → ℝ} {Q P : Polynomial ℝ} {K : ℕ}
    (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0) (hψ' : 0 < deriv ψ 0) (hP0 : P.eval 0 = 0)
    (hψQ : (fun x : ℝ ↦ ψ x - Q.eval x) =O[𝓝 0] (fun x ↦ x ^ (K + 1)))
    (hQP : ∀ k ≤ K, (Q.comp P - Polynomial.X).coeff k = 0) :
    (fun τ : ℝ ↦
      deriv (hψ.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'.ne') τ -
        (Polynomial.derivative P).eval τ) =O[𝓝 0] (fun τ ↦ τ ^ K) := by
  have hg_an : AnalyticAt ℝ (hψ.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'.ne') 0 := by
    have h := hψ.analyticAt_localInverse hψ'.ne'
    rwa [hψ0] at h
  exact analyticAt_deriv_sub_polynomial_isBigO hg_an
    (localInverse_sub_polynomial_isBigO hψ hψ0 hψ' hP0 hψQ hQP)

/-- Exact Taylor coefficients `g'^(k)(0) / k!` of the derivative of the analytic local inverse
`g` matching `(Polynomial.derivative P).coeff k` for all `k < K`. -/
theorem localInverse_iteratedDeriv_deriv_eq {ψ : ℝ → ℝ} {Q P : Polynomial ℝ} {K : ℕ}
    (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0) (hψ' : 0 < deriv ψ 0) (hP0 : P.eval 0 = 0)
    (hψQ : (fun x : ℝ ↦ ψ x - Q.eval x) =O[𝓝 0] (fun x ↦ x ^ (K + 1)))
    (hQP : ∀ k ≤ K, (Q.comp P - Polynomial.X).coeff k = 0) :
    ∀ k < K,
      iteratedDeriv k (deriv (hψ.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'.ne')) 0 /
        (k ! : ℝ) = (Polynomial.derivative P).coeff k := by
  have hg_an : AnalyticAt ℝ (hψ.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'.ne') 0 := by
    have h := hψ.analyticAt_localInverse hψ'.ne'
    rwa [hψ0] at h
  exact analyticAt_coeff_eq_of_sub_eval_isBigO hg_an.deriv
    (localInverse_deriv_sub_polynomial_isBigO hψ hψ0 hψ' hP0 hψQ hQP)

/-- Transfers the `AnalyticAt` local-inverse derivative polynomial expansion to any right inverse
`g` defined on `(0, ∞)` (such as the global monotone inverse) satisfying `g τ → 0` and
`ψ (g τ) = τ` as `τ → 0⁺`. -/
theorem rightInverse_deriv_sub_polynomial_isBigO_nhdsGT {ψ g : ℝ → ℝ} {Q P : Polynomial ℝ}
    {K : ℕ} (hψ : AnalyticAt ℝ ψ 0) (hψ0 : ψ 0 = 0) (hψ' : 0 < deriv ψ 0) (hP0 : P.eval 0 = 0)
    (hψQ : (fun x : ℝ ↦ ψ x - Q.eval x) =O[𝓝 0] (fun x ↦ x ^ (K + 1)))
    (hQP : ∀ k ≤ K, (Q.comp P - Polynomial.X).coeff k = 0)
    (hg_lim : Tendsto g (𝓝[>] 0) (𝓝 0)) (hg_inv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ψ (g τ) = τ) :
    (fun τ : ℝ ↦ deriv g τ - (Polynomial.derivative P).eval τ) =O[𝓝[>] 0]
      (fun τ ↦ τ ^ K) := by
  let g₀ := hψ.hasStrictDerivAt.localInverse ψ (deriv ψ 0) 0 hψ'.ne'
  have hg_eq : g =ᶠ[𝓝[>] (0 : ℝ)] g₀ := by
    have hleft : ∀ᶠ x in 𝓝 (0 : ℝ), g₀ (ψ x) = x :=
      hψ.hasStrictDerivAt.eventually_left_inverse hψ'.ne'
    filter_upwards [hg_lim hleft, hg_inv] with τ h1 h2
    rw [← h1, h2]
  obtain ⟨δ, hδ, hδ_eq⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hg_eq
  have hderiv_eq : (fun τ : ℝ ↦ deriv g τ) =ᶠ[𝓝[>] (0 : ℝ)] (fun τ ↦ deriv g₀ τ) := by
    refine Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ) fun τ hτ ↦ ?_
    refine Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ)
      fun y hy ↦ hδ_eq ⟨hy.1, hy.2.le⟩)
  have hderiv0 : (fun τ : ℝ ↦ deriv g₀ τ - (Polynomial.derivative P).eval τ) =O[𝓝[>] 0]
      (fun τ ↦ τ ^ K) :=
    (localInverse_deriv_sub_polynomial_isBigO hψ hψ0 hψ' hP0 hψQ hQP).mono
      nhdsWithin_le_nhds
  refine hderiv0.congr' (hderiv_eq.mono fun τ hτ ↦ ?_) EventuallyEq.rfl
  dsimp only at hτ ⊢
  rw [← hτ]

/-- Right-sided `C^1` inverse remainder bound on `𝓝[>] 0` for non-analytic Puiseux cases
(such as `mathcalK` in Section 3): if `0 < c ≤ ψ'(g τ)` near `0⁺` and
`1 - ψ'(g τ) * D₀(τ) = O(τ^γ)` as `τ → 0⁺`, then `deriv g τ - D₀(τ) = O(τ^γ)` as `τ → 0⁺`. -/
theorem rightInverse_deriv_sub_approx_isBigO_nhdsGT {ψ ψ' g D₀ : ℝ → ℝ} {c γ : ℝ} (hc : 0 < c)
    (hψ_deriv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), HasDerivAt ψ (ψ' (g τ)) (g τ))
    (hψ_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), c ≤ ψ' (g τ))
    (hg_cont : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ContinuousAt g τ)
    (hg_inv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ψ (g τ) = τ)
    (happrox : (fun τ : ℝ ↦ 1 - ψ' (g τ) * D₀ τ) =O[𝓝[>] 0] (fun τ ↦ τ ^ γ)) :
    (fun τ : ℝ ↦ deriv g τ - D₀ τ) =O[𝓝[>] 0] (fun τ ↦ τ ^ γ) := by
  obtain ⟨δ, hδ, hδ_inv⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hg_inv
  have hderiv_g : ∀ᶠ τ in 𝓝[>] (0 : ℝ), deriv g τ = (ψ' (g τ))⁻¹ := by
    filter_upwards [Ioo_mem_nhdsGT hδ, hψ_deriv, hψ_pos, hg_cont] with τ hτ hd hpos hcont
    have hne : ψ' (g τ) ≠ 0 := (hc.trans_le hpos).ne'
    have hev : ∀ᶠ y in 𝓝 τ, ψ (g y) = y :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hτ) fun y hy ↦ hδ_inv ⟨hy.1, hy.2.le⟩
    exact (hd.of_local_left_inverse hcont hne hev).deriv
  have hinv_bd : (fun τ : ℝ ↦ (ψ' (g τ))⁻¹) =O[𝓝[>] 0] (fun _ ↦ (1 : ℝ)) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨c⁻¹, hψ_pos.mono fun τ hpos ↦ ?_⟩
    have hψ_ne : 0 < ψ' (g τ) := hc.trans_le hpos
    rw [Real.norm_of_nonneg (inv_nonneg.mpr hψ_ne.le), norm_one, mul_one]
    exact (inv_anti₀ hc hpos)
  refine (hinv_bd.mul happrox).congr' ?_ (Filter.Eventually.of_forall fun _ ↦ one_mul _)
  filter_upwards [hderiv_g, hψ_pos] with τ hdg hpos
  have hψ_ne : ψ' (g τ) ≠ 0 := (hc.trans_le hpos).ne'
  rw [hdg]
  field_simp [hψ_ne]

/-- Image of `(0, b)` under a continuous strictly increasing map `ψ` on `[0, b)` with `ψ 0 = 0`
and `ψ x → +∞` as `x → b⁻`. -/
theorem image_Ioo_zero_eq_Ioi_zero {b : ℝ} (hb : 0 < b) {ψ : ℝ → ℝ}
    (hψ_cont : ContinuousOn ψ (Set.Ico 0 b)) (hψ0 : ψ 0 = 0)
    (hψ_mono : StrictMonoOn ψ (Set.Ico 0 b)) (hψ_top : Tendsto ψ (𝓝[<] b) atTop) :
    ψ '' Set.Ioo 0 b = Set.Ioi 0 := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_Ioi, ← hψ0]
    exact hψ_mono (left_mem_Ico.mpr hb) (Ioo_subset_Ico_self hx) hx.1
  · intro τ (hτ : 0 < τ)
    have hev : ∀ᶠ x in 𝓝[<] b, x ∈ Set.Ioo 0 b ∧ τ < ψ x :=
      Filter.Eventually.and (Ioo_mem_nhdsLT hb) (hψ_top.eventually (Ioi_mem_atTop τ))
    obtain ⟨c, hc_mem, hc_lt⟩ := hev.exists
    have himg : ψ '' Set.Ioo 0 c = Set.Ioo 0 (ψ c) := by
      simpa [hψ0] using
        (hψ_cont.mono (Icc_subset_Ico_right hc_mem.2)).image_Ioo_of_strictMonoOn hc_mem.1.le
          (hψ_mono.mono (Icc_subset_Ico_right hc_mem.2))
    have hτ_mem : τ ∈ ψ '' Set.Ioo 0 c := himg ▸ ⟨hτ, hc_lt⟩
    rcases hτ_mem with ⟨x, hx, rfl⟩
    exact ⟨x, ⟨hx.1, hx.2.trans hc_mem.2⟩, rfl⟩

/-- Change-of-variables properties for a right inverse `g` of a strictly monotone differentiable
map `ψ` mapping an open set `s` bijectively onto `(0, ∞)`. -/
theorem strictMonoOn_and_hasDerivAt_inverse {s : Set ℝ} (hs_open : IsOpen s)
    {ψ ψ' g : ℝ → ℝ} (hψ_mono : StrictMonoOn ψ s) (hψ_img : ψ '' s = Set.Ioi 0)
    (hψ_deriv : ∀ x ∈ s, HasDerivAt ψ (ψ' x) x) (hψ_pos : ∀ x ∈ s, 0 < ψ' x)
    (hg_mem : ∀ τ ∈ Set.Ioi (0 : ℝ), g τ ∈ s) (hg_inv : ∀ τ ∈ Set.Ioi (0 : ℝ), ψ (g τ) = τ) :
    StrictMonoOn g (Set.Ioi 0) ∧ g '' Set.Ioi 0 = s ∧
      ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivAt g (ψ' (g τ))⁻¹ τ := by
  have hg_mono : StrictMonoOn g (Set.Ioi 0) := by
    intro τ₁ hτ₁ τ₂ hτ₂ hlt
    by_contra! hle
    have hmono := hψ_mono.monotoneOn (hg_mem τ₂ hτ₂) (hg_mem τ₁ hτ₁) hle
    rw [hg_inv τ₁ hτ₁, hg_inv τ₂ hτ₂] at hmono
    exact hlt.not_ge hmono
  have hg_img : g '' Set.Ioi 0 = s := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨τ, hτ, rfl⟩; exact hg_mem τ hτ
    · intro x hx
      have hψx : ψ x ∈ Set.Ioi 0 := hψ_img ▸ ⟨x, hx, rfl⟩
      refine ⟨ψ x, hψx, hψ_mono.injOn (hg_mem (ψ x) hψx) hx ?_⟩
      exact hg_inv (ψ x) hψx
  refine ⟨hg_mono, hg_img, fun τ hτ ↦ ?_⟩
  have hcont : ContinuousAt g τ := by
    refine hg_mono.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds hτ) ?_
    rw [hg_img]
    exact hs_open.mem_nhds (hg_mem τ hτ)
  have hev : ∀ᶠ y in 𝓝 τ, ψ (g y) = y :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hτ) hg_inv
  exact (hψ_deriv (g τ) (hg_mem τ hτ)).of_local_left_inverse hcont
    (hψ_pos (g τ) (hg_mem τ hτ)).ne' hev

/-- General change-of-variables formula on an open measurable set `s` mapped onto `(0, ∞)` by `ψ`
with right inverse `g`. -/
theorem integrableOn_iff_and_integral_eq_inverse {s : Set ℝ} (hs_open : IsOpen s)
    {ψ ψ' g : ℝ → ℝ} (hψ_mono : StrictMonoOn ψ s) (hψ_img : ψ '' s = Set.Ioi 0)
    (hψ_deriv : ∀ x ∈ s, HasDerivAt ψ (ψ' x) x) (hψ_pos : ∀ x ∈ s, 0 < ψ' x)
    (hg_mem : ∀ τ ∈ Set.Ioi (0 : ℝ), g τ ∈ s) (hg_inv : ∀ τ ∈ Set.Ioi (0 : ℝ), ψ (g τ) = τ)
    (F : ℝ → ℝ) :
    (IntegrableOn F s volume ↔ IntegrableOn (fun τ ↦ deriv g τ * F (g τ)) (Set.Ioi 0) volume) ∧
      (∫ x in s, F x = ∫ τ in Set.Ioi (0 : ℝ), deriv g τ * F (g τ)) := by
  obtain ⟨hg_mono, hg_img, hg_deriv⟩ :=
    strictMonoOn_and_hasDerivAt_inverse hs_open hψ_mono hψ_img hψ_deriv hψ_pos hg_mem hg_inv
  have hderiv_within : ∀ τ ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt g (deriv g τ) (Set.Ioi 0) τ :=
    fun τ hτ ↦ by rw [(hg_deriv τ hτ).deriv]; exact (hg_deriv τ hτ).hasDerivWithinAt
  have hderiv_pos : ∀ τ ∈ Set.Ioi (0 : ℝ), 0 ≤ deriv g τ := fun τ hτ ↦ by
    rw [(hg_deriv τ hτ).deriv]
    exact (inv_pos.mpr (hψ_pos (g τ) (hg_mem τ hτ))).le
  have hint := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    hderiv_within hg_mono.injOn F
  have heq := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    hderiv_within hg_mono.injOn F
  rw [hg_img] at hint heq
  refine ⟨?_, ?_⟩
  · rw [hint]
    refine integrableOn_congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
    rw [smul_eq_mul, abs_of_nonneg (hderiv_pos τ hτ)]
  · rw [heq]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    rw [smul_eq_mul, abs_of_nonneg (hderiv_pos τ hτ)]

/-- Change-of-variables reduction for Laplace integrals `∫ x in s, exp (-lam * ψ x)` to
`∫ τ in Ioi 0, exp (-lam * τ) * deriv g τ` on `[0, b)` or `[0, ∞)`. -/
theorem integral_exp_neg_mul_eq_inverse {s : Set ℝ} (hs_open : IsOpen s)
    {ψ ψ' g : ℝ → ℝ} (hψ_mono : StrictMonoOn ψ s) (hψ_img : ψ '' s = Set.Ioi 0)
    (hψ_deriv : ∀ x ∈ s, HasDerivAt ψ (ψ' x) x) (hψ_pos : ∀ x ∈ s, 0 < ψ' x)
    (hg_mem : ∀ τ ∈ Set.Ioi (0 : ℝ), g τ ∈ s) (hg_inv : ∀ τ ∈ Set.Ioi (0 : ℝ), ψ (g τ) = τ)
    (lam : ℝ) :
    (IntegrableOn (fun x ↦ Real.exp (-lam * ψ x)) s volume ↔
        IntegrableOn (fun τ ↦ Real.exp (-lam * τ) * deriv g τ) (Set.Ioi 0) volume) ∧
      (∫ x in s, Real.exp (-lam * ψ x) =
        ∫ τ in Set.Ioi (0 : ℝ), Real.exp (-lam * τ) * deriv g τ) := by
  obtain ⟨hint, heq⟩ := integrableOn_iff_and_integral_eq_inverse hs_open hψ_mono hψ_img hψ_deriv
    hψ_pos hg_mem hg_inv (fun x ↦ Real.exp (-lam * ψ x))
  refine ⟨?_, ?_⟩
  · rw [hint]
    refine integrableOn_congr_fun (fun τ hτ ↦ ?_) measurableSet_Ioi
    rw [hg_inv τ hτ, mul_comm]
  · rw [heq]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ ?_
    rw [hg_inv τ hτ, mul_comm]

/-- Change of variable `w = τ ^ p` (`0 < p`) reducing `∫_0^∞ e^{-λ τ^p} f(τ) dτ` to a standard
Laplace integral `∫_0^∞ e^{-λ w} (p⁻¹ w^{p⁻¹ - 1} f(w^{p⁻¹})) dw`. -/
theorem integral_Ioi_exp_neg_mul_rpow_mul {p : ℝ} (hp : 0 < p) (lam : ℝ) (f : ℝ → ℝ) :
    (IntegrableOn (fun τ : ℝ ↦ Real.exp (-lam * τ ^ p) * f τ) (Set.Ioi 0) volume ↔
        IntegrableOn (fun w : ℝ ↦
          Real.exp (-lam * w) * (p⁻¹ * w ^ (p⁻¹ - 1) * f (w ^ p⁻¹))) (Set.Ioi 0) volume) ∧
      (∫ τ in Set.Ioi (0 : ℝ), Real.exp (-lam * τ ^ p) * f τ =
        ∫ w in Set.Ioi (0 : ℝ),
          Real.exp (-lam * w) * (p⁻¹ * w ^ (p⁻¹ - 1) * f (w ^ p⁻¹))) := by
  let G : ℝ → ℝ := fun w ↦ Real.exp (-lam * w) * (p⁻¹ * w ^ (p⁻¹ - 1) * f (w ^ p⁻¹))
  have hcongr : ∀ τ ∈ Set.Ioi (0 : ℝ),
      (|p| * τ ^ (p - 1)) • G (τ ^ p) = Real.exp (-lam * τ ^ p) * f τ := by
    intro τ (hτ : 0 < τ)
    have hτp : 0 < τ ^ p := Real.rpow_pos_of_pos hτ p
    have hinv : (τ ^ p) ^ p⁻¹ = τ := by
      rw [← Real.rpow_mul hτ.le, mul_inv_cancel₀ hp.ne', Real.rpow_one]
    have hpow : τ ^ (p - 1) * (τ ^ p) ^ (p⁻¹ - 1) = 1 := by
      rw [← Real.rpow_mul hτ.le, ← Real.rpow_add hτ,
        show p - 1 + p * (p⁻¹ - 1) = 0 by field_simp [hp.ne']; ring, Real.rpow_zero]
    dsimp only [G]
    rw [smul_eq_mul, abs_of_pos hp, hinv]
    calc p * τ ^ (p - 1) * (Real.exp (-lam * τ ^ p) * (p⁻¹ * (τ ^ p) ^ (p⁻¹ - 1) * f τ))
        = (p * p⁻¹) * (τ ^ (p - 1) * (τ ^ p) ^ (p⁻¹ - 1)) * (Real.exp (-lam * τ ^ p) * f τ) := by
          ring
      _ = Real.exp (-lam * τ ^ p) * f τ := by rw [mul_inv_cancel₀ hp.ne', hpow, one_mul, one_mul]
  refine ⟨?_, ?_⟩
  · rw [← integrableOn_Ioi_comp_rpow_iff G hp.ne']
    exact integrableOn_congr_fun (fun τ hτ ↦ (hcongr τ hτ).symm) measurableSet_Ioi
  · rw [← integral_comp_rpow_Ioi G hp.ne']
    exact setIntegral_congr_fun measurableSet_Ioi fun τ hτ ↦ (hcongr τ hτ).symm

end Papers.arxiv_2102_02663

end
