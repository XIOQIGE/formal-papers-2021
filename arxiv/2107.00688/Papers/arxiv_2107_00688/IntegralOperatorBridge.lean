module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Alberto Grünbaum, "Commuting integral and
   differential operators and the master symmetries of the Korteweg–de Vries equation",
   arXiv:2107.00688, https://arxiv.org/abs/2107.00688, DOI:
   https://doi.org/10.1088/1361-6420/ac11c6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Papers.arxiv_2107_00688.BesselModule
public import Papers.arxiv_2107_00688.OperatorAlgebra

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.UniformSpace.CompactConvergence
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

/-!
# `L²([-G, G], dz)` Integral Operators, Dense Test Domains, and Divergence-Form Commutation

This module builds the `L²([-G, G], dz)` functional-analytic bridge connecting the pointwise
commutation theorems in `BesselModule` and the divergence-form differential operator
`LOp.divOpEval` in `OperatorAlgebra` to bounded integral operators via `TauCeti.integralOperatorLp`.

## Main declarations

* `intervalMeasure`, `integralOpFun`, `integralOpOnIcc`, `coeFn_integralOpOnIcc`,
  `memLp_of_continuousOn_Icc`, `memLp_of_contDiff`, `integralOpOnIcc_toLp`.
* `VanishesNearZero`, `smoothLpSet`, `smoothVanishingNearZeroLpSet`,
  `dense_smoothVanishingNearZero_Lp`, `dense_smooth_Lp`.
* `iteratedDeriv_sq_sub_sq_pow_mul_right`, `iteratedDeriv_sq_sub_sq_pow_mul_neg`,
  `integral_iteratedDeriv_mul_eq_of_boundary_zero`, `divOpEval_ibp_smooth`,
  `divOpEval_smooth_of_vanishesNearZero`, `divOpEval_ibp_vanishesNearZero`.
* `continuous_integralOpFun`, `integralOpOnIcc_toLp_integralOpFun`,
  `contDiffOn_intervalIntegral_of_contDiffOn`, `iteratedDeriv_intervalIntegral_of_contDiffOn`,
  `divOpEval_intervalIntegral_of_contDiffOn`, `divOpEval_integralOpFun_commutes_of_smooth`,
  `divOpEval_integralOp_commutes_of_smooth`, `divOpEval_integralOpFun_commutes_of_vanishesNearZero`,
  `memLp_divOpEval_of_vanishesNearZero`, `memLp_divOpEval_integralOpFun_of_vanishesNearZero`,
  `divOpEval_integralOp_commutes_of_vanishesNearZero`, `fourierKernel_Lp_commutes`,
  `slepianKernel_Lp_commutes`.

## Source correspondence

* Supports the `L²([-G, G], dz)` integral-differential commutation claims in
  `main.tex` (`arXiv:2107.00688`), Section 1.3 (lines 328–345) and
  Section 5 (lines 989–1021).
-/

public section

namespace Papers.arxiv_2107_00688

open MeasureTheory Set Filter
open scoped Topology ContDiff Interval ENNReal NNReal

/-! ### 1. Interval Measure `L²([-G, G], dz)` and Schur-Bounded Integral Operators -/

/-- Lebesgue measure restricted to the symmetric closed interval `[-G, G]`. -/
noncomputable abbrev intervalMeasure (G : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc (-G) G)

instance instIsFiniteMeasureIntervalMeasure (G : ℝ) : IsFiniteMeasure (intervalMeasure G) :=
  ⟨by simp [intervalMeasure]⟩

instance instWeaklyRegularIntervalMeasure (G : ℝ) :
    (intervalMeasure G).WeaklyRegular :=
  Measure.WeaklyRegular.restrict_of_measure_ne_top isCompact_Icc.measure_lt_top.ne

/-- Unbundled integral operator `u ↦ (z₁ ↦ ∫ z₂ in (-G)..G, K z₁ z₂ * u z₂)`. -/
noncomputable def integralOpFun (K : ℝ → ℝ → ℂ) (G : ℝ) (u : ℝ → ℂ) (z₁ : ℝ) : ℂ :=
  ∫ z₂ in (-G)..G, K z₁ z₂ * u z₂

theorem integralOpFun_def (K : ℝ → ℝ → ℂ) (G : ℝ) (u : ℝ → ℂ) (z₁ : ℝ) :
    integralOpFun K G u z₁ = ∫ z₂ in (-G)..G, K z₁ z₂ * u z₂ := by
  simp [integralOpFun]

@[simp]
theorem integralOpFun_apply (K : ℝ → ℝ → ℂ) (G : ℝ) (u : ℝ → ℂ) (z₁ : ℝ) :
    integralOpFun K G u z₁ = ∫ z₂ in (-G)..G, K z₁ z₂ * u z₂ := by
  simp [integralOpFun]

/-- For `0 ≤ G`, the interval integral over `(-G)..G` equals the set integral on `[-G, G]`. -/
theorem intervalIntegral_eq_setIntegral_Icc {f : ℝ → ℂ} {G : ℝ} (hG : 0 ≤ G) :
    (∫ z₂ in (-G)..G, f z₂) = ∫ z₂ in Set.Icc (-G) G, f z₂ := by
  have hle : -G ≤ G := by linarith
  rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Continuity of `z₁ ↦ ∫ z₂ in [-G, G], K z₁ z₂ * u z₂` for continuous `K` and `u`. -/
theorem continuous_setIntegral_Icc_mul {K : ℝ → ℝ → ℂ} (hK : Continuous (Function.uncurry K))
    {u : ℝ → ℂ} (hu : Continuous u) (G : ℝ) :
    Continuous (fun z₁ ↦ ∫ z₂ in Set.Icc (-G) G, K z₁ z₂ * u z₂) := by
  by_cases hG : 0 ≤ G
  · have heq : (fun z₁ ↦ ∫ z₂ in Set.Icc (-G) G, K z₁ z₂ * u z₂) =
        fun z₁ ↦ ∫ z₂ in (-G)..G, K z₁ z₂ * u z₂ :=
      funext fun z₁ ↦ (intervalIntegral_eq_setIntegral_Icc hG).symm
    rw [heq]
    have hcd : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.2) :=
      contDiff_zero.mpr (hK.mul (hu.comp continuous_snd))
    exact hcd.parametric_intervalIntegral.continuous
  · have hIcc : Set.Icc (-G) G = ∅ := Set.Icc_eq_empty (by linarith)
    simp only [hIcc, Measure.restrict_empty, integral_zero_measure]
    exact continuous_const

/-- Any function continuous on `[-G, G]` belongs to `L²([-G, G], dz)`. -/
theorem memLp_of_continuousOn_Icc {u : ℝ → ℂ} {G : ℝ}
    (hu : ContinuousOn u (Set.Icc (-G) G)) :
    MemLp u 2 (intervalMeasure G) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hu
  refine MemLp.of_bound (hu.aestronglyMeasurable measurableSet_Icc) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
  exact hC z hz

/-- Any globally `C^∞` function belongs to `L²([-G, G], dz)`. -/
theorem memLp_of_contDiff {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (G : ℝ) :
    MemLp u 2 (intervalMeasure G) :=
  memLp_of_continuousOn_Icc hu.continuous.continuousOn

/-- Bounded linear integral operator on `L²([-G, G], dz)` associated with a continuous kernel
`K : ℝ → ℝ → ℂ`, constructed via Schur's test (`TauCeti.integralOperatorLp`). -/
noncomputable def integralOpOnIcc (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K))
    (G : ℝ) :
    Lp ℂ 2 (intervalMeasure G) →L[ℂ] Lp ℂ 2 (intervalMeasure G) := by
  let Kop : ℝ → ℝ → ℂ →L[ℂ] ℂ := fun z₁ z₂ ↦ K z₁ z₂ • ContinuousLinearMap.id ℂ ℂ
  have hKop_cont : Continuous (Function.uncurry Kop) :=
    (hK.comp continuous_id).smul continuous_const
  let S : Set (ℝ × ℝ) := Set.Icc (-G) G ×ˢ Set.Icc (-G) G
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  let C : ℝ := Classical.choose (hS.exists_bound_of_continuousOn hK.continuousOn)
  have hC : ∀ p ∈ S, ‖K p.1 p.2‖ ≤ C :=
    Classical.choose_spec (hS.exists_bound_of_continuousOn hK.continuousOn)
  let Cnn : ℝ≥0 := Real.toNNReal C
  let B : ℝ≥0 := Cnn * (intervalMeasure G Set.univ).toNNReal
  have hCnn : ∀ z₁ ∈ Set.Icc (-G) G, ∀ z₂ ∈ Set.Icc (-G) G, ‖Kop z₁ z₂‖ₑ ≤ (Cnn : ℝ≥0∞) := by
    intro z₁ hz₁ z₂ hz₂
    have hnorm : ‖Kop z₁ z₂‖ = ‖K z₁ z₂‖ := by
      simp [Kop, norm_smul]
    rw [eNorm_eq_nnNorm, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnNorm, hnorm]
    exact (hC (z₁, z₂) ⟨hz₁, hz₂⟩).trans (Real.le_coe_toNNReal C)
  have hvol : (Cnn : ℝ≥0∞) * intervalMeasure G Set.univ = (B : ℝ≥0∞) := by
    simp only [B, ENNReal.coe_mul, ENNReal.coe_toNNReal (measure_ne_top (intervalMeasure G) _)]
  have hrow : ∀ᵐ z₁ ∂intervalMeasure G, ∫⁻ z₂, ‖Kop z₁ z₂‖ₑ ∂intervalMeasure G ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z₁ hz₁
    calc ∫⁻ z₂, ‖Kop z₁ z₂‖ₑ ∂intervalMeasure G
        ≤ ∫⁻ _z₂, (Cnn : ℝ≥0∞) ∂intervalMeasure G := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with z₂ hz₂
          exact hCnn z₁ hz₁ z₂ hz₂
      _ = (Cnn : ℝ≥0∞) * intervalMeasure G Set.univ := lintegral_const (Cnn : ℝ≥0∞)
      _ = B := hvol
  have hcol : ∀ᵐ z₂ ∂intervalMeasure G, ∫⁻ z₁, ‖Kop z₁ z₂‖ₑ ∂intervalMeasure G ≤ B := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with z₂ hz₂
    calc ∫⁻ z₁, ‖Kop z₁ z₂‖ₑ ∂intervalMeasure G
        ≤ ∫⁻ _z₁, (Cnn : ℝ≥0∞) ∂intervalMeasure G := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Icc] with z₁ hz₁
          exact hCnn z₁ hz₁ z₂ hz₂
      _ = (Cnn : ℝ≥0∞) * intervalMeasure G Set.univ := lintegral_const (Cnn : ℝ≥0∞)
      _ = B := hvol
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact TauCeti.integralOperatorLp Kop 2 hKop_cont.aestronglyMeasurable hrow hcol

/-- Almost-everywhere pointwise action of `integralOpOnIcc`. -/
theorem coeFn_integralOpOnIcc (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K))
    (G : ℝ) (u : Lp ℂ 2 (intervalMeasure G)) :
    (integralOpOnIcc K hK G u : ℝ → ℂ) =ᵐ[intervalMeasure G]
      fun z₁ ↦ ∫ z₂ in Set.Icc (-G) G, K z₁ z₂ * u z₂ := by
  have : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  filter_upwards [TauCeti.coeFn_integralOperatorLp (μ := intervalMeasure G) (ν := intervalMeasure G)
    (p := 2) (K := fun z₁ z₂ ↦ K z₁ z₂ • ContinuousLinearMap.id ℂ ℂ)
    (hK := (hK.smul continuous_const).aestronglyMeasurable) u] with z₁ hz₁
  simpa [integralOpOnIcc] using hz₁

/-- Action of `integralOpOnIcc` on `MemLp.toLp u`. -/
theorem integralOpOnIcc_toLp (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K)) {G : ℝ}
    {u : ℝ → ℂ} (hu : MemLp u 2 (intervalMeasure G)) {w : ℝ → ℂ}
    (hw : MemLp w 2 (intervalMeasure G))
    (heq : w =ᵐ[intervalMeasure G] fun z₁ ↦ ∫ z₂ in Set.Icc (-G) G, K z₁ z₂ * u z₂) :
    integralOpOnIcc K hK G (hu.toLp u) = hw.toLp w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_integralOpOnIcc K hK G (hu.toLp u), hw.coeFn_toLp, heq] with z₁ h1 h2 h3
  rw [h1, h2, h3]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with z₂ hz₂
  rw [hz₂]

/-! ### 2. Smooth Test Domains and Density in `L²([-G, G], dz)` -/

/-- A function vanishes near `0` if it is identically zero on some symmetric neighborhood
`(-δ, δ)`. -/
def VanishesNearZero (u : ℝ → ℂ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Set.Ioo (-δ) δ, u z = 0

theorem vanishesNearZero_def (u : ℝ → ℂ) :
    VanishesNearZero u ↔ ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ Set.Ioo (-δ) δ, u z = 0 :=
  Iff.rfl

/-- Subspace of `L²([-G, G], dz)` represented by globally `C^∞` functions. -/
def smoothLpSet (G : ℝ) : Set (Lp ℂ 2 (intervalMeasure G)) :=
  {f | ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ ∃ hu : MemLp u 2 (intervalMeasure G), hu.toLp u = f}

theorem smoothLpSet_def (G : ℝ) (f : Lp ℂ 2 (intervalMeasure G)) :
    f ∈ smoothLpSet G ↔
      ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ ∃ hu : MemLp u 2 (intervalMeasure G), hu.toLp u = f :=
  Iff.rfl

/-- Subspace of `L²([-G, G], dz)` represented by globally `C^∞` functions vanishing near `0`. -/
def smoothVanishingNearZeroLpSet (G : ℝ) : Set (Lp ℂ 2 (intervalMeasure G)) :=
  {f | ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ VanishesNearZero u ∧
    ∃ hu : MemLp u 2 (intervalMeasure G), hu.toLp u = f}

theorem smoothVanishingNearZeroLpSet_def (G : ℝ) (f : Lp ℂ 2 (intervalMeasure G)) :
    f ∈ smoothVanishingNearZeroLpSet G ↔
      ∃ u : ℝ → ℂ, ContDiff ℝ ∞ u ∧ VanishesNearZero u ∧
        ∃ hu : MemLp u 2 (intervalMeasure G), hu.toLp u = f :=
  Iff.rfl

private theorem norm_toLp_sub_le_of_bound {G C : ℝ} (hC : 0 ≤ C) {u v : ℝ → ℂ}
    (hu : MemLp u 2 (intervalMeasure G)) (hv : MemLp v 2 (intervalMeasure G))
    (hle : ∀ x ∈ Set.Icc (-G) G, ‖u x - v x‖ ≤ C) :
    ‖hu.toLp u - hv.toLp v‖ ≤ C * (intervalMeasure G Set.univ).toReal ^ (1 / 2 : ℝ) := by
  rw [← MemLp.toLp_sub hu hv, Lp.norm_toLp _ (hu.sub hv)]
  have hel : eLpNorm (u - v) 2 (intervalMeasure G) ≤
      ENNReal.ofReal C * intervalMeasure G Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) := by
    have hec : eLpNorm (fun _ : ℝ ↦ C) 2 (intervalMeasure G) =
        ‖C‖ₑ * intervalMeasure G Set.univ ^ (1 / (2 : ℝ≥0∞).toReal) :=
      eLpNorm_const' C (by norm_num) ENNReal.ofNat_ne_top
    have he : eLpNorm (u - v) 2 (intervalMeasure G) ≤
        eLpNorm (fun _ : ℝ ↦ C) 2 (intervalMeasure G) := by
      refine eLpNorm_mono_ae (hu.sub hv).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      simpa [Real.norm_of_nonneg hC] using hle x hx
    rw [hec, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hC] at he
    exact he
  have htr := ENNReal.toReal_mono (by finiteness) hel
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, ← ENNReal.toReal_rpow] at htr
  simpa using htr

/-- Globally `C^∞` functions vanishing near `0` are dense in `L²([-G, G], dz)`. -/
theorem dense_smoothVanishingNearZero_Lp (G : ℝ) :
    Dense (smoothVanishingNearZeroLpSet G) := by
  rw [Metric.dense_iff]
  intro f ε hε
  have hp2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have he3 : (0 : ℝ) < ε / 3 := by positivity
  obtain ⟨g, hg_dist, hg_mem⟩ := (Lp.memLp f).exists_boundedContinuous_eLpNorm_sub_le hp2
    (ENNReal.ofReal_pos.mpr he3).ne'
  have h1 : ‖f - hg_mem.toLp g‖ ≤ ε / 3 := by
    rw [← Lp.toLp_coeFn f (Lp.memLp f), ← MemLp.toLp_sub (Lp.memLp f) hg_mem,
      Lp.norm_toLp _ ((Lp.memLp f).sub hg_mem)]
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist
    rwa [ENNReal.toReal_ofReal he3.le] at htr
  let M : ℝ := ‖g‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := (ε / (8 * M)) ^ 2
  have hδ : 0 < δ := by positivity
  have hδ_bound : M * Real.sqrt (4 * δ) < ε / 3 := by
    have hsq : Real.sqrt (4 * δ) = ε / (4 * M) := by
      have h4d : (4 : ℝ) * δ = (ε / (4 * M)) ^ 2 := by
        dsimp [δ]
        ring
      rw [h4d, Real.sqrt_sq (by positivity)]
    have hmul : M * (ε / (4 * M)) = ε / 4 := by field_simp [hM.ne']
    rw [hsq, hmul]
    linarith
  let b₁ : ContDiffBump (0 : ℝ) := ⟨δ, 2 * δ, hδ, by linarith⟩
  let ψ₁ : ℝ → ℝ := fun x ↦ 1 - b₁ x
  let g₁ : ℝ → ℂ := fun x ↦ (ψ₁ x : ℂ) * g x
  have hg₁_cont : Continuous g₁ :=
    (Complex.continuous_ofReal.comp (continuous_const.sub b₁.continuous)).mul g.continuous
  have hg₁_mem : MemLp g₁ 2 (intervalMeasure G) :=
    memLp_of_continuousOn_Icc hg₁_cont.continuousOn
  have h2 : ‖hg_mem.toLp g - hg₁_mem.toLp g₁‖ < ε / 3 := by
    rw [← MemLp.toLp_sub hg_mem hg₁_mem, Lp.norm_toLp _ (hg_mem.sub hg₁_mem)]
    let ind : ℝ → ℝ := (Set.Ioo (-2 * δ) (2 * δ)).indicator (fun _ ↦ M)
    have hind : eLpNorm ((g : ℝ → ℂ) - g₁) 2 (intervalMeasure G) ≤ eLpNorm ind 2 volume := by
      refine (eLpNorm_mono_real (hg_mem.sub hg₁_mem).aestronglyMeasurable fun x ↦ ?_).trans
        (eLpNorm_mono_measure _ Measure.restrict_le_self)
      have hsub : (g : ℝ → ℂ) x - g₁ x = (b₁ x : ℂ) * g x := by
        dsimp [g₁, ψ₁]; push_cast; ring
      rw [Pi.sub_apply, hsub, norm_mul, Complex.norm_real]
      by_cases hx : x ∈ Metric.ball (0 : ℝ) (2 * δ)
      · have hx' : x ∈ Set.Ioo (-2 * δ) (2 * δ) := by
          rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hx
          exact ⟨by linarith, by linarith⟩
        dsimp [ind]
        rw [abs_of_nonneg b₁.nonneg, Set.indicator_of_mem hx']
        calc b₁ x * ‖g x‖ ≤ 1 * ‖g‖ :=
            mul_le_mul b₁.le_one (g.norm_coe_le_norm x) (norm_nonneg _) zero_le_one
          _ ≤ M := by dsimp [M]; linarith
      · have hx0 : b₁ x = 0 := b₁.zero_of_le_dist (by simpa [Metric.mem_ball] using hx)
        rw [hx0, norm_zero, zero_mul]
        exact Set.indicator_nonneg (fun _ _ ↦ hM.le) x
    have heind : eLpNorm ind 2 volume = ENNReal.ofReal M * (volume (Set.Ioo (-2 * δ) (2 * δ))) ^
        (1 / (2 : ℝ≥0∞).toReal) := by
      rw [eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet (by norm_num) (by norm_num),
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg hM.le]
    have hvol : volume (Set.Ioo (-2 * δ) (2 * δ)) = ENNReal.ofReal (4 * δ) := by
      rw [Real.volume_Ioo]; congr 1; ring
    rw [heind, hvol, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ 4 * δ)
        (by positivity : 0 ≤ (1 / 2 : ℝ)),
      ← ENNReal.ofReal_mul hM.le] at hind
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hind
    rw [ENNReal.toReal_ofReal (by positivity)] at htr
    rw [← Real.sqrt_eq_rpow] at htr
    exact htr.trans_lt hδ_bound
  let volSqrt : ℝ := (intervalMeasure G Set.univ).toReal ^ (1 / 2 : ℝ)
  let η : ℝ := ε / (3 * (volSqrt + 1))
  have hη : 0 < η := by positivity
  have hdense := (mem_closure_iff_nhds_basis
    (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity)).mp
    (ContinuousMap.dense_setOfPred_contDiff ⟨g₁, hg₁_cont⟩) (Set.Icc (-G) G, η)
    ⟨isCompact_Icc, hη⟩
  obtain ⟨φ₀, hφ₀_cd, hφ₀_dist⟩ := hdense
  let b₂ : ContDiffBump (0 : ℝ) := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let ψ₂ : ℝ → ℝ := fun x ↦ 1 - b₂ x
  let φ : ℝ → ℂ := fun x ↦ (ψ₂ x : ℂ) * φ₀ x
  have hφ_cd : ContDiff ℝ ∞ φ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub b₂.contDiff)).mul hφ₀_cd
  have hφ_van : VanishesNearZero φ := by
    refine ⟨δ / 2, half_pos hδ, fun z hz ↦ ?_⟩
    have hz_cb : z ∈ Metric.closedBall (0 : ℝ) (δ / 2) := by
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
      exact ⟨hz.1.le, hz.2.le⟩
    have hb2 : b₂ z = 1 := b₂.one_of_mem_closedBall hz_cb
    simp [φ, ψ₂, hb2]
  have hφ_mem : MemLp φ 2 (intervalMeasure G) := memLp_of_contDiff hφ_cd G
  have h3 : ‖hg₁_mem.toLp g₁ - hφ_mem.toLp φ‖ < ε / 3 := by
    have hle : ∀ x ∈ Set.Icc (-G) G, ‖g₁ x - φ x‖ ≤ η := by
      intro x hx
      have hψ_prod : ψ₂ x * ψ₁ x = ψ₁ x := by
        by_cases hxδ : |x| ≤ δ
        · have hx_cb : x ∈ Metric.closedBall (0 : ℝ) δ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hxδ
          have hb1 : b₁ x = 1 := b₁.one_of_mem_closedBall hx_cb
          simp [ψ₁, hb1]
        · have hx_nb : δ ≤ dist x (0 : ℝ) := by
            simpa [dist_zero_right] using le_of_not_ge hxδ
          have hb2 : b₂ x = 0 := b₂.zero_of_le_dist hx_nb
          simp [ψ₂, hb2]
      have hdiff : g₁ x - φ x = (ψ₂ x : ℂ) * (g₁ x - φ₀ x) := by
        dsimp [φ]
        calc g₁ x - (ψ₂ x : ℂ) * φ₀ x
            = (ψ₂ x : ℂ) * g₁ x - (ψ₂ x : ℂ) * φ₀ x := by
              congr 1; dsimp [g₁]; rw [← mul_assoc, ← Complex.ofReal_mul, hψ_prod]
          _ = (ψ₂ x : ℂ) * (g₁ x - φ₀ x) := by ring
      have hψ2_bd : |ψ₂ x| ≤ 1 := by
        dsimp [ψ₂]
        exact abs_le.mpr ⟨by linarith [b₂.le_one (x := x)], by linarith [b₂.nonneg (x := x)]⟩
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |ψ₂ x| * ‖g₁ x - φ₀ x‖ ≤ 1 * dist (g₁ x) (φ₀ x) :=
            mul_le_mul hψ2_bd (by rw [dist_eq_norm]) (norm_nonneg _) zero_le_one
        _ ≤ η := by rw [one_mul, dist_comm]; exact (hφ₀_dist x hx).le
    refine (norm_toLp_sub_le_of_bound hη.le hg₁_mem hφ_mem hle).trans_lt ?_
    have hlt : η * volSqrt < η * (volSqrt + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hη
    have hvs1 : volSqrt + 1 ≠ 0 := by
      have hvs : 0 ≤ volSqrt := Real.rpow_nonneg ENNReal.toReal_nonneg _
      linarith
    have hmul_η : η * (volSqrt + 1) = ε / 3 := by dsimp [η]; field_simp [hvs1]
    rwa [hmul_η] at hlt
  refine ⟨hφ_mem.toLp φ, ?_, ⟨φ, hφ_cd, hφ_van, hφ_mem, rfl⟩⟩
  rw [Metric.mem_ball, dist_comm]
  calc dist f (hφ_mem.toLp φ)
      ≤ dist f (hg_mem.toLp g) + dist (hg_mem.toLp g) (hg₁_mem.toLp g₁) +
          dist (hg₁_mem.toLp g₁) (hφ_mem.toLp φ) := dist_triangle4 _ _ _ _
    _ = ‖f - hg_mem.toLp g‖ + ‖hg_mem.toLp g - hg₁_mem.toLp g₁‖ +
          ‖hg₁_mem.toLp g₁ - hφ_mem.toLp φ‖ := by simp [dist_eq_norm]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Globally `C^∞` functions are dense in `L²([-G, G], dz)`. -/
theorem dense_smooth_Lp (G : ℝ) : Dense (smoothLpSet G) :=
  Dense.mono
    (show smoothVanishingNearZeroLpSet G ⊆ smoothLpSet G from
      fun _ ⟨u, hcd, _, hmem, heq⟩ ↦ ⟨u, hcd, hmem, heq⟩)
    (dense_smoothVanishingNearZero_Lp G)

/-! ### 3. Vanishing Boundary Derivatives and Higher-Order Integration by Parts -/

private theorem iteratedDeriv_ofReal_sub_pow (c : ℂ) (k : ℕ) :
    ∀ (i : ℕ) (t : ℝ),
      iteratedDeriv i (fun s : ℝ ↦ ((s : ℂ) - c) ^ k) t =
        (Nat.descFactorial k i : ℂ) * ((t : ℂ) - c) ^ (k - i)
  | 0, t => by simp
  | i + 1, t => by
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv i (fun s : ℝ ↦ ((s : ℂ) - c) ^ k) =
        fun s : ℝ ↦ (Nat.descFactorial k i : ℂ) * ((s : ℂ) - c) ^ (k - i) :=
      funext fun s ↦ iteratedDeriv_ofReal_sub_pow c k i s
    rw [heq]
    have hd : HasDerivAt (fun s : ℝ ↦ ((s : ℂ) - c) ^ (k - i))
        (((k - i : ℕ) : ℂ) * ((t : ℂ) - c) ^ (k - i - 1)) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) - c) 1 t :=
        ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).sub_const
          c).congr_deriv (by simp [Complex.ofRealCLM_apply])
      exact (hlin.fun_pow (k - i)).congr_deriv (by ring)
    rw [(hd.const_mul _).deriv, ← mul_assoc, ← Nat.cast_mul, mul_comm (k.descFactorial i),
      ← Nat.descFactorial_succ]
    rfl

/-- Iterated derivatives of order `j < k` of `((t : ℂ) - b)^k * h(t)` vanish at `t = b`. -/
theorem iteratedDeriv_sub_pow_mul_eq_zero {b : ℝ} {k j : ℕ} (hjk : j < k)
    {h : ℝ → ℂ} (hh : ContDiffAt ℝ j h b) :
    iteratedDeriv j (fun t : ℝ ↦ ((t : ℂ) - (b : ℂ)) ^ k * h t) b = 0 := by
  have hp_cd : ContDiffAt ℝ j (fun t : ℝ ↦ ((t : ℂ) - (b : ℂ)) ^ k) b :=
    ((Complex.ofRealCLM.contDiff.sub contDiff_const).pow k).contDiffAt
  have hmul : (fun t : ℝ ↦ ((t : ℂ) - (b : ℂ)) ^ k * h t) =
      (fun t : ℝ ↦ ((t : ℂ) - (b : ℂ)) ^ k) * h := rfl
  rw [hmul, iteratedDeriv_mul hp_cd hh]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hik : i < k := lt_of_le_of_lt hij hjk
  rw [iteratedDeriv_ofReal_sub_pow (b : ℂ) k i b, sub_self, zero_pow (Nat.sub_ne_zero_of_lt hik)]
  simp

/-- Iterated derivatives of order `j < k` of `(t² - G²)^k * g(t)` vanish at `t = G`. -/
theorem iteratedDeriv_sq_sub_sq_pow_mul_right {G : ℝ} {k j : ℕ} (hjk : j < k)
    {g : ℝ → ℂ} (hg : ContDiffAt ℝ j g G) :
    iteratedDeriv j (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * g t) G = 0 := by
  have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * g t) =
      fun t : ℝ ↦ ((t : ℂ) - (G : ℂ)) ^ k * (((t : ℂ) + (G : ℂ)) ^ k * g t) := by
    ext t; rw [← mul_assoc, ← mul_pow]; ring_nf
  have hh : ContDiffAt ℝ j (fun t : ℝ ↦ ((t : ℂ) + (G : ℂ)) ^ k * g t) G :=
    (((Complex.ofRealCLM.contDiff.add contDiff_const).pow k).contDiffAt).mul hh_of_g
  · rw [heq]; exact iteratedDeriv_sub_pow_mul_eq_zero hjk hh
  where
    hh_of_g : ContDiffAt ℝ j g G := hg

/-- Iterated derivatives of order `j < k` of `(t² - G²)^k * g(t)` vanish at `t = -G`. -/
theorem iteratedDeriv_sq_sub_sq_pow_mul_neg {G : ℝ} {k j : ℕ} (hjk : j < k)
    {g : ℝ → ℂ} (hg : ContDiffAt ℝ j g (-G)) :
    iteratedDeriv j (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * g t) (-G) = 0 := by
  have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * g t) =
      fun t : ℝ ↦ ((t : ℂ) - ((-G : ℝ) : ℂ)) ^ k * (((t : ℂ) - (G : ℂ)) ^ k * g t) := by
    ext t; rw [Complex.ofReal_neg, sub_neg_eq_add, ← mul_assoc, ← mul_pow]; ring_nf
  have hh : ContDiffAt ℝ j (fun t : ℝ ↦ ((t : ℂ) - (G : ℂ)) ^ k * g t) (-G) :=
    (((Complex.ofRealCLM.contDiff.sub contDiff_const).pow k).contDiffAt).mul hg
  rw [heq]; exact iteratedDeriv_sub_pow_mul_eq_zero hjk hh

private theorem contDiffAt_iteratedDeriv {f : ℝ → ℂ} {x : ℝ} (n : ℕ) :
    ∀ k : ℕ, ContDiffAt ℝ (n + k : ℕ) f x → ContDiffAt ℝ n (iteratedDeriv k f) x
  | 0, h => by simpa using h
  | k + 1, h => by
    rw [iteratedDeriv_succ']
    have hle : (((n + k : ℕ) : ℕ∞ω) + 1) ≤ ((n + (k + 1) : ℕ) : ℕ∞ω) := by norm_cast
    exact contDiffAt_iteratedDeriv n k (h.derivWithin hle)

private theorem intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ z in a..b, ∑ i ∈ s, f i z) = ∑ i ∈ s, ∫ z in a..b, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s his ih =>
    simp only [Finset.sum_insert his]
    have hi : IntervalIntegrable (f i) volume a b := hf i (Finset.mem_insert_self i s)
    have hs : ∀ j ∈ s, IntervalIntegrable (f j) volume a b := fun j hj ↦
      hf j (Finset.mem_insert_of_mem hj)
    have hsum : IntervalIntegrable (fun z ↦ ∑ j ∈ s, f j z) volume a b := by
      rw [show (fun z ↦ ∑ j ∈ s, f j z) = ∑ j ∈ s, f j from
        funext fun z ↦ (Finset.sum_apply z s f).symm]
      exact IntervalIntegrable.sum s hs
    rw [intervalIntegral.integral_add hi hsum, ih hs]

/-- Higher-order 1D integration by parts on `[[a, b]]` when at each endpoint `a` and `b`,
either `F` or `v` has vanishing derivatives of all orders `< k`. -/
theorem integral_iteratedDeriv_mul_eq_of_boundary_zero {a b : ℝ} :
    ∀ (k : ℕ) {F v : ℝ → ℂ},
      (∀ x ∈ [[a, b]], ContDiffAt ℝ k F x) →
      (∀ x ∈ [[a, b]], ContDiffAt ℝ k v x) →
      ((∀ j < k, iteratedDeriv j F a = 0) ∨ (∀ j < k, iteratedDeriv j v a = 0)) →
      ((∀ j < k, iteratedDeriv j F b = 0) ∨ (∀ j < k, iteratedDeriv j v b = 0)) →
      (∫ z in a..b, iteratedDeriv k F z * v z) =
        (-1 : ℂ) ^ k * ∫ z in a..b, F z * iteratedDeriv k v z
  | 0, F, v, _, _, _, _ => by simp
  | k + 1, F, v, hF, hv, ha, hb => by
    have hFk_cd : ∀ x ∈ [[a, b]], ContDiffAt ℝ 1 (iteratedDeriv k F) x := fun x hx ↦
      contDiffAt_iteratedDeriv 1 k (by simpa [add_comm] using hF x hx)
    have hFk_der : ∀ x ∈ [[a, b]],
        HasDerivAt (iteratedDeriv k F) (iteratedDeriv (k + 1) F x) x := fun x hx ↦ by
      rw [iteratedDeriv_succ]
      exact ((hFk_cd x hx).differentiableAt (by simp)).hasDerivAt
    have hv_der : ∀ x ∈ [[a, b]], HasDerivAt v (deriv v x) x := fun x hx ↦
      ((hv x hx).differentiableAt (by simp)).hasDerivAt
    have hFk1_int : IntervalIntegrable (iteratedDeriv (k + 1) F) volume a b := by
      have h0 : ContinuousOn (iteratedDeriv (k + 1) F) [[a, b]] := fun x hx ↦
        (contDiffAt_iteratedDeriv 0 (k + 1)
          (by simpa using hF x hx)).continuousAt.continuousWithinAt
      exact h0.intervalIntegrable
    have hdv_int : IntervalIntegrable (deriv v) volume a b := by
      have h0 : ContinuousOn (deriv v) [[a, b]] := fun x hx ↦
        have hcd0 : ContDiffAt ℝ 0 (deriv v) x :=
          (hv x hx).derivWithin (by norm_cast; omega)
        hcd0.continuousAt.continuousWithinAt
      exact h0.intervalIntegrable
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hFk_der hv_der hFk1_int hdv_int
    have hba : iteratedDeriv k F b * v b = 0 := by
      rcases hb with hFb | hvb
      · simp [hFb k (Nat.lt_succ_self k)]
      · have h0 := hvb 0 (Nat.zero_lt_succ k)
        simp only [iteratedDeriv_zero] at h0
        simp [h0]
    have haa : iteratedDeriv k F a * v a = 0 := by
      rcases ha with hFa | hva
      · simp [hFa k (Nat.lt_succ_self k)]
      · have h0 := hva 0 (Nat.zero_lt_succ k)
        simp only [iteratedDeriv_zero] at h0
        simp [h0]
    have h1 : (∫ z in a..b, iteratedDeriv (k + 1) F z * v z) =
        -∫ z in a..b, iteratedDeriv k F z * deriv v z := by
      rw [hba, haa, sub_self, zero_sub] at hibp
      exact neg_eq_iff_eq_neg.mp hibp.symm
    have hF_k : ∀ x ∈ [[a, b]], ContDiffAt ℝ k F x := fun x hx ↦
      (hF x hx).of_le (by exact_mod_cast Nat.le_succ k)
    have hdv_k : ∀ x ∈ [[a, b]], ContDiffAt ℝ k (deriv v) x := fun x hx ↦
      (hv x hx).derivWithin (by norm_cast)
    have ha' : (∀ j < k, iteratedDeriv j F a = 0) ∨
        (∀ j < k, iteratedDeriv j (deriv v) a = 0) :=
      ha.imp (fun h j hj ↦ h j (Nat.lt_succ_of_lt hj))
        fun h j hj ↦ by rw [← iteratedDeriv_succ']; exact h (j + 1) (Nat.succ_lt_succ hj)
    have hb' : (∀ j < k, iteratedDeriv j F b = 0) ∨
        (∀ j < k, iteratedDeriv j (deriv v) b = 0) :=
      hb.imp (fun h j hj ↦ h j (Nat.lt_succ_of_lt hj))
        fun h j hj ↦ by rw [← iteratedDeriv_succ']; exact h (j + 1) (Nat.succ_lt_succ hj)
    have ih := integral_iteratedDeriv_mul_eq_of_boundary_zero k hF_k hdv_k ha' hb'
    rw [h1, ih, show (-1 : ℂ) ^ (k + 1) = -(-1 : ℂ) ^ k by rw [pow_succ']; ring]
    have hdv_eq : (fun z ↦ F z * iteratedDeriv k (deriv v) z) =
        fun z ↦ F z * iteratedDeriv (k + 1) v z :=
      funext fun z ↦ by rw [← iteratedDeriv_succ']
    rw [hdv_eq]; ring

private theorem integral_divTerm_symm_on_uIcc {G : ℝ} {a b : ℝ} (k : ℕ) {ak u v : ℝ → ℂ}
    (hak : ∀ x ∈ [[a, b]], ContDiffAt ℝ k ak x)
    (hu : ∀ x ∈ [[a, b]], ContDiffAt ℝ (2 * k) u x)
    (hv : ∀ x ∈ [[a, b]], ContDiffAt ℝ (2 * k) v x)
    (hFu_a : ∀ j < k, iteratedDeriv j
      (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k u t) a = 0)
    (hFu_b : ∀ j < k, iteratedDeriv j
      (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k u t) b = 0)
    (hFv_a : (∀ j < k, iteratedDeriv j
      (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k v t) a = 0) ∨
      (∀ j < k, iteratedDeriv j u a = 0))
    (hFv_b : (∀ j < k, iteratedDeriv j
      (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k v t) b = 0) ∨
      (∀ j < k, iteratedDeriv j u b = 0)) :
    (∫ z in a..b, iteratedDeriv k
      (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k u t) z * v z) =
      ∫ z in a..b, u z * iteratedDeriv k
        (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k v t) z := by
  let Fu : ℝ → ℂ := fun t ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k u t
  let Fv : ℝ → ℂ := fun t ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * ak t * iteratedDeriv k v t
  have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k) :=
    ((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k
  have hFu_cd : ∀ x ∈ [[a, b]], ContDiffAt ℝ k Fu x := fun x hx ↦
    ((hpoly.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul (hak x hx)).mul
      (contDiffAt_iteratedDeriv k k (by simpa [two_mul] using hu x hx))
  have hFv_cd : ∀ x ∈ [[a, b]], ContDiffAt ℝ k Fv x := fun x hx ↦
    ((hpoly.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul (hak x hx)).mul
      (contDiffAt_iteratedDeriv k k (by simpa [two_mul] using hv x hx))
  have hu_k : ∀ x ∈ [[a, b]], ContDiffAt ℝ k u x := fun x hx ↦
    (hu x hx).of_le (by exact_mod_cast (by omega : k ≤ 2 * k))
  have hv_k : ∀ x ∈ [[a, b]], ContDiffAt ℝ k v x := fun x hx ↦
    (hv x hx).of_le (by exact_mod_cast (by omega : k ≤ 2 * k))
  have h1 := integral_iteratedDeriv_mul_eq_of_boundary_zero k hFu_cd hv_k
    (Or.inl hFu_a) (Or.inl hFu_b)
  have h2 := integral_iteratedDeriv_mul_eq_of_boundary_zero k hFv_cd hu_k hFv_a hFv_b
  have hsymm : (∫ z in a..b, Fu z * iteratedDeriv k v z) =
      ∫ z in a..b, Fv z * iteratedDeriv k u z := by
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    dsimp [Fu, Fv]; ring
  rw [h1, hsymm, ← h2]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  dsimp [Fv]; ring

/-- Symmetry (integration by parts) of `LOp.divOpEval` on `[-G, G]` for globally `C^∞` coefficients
and test functions. -/
theorem divOpEval_ibp_smooth (G : ℝ) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiff ℝ ∞ (a k)) {u v : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    (∫ z in (-G)..G, LOp.divOpEval (G : ℂ) a m u z * v z) =
      ∫ z in (-G)..G, u z * LOp.divOpEval (G : ℂ) a m v z := by
  have hterm : ∀ k ∈ Finset.range (m + 1),
      (∫ z in (-G)..G, iteratedDeriv k (fun t : ℝ ↦
        ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) z * v z) =
      ∫ z in (-G)..G, u z * iteratedDeriv k (fun t : ℝ ↦
        ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) z := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcd_a := ha k hkm
    have hFu_cont : ∀ w : ℝ → ℂ, ContDiff ℝ ∞ w → ∀ j < k, ∀ b ∈ ({G, -G} : Set ℝ),
        iteratedDeriv j (fun t : ℝ ↦
          ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k w t) b = 0 := by
      intro w hw j hj b hb
      have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k w t) =
          fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * (a k t * iteratedDeriv k w t) :=
        funext fun t ↦ mul_assoc _ _ _
      rw [heq]
      have hgw : ContDiffAt ℝ j (fun t : ℝ ↦ a k t * iteratedDeriv k w t) b :=
        ((hcd_a.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)).mul
          (contDiffAt_iteratedDeriv j k (hw.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
      rcases hb with rfl | rfl
      · exact iteratedDeriv_sq_sub_sq_pow_mul_right hj hgw
      · exact iteratedDeriv_sq_sub_sq_pow_mul_neg hj hgw
    refine integral_divTerm_symm_on_uIcc k
      (fun x _ ↦ hcd_a.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (fun x _ ↦ hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (fun x _ ↦ hv.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
      (fun j hj ↦ hFu_cont u hu j hj (-G) (by simp))
      (fun j hj ↦ hFu_cont u hu j hj G (by simp))
      (Or.inl fun j hj ↦ hFu_cont v hv j hj (-G) (by simp))
      (Or.inl fun j hj ↦ hFu_cont v hv j hj G (by simp))
  have hl_int : ∀ k ∈ Finset.range (m + 1), IntervalIntegrable (fun z ↦ iteratedDeriv k
      (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) z * v z)
      volume (-G) G := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcd : Continuous fun z : ℝ ↦ iteratedDeriv k
        (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) z * v z := by
      refine Continuous.mul ?_ hv.continuous
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k) :=
        ((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k
      have hf : ContDiffAt ℝ k (fun t : ℝ ↦
          ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) x :=
        ((hpoly.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul
          ((ha k hkm).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).mul
          (contDiffAt_iteratedDeriv k k (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
      exact (contDiffAt_iteratedDeriv 0 k (by simpa using hf)).continuousAt
    exact hcd.intervalIntegrable _ _
  have hr_int : ∀ k ∈ Finset.range (m + 1), IntervalIntegrable (fun z ↦ u z * iteratedDeriv k
      (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) z)
      volume (-G) G := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcd : Continuous fun z : ℝ ↦ u z * iteratedDeriv k
        (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) z := by
      refine Continuous.mul hu.continuous ?_
      refine continuous_iff_continuousAt.mpr fun x ↦ ?_
      have hpoly : ContDiff ℝ ∞ (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k) :=
        ((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k
      have hf : ContDiffAt ℝ k (fun t : ℝ ↦
          ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) x :=
        ((hpoly.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).mul
          ((ha k hkm).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))).mul
          (contDiffAt_iteratedDeriv k k (hv.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
      exact (contDiffAt_iteratedDeriv 0 k (by simpa using hf)).continuousAt
    exact hcd.intervalIntegrable _ _
  simp only [LOp.divOpEval_def, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral_finset_sum _ hl_int, intervalIntegral_finset_sum _ hr_int]
  exact Finset.sum_congr rfl hterm

/-- `LOp.divOpEval` preserves global `C^∞` smoothness and vanishing near `0` when the
coefficients `a k` are `C^∞` on `{0}ᶜ` and `u` vanishes near `0`. -/
theorem divOpEval_smooth_of_vanishesNearZero (G : ℂ) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) ({0}ᶜ)) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u) :
    ContDiff ℝ ∞ (LOp.divOpEval G a m u) ∧ VanishesNearZero (LOp.divOpEval G a m u) := by
  rcases hu_van with ⟨δ, hδ, hu_zero⟩
  have hev0 : ∀ z ∈ Set.Ioo (-δ) δ, LOp.divOpEval G a m u z = 0 := by
    intro z hz
    have hu_nhds : u =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hz] with t ht
      exact hu_zero t ht
    rw [LOp.divOpEval_def]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hterm_nhds : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) ^ k * a k t * iteratedDeriv k u t) =ᶠ[𝓝 z]
        0 := by
      filter_upwards [(hu_nhds.iteratedDeriv k)] with t ht
      simp [ht]
    rw [hterm_nhds.iteratedDeriv_eq k]
    simp
  refine ⟨?_, δ, hδ, hev0⟩
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z = 0
  · subst hz
    have h0 : LOp.divOpEval G a m u =ᶠ[𝓝 0] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hδ, hδ⟩] with t ht
      exact hev0 t ht
    exact contDiffAt_const.congr_of_eventuallyEq h0
  · have hfun : LOp.divOpEval G a m u = fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        iteratedDeriv k (fun s : ℝ ↦ ((s : ℂ) ^ 2 - G ^ 2) ^ k * a k s * iteratedDeriv k u s) t :=
      funext fun t ↦ LOp.divOpEval_def G a m u t
    rw [hfun, contDiffAt_infty]
    intro n
    refine ContDiffAt.sum fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine contDiffAt_iteratedDeriv n k ?_
    have hpoly : ContDiffAt ℝ (n + k : ℕ) (fun s : ℝ ↦ ((s : ℂ) ^ 2 - G ^ 2) ^ k) z :=
      (((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k).contDiffAt.of_le
        (WithTop.coe_le_coe.mpr le_top)
    have ha_cd : ContDiffAt ℝ (n + k : ℕ) (a k) z :=
      ((ha k hkm).contDiffAt (isOpen_ne.mem_nhds hz)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hu_cd : ContDiffAt ℝ (n + k : ℕ) (iteratedDeriv k u) z :=
      contDiffAt_iteratedDeriv (n + k) k (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
    exact (hpoly.mul ha_cd).mul hu_cd

/-- Symmetry (integration by parts) of `LOp.divOpEval` on `[-G, G]` when `a k` and `v` are `C^∞`
away from `0`, `v` is continuous on `[-G, G]`, and `u` is `C^∞` vanishing near `0`. -/
theorem divOpEval_ibp_vanishesNearZero {G : ℝ} (hG : 0 < G) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) ({0}ᶜ)) {u v : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u)
    (hv_cd : ContDiffOn ℝ ∞ v ({0}ᶜ)) (hv_cont : ContinuousOn v (Set.Icc (-G) G)) :
    (∫ z in (-G)..G, LOp.divOpEval (G : ℂ) a m u z * v z) =
      ∫ z in (-G)..G, u z * LOp.divOpEval (G : ℂ) a m v z := by
  rcases hu_van with ⟨δ, hδ, hu_zero⟩
  let r : ℝ := min (δ / 2) (G / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hG)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_le_G : r ≤ G := (min_le_right _ _).trans (half_le_self hG.le)
  have hu_cd_div := (divOpEval_smooth_of_vanishesNearZero (G : ℂ) m ha hu ⟨δ, hδ, hu_zero⟩).1
  have hl_int : IntervalIntegrable (fun z ↦ LOp.divOpEval (G : ℂ) a m u z * v z) volume (-G) G :=
    (hu_cd_div.continuous.continuousOn.mul hv_cont).intervalIntegrable_of_Icc (by linarith)
  have hr_nz : ∀ x ∈ Set.Icc r G, x ≠ 0 := fun x hx ↦ by linarith [hx.1]
  have hln_nz : ∀ x ∈ Set.Icc (-G) (-r), x ≠ 0 := fun x hx ↦ by linarith [hx.2]
  have hdiv_v_cont : ∀ {c d : ℝ}, c ≤ d → (∀ x ∈ Set.Icc c d, x ≠ 0) →
      ContinuousOn (LOp.divOpEval (G : ℂ) a m v) (Set.Icc c d) := by
    intro c d _ hnz x hx
    have hfun : LOp.divOpEval (G : ℂ) a m v = fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
        iteratedDeriv k (fun s : ℝ ↦ ((s : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k s *
          iteratedDeriv k v s) t :=
      funext fun t ↦ LOp.divOpEval_def (G : ℂ) a m v t
    have hcd0 : ContDiffAt ℝ 0 (LOp.divOpEval (G : ℂ) a m v) x := by
      rw [hfun]
      refine ContDiffAt.sum fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine contDiffAt_iteratedDeriv 0 k ?_
      have hpoly : ContDiffAt ℝ k (fun s : ℝ ↦ ((s : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k) x :=
        (((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k).contDiffAt.of_le
          (WithTop.coe_le_coe.mpr le_top)
      have ha_cd : ContDiffAt ℝ k (a k) x :=
        ((ha k hkm).contDiffAt (isOpen_ne.mem_nhds (hnz x hx))).of_le
          (WithTop.coe_le_coe.mpr le_top)
      have hv_k : ContDiffAt ℝ k (iteratedDeriv k v) x :=
        contDiffAt_iteratedDeriv k k ((hv_cd.contDiffAt (isOpen_ne.mem_nhds (hnz x hx))).of_le
          (WithTop.coe_le_coe.mpr le_top))
      exact by simpa using (hpoly.mul ha_cd).mul hv_k
    exact hcd0.continuousAt.continuousWithinAt
  have hr_int_left : IntervalIntegrable (fun z ↦ u z * LOp.divOpEval (G : ℂ) a m v z)
      volume (-G) (-r) :=
    (hu.continuous.continuousOn.mul (hdiv_v_cont (by linarith) hln_nz)).intervalIntegrable_of_Icc
      (by linarith)
  have hr_int_mid : IntervalIntegrable (fun z ↦ u z * LOp.divOpEval (G : ℂ) a m v z)
      volume (-r) r := by
    have h0 : IntervalIntegrable (fun _ : ℝ ↦ (0 : ℂ)) volume (-r) r := intervalIntegrable_const
    refine h0.congr ?_
    intro z hz
    rw [Set.uIoc_of_le (by linarith)] at hz
    have hzIoo : z ∈ Set.Ioo (-δ) δ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    simp [hu_zero z hzIoo]
  have hr_int_right : IntervalIntegrable (fun z ↦ u z * LOp.divOpEval (G : ℂ) a m v z)
      volume r G :=
    (hu.continuous.continuousOn.mul (hdiv_v_cont hr_le_G hr_nz)).intervalIntegrable_of_Icc hr_le_G
  have hl_split : (∫ z in (-G)..G, LOp.divOpEval (G : ℂ) a m u z * v z) =
      (∫ z in (-G)..(-r), LOp.divOpEval (G : ℂ) a m u z * v z) +
        (∫ z in (-r)..r, LOp.divOpEval (G : ℂ) a m u z * v z) +
        (∫ z in r..G, LOp.divOpEval (G : ℂ) a m u z * v z) := by
    have h1 : IntervalIntegrable (fun z ↦ LOp.divOpEval (G : ℂ) a m u z * v z) volume (-G) (-r) :=
      hl_int.mono_set (uIcc_subset_uIcc Set.left_mem_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    have h2 : IntervalIntegrable (fun z ↦ LOp.divOpEval (G : ℂ) a m u z * v z) volume (-r) r :=
      hl_int.mono_set (uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩))
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)))
    have h3 : IntervalIntegrable (fun z ↦ LOp.divOpEval (G : ℂ) a m u z * v z) volume r G :=
      hl_int.mono_set (uIcc_subset_uIcc
        (Set.mem_uIcc.mpr (Or.inl ⟨by linarith, by linarith⟩)) Set.right_mem_uIcc)
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3,
      ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hr_split : (∫ z in (-G)..G, u z * LOp.divOpEval (G : ℂ) a m v z) =
      (∫ z in (-G)..(-r), u z * LOp.divOpEval (G : ℂ) a m v z) +
        (∫ z in (-r)..r, u z * LOp.divOpEval (G : ℂ) a m v z) +
        (∫ z in r..G, u z * LOp.divOpEval (G : ℂ) a m v z) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hr_int_left.trans hr_int_mid)
      hr_int_right, ← intervalIntegral.integral_add_adjacent_intervals hr_int_left hr_int_mid]
  have hmid_l : (∫ z in (-r)..r, LOp.divOpEval (G : ℂ) a m u z * v z) = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at hz
    have hzIoo : z ∈ Set.Ioo (-δ) δ := ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hu_nhds : u =ᶠ[𝓝 z] 0 := by
      filter_upwards [isOpen_Ioo.mem_nhds hzIoo] with t ht
      exact hu_zero t ht
    have hdiv0 : LOp.divOpEval (G : ℂ) a m u z = 0 := by
      rw [LOp.divOpEval_def]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have ht : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) =ᶠ[𝓝 z]
          0 := by
        filter_upwards [hu_nhds.iteratedDeriv k] with t htu
        simp [htu]
      rw [ht.iteratedDeriv_eq k]; simp
    simp [hdiv0]
  have hmid_r : (∫ z in (-r)..r, u z * LOp.divOpEval (G : ℂ) a m v z) = 0 := by
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun z hz ↦ ?_)
    rw [Set.uIoc_of_le (by linarith)] at hz
    simp [hu_zero z ⟨by linarith [hz.1], by linarith [hz.2]⟩]
  have hibp_sub : ∀ {c d : ℝ}, c ≤ d → (∀ x ∈ Set.Icc c d, x ≠ 0) →
      (c = -G ∨ c ∈ Set.Ioo (-δ) δ) → (d = G ∨ d ∈ Set.Ioo (-δ) δ) →
      (∫ z in c..d, LOp.divOpEval (G : ℂ) a m u z * v z) =
        ∫ z in c..d, u z * LOp.divOpEval (G : ℂ) a m v z := by
    intro c d hcd hnz hc hd
    have hterm : ∀ k ∈ Finset.range (m + 1),
        (∫ z in c..d, iteratedDeriv k (fun t : ℝ ↦
          ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) z * v z) =
        ∫ z in c..d, u z * iteratedDeriv k (fun t : ℝ ↦
          ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) z := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hFu_end : ∀ b : ℝ, b ∈ [[c, d]] → (b = -G ∨ b = G ∨ b ∈ Set.Ioo (-δ) δ) →
          ∀ j < k, iteratedDeriv j (fun t : ℝ ↦
            ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) b = 0 := by
        intro b hb hbt j hj
        have hb0 : b ≠ 0 := hnz b (by rwa [uIcc_of_le hcd] at hb)
        rcases hbt with hb_neg | hb_pos | hb_van
        · have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) =
              fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * (a k t * iteratedDeriv k u t) :=
            funext fun t ↦ mul_assoc _ _ _
          rw [heq, hb_neg]
          have hgw : ContDiffAt ℝ j (fun t : ℝ ↦ a k t * iteratedDeriv k u t) (-G) :=
            (((ha k hkm).contDiffAt (isOpen_ne.mem_nhds (by rw [← hb_neg]; exact hb0))).of_le
              (WithTop.coe_le_coe.mpr le_top)).mul
              (contDiffAt_iteratedDeriv j k (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
          exact iteratedDeriv_sq_sub_sq_pow_mul_neg hj hgw
        · have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) =
              fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * (a k t * iteratedDeriv k u t) :=
            funext fun t ↦ mul_assoc _ _ _
          rw [heq, hb_pos]
          have hgw : ContDiffAt ℝ j (fun t : ℝ ↦ a k t * iteratedDeriv k u t) G :=
            (((ha k hkm).contDiffAt (isOpen_ne.mem_nhds (by rw [← hb_pos]; exact hb0))).of_le
              (WithTop.coe_le_coe.mpr le_top)).mul
              (contDiffAt_iteratedDeriv j k (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
          exact iteratedDeriv_sq_sub_sq_pow_mul_right hj hgw
        · have hu_nhds : u =ᶠ[𝓝 b] 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds hb_van] with t ht
            exact hu_zero t ht
          have hterm_nhds : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t *
              iteratedDeriv k u t) =ᶠ[𝓝 b] 0 := by
            filter_upwards [hu_nhds.iteratedDeriv k] with t htu
            simp [htu]
          rw [hterm_nhds.iteratedDeriv_eq j]; simp
      have hFv_end : ∀ b : ℝ, b ∈ [[c, d]] → (b = -G ∨ b = G ∨ b ∈ Set.Ioo (-δ) δ) →
          (∀ j < k, iteratedDeriv j (fun t : ℝ ↦
            ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) b = 0) ∨
            (∀ j < k, iteratedDeriv j u b = 0) := by
        intro b hb hbt
        have hb0 : b ≠ 0 := hnz b (by rwa [uIcc_of_le hcd] at hb)
        rcases hbt with hb_neg | hb_pos | hb_van
        · refine Or.inl fun j hj ↦ ?_
          have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) =
              fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * (a k t * iteratedDeriv k v t) :=
            funext fun t ↦ mul_assoc _ _ _
          rw [heq, hb_neg]
          have hgw : ContDiffAt ℝ j (fun t : ℝ ↦ a k t * iteratedDeriv k v t) (-G) :=
            (((ha k hkm).contDiffAt (isOpen_ne.mem_nhds (by rw [← hb_neg]; exact hb0))).of_le
              (WithTop.coe_le_coe.mpr le_top)).mul
              (contDiffAt_iteratedDeriv j k ((hv_cd.contDiffAt (isOpen_ne.mem_nhds
                (by rw [← hb_neg]; exact hb0))).of_le (WithTop.coe_le_coe.mpr le_top)))
          exact iteratedDeriv_sq_sub_sq_pow_mul_neg hj hgw
        · refine Or.inl fun j hj ↦ ?_
          have heq : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) =
              fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * (a k t * iteratedDeriv k v t) :=
            funext fun t ↦ mul_assoc _ _ _
          rw [heq, hb_pos]
          have hgw : ContDiffAt ℝ j (fun t : ℝ ↦ a k t * iteratedDeriv k v t) G :=
            (((ha k hkm).contDiffAt (isOpen_ne.mem_nhds (by rw [← hb_pos]; exact hb0))).of_le
              (WithTop.coe_le_coe.mpr le_top)).mul
              (contDiffAt_iteratedDeriv j k ((hv_cd.contDiffAt (isOpen_ne.mem_nhds
                (by rw [← hb_pos]; exact hb0))).of_le (WithTop.coe_le_coe.mpr le_top)))
          exact iteratedDeriv_sq_sub_sq_pow_mul_right hj hgw
        · refine Or.inr fun j _ ↦ ?_
          have hu_nhds : u =ᶠ[𝓝 b] 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds hb_van] with t ht
            exact hu_zero t ht
          rw [hu_nhds.iteratedDeriv_eq j]; simp
      have hc_mem : c ∈ [[c, d]] := by rw [uIcc_of_le hcd]; exact ⟨le_rfl, hcd⟩
      have hd_mem : d ∈ [[c, d]] := by rw [uIcc_of_le hcd]; exact ⟨hcd, le_rfl⟩
      have hc' : c = -G ∨ c = G ∨ c ∈ Set.Ioo (-δ) δ :=
        hc.imp id fun hc' ↦ Or.inr hc'
      have hd' : d = -G ∨ d = G ∨ d ∈ Set.Ioo (-δ) δ :=
        Or.inr hd
      refine integral_divTerm_symm_on_uIcc k
        (fun x hx ↦ ((ha k hkm).contDiffAt (isOpen_ne.mem_nhds
          (hnz x (by rwa [uIcc_of_le hcd] at hx)))).of_le (WithTop.coe_le_coe.mpr le_top))
        (fun _ _ ↦ hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        (fun x hx ↦ (hv_cd.contDiffAt (isOpen_ne.mem_nhds
          (hnz x (by rwa [uIcc_of_le hcd] at hx)))).of_le (WithTop.coe_le_coe.mpr le_top))
        (hFu_end c hc_mem hc') (hFu_end d hd_mem hd')
        (hFv_end c hc_mem hc') (hFv_end d hd_mem hd')
    have hli : ∀ k ∈ Finset.range (m + 1), IntervalIntegrable (fun z ↦ iteratedDeriv k
        (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) z * v z)
        volume c d := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc_on : ContinuousOn (fun z ↦ iteratedDeriv k
          (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) z * v z)
          (Set.Icc c d) := fun x hx ↦ by
        have hpoly : ContDiffAt ℝ k (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k) x :=
          (((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k).contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top)
        have hf : ContDiffAt ℝ k (fun t : ℝ ↦
            ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) x :=
          (hpoly.mul (((ha k hkm).contDiffAt (isOpen_ne.mem_nhds (hnz x hx))).of_le
            (WithTop.coe_le_coe.mpr le_top))).mul
            (contDiffAt_iteratedDeriv k k (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)))
        have h1 : ContinuousAt (fun z ↦ iteratedDeriv k (fun t : ℝ ↦
            ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k u t) z) x :=
          (contDiffAt_iteratedDeriv 0 k (by simpa using hf)).continuousAt
        have h2 : ContinuousAt v x :=
          hv_cd.continuousOn.continuousAt (isOpen_ne.mem_nhds (hnz x hx))
        exact (h1.mul h2).continuousWithinAt
      exact hc_on.intervalIntegrable_of_Icc hcd
    have hri : ∀ k ∈ Finset.range (m + 1), IntervalIntegrable (fun z ↦ u z * iteratedDeriv k
        (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) z)
        volume c d := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hc_on : ContinuousOn (fun z ↦ u z * iteratedDeriv k
          (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) z)
          (Set.Icc c d) := fun x hx ↦ by
        have hpoly : ContDiffAt ℝ k (fun t : ℝ ↦ ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k) x :=
          (((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k).contDiffAt.of_le
            (WithTop.coe_le_coe.mpr le_top)
        have hf : ContDiffAt ℝ k (fun t : ℝ ↦
            ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) x :=
          (hpoly.mul (((ha k hkm).contDiffAt (isOpen_ne.mem_nhds (hnz x hx))).of_le
            (WithTop.coe_le_coe.mpr le_top))).mul
            (contDiffAt_iteratedDeriv k k ((hv_cd.contDiffAt (isOpen_ne.mem_nhds
              (hnz x hx))).of_le (WithTop.coe_le_coe.mpr le_top)))
        have h2 : ContinuousAt (fun z ↦ iteratedDeriv k (fun t : ℝ ↦
            ((t : ℂ) ^ 2 - (G : ℂ) ^ 2) ^ k * a k t * iteratedDeriv k v t) z) x :=
          (contDiffAt_iteratedDeriv 0 k (by simpa using hf)).continuousAt
        exact (hu.continuous.continuousAt.mul h2).continuousWithinAt
      exact hc_on.intervalIntegrable_of_Icc hcd
    simp only [LOp.divOpEval_def, Finset.sum_mul, Finset.mul_sum]
    rw [intervalIntegral_finset_sum _ hli, intervalIntegral_finset_sum _ hri]
    exact Finset.sum_congr rfl hterm
  have hL := hibp_sub (by linarith) hln_nz (Or.inl rfl)
    (Or.inr ⟨by linarith, by linarith⟩)
  have hR := hibp_sub hr_le_G hr_nz
    (Or.inr ⟨by linarith, by linarith⟩) (Or.inl rfl)
  rw [hl_split, hr_split, hmid_l, hmid_r, hL, hR]

/-! ### 4. Master `L²` Commutation Theorems and Fourier / Slepian Specializations -/

/-- Continuity of the unbundled integral operator output `integralOpFun K G u`. -/
theorem continuous_integralOpFun {K : ℝ → ℝ → ℂ} (hK : Continuous (Function.uncurry K))
    {u : ℝ → ℂ} (hu : Continuous u) (G : ℝ) :
    Continuous (integralOpFun K G u) := by
  have hcd : ContDiff ℝ 0 (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.2) :=
    contDiff_zero.mpr (hK.mul (hu.comp continuous_snd))
  exact hcd.parametric_intervalIntegral.continuous

/-- `integralOpOnIcc` on a `MemLp.toLp u` agrees with `MemLp.toLp (integralOpFun K G u)` for
`0 ≤ G`. -/
theorem integralOpOnIcc_toLp_integralOpFun (K : ℝ → ℝ → ℂ) (hK : Continuous (Function.uncurry K))
    {G : ℝ} (hG : 0 ≤ G) {u : ℝ → ℂ} (hu_mem : MemLp u 2 (intervalMeasure G))
    (hw_mem : MemLp (integralOpFun K G u) 2 (intervalMeasure G)) :
    integralOpOnIcc K hK G (hu_mem.toLp u) = hw_mem.toLp (integralOpFun K G u) :=
  integralOpOnIcc_toLp K hK hu_mem hw_mem
    (ae_of_all _ fun _ ↦ intervalIntegral_eq_setIntegral_Icc hG)

/-- Parametric `C^∞` smoothness of an interval integral `z ↦ ∫ t in a..b, F z t` on an open set
`U ⊆ ℝ`. -/
theorem contDiffOn_intervalIntegral_of_contDiffOn {F : ℝ → ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ [[a, b]])) :
    ContDiffOn ℝ ∞ (fun z ↦ ∫ t in a..b, F z t) U :=
  hF.parametric_intervalIntegral hU

private theorem hasDerivAt_intervalIntegral_of_contDiffOn {F : ℝ → ℝ → ℂ} {U : Set ℝ}
    (hU : IsOpen U) {a b z : ℝ} (hz : z ∈ U)
    (hF : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ [[a, b]])) :
    HasDerivAt (fun x ↦ ∫ t in a..b, F x t) (∫ t in a..b, deriv (fun x ↦ F x t) z) z := by
  have hpart : ∀ c d : ℝ,
      ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ [[c, d]]) → c ≤ d →
      HasDerivAt (fun x ↦ ∫ t in c..d, F x t) (∫ t in c..d, deriv (fun x ↦ F x t) z) z := by
    intro c d hFcd hcd
    have hfd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume)
      (hU.mem_nhds hz) hFcd
    have hd := hfd.hasDerivAt
    have hfd_cont : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ (fun x ↦ F x p.2) p.1)
        (U ×ˢ [[c, d]]) :=
      (hFcd.fderiv_left hU (n := 0)).continuousOn
    have hint : IntegrableOn (fun t ↦ fderiv ℝ (fun x ↦ F x t) z) (Set.Ioc c d) volume := by
      have hmaps : Set.MapsTo (fun t : ℝ ↦ (z, t)) [[c, d]] (U ×ˢ [[c, d]]) := fun t ht ↦
        ⟨hz, ht⟩
      have hct : ContinuousOn (fun t ↦ fderiv ℝ (fun x ↦ F x t) z) (Set.Icc c d) := by
        rw [← uIcc_of_le hcd]
        exact hfd_cont.comp (continuous_const.prodMk continuous_id).continuousOn hmaps
      exact hct.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hcongr_rhs : (∫ t in c..d, fderiv ℝ (fun x ↦ F x t) z) (1 : ℝ) =
        ∫ t in c..d, deriv (fun x ↦ F x t) z := by
      rw [intervalIntegral.integral_of_le hcd, intervalIntegral.integral_of_le hcd,
        ContinuousLinearMap.integral_apply hint (1 : ℝ)]
      rfl
    rw [← hcongr_rhs]
    exact hd
  rcases le_total a b with hab | hba
  · exact hpart a b hF hab
  · have hl : (fun x : ℝ ↦ ∫ t in a..b, F x t) = fun x : ℝ ↦ -(∫ t in b..a, F x t) :=
      funext fun x ↦ intervalIntegral.integral_symm b a
    rw [hl, intervalIntegral.integral_symm b a]
    exact (hpart b a (Set.uIcc_comm a b ▸ hF) hba).neg

private theorem contDiffOn_iteratedDeriv_left {U s : Set ℝ} (hU : IsOpen U) :
    ∀ (k : ℕ) {F : ℝ → ℝ → ℂ},
      ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ s) →
      ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ iteratedDeriv k (fun x ↦ F x p.2) p.1) (U ×ˢ s)
  | 0, _, hF => hF
  | k + 1, F, hF => by
    let F₁ : ℝ → ℝ → ℂ := fun x t ↦ deriv (fun y ↦ F y t) x
    have hF₁ : ContDiffOn ℝ ∞ (Function.uncurry F₁) (U ×ˢ s) :=
      (hF.fderiv_left hU (n := ∞)).clm_apply contDiffOn_const
    have ih := contDiffOn_iteratedDeriv_left hU k hF₁
    refine ih.congr fun p _ ↦ ?_
    dsimp [F₁]
    rw [← iteratedDeriv_succ']

/-- Differentiation under the integral sign to arbitrary order `k : ℕ` on an open set
`U ⊆ ℝ`. -/
theorem iteratedDeriv_intervalIntegral_of_contDiffOn {U : Set ℝ} (hU : IsOpen U) {a b : ℝ} :
    ∀ (k : ℕ) {F : ℝ → ℝ → ℂ},
      ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ [[a, b]]) →
      ∀ {z : ℝ}, z ∈ U →
        iteratedDeriv k (fun x ↦ ∫ t in a..b, F x t) z =
          ∫ t in a..b, iteratedDeriv k (fun x ↦ F x t) z
  | 0, F, _, z, _ => by simp
  | k + 1, F, hF, z, hz => by
    let F₁ : ℝ → ℝ → ℂ := fun x t ↦ deriv (fun y ↦ F y t) x
    have hF₁ : ContDiffOn ℝ ∞ (Function.uncurry F₁) (U ×ˢ [[a, b]]) :=
      (hF.fderiv_left hU (n := ∞)).clm_apply contDiffOn_const
    have hev : deriv (fun x ↦ ∫ t in a..b, F x t) =ᶠ[𝓝 z] fun x ↦ ∫ t in a..b, F₁ x t := by
      filter_upwards [hU.mem_nhds hz] with x hx
      exact (hasDerivAt_intervalIntegral_of_contDiffOn hU hx
        (hF.of_le (WithTop.coe_le_coe.mpr le_top))).deriv
    rw [iteratedDeriv_succ', hev.iteratedDeriv_eq,
      iteratedDeriv_intervalIntegral_of_contDiffOn hU k hF₁ hz]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [F₁]
    rw [← iteratedDeriv_succ']

/-- Divergence operator `LOp.divOpEval` commutes past an interval integral over `a..b` on any
open set `U ⊆ ℝ` where both the kernel integrand and the operator coefficients are `C^∞`. -/
theorem divOpEval_intervalIntegral_of_contDiffOn {F : ℝ → ℝ → ℂ} {U : Set ℝ} (hU : IsOpen U)
    {a b : ℝ} (hF : ContDiffOn ℝ ∞ (Function.uncurry F) (U ×ˢ [[a, b]]))
    (G : ℂ) (m : ℕ) {c : ℕ → ℝ → ℂ} (hc : ∀ k ≤ m, ContDiffOn ℝ ∞ (c k) U)
    {z₁ : ℝ} (hz₁ : z₁ ∈ U) :
    LOp.divOpEval G c m (fun x ↦ ∫ t in a..b, F x t) z₁ =
      ∫ t in a..b, LOp.divOpEval G c m (fun x ↦ F x t) z₁ := by
  let H : ℕ → ℝ → ℝ → ℂ := fun k r t ↦
    ((r : ℂ) ^ 2 - G ^ 2) ^ k * c k r * iteratedDeriv k (fun x ↦ F x t) r
  have hH_cd : ∀ k ≤ m, ContDiffOn ℝ ∞ (Function.uncurry (H k)) (U ×ˢ [[a, b]]) := by
    intro k hk
    have hpoly : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ ((p.1 : ℂ) ^ 2 - G ^ 2) ^ k) (U ×ˢ [[a, b]]) :=
      (((Complex.ofRealCLM.contDiff.comp contDiff_fst).pow 2).sub contDiff_const).pow k
        |>.contDiffOn
    have hc_k : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ c k p.1) (U ×ˢ [[a, b]]) :=
      (hc k hk).comp contDiffOn_fst fun _ hp ↦ hp.1
    exact (hpoly.mul hc_k).mul (contDiffOn_iteratedDeriv_left hU k hF)
  have hterm : ∀ k ∈ Finset.range (m + 1),
      iteratedDeriv k (fun t : ℝ ↦
        ((t : ℂ) ^ 2 - G ^ 2) ^ k * c k t *
          iteratedDeriv k (fun x : ℝ ↦ ∫ s in a..b, F x s) t) z₁ =
        ∫ s in a..b, iteratedDeriv k (fun r : ℝ ↦ H k r s) z₁ := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hev : (fun r : ℝ ↦ ((r : ℂ) ^ 2 - G ^ 2) ^ k * c k r *
        iteratedDeriv k (fun x : ℝ ↦ ∫ s in a..b, F x s) r) =ᶠ[𝓝 z₁]
        fun r : ℝ ↦ ∫ s in a..b, H k r s := by
      filter_upwards [hU.mem_nhds hz₁] with r hr
      rw [iteratedDeriv_intervalIntegral_of_contDiffOn hU k hF hr,
        ← intervalIntegral.integral_const_mul]
    rw [hev.iteratedDeriv_eq, iteratedDeriv_intervalIntegral_of_contDiffOn hU k (hH_cd k hkm) hz₁]
  have hint : ∀ k ∈ Finset.range (m + 1),
      IntervalIntegrable (fun s : ℝ ↦ iteratedDeriv k (fun r : ℝ ↦ H k r s) z₁) volume a b := by
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcd := (contDiffOn_iteratedDeriv_left hU k (hH_cd k hkm)).continuousOn
    have hct : ContinuousOn (fun s ↦ iteratedDeriv k (fun r : ℝ ↦ H k r s) z₁) [[a, b]] :=
      hcd.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs ↦ ⟨hz₁, hs⟩
    exact hct.intervalIntegrable
  rw [LOp.divOpEval_def, Finset.sum_congr rfl hterm, ← intervalIntegral_finset_sum _ hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [LOp.divOpEval_def]

private theorem divOpEval_mul_const (G : ℂ) (c : ℕ → ℝ → ℂ) (m : ℕ) (f : ℝ → ℂ) (y : ℂ)
    (z₁ : ℝ) :
    LOp.divOpEval G c m (fun x ↦ f x * y) z₁ = LOp.divOpEval G c m f z₁ * y := by
  simp only [LOp.divOpEval_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (fun x : ℝ ↦ f x * y) = fun x ↦ y * f x := funext fun _ ↦ mul_comm _ _
  have h2 : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) ^ k * c k t *
      iteratedDeriv k (fun x ↦ f x * y) t) =
      fun t : ℝ ↦ y * (((t : ℂ) ^ 2 - G ^ 2) ^ k * c k t * iteratedDeriv k f t) := by
    ext t
    rw [h1, iteratedDeriv_const_mul_field]
    ring
  rw [h2, iteratedDeriv_const_mul_field]
  ring

private theorem contDiffOn_divOpEval_smooth (G : ℂ) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiff ℝ ∞ (a k)) {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (LOp.divOpEval G a m u) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have hfun : LOp.divOpEval G a m u = fun t : ℝ ↦ ∑ k ∈ Finset.range (m + 1),
      iteratedDeriv k (fun s : ℝ ↦ ((s : ℂ) ^ 2 - G ^ 2) ^ k * a k s * iteratedDeriv k u s) t :=
    funext fun t ↦ LOp.divOpEval_def G a m u t
  rw [hfun, contDiffAt_infty]
  intro n
  refine ContDiffAt.sum fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine contDiffAt_iteratedDeriv n k ?_
  have hpoly : ContDiffAt ℝ (n + k : ℕ) (fun s : ℝ ↦ ((s : ℂ) ^ 2 - G ^ 2) ^ k) z :=
    (((Complex.ofRealCLM.contDiff.pow 2).sub contDiff_const).pow k).contDiffAt.of_le
      (WithTop.coe_le_coe.mpr le_top)
  have ha_cd : ContDiffAt ℝ (n + k : ℕ) (a k) z :=
    (ha k hkm).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  have hu_cd : ContDiffAt ℝ (n + k : ℕ) (iteratedDeriv k u) z :=
    contDiffAt_iteratedDeriv (n + k) k (hu.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
  exact (hpoly.mul ha_cd).mul hu_cd

/-- Pointwise commutation of `LOp.divOpEval` with `integralOpFun` when both the kernel `K` and
coefficients `a k` are globally `C^∞`. -/
theorem divOpEval_integralOpFun_commutes_of_smooth (G : ℝ) {K : ℝ → ℝ → ℂ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K)) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiff ℝ ∞ (a k))
    (hcomm : ∀ z₁ z₂ : ℝ,
      LOp.divOpEval (G : ℂ) a m (fun t ↦ K t z₂) z₁ =
        LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (z₁ : ℝ) :
    LOp.divOpEval (G : ℂ) a m (integralOpFun K G u) z₁ =
      integralOpFun K G (LOp.divOpEval (G : ℂ) a m u) z₁ := by
  have hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.2) :=
    hK.mul (hu.comp contDiff_snd)
  have hF_on : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ K x y * u y)
      (Set.univ ×ˢ [[-G, G]]) := hF.contDiffOn
  rw [show integralOpFun K G u = fun x ↦ ∫ t in (-G)..G, K x t * u t from rfl,
    divOpEval_intervalIntegral_of_contDiffOn isOpen_univ hF_on (G : ℂ) m
      (fun k hk ↦ (ha k hk).contDiffOn) (Set.mem_univ z₁)]
  have heq : (∫ z₂ in (-G)..G, LOp.divOpEval (G : ℂ) a m (fun x ↦ K x z₂ * u z₂) z₁) =
      ∫ z₂ in (-G)..G, LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂ * u z₂ := by
    refine intervalIntegral.integral_congr fun z₂ _ ↦ ?_
    rw [divOpEval_mul_const, hcomm z₁ z₂]
  have hKz : ContDiff ℝ ∞ (fun s : ℝ ↦ K z₁ s) := hK.comp (contDiff_const.prodMk contDiff_id)
  rw [heq, divOpEval_ibp_smooth G m ha hKz hu]
  rfl

/-- `L²([-G, G], dz)` commutation of `integralOpOnIcc` with a smooth divergence-form differential
operator `LOp.divOpEval`. -/
theorem divOpEval_integralOp_commutes_of_smooth {G : ℝ} (hG : 0 ≤ G) {K : ℝ → ℝ → ℂ}
    (hK : ContDiff ℝ ∞ (Function.uncurry K)) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiff ℝ ∞ (a k))
    (hcomm : ∀ z₁ z₂ : ℝ,
      LOp.divOpEval (G : ℂ) a m (fun t ↦ K t z₂) z₁ =
        LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u)
    (hPu_mem : MemLp (LOp.divOpEval (G : ℂ) a m u) 2 (intervalMeasure G))
    (hPTu_mem : MemLp (LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)) 2 (intervalMeasure G)) :
    hPTu_mem.toLp (LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)) =
      integralOpOnIcc K hK.continuous G (hPu_mem.toLp (LOp.divOpEval (G : ℂ) a m u)) := by
  have hTPu_mem : MemLp (integralOpFun K G (LOp.divOpEval (G : ℂ) a m u)) 2 (intervalMeasure G) :=
    memLp_of_continuousOn_Icc (continuous_integralOpFun hK.continuous
      (contDiffOn_divOpEval_smooth (G : ℂ) m ha hu).continuous G).continuousOn
  rw [integralOpOnIcc_toLp_integralOpFun K hK.continuous hG hPu_mem hTPu_mem]
  refine Lp.ext ?_
  filter_upwards [hPTu_mem.coeFn_toLp, hTPu_mem.coeFn_toLp] with z₁ h1 h2
  rw [h1, h2, divOpEval_integralOpFun_commutes_of_smooth G hK m ha hcomm hu z₁]

private theorem contDiffOn_ker_mul_vanishesNearZero {K : ℝ → ℝ → ℂ}
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ K p.1 p.2 * u p.2) (({0}ᶜ : Set ℝ) ×ˢ Set.univ) := by
  rcases hu_van with ⟨δ, hδ, hu_zero⟩
  intro p hp
  by_cases hp2 : p.2 ∈ Set.Ioo (-δ) δ
  · have hopen : IsOpen (({0}ᶜ : Set ℝ) ×ˢ Set.Ioo (-δ) δ) := isOpen_ne.prod isOpen_Ioo
    have hev : (fun q : ℝ × ℝ ↦ K q.1 q.2 * u q.2) =ᶠ[𝓝 p] 0 := by
      filter_upwards [hopen.mem_nhds ⟨hp.1, hp2⟩] with q hq
      simp [hu_zero q.2 hq.2]
    exact (contDiffAt_const.congr_of_eventuallyEq hev).contDiffWithinAt
  · have hp2_ne : p.2 ≠ 0 := fun h0 ↦ hp2 (h0 ▸ ⟨neg_lt_zero.mpr hδ, hδ⟩)
    have hopen : IsOpen (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)) := isOpen_ne.prod isOpen_ne
    have hcd1 : ContDiffAt ℝ ∞ (Function.uncurry K) p :=
      hK_cd.contDiffAt (hopen.mem_nhds ⟨hp.1, hp2_ne⟩)
    have hcd2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ ↦ u q.2) p := hu.contDiffAt.comp p contDiffAt_snd
    exact (hcd1.mul hcd2).contDiffWithinAt

/-- Pointwise commutation of `LOp.divOpEval` with `integralOpFun` on `{0}ᶜ` when `K` and `a k`
are `C^∞` away from `0` and `u` vanishes near `0`. -/
theorem divOpEval_integralOpFun_commutes_of_vanishesNearZero {G : ℝ} (hG : 0 < G)
    {K : ℝ → ℝ → ℂ} (hK_cont : Continuous (Function.uncurry K))
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    (m : ℕ) {a : ℕ → ℝ → ℂ} (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ)
    (hcomm : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      LOp.divOpEval (G : ℂ) a m (fun t ↦ K t z₂) z₁ =
        LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u)
    {z₁ : ℝ} (hz₁ : z₁ ≠ 0) :
    LOp.divOpEval (G : ℂ) a m (integralOpFun K G u) z₁ =
      integralOpFun K G (LOp.divOpEval (G : ℂ) a m u) z₁ := by
  have hF_univ : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ K x y * u y)
      (({0}ᶜ : Set ℝ) ×ˢ Set.univ) :=
    contDiffOn_ker_mul_vanishesNearZero hK_cd hu hu_van
  have hF_on : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ K x y * u y)
      (({0}ᶜ : Set ℝ) ×ˢ [[-G, G]]) :=
    hF_univ.mono (Set.prod_mono_right (Set.subset_univ _))
  rw [show integralOpFun K G u = fun x ↦ ∫ t in (-G)..G, K x t * u t from rfl,
    divOpEval_intervalIntegral_of_contDiffOn isOpen_ne hF_on (G : ℂ) m ha hz₁]
  have heq : (∫ z₂ in (-G)..G, LOp.divOpEval (G : ℂ) a m (fun x ↦ K x z₂ * u z₂) z₁) =
      ∫ z₂ in (-G)..G, LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂ * u z₂ := by
    refine intervalIntegral.integral_congr fun z₂ _ ↦ ?_
    rw [divOpEval_mul_const]
    by_cases hz₂ : z₂ = 0
    · have hu_nhds : u =ᶠ[𝓝 z₂] 0 := by
        rcases hu_van with ⟨δ, hδ, hu_zero⟩
        have hz_mem : z₂ ∈ Set.Ioo (-δ) δ := by
          rw [hz₂]
          exact ⟨neg_lt_zero.mpr hδ, hδ⟩
        filter_upwards [isOpen_Ioo.mem_nhds hz_mem] with t ht
        exact hu_zero t ht
      have huz : u z₂ = 0 := hu_nhds.eq_of_nhds
      simp [huz]
    · rw [hcomm z₁ z₂ hz₁ hz₂]
  have hKz_cd : ContDiffOn ℝ ∞ (fun s ↦ K z₁ s) {0}ᶜ :=
    hK_cd.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs ↦ ⟨hz₁, hs⟩
  have hKz_cont : ContinuousOn (fun s ↦ K z₁ s) (Set.Icc (-G) G) :=
    (hK_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hibp := divOpEval_ibp_vanishesNearZero hG m ha hu hu_van hKz_cd hKz_cont
  refine heq.trans ?_
  calc (∫ z₂ in (-G)..G, LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂ * u z₂)
      = ∫ z₂ in (-G)..G, u z₂ * LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂ :=
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    _ = ∫ z₂ in (-G)..G, LOp.divOpEval (G : ℂ) a m u z₂ * K z₁ z₂ := hibp.symm
    _ = ∫ z₂ in (-G)..G, K z₁ z₂ * LOp.divOpEval (G : ℂ) a m u z₂ :=
        intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
    _ = integralOpFun K G (LOp.divOpEval (G : ℂ) a m u) z₁ := rfl

/-- Membership of `LOp.divOpEval (G : ℂ) a m u` in `L²([-G, G], dz)` for smooth `u` vanishing
near `0`. -/
theorem memLp_divOpEval_of_vanishesNearZero (G : ℝ) (m : ℕ) {a : ℕ → ℝ → ℂ}
    (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u) :
    MemLp (LOp.divOpEval (G : ℂ) a m u) 2 (intervalMeasure G) :=
  memLp_of_contDiff (divOpEval_smooth_of_vanishesNearZero (G : ℂ) m ha hu hu_van).1 G

/-- Membership of `LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)` in `L²([-G, G], dz)` when
`u` is smooth and vanishes near `0`. -/
theorem memLp_divOpEval_integralOpFun_of_vanishesNearZero {G : ℝ} (hG : 0 < G)
    {K : ℝ → ℝ → ℂ} (hK_cont : Continuous (Function.uncurry K))
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    (m : ℕ) {a : ℕ → ℝ → ℂ} (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ)
    (hcomm : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      LOp.divOpEval (G : ℂ) a m (fun t ↦ K t z₂) z₁ =
        LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u) :
    MemLp (LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)) 2 (intervalMeasure G) := by
  have hPu_cd := (divOpEval_smooth_of_vanishesNearZero (G : ℂ) m ha hu hu_van).1
  have hTPu_mem : MemLp (integralOpFun K G (LOp.divOpEval (G : ℂ) a m u)) 2 (intervalMeasure G) :=
    memLp_of_continuousOn_Icc (continuous_integralOpFun hK_cont hPu_cd.continuous G).continuousOn
  have hae0 : ∀ᵐ z₁ ∂intervalMeasure G, z₁ ≠ 0 := by
    rw [ae_iff]
    refine le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq ?_)
    simp [measure_singleton]
  refine hTPu_mem.ae_eq ?_
  filter_upwards [hae0] with z₁ hz₁
  exact (divOpEval_integralOpFun_commutes_of_vanishesNearZero hG hK_cont hK_cd m ha hcomm hu hu_van
    hz₁).symm

/-- Master `L²([-G, G], dz)` commutation theorem for integral operators with kernels `K`
that are continuous on `ℝ × ℝ` and `C^∞` on `{0}ᶜ × {0}ᶜ`, acting on the dense domain
`smoothVanishingNearZeroLpSet G`. -/
theorem divOpEval_integralOp_commutes_of_vanishesNearZero {G : ℝ} (hG : 0 < G)
    {K : ℝ → ℝ → ℂ} (hK_cont : Continuous (Function.uncurry K))
    (hK_cd : ContDiffOn ℝ ∞ (Function.uncurry K) (({0}ᶜ : Set ℝ) ×ˢ ({0}ᶜ : Set ℝ)))
    (m : ℕ) {a : ℕ → ℝ → ℂ} (ha : ∀ k ≤ m, ContDiffOn ℝ ∞ (a k) {0}ᶜ)
    (hcomm : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      LOp.divOpEval (G : ℂ) a m (fun t ↦ K t z₂) z₁ =
        LOp.divOpEval (G : ℂ) a m (fun s ↦ K z₁ s) z₂)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u)
    (hPu_mem : MemLp (LOp.divOpEval (G : ℂ) a m u) 2 (intervalMeasure G))
    (hPTu_mem : MemLp (LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)) 2 (intervalMeasure G)) :
    hPTu_mem.toLp (LOp.divOpEval (G : ℂ) a m (integralOpFun K G u)) =
      integralOpOnIcc K hK_cont G (hPu_mem.toLp (LOp.divOpEval (G : ℂ) a m u)) := by
  have hPu_cd := (divOpEval_smooth_of_vanishesNearZero (G : ℂ) m ha hu hu_van).1
  have hTPu_mem : MemLp (integralOpFun K G (LOp.divOpEval (G : ℂ) a m u)) 2 (intervalMeasure G) :=
    memLp_of_continuousOn_Icc (continuous_integralOpFun hK_cont hPu_cd.continuous G).continuousOn
  rw [integralOpOnIcc_toLp_integralOpFun K hK_cont hG.le hPu_mem hTPu_mem]
  have hae0 : ∀ᵐ z₁ ∂intervalMeasure G, z₁ ≠ 0 := by
    rw [ae_iff]
    refine le_bot_iff.mp ((Measure.restrict_apply_le _ _).trans_eq ?_)
    simp [measure_singleton]
  refine Lp.ext ?_
  filter_upwards [hPTu_mem.coeFn_toLp, hTPu_mem.coeFn_toLp, hae0] with z₁ h1 h2 hz₁
  rw [h1, h2, divOpEval_integralOpFun_commutes_of_vanishesNearZero hG hK_cont hK_cd m ha hcomm hu
    hu_van hz₁]

private def fourierDivCoeffs (T : ℂ) : ℕ → ℝ → ℂ
  | 0, t => (t : ℂ) ^ 2 * T ^ 2
  | 1, _ => 1
  | _ + 2, _ => 0

private theorem fourierDiffOp_eq_divOpEval (G T : ℂ) (u : ℝ → ℂ) (z : ℝ) :
    fourierDiffOp G T u z = LOp.divOpEval G (fourierDivCoeffs T) 1 u z := by
  rw [fourierDiffOp_def, LOp.divOpEval_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [fourierDivCoeffs, pow_zero, pow_one, one_mul, mul_one, iteratedDeriv_zero,
    iteratedDeriv_one]
  have hneg : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) * deriv u t) =
      fun t : ℝ ↦ (-1 : ℂ) * ((G ^ 2 - (t : ℂ) ^ 2) * deriv u t) := by
    ext t; ring
  rw [hneg, deriv_const_mul_field]
  ring

/-- Smooth `C^∞` and `L²([-G, G], dz)` commutation of the Fourier time-and-band limiting kernel
with `fourierDiffOp` (`main.tex` L328–332). -/
theorem fourierKernel_Lp_commutes {G : ℝ} (hG : 0 ≤ G) (T : ℝ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ ∞ u) :
    (∀ z₁ : ℝ,
      fourierDiffOp (G : ℂ) (T : ℂ) (integralOpFun (fourierKernel T) G u) z₁ =
        integralOpFun (fourierKernel T) G (fourierDiffOp (G : ℂ) (T : ℂ) u) z₁) ∧
    (∃ (hPu : MemLp (fourierDiffOp (G : ℂ) (T : ℂ) u) 2 (intervalMeasure G))
       (hPTu : MemLp (fourierDiffOp (G : ℂ) (T : ℂ) (integralOpFun (fourierKernel T) G u)) 2
         (intervalMeasure G))
       (hK : Continuous (Function.uncurry (fourierKernel T))),
       hPTu.toLp (fourierDiffOp (G : ℂ) (T : ℂ) (integralOpFun (fourierKernel T) G u)) =
         integralOpOnIcc (fourierKernel T) hK G (hPu.toLp (fourierDiffOp (G : ℂ) (T : ℂ) u))) := by
  have hK_cd : ContDiff ℝ ∞ (Function.uncurry (fourierKernel T)) := by
    let E : (ℝ × ℝ) → ℝ → ℂ := fun p x ↦
      Complex.exp (Complex.I * ((p.1 : ℂ) - (p.2 : ℂ)) * (x : ℂ))
    have hE : ContDiff ℝ ∞ (Function.uncurry E) :=
      ((contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_fst)).sub
        (Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)))).mul
        (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp
    have heq : Function.uncurry (fourierKernel T) = fun p : ℝ × ℝ ↦ ∫ x in (-T)..T, E p x := by
      ext p
      exact fourierKernel_def T p.1 p.2
    rw [heq]
    exact hE.parametric_intervalIntegral
  have ha : ∀ k ≤ 1, ContDiff ℝ ∞ (fourierDivCoeffs (T : ℂ) k) := by
    intro k hk
    interval_cases k
    · exact (Complex.ofRealCLM.contDiff.pow 2).mul contDiff_const
    · exact contDiff_const
  have hcomm : ∀ z₁ z₂ : ℝ,
      LOp.divOpEval (G : ℂ) (fourierDivCoeffs (T : ℂ)) 1 (fun t ↦ fourierKernel T t z₂) z₁ =
        LOp.divOpEval (G : ℂ) (fourierDivCoeffs (T : ℂ)) 1 (fun s ↦ fourierKernel T z₁ s) z₂ := by
    intro z₁ z₂
    simp only [← fourierDiffOp_eq_divOpEval]
    exact fourierKernel_commutes G T z₁ z₂
  have hpt : ∀ z₁ : ℝ,
      fourierDiffOp (G : ℂ) (T : ℂ) (integralOpFun (fourierKernel T) G u) z₁ =
        integralOpFun (fourierKernel T) G (fourierDiffOp (G : ℂ) (T : ℂ) u) z₁ := by
    intro z₁
    rw [fourierDiffOp_eq_divOpEval,
      show fourierDiffOp (G : ℂ) (T : ℂ) u =
        LOp.divOpEval (G : ℂ) (fourierDivCoeffs (T : ℂ)) 1 u from
          funext (fourierDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) u)]
    exact divOpEval_integralOpFun_commutes_of_smooth G hK_cd 1 ha hcomm hu z₁
  have hPu_cd : ContDiff ℝ ∞ (fourierDiffOp (G : ℂ) (T : ℂ) u) := by
    rw [show fourierDiffOp (G : ℂ) (T : ℂ) u = LOp.divOpEval (G : ℂ) (fourierDivCoeffs (T : ℂ)) 1 u
      from funext (fourierDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) u)]
    exact contDiffOn_divOpEval_smooth (G : ℂ) 1 ha hu
  have hTu_cd : ContDiff ℝ ∞ (integralOpFun (fourierKernel T) G u) := by
    have hF : ContDiffOn ℝ ∞ (Function.uncurry fun x y ↦ fourierKernel T x y * u y)
        (Set.univ ×ˢ [[-G, G]]) := (hK_cd.mul (hu.comp contDiff_snd)).contDiffOn
    exact contDiffOn_univ.mp (contDiffOn_intervalIntegral_of_contDiffOn isOpen_univ hF)
  have hPTu_cd :
      ContDiff ℝ ∞ (fourierDiffOp (G : ℂ) (T : ℂ) (integralOpFun (fourierKernel T) G u)) := by
    rw [show fourierDiffOp (G : ℂ) (T : ℂ) (integralOpFun (fourierKernel T) G u) =
        LOp.divOpEval (G : ℂ) (fourierDivCoeffs (T : ℂ)) 1 (integralOpFun (fourierKernel T) G u)
      from funext (fourierDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) _)]
    exact contDiffOn_divOpEval_smooth (G : ℂ) 1 ha hTu_cd
  have hPu_mem : MemLp (fourierDiffOp (G : ℂ) (T : ℂ) u) 2 (intervalMeasure G) :=
    memLp_of_contDiff hPu_cd G
  have hPTu_mem : MemLp (fourierDiffOp (G : ℂ) (T : ℂ) (integralOpFun (fourierKernel T) G u)) 2
      (intervalMeasure G) :=
    memLp_of_contDiff hPTu_cd G
  refine ⟨hpt, hPu_mem, hPTu_mem, hK_cd.continuous, ?_⟩
  have hLP := divOpEval_integralOp_commutes_of_smooth hG hK_cd 1 ha hcomm hu
    (by simpa only [← funext (fourierDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) _)] using hPu_mem)
    (by simpa only [← funext (fourierDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) _)] using hPTu_mem)
  simpa only [← funext (fourierDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) _)] using hLP

private noncomputable def slepianDivCoeffs (G T : ℂ) (n : ℕ) : ℕ → ℝ → ℂ
  | 0, t => (t : ℂ) ^ 2 * T ^ 2 + G ^ 2 * (((n : ℂ) ^ 2 - 1 / 4) / (t : ℂ) ^ 2)
  | 1, _ => 1
  | _ + 2, _ => 0

private theorem slepianDiffOp_eq_divOpEval (G T : ℂ) (n : ℕ) (u : ℝ → ℂ) (z : ℝ) :
    slepianDiffOp G T n u z = LOp.divOpEval G (slepianDivCoeffs G T n) 1 u z := by
  rw [slepianDiffOp_apply, LOp.divOpEval_def, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [slepianDivCoeffs, pow_zero, pow_one, one_mul, mul_one, iteratedDeriv_zero,
    iteratedDeriv_one]
  have hneg : (fun t : ℝ ↦ ((t : ℂ) ^ 2 - G ^ 2) * deriv u t) =
      fun t : ℝ ↦ (-1 : ℂ) * ((G ^ 2 - (t : ℂ) ^ 2) * deriv u t) := by
    ext t; ring
  rw [hneg, deriv_const_mul_field]
  ring

/-- `L²([-G, G], dz)` commutation of Slepian's Bessel integral operator with `slepianDiffOp`
on the dense domain `smoothVanishingNearZeroLpSet G` (`\eqref{kernel}`–`\eqref{commut}`). -/
theorem slepianKernel_Lp_commutes {G : ℝ} (hG : 0 < G) {T : ℝ} (hT : 0 ≤ T) (n : ℕ)
    {u : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hu_van : VanishesNearZero u) :
    (∀ z₁ : ℝ, z₁ ≠ 0 →
      slepianDiffOp (G : ℂ) (T : ℂ) n (integralOpFun (slepianKernel n T) G u) z₁ =
        integralOpFun (slepianKernel n T) G (slepianDiffOp (G : ℂ) (T : ℂ) n u) z₁) ∧
    (∃ (hPu : MemLp (slepianDiffOp (G : ℂ) (T : ℂ) n u) 2 (intervalMeasure G))
       (hPTu : MemLp (slepianDiffOp (G : ℂ) (T : ℂ) n (integralOpFun (slepianKernel n T) G u)) 2
         (intervalMeasure G)),
       hPTu.toLp (slepianDiffOp (G : ℂ) (T : ℂ) n (integralOpFun (slepianKernel n T) G u)) =
         integralOpOnIcc (slepianKernel n T) (continuous_slepianKernel n hT) G
           (hPu.toLp (slepianDiffOp (G : ℂ) (T : ℂ) n u))) := by
  have hK_cont := continuous_slepianKernel n hT
  have hK_cd := slepianKernel_smooth n hT
  have ha : ∀ k ≤ 1, ContDiffOn ℝ ∞ (slepianDivCoeffs (G : ℂ) (T : ℂ) n k) {0}ᶜ := by
    intro k hk
    interval_cases k
    · refine ((Complex.ofRealCLM.contDiff.pow 2).mul contDiff_const).contDiffOn.add ?_
      have hinv : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((t : ℂ) ^ 2)⁻¹) {0}ᶜ :=
        (contDiffOn_inv ℝ (𝕜' := ℂ)).comp (Complex.ofRealCLM.contDiff.pow 2).contDiffOn
          fun t ht ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr ht)
      have hcd : ContDiffOn ℝ ∞ (fun t : ℝ ↦ ((n : ℂ) ^ 2 - 1 / 4) / (t : ℂ) ^ 2) {0}ᶜ :=
        (contDiffOn_const.mul hinv).congr fun t _ ↦ div_eq_mul_inv _ _
      exact contDiffOn_const.mul hcd
    · exact contDiffOn_const
  have hcomm : ∀ z₁ z₂ : ℝ, z₁ ≠ 0 → z₂ ≠ 0 →
      LOp.divOpEval (G : ℂ) (slepianDivCoeffs (G : ℂ) (T : ℂ) n) 1
          (fun t ↦ slepianKernel n T t z₂) z₁ =
        LOp.divOpEval (G : ℂ) (slepianDivCoeffs (G : ℂ) (T : ℂ) n) 1
          (fun s ↦ slepianKernel n T z₁ s) z₂ := by
    intro z₁ z₂ hz₁ hz₂
    simp only [← slepianDiffOp_eq_divOpEval]
    exact slepianKernel_commutes (G : ℂ) n hT hz₁ hz₂
  have hpt : ∀ z₁ : ℝ, z₁ ≠ 0 →
      slepianDiffOp (G : ℂ) (T : ℂ) n (integralOpFun (slepianKernel n T) G u) z₁ =
        integralOpFun (slepianKernel n T) G (slepianDiffOp (G : ℂ) (T : ℂ) n u) z₁ := by
    intro z₁ hz₁
    rw [slepianDiffOp_eq_divOpEval,
      show slepianDiffOp (G : ℂ) (T : ℂ) n u =
        LOp.divOpEval (G : ℂ) (slepianDivCoeffs (G : ℂ) (T : ℂ) n) 1 u from
          funext (slepianDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) n u)]
    exact divOpEval_integralOpFun_commutes_of_vanishesNearZero hG hK_cont hK_cd 1 ha hcomm hu
      hu_van hz₁
  have hPu_mem : MemLp (slepianDiffOp (G : ℂ) (T : ℂ) n u) 2 (intervalMeasure G) := by
    rw [show slepianDiffOp (G : ℂ) (T : ℂ) n u =
        LOp.divOpEval (G : ℂ) (slepianDivCoeffs (G : ℂ) (T : ℂ) n) 1 u from
      funext (slepianDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) n u)]
    exact memLp_divOpEval_of_vanishesNearZero G 1 ha hu hu_van
  have hPTu_mem : MemLp
      (slepianDiffOp (G : ℂ) (T : ℂ) n (integralOpFun (slepianKernel n T) G u)) 2
      (intervalMeasure G) := by
    rw [show slepianDiffOp (G : ℂ) (T : ℂ) n (integralOpFun (slepianKernel n T) G u) =
        LOp.divOpEval (G : ℂ) (slepianDivCoeffs (G : ℂ) (T : ℂ) n) 1
          (integralOpFun (slepianKernel n T) G u) from
      funext (slepianDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) n _)]
    exact memLp_divOpEval_integralOpFun_of_vanishesNearZero hG hK_cont hK_cd 1 ha hcomm hu hu_van
  refine ⟨hpt, hPu_mem, hPTu_mem, ?_⟩
  have hLP := divOpEval_integralOp_commutes_of_vanishesNearZero hG hK_cont hK_cd 1 ha hcomm
    hu hu_van
    (by simpa only [← funext (slepianDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) n _)] using hPu_mem)
    (by simpa only [← funext (slepianDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) n _)] using hPTu_mem)
  simpa only [← funext (slepianDiffOp_eq_divOpEval (G : ℂ) (T : ℂ) n _)] using hLP

end Papers.arxiv_2107_00688
