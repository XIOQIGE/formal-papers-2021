module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Astamur Bagapsh, "The perturbation method for the skew-symmetric strongly elliptic systems of
PDEs", arXiv:2105.13063 (v1), https://arxiv.org/abs/2105.13063. Original paper copyright (c) 2021
Astamur Bagapsh, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Papers.arxiv_2105_13063.DiskOperators

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Basic.Real.ConjExponents
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Complex.CauchyKernel
import TauCeti.Analysis.Complex.Conformal.Area
import TauCeti.Analysis.Distribution.TestFunction.Lp
import TauCeti.Analysis.Fourier.L2Multiplier
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Function.Lp.Operator.Extension
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic
import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RieszThorin

/-!
# `L^p` Operator Bounds on the Unit Disk and Beurling Norm Continuity

This module formalizes Lemma 2 (`\label{Lp-oper-pro}`) of Astamur Bagapsh (`arXiv:2105.13063v1`),
together with the Riesz–Thorin continuity `‖K‖_p → 1` as `p → 2` and the perturbation exponent
selection `2 < p < (1 - α)⁻¹` with `τ * ‖K‖_p < 1` under standard Lean axioms.

## Main declarations (`Papers.«arxiv-2105.13063»`)

* `norm_sub_le_norm_one_sub_mul_conj`, `norm_diskCauchyKernel_le`, `diskGreenDerivLpOp`,
  `coeFn_diskGreenDerivLpOp`, `memLp_diskGreenDerivOp`, `eLpNorm_toReal_diskGreenDerivOp_le`:
  Lemma 2(i), weak-singularity domination and boundedness of $\mathcal{K}$ on $L^p(\mathbb{D})$.
* `norm_diskBeurlingZOp_eq`: Lemma 2(ii), `‖diskBeurlingZOp p‖ = ‖calderonZygmundBeurlingOp p‖`.
* `exteriorKelvinReflect`, `memLp_exteriorKelvinReflect`, `eLpNorm_exteriorKelvinReflect_le`,
  `eLpNorm_exteriorKelvinReflect_two`, `diskBeurlingConjOp_eq_conj_exterior_integral`,
  `calderonZygmundBeurlingOp_ae_eq_exterior_integral`, `diskBeurlingConjLpOp`,
  `coeFn_diskBeurlingConjLpOp`, `memLp_diskBeurlingConjOp`,
  `eLpNorm_toReal_diskBeurlingConjOp_le`, `norm_diskBeurlingConjLpOp_le`,
  `one_le_norm_diskBeurlingConjLpOp`, `norm_diskBeurlingConjLpOp_two`,
  `norm_diskBeurlingConjLpOp_two_eq_one`, `one_le_norm_calderonZygmundBeurlingOp_of_two_le`:
  Lemma 2(iii) and `\eqref{iii-proof}`.
* `norm_calderonZygmundBeurlingOp_conjExponent`,
  `tendsto_norm_calderonZygmundBeurlingOp_nhdsGT_two`,
  `tendsto_norm_calderonZygmundBeurlingOp_nhds_two`,
  `exists_exponent_two_lt_and_beurling_mul_lt_one`: Riesz–Thorin norm limit and exponent choice.

## Source correspondence

`main.tex` (`arXiv:2105.13063v1`): Lemma 2 (`\label{Lp-oper-pro}`),
`\eqref{iii-proof}`, lines 302--343 and 453--455.

## Formalization Notes

None.
-/

open Complex Filter MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ContDiff Distributions ENNReal NNReal Pointwise Real Topology

noncomputable section
public section
namespace Papers.arxiv_2105_13063

private abbrev μDisk : Measure ℂ := (volume : Measure ℂ).restrict unitDisk
private abbrev extDisk : Set ℂ := (Metric.closedBall (0 : ℂ) 1)ᶜ

/-! ### Part 1: Boundedness of $\mathcal{K}$ on $L^p(\mathbb{D})$ -/

private lemma norm_one_sub_mul_conj_sq_sub_norm_sub_sq (ζ z : ℂ) :
    ‖1 - ζ * starRingEnd ℂ z‖ ^ 2 - ‖ζ - z‖ ^ 2 = (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, mul_re, conj_re, conj_im,
    sub_im, one_im, mul_im]; ring

/-- For `ζ, z ∈ ball 0 1`, `‖ζ - z‖ ≤ ‖1 - ζ * conj z‖`. -/
theorem norm_sub_le_norm_one_sub_mul_conj {ζ z : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖ζ - z‖ ≤ ‖1 - ζ * starRingEnd ℂ z‖ := by
  have h0 : 0 ≤ (1 - ‖ζ‖ ^ 2) * (1 - ‖z‖ ^ 2) := mul_nonneg
    (by nlinarith [norm_nonneg ζ, (mem_ball_zero_iff.mp hζ).le])
    (by nlinarith [norm_nonneg z, (mem_ball_zero_iff.mp hz).le])
  have hsq : ‖ζ - z‖ ^ 2 ≤ ‖1 - ζ * starRingEnd ℂ z‖ ^ 2 := by
    linarith [norm_one_sub_mul_conj_sq_sub_norm_sub_sq ζ z]
  nlinarith [norm_nonneg (ζ - z), norm_nonneg (1 - ζ * starRingEnd ℂ z)]

/-- Pointwise weak-singularity domination for `diskCauchyKernel` on `ball 0 1` (`ζ ≠ z`). -/
theorem norm_diskCauchyKernel_le {ζ z : ℂ}
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) (hζz : ζ ≠ z) :
    ‖diskCauchyKernel ζ z‖ ≤ 2 * ‖ζ - z‖⁻¹ := by
  have hpos : 0 < ‖ζ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζz)
  have ht2 : ‖starRingEnd ℂ z / (1 - ζ * starRingEnd ℂ z)‖ ≤ ‖ζ - z‖⁻¹ := by
    rw [norm_div, norm_conj]
    exact (div_le_div_of_nonneg_right (mem_ball_zero_iff.mp hz).le (norm_nonneg _)).trans
      ((one_div_le_one_div_of_le hpos (norm_sub_le_norm_one_sub_mul_conj hζ hz)).trans_eq
        (one_div _))
  rw [diskCauchyKernel_def]; exact (norm_add_le _ _).trans (by rw [norm_inv]; linarith)

private def diskGreenIntegralKernel (z ζ : ℂ) : ℂ →L[ℂ] ℂ :=
  ((Real.pi : ℂ)⁻¹ * diskCauchyKernel ζ z) • ContinuousLinearMap.id ℂ ℂ

private lemma aestronglyMeasurable_diskGreenIntegralKernel :
    AEStronglyMeasurable (Function.uncurry diskGreenIntegralKernel) (μDisk.prod μDisk) := by
  have hc : Measurable (starRingEnd ℂ : ℂ → ℂ) := continuous_conj.measurable
  have hk : Measurable fun p : ℂ × ℂ ↦ (Real.pi : ℂ)⁻¹ * diskCauchyKernel p.2 p.1 := by
    simp only [diskCauchyKernel_def]; exact measurable_const.mul
      ((measurable_snd.sub measurable_fst).inv.add ((hc.comp measurable_fst).div
        (measurable_const.sub (measurable_snd.mul (hc.comp measurable_fst)))))
  exact ((continuous_id.smul continuous_const :
    Continuous fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ ℂ).measurable.comp
      hk).aestronglyMeasurable

private lemma diskGreenIntegralKernel_enorm_le {ζ z : ℂ} (hζ : ζ ∈ unitDisk) (hz : z ∈ unitDisk)
    (hζz : ζ ≠ z) :
    ‖diskGreenIntegralKernel z ζ‖ₑ ≤ ENNReal.ofReal (2 * Real.pi⁻¹) * ‖(ζ - z)⁻¹‖ₑ := by
  have hnorm : ‖diskGreenIntegralKernel z ζ‖ ≤ Real.pi⁻¹ * ‖diskCauchyKernel ζ z‖ :=
    (ContinuousLinearMap.opNorm_smul_le _ _).trans ((mul_le_mul_of_nonneg_left
      ContinuousLinearMap.norm_id_le (norm_nonneg _)).trans_eq
      (by rw [mul_one, norm_mul, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]))
  rw [← ofReal_norm, ← ofReal_norm, norm_inv, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hnorm.trans
    (by nlinarith [norm_diskCauchyKernel_le hζ hz hζz, inv_pos.mpr Real.pi_pos]))

private lemma disk_sub_inv_lintegral_le_six (c : ℂ) :
    ENNReal.ofReal (2 * Real.pi⁻¹) * ∫⁻ w in ball (0 : ℂ) 1, ‖(w - c)⁻¹‖ₑ ≤ (6 : ℝ≥0) := by
  refine (mul_le_mul_of_nonneg_left (TauCeti.setLIntegral_enorm_sub_inv_le _ _)
    bot_le).trans_eq ?_
  rw [Complex.volume_ball, ENNReal.ofReal_one, one_pow, one_mul,
    show (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi from ENNReal.ofReal_coe_nnreal.symm,
    ← ENNReal.ofReal_add (by positivity) Real.pi_pos.le, ← ENNReal.ofReal_mul (by positivity),
    show 2 * Real.pi⁻¹ * (2 * Real.pi + Real.pi) = 6 by field_simp [Real.pi_ne_zero]; ring]
  norm_num

private lemma lintegral_diskGreenIntegralKernel_row_le :
    ∀ᵐ z ∂μDisk, ∫⁻ ζ, ‖diskGreenIntegralKernel z ζ‖ₑ ∂μDisk ≤ (6 : ℝ≥0) := by
  filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
  have hae : ∀ᵐ ζ ∂μDisk,
      ‖diskGreenIntegralKernel z ζ‖ₑ ≤ ENNReal.ofReal (2 * Real.pi⁻¹) * ‖(ζ - z)⁻¹‖ₑ := by
    filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton z))] with ζ hζ hζz
    exact diskGreenIntegralKernel_enorm_le hζ hz hζz
  exact (lintegral_mono_ae hae).trans ((lintegral_const_mul _
    (measurable_id.sub measurable_const).inv.eNorm).trans_le (disk_sub_inv_lintegral_le_six z))

private lemma lintegral_diskGreenIntegralKernel_col_le :
    ∀ᵐ ζ ∂μDisk, ∫⁻ z, ‖diskGreenIntegralKernel z ζ‖ₑ ∂μDisk ≤ (6 : ℝ≥0) := by
  filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with ζ hζ
  have hae : ∀ᵐ z ∂μDisk,
      ‖diskGreenIntegralKernel z ζ‖ₑ ≤ ENNReal.ofReal (2 * Real.pi⁻¹) * ‖(z - ζ)⁻¹‖ₑ := by
    filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton ζ))] with z hz hzζ
    simpa [eNorm_inv (sub_ne_zero.mpr hzζ), eNorm_inv (sub_ne_zero.mpr (Ne.symm hzζ)),
      ← ofReal_norm, norm_sub_rev z ζ] using diskGreenIntegralKernel_enorm_le hζ hz (Ne.symm hzζ)
  exact (lintegral_mono_ae hae).trans ((lintegral_const_mul _
    (measurable_id.sub measurable_const).inv.eNorm).trans_le (disk_sub_inv_lintegral_le_six ζ))

/-- The Green-derivative operator $\mathcal{K}$ as a bounded continuous `ℂ`-linear operator on
$L^p(\mathbb{D})$ for `1 ≤ p ≤ ∞`. -/
def diskGreenDerivLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp ℂ p ((volume : Measure ℂ).restrict unitDisk) →L[ℂ]
      Lp ℂ p ((volume : Measure ℂ).restrict unitDisk) :=
  TauCeti.integralOperatorLp diskGreenIntegralKernel p
    aestronglyMeasurable_diskGreenIntegralKernel lintegral_diskGreenIntegralKernel_row_le
    lintegral_diskGreenIntegralKernel_col_le

/-- `diskGreenDerivOp` respects a.e. equality on `unitDisk` at every evaluation point `z`. -/
theorem diskGreenDerivOp_congr_ae {φ ψ : ℂ → ℂ}
    (h : φ =ᵐ[(volume : Measure ℂ).restrict unitDisk] ψ) (z : ℂ) :
    diskGreenDerivOp φ z = diskGreenDerivOp ψ z := by
  rw [diskGreenDerivOp_def, diskGreenDerivOp_def]
  congr 1; exact integral_congr_ae (h.mono fun _ hζ ↦ by dsimp only; rw [hζ])

/-- On `unitDisk`, `diskGreenDerivLpOp p f` agrees almost everywhere with `diskGreenDerivOp f`. -/
theorem coeFn_diskGreenDerivLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Lp ℂ p ((volume : Measure ℂ).restrict unitDisk)) :
    (diskGreenDerivLpOp p f : ℂ → ℂ) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
      diskGreenDerivOp f := by
  refine (TauCeti.coeFn_integralOperatorLp f).trans (Filter.Eventually.of_forall fun z ↦ ?_)
  change (∫ ζ in ball (0 : ℂ) 1, diskGreenIntegralKernel z ζ (f ζ)) = diskGreenDerivOp f z
  rw [diskGreenDerivOp_def, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by
    simp [diskGreenIntegralKernel, mul_assoc]

/-- For `1 ≤ p` and `φ ∈ L^p(𝔻)`, `diskGreenDerivOp φ ∈ L^p(𝔻)`. -/
theorem memLp_diskGreenDerivOp {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    MemLp (diskGreenDerivOp φ) p ((volume : Measure ℂ).restrict unitDisk) :=
  (Lp.memLp (diskGreenDerivLpOp p (hφ.toLp φ))).ae_eq <| (coeFn_diskGreenDerivLpOp p
    (hφ.toLp φ)).trans (Filter.Eventually.of_forall (diskGreenDerivOp_congr_ae hφ.coeFn_toLp))

/-- Norm bound `‖diskGreenDerivOp φ‖_{L^p(𝔻)} ≤ ‖diskGreenDerivLpOp p‖ * ‖φ‖_{L^p(𝔻)}`. -/
theorem eLpNorm_toReal_diskGreenDerivOp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    (eLpNorm (diskGreenDerivOp φ) p ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
      ‖diskGreenDerivLpOp p‖ * (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  have hae : (diskGreenDerivLpOp p (hφ.toLp φ) : ℂ → ℂ) =ᵐ[μDisk] diskGreenDerivOp φ :=
    (coeFn_diskGreenDerivLpOp p (hφ.toLp φ)).trans
      (Filter.Eventually.of_forall (diskGreenDerivOp_congr_ae hφ.coeFn_toLp))
  rw [← eLpNorm_congr_ae hae, ← Lp.norm_def, ← Lp.norm_toLp φ hφ]
  exact (diskGreenDerivLpOp p).le_opNorm (hφ.toLp φ)

/-! ### Part 2: Smooth compact-support approximation and exact `L^p` norm of $\mathcal{K}_z$ -/

private lemma exists_smooth_compactSupport_eLpNorm_sub_lt {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hptop : p ≠ ⊤) {Ω : Opens ℂ} {ψ : ℂ → ℂ} (hψ : MemLp ψ p volume)
    (hsupp : ∀ z, z ∉ (Ω : Set ℂ) → ψ z = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ φ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ z, z ∉ (Ω : Set ℂ) → φ z = 0) ∧ eLpNorm (φ - ψ) p volume < ε := by
  let μSub : Measure Ω := Measure.comap (Subtype.val : Ω → ℂ) volume
  have hopen : Topology.IsOpenEmbedding (Subtype.val : Ω → ℂ) :=
    Ω.isOpen.isOpenEmbedding_subtypeVal
  have : μSub.Regular := Measure.Regular.comap' volume hopen
  have hmp : MeasurePreserving (Subtype.val : Ω → ℂ) μSub (volume.restrict Ω) :=
    ⟨hopen.continuous.measurable, map_comap_subtype_coe Ω.isOpen.measurableSet volume⟩
  have hψ_sub : MemLp (fun z : Ω ↦ ψ z.1) p μSub := (hψ.restrict Ω).comp_measurePreserving hmp
  obtain ⟨_, ⟨φ, rfl⟩, hdist⟩ := (mem_closure_iff_nhds_basis Metric.nhds_basis_eball).mp
    (TestFunction.denseRange_toLp (n := (⊤ : ℕ∞)) (Ω := Ω) (F := ℂ) (p := p) (μ := μSub) hptop
      (hψ_sub.toLp _)) ε hε
  rw [Metric.mem_eball, TestFunction.toLp_apply, Lp.edist_toLp_toLp] at hdist
  have hφ_out : ∀ z, z ∉ (Ω : Set ℂ) → (φ : ℂ → ℂ) z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hz (φ.tsupport_subset hm)
  have hind : (Ω : Set ℂ).indicator (⇑φ - ψ) = ⇑φ - ψ := by
    ext z; by_cases hz : z ∈ (Ω : Set ℂ)
    · exact indicator_of_mem hz _
    · simp [indicator_of_notMem hz, hφ_out z hz, hsupp z hz]
  refine ⟨φ, φ.contDiff, φ.hasCompactSupport, hφ_out, ?_⟩
  rwa [← hind, eLpNorm_indicator_eq_eLpNorm_restrict Ω.isOpen.measurableSet.nullMeasurableSet,
    ← eLpNorm_comp_measurePreserving
      ((φ.continuous.aestronglyMeasurable.sub hψ.aestronglyMeasurable).restrict) hmp]

private lemma quasiMeasurePreserving_smul_volume {R : ℝ} (hR : 0 < R) :
    QuasiMeasurePreserving (fun z : ℂ ↦ R • z) volume volume := by
  refine ⟨(continuous_const_smul R).measurable.aemeasurable,
    Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  have hpre : (fun z : ℂ ↦ R • z) ⁻¹' s = R⁻¹ • s := Set.ext fun z ↦
    ⟨fun hz ↦ ⟨R • z, hz, inv_smul_smul₀ hR.ne' z⟩,
      fun ⟨w, hw, h⟩ ↦ h ▸ by change R • R⁻¹ • w ∈ s; rwa [smul_inv_smul₀ hR.ne']⟩
  rw [Measure.map_apply (continuous_const_smul R).measurable hs, hpre,
    Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hR.le), hs0, mul_zero]

private lemma norm_calderonZygmundBeurlingOp_smooth_le {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ)
    (hmem : MemLp φ p volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp) :
    ‖calderonZygmundBeurlingOp p hp hptop (hmem.toLp φ)‖ ≤
      ‖diskBeurlingZOp p hp hptop‖ * ‖hmem.toLp φ‖ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let G : ℂ → ℂ := calderonZygmundBeurlingOp p hp hptop (hmem.toLp φ)
  let Ω_B : ℂ → ℂ := fun u ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2
  obtain ⟨R₀, hR₀⟩ := hφ_supp.isCompact.isBounded.subset_ball (0 : ℂ)
  have hball_le : ∀ R : ℝ, 0 < R → tsupport φ ⊆ ball (0 : ℂ) R →
      eLpNorm G p (volume.restrict (ball (0 : ℂ) R)) ≤
        ENNReal.ofReal ‖diskBeurlingZOp p hp hptop‖ * eLpNorm φ p volume := fun R hR hsuppR ↦ by
    let φR : ℂ → ℂ := fun z ↦ φ (R • z)
    have hφR_cd : ContDiff ℝ ∞ φR := hφ_cd.comp (by fun_prop : ContDiff ℝ ∞ fun z : ℂ ↦ R • z)
    have hφR_supp : HasCompactSupport φR :=
      hφ_supp.comp_homeomorph (Homeomorph.smulOfNeZero R hR.ne')
    have hmemR : MemLp φR p volume := hφR_cd.continuous.memLp_of_hasCompactSupport hφR_supp
    have hmemR_d : MemLp φR p μDisk := hmemR.restrict unitDisk
    let fR : Lp ℂ p μDisk := hmemR_d.toLp φR
    have hφR_ind : (unitDisk : Set ℂ).indicator φR = φR := by
      ext z; by_cases hz : z ∈ (unitDisk : Set ℂ)
      · exact indicator_of_mem hz _
      · rw [indicator_of_notMem hz, eq_comm]
        refine image_eq_zero_of_notMem_tsupport (f := φ) (x := R • z) fun hm ↦ ?_
        have hlt := mem_ball_zero_iff.mp (hsuppR hm)
        rw [norm_smul, Real.norm_of_nonneg hR.le] at hlt
        rw [unitDisk_def, mem_ball_zero_iff, not_lt] at hz
        linarith [le_mul_of_one_le_right hR.le hz]
    have hext_eq : TauCeti.castLpₗᵢ (𝕜 := ℂ) Measure.restrict_univ
        (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
          unitDisk.isOpen.measurableSet.nullMeasurableSet (subset_univ _) fR) = hmemR.toLp φR := by
      rw [Lp.ext_iff]
      have h1 : (TauCeti.extendByZeroLpₗᵢ ℂ (volume : Measure ℂ)
          unitDisk.isOpen.measurableSet.nullMeasurableSet (subset_univ _) fR : ℂ → ℂ) =ᵐ[volume]
          (unitDisk : Set ℂ).indicator fR := by
        simpa [Measure.restrict_univ] using TauCeti.coeFn_extendByZeroLpₗᵢ (𝕜 := ℂ) (μ := volume)
          unitDisk.isOpen.measurableSet.nullMeasurableSet (subset_univ _) fR
      have h2 : (unitDisk : Set ℂ).indicator (fR : ℂ → ℂ) =ᵐ[volume] φR := by
        filter_upwards [(ae_restrict_iff' unitDisk.isOpen.measurableSet).mp hmemR_d.coeFn_toLp]
          with z hz_eq
        by_cases hz : z ∈ (unitDisk : Set ℂ)
        · rw [indicator_of_mem hz, hz_eq hz]
        · rw [indicator_of_notMem hz, ← hφR_ind, indicator_of_notMem hz]
      exact Filter.EventuallyEq.trans
        (Filter.Eventually.of_forall (TauCeti.coeFn_castLpₗᵢ Measure.restrict_univ _))
        (h1.trans (h2.trans hmemR.coeFn_toLp.symm))
    have hZ_ae : (diskBeurlingZOp p hp hptop fR : ℂ → ℂ) =ᵐ[μDisk] fun z ↦ G (R • z) := by
      have hpvR :=
        calderonZygmundBeurlingOp_ae_eq_singularIntegralPV hp hptop hφR_cd hφR_supp hmemR
      have hpv := (quasiMeasurePreserving_smul_volume hR).ae_eq_comp
        (calderonZygmundBeurlingOp_ae_eq_singularIntegralPV hp hptop hφ_cd hφ_supp hmem)
      have hdil : (singularIntegralPV volume Ω_B φR : ℂ → ℂ) =ᵐ[volume]
          fun z ↦ singularIntegralPV volume Ω_B φ (R • z) :=
        Filter.Eventually.of_forall (singularIntegralPV_dilation volume Ω_B φ hR)
      refine (coeFn_diskBeurlingZOp p hp hptop fR).trans ?_; rw [hext_eq]
      exact ae_restrict_of_ae (hpvR.trans (hdil.trans hpv.symm))
    have hind_eq : (unitDisk : Set ℂ).indicator (fun z ↦ G (R • z)) =
        fun z ↦ ((ball (0 : ℂ) R).indicator G) (R • z) := by
      ext z; have hiff : z ∈ (unitDisk : Set ℂ) ↔ R • z ∈ ball (0 : ℂ) R := by
        rw [unitDisk_def, mem_ball_zero_iff, mem_ball_zero_iff, norm_smul,
          Real.norm_of_nonneg hR.le]
        exact ⟨fun hz ↦ by nlinarith, (mul_lt_iff_lt_one_right hR).mp⟩
      by_cases hz : z ∈ (unitDisk : Set ℂ)
      · rw [indicator_of_mem hz, indicator_of_mem (hiff.mp hz)]
      · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mpr hz)]
    set c : ℝ≥0∞ := ENNReal.ofReal (((R ^ Module.finrank ℝ ℂ)⁻¹) ^ (1 / p).toReal)
    have hc0 : c ≠ 0 := by simp only [c, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have hlhs : c * eLpNorm G p (volume.restrict (ball (0 : ℂ) R)) =
        eLpNorm (diskBeurlingZOp p hp hptop fR) p μDisk := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet,
        ← eLpNorm_comp_smul_of_pos volume ((ball (0 : ℂ) R).indicator G) p hR, ← hind_eq,
        eLpNorm_indicator_eq_eLpNorm_restrict unitDisk.isOpen.measurableSet.nullMeasurableSet]
      exact eLpNorm_congr_ae hZ_ae.symm
    have hle : eLpNorm (diskBeurlingZOp p hp hptop fR) p μDisk ≤
        ENNReal.ofReal ‖diskBeurlingZOp p hp hptop‖ * eLpNorm fR p μDisk := by
      rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal ((diskBeurlingZOp p hp hptop).le_opNorm fR)
    have hfR_eq : eLpNorm fR p μDisk = c * eLpNorm φ p volume := by
      rw [eLpNorm_congr_ae hmemR_d.coeFn_toLp, ← eLpNorm_indicator_eq_eLpNorm_restrict
        unitDisk.isOpen.measurableSet.nullMeasurableSet, hφR_ind,
        eLpNorm_comp_smul_of_pos volume φ p hR]
    rw [hfR_eq] at hle; exact (ENNReal.mul_le_mul_iff_right hc0 ENNReal.ofReal_ne_top).mp
      (hlhs.trans_le (hle.trans_eq (by rw [← mul_assoc, mul_comm _ c, mul_assoc])))
  let B : ℝ≥0∞ := ENNReal.ofReal ‖diskBeurlingZOp p hp hptop‖ * eLpNorm φ p volume
  let Rseq : ℕ → ℝ := fun n ↦ max R₀ 1 + (n : ℝ)
  have hu : (⋃ n : ℕ, ball (0 : ℂ) (Rseq n)) = univ := eq_univ_of_forall fun z ↦
    let ⟨n, hn⟩ := exists_nat_gt ‖z‖
    mem_iUnion.mpr ⟨n, mem_ball_zero_iff.mpr (by dsimp only [Rseq]; linarith [le_max_right R₀ 1])⟩
  have hint_le : ∫⁻ z : ℂ, ‖G z‖ₑ ^ p.toReal ≤ B ^ p.toReal := by
    rw [← setLIntegral_univ, ← hu, setLIntegral_iUnion_of_directed _
      (Monotone.directed_le fun i j hij ↦ ball_subset_ball (by dsimp only [Rseq]; gcongr))]
    refine iSup_le fun n ↦ ?_
    have hRn : 0 < Rseq n := by
      dsimp only [Rseq]; linarith [le_max_right R₀ 1, Nat.cast_nonneg (α := ℝ) n]
    have hb := hball_le (Rseq n) hRn (hR₀.trans (ball_subset_ball
      (by dsimp only [Rseq]; linarith [le_max_left R₀ 1, Nat.cast_nonneg (α := ℝ) n])))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop
      (Lp.aestronglyMeasurable _).restrict] at hb
    calc ∫⁻ z in ball (0 : ℂ) (Rseq n), ‖G z‖ₑ ^ p.toReal
        = ((∫⁻ z in ball (0 : ℂ) (Rseq n), ‖G z‖ₑ ^ p.toReal) ^ (1 / p.toReal)) ^ p.toReal := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one]
      _ ≤ B ^ p.toReal := ENNReal.rpow_le_rpow hb hp_pos.le
  have hall : eLpNorm G p volume ≤ B := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (Lp.aestronglyMeasurable _)]
    exact (ENNReal.rpow_le_rpow hint_le (one_div_pos.mpr hp_pos).le).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one])
  have hreal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem.eLpNorm_ne_top) hall
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ← Lp.norm_def,
    ← Lp.norm_toLp φ hmem] at hreal

/-- For `1 < p < ∞`, `‖diskBeurlingZOp p‖ = ‖calderonZygmundBeurlingOp p‖`. -/
theorem norm_diskBeurlingZOp_eq (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p) (hptop : p ≠ ⊤) :
    ‖diskBeurlingZOp p hp hptop‖ = ‖calderonZygmundBeurlingOp p hp hptop‖ := by
  refine le_antisymm (norm_diskBeurlingZOp_le p hp hptop)
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦
      le_of_forall_pos_lt_add fun δ hδ ↦ ?_)
  let K := calderonZygmundBeurlingOp p hp hptop; let M := ‖diskBeurlingZOp p hp hptop‖
  have hdenom : 0 < ‖K‖ + M + 1 := by positivity
  let η : ℝ := δ / 2 / (‖K‖ + M + 1); have hη : 0 < η := by positivity
  obtain ⟨φ, hφ_cd, hφ_supp, -, hφ_err⟩ := exists_smooth_compactSupport_eLpNorm_sub_lt hptop
    (Ω := ⊤) (Lp.memLp f) (fun _ hz ↦ absurd trivial hz) (ENNReal.ofReal_pos.mpr hη)
  let hmem : MemLp φ p volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
  let u : Lp ℂ p volume := hmem.toLp φ
  have hdist : ‖u - f‖ ≤ η := by
    have hae : (u - f : Lp ℂ p volume) =ᵐ[volume] φ - f :=
      (Lp.coeFn_sub u f).trans (hmem.coeFn_toLp.sub (Filter.Eventually.of_forall fun _ ↦ rfl))
    rw [Lp.norm_def, eLpNorm_congr_ae hae, ← ENNReal.toReal_ofReal hη.le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hφ_err.le
  have hfu : ‖f - u‖ ≤ η := by rwa [norm_sub_rev]
  have hstep : (‖K‖ + M) * η ≤ (‖K‖ + M + 1) * η := mul_le_mul_of_nonneg_right (by linarith) hη.le
  calc ‖K f‖ = ‖K u + K (f - u)‖ := by rw [← map_add, add_sub_cancel]
    _ ≤ ‖K u‖ + ‖K (f - u)‖ := norm_add_le _ _
    _ ≤ M * ‖u‖ + ‖K‖ * ‖f - u‖ := add_le_add
        (norm_calderonZygmundBeurlingOp_smooth_le hp hptop hφ_cd hφ_supp hmem) (K.le_opNorm _)
    _ ≤ M * (‖f‖ + η) + ‖K‖ * η := by
        have hM0 : 0 ≤ M := norm_nonneg _
        gcongr
        exact (show ‖u‖ ≤ ‖f‖ + ‖u - f‖ by simpa using norm_add_le f (u - f)).trans (by gcongr)
    _ ≤ M * ‖f‖ + (‖K‖ + M + 1) * η := by linarith
    _ = M * ‖f‖ + δ / 2 := by dsimp only [η]; rw [mul_div_cancel₀ _ hdenom.ne']
    _ < M * ‖f‖ + δ := by linarith

/-! ### Part 3: Kelvin reflection and boundedness of $\mathcal{K}_{\overline{z}}$ -/

/-- Exterior Kelvin-type reflection $\varphi_2(\xi) = \overline{\varphi(1 / \overline{\xi})} /
\overline{\xi}^2$ for `1 < ‖ξ‖` and `0` on `closedBall 0 1`. -/
def exteriorKelvinReflect (φ : ℂ → ℂ) (ξ : ℂ) : ℂ :=
  if 1 < ‖ξ‖ then starRingEnd ℂ (φ (1 / starRingEnd ℂ ξ)) / (starRingEnd ℂ ξ) ^ 2 else 0

/-- Defining formula for `exteriorKelvinReflect`. -/
theorem exteriorKelvinReflect_def (φ : ℂ → ℂ) (ξ : ℂ) :
    exteriorKelvinReflect φ ξ =
      if 1 < ‖ξ‖ then starRingEnd ℂ (φ (1 / starRingEnd ℂ ξ)) / (starRingEnd ℂ ξ) ^ 2 else 0 := by
  rfl

/-- Outside the closed unit disk (`1 < ‖ξ‖`), `exteriorKelvinReflect φ ξ` evaluates to
`conj (φ (1 / conj ξ)) / (conj ξ) ^ 2`. -/
@[simp] theorem exteriorKelvinReflect_of_one_lt_norm (φ : ℂ → ℂ) {ξ : ℂ} (hξ : 1 < ‖ξ‖) :
    exteriorKelvinReflect φ ξ =
      starRingEnd ℂ (φ (1 / starRingEnd ℂ ξ)) / (starRingEnd ℂ ξ) ^ 2 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hξ h

/-- On the closed unit disk (`‖ξ‖ ≤ 1`), `exteriorKelvinReflect φ ξ = 0`. -/
@[simp] theorem exteriorKelvinReflect_of_norm_le_one (φ : ℂ → ℂ) {ξ : ℂ} (hξ : ‖ξ‖ ≤ 1) :
    exteriorKelvinReflect φ ξ = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hξ)

private lemma mem_compl_closedBall_one {z : ℂ} : z ∈ extDisk ↔ 1 < ‖z‖ := by simp
private lemma inv_image_compl_closedBall :
    (fun w : ℂ ↦ w⁻¹) '' extDisk = ball (0 : ℂ) 1 \ {0} := by
  ext ζ; simp only [mem_image, mem_compl_closedBall_one, Set.mem_sdiff, mem_ball_zero_iff,
    mem_singleton_iff]
  exact ⟨fun ⟨w, hw1, h⟩ ↦ h ▸ ⟨by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw1,
    inv_ne_zero (norm_pos_iff.mp (zero_lt_one.trans hw1))⟩,
    fun ⟨hζ1, hζ0⟩ ↦ ⟨ζ⁻¹, by rw [norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr hζ0)).mpr hζ1,
      inv_inv ζ⟩⟩
private lemma restrict_ball_diff_zero :
    (volume : Measure ℂ).restrict (ball (0 : ℂ) 1 \ {0}) =
      (volume : Measure ℂ).restrict (ball (0 : ℂ) 1) := by
  ext s hs
  rw [Measure.restrict_apply hs, Measure.restrict_apply hs]
  refine le_antisymm (measure_mono (inter_subset_inter_right s sdiff_subset)) ?_
  calc volume (s ∩ ball (0 : ℂ) 1)
      ≤ volume ((s ∩ (ball (0 : ℂ) 1 \ {0})) ∪ {0}) :=
        measure_mono fun x ⟨hxs, hxb⟩ ↦ by
          by_cases hx0 : x = 0
          · exact Or.inr hx0
          · exact Or.inl ⟨hxs, hxb, hx0⟩
    _ ≤ volume (s ∩ (ball (0 : ℂ) 1 \ {0})) + volume ({0} : Set ℂ) := measure_union_le _ _
    _ = volume (s ∩ (ball (0 : ℂ) 1 \ {0})) := by simp

private lemma quasiMeasurePreserving_kelvin :
    QuasiMeasurePreserving (fun ξ : ℂ ↦ 1 / starRingEnd ℂ ξ) (volume.restrict extDisk) μDisk := by
  have hm : Measurable fun ξ : ℂ ↦ 1 / starRingEnd ℂ ξ :=
    measurable_const.div continuous_conj.measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
  rw [Measure.map_apply hm hs, Measure.restrict_apply (hm hs)]
  let N : Set ℂ := s ∩ (ball (0 : ℂ) 1 \ {0})
  have hN_meas : MeasurableSet N := hs.inter (measurableSet_ball.diff (measurableSet_singleton 0))
  have hN0 : volume N = 0 := measure_mono_null (inter_subset_inter_right s sdiff_subset)
    ((Measure.restrict_apply hs).symm.trans hs0)
  have hsub : (fun ξ : ℂ ↦ 1 / starRingEnd ℂ ξ) ⁻¹' s ∩ extDisk ⊆
      conjLIE '' ((fun ζ : ℂ ↦ ζ⁻¹) '' N) := fun ξ ⟨hξs, hξE⟩ ↦ by
    have hξ1 : 1 < ‖ξ‖ := mem_compl_closedBall_one.mp hξE
    have hξ0 : ξ ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hξ1)
    refine ⟨starRingEnd ℂ ξ, ⟨1 / starRingEnd ℂ ξ, ⟨hξs, ?_, ?_⟩, by simp [one_div]⟩, conj_conj ξ⟩
    · simp only [one_div, mem_ball_zero_iff, norm_inv, norm_conj]; exact inv_lt_one_of_one_lt₀ hξ1
    · simp only [one_div, mem_singleton_iff]; exact inv_ne_zero ((map_ne_zero _).mpr hξ0)
  have himg1 : volume ((fun ζ : ℂ ↦ ζ⁻¹) '' N) = 0 := le_antisymm
    ((TauCeti.volume_image_le_lintegral_enorm_deriv_sq
      (fun ζ (hζ : ζ ∈ N) ↦ differentiableAt_inv hζ.2.2) hN_meas).trans
      (by rw [Measure.restrict_eq_zero.mpr hN0, lintegral_zero_measure])) bot_le
  refine measure_mono_null hsub ?_
  rw [← conjLIE.measurePreserving.measure_preimage_emb conjLIE.toHomeomorph.measurableEmbedding,
    preimage_image_eq _ conjLIE.injective, himg1]

private lemma aestronglyMeasurable_exteriorKelvinReflect {φ : ℂ → ℂ}
    (hφ : AEStronglyMeasurable φ μDisk) :
    AEStronglyMeasurable (exteriorKelvinReflect φ) volume := by
  have heq : exteriorKelvinReflect φ = extDisk.indicator
      (fun ξ ↦ starRingEnd ℂ (φ (1 / starRingEnd ℂ ξ)) / (starRingEnd ℂ ξ) ^ 2) := by
    ext ξ; by_cases hξ : 1 < ‖ξ‖
    · rw [indicator_of_mem (mem_compl_closedBall_one.mpr hξ),
        exteriorKelvinReflect_of_one_lt_norm φ hξ]
    · rw [indicator_of_notMem (mt mem_compl_closedBall_one.mp hξ),
        exteriorKelvinReflect_of_norm_le_one φ (not_lt.mp hξ)]
  rw [heq, aestronglyMeasurable_indicator_iff isClosed_closedBall.isOpen_compl.measurableSet]
  exact ((continuous_conj.comp_aestronglyMeasurable
    (hφ.comp_quasiMeasurePreserving quasiMeasurePreserving_kelvin)).mul
    ((continuous_conj.measurable.pow_const 2).inv.aestronglyMeasurable)).congr
    (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

private lemma lintegral_rpow_exteriorKelvinReflect (φ : ℂ → ℂ) {q : ℝ} (hq : 2 ≤ q) :
    ∫⁻ ξ : ℂ, ‖exteriorKelvinReflect φ ξ‖ₑ ^ q =
      ∫⁻ ζ in ball (0 : ℂ) 1, ‖ζ‖ₑ ^ (2 * q - 4) * ‖φ ζ‖ₑ ^ q := by
  have hq_pos : 0 < q := by linarith
  have hE : MeasurableSet extDisk := isClosed_closedBall.isOpen_compl.measurableSet
  have hind : (fun ξ : ℂ ↦ ‖exteriorKelvinReflect φ ξ‖ₑ ^ q) =
      extDisk.indicator (fun ξ ↦ (‖φ (1 / starRingEnd ℂ ξ)‖ₑ / ‖ξ‖ₑ ^ 2) ^ q) := by
    ext ξ; by_cases hξ : 1 < ‖ξ‖
    · rw [indicator_of_mem (mem_compl_closedBall_one.mpr hξ),
        exteriorKelvinReflect_of_one_lt_norm φ hξ, ← ofReal_norm, norm_div, norm_conj, norm_pow,
        norm_conj, ENNReal.ofReal_div_of_pos (pow_pos (zero_lt_one.trans hξ) 2),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]
    · rw [indicator_of_notMem (mt mem_compl_closedBall_one.mp hξ),
        exteriorKelvinReflect_of_norm_le_one φ (not_lt.mp hξ), eNorm_zero,
        ENNReal.zero_rpow_of_pos hq_pos]
  rw [hind,
    ← conjLIE.measurePreserving.lintegral_comp_emb conjLIE.toHomeomorph.measurableEmbedding]
  have hcomp_eq : (fun w : ℂ ↦ extDisk.indicator
        (fun ξ ↦ (‖φ (1 / starRingEnd ℂ ξ)‖ₑ / ‖ξ‖ₑ ^ 2) ^ q) (conjLIE w)) =
      extDisk.indicator
        (fun w ↦ ‖deriv (fun z : ℂ ↦ z⁻¹) w‖ₑ ^ 2 * (‖w⁻¹‖ₑ ^ (2 * q - 4) * ‖φ w⁻¹‖ₑ ^ q)) := by
    ext w; have hc : ‖(conjLIE w : ℂ)‖ = ‖w‖ := norm_conj w
    by_cases hw : 1 < ‖w‖
    · have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
      rw [indicator_of_mem (mem_compl_closedBall_one.mpr (hc.symm ▸ hw)),
        indicator_of_mem (mem_compl_closedBall_one.mpr hw),
        show ‖(conjLIE w : ℂ)‖ₑ = ‖w‖ₑ by rw [← ofReal_norm, hc, ofReal_norm]]
      simp only [conjLIE_apply, conj_conj, one_div]
      have hderiv : ‖deriv (fun z : ℂ ↦ z⁻¹) w‖ₑ ^ 2 = (‖w‖ₑ⁻¹) ^ (4 : ℝ) := by
        rw [deriv_inv, eNorm_neg, eNorm_inv (pow_ne_zero 2 hw0), eNorm_pow, ENNReal.inv_pow,
          show ((‖w‖ₑ⁻¹ ^ 2) ^ 2 : ℝ≥0∞) = (‖w‖ₑ⁻¹) ^ (4 : ℕ) by ring]; norm_cast
      rw [hderiv, eNorm_inv hw0, ← mul_assoc,
        ← ENNReal.rpow_add 4 (2 * q - 4) (by simp [eNorm_ne_top]) (by simp [hw0]),
        show (4 : ℝ) + (2 * q - 4) = 2 * q by ring, div_eq_mul_inv,
        ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le, mul_comm (‖φ w⁻¹‖ₑ ^ q)]
      congr 1; rw [ENNReal.inv_pow, ← ENNReal.rpow_natCast (‖w‖ₑ⁻¹) 2, ← ENNReal.rpow_mul,
        Nat.cast_ofNat]
    · rw [indicator_of_notMem (mt mem_compl_closedBall_one.mp (hc.symm ▸ hw)),
        indicator_of_notMem (mt mem_compl_closedBall_one.mp hw)]
  rw [hcomp_eq, lintegral_indicator hE, ← TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
    (fun w hw ↦ differentiableAt_inv (norm_pos_iff.mp (zero_lt_one.trans
      (mem_compl_closedBall_one.mp hw)))) hE inv_injective.injOn
    (fun ζ ↦ ‖ζ‖ₑ ^ (2 * q - 4) * ‖φ ζ‖ₑ ^ q), inv_image_compl_closedBall,
    restrict_ball_diff_zero]

/-- For `2 ≤ p < ∞`, `eLpNorm (exteriorKelvinReflect φ) p ≤ eLpNorm φ p` (`L^p(𝔻)`). -/
theorem eLpNorm_exteriorKelvinReflect_le {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : AEStronglyMeasurable φ ((volume : Measure ℂ).restrict unitDisk)) :
    eLpNorm (exteriorKelvinReflect φ) p volume ≤
      eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk) := by
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num : (0 : ℝ≥0∞) < 2) hp2).ne'
  have hp2_r : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp2
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop (aestronglyMeasurable_exteriorKelvinReflect
    hφ), eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hφ,
    lintegral_rpow_exteriorKelvinReflect φ hp2_r]
  refine ENNReal.rpow_le_rpow (setLIntegral_mono' measurableSet_ball fun ζ hζ ↦ ?_)
    (by positivity)
  have hζ1 : ‖ζ‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.mp hζ).le
  calc ‖ζ‖ₑ ^ (2 * p.toReal - 4) * ‖φ ζ‖ₑ ^ p.toReal
      ≤ 1 ^ (2 * p.toReal - 4) * ‖φ ζ‖ₑ ^ p.toReal := by gcongr; linarith
    _ = ‖φ ζ‖ₑ ^ p.toReal := by rw [ENNReal.one_rpow, one_mul]

/-- At `p = 2`, `exteriorKelvinReflect` is an `L^2` isometry from `𝔻` to `ℂ`. -/
theorem eLpNorm_exteriorKelvinReflect_two {φ : ℂ → ℂ}
    (hφ : AEStronglyMeasurable φ ((volume : Measure ℂ).restrict unitDisk)) :
    eLpNorm (exteriorKelvinReflect φ) 2 volume =
      eLpNorm φ 2 ((volume : Measure ℂ).restrict unitDisk) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      (aestronglyMeasurable_exteriorKelvinReflect hφ),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hφ,
    ENNReal.toReal_ofNat, lintegral_rpow_exteriorKelvinReflect φ le_rfl]
  simp [show (2 : ℝ) * 2 - 4 = 0 by ring, unitDisk_def]

/-- For `2 ≤ p < ∞` and `φ ∈ L^p(𝔻)`, `exteriorKelvinReflect φ ∈ L^p(ℂ)`. -/
theorem memLp_exteriorKelvinReflect {p : ℝ≥0∞} (hp2 : 2 ≤ p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ}
    (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    MemLp (exteriorKelvinReflect φ) p volume :=
  (eLpNorm_exteriorKelvinReflect_le hp2 hptop hφ.aestronglyMeasurable).trans_lt hφ.eLpNorm_lt_top

/-- Pointwise Kelvin change-of-variables representation of `diskBeurlingConjOp`. -/
theorem diskBeurlingConjOp_eq_conj_exterior_integral (φ : ℂ → ℂ) (z : ℂ) :
    diskBeurlingConjOp φ z =
      starRingEnd ℂ ((Real.pi : ℂ)⁻¹ *
        ∫ ξ in (Metric.closedBall (0 : ℂ) 1)ᶜ, exteriorKelvinReflect φ ξ / (ξ - z) ^ 2) := by
  have hE : MeasurableSet extDisk := isClosed_closedBall.isOpen_compl.measurableSet
  have hconj_int : starRingEnd ℂ (∫ ξ in extDisk, exteriorKelvinReflect φ ξ / (ξ - z) ^ 2) =
      ∫ ξ in extDisk, starRingEnd ℂ (exteriorKelvinReflect φ ξ / (ξ - z) ^ 2) :=
    (conjCLE.integral_comp_comm _).symm
  rw [map_mul, map_inv₀, conj_ofReal, hconj_int, ← integral_indicator hE,
    ← conjLIE.measurePreserving.integral_comp conjLIE.toHomeomorph.measurableEmbedding]
  let g : ℂ → ℂ := fun ζ ↦ φ ζ / (1 - ζ * starRingEnd ℂ z) ^ 2
  have hcomp_eq : (fun w : ℂ ↦ extDisk.indicator
        (fun ξ ↦ starRingEnd ℂ (exteriorKelvinReflect φ ξ / (ξ - z) ^ 2)) (conjLIE w)) =
      extDisk.indicator (fun w ↦ ‖deriv (fun ζ : ℂ ↦ ζ⁻¹) w‖ ^ 2 • g w⁻¹) := by
    ext w; have hc : ‖(conjLIE w : ℂ)‖ = ‖w‖ := norm_conj w
    by_cases hw : 1 < ‖w‖
    · have hw0 : w ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hw)
      have hcw0 : starRingEnd ℂ w ≠ 0 := (map_ne_zero _).mpr hw0
      rw [indicator_of_mem (mem_compl_closedBall_one.mpr (hc.symm ▸ hw)),
        indicator_of_mem (mem_compl_closedBall_one.mpr hw),
        exteriorKelvinReflect_of_one_lt_norm φ (hc.symm ▸ hw)]
      simp only [conjLIE_apply, map_div₀, map_pow, map_sub, conj_conj, deriv_inv, norm_neg,
        norm_inv, norm_pow, real_smul, g, one_div]; push_cast
      rw [show ((‖w‖ : ℂ) ^ 2)⁻¹ ^ 2 = (w ^ 2 * (starRingEnd ℂ w) ^ 2)⁻¹ by
        rw [show (‖w‖ : ℂ) ^ 2 = w * starRingEnd ℂ w by
          rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj], inv_pow, mul_pow]]
      have hfac : w * (1 - w⁻¹ * starRingEnd ℂ z) = w - starRingEnd ℂ z := by
        rw [mul_sub, mul_one, mul_inv_cancel_left₀ hw0]
      by_cases hden : w - starRingEnd ℂ z = 0
      · simp [hden, (mul_eq_zero.mp (hfac.trans hden)).resolve_left hw0]
      · have hden2 : 1 - w⁻¹ * starRingEnd ℂ z ≠ 0 := fun h0 ↦ hden (by rw [← hfac, h0, mul_zero])
        field_simp [hw0, hcw0, hden, hden2]
    · rw [indicator_of_notMem (mt mem_compl_closedBall_one.mp (hc.symm ▸ hw)),
        indicator_of_notMem (mt mem_compl_closedBall_one.mp hw)]
  rw [hcomp_eq, integral_indicator hE, ← TauCeti.integral_image_eq_integral_norm_deriv_sq_smul
    (fun w hw ↦ differentiableAt_inv (norm_pos_iff.mp (zero_lt_one.trans
      (mem_compl_closedBall_one.mp hw)))) hE inv_injective.injOn g,
    inv_image_compl_closedBall, restrict_ball_diff_zero, diskBeurlingConjOp_def]

private lemma calderonZygmundBeurlingOp_smooth_exterior {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : HasCompactSupport φ) (hφ_ball : ∀ ξ : ℂ, ‖ξ‖ ≤ 1 → φ ξ = 0)
    (hmem : MemLp φ p volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp) :
    (calderonZygmundBeurlingOp p hp hptop (hmem.toLp φ) : ℂ → ℂ) =ᵐ[μDisk]
      fun z ↦ (Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, φ ξ / (ξ - z) ^ 2 := by
  let Ω_B : ℂ → ℂ := fun u ↦ (Real.pi : ℂ)⁻¹ * (starRingEnd ℂ u) ^ 2
  have hE : MeasurableSet extDisk := isClosed_closedBall.isOpen_compl.measurableSet
  have hpv_ball : ∀ z ∈ ball (0 : ℂ) 1, singularIntegralPV volume Ω_B φ z =
      (Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, φ ξ / (ξ - z) ^ 2 := fun z hz ↦ by
    have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, singularIntegralTrunc volume Ω_B ε φ z =
        (Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, φ ξ / (ξ - z) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr (mem_ball_zero_iff.mp hz)))] with ε _ hε1
      rw [singularIntegralTrunc_def]
      have hker : ∀ y : ℂ, (Ω_B (‖y‖⁻¹ • y) / (‖y‖ : ℂ) ^ Module.finrank ℝ ℂ) • φ (z - y) =
          (Real.pi : ℂ)⁻¹ * (y⁻¹ ^ 2 * φ (z - y)) := fun y ↦ by
        rcases eq_or_ne y 0 with rfl | hy0
        · simp [Ω_B]
        · have hcy : starRingEnd ℂ y ≠ 0 := (map_ne_zero _).mpr hy0
          rw [finrank_real_complex, smul_eq_mul, real_smul]; dsimp only [Ω_B]
          rw [map_mul, conj_ofReal, mul_pow, ofReal_inv, inv_pow,
            show (‖y‖ : ℂ) ^ 2 = y * starRingEnd ℂ y by
              rw [← ofReal_pow, ← normSq_eq_norm_sq, mul_conj]]
          field_simp [hy0, hcy]
      have hfull : ∫ y in {y : ℂ | ε < ‖y‖},
            (Ω_B (‖y‖⁻¹ • y) / (‖y‖ : ℂ) ^ Module.finrank ℝ ℂ) • φ (z - y) =
          (Real.pi : ℂ)⁻¹ * ∫ y : ℂ, y⁻¹ ^ 2 * φ (z - y) := by
        rw [← integral_indicator (isOpen_lt continuous_const continuous_norm).measurableSet,
          ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_); dsimp only
        by_cases hy : ε < ‖y‖
        · rw [indicator_of_mem hy, hker y]
        · rw [indicator_of_notMem (show y ∉ {y : ℂ | ε < ‖y‖} from hy),
            hφ_ball (z - y) (by linarith [norm_sub_le z y, not_lt.mp hy, mem_Iio.mp hε1]),
            mul_zero, mul_zero]
      rw [hfull]; congr 1
      have hshift : (∫ y : ℂ, y⁻¹ ^ 2 * φ (z - y)) = ∫ ξ : ℂ, (z - ξ)⁻¹ ^ 2 * φ ξ := by
        simpa only [sub_sub_cancel] using
          integral_sub_left_eq_self (fun ξ : ℂ ↦ (z - ξ)⁻¹ ^ 2 * φ ξ) volume z
      rw [hshift, ← integral_indicator hE]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_); dsimp only
      by_cases hξ : 1 < ‖ξ‖
      · rw [indicator_of_mem (mem_compl_closedBall_one.mpr hξ), inv_pow, div_eq_mul_inv, mul_comm,
          show (z - ξ) ^ 2 = (ξ - z) ^ 2 by ring]
      · rw [indicator_of_notMem (mt mem_compl_closedBall_one.mp hξ),
          hφ_ball ξ (not_lt.mp hξ), mul_zero]
    rw [singularIntegralPV_def]
    exact (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)).limUnder_eq
  filter_upwards [ae_restrict_of_ae
    (calderonZygmundBeurlingOp_ae_eq_singularIntegralPV hp hptop hφ_cd hφ_supp hmem),
    ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz_eq hz_in
  exact hz_eq.trans (hpv_ball z hz_in)

private def exteriorSqInvKernel (z ξ : ℂ) : ℂ →L[ℂ] ℂ :=
  ((Real.pi : ℂ)⁻¹ * ((ξ - z) ^ 2)⁻¹) • ContinuousLinearMap.id ℂ ℂ

private lemma aestronglyMeasurable_exteriorIntegral {g : ℂ → ℂ}
    (hg : AEStronglyMeasurable g volume) (μ : Measure ℂ) :
    AEStronglyMeasurable (fun z ↦ (Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, g ξ / (ξ - z) ^ 2) μ := by
  have hm_k : Measurable (Function.uncurry exteriorSqInvKernel) :=
    ((continuous_id.smul continuous_const :
      Continuous fun c : ℂ ↦ c • ContinuousLinearMap.id ℂ ℂ).measurable).comp
      (measurable_const.mul (((measurable_snd.sub measurable_fst).pow_const 2).inv))
  refine (TauCeti.aestronglyMeasurable_integral_apply (μ := μ) (ν := volume.restrict extDisk)
    hm_k.aestronglyMeasurable hg.restrict).congr (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only [exteriorSqInvKernel]; rw [← integral_const_mul]
  exact setIntegral_congr_fun isClosed_closedBall.isOpen_compl.measurableSet fun _ _ ↦ by
    simp [div_eq_inv_mul, mul_assoc]

private lemma exterior_integral_sub_enorm_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hptop : p ≠ ⊤) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ Cr : ℝ≥0∞, Cr ≠ ⊤ ∧ ∀ {g₁ g₂ : ℂ → ℂ}, MemLp g₁ p volume → MemLp g₂ p volume →
      ∀ z ∈ ball (0 : ℂ) r,
        ‖((Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, g₁ ξ / (ξ - z) ^ 2) -
          ((Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, g₂ ξ / (ξ - z) ^ 2)‖ₑ ≤
          Cr * eLpNorm (g₁ - g₂) p volume := by
  let q : ℝ≥0∞ := p.conjExponent
  let _ : p.HolderConjugate q := ENNReal.HolderConjugate.conjExponent Fact.out
  let _ : q.HolderConjugate p := ENNReal.HolderConjugate.symm
  have hq_eq : q = 1 + (p - 1)⁻¹ := ENNReal.HolderConjugate.conj_eq
  have hq1 : 1 < q := hq_eq ▸ ENNReal.lt_add_right ENNReal.one_ne_top
    (ENNReal.inv_ne_zero.mpr (ne_top_of_le_ne_top hptop tsub_le_self))
  have hqtop : q ≠ ⊤ := hq_eq ▸ ENNReal.add_ne_top.mpr
    ⟨ENNReal.one_ne_top, ENNReal.inv_ne_top.mpr (tsub_pos_of_lt hp).ne'⟩
  have hq_gt1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop).mpr hq1
  have hE : MeasurableSet extDisk := isClosed_closedBall.isOpen_compl.measurableSet
  have hker_int : IntegrableOn (fun ξ : ℂ ↦ ‖ξ‖ ^ (-2 * q.toReal)) extDisk volume := by
    rw [TauCeti.integrableOn_norm_rpow_compl_closedBall_iff zero_lt_one, finrank_real_complex]
    push_cast; linarith
  have hker_mem : MemLp (fun ξ : ℂ ↦ ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) q (volume.restrict extDisk) := by
    have hm : AEStronglyMeasurable (fun ξ : ℂ ↦ ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ))
        (volume.restrict extDisk) := (continuous_ofReal.measurable.comp
      (continuous_norm.measurable.pow_const (-2 : ℝ))).aestronglyMeasurable
    change eLpNorm _ q _ < ⊤
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hq1).ne' hqtop hm]
    have hle : ∫⁻ ξ in extDisk, ‖((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)‖ₑ ^ q.toReal ≤
        ∫⁻ ξ in extDisk, ‖‖ξ‖ ^ (-2 * q.toReal)‖ₑ := setLIntegral_mono' hE fun ξ hξ ↦ by
      have hξ0 : 0 < ‖ξ‖ := zero_lt_one.trans (mem_compl_closedBall_one.mp hξ)
      rw [← ofReal_norm, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hξ0.le _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hξ0 _), ← Real.rpow_mul hξ0.le,
        ← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg hξ0.le _)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hle.trans_lt hker_int.2).ne
  let k0 : ℝ≥0∞ := eLpNorm (fun ξ : ℂ ↦ ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) q (volume.restrict extDisk)
  let Cr : ℝ≥0∞ := ENNReal.ofReal Real.pi⁻¹ * (ENNReal.ofReal ((1 - r)⁻¹ ^ 2) * k0)
  refine ⟨Cr, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hker_mem.eLpNorm_ne_top), ?_⟩
  intro g₁ g₂ hg₁ hg₂ z hz
  have hdom : ∀ᵐ ξ ∂volume.restrict extDisk,
      ‖((ξ - z) ^ 2)⁻¹‖ ≤ ‖(((1 - r)⁻¹ ^ 2 : ℝ) : ℂ) • ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)‖ := by
    filter_upwards [ae_restrict_mem hE] with ξ hξ
    have hξ1 : 1 < ‖ξ‖ := mem_compl_closedBall_one.mp hξ
    have hξ0 : 0 < ‖ξ‖ := zero_lt_one.trans hξ1
    have hinv_le : ‖ξ - z‖⁻¹ ≤ (1 - r)⁻¹ * ‖ξ‖⁻¹ := by
      rw [← mul_inv]; refine inv_anti₀ (mul_pos (sub_pos.mpr hr1) hξ0) ?_
      linarith [norm_sub_norm_le ξ z,
        (mem_ball_zero_iff.mp hz).trans (lt_mul_of_one_lt_right hr0 hξ1)]
    rw [norm_inv, norm_pow, ← inv_pow, norm_smul, norm_real, Real.norm_of_nonneg (sq_nonneg _),
      norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hξ0.le _),
      show ‖ξ‖ ^ (-2 : ℝ) = ‖ξ‖⁻¹ ^ 2 by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg hξ0.le, Real.rpow_natCast,
          inv_pow], ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hinv_le 2
  have he_le : eLpNorm (fun ξ : ℂ ↦ ((ξ - z) ^ 2)⁻¹) q (volume.restrict extDisk) ≤
      ENNReal.ofReal ((1 - r)⁻¹ ^ 2) * k0 := by
    refine (eLpNorm_mono_ae (((measurable_id.sub measurable_const).pow_const
      2).inv.aestronglyMeasurable) hdom).trans_eq ?_
    change eLpNorm ((((1 - r)⁻¹ ^ 2 : ℝ) : ℂ) • fun ξ : ℂ ↦ ((‖ξ‖ ^ (-2 : ℝ) : ℝ) : ℂ)) q _ = _
    rw [eLpNorm_const_smul, ← ofReal_norm, norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hmem_z : MemLp (fun ξ : ℂ ↦ ((ξ - z) ^ 2)⁻¹) q (volume.restrict extDisk) :=
    he_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hker_mem.eLpNorm_lt_top)
  have hint : ∀ {g : ℂ → ℂ}, MemLp g p volume →
      IntegrableOn (fun ξ ↦ g ξ / (ξ - z) ^ 2) extDisk volume := fun hg ↦
    ((hg.restrict _).integrable_mul hmem_z).congr
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  have hsub_eq : ((Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, g₁ ξ / (ξ - z) ^ 2) -
        ((Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, g₂ ξ / (ξ - z) ^ 2) =
      (Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, (g₁ - g₂) ξ * ((ξ - z) ^ 2)⁻¹ := by
    rw [← mul_sub, ← integral_sub (hint hg₁) (hint hg₂)]
    congr 1; exact setIntegral_congr_fun hE fun _ _ ↦ by simp [div_eq_mul_inv, sub_mul]
  rw [hsub_eq, eNorm_mul, show ‖(Real.pi : ℂ)⁻¹‖ₑ = ENNReal.ofReal Real.pi⁻¹ by
    rw [← ofReal_norm, norm_inv, norm_real, Real.norm_of_nonneg Real.pi_pos.le]]
  calc ENNReal.ofReal Real.pi⁻¹ * ‖∫ ξ in extDisk, (g₁ - g₂) ξ * ((ξ - z) ^ 2)⁻¹‖ₑ
      ≤ ENNReal.ofReal Real.pi⁻¹ * (eLpNorm (g₁ - g₂) p (volume.restrict extDisk) *
          eLpNorm (fun ξ : ℂ ↦ ((ξ - z) ^ 2)⁻¹) q (volume.restrict extDisk)) :=
        mul_le_mul_of_nonneg_left TauCeti.enorm_integral_mul_le bot_le
    _ ≤ ENNReal.ofReal Real.pi⁻¹ *
          (eLpNorm (g₁ - g₂) p volume * (ENNReal.ofReal ((1 - r)⁻¹ ^ 2) * k0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul' (eLpNorm_restrict_le _ _ _ _) he_le) bot_le
    _ = Cr * eLpNorm (g₁ - g₂) p volume := by
        dsimp only [Cr]
        rw [mul_comm (eLpNorm (g₁ - g₂) p volume) (ENNReal.ofReal ((1 - r)⁻¹ ^ 2) * k0),
          ← mul_assoc]

/-- Off-support integral representation of `calderonZygmundBeurlingOp` on `unitDisk` for
`ψ ∈ L^p(ℂ)` (`1 < p < ∞`) vanishing on `closedBall 0 1`. -/
theorem calderonZygmundBeurlingOp_ae_eq_exterior_integral {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 1 < p) (hptop : p ≠ ⊤) {ψ : ℂ → ℂ} (hψ : MemLp ψ p volume)
    (hsupp : ∀ ξ ∈ Metric.closedBall (0 : ℂ) 1, ψ ξ = 0) :
    (calderonZygmundBeurlingOp p hp hptop (hψ.toLp ψ) : ℂ → ℂ) =ᵐ[(volume : Measure ℂ).restrict
        unitDisk]
      fun z ↦ (Real.pi : ℂ)⁻¹ * ∫ ξ in (Metric.closedBall (0 : ℂ) 1)ᶜ, ψ ξ / (ξ - z) ^ 2 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  let extOpen : Opens ℂ := ⟨extDisk, isClosed_closedBall.isOpen_compl⟩
  let Text : (ℂ → ℂ) → ℂ → ℂ := fun g z ↦ (Real.pi : ℂ)⁻¹ * ∫ ξ in extDisk, g ξ / (ξ - z) ^ 2
  have hsub_ball : ∀ r : ℝ, 0 < r → r < 1 →
      (calderonZygmundBeurlingOp p hp hptop (hψ.toLp ψ) : ℂ → ℂ) =ᵐ[
        volume.restrict (ball (0 : ℂ) r)] Text ψ := fun r hr0 hr1 ↦ by
    let μr := volume.restrict (ball (0 : ℂ) r); let K := calderonZygmundBeurlingOp p hp hptop
    obtain ⟨Cr, hCr_top, hCr⟩ := exterior_integral_sub_enorm_le hp hptop hr0 hr1
    suffices he0 : eLpNorm ((K (hψ.toLp ψ) : ℂ → ℂ) - Text ψ) p μr = 0 from
      ((eLpNorm_eq_zero_iff hp0).mp he0).mono fun _ hz ↦ sub_eq_zero.mp hz
    refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) bot_le; rw [zero_add]
    rcases eq_or_ne δ ⊤ with rfl | _
    · exact le_top
    · have hμr_top : μr univ ≠ ⊤ := by
        rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top.ne
      let cK : ℝ≥0∞ := ENNReal.ofReal ‖K‖; let M : ℝ≥0∞ := cK + (μr univ) ^ p.toReal⁻¹ * Cr + 1
      have hM_ne0 : M ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one le_add_self)
      have hM_top : M ≠ ⊤ := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨ENNReal.ofReal_ne_top,
          ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hμr_top) hCr_top⟩,
        ENNReal.one_ne_top⟩
      obtain ⟨φ, hφ_cd, hφ_supp, hφ_out, hφ_err⟩ := exists_smooth_compactSupport_eLpNorm_sub_lt
        hptop (Ω := extOpen) hψ (fun ξ hξ ↦ hsupp ξ (not_not.mp hξ))
        (ENNReal.div_pos hδ.ne' hM_top)
      let hmem : MemLp φ p volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
      have hsm_ae : (K (hmem.toLp φ) : ℂ → ℂ) =ᵐ[μr] Text φ :=
        ae_mono (Measure.restrict_mono (ball_subset_ball hr1.le) le_rfl)
          (calderonZygmundBeurlingOp_smooth_exterior hp hptop hφ_cd hφ_supp
            (fun ξ hξ ↦ hφ_out ξ (not_not.mpr (mem_closedBall_zero_iff.mpr hξ))) hmem)
      set u₁ : ℂ → ℂ := (K (hψ.toLp ψ) : ℂ → ℂ) - (K (hmem.toLp φ) : ℂ → ℂ)
      set u₃ : ℂ → ℂ := Text φ - Text ψ
      have hae_split : ((K (hψ.toLp ψ) : ℂ → ℂ) - Text ψ) =ᵐ[μr] u₁ + u₃ := hsm_ae.mono fun z hz ↦
        by dsimp only [u₁, u₃, Pi.sub_apply, Pi.add_apply]; rw [hz, sub_add_sub_cancel]
      have h1 : eLpNorm u₁ p μr ≤ cK * eLpNorm (φ - ψ) p volume := by
        calc eLpNorm u₁ p μr ≤ eLpNorm u₁ p volume := eLpNorm_restrict_le _ _ _ _
          _ = ENNReal.ofReal ‖K (hψ.toLp ψ - hmem.toLp φ)‖ := by
              rw [map_sub, ofReal_norm, Lp.eNorm_def]
              exact eLpNorm_congr_ae (Lp.coeFn_sub _ _).symm
          _ ≤ cK * ENNReal.ofReal ‖hψ.toLp ψ - hmem.toLp φ‖ := by
              dsimp only [cK]; rw [← ENNReal.ofReal_mul (norm_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (K.le_opNorm _)
          _ = cK * eLpNorm (φ - ψ) p volume := by
              congr 1; rw [norm_sub_rev, ofReal_norm, Lp.eNorm_def]
              exact eLpNorm_congr_ae
                ((Lp.coeFn_sub _ _).trans (hmem.coeFn_toLp.sub hψ.coeFn_toLp))
      have h3 : eLpNorm u₃ p μr ≤ (μr univ) ^ p.toReal⁻¹ * (Cr * eLpNorm (φ - ψ) p volume) := by
        have hc0_top : Cr * eLpNorm (φ - ψ) p volume ≠ ⊤ :=
          ENNReal.mul_ne_top hCr_top (hφ_err.trans_le le_top).ne
        have hae_bdd : ∀ᵐ z ∂μr, ‖u₃ z‖ ≤ (Cr * eLpNorm (φ - ψ) p volume).toReal := by
          filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
          rw [← ENNReal.ofReal_le_iff_le_toReal hc0_top, ofReal_norm]; exact hCr hmem hψ z hz
        exact (eLpNorm_le_of_ae_bound ((aestronglyMeasurable_exteriorIntegral
          hmem.aestronglyMeasurable μr).sub (aestronglyMeasurable_exteriorIntegral
            hψ.aestronglyMeasurable μr)) hae_bdd).trans_eq (by rw [ENNReal.ofReal_toReal hc0_top])
      calc eLpNorm ((K (hψ.toLp ψ) : ℂ → ℂ) - Text ψ) p μr
          = eLpNorm (u₁ + u₃) p μr := eLpNorm_congr_ae hae_split
        _ ≤ eLpNorm u₁ p μr + eLpNorm u₃ p μr :=
            eLpNorm_add_le (μ := μr) (f := u₁) (g := u₃) Fact.out
        _ ≤ cK * eLpNorm (φ - ψ) p volume +
              (μr univ) ^ p.toReal⁻¹ * (Cr * eLpNorm (φ - ψ) p volume) := add_le_add h1 h3
        _ = (cK + (μr univ) ^ p.toReal⁻¹ * Cr) * eLpNorm (φ - ψ) p volume := by
            rw [← mul_assoc, ← add_mul]
        _ ≤ M * (δ / M) := mul_le_mul' (by dsimp only [M]; exact le_self_add) hφ_err.le
        _ = δ := ENNReal.mul_div_cancel hM_ne0 hM_top
  have hiU : (unitDisk : Set ℂ) = ⋃ m : ℕ, ball (0 : ℂ) (1 - ((m : ℝ) + 2)⁻¹) := by
    ext z; rw [unitDisk_def, mem_ball_zero_iff, mem_iUnion]
    refine ⟨fun hz ↦ ?_,
      fun ⟨m, hm⟩ ↦ (mem_ball_zero_iff.mp hm).trans (sub_lt_self 1 (by positivity))⟩
    obtain ⟨m, hm⟩ := exists_nat_gt ((1 - ‖z‖)⁻¹)
    exact ⟨m, mem_ball_zero_iff.mpr (by linarith [(inv_lt_comm₀
      (by positivity : (0 : ℝ) < (m : ℝ) + 2) (sub_pos.mpr hz)).mpr (by linarith)])⟩
  change ∀ᵐ z ∂volume.restrict (unitDisk : Set ℂ), _; rw [hiU, ae_restrict_iUnion_iff]; intro m
  have hlt : 0 < 1 - ((m : ℝ) + 2)⁻¹ := by
    linarith [inv_lt_one_of_one_lt₀
      (by linarith [Nat.cast_nonneg (α := ℝ) m] : (1 : ℝ) < (m : ℝ) + 2)]
  exact hsub_ball _ hlt (sub_lt_self 1 (by positivity))

/-- `diskBeurlingConjOp` respects a.e. equality on `unitDisk` at every evaluation point `z`. -/
theorem diskBeurlingConjOp_congr_ae {φ ψ : ℂ → ℂ}
    (h : φ =ᵐ[(volume : Measure ℂ).restrict unitDisk] ψ) (z : ℂ) :
    diskBeurlingConjOp φ z = diskBeurlingConjOp ψ z := by
  rw [diskBeurlingConjOp_def, diskBeurlingConjOp_def]
  congr 1; exact integral_congr_ae (h.mono fun _ hζ ↦ by dsimp only; rw [hζ])

private lemma diskBeurlingConjOp_add_of_integrableOn {φ ψ : ℂ → ℂ}
    (hφ : IntegrableOn φ (ball (0 : ℂ) 1)) (hψ : IntegrableOn ψ (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    diskBeurlingConjOp (φ + ψ) z = diskBeurlingConjOp φ z + diskBeurlingConjOp ψ z := by
  have hcont : ContinuousOn (fun ζ : ℂ ↦ ((1 - ζ * starRingEnd ℂ z) ^ 2)⁻¹)
      (closedBall (0 : ℂ) 1) :=
    ContinuousOn.inv₀ (by fun_prop) fun ζ hζ ↦ pow_ne_zero 2 (by
      rw [mul_comm]; exact TauCeti.one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_closedBall_zero_iff.mp hζ) (mem_ball_zero_iff.mp hz))
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hcont
  have hint : ∀ {g : ℂ → ℂ}, IntegrableOn g (ball (0 : ℂ) 1) →
      IntegrableOn (fun ζ ↦ g ζ / (1 - ζ * starRingEnd ℂ z) ^ 2) (ball (0 : ℂ) 1) :=
    fun hg ↦ (hg.norm.const_mul C).mono' (hg.aestronglyMeasurable.mul
      ((hcont.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)) <| by
      filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
      rw [div_eq_mul_inv, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC ζ (ball_subset_closedBall hζ)) (norm_nonneg _)
  rw [diskBeurlingConjOp_def, diskBeurlingConjOp_def, diskBeurlingConjOp_def, ← mul_add,
    ← integral_add (hint hφ) (hint hψ)]
  congr 1; exact setIntegral_congr_fun measurableSet_ball fun _ _ ↦ by simp [add_div]

private lemma eLpNorm_diskBeurlingConjOp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ : MemLp φ p μDisk) :
    eLpNorm (diskBeurlingConjOp φ) p μDisk ≤
      ENNReal.ofReal ‖calderonZygmundBeurlingOp p
          (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2) hptop‖ *
        eLpNorm φ p μDisk := by
  let hp1 : 1 < p := lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2
  let hψ := memLp_exteriorKelvinReflect hp2 hptop hφ
  let u := calderonZygmundBeurlingOp p hp1 hptop (hψ.toLp (exteriorKelvinReflect φ))
  have hae : diskBeurlingConjOp φ =ᵐ[μDisk] fun z ↦ starRingEnd ℂ (u z) := by
    filter_upwards [calderonZygmundBeurlingOp_ae_eq_exterior_integral hp1 hptop hψ (fun ξ hξ ↦
      exteriorKelvinReflect_of_norm_le_one φ (mem_closedBall_zero_iff.mp hξ))] with z hz
    rw [diskBeurlingConjOp_eq_conj_exterior_integral φ z, ← hz]
  rw [eLpNorm_congr_ae hae]
  calc eLpNorm (fun z ↦ starRingEnd ℂ (u z)) p μDisk = eLpNorm u p μDisk :=
        eLpNorm_congr_norm_ae (continuous_conj.comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable u).restrict) (Lp.aestronglyMeasurable u).restrict
          (Filter.Eventually.of_forall fun z ↦ norm_conj (u z))
    _ ≤ eLpNorm u p volume := eLpNorm_restrict_le _ _ _ _
    _ ≤ ENNReal.ofReal ‖calderonZygmundBeurlingOp p hp1 hptop‖ *
          eLpNorm (hψ.toLp (exteriorKelvinReflect φ)) p volume := by
        rw [← Lp.eNorm_def, ← Lp.eNorm_def, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_mul (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal ((calderonZygmundBeurlingOp p hp1 hptop).le_opNorm _)
    _ = ENNReal.ofReal ‖calderonZygmundBeurlingOp p hp1 hptop‖ *
          eLpNorm (exteriorKelvinReflect φ) p volume := by rw [eLpNorm_congr_ae hψ.coeFn_toLp]
    _ ≤ ENNReal.ofReal ‖calderonZygmundBeurlingOp p hp1 hptop‖ * eLpNorm φ p μDisk := by
        gcongr; exact eLpNorm_exteriorKelvinReflect_le hp2 hptop hφ.aestronglyMeasurable

/-- For `2 ≤ p < ∞` and `φ ∈ L^p(𝔻)`, `diskBeurlingConjOp φ ∈ L^p(𝔻)`. -/
theorem memLp_diskBeurlingConjOp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ⊤)
    {φ : ℂ → ℂ} (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    MemLp (diskBeurlingConjOp φ) p ((volume : Measure ℂ).restrict unitDisk) := by
  exact (eLpNorm_diskBeurlingConjOp_le hp2 hptop hφ).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hφ.eLpNorm_lt_top)

/-- Norm bound on `L^p(𝔻)`:
`‖diskBeurlingConjOp φ‖_{L^p(𝔻)} ≤ ‖calderonZygmundBeurlingOp p‖ * ‖φ‖_{L^p(𝔻)}`. -/
theorem eLpNorm_toReal_diskBeurlingConjOp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hptop : p ≠ ⊤) {φ : ℂ → ℂ} (hφ : MemLp φ p ((volume : Measure ℂ).restrict unitDisk)) :
    (eLpNorm (diskBeurlingConjOp φ) p ((volume : Measure ℂ).restrict unitDisk)).toReal ≤
      ‖calderonZygmundBeurlingOp p (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2) hptop‖ *
        (eLpNorm φ p ((volume : Measure ℂ).restrict unitDisk)).toReal := by
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hφ.eLpNorm_ne_top)
    (eLpNorm_diskBeurlingConjOp_le hp2 hptop hφ)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at hreal

/-- The conjugate disk Beurling operator $\mathcal{K}_{\overline{z}}$ as a bounded continuous
`ℂ`-linear operator on $L^p(\mathbb{D})$ for `2 ≤ p < ∞`. -/
def diskBeurlingConjLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ⊤) :
    Lp ℂ p ((volume : Measure ℂ).restrict unitDisk) →L[ℂ]
      Lp ℂ p ((volume : Measure ℂ).restrict unitDisk) :=
  LinearMap.mkContinuous
    { toFun f := (memLp_diskBeurlingConjOp hp2 hptop (Lp.memLp f)).toLp (diskBeurlingConjOp f)
      map_add' f g := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        let _ : IsFiniteMeasure μDisk :=
          ⟨by rw [Measure.restrict_apply_univ, unitDisk_def]; exact measure_ball_lt_top⟩
        filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet] with z hz
        rw [diskBeurlingConjOp_congr_ae (Lp.coeFn_add f g) z,
          diskBeurlingConjOp_add_of_integrableOn ((Lp.memLp f).integrable Fact.out)
            ((Lp.memLp g).integrable Fact.out) hz, Pi.add_apply]
      map_smul' c f := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun z ↦ by
          rw [diskBeurlingConjOp_congr_ae (Lp.coeFn_smul c f) z, diskBeurlingConjOp_smul,
            Pi.smul_apply]) }
    ‖calderonZygmundBeurlingOp p (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2) hptop‖
    fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [Lp.norm_toLp, Lp.norm_def]
      exact eLpNorm_toReal_diskBeurlingConjOp_le hp2 hptop (Lp.memLp f)

/-- On `unitDisk`, `diskBeurlingConjLpOp p hp2 hptop f` agrees almost everywhere with
`diskBeurlingConjOp f`. -/
theorem coeFn_diskBeurlingConjLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ⊤)
    (f : Lp ℂ p ((volume : Measure ℂ).restrict unitDisk)) :
    (diskBeurlingConjLpOp p hp2 hptop f : ℂ → ℂ) =ᵐ[(volume : Measure ℂ).restrict unitDisk]
      diskBeurlingConjOp f := by
  exact (memLp_diskBeurlingConjOp hp2 hptop (Lp.memLp f)).coeFn_toLp

/-- For `2 ≤ p < ∞`, `‖diskBeurlingConjLpOp p‖ ≤ ‖calderonZygmundBeurlingOp p‖`. -/
theorem norm_diskBeurlingConjLpOp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) (hptop : p ≠ ⊤) :
    ‖diskBeurlingConjLpOp p hp2 hptop‖ ≤
      ‖calderonZygmundBeurlingOp p
        (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2) hp2) hptop‖ := by
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _

/-- Because `diskBeurlingConjOp (fun _ ↦ 1) = 1` on `𝔻`, `1 ≤ ‖diskBeurlingConjLpOp p‖`. -/
theorem one_le_norm_diskBeurlingConjLpOp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (hptop : p ≠ ⊤) : 1 ≤ ‖diskBeurlingConjLpOp p hp2 hptop‖ := by
  let _ : IsFiniteMeasure μDisk :=
    ⟨by rw [Measure.restrict_apply_univ, unitDisk_def]; exact measure_ball_lt_top⟩
  have h1 : MemLp (fun _ : ℂ ↦ (1 : ℂ)) p μDisk := memLp_const (1 : ℂ)
  let u1 : Lp ℂ p μDisk := h1.toLp (fun _ ↦ 1)
  have hu1_pos : 0 < ‖u1‖ := norm_pos_iff.mpr fun hu0 ↦ by
    have hae0 : (u1 : ℂ → ℂ) =ᵐ[μDisk] 0 := by rw [hu0]; exact Lp.coeFn_zero ℂ p μDisk
    have hint : ∫ _ in ball (0 : ℂ) 1, (1 : ℂ) = 0 := setIntegral_eq_zero_of_ae_eq_zero
      ((ae_restrict_iff' measurableSet_ball).mp (h1.coeFn_toLp.symm.trans hae0))
    rw [setIntegral_const, measureReal_def, Complex.volume_ball] at hint
    simp [Real.pi_ne_zero] at hint
  have hfix : diskBeurlingConjLpOp p hp2 hptop u1 = u1 := by
    rw [Lp.ext_iff]; refine (coeFn_diskBeurlingConjLpOp p hp2 hptop u1).trans ?_
    filter_upwards [ae_restrict_mem unitDisk.isOpen.measurableSet, h1.coeFn_toLp] with z hz hz1
    rw [diskBeurlingConjOp_congr_ae h1.coeFn_toLp z, diskBeurlingConjOp_one hz, hz1]
  exact le_of_mul_le_mul_right
    (by simpa only [one_mul, hfix] using (diskBeurlingConjLpOp p hp2 hptop).le_opNorm u1) hu1_pos

/-- For every `2 ≤ p < ∞`, `1 ≤ ‖calderonZygmundBeurlingOp p‖`. -/
theorem one_le_norm_calderonZygmundBeurlingOp_of_two_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : 1 < p)
    (hp2 : 2 ≤ p) (hptop : p ≠ ⊤) : 1 ≤ ‖calderonZygmundBeurlingOp p hp hptop‖ :=
  (one_le_norm_diskBeurlingConjLpOp p hp2 hptop).trans (norm_diskBeurlingConjLpOp_le p hp2 hptop)

/-- At `p = 2`, `‖diskBeurlingConjLpOp 2‖ = ‖calderonZygmundBeurlingOp 2‖`. -/
theorem norm_diskBeurlingConjLpOp_two :
    ‖diskBeurlingConjLpOp 2 le_rfl (by norm_num)‖ =
      ‖calderonZygmundBeurlingOp 2 (by norm_num) (by norm_num)‖ :=
  le_antisymm (norm_diskBeurlingConjLpOp_le 2 le_rfl (by norm_num))
    (norm_calderonZygmundBeurlingOp_two.trans_le
      (one_le_norm_diskBeurlingConjLpOp 2 le_rfl (by norm_num)))

/-- At `p = 2`, `‖diskBeurlingConjLpOp 2‖ = 1`. -/
theorem norm_diskBeurlingConjLpOp_two_eq_one :
    ‖diskBeurlingConjLpOp 2 le_rfl (by norm_num)‖ = 1 :=
  norm_diskBeurlingConjLpOp_two.trans norm_calderonZygmundBeurlingOp_two

/-! ### Part 4: Riesz–Thorin continuity `‖K‖_p → 1` (`p → 2⁺`) and exponent selection -/

private lemma exists_simpleFunc_linearMap_beurlingL2 :
    ∃ U : SimpleFunc ℂ ℂ →ₗ[ℂ] (ℂ →ₘ[volume] ℂ),
      ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume), U s = TauCeti.beurlingL2 ℂ (hs.toLp s) := by
  let S : Submodule ℂ (SimpleFunc ℂ ℂ) :=
    { carrier := {s | MemLp s 2 volume}, add_mem' := MemLp.add, zero_mem' := MemLp.zero,
      smul_mem' := fun c _ hs ↦ hs.const_smul c }
  let T₀ : S →ₗ[ℂ] (ℂ →ₘ[volume] ℂ) :=
    { toFun s := (TauCeti.beurlingL2 ℂ (s.2.toLp s) : ℂ →ₘ[volume] ℂ)
      map_add' a b := by
        have h : TauCeti.beurlingL2 ℂ ((a + b).2.toLp (↑(a + b) : SimpleFunc ℂ ℂ)) =
            TauCeti.beurlingL2 ℂ (a.2.toLp a) + TauCeti.beurlingL2 ℂ (b.2.toLp b) := by
          rw [← map_add, ← MemLp.toLp_add]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg Subtype.val h
      map_smul' c a := by
        have h : TauCeti.beurlingL2 ℂ ((c • a).2.toLp (↑(c • a) : SimpleFunc ℂ ℂ)) =
            c • TauCeti.beurlingL2 ℂ (a.2.toLp a) := by
          rw [← map_smul, ← MemLp.toLp_const_smul]
          exact congrArg (TauCeti.beurlingL2 ℂ) (MemLp.toLp_congr _ _ (by simp))
        exact congrArg Subtype.val h }
  obtain ⟨U, hU⟩ := LinearMap.exists_extend T₀
  exact ⟨U, fun s hs ↦ LinearMap.congr_fun hU ⟨s, hs⟩⟩

private lemma norm_beurlingLp_congr {p q : ℝ≥0∞} [instp : Fact (1 ≤ p)] [instq : Fact (1 ≤ q)]
    (h : p = q) (hp1 : 1 < p) (hptop : p ≠ ⊤) (hq1 : 1 < q) (hqtop : q ≠ ⊤) :
    ‖TauCeti.beurlingLp (F := ℂ) p hp1 hptop‖ = ‖TauCeti.beurlingLp (F := ℂ) q hq1 hqtop‖ := by
  subst h; obtain rfl : instp = instq := Subsingleton.elim _ _; rfl

private lemma norm_calderonZygmundBeurlingOp_le_rpow {C₄ : ℝ≥0} (hC₄_ge : 1 ≤ C₄)
    (hC₄ : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ C₄ * eLpNorm u 4 volume)
    {p : ℝ} (hp2 : 2 < p) (hp4 : p < 4) [Fact (1 ≤ ENNReal.ofReal p)]
    (hp1 : 1 < ENNReal.ofReal p) (hptop : ENNReal.ofReal p ≠ ⊤) :
    ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hptop‖ ≤ (C₄ : ℝ) ^ (2 - 4 / p) := by
  let p₀ : ℝ≥0 := ⟨p, by linarith⟩
  have hp_eq : ENNReal.ofReal p = (p₀ : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal (by linarith)
  have hp1_le : (1 : ℝ≥0∞) ≤ (p₀ : ℝ≥0∞) := hp_eq ▸ (Fact.out : 1 ≤ ENNReal.ofReal p)
  have : Fact (1 ≤ (p₀ : ℝ≥0∞)) := ⟨hp1_le⟩; have hp1' : (1 : ℝ≥0∞) < (p₀ : ℝ≥0∞) := hp_eq ▸ hp1
  have hp_pos : 0 < p := by linarith
  set θ : ℝ := 2 - 4 / p
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith [(div_lt_iff₀ hp_pos).2 (by linarith : (4 : ℝ) < 2 * p)],
      by linarith [(lt_div_iff₀ hp_pos).2 (by linarith : 1 * p < 4)]⟩
  have hp_inv : ((p₀ : ℝ≥0∞))⁻¹ =
      ENNReal.ofReal (1 - θ) * (2 : ℝ≥0∞)⁻¹ + ENNReal.ofReal θ * (4 : ℝ≥0∞)⁻¹ := by
    have h1 : p⁻¹ = (1 - θ) * (2 : ℝ)⁻¹ + θ * (4 : ℝ)⁻¹ := by dsimp only [θ]; field_simp; ring
    rw [← hp_eq, ← ENNReal.ofReal_inv_of_pos hp_pos,
      show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2 : ℝ)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
      show (4 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (4 : ℝ)⁻¹ by
        rw [ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by linarith [hθ.2]), ← ENNReal.ofReal_mul hθ.1.le,
      ← ENNReal.ofReal_add (by nlinarith [hθ.2]) (by nlinarith [hθ.1]), h1]
  have hM₀_le : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 2 volume ≤ (1 : ℝ≥0) * eLpNorm u 2 volume := fun u ↦
    ContinuousLinearMap.eLpNorm_apply_le_of_norm_le (TauCeti.beurlingL2 ℂ)
      (by simpa using TauCeti.norm_beurlingL2_le (F := ℂ) :
        ‖TauCeti.beurlingL2 ℂ‖ ≤ ((1 : ℝ≥0) : ℝ)) u
  have hC₄_ne : C₄ ≠ 0 := (zero_lt_one.trans_le hC₄_ge).ne'
  obtain ⟨U, hU⟩ := exists_simpleFunc_linearMap_beurlingL2
  have hsimple : ∀ (s : SimpleFunc ℂ ℂ) (hs : MemLp s 2 volume),
      eLpNorm (TauCeti.beurlingL2 ℂ (hs.toLp s)) (p₀ : ℝ≥0∞) volume ≤
        ↑(C₄ ^ θ) * eLpNorm s (p₀ : ℝ≥0∞) volume := fun s hs ↦ by
    simpa [hU s hs] using TauCeti.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_of_ne_top (T := U)
      (μ := volume) (ν := volume) (p₀ := 2) (p₁ := 4) (q₀ := 2) (q₁ := 4) (p := (p₀ : ℝ≥0∞))
      (q := (p₀ : ℝ≥0∞)) (by norm_num) (by norm_num) hθ hp_inv hp_inv ENNReal.coe_ne_top
      (M₀ := 1) (M₁ := C₄)
      (fun g ↦ by
        by_cases hg : MemLp g 2 volume
        · rw [hU g hg]
          exact (hM₀_le (hg.toLp g)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp two_ne_zero ENNReal.ofNat_ne_top hg,
            ENNReal.coe_one, one_mul]; exact le_top)
      (fun g ↦ by
        by_cases hg : MemLp g 2 volume
        · rw [hU g hg]; exact (hC₄ (hg.toLp g)).trans_eq (by rw [eLpNorm_congr_ae hg.coeFn_toLp])
        · rw [SimpleFunc.eLpNorm_eq_top_of_not_memLp (by norm_num) (by norm_num) hg,
            ENNReal.mul_top (by exact_mod_cast hC₄_ne)]; exact le_top) s
  have hC_pos : (0 : ℝ≥0) < C₄ ^ θ := NNReal.rpow_pos (zero_lt_one.trans_le hC₄_ge)
  have hbound : ‖TauCeti.beurlingLp (F := ℂ) (p₀ : ℝ≥0∞) hp1' ENNReal.coe_ne_top‖ ≤
      ((C₄ ^ θ : ℝ≥0) : ℝ) :=
    TauCeti.norm_beurlingLp_le (F := ℂ) hp1' ENNReal.coe_ne_top (C := C₄ ^ θ) fun u ↦ by
      by_cases hup : MemLp u (p₀ : ℝ≥0∞) volume
      · exact ContinuousLinearMap.eLpNorm_apply_le_of_forall_simpleFunc (E := ℂ) (F := ℂ)
          ENNReal.ofNat_ne_top (TauCeti.beurlingL2 ℂ) hp1_le ENNReal.coe_ne_top (C := ↑(C₄ ^ θ))
          hsimple u hup
      · rw [show eLpNorm u (p₀ : ℝ≥0∞) volume = ⊤ from not_ne_iff.mp fun hne ↦
          hup (lt_top_iff_ne_top.mpr hne), ENNReal.mul_top (ENNReal.coe_ne_zero.2 hC_pos.ne')]
        exact le_top
  rw [calderonZygmundBeurlingOp_def, norm_neg,
    norm_beurlingLp_congr hp_eq hp1 hptop hp1' ENNReal.coe_ne_top]
  exact hbound.trans_eq (NNReal.coe_rpow C₄ θ)

private lemma integral_mul_beurlingL2_schwartz (u v : SchwartzMap ℂ ℂ) :
    ∫ z : ℂ, u z * TauCeti.beurlingL2 ℂ (v.toLp 2 volume) z =
      ∫ ξ : ℂ, TauCeti.beurlingSymbol ξ *
        (FourierTransform.fourier (u : ℂ → ℂ) (-ξ) * FourierTransform.fourier (v : ℂ → ℂ) ξ) := by
  let u' : SchwartzMap ℂ ℂ :=
    SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.conjCLE.toContinuousLinearMap u
  have hu' : ∀ z : ℂ, (u' : ℂ → ℂ) z = starRingEnd ℂ (u z) := fun z ↦ by
    simp [u', SchwartzMap.postcompCLM_apply]
  have hinner_lhs :
      inner ℂ (u'.toLp 2 (volume : Measure ℂ)) (TauCeti.beurlingL2 ℂ (v.toLp 2 volume)) =
        ∫ z : ℂ, u z * TauCeti.beurlingL2 ℂ (v.toLp 2 volume) z := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [u'.coeFn_toLp (p := 2) (μ := volume)] with z hz
    rw [hz, hu' z, RCLike.inner_apply', starRingEnd_self_apply]
  have hinner_rhs :
      inner ℂ (u'.toLp 2 (volume : Measure ℂ)) (TauCeti.beurlingL2 ℂ (v.toLp 2 volume)) =
        ∫ ξ : ℂ, TauCeti.beurlingSymbol ξ *
          (FourierTransform.fourier (u : ℂ → ℂ) (-ξ) *
            FourierTransform.fourier (v : ℂ → ℂ) ξ) := by
    rw [TauCeti.beurlingL2_def, MeasureTheory.Lp.inner_fourierMultiplierCLM_apply]
    refine integral_congr_ae ?_
    have hfu' :
        (FourierTransform.fourier (u'.toLp 2 (volume : Measure ℂ)) : Lp ℂ 2 volume) =ᵐ[volume]
          (FourierTransform.fourier u' : ℂ → ℂ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (FourierTransform.fourier u').coeFn_toLp (p := 2) (μ := volume)
    have hfv :
        (FourierTransform.fourier (v.toLp 2 (volume : Measure ℂ)) : Lp ℂ 2 volume) =ᵐ[volume]
          (FourierTransform.fourier v : ℂ → ℂ) := by
      rw [SchwartzMap.toLp_fourier_eq]
      exact (FourierTransform.fourier v).coeFn_toLp (p := 2) (μ := volume)
    filter_upwards [TauCeti.coeFn_beurlingSymbolLinf, hfu', hfv] with ξ hsym h1 h2
    rw [hsym, h1, h2, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    have hfu'_eq : FourierTransform.fourier (u' : ℂ → ℂ) ξ =
        starRingEnd ℂ (FourierTransform.fourier (u : ℂ → ℂ) (-ξ)) := by
      rw [show (u' : ℂ → ℂ) = fun z ↦ starRingEnd ℂ (u z) from funext hu',
        Real.fourier_eq, Real.fourier_eq, ← integral_conj]
      congr 1; ext z
      simp only [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, map_mul, inner_neg_right]
      rw [← Complex.exp_conj]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [hfu'_eq, RCLike.inner_apply', starRingEnd_self_apply]
  exact hinner_lhs.symm.trans hinner_rhs

private lemma integral_beurlingL2_mul_schwartz (u v : SchwartzMap ℂ ℂ) :
    ∫ z : ℂ, TauCeti.beurlingL2 ℂ (u.toLp 2 volume) z * v z =
      ∫ z : ℂ, u z * TauCeti.beurlingL2 ℂ (v.toLp 2 volume) z := by
  have h1 : ∫ z : ℂ, TauCeti.beurlingL2 ℂ (u.toLp 2 volume) z * v z =
      ∫ ξ : ℂ, TauCeti.beurlingSymbol ξ *
        (FourierTransform.fourier (v : ℂ → ℂ) (-ξ) * FourierTransform.fourier (u : ℂ → ℂ) ξ) := by
    simp_rw [mul_comm (TauCeti.beurlingL2 ℂ (u.toLp 2 volume) _) (v _)]
    exact integral_mul_beurlingL2_schwartz v u
  rw [h1, integral_mul_beurlingL2_schwartz u v]
  refine (MeasureTheory.integral_neg_eq_self (μ := volume) (fun ξ : ℂ ↦
    TauCeti.beurlingSymbol ξ *
      (FourierTransform.fourier (v : ℂ → ℂ) (-ξ) *
        FourierTransform.fourier (u : ℂ → ℂ) ξ))).symm.trans ?_
  congr 1; ext ξ
  have hsym_neg : TauCeti.beurlingSymbol (-ξ) = TauCeti.beurlingSymbol ξ := by
    rw [show (-ξ : ℂ) = ((-1 : ℝ) : ℂ) * ξ by simp]
    exact TauCeti.beurlingSymbol_real_mul (by norm_num) ξ
  rw [hsym_neg, neg_neg, mul_comm (FourierTransform.fourier (v : ℂ → ℂ) ξ)]

private lemma integral_calderonZygmundBeurlingOp_mul_schwartz {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] (hp1 : 1 < p) (hptop : p ≠ ⊤) (hq1 : 1 < q) (hqtop : q ≠ ⊤)
    (u v : SchwartzMap ℂ ℂ) :
    ∫ z : ℂ, calderonZygmundBeurlingOp p hp1 hptop (u.toLp p volume) z * (v.toLp q volume) z =
      ∫ z : ℂ, (u.toLp p volume) z * calderonZygmundBeurlingOp q hq1 hqtop (v.toLp q volume) z := by
  have hKu : (calderonZygmundBeurlingOp p hp1 hptop (u.toLp p volume) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ -TauCeti.beurlingL2 ℂ (u.toLp 2 volume) z := by
    rw [calderonZygmundBeurlingOp_def, neg_apply]
    filter_upwards [Lp.coeFn_neg (TauCeti.beurlingLp (F := ℂ) p hp1 hptop (u.toLp p volume)),
      TauCeti.beurlingLp_toLp hp1 hptop u] with z h1 h2
    rw [h1, Pi.neg_apply, h2]
  have hKv : (calderonZygmundBeurlingOp q hq1 hqtop (v.toLp q volume) : ℂ → ℂ) =ᵐ[volume]
      fun z ↦ -TauCeti.beurlingL2 ℂ (v.toLp 2 volume) z := by
    rw [calderonZygmundBeurlingOp_def, neg_apply]
    filter_upwards [Lp.coeFn_neg (TauCeti.beurlingLp (F := ℂ) q hq1 hqtop (v.toLp q volume)),
      TauCeti.beurlingLp_toLp hq1 hqtop v] with z h1 h2
    rw [h1, Pi.neg_apply, h2]
  have hlhs :
      ∫ z : ℂ, calderonZygmundBeurlingOp p hp1 hptop (u.toLp p volume) z * (v.toLp q volume) z =
        -(∫ z : ℂ, TauCeti.beurlingL2 ℂ (u.toLp 2 volume) z * v z) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [hKu, v.coeFn_toLp (p := q) (μ := volume)] with z h1 h2
    rw [h1, h2]; ring
  have hrhs :
      ∫ z : ℂ, (u.toLp p volume) z * calderonZygmundBeurlingOp q hq1 hqtop (v.toLp q volume) z =
        -(∫ z : ℂ, u z * TauCeti.beurlingL2 ℂ (v.toLp 2 volume) z) := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [u.coeFn_toLp (p := p) (μ := volume), hKv] with z h1 h2
    rw [h1, h2]; ring
  rw [hlhs, hrhs, integral_beurlingL2_mul_schwartz]

private lemma continuous_integral_Lp_mul_right {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (f : Lp ℂ p (volume : Measure ℂ)) :
    Continuous (fun g : Lp ℂ q (volume : Measure ℂ) ↦ ∫ z : ℂ, f z * g z) := by
  rw [Metric.continuous_iff]
  intro g₀ ε hε
  refine ⟨ε / (‖f‖ + 1), div_pos hε (by positivity), fun g hg ↦ ?_⟩
  rw [dist_eq_norm] at hg ⊢
  have hfg : Integrable (fun z : ℂ ↦ f z * g z) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp g)
  have hfg₀ : Integrable (fun z : ℂ ↦ f z * g₀ z) volume :=
    (Lp.memLp f).integrable_mul (Lp.memLp g₀)
  have hdiff : (∫ z : ℂ, f z * g z) - (∫ z : ℂ, f z * g₀ z) =
      ∫ z : ℂ, f z * ((g - g₀ : Lp ℂ q (volume : Measure ℂ)) z) := by
    rw [← integral_sub hfg hfg₀]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub g g₀] with z hz
    rw [hz, Pi.sub_apply, mul_sub]
  rw [hdiff]
  have hen : ‖∫ z : ℂ, f z * ((g - g₀ : Lp ℂ q (volume : Measure ℂ)) z)‖ₑ ≤
      eLpNorm (f : ℂ → ℂ) p volume *
        eLpNorm ((g - g₀ : Lp ℂ q (volume : Measure ℂ)) : ℂ → ℂ) q volume :=
    TauCeti.enorm_integral_mul_le
  have hnorm : ‖∫ z : ℂ, f z * ((g - g₀ : Lp ℂ q (volume : Measure ℂ)) z)‖ ≤
      ‖f‖ * ‖g - g₀‖ := by
    have hfin : eLpNorm (f : ℂ → ℂ) p volume *
        eLpNorm ((g - g₀ : Lp ℂ q (volume : Measure ℂ)) : ℂ → ℂ) q volume ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_ne_top f) (Lp.eLpNorm_ne_top (g - g₀))
    have htoReal := ENNReal.toReal_mono hfin hen
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), ENNReal.toReal_mul,
      ← Lp.norm_def, ← Lp.norm_def] at htoReal
    exact htoReal
  calc ‖∫ z : ℂ, f z * ((g - g₀ : Lp ℂ q (volume : Measure ℂ)) z)‖
      ≤ ‖f‖ * ‖g - g₀‖ := hnorm
    _ ≤ (‖f‖ + 1) * ‖g - g₀‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (‖f‖ + 1) * (ε / (‖f‖ + 1)) :=
        mul_lt_mul_of_pos_left hg (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

private lemma continuous_integral_Lp_mul_left {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (g : Lp ℂ q (volume : Measure ℂ)) :
    Continuous (fun f : Lp ℂ p (volume : Measure ℂ) ↦ ∫ z : ℂ, f z * g z) := by
  have _ : q.HolderConjugate p := hpq.symm
  simpa only [mul_comm] using continuous_integral_Lp_mul_right g

private lemma integral_calderonZygmundBeurlingOp_mul_eq {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (hq1 : 1 < q) (hqtop : q ≠ ⊤)
    (f : Lp ℂ p (volume : Measure ℂ)) (g : Lp ℂ q (volume : Measure ℂ)) :
    ∫ z : ℂ, calderonZygmundBeurlingOp p hp1 hptop f z * g z =
      ∫ z : ℂ, f z * calderonZygmundBeurlingOp q hq1 hqtop g z := by
  have h_schwartz_g : ∀ (u : SchwartzMap ℂ ℂ) (g' : Lp ℂ q (volume : Measure ℂ)),
      ∫ z : ℂ, calderonZygmundBeurlingOp p hp1 hptop (u.toLp p volume) z * g' z =
        ∫ z : ℂ, (u.toLp p volume) z * calderonZygmundBeurlingOp q hq1 hqtop g' z := by
    intro u
    have heq := (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume) hqtop).equalizer
      (continuous_integral_Lp_mul_right (calderonZygmundBeurlingOp p hp1 hptop (u.toLp p volume)))
      ((continuous_integral_Lp_mul_right (u.toLp p volume)).comp
        (calderonZygmundBeurlingOp q hq1 hqtop).continuous)
      (funext fun v ↦ by
        simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
        exact integral_calderonZygmundBeurlingOp_mul_schwartz hp1 hptop hq1 hqtop u v)
    exact congrFun heq
  have heq := (SchwartzMap.denseRange_toLpCLM (E := ℂ) (F := ℂ) (μ := volume) hptop).equalizer
    ((continuous_integral_Lp_mul_left g).comp
      (calderonZygmundBeurlingOp p hp1 hptop).continuous)
    (continuous_integral_Lp_mul_left (calderonZygmundBeurlingOp q hq1 hqtop g))
    (funext fun u ↦ by
      simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
      exact h_schwartz_g u g)
  exact congrFun heq f

private lemma norm_calderonZygmundBeurlingOp_le_symm {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [p.HolderConjugate q]
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (hq1 : 1 < q) (hqtop : q ≠ ⊤) :
    ‖calderonZygmundBeurlingOp p hp1 hptop‖ ≤ ‖calderonZygmundBeurlingOp q hq1 hqtop‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
  set Kf := calderonZygmundBeurlingOp p hp1 hptop f
  set C := ‖calderonZygmundBeurlingOp q hq1 hqtop‖ * ‖f‖
  have hC_nonneg : 0 ≤ C := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have heLp : eLpNorm (Kf : ℂ → ℂ) p volume ≤ ENNReal.ofReal C := by
    refine (Lp.memLp Kf).eLpNorm_le_of_forall_enorm_integral_mul_le_of_ne_top (q := p) (q' := q)
      hptop fun g hg ↦ ?_
    let gLp : Lp ℂ q (volume : Measure ℂ) := hg.toLp g
    have h_eq : ∫ z : ℂ, Kf z * g z = ∫ z : ℂ, Kf z * gLp z := by
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with z hz
      rw [hz]
    rw [h_eq, integral_calderonZygmundBeurlingOp_mul_eq hp1 hptop hq1 hqtop f gLp]
    calc ‖∫ z : ℂ, f z * calderonZygmundBeurlingOp q hq1 hqtop gLp z‖ₑ
        ≤ eLpNorm (f : ℂ → ℂ) p volume *
            eLpNorm (calderonZygmundBeurlingOp q hq1 hqtop gLp : ℂ → ℂ) q volume :=
          TauCeti.enorm_integral_mul_le
      _ ≤ ENNReal.ofReal ‖f‖ *
            ENNReal.ofReal (‖calderonZygmundBeurlingOp q hq1 hqtop‖ * ‖gLp‖) := by
          have hf_eq : eLpNorm (f : ℂ → ℂ) p volume = ENNReal.ofReal ‖f‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
          have hKg_eq : eLpNorm (calderonZygmundBeurlingOp q hq1 hqtop gLp : ℂ → ℂ) q volume =
              ENNReal.ofReal ‖calderonZygmundBeurlingOp q hq1 hqtop gLp‖ := by
            rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
          rw [hf_eq, hKg_eq]
          gcongr
          exact ContinuousLinearMap.le_opNorm _ _
      _ = ENNReal.ofReal C * eLpNorm g q volume := by
          have hgLp_eq : ENNReal.ofReal ‖gLp‖ = eLpNorm g q volume := by
            rw [Lp.norm_def, eLpNorm_congr_ae hg.coeFn_toLp,
              ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
          rw [ENNReal.ofReal_mul (norm_nonneg _), hgLp_eq, ← mul_assoc,
            ← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖f‖]
  rw [Lp.norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq
    (ENNReal.toReal_ofReal hC_nonneg)

/-- For Hölder conjugate exponents `1 < p, q < ∞`, `‖calderonZygmundBeurlingOp p‖ =
‖calderonZygmundBeurlingOp q‖`. -/
theorem norm_calderonZygmundBeurlingOp_conjExponent {p q : ℝ≥0∞}
    [Fact (1 ≤ p)] [Fact (1 ≤ q)] [hpq : p.HolderConjugate q]
    (hp1 : 1 < p) (hptop : p ≠ ⊤) (hq1 : 1 < q) (hqtop : q ≠ ⊤) :
    ‖calderonZygmundBeurlingOp p hp1 hptop‖ = ‖calderonZygmundBeurlingOp q hq1 hqtop‖ :=
  have _ : q.HolderConjugate p := hpq.symm
  le_antisymm (norm_calderonZygmundBeurlingOp_le_symm hp1 hptop hq1 hqtop)
    (norm_calderonZygmundBeurlingOp_le_symm hq1 hqtop hp1 hptop)

/-- Right-hand Riesz–Thorin norm continuity: as `p → 2⁺`, the operator norm of
`calderonZygmundBeurlingOp (ENNReal.ofReal p)` tends to `1`. -/
theorem tendsto_norm_calderonZygmundBeurlingOp_nhdsGT_two :
    Tendsto (fun p : Set.Ioi (1 : ℝ) ↦
      ‖@calderonZygmundBeurlingOp (ENNReal.ofReal (p : ℝ)) ⟨ENNReal.one_le_ofReal.mpr p.2.le⟩
        (ENNReal.one_lt_ofReal.mpr p.2) ENNReal.ofReal_ne_top‖)
      (comap Subtype.val (𝓝[>] (2 : ℝ))) (𝓝 1) := by
  obtain ⟨C₄, hC₄⟩ :=
    TauCeti.exists_eLpNorm_beurlingL2_le (F := ℂ) (p := 4) (by norm_num) (by norm_num)
  set M : ℝ≥0 := max C₄ 1; have hM_ge : 1 ≤ M := le_max_right C₄ 1
  have hM : ∀ u : Lp ℂ 2 (volume : Measure ℂ),
      eLpNorm (TauCeti.beurlingL2 ℂ u) 4 volume ≤ M * eLpNorm u 4 volume := fun u ↦
    (hC₄ u).trans (by gcongr; exact le_max_left C₄ 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hM_ge)
  have hupper_lim : Tendsto (fun p : Ioi (1 : ℝ) ↦ (M : ℝ) ^ (2 - 4 / (p : ℝ)))
      (comap Subtype.val (𝓝[>] (2 : ℝ))) (𝓝 1) := by
    have ht0 : Tendsto (fun t : ℝ ↦ 2 - 4 / t) (𝓝[>] 2) (𝓝 0) := by
      simpa [show (2 : ℝ) - 4 / 2 = 0 by norm_num] using tendsto_nhdsWithin_of_tendsto_nhds
        ((tendsto_const_nhds (x := (2 : ℝ))).sub
          ((tendsto_const_nhds (x := (4 : ℝ))).div tendsto_id two_ne_zero))
    have hrpow : Tendsto (fun t : ℝ ↦ (M : ℝ) ^ (2 - 4 / t)) (𝓝[>] 2) (𝓝 1) := by
      rw [← Real.rpow_zero (M : ℝ)]
      exact ((Real.continuousAt_const_rpow hM_pos.ne').tendsto.comp ht0).congr fun _ ↦ rfl
    exact hrpow.comp tendsto_comap
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · refine Filter.mem_comap.mpr ⟨Ioo 2 4, Ioo_mem_nhdsGT (by norm_num), fun p ⟨hp2, _⟩ ↦ ?_⟩
    let _ : Fact (1 ≤ ENNReal.ofReal (p : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr p.2.le⟩
    exact one_le_norm_calderonZygmundBeurlingOp_of_two_le _ (ENNReal.one_lt_ofReal.mpr p.2)
      (by rw [← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal hp2.le)
      ENNReal.ofReal_ne_top
  · refine Filter.mem_comap.mpr ⟨Ioo 2 4, Ioo_mem_nhdsGT (by norm_num), fun p ⟨hp2, hp4⟩ ↦ ?_⟩
    let _ : Fact (1 ≤ ENNReal.ofReal (p : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr p.2.le⟩
    exact norm_calderonZygmundBeurlingOp_le_rpow hM_ge hM hp2 hp4 _ _

/-- Full two-sided Riesz–Thorin norm continuity (`main.tex` line 308): as `p → 2` in
`Ioi (1 : ℝ)`, `‖calderonZygmundBeurlingOp (ENNReal.ofReal p)‖ → 1`. -/
theorem tendsto_norm_calderonZygmundBeurlingOp_nhds_two :
    Tendsto (fun p : Set.Ioi (1 : ℝ) ↦
      ‖@calderonZygmundBeurlingOp (ENNReal.ofReal (p : ℝ)) ⟨ENNReal.one_le_ofReal.mpr p.2.le⟩
        (ENNReal.one_lt_ofReal.mpr p.2) ENNReal.ofReal_ne_top‖)
      (comap Subtype.val (𝓝 (2 : ℝ))) (𝓝 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp
    ((Metric.tendsto_nhds.mp tendsto_norm_calderonZygmundBeurlingOp_nhdsGT_two) ε hε)
  obtain ⟨u, hu_gt, hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU_nhds
  set δ₁ : ℝ := u - 2
  have hδ₁_pos : 0 < δ₁ := sub_pos.mpr hu_gt
  let φ : ℝ → ℝ := fun t ↦ t / (t - 1)
  have hφ_cont : ContinuousAt φ 2 :=
    continuousAt_id.div (continuousAt_id.sub continuousAt_const) (by norm_num)
  have hφ_two : φ 2 = 2 := by norm_num [φ]
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hφ_cont δ₁ hδ₁_pos
  refine Filter.mem_comap.mpr ⟨Metric.ball (2 : ℝ) (min δ₁ (min δ₂ (1 / 2))),
    Metric.ball_mem_nhds 2 (lt_min hδ₁_pos (lt_min hδ₂_pos (by norm_num))), fun p hp ↦ ?_⟩
  change dist (p : ℝ) 2 < min δ₁ (min δ₂ (1 / 2)) at hp
  rw [Real.dist_eq] at hp
  have hp_lt_δ₁ : |(p : ℝ) - 2| < δ₁ := lt_of_lt_of_le hp (min_le_left _ _)
  have hp_lt_δ₂ : |(p : ℝ) - 2| < δ₂ :=
    lt_of_lt_of_le hp ((min_le_right _ _).trans (min_le_left _ _))
  dsimp only [Set.mem_ofPred_eq]
  rcases lt_trichotomy (p : ℝ) 2 with hp_lt | hp_eq | hp_gt
  · have hp_sub_pos : 0 < (p : ℝ) - 1 := sub_pos.mpr p.2
    have hq_gt_two : 2 < φ (p : ℝ) := by
      rw [lt_div_iff₀ hp_sub_pos]; linarith
    have hq_one : 1 < φ (p : ℝ) := by linarith
    have hφ_dist : |φ (p : ℝ) - 2| < δ₁ := by
      simpa only [Real.dist_eq, hφ_two] using hδ₂ hp_lt_δ₂
    have hq_lt_u : φ (p : ℝ) < u := by
      dsimp only [δ₁] at hφ_dist
      linarith [(abs_lt.mp hφ_dist).2]
    have hqU : φ (p : ℝ) ∈ U := hu ⟨hq_gt_two, hq_lt_u⟩
    have hq_norm := hU_sub (a := (⟨φ (p : ℝ), hq_one⟩ : Set.Ioi (1 : ℝ))) hqU
    dsimp only [Set.mem_ofPred_eq] at hq_norm
    have hp_real_hc : Real.HolderConjugate (p : ℝ) (φ (p : ℝ)) := by
      refine ⟨?_, by linarith, by linarith⟩
      dsimp only [φ]
      field_simp [hp_sub_pos.ne', (show (p : ℝ) ≠ 0 by linarith)]
      ring
    have hp_enn_hc :
        ENNReal.HolderConjugate (ENNReal.ofReal (p : ℝ)) (ENNReal.ofReal (φ (p : ℝ))) := by
      refine ENNReal.HolderConjugate.of_toReal ?_
      rwa [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)]
    have _ : Fact (1 ≤ ENNReal.ofReal (p : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr p.2.le⟩
    have _ : Fact (1 ≤ ENNReal.ofReal (φ (p : ℝ))) := ⟨ENNReal.one_le_ofReal.mpr hq_one.le⟩
    have _ : ENNReal.HolderConjugate (ENNReal.ofReal (p : ℝ)) (ENNReal.ofReal (φ (p : ℝ))) :=
      hp_enn_hc
    have hcongr := norm_calderonZygmundBeurlingOp_conjExponent
      (ENNReal.one_lt_ofReal.mpr p.2) ENNReal.ofReal_ne_top
      (ENNReal.one_lt_ofReal.mpr hq_one) ENNReal.ofReal_ne_top
    simpa only [hcongr] using hq_norm
  · have hp2 : ENNReal.ofReal (p : ℝ) = 2 := by rw [hp_eq]; norm_num
    let _ : Fact (1 ≤ ENNReal.ofReal (p : ℝ)) := ⟨ENNReal.one_le_ofReal.mpr p.2.le⟩
    have hcongr : ‖@calderonZygmundBeurlingOp (ENNReal.ofReal (p : ℝ))
        ⟨ENNReal.one_le_ofReal.mpr p.2.le⟩ (ENNReal.one_lt_ofReal.mpr p.2)
        ENNReal.ofReal_ne_top‖ =
        ‖calderonZygmundBeurlingOp 2 (by norm_num) (by norm_num)‖ := by
      rw [calderonZygmundBeurlingOp_def, calderonZygmundBeurlingOp_def, norm_neg, norm_neg,
        norm_beurlingLp_congr hp2 _ _ (by norm_num) (by norm_num)]
    rw [hcongr, norm_calderonZygmundBeurlingOp_two, dist_self]
    exact hε
  · have hp_lt_u : (p : ℝ) < u := by
      dsimp only [δ₁] at hp_lt_δ₁
      linarith [(abs_lt.mp hp_lt_δ₁).2]
    have hpU : (p : ℝ) ∈ U := hu ⟨hp_gt, hp_lt_u⟩
    exact hU_sub hpU

/-- For every `1 / 2 < α < 1` and `τ < 1`, there exists `p : ℝ` with `2 < p < (1 - α)⁻¹` and
`τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p)‖ < 1`. -/
theorem exists_exponent_two_lt_and_beurling_mul_lt_one {α τ : ℝ}
    (hα_half : 1 / 2 < α) (hα1 : α < 1) (hτ1 : τ < 1) :
    ∃ p : ℝ, 2 < p ∧ p < (1 - α)⁻¹ ∧
      ∀ [Fact (1 ≤ ENNReal.ofReal p)] (hp1 : 1 < ENNReal.ofReal p)
        (hptop : ENNReal.ofReal p ≠ ⊤),
        τ * ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hptop‖ < 1 := by
  have h2_lt : (2 : ℝ) < (1 - α)⁻¹ := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_strictAnti₀ (sub_pos.mpr hα1) (by linarith)
  have hlim := (tendsto_const_nhds (x := τ)).mul tendsto_norm_calderonZygmundBeurlingOp_nhdsGT_two
  rw [mul_one] at hlim
  obtain ⟨U, hU_nhds, hU_sub⟩ := Filter.mem_comap.mp (hlim.eventually (Iio_mem_nhds hτ1))
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 2, (2 : ℝ) < t ∧ t < (1 - α)⁻¹ ∧ t ∈ U := Filter.Eventually.and
    self_mem_nhdsWithin (Filter.Eventually.and (nhdsWithin_le_nhds (Iio_mem_nhds h2_lt)) hU_nhds)
  obtain ⟨p, hp2, hpα, hpU⟩ := hev.exists; have hp1_r : 1 < p := by linarith
  refine ⟨p, hp2, hpα, fun hp1 hptop ↦ ?_⟩
  have hsub := hU_sub (a := (⟨p, hp1_r⟩ : Ioi (1 : ℝ))) hpU
  dsimp only [Set.mem_ofPred_eq] at hsub
  let instq : Fact (1 ≤ ENNReal.ofReal p) := ⟨ENNReal.one_le_ofReal.mpr hp1_r.le⟩
  have hcongr : ‖calderonZygmundBeurlingOp (ENNReal.ofReal p) hp1 hptop‖ =
      ‖@calderonZygmundBeurlingOp (ENNReal.ofReal p) instq
        (ENNReal.one_lt_ofReal.mpr hp1_r) ENNReal.ofReal_ne_top‖ := by
    rw [calderonZygmundBeurlingOp_def, norm_neg]
  rwa [hcongr]

end Papers.arxiv_2105_13063
end
end
