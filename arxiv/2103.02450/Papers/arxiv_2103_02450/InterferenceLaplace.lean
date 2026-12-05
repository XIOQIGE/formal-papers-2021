module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Zhang, Wenqiang Yi, Yuanwei Liu, Qiang
   Wang, "Multi-cell NOMA: Coherent Reconfigurable Intelligent Surfaces Model With Stochastic
   Geometry", arXiv:2103.02450 (v1), https://arxiv.org/abs/2103.02450. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_02450.PgflHypergeometric
public import Papers.arxiv_2103_02450.SystemModel
public import TauCeti.Probability.PointProcess.Poisson.Laplace

import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.RandomMeasure.LaplaceFunctional

/-!
# Multi-Cell Interference Laplace Transforms and Marked 2-D HPPP Shot Noise

This module formalizes Section IV-A (Lemmas 1 and 2), Appendix B, and the marked 2-D HPPP
$\alpha = 2$ shot-noise divergence of `arXiv:2103.02450v1` (*Multi-cell NOMA: Coherent
Reconfigurable Intelligent Surfaces Model With Stochastic Geometry*):

1. **Marked 2-D HPPP exterior power-law shot noise**:
   - Definition `exteriorPowerLawShotNoise` for interferers outside radius $r_0$ in a marked
     planar homogeneous Poisson point process.
   - General marked 2-D HPPP PGFL identity
     `IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise` (valid for all $\alpha$).
   - Specializations to unit-rate exponential Rayleigh fading marks (`ProbabilityTheory.expMeasure
     1`) and Gamma fading marks (`ProbabilityTheory.gammaMeasure a b⁻¹`): almost-sure finiteness
     and exact Bochner Laplace transforms in terms of `gaussHypergeometricPfaff` (valid globally
     for all $s \ge 0$ without unit-disk restrictions).
2. **Interference Laplace transforms (Lemmas 1 and 2)**:
   - Definitions `xi1`, `xi2`, `interferenceLaplaceI2`, `interferenceLaplaceI3`,
     `interferenceLaplaceTypical`, `xi3`, `xi3Paper`, and `interferenceLaplaceConnected` using
     `gaussHypergeometricPfaff`.
   - Global PGFL radial-integral evaluations (`interferenceLaplaceI2_eq_pgfl`,
     `interferenceLaplaceI3_eq_pgfl`, `interferenceLaplaceTypical_eq_pgfl`,
     `interferenceLaplaceConnected_eq_pgfl`) and genuine marked 2-D HPPP probabilistic derivations
     (`interferenceLaplaceI2_eq_hppp_laplace`, `interferenceLaplaceI3_eq_hppp_laplace`,
     `interferenceLaplaceTypical_eq_hppp_laplace`, `interferenceLaplaceConnected_eq_hppp_laplace`).
   - Counterexample `lemma2_literal_double_s_ne_pgfl` for the literal double-$s$ factor in Lemma 2.
3. **$\alpha = 2$ marked 2-D HPPP shot-noise divergence**:
   - Vanishing of the $\alpha = 2$ shot-noise Laplace transform
     (`exteriorShotNoise_laplace_alpha_two_eq_zero`) and almost-sure divergence to $\infty$
     (`ae_exteriorPowerLawShotNoise_alpha_two_eq_top`).

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2103_02450.exteriorPowerLawShotNoise`,
  `Papers.arxiv_2103_02450.measurable_exteriorPowerLawShotNoise`,
  `Papers.arxiv_2103_02450.IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise`,
  `Papers.arxiv_2103_02450.ae_exteriorPowerLawShotNoise_lt_top_expMeasure`,
  `Papers.arxiv_2103_02450.integral_exp_neg_exteriorPowerLawShotNoise_expMeasure`,
  `Papers.arxiv_2103_02450.ae_exteriorPowerLawShotNoise_lt_top_gammaMeasure`,
  `Papers.arxiv_2103_02450.integral_exp_neg_exteriorPowerLawShotNoise_gammaMeasure`.
* `Papers.arxiv_2103_02450.xi1`, `Papers.arxiv_2103_02450.xi2`,
  `Papers.arxiv_2103_02450.interferenceLaplaceI2`,
  `Papers.arxiv_2103_02450.interferenceLaplaceI3`,
  `Papers.arxiv_2103_02450.interferenceLaplaceTypical`,
  `Papers.arxiv_2103_02450.xi3`, `Papers.arxiv_2103_02450.xi3Paper`,
  `Papers.arxiv_2103_02450.interferenceLaplaceConnected`,
  `Papers.arxiv_2103_02450.interferenceLaplaceI2_eq_pgfl`,
  `Papers.arxiv_2103_02450.interferenceLaplaceI3_eq_pgfl`,
  `Papers.arxiv_2103_02450.interferenceLaplaceTypical_eq_pgfl`,
  `Papers.arxiv_2103_02450.interferenceLaplaceConnected_eq_pgfl`,
  `Papers.arxiv_2103_02450.interferenceLaplaceI2_eq_hppp_laplace`,
  `Papers.arxiv_2103_02450.interferenceLaplaceI3_eq_hppp_laplace`,
  `Papers.arxiv_2103_02450.interferenceLaplaceTypical_eq_hppp_laplace`,
  `Papers.arxiv_2103_02450.interferenceLaplaceConnected_eq_hppp_laplace`,
  `Papers.arxiv_2103_02450.lemma2_literal_double_s_ne_pgfl`.
* `Papers.arxiv_2103_02450.exteriorShotNoise_laplace_alpha_two_eq_zero`,
  `Papers.arxiv_2103_02450.ae_exteriorPowerLawShotNoise_alpha_two_eq_top`.

## Source correspondence

* `double.tex` (Section IV-A, lines 236–263; Appendix B,
  lines 395–409; Corollary 2, lines 291–297):
  - Lemma 1 (``, Eq. (20), lines 240–250) and Appendix B (Eqs. (B.1)–(B.3),
    lines 399–409): `xi1`, `xi2`, `interferenceLaplaceI2`, `interferenceLaplaceI3`,
    `interferenceLaplaceTypical`, `interferenceLaplaceI2_eq_pgfl`,
    `interferenceLaplaceI3_eq_pgfl`, `interferenceLaplaceTypical_eq_pgfl`,
    `interferenceLaplaceI2_eq_hppp_laplace`, `interferenceLaplaceI3_eq_hppp_laplace`,
    `interferenceLaplaceTypical_eq_hppp_laplace`.
  - Lemma 2 (``, Eq. (21), lines 255–263): `xi3`, `xi3Paper`,
    `interferenceLaplaceConnected`, `interferenceLaplaceConnected_eq_interferenceLaplaceI2`,
    `interferenceLaplaceConnected_eq_pgfl`, `interferenceLaplaceConnected_eq_hppp_laplace`,
    `lemma2_literal_double_s_ne_pgfl`.
  - Corollary 2 ($\alpha_t = 2$, Eq. (25), lines 291–297) HPPP shot-noise divergence:
    `exteriorShotNoise_laplace_alpha_two_eq_zero`,
    `ae_exteriorPowerLawShotNoise_alpha_two_eq_top`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2103_02450

/-! ### 1. Marked 2-D HPPP Exterior Power-Law Shot Noise -/

/-- Exterior power-law shot noise generated by points of a marked planar point process `M`
strictly outside the exclusion disk of radius `r₀`, with path-loss exponent `α`. -/
def exteriorPowerLawShotNoise {Ω : Type*} (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ))
    (r₀ α : ℝ) (ω : Ω) : ℝ≥0∞ :=
  ∫⁻ p, (if r₀ < ‖p.1‖ then ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α)) else 0) ∂(M ω)

theorem exteriorPowerLawShotNoise_def {Ω : Type*}
    (M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)) (r₀ α : ℝ) (ω : Ω) :
    exteriorPowerLawShotNoise M r₀ α ω =
      ∫⁻ p, (if r₀ < ‖p.1‖ then ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α)) else 0) ∂(M ω) := by
  rfl

private lemma measurable_exteriorShotNoiseKernel (r₀ α : ℝ) :
    Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      if r₀ < ‖p.1‖ then ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α)) else 0 := by
  refine Measurable.ite ?_ (by fun_prop) measurable_const
  exact measurableSet_lt measurable_const (continuous_norm.measurable.comp measurable_fst)

/-- Measurability of `exteriorPowerLawShotNoise M r₀ α` whenever `M` is a measurable random
measure. -/
theorem measurable_exteriorPowerLawShotNoise {Ω : Type*} [MeasurableSpace Ω]
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} (hM : Measurable M) (r₀ α : ℝ) :
    Measurable (exteriorPowerLawShotNoise M r₀ α) := by
  have hfun : exteriorPowerLawShotNoise M r₀ α = fun ω ↦
      ∫⁻ p, (if r₀ < ‖p.1‖ then ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α)) else 0) ∂(M ω) := by
    ext ω
    exact exteriorPowerLawShotNoise_def M r₀ α ω
  rw [hfun]
  exact (Measure.measurable_lintegral (measurable_exteriorShotNoiseKernel r₀ α)).comp hM

private lemma lintegral_comp_norm_euclideanTwo {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), g ‖x‖ ∂volume =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  let E := EuclideanSpace ℝ (Fin 2)
  have hdim : Module.finrank ℝ E - 1 = 1 := by
    rw [finrank_euclideanSpace_fin]
  have hmp : MeasurePreserving (homeomorphUnitSphereProd E)
      ((volume : Measure E).comap Subtype.val)
      ((volume : Measure E).toSphere.prod (Measure.volumeIoiPow 1)) := by
    simpa only [hdim] using
      Measure.measurePreserving_homeomorphUnitSphereProd (μ := (volume : Measure E))
  have hcomap : ∫⁻ x : E, g ‖x‖ ∂volume =
      ∫⁻ x : ({0}ᶜ : Set E), g ((homeomorphUnitSphereProd E x).2 : ℝ)
        ∂(volume.comap Subtype.val) := by
    conv_lhs =>
      rw [← restrict_compl_singleton (0 : E) (μ := (volume : Measure E)),
        ← lintegral_subtype_comap (measurableSet_singleton (0 : E)).compl]
    refine lintegral_congr fun x ↦ ?_
    simp [homeomorphUnitSphereProd_apply_snd_coe]
  have hprod : ∫⁻ x : ({0}ᶜ : Set E), g ((homeomorphUnitSphereProd E x).2 : ℝ)
        ∂(volume.comap Subtype.val) =
      (volume : Measure E).toSphere univ *
        ∫⁻ r : Ioi (0 : ℝ), g (r : ℝ) ∂(Measure.volumeIoiPow 1) := by
    have h1 := hmp.lintegral_comp_emb (homeomorphUnitSphereProd E).measurableEmbedding
      (fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g (p.2 : ℝ))
    rw [h1]
    have hg_prod : Measurable fun p : Metric.sphere (0 : E) 1 × Ioi (0 : ℝ) ↦ g (p.2 : ℝ) :=
      hg.comp (measurable_subtype_coe.comp measurable_snd)
    rw [lintegral_prod _ hg_prod.aemeasurable]
    dsimp only
    rw [lintegral_const, mul_comm]
  have hsphere : (volume : Measure E).toSphere univ = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
      EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
    simp
  have hrad : ∫⁻ r : Ioi (0 : ℝ), g (r : ℝ) ∂(Measure.volumeIoiPow 1) =
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
    have hm : Measurable fun r : Ioi (0 : ℝ) ↦ g (r : ℝ) := hg.comp measurable_subtype_coe
    rw [Measure.volumeIoiPow, lintegral_withDensity_eq_lintegral_mul _
      (measurable_subtype_coe.pow_const 1).ennreal_ofReal hm]
    simp only [Pi.mul_apply, pow_one]
    exact lintegral_subtype_comap measurableSet_Ioi fun r ↦ ENNReal.ofReal r * g r
  rw [hcomap, hprod, hsphere, hrad]

private lemma ennreal_expNeg_ofReal_eq {x : ℝ} (hx : 0 ≤ x) :
    (ENNReal.expNeg (ENNReal.ofReal x) : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x)) := by
  rw [ENNReal.ofReal_eq_coe_nnreal hx, ENNReal.expNeg_coe,
    ENNReal.ofReal_eq_coe_nnreal (Real.exp_pos _).le]
  congr 1
  ext
  exact Real.coe_toNNReal _ (Real.exp_pos _).le

/-- **General marked 2-D HPPP PGFL for exterior power-law shot noise**: for any marked planar
Poisson random measure `M` with intensity `(hpppIntensity lam_b).prod μ_h` (`0 ≤ lam_b`,
`IsProbabilityMeasure μ_h`), exclusion radius `0 ≤ r₀`, arbitrary path-loss exponent `α : ℝ`
(including `α = 2`), and Laplace parameter `0 ≤ s`,
$$\mathbb{E}\bigl[e^{-s I_{\mathrm{ext}}}\bigr] = \exp\!\left(-2\pi \lambda_b
  \int_{r_0}^\infty r \left(1 - \mathbb{E}_h\bigl[e^{-s h_+ r^{-\alpha}}\bigr]\right) dr\right)$$
in `ℝ≥0∞`. -/
theorem IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b r₀ α s : ℝ} {μ_h : Measure ℝ} [IsProbabilityMeasure μ_h]
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M ((hpppIntensity lam_b).prod μ_h))
    (hlam : 0 ≤ lam_b) (hr₀ : 0 ≤ r₀) (hs : 0 ≤ s) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal s * exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞) ∂P =
      (ENNReal.expNeg (ENNReal.ofReal (2 * Real.pi * lam_b) *
        ∫⁻ r in Ioi r₀, ENNReal.ofReal r *
          (1 - ∫⁻ h : ℝ,
            (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * r ^ (-α))) : ℝ≥0∞) ∂μ_h)) :
        ℝ≥0∞) := by
  let f : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal s * (if r₀ < ‖p.1‖ then ENNReal.ofReal (max p.2 0 * ‖p.1‖ ^ (-α)) else 0)
  have hf : Measurable f := measurable_const.mul (measurable_exteriorShotNoiseKernel r₀ α)
  have hfun : (fun ω ↦
      (ENNReal.expNeg (ENNReal.ofReal s * exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞)) =
      fun ω ↦ (ENNReal.expNeg (∫⁻ p, f p ∂(M ω)) : ℝ≥0∞) := by
    ext ω
    rw [exteriorPowerLawShotNoise_def,
      ← lintegral_const_mul _ (measurable_exteriorShotNoiseKernel r₀ α)]
  rw [hfun, ← MeasureTheory.Measure.laplaceFunctional_def, hM.laplaceFunctional_eq_expNeg hf]
  congr 2
  let rlam : ℝ≥0 := ⟨lam_b, hlam⟩
  have hlam_coe : ENNReal.ofReal lam_b = (rlam : ℝ≥0∞) := ENNReal.ofReal_eq_coe_nnreal hlam
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    rlam • (volume : Measure (EuclideanSpace ℝ (Fin 2)))
  have hν_eq : hpppIntensity lam_b = ν := by
    rw [hpppIntensity_def, hlam_coe]
    rfl
  rw [hν_eq]
  have hF : Measurable fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
      (1 : ℝ≥0∞) - (ENNReal.expNeg (f p) : ℝ≥0∞) := by
    refine (measurable_const : Measurable fun _ : EuclideanSpace ℝ (Fin 2) × ℝ ↦ (1 : ℝ≥0∞)).sub ?_
    exact measurable_coe_nnreal_ennreal.comp (ENNReal.measurable_expNeg.comp hf)
  rw [lintegral_prod _ hF.aemeasurable]
  let φ : ℝ → ℝ≥0∞ := fun r ↦
    if r₀ < r then
      1 - ∫⁻ h : ℝ, (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * r ^ (-α))) : ℝ≥0∞) ∂μ_h
    else 0
  have hφ_meas : Measurable φ := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
    refine (measurable_const : Measurable fun _ : ℝ ↦ (1 : ℝ≥0∞)).sub ?_
    have hjoint : Measurable fun p : ℝ × ℝ ↦
        (ENNReal.expNeg (ENNReal.ofReal (s * max p.2 0 * p.1 ^ (-α))) : ℝ≥0∞) := by
      fun_prop
    exact hjoint.lintegral_prod_right
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫⁻ h : ℝ, 1 - (ENNReal.expNeg (f (x, h)) : ℝ≥0∞) ∂μ_h) = φ ‖x‖ := by
    intro x
    dsimp only [f, φ]
    split_ifs with hx
    · have hg_meas : Measurable fun h : ℝ ↦
          (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * ‖x‖ ^ (-α))) : ℝ≥0∞) := by
        fun_prop
      have hmul_eq : ∀ h : ℝ,
          ENNReal.ofReal s * ENNReal.ofReal (max h 0 * ‖x‖ ^ (-α)) =
            ENNReal.ofReal (s * max h 0 * ‖x‖ ^ (-α)) := by
        intro h
        rw [← ENNReal.ofReal_mul hs]
        congr 1
        ring
      simp_rw [hmul_eq]
      have hle1 : ∀ h : ℝ,
          (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * ‖x‖ ^ (-α))) : ℝ≥0∞) ≤ 1 := fun h ↦ by
        have hnn : 0 ≤ s * max h 0 * ‖x‖ ^ (-α) := by
          have : 0 ≤ max h 0 := le_max_right h 0
          have : 0 ≤ ‖x‖ ^ (-α) := Real.rpow_nonneg (norm_nonneg x) (-α)
          positivity
        rw [ennreal_expNeg_ofReal_eq hnn, ENNReal.ofReal_le_one]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hnn)
      have hfin : (∫⁻ h : ℝ,
          (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * ‖x‖ ^ (-α))) : ℝ≥0∞) ∂μ_h) ≠ ⊤ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        calc ∫⁻ h : ℝ,
              (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * ‖x‖ ^ (-α))) : ℝ≥0∞) ∂μ_h
            ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ_h := lintegral_mono hle1
          _ = 1 := by simp
      rw [lintegral_sub hg_meas hfin (ae_of_all _ hle1)]
      simp
    · simp
  simp_rw [hinner]
  change ∫⁻ x : EuclideanSpace ℝ (Fin 2), φ ‖x‖ ∂(rlam • volume) = _
  rw [lintegral_smul_measure, lintegral_comp_norm_euclideanTwo hφ_meas,
    ENNReal.smul_def, smul_eq_mul, ← hlam_coe, ← mul_assoc,
    ← ENNReal.ofReal_mul hlam, show lam_b * (2 * Real.pi) = 2 * Real.pi * lam_b by ring]
  congr 1
  have hrestrict :
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * φ r =
        ∫⁻ r in Ioi r₀, ENNReal.ofReal r *
          (1 - ∫⁻ h : ℝ,
            (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * r ^ (-α))) : ℝ≥0∞) ∂μ_h) := by
    have hind : (fun r : ℝ ↦ ENNReal.ofReal r * φ r) =
        (Ioi r₀).indicator (fun r : ℝ ↦ ENNReal.ofReal r *
          (1 - ∫⁻ h : ℝ,
            (ENNReal.expNeg (ENNReal.ofReal (s * max h 0 * r ^ (-α))) : ℝ≥0∞) ∂μ_h)) := by
      ext r
      dsimp only [φ]
      by_cases hr : r ∈ Ioi r₀
      · rw [indicator_of_mem hr, ite_eq_left_iff.mpr fun h ↦ (h (mem_Ioi.mp hr)).elim]
      · rw [indicator_of_notMem hr, ite_eq_right_iff.mpr fun h ↦ (hr (mem_Ioi.mpr h)).elim,
          mul_zero]
    rw [hind, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi hr₀)]
  exact hrestrict

private lemma lintegral_expNeg_expMeasure_one {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ h : ℝ, (ENNReal.expNeg (ENNReal.ofReal (u * max h 0)) : ℝ≥0∞) ∂expMeasure 1 =
      ENNReal.ofReal (1 / (1 + u)) := by
  have hae : (fun h : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (u * max h 0)) : ℝ≥0∞)) =ᵐ[expMeasure 1]
      fun h : ℝ ↦ ENNReal.ofReal (Real.exp ((-u) * h)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with h hh
    rw [max_eq_left hh.le, ennreal_expNeg_ofReal_eq (mul_nonneg hu hh.le)]
    congr 2
    ring
  rw [lintegral_congr_ae hae]
  have hint : Integrable (fun h : ℝ ↦ Real.exp ((-u) * h)) (expMeasure 1) :=
    (TauCeti.Probability.integrable_exp_mul_expMeasure_iff one_pos).mpr (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hmgf := TauCeti.Probability.mgf_id_expMeasure one_pos (t := -u) (by linarith)
  rw [mgf] at hmgf
  simp only [id_eq] at hmgf
  rw [hmgf]
  congr 1
  ring

private lemma lintegral_expNeg_gammaMeasure {a b u : ℝ} (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    ∫⁻ h : ℝ, (ENNReal.expNeg (ENNReal.ofReal (u * max h 0)) : ℝ≥0∞) ∂gammaMeasure a b⁻¹ =
      ENNReal.ofReal (1 / (1 + b * u) ^ a) := by
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  have hae : (fun h : ℝ ↦ (ENNReal.expNeg (ENNReal.ofReal (u * max h 0)) : ℝ≥0∞))
      =ᵐ[gammaMeasure a b⁻¹] fun h : ℝ ↦ ENNReal.ofReal (Real.exp ((-u) * h)) := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure a b⁻¹] with h hh
    rw [max_eq_left hh.le, ennreal_expNeg_ofReal_eq (mul_nonneg hu hh.le)]
    congr 2
    ring
  rw [lintegral_congr_ae hae]
  have hint : Integrable (fun h : ℝ ↦ Real.exp ((-u) * h)) (gammaMeasure a b⁻¹) :=
    TauCeti.Probability.integrable_exp_mul_id_gammaMeasure ha hb_inv (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  have hmgf := TauCeti.Probability.mgf_id_gammaMeasure ha hb_inv (t := -u) (by linarith)
  rw [mgf] at hmgf
  simp only [id_eq] at hmgf
  rw [hmgf]
  congr 1
  have harg : 1 - -u / b⁻¹ = 1 + b * u := by
    rw [div_inv_eq_mul]
    ring
  rw [harg, Real.rpow_neg (by positivity), one_div]

private lemma lintegral_expNeg_exteriorPowerLawShotNoise_expMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b r₀ α u : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hr₀ : 0 < r₀) (hα : 2 < α) (hlam : 0 ≤ lam_b) (hu : 0 ≤ u) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal u * exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) 1 (1 - 2 / α) (-u / r₀ ^ α) - 1))) := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise hM hlam hr₀.le hu]
  have hrad :
      ∫⁻ r in Ioi r₀, ENNReal.ofReal r *
          (1 - ∫⁻ h : ℝ,
            (ENNReal.expNeg (ENNReal.ofReal (u * max h 0 * r ^ (-α))) : ℝ≥0∞) ∂expMeasure 1) =
        ENNReal.ofReal (r₀ ^ 2 / 2 *
          (gaussHypergeometricPfaff (-2 / α) 1 (1 - 2 / α) (-u / r₀ ^ α) - 1)) := by
    have hcongr :
        ∫⁻ r in Ioi r₀, ENNReal.ofReal r *
            (1 - ∫⁻ h : ℝ,
              (ENNReal.expNeg (ENNReal.ofReal (u * max h 0 * r ^ (-α))) : ℝ≥0∞) ∂expMeasure 1) =
          ∫⁻ r in Ioi r₀, ENNReal.ofReal ((1 - 1 / (1 + u * r ^ (-α)) ^ (1 : ℝ)) * r) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := hr₀.trans hr
      have hu_nn : 0 ≤ u * r ^ (-α) := by positivity
      have hrew : ∀ h : ℝ, u * max h 0 * r ^ (-α) = (u * r ^ (-α)) * max h 0 := fun h ↦ by ring
      simp_rw [hrew]
      rw [lintegral_expNeg_expMeasure_one hu_nn, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (by positivity), ← ENNReal.ofReal_mul hr_pos.le, Real.rpow_one]
      congr 1
      ring
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_pgfl_radial hr₀ hα zero_le_one hu)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦
        pgfl_radial_integrand_nonneg hr₀ zero_le_one hu hr)),
      integral_Ioi_pgfl_hypergeometric hr₀ hα zero_le_one hu]
  have hF_nn : 0 ≤ gaussHypergeometricPfaff (-2 / α) 1 (1 - 2 / α) (-u / r₀ ^ α) - 1 := by
    have h := one_le_gaussHypergeometricPfaff_pgfl (N := 1) hα zero_le_one
      (div_nonneg hu (Real.rpow_pos_of_pos hr₀ α).le)
    rw [show -u / r₀ ^ α = -(u / r₀ ^ α) by ring]
    linarith
  have hcoeff_nn : 0 ≤ 2 * Real.pi * lam_b := by positivity
  have hval_nn : 0 ≤ r₀ ^ 2 / 2 *
      (gaussHypergeometricPfaff (-2 / α) 1 (1 - 2 / α) (-u / r₀ ^ α) - 1) := by
    positivity
  rw [hrad, ← ENNReal.ofReal_mul hcoeff_nn,
    ennreal_expNeg_ofReal_eq (mul_nonneg hcoeff_nn hval_nn)]
  congr 2
  ring

private lemma lintegral_expNeg_exteriorPowerLawShotNoise_gammaMeasure {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)}
    {lam_b r₀ α a b u : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (gammaMeasure a b⁻¹)))
    (hr₀ : 0 < r₀) (hα : 2 < α) (hlam : 0 ≤ lam_b) (ha : 0 < a) (hb : 0 < b) (hu : 0 ≤ u) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal u * exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞) ∂P =
      ENNReal.ofReal (Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α) (-(b * u) / r₀ ^ α) - 1))) := by
  have hb_inv : 0 < b⁻¹ := inv_pos.mpr hb
  let _ : IsProbabilityMeasure (gammaMeasure a b⁻¹) := isProbabilityMeasure_gammaMeasure ha hb_inv
  rw [IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise hM hlam hr₀.le hu]
  have hrad :
      ∫⁻ r in Ioi r₀, ENNReal.ofReal r *
          (1 - ∫⁻ h : ℝ,
            (ENNReal.expNeg (ENNReal.ofReal (u * max h 0 * r ^ (-α))) : ℝ≥0∞)
            ∂gammaMeasure a b⁻¹) =
        ENNReal.ofReal (r₀ ^ 2 / 2 *
          (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α) (-(b * u) / r₀ ^ α) - 1)) := by
    have hcongr :
        ∫⁻ r in Ioi r₀, ENNReal.ofReal r *
            (1 - ∫⁻ h : ℝ,
              (ENNReal.expNeg (ENNReal.ofReal (u * max h 0 * r ^ (-α))) : ℝ≥0∞)
              ∂gammaMeasure a b⁻¹) =
          ∫⁻ r in Ioi r₀, ENNReal.ofReal ((1 - 1 / (1 + (b * u) * r ^ (-α)) ^ a) * r) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr_pos : 0 < r := hr₀.trans hr
      have hu_nn : 0 ≤ u * r ^ (-α) := by positivity
      have hrew : ∀ h : ℝ, u * max h 0 * r ^ (-α) = (u * r ^ (-α)) * max h 0 := fun h ↦ by ring
      simp_rw [hrew]
      rw [lintegral_expNeg_gammaMeasure ha hb hu_nn, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub 1 (by positivity), ← ENNReal.ofReal_mul hr_pos.le]
      congr 1
      ring_nf
    have hbu : 0 ≤ b * u := by positivity
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrableOn_pgfl_radial hr₀ hα ha.le hbu)
      ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun r hr ↦
        pgfl_radial_integrand_nonneg hr₀ ha.le hbu hr)),
      integral_Ioi_pgfl_hypergeometric hr₀ hα ha.le hbu]
  have hF_nn : 0 ≤ gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α) (-(b * u) / r₀ ^ α) - 1 := by
    have h := one_le_gaussHypergeometricPfaff_pgfl (N := a) hα ha.le
      (div_nonneg (by positivity : 0 ≤ b * u) (Real.rpow_pos_of_pos hr₀ α).le)
    rw [show -(b * u) / r₀ ^ α = -(b * u / r₀ ^ α) by ring]
    linarith
  have hcoeff_nn : 0 ≤ 2 * Real.pi * lam_b := by positivity
  have hval_nn : 0 ≤ r₀ ^ 2 / 2 *
      (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α) (-(b * u) / r₀ ^ α) - 1) := by
    positivity
  rw [hrad, ← ENNReal.ofReal_mul hcoeff_nn,
    ennreal_expNeg_ofReal_eq (mul_nonneg hcoeff_nn hval_nn)]
  congr 2
  ring

private lemma ae_lt_top_of_tendsto_lintegral_expNeg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {I : Ω → ℝ≥0∞} (hI : Measurable I)
    (hlim : Tendsto (fun n : ℕ ↦
      ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) * I ω) : ℝ≥0∞) ∂P)
      atTop (𝓝 1)) :
    ∀ᵐ ω ∂P, I ω < ⊤ := by
  let s : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  let f : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (ENNReal.expNeg (ENNReal.ofReal (s n) * I ω) : ℝ≥0∞)
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_const.mul hI))
  have hs_anti : Antitone s := by
    intro m n hmn
    dsimp only [s]
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    exact one_div_le_one_div_of_le hm (by exact_mod_cast Nat.add_le_add_right hmn 1)
  have hf_mono : Monotone f := by
    intro m n hmn ω
    exact ENNReal.coe_le_coe.mpr (ENNReal.antitone_expNeg
      (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hs_anti hmn)) zero_le))
  have hsup_eq : (fun ω ↦ ⨆ n, f n ω) = {ω | I ω < ⊤}.indicator (fun _ ↦ 1) := by
    ext ω
    by_cases hω : I ω < ⊤
    · rw [Set.indicator_of_mem hω]
      have hs0 : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      have harg : Tendsto (fun n ↦ ENNReal.ofReal (s n) * I ω) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ENNReal.ofReal (s n)) atTop (𝓝 (ENNReal.ofReal 0)) :=
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp hs0
        rw [ENNReal.ofReal_zero] at h1
        simpa [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hω.ne)
      have hf_lim : Tendsto (fun n ↦ f n ω) atTop (𝓝 1) := by
        have hcont : Continuous (fun x : ℝ≥0∞ ↦ (ENNReal.expNeg x : ℝ≥0∞)) :=
          ENNReal.continuous_coe.comp ENNReal.continuous_expNeg
        have h0 := hcont.continuousAt.tendsto.comp harg
        rw [ENNReal.expNeg_zero, ENNReal.coe_one] at h0
        exact h0
      have hf_sup : Tendsto (fun n ↦ f n ω) atTop (𝓝 (⨆ n, f n ω)) :=
        tendsto_atTop_iSup fun m n hmn ↦ hf_mono hmn ω
      exact tendsto_nhds_unique hf_sup hf_lim
    · rw [Set.indicator_of_notMem hω]
      have htop : I ω = ⊤ := top_unique (not_lt.mp hω)
      have hfn0 : ∀ n, f n ω = 0 := fun n ↦ by
        have hs_pos : 0 < s n := by dsimp [s]; positivity
        dsimp only [f]
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hs_pos).ne', ENNReal.expNeg_top,
          ENNReal.coe_zero]
      simp [hfn0]
  have hset_meas : MeasurableSet {ω | I ω < ⊤} := measurableSet_lt hI measurable_const
  have hP_one : P {ω | I ω < ⊤} = 1 := by
    calc P {ω | I ω < ⊤}
        = ∫⁻ ω, {ω | I ω < ⊤}.indicator (fun _ ↦ 1) ω ∂P :=
          (lintegral_indicator_one hset_meas).symm
      _ = ∫⁻ ω, ⨆ n, f n ω ∂P := by rw [← hsup_eq]
      _ = ⨆ n, ∫⁻ ω, f n ω ∂P := lintegral_iSup hf_meas hf_mono
      _ = 1 := by
          have hsup_lim : Tendsto (fun n ↦ ∫⁻ ω, f n ω ∂P) atTop (𝓝 (⨆ n, ∫⁻ ω, f n ω ∂P)) :=
            tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hf_mono hmn)
          exact tendsto_nhds_unique hsup_lim hlim
  have hcompl : P {ω | I ω < ⊤}ᶜ = 0 := by
    rw [measure_compl hset_meas (measure_ne_top P _), measure_univ, hP_one, tsub_self]
  exact ae_iff.mpr hcompl

private lemma tendsto_pgfl_laplace_of_one_div_add {lam_b r₀ α a b : ℝ} :
    Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
      (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α)
        (-(b * (1 / ((n : ℝ) + 1))) / r₀ ^ α) - 1)))) atTop (𝓝 1) := by
  have hs0 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have harg : Tendsto (fun n : ℕ ↦ -(b * (1 / ((n : ℝ) + 1))) / r₀ ^ α) atTop (𝓝 0) := by
    have h := ((hs0.const_mul b).neg).div_const (r₀ ^ α)
    simpa using h
  have hcont : ContinuousAt (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α)) 0 :=
    (contDiffOn_gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α) (n := 1)).continuousOn
      |>.continuousAt (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  have hF : Tendsto (fun n : ℕ ↦ gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α)
      (-(b * (1 / ((n : ℝ) + 1))) / r₀ ^ α)) atTop (𝓝 1) := by
    have h0 := hcont.tendsto.comp harg
    rw [gaussHypergeometricPfaff_zero] at h0
    exact h0
  have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
      (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α)
        (-(b * (1 / ((n : ℝ) + 1))) / r₀ ^ α) - 1))) atTop (𝓝 1) := by
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp
      ((hF.sub_const 1).const_mul (-Real.pi * lam_b * r₀ ^ 2))
    rw [sub_self, mul_zero, Real.exp_zero] at h1
    exact h1
  have h2 := ENNReal.continuous_ofReal.continuousAt.tendsto.comp hexp
  rw [ENNReal.ofReal_one] at h2
  exact h2

/-- For a marked 2-D HPPP with unit-rate exponential Rayleigh fading marks, the exterior power-law
shot noise is almost surely finite whenever $r_0 > 0$, $\lambda_b \ge 0$, and $\alpha > 2$. -/
theorem ae_exteriorPowerLawShotNoise_lt_top_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r₀ α : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hr₀ : 0 < r₀) (hlam : 0 ≤ lam_b) (hα : 2 < α) :
    ∀ᵐ ω ∂P, exteriorPowerLawShotNoise M r₀ α ω < ⊤ := by
  let _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  refine ae_lt_top_of_tendsto_lintegral_expNeg
    (measurable_exteriorPowerLawShotNoise hM.measurable r₀ α) ?_
  have heq : (fun n : ℕ ↦ ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
      exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞) ∂P) =
      fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) 1 (1 - 2 / α)
          (-(1 * (1 / ((n : ℝ) + 1))) / r₀ ^ α) - 1))) := by
    ext n
    simpa only [one_mul] using lintegral_expNeg_exteriorPowerLawShotNoise_expMeasure hM hr₀ hα hlam
      (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))
  rw [heq]
  exact tendsto_pgfl_laplace_of_one_div_add

/-- **Marked 2-D HPPP Laplace transform for Rayleigh-fading exterior shot noise**: for $r_0 > 0$,
$\alpha > 2$, $\lambda_b, c, s \ge 0$,
$$\mathbb{E}\bigl[\exp(-s c I_{\mathrm{ext}})\bigr] =
\exp\left(-\pi \lambda_b r_0^2 \left({}_2F_1\left(-\frac{2}{\alpha}, 1; 1 - \frac{2}{\alpha};
-\frac{cs}{r_0^\alpha}\right) - 1\right)\right).$$ -/
theorem integral_exp_neg_exteriorPowerLawShotNoise_expMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r₀ α c s : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hr₀ : 0 < r₀) (hα : 2 < α) (hlam : 0 ≤ lam_b) (hc : 0 ≤ c) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal))) ∂P =
      Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) 1 (1 - 2 / α) (-(c * s) / r₀ ^ α) - 1)) := by
  let g : Ω → ℝ := fun ω ↦ Real.exp (-(s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal)))
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_const.mul
      (measurable_exteriorPowerLawShotNoise hM.measurable r₀ α).ennreal_toReal)).neg.exp
  have heq_ae : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal (s * c) *
        exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞) := by
    filter_upwards [ae_exteriorPowerLawShotNoise_lt_top_expMeasure hM hr₀ hlam hα] with ω hω
    have hnn : 0 ≤ s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal) :=
      mul_nonneg hs (mul_nonneg hc ENNReal.toReal_nonneg)
    rw [← ennreal_expNeg_ofReal_eq hnn, show s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal) =
      (s * c) * (exteriorPowerLawShotNoise M r₀ α ω).toReal by ring,
      ENNReal.ofReal_mul (mul_nonneg hs hc), ENNReal.ofReal_toReal hω.ne]
  have hlint : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P =
      ENNReal.ofReal (Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) 1 (1 - 2 / α) (-(c * s) / r₀ ^ α) - 1))) := by
    rw [lintegral_congr_ae heq_ae,
      lintegral_expNeg_exteriorPowerLawShotNoise_expMeasure hM hr₀ hα hlam (mul_nonneg hs hc),
      mul_comm s c]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hg_meas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- For a marked 2-D HPPP with Gamma fading marks `gammaMeasure a b⁻¹` ($a, b > 0$), the exterior
power-law shot noise is almost surely finite whenever $r_0 > 0$, $\lambda_b \ge 0$, and
$\alpha > 2$. -/
theorem ae_exteriorPowerLawShotNoise_lt_top_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r₀ α a b : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (gammaMeasure a b⁻¹)))
    (hr₀ : 0 < r₀) (hlam : 0 ≤ lam_b) (hα : 2 < α) (ha : 0 < a) (hb : 0 < b) :
    ∀ᵐ ω ∂P, exteriorPowerLawShotNoise M r₀ α ω < ⊤ := by
  let _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  refine ae_lt_top_of_tendsto_lintegral_expNeg
    (measurable_exteriorPowerLawShotNoise hM.measurable r₀ α) ?_
  have heq : (fun n : ℕ ↦ ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (1 / ((n : ℝ) + 1)) *
      exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞) ∂P) =
      fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α)
          (-(b * (1 / ((n : ℝ) + 1))) / r₀ ^ α) - 1))) := by
    ext n
    exact lintegral_expNeg_exteriorPowerLawShotNoise_gammaMeasure hM hr₀ hα hlam ha hb
      (by positivity : 0 ≤ 1 / ((n : ℝ) + 1))
  rw [heq]
  exact tendsto_pgfl_laplace_of_one_div_add

/-- **Marked 2-D HPPP Laplace transform for Gamma-fading exterior shot noise**: for $r_0 > 0$,
$\alpha > 2$, $a, b > 0$, $\lambda_b, c, s \ge 0$,
$$\mathbb{E}\bigl[\exp(-s c I_{\mathrm{ext}})\bigr] =
\exp\left(-\pi \lambda_b r_0^2 \left({}_2F_1\left(-\frac{2}{\alpha}, a; 1 - \frac{2}{\alpha};
-\frac{b c s}{r_0^\alpha}\right) - 1\right)\right).$$ -/
theorem integral_exp_neg_exteriorPowerLawShotNoise_gammaMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r₀ α a b c s : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (gammaMeasure a b⁻¹)))
    (hr₀ : 0 < r₀) (hα : 2 < α) (hlam : 0 ≤ lam_b) (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal))) ∂P =
      Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α) (-(b * c * s) / r₀ ^ α) - 1)) := by
  let g : Ω → ℝ := fun ω ↦ Real.exp (-(s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal)))
  have hg_meas : Measurable g :=
    (measurable_const.mul (measurable_const.mul
      (measurable_exteriorPowerLawShotNoise hM.measurable r₀ α).ennreal_toReal)).neg.exp
  have heq_ae : (fun ω ↦ ENNReal.ofReal (g ω)) =ᵐ[P]
      fun ω ↦ (ENNReal.expNeg (ENNReal.ofReal (s * c) *
        exteriorPowerLawShotNoise M r₀ α ω) : ℝ≥0∞) := by
    filter_upwards [ae_exteriorPowerLawShotNoise_lt_top_gammaMeasure hM hr₀ hlam hα ha hb] with ω hω
    have hnn : 0 ≤ s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal) :=
      mul_nonneg hs (mul_nonneg hc ENNReal.toReal_nonneg)
    rw [← ennreal_expNeg_ofReal_eq hnn, show s * (c * (exteriorPowerLawShotNoise M r₀ α ω).toReal) =
      (s * c) * (exteriorPowerLawShotNoise M r₀ α ω).toReal by ring,
      ENNReal.ofReal_mul (mul_nonneg hs hc), ENNReal.ofReal_toReal hω.ne]
  have hlint : ∫⁻ ω, ENNReal.ofReal (g ω) ∂P =
      ENNReal.ofReal (Real.exp (-Real.pi * lam_b * r₀ ^ 2 *
        (gaussHypergeometricPfaff (-2 / α) a (1 - 2 / α) (-(b * c * s) / r₀ ^ α) - 1))) := by
    rw [lintegral_congr_ae heq_ae,
      lintegral_expNeg_exteriorPowerLawShotNoise_gammaMeasure hM hr₀ hα hlam ha hb
        (mul_nonneg hs hc),
      show b * (s * c) = b * c * s by ring]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    hg_meas.aestronglyMeasurable, hlint, ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-! ### 2. Section IV-A and Appendix B: Interference Laplace Transforms (Lemmas 1 and 2) -/

/-- Coefficient $\xi_1 = \frac{(1 - \rho_I) P_t C_t}{d_t^{\alpha_t}}$ for the non-RIS interference
portion in Lemma 1. -/
def xi1 (ρ_I P_t C_t d_t α_t : ℝ) : ℝ :=
  (1 - ρ_I) * P_t * C_t / d_t ^ α_t

theorem xi1_def (ρ_I P_t C_t d_t α_t : ℝ) :
    xi1 ρ_I P_t C_t d_t α_t = (1 - ρ_I) * P_t * C_t / d_t ^ α_t := by
  rfl

/-- Coefficient $\xi_2 = \frac{b \rho_I P_t C_t}{d_t^{\alpha_t}}$ for the RIS-aided interference
portion in Lemma 1. -/
def xi2 (b ρ_I P_t C_t d_t α_t : ℝ) : ℝ :=
  b * ρ_I * P_t * C_t / d_t ^ α_t

theorem xi2_def (b ρ_I P_t C_t d_t α_t : ℝ) :
    xi2 b ρ_I P_t C_t d_t α_t = b * ρ_I * P_t * C_t / d_t ^ α_t := by
  rfl

/-- Laplace transform factor $I_2 = \exp\left(-\pi \lambda_b d_t^2\left({}_2F_1\left(
-\frac{2}{\alpha_t}, 1; 1 - \frac{2}{\alpha_t}; -\xi_1 s\right) - 1\right)\right)$ for the non-RIS
interference portion at the typical user, expressed with the global Pfaff continuation. -/
def interferenceLaplaceI2 (lam_b d_t α_t ρ_I P_t C_t s : ℝ) : ℝ :=
  Real.exp
    (-Real.pi * lam_b * d_t ^ 2 *
      (gaussHypergeometricPfaff (-2 / α_t) 1 (1 - 2 / α_t)
        (-xi1 ρ_I P_t C_t d_t α_t * s) - 1))

theorem interferenceLaplaceI2_def (lam_b d_t α_t ρ_I P_t C_t s : ℝ) :
    interferenceLaplaceI2 lam_b d_t α_t ρ_I P_t C_t s =
      Real.exp
        (-Real.pi * lam_b * d_t ^ 2 *
          (gaussHypergeometricPfaff (-2 / α_t) 1 (1 - 2 / α_t)
            (-xi1 ρ_I P_t C_t d_t α_t * s) - 1)) := by
  rfl

/-- Laplace transform factor $I_3 = \exp\left(-\pi \lambda_b d_t^2\left({}_2F_1\left(
-\frac{2}{\alpha_t}, a; 1 - \frac{2}{\alpha_t}; -\xi_2 s\right) - 1\right)\right)$ for the
RIS-aided interference portion at the typical user, expressed with the global Pfaff continuation. -/
def interferenceLaplaceI3 (lam_b d_t α_t a b ρ_I P_t C_t s : ℝ) : ℝ :=
  Real.exp
    (-Real.pi * lam_b * d_t ^ 2 *
      (gaussHypergeometricPfaff (-2 / α_t) a (1 - 2 / α_t)
        (-xi2 b ρ_I P_t C_t d_t α_t * s) - 1))

theorem interferenceLaplaceI3_def (lam_b d_t α_t a b ρ_I P_t C_t s : ℝ) :
    interferenceLaplaceI3 lam_b d_t α_t a b ρ_I P_t C_t s =
      Real.exp
        (-Real.pi * lam_b * d_t ^ 2 *
          (gaussHypergeometricPfaff (-2 / α_t) a (1 - 2 / α_t)
            (-xi2 b ρ_I P_t C_t d_t α_t * s) - 1)) := by
  rfl

/-- Total interference Laplace transform $\mathcal{L}_{(s)}^t = I_2 \times I_3$ for the typical user
(Lemma 1). -/
def interferenceLaplaceTypical (lam_b d_t α_t a b ρ_I P_t C_t s : ℝ) : ℝ :=
  interferenceLaplaceI2 lam_b d_t α_t ρ_I P_t C_t s *
    interferenceLaplaceI3 lam_b d_t α_t a b ρ_I P_t C_t s

theorem interferenceLaplaceTypical_def (lam_b d_t α_t a b ρ_I P_t C_t s : ℝ) :
    interferenceLaplaceTypical lam_b d_t α_t a b ρ_I P_t C_t s =
      interferenceLaplaceI2 lam_b d_t α_t ρ_I P_t C_t s *
        interferenceLaplaceI3 lam_b d_t α_t a b ρ_I P_t C_t s := by
  rfl

@[simp, grind =]
theorem interferenceLaplaceTypical_zero (lam_b d_t α_t a b ρ_I P_t C_t : ℝ) :
    interferenceLaplaceTypical lam_b d_t α_t a b ρ_I P_t C_t 0 = 1 := by
  simp [interferenceLaplaceTypical_def, interferenceLaplaceI2_def, interferenceLaplaceI3_def]

/-- Repaired $s$-free coefficient $\xi_3 = \frac{P_t C_c}{r_c^{\alpha_c}}$ for the connected user's
interference Laplace transform in Lemma 2 (so $-\xi_3 s = -\frac{s P_t C_c}{r_c^{\alpha_c}}$). -/
def xi3 (P_t C_c r_c α_c : ℝ) : ℝ :=
  P_t * C_c / r_c ^ α_c

theorem xi3_def (P_t C_c r_c α_c : ℝ) :
    xi3 P_t C_c r_c α_c = P_t * C_c / r_c ^ α_c := by
  rfl

/-- Literal $s$-dependent definition $\xi_{3,\mathrm{paper}}(s) = \frac{s P_t C_c}{r_c^{\alpha_c}}$
printed in Lemma 2 of the source paper. -/
def xi3Paper (s P_t C_c r_c α_c : ℝ) : ℝ :=
  s * P_t * C_c / r_c ^ α_c

theorem xi3Paper_def (s P_t C_c r_c α_c : ℝ) :
    xi3Paper s P_t C_c r_c α_c = s * P_t * C_c / r_c ^ α_c := by
  rfl

theorem xi3Paper_eq_xi3_mul (s P_t C_c r_c α_c : ℝ) :
    xi3Paper s P_t C_c r_c α_c = xi3 P_t C_c r_c α_c * s := by
  rw [xi3Paper_def, xi3_def]
  ring

/-- Connected-user interference Laplace transform
$\mathcal{L}_{(s)}^c = \exp\left(-\pi \lambda_b r_c^2\left({}_2F_1\left(-\frac{2}{\alpha_c}, 1;
1 - \frac{2}{\alpha_c}; -\xi_3 s\right) - 1\right)\right)$ with
$\xi_3 = \frac{P_t C_c}{r_c^{\alpha_c}}$ (Lemma 2). -/
def interferenceLaplaceConnected (lam_b r_c α_c P_t C_c s : ℝ) : ℝ :=
  Real.exp
    (-Real.pi * lam_b * r_c ^ 2 *
      (gaussHypergeometricPfaff (-2 / α_c) 1 (1 - 2 / α_c)
        (-xi3 P_t C_c r_c α_c * s) - 1))

theorem interferenceLaplaceConnected_def (lam_b r_c α_c P_t C_c s : ℝ) :
    interferenceLaplaceConnected lam_b r_c α_c P_t C_c s =
      Real.exp
        (-Real.pi * lam_b * r_c ^ 2 *
          (gaussHypergeometricPfaff (-2 / α_c) 1 (1 - 2 / α_c)
            (-xi3 P_t C_c r_c α_c * s) - 1)) := by
  rfl

/-- Connected-user interference Laplace transform `interferenceLaplaceConnected` is the $\rho_I = 0$
specialization of `interferenceLaplaceI2`. -/
theorem interferenceLaplaceConnected_eq_interferenceLaplaceI2 (lam_b r_c α_c P_t C_c s : ℝ) :
    interferenceLaplaceConnected lam_b r_c α_c P_t C_c s =
      interferenceLaplaceI2 lam_b r_c α_c 0 P_t C_c s := by
  simp [interferenceLaplaceConnected_def, interferenceLaplaceI2_def, xi3_def, xi1_def]

/-- **Global PGFL radial-integral evaluation of $I_2$**: for all $d_t > 0$, $\alpha_t > 2$,
$\rho_I \le 1$, and $P_t, C_t, s \ge 0$, with no $\xi_1 s < 1$ restriction. -/
theorem interferenceLaplaceI2_eq_pgfl (lam_b : ℝ) {d_t α_t ρ_I P_t C_t s : ℝ}
    (hdt : 0 < d_t) (hα : 2 < α_t) (hρ : ρ_I ≤ 1) (hPt : 0 ≤ P_t) (hCt : 0 ≤ C_t) (hs : 0 ≤ s) :
    Real.exp
        (-2 * Real.pi * lam_b *
          ∫ y in Ioi d_t,
            (1 - 1 / (1 + (1 - ρ_I) * P_t * C_t * s * y ^ (-α_t)) ^ (1 : ℝ)) * y) =
      interferenceLaplaceI2 lam_b d_t α_t ρ_I P_t C_t s := by
  have hs_tilde_nn : 0 ≤ (1 - ρ_I) * P_t * C_t * s := by
    have : 0 ≤ 1 - ρ_I := sub_nonneg.mpr hρ
    positivity
  rw [integral_Ioi_pgfl_hypergeometric hdt hα zero_le_one hs_tilde_nn,
    interferenceLaplaceI2_def, xi1_def]
  congr 1
  have harg : -((1 - ρ_I) * P_t * C_t * s) / d_t ^ α_t =
      -((1 - ρ_I) * P_t * C_t / d_t ^ α_t) * s := by ring
  rw [harg]
  ring

/-- **Global PGFL radial-integral evaluation of $I_3$**: for all $d_t > 0$, $\alpha_t > 2$,
$a, b, \rho_I, P_t, C_t, s \ge 0$, with no $\xi_2 s < 1$ restriction. -/
theorem interferenceLaplaceI3_eq_pgfl (lam_b : ℝ) {d_t α_t a b ρ_I P_t C_t s : ℝ}
    (hdt : 0 < d_t) (hα : 2 < α_t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ_I)
    (hPt : 0 ≤ P_t) (hCt : 0 ≤ C_t) (hs : 0 ≤ s) :
    Real.exp
        (-2 * Real.pi * lam_b *
          ∫ y in Ioi d_t,
            (1 - 1 / (1 + b * ρ_I * P_t * C_t * s * y ^ (-α_t)) ^ a) * y) =
      interferenceLaplaceI3 lam_b d_t α_t a b ρ_I P_t C_t s := by
  have hs_tilde_nn : 0 ≤ b * ρ_I * P_t * C_t * s := by positivity
  rw [integral_Ioi_pgfl_hypergeometric hdt hα ha hs_tilde_nn,
    interferenceLaplaceI3_def, xi2_def]
  congr 1
  have harg : -(b * ρ_I * P_t * C_t * s) / d_t ^ α_t =
      -(b * ρ_I * P_t * C_t / d_t ^ α_t) * s := by ring
  rw [harg]
  ring

/-- **Global PGFL radial-integral derivation of Lemma 1**: the product of the non-RIS and RIS-aided
2-D HPPP PGFL radial functionals equals `interferenceLaplaceTypical` for all $s \ge 0$. -/
theorem interferenceLaplaceTypical_eq_pgfl (lam_b : ℝ) {d_t α_t a b ρ_I P_t C_t s : ℝ}
    (hdt : 0 < d_t) (hα : 2 < α_t) (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1)
    (hPt : 0 ≤ P_t) (hCt : 0 ≤ C_t) (hs : 0 ≤ s) :
    Real.exp
        (-2 * Real.pi * lam_b *
          ∫ y in Ioi d_t,
            (1 - 1 / (1 + (1 - ρ_I) * P_t * C_t * s * y ^ (-α_t)) ^ (1 : ℝ)) * y) *
      Real.exp
        (-2 * Real.pi * lam_b *
          ∫ y in Ioi d_t,
            (1 - 1 / (1 + b * ρ_I * P_t * C_t * s * y ^ (-α_t)) ^ a) * y) =
      interferenceLaplaceTypical lam_b d_t α_t a b ρ_I P_t C_t s := by
  rw [interferenceLaplaceI2_eq_pgfl lam_b hdt hα hρ1 hPt hCt hs,
    interferenceLaplaceI3_eq_pgfl lam_b hdt hα ha hb hρ0 hPt hCt hs,
    interferenceLaplaceTypical_def]

/-- **Global PGFL radial-integral derivation of Lemma 2**: for all $r_c > 0$, $\alpha_c > 2$, and
$P_t, C_c, s \ge 0$, with no $\xi_3 s < 1$ restriction. -/
theorem interferenceLaplaceConnected_eq_pgfl (lam_b : ℝ) {r_c α_c P_t C_c s : ℝ}
    (hrc : 0 < r_c) (hα : 2 < α_c) (hPt : 0 ≤ P_t) (hCc : 0 ≤ C_c) (hs : 0 ≤ s) :
    Real.exp
        (-2 * Real.pi * lam_b *
          ∫ y in Ioi r_c,
            (1 - 1 / (1 + P_t * C_c * s * y ^ (-α_c)) ^ (1 : ℝ)) * y) =
      interferenceLaplaceConnected lam_b r_c α_c P_t C_c s := by
  rw [interferenceLaplaceConnected_eq_interferenceLaplaceI2]
  simpa only [sub_zero, one_mul] using
    interferenceLaplaceI2_eq_pgfl lam_b hrc hα zero_le_one hPt hCc hs

/-- **Marked 2-D HPPP probabilistic derivation of $I_2$**: the Laplace transform of the non-RIS
Rayleigh-fading exterior shot noise equals `interferenceLaplaceI2`. -/
theorem interferenceLaplaceI2_eq_hppp_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b d_t α_t ρ_I P_t C_t s : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hlam : 0 ≤ lam_b) (hdt : 0 < d_t) (hα : 2 < α_t) (hρ : ρ_I ≤ 1) (hPt : 0 ≤ P_t)
    (hCt : 0 ≤ C_t) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * ((1 - ρ_I) * P_t * C_t *
        (exteriorPowerLawShotNoise M d_t α_t ω).toReal))) ∂P =
      interferenceLaplaceI2 lam_b d_t α_t ρ_I P_t C_t s := by
  have hc : 0 ≤ (1 - ρ_I) * P_t * C_t := by
    have : 0 ≤ 1 - ρ_I := sub_nonneg.mpr hρ
    positivity
  rw [integral_exp_neg_exteriorPowerLawShotNoise_expMeasure hM hdt hα hlam hc hs,
    interferenceLaplaceI2_def, xi1_def]
  congr 3
  ring_nf

/-- **Marked 2-D HPPP probabilistic derivation of $I_3$**: the Laplace transform of the RIS-aided
Gamma-fading exterior shot noise equals `interferenceLaplaceI3`. -/
theorem interferenceLaplaceI3_eq_hppp_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b d_t α_t a b ρ_I P_t C_t s : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (gammaMeasure a b⁻¹)))
    (hlam : 0 ≤ lam_b) (hdt : 0 < d_t) (hα : 2 < α_t) (ha : 0 < a) (hb : 0 < b)
    (hρ : 0 ≤ ρ_I) (hPt : 0 ≤ P_t) (hCt : 0 ≤ C_t) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * (ρ_I * P_t * C_t *
        (exteriorPowerLawShotNoise M d_t α_t ω).toReal))) ∂P =
      interferenceLaplaceI3 lam_b d_t α_t a b ρ_I P_t C_t s := by
  have hc : 0 ≤ ρ_I * P_t * C_t := by positivity
  rw [integral_exp_neg_exteriorPowerLawShotNoise_gammaMeasure hM hdt hα hlam ha hb hc hs,
    interferenceLaplaceI3_def, xi2_def]
  congr 3
  ring_nf

/-- **Marked 2-D HPPP probabilistic derivation of Lemma 1**: for two independent marked 2-D HPPPs
`M₂` (Rayleigh-fading marks) and `M₃` (Gamma-fading marks) of density $\lambda_b$, the Laplace
transform of their combined exterior shot noise equals `interferenceLaplaceTypical`. -/
theorem interferenceLaplaceTypical_eq_hppp_laplace {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M₂ M₃ : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b d_t α_t a b ρ_I P_t C_t s : ℝ}
    (hM₂ : TauCeti.Probability.IsPoissonRandomMeasure P M₂
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hM₃ : TauCeti.Probability.IsPoissonRandomMeasure P M₃
      ((hpppIntensity lam_b).prod (gammaMeasure a b⁻¹)))
    (hind : IndepFun M₂ M₃ P)
    (hlam : 0 ≤ lam_b) (hdt : 0 < d_t) (hα : 2 < α_t) (ha : 0 < a) (hb : 0 < b)
    (hρ0 : 0 ≤ ρ_I) (hρ1 : ρ_I ≤ 1) (hPt : 0 ≤ P_t) (hCt : 0 ≤ C_t) (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * ((1 - ρ_I) * P_t * C_t *
        (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal +
        ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal))) ∂P =
      interferenceLaplaceTypical lam_b d_t α_t a b ρ_I P_t C_t s := by
  let f₂ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun μ ↦
    Real.exp (-(s * ((1 - ρ_I) * P_t * C_t * (exteriorPowerLawShotNoise id d_t α_t μ).toReal)))
  let f₃ : Measure (EuclideanSpace ℝ (Fin 2) × ℝ) → ℝ := fun μ ↦
    Real.exp (-(s * (ρ_I * P_t * C_t * (exteriorPowerLawShotNoise id d_t α_t μ).toReal)))
  have hf₂ : Measurable f₂ :=
    (measurable_const.mul (measurable_const.mul
      (measurable_exteriorPowerLawShotNoise measurable_id d_t α_t).ennreal_toReal)).neg.exp
  have hf₃ : Measurable f₃ :=
    (measurable_const.mul (measurable_const.mul
      (measurable_exteriorPowerLawShotNoise measurable_id d_t α_t).ennreal_toReal)).neg.exp
  have hind_f : IndepFun (f₂ ∘ M₂) (f₃ ∘ M₃) P := hind.comp hf₂ hf₃
  have hrew : (fun ω ↦ Real.exp (-(s * ((1 - ρ_I) * P_t * C_t *
        (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal +
        ρ_I * P_t * C_t * (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal)))) =
      fun ω ↦ (f₂ ∘ M₂) ω * (f₃ ∘ M₃) ω := by
    ext ω
    dsimp only [Function.comp_apply, f₂, f₃]
    rw [← Real.exp_add]
    congr 1
    simp only [exteriorPowerLawShotNoise_def, id_eq]
    ring
  rw [hrew, hind_f.integral_fun_mul_eq_mul_integral
    (hf₂.comp hM₂.measurable).aestronglyMeasurable (hf₃.comp hM₃.measurable).aestronglyMeasurable]
  have h2 : ∫ ω, (f₂ ∘ M₂) ω ∂P = interferenceLaplaceI2 lam_b d_t α_t ρ_I P_t C_t s := by
    have hcomp2 : (f₂ ∘ M₂) = fun ω ↦ Real.exp (-(s * ((1 - ρ_I) * P_t * C_t *
        (exteriorPowerLawShotNoise M₂ d_t α_t ω).toReal))) := by
      ext ω
      simp [f₂, exteriorPowerLawShotNoise_def]
    rw [hcomp2]
    exact interferenceLaplaceI2_eq_hppp_laplace hM₂ hlam hdt hα hρ1 hPt hCt hs
  have h3 : ∫ ω, (f₃ ∘ M₃) ω ∂P = interferenceLaplaceI3 lam_b d_t α_t a b ρ_I P_t C_t s := by
    have hcomp3 : (f₃ ∘ M₃) = fun ω ↦ Real.exp (-(s * (ρ_I * P_t * C_t *
        (exteriorPowerLawShotNoise M₃ d_t α_t ω).toReal))) := by
      ext ω
      simp [f₃, exteriorPowerLawShotNoise_def]
    rw [hcomp3]
    exact interferenceLaplaceI3_eq_hppp_laplace hM₃ hlam hdt hα ha hb hρ0 hPt hCt hs
  rw [h2, h3, interferenceLaplaceTypical_def]

/-- **Marked 2-D HPPP probabilistic derivation of Lemma 2**: the Laplace transform of the
connected user's Rayleigh-fading exterior shot noise equals `interferenceLaplaceConnected`. -/
theorem interferenceLaplaceConnected_eq_hppp_laplace {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r_c α_c P_t C_c s : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hlam : 0 ≤ lam_b) (hrc : 0 < r_c) (hα : 2 < α_c) (hPt : 0 ≤ P_t) (hCc : 0 ≤ C_c)
    (hs : 0 ≤ s) :
    ∫ ω, Real.exp (-(s * (P_t * C_c * (exteriorPowerLawShotNoise M r_c α_c ω).toReal))) ∂P =
      interferenceLaplaceConnected lam_b r_c α_c P_t C_c s := by
  rw [interferenceLaplaceConnected_eq_interferenceLaplaceI2]
  simpa only [sub_zero, one_mul] using
    interferenceLaplaceI2_eq_hppp_laplace hM hlam hrc hα zero_le_one hPt hCc hs

/-- **Counterexample to the literal double-$s$ product in Lemma 2**: on valid parameters
($\lambda_b = 1, r_c = 1, \alpha_c = 4, P_t = 1, C_c = 1, s = 1/2$), substituting the literal
$s$-dependent $\xi_{3,\mathrm{paper}}(s) = s P_t C_c / r_c^{\alpha_c}$ into $-\xi_3 s$ produces
argument $-1/4$ instead of $-1/2$, which strictly disagrees with `interferenceLaplaceConnected`. -/
theorem lemma2_literal_double_s_ne_pgfl :
    let lam_b : ℝ := 1
    let r_c : ℝ := 1
    let α_c : ℝ := 4
    let P_t : ℝ := 1
    let C_c : ℝ := 1
    let s : ℝ := 1 / 2
    Real.exp
        (-Real.pi * lam_b * r_c ^ 2 *
          (gaussHypergeometricPfaff (-2 / α_c) 1 (1 - 2 / α_c)
            (-xi3Paper s P_t C_c r_c α_c * s) - 1)) ≠
      interferenceLaplaceConnected lam_b r_c α_c P_t C_c s := by
  dsimp only
  rw [interferenceLaplaceConnected_def, xi3Paper_def, xi3_def]
  have h1 : -((1 / 2 : ℝ) * 1 * 1 / (1 : ℝ) ^ (4 : ℝ)) * (1 / 2) = -(1 / 4 : ℝ) := by norm_num
  have h2 : -(1 * 1 / (1 : ℝ) ^ (4 : ℝ)) * (1 / 2) = -(1 / 2 : ℝ) := by norm_num
  rw [h1, h2]
  have hlt := gaussHypergeometricPfaff_pgfl_lt_of_lt (α := 4) (N := 1) (u₁ := 1 / 4)
    (u₂ := 1 / 2) (by norm_num) zero_lt_one (by norm_num) (by norm_num)
  intro heq
  have hlin := Real.exp_injective heq
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-! ### 3. $\alpha = 2$ Marked 2-D HPPP Shot-Noise Divergence -/

/-- **Vanishing of the $\alpha = 2$ marked 2-D HPPP exterior shot-noise Laplace transform**:
for $\lambda_b > 0$, $r_0 > 0$, $c > 0$, and $s > 0$, the Laplace transform at $\alpha = 2$ is
identically $0$. -/
theorem exteriorShotNoise_laplace_alpha_two_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r₀ c s : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hlam : 0 < lam_b) (hr₀ : 0 < r₀) (hc : 0 < c) (hs : 0 < s) :
    ∫⁻ ω, (ENNReal.expNeg (ENNReal.ofReal (s * c) *
        exteriorPowerLawShotNoise M r₀ 2 ω) : ℝ≥0∞) ∂P = 0 := by
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  rw [IsPoissonRandomMeasure.lintegral_expNeg_exteriorPowerLawShotNoise hM hlam.le hr₀.le
    (mul_pos hs hc).le]
  have hcongr :
      ∫⁻ r in Ioi r₀, ENNReal.ofReal r *
          (1 - ∫⁻ h : ℝ,
            (ENNReal.expNeg (ENNReal.ofReal (s * c * max h 0 * r ^ (-(2 : ℝ)))) : ℝ≥0∞)
            ∂expMeasure 1) =
        ∫⁻ r in Ioi r₀, ENNReal.ofReal
          ((1 - 1 / (1 + (s * c) * r ^ (-(2 : ℝ))) ^ (1 : ℝ)) * r) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr_pos : 0 < r := hr₀.trans hr
    have hu_nn : 0 ≤ s * c * r ^ (-(2 : ℝ)) := by positivity
    have hrew : ∀ h : ℝ, s * c * max h 0 * r ^ (-(2 : ℝ)) =
        (s * c * r ^ (-(2 : ℝ))) * max h 0 := by
      intro h
      ring
    simp_rw [hrew]
    rw [lintegral_expNeg_expMeasure_one hu_nn, ← ENNReal.ofReal_one,
      ← ENNReal.ofReal_sub 1 (by positivity), ← ENNReal.ofReal_mul hr_pos.le, Real.rpow_one]
    congr 1
    ring
  rw [hcongr, lintegral_pgfl_alpha_two_eq_top hr₀ zero_lt_one (mul_pos hs hc),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne', ENNReal.expNeg_top,
    ENNReal.coe_zero]

/-- **Almost-sure divergence of the $\alpha = 2$ exterior power-law shot noise**: for any marked
2-D HPPP with unit-rate exponential fading marks, $\lambda_b > 0$, and $r_0 > 0$, the exterior
shot noise at path-loss exponent $\alpha = 2$ equals $\infty$ almost surely. -/
theorem ae_exteriorPowerLawShotNoise_alpha_two_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r₀ : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hlam : 0 < lam_b) (hr₀ : 0 < r₀) :
    ∀ᵐ ω ∂P, exteriorPowerLawShotNoise M r₀ 2 ω = ⊤ := by
  have hzero := exteriorShotNoise_laplace_alpha_two_eq_zero hM hlam hr₀ one_pos one_pos
  simp only [mul_one, ENNReal.ofReal_one, one_mul] at hzero
  have hmeas : Measurable fun ω ↦
      (ENNReal.expNeg (exteriorPowerLawShotNoise M r₀ 2 ω) : ℝ≥0∞) :=
    measurable_coe_nnreal_ennreal.comp
      (ENNReal.measurable_expNeg.comp (measurable_exteriorPowerLawShotNoise hM.measurable r₀ 2))
  have hae := (lintegral_eq_zero_iff hmeas).mp hzero
  filter_upwards [hae] with ω hω
  by_contra hne
  have hcoe : exteriorPowerLawShotNoise M r₀ 2 ω =
      ((exteriorPowerLawShotNoise M r₀ 2 ω).toNNReal : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal hne).symm
  rw [hcoe, ENNReal.expNeg_coe] at hω
  have hpos : (0 : ℝ≥0) < Real.toNNReal (Real.exp (-((exteriorPowerLawShotNoise M r₀ 2 ω).toNNReal
      : ℝ))) :=
    Real.toNNReal_pos.mpr (Real.exp_pos _)
  have hne0 : ((Real.toNNReal (Real.exp (-((exteriorPowerLawShotNoise M r₀ 2 ω).toNNReal
      : ℝ))) : ℝ≥0) : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr hpos.ne'
  exact hne0 hω

/-- **Refutation of almost-sure finiteness of planar $\alpha = 2$ shot noise**: under the
standing 2-D HPPP hypotheses (`lam_b > 0`, `r₀ > 0`), the exterior power-law shot noise at
$\alpha = 2$ is not almost surely finite. -/
theorem not_ae_exteriorPowerLawShotNoise_alpha_two_lt_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {M : Ω → Measure (EuclideanSpace ℝ (Fin 2) × ℝ)} {lam_b r₀ : ℝ}
    (hM : TauCeti.Probability.IsPoissonRandomMeasure P M
      ((hpppIntensity lam_b).prod (expMeasure 1)))
    (hlam : 0 < lam_b) (hr₀ : 0 < r₀) :
    ¬ (∀ᵐ ω ∂P, exteriorPowerLawShotNoise M r₀ 2 ω < ⊤) := by
  intro hlt
  have htop := ae_exteriorPowerLawShotNoise_alpha_two_eq_top hM hlam hr₀
  have hfalse : ∀ᵐ ω ∂P, False := by
    filter_upwards [hlt, htop] with ω h1 h2
    exact h1.ne h2
  let _ : IsProbabilityMeasure P := hM.isProbabilityMeasure
  simp [ae_iff] at hfalse

end Papers.arxiv_2103_02450

end
