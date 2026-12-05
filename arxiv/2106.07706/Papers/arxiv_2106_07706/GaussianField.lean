module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Uniform
public import Papers.arxiv_2106_07706.SpectralSampling
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.RandomMatrix.SpectralConcentration
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Exponential.Quantile
import TauCeti.Probability.Distributions.Gamma.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Uniform.Support

/-!
# Parameterized Normalized Gaussian Spectral Random Field

This module formalizes the uncertain spectrum parameter domains and product probability laws,
the Rayleigh amplitude transformation and its density and moments, the spectral synthesis
construction of the normalized Gaussian scalar random field `G^ν(·; S)`, the two-dimensional
Box–Muller theorem, and the Gaussian, strict/wide-sense homogeneity, mean-square continuity,
correlation, and dimensionless/physical spectral measure properties of `G^ν(·; S)` for
Christian Soize, *Stochastic elliptic operators defined by non-gaussian random fields with
uncertain spectrum* (`arXiv:2106.07706v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07706.wMinFromK`, `Papers.arxiv_2106_07706.wMaxFromK`,
  `Papers.arxiv_2106_07706.isCompact_paramSpaceW`,
  `Papers.arxiv_2106_07706.isCompact_paramSpaceS`,
  `Papers.arxiv_2106_07706.isCompact_paramSpacePhi`,
  `Papers.arxiv_2106_07706.map_spectrumParam_eq_prod`,
  `Papers.arxiv_2106_07706.support_map_spectrumParam_eq_paramSpaceS`:
  spectral support parameter bounds, compactness of parameter domains, and product-measure law and
  topological support of `S = (W, [Y])`.
* `Papers.arxiv_2106_07706.ae_rayleighAmplitude_pos`,
  `Papers.arxiv_2106_07706.ae_mem_paramSpaceZ`,
  `Papers.arxiv_2106_07706.ae_mem_paramSpacePhi`,
  `Papers.arxiv_2106_07706.hasLaw_sq_rayleighAmplitude_expMeasure`,
  `Papers.arxiv_2106_07706.map_rayleighAmplitude_eq_withDensity`,
  `Papers.arxiv_2106_07706.integral_rayleighAmplitude`,
  `Papers.arxiv_2106_07706.integral_sq_rayleighAmplitude`,
  `Papers.arxiv_2106_07706.integral_pow_four_rayleighAmplitude`,
  `Papers.arxiv_2106_07706.integrable_pow_rayleighAmplitude`,
  `Papers.arxiv_2106_07706.gaussianSpectralField`:
  Rayleigh amplitude law, explicit density, exact moments, and parameterized Gaussian spectral
  random field `G^ν(x; S)`.
* `Papers.arxiv_2106_07706.hasLaw_boxMuller_prod_gaussianReal`,
  `Papers.arxiv_2106_07706.discretizedCorrelation`,
  `Papers.arxiv_2106_07706.isGaussianScalarField_gaussianSpectralField`,
  `Papers.arxiv_2106_07706.isNormalizedScalarField_gaussianSpectralField`,
  `Papers.arxiv_2106_07706.integral_mul_gaussianSpectralField_eq_discretizedCorrelation`,
  `Papers.arxiv_2106_07706.isWideSenseHomogeneousScalar_gaussianSpectralField`,
  `Papers.arxiv_2106_07706.isStrictlyHomogeneousScalar_gaussianSpectralField`,
  `Papers.arxiv_2106_07706.isMeanSquareContinuousScalar_gaussianSpectralField`,
  `Papers.arxiv_2106_07706.discretizedCorrelation_eq_integral_perturbedDimensionlessMeasure`,
  `Papers.arxiv_2106_07706.perturbedPhysicalSpectralMeasure`,
  `Papers.arxiv_2106_07706.gaussianSpectralField_properties`:
  two-dimensional Box–Muller Gaussianity, normalized moments, spatial correlation, wide-sense and
  strict stationarity, mean-square continuity, and dimensionless/physical spectral measure
  representations.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 711–774):
  `\label{definition:5}`, `\label{eq:eq39}`.

## Formalization Notes

* In `arXiv:2106.07706v1`, the concluding note in the proof of `\label{proposition:3}` (lines
  771–773) writes the physical-wavenumber discretized spectral measure as
  `∑_β s̃_β^Δ(w, [y]) δ_{k_β}` with `s̃_β^Δ(w, [y]) = χ̃_β^Δ([y]) ∏_{j=1}³ (π / w_j)`. Because
  Dirac point masses push forward under `k_j = (π / w_j) τ_j` without a Lebesgue Jacobian factor,
  the exact pushforward spectral measure (`perturbedPhysicalSpectralMeasure`) has unmodified point
  weights `χ̃_β^Δ([y])` of total mass `1`, whereas multiplying the point weights by
  `∏_{j=1}³ (π / w_j)` yields total mass `∏_{j=1}³ (π / w_j)` (`π³ ≠ 1` at `w_j = 1`, proved in
  `jacobianWeightedSpectralMeasure_univ_ne_one_unit`). See `README.md#formalization-notes`.
-/

public section
noncomputable section
namespace Papers.arxiv_2106_07706

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

/-! ### 1. Spectrum Parameter Bounds, Compactness, and Product Measure Support -/

/-- Lower spatial-scale parameter bound `w_j^min = π / K_j^max` associated with upper wavenumber
cutoff `K_j^max`. -/
def wMinFromK (Kmax : Fin 3 → ℝ) (j : Fin 3) : ℝ := Real.pi / Kmax j

theorem wMinFromK_def (Kmax : Fin 3 → ℝ) (j : Fin 3) : wMinFromK Kmax j = Real.pi / Kmax j := by
  unfold wMinFromK; rfl

@[simp] theorem wMinFromK_apply (Kmax : Fin 3 → ℝ) (j : Fin 3) :
    wMinFromK Kmax j = Real.pi / Kmax j := by unfold wMinFromK; rfl

/-- Upper spatial-scale parameter bound `w_j^max = π / K_j^min` associated with lower wavenumber
cutoff `K_j^min`. -/
def wMaxFromK (Kmin : Fin 3 → ℝ) (j : Fin 3) : ℝ := Real.pi / Kmin j

theorem wMaxFromK_def (Kmin : Fin 3 → ℝ) (j : Fin 3) : wMaxFromK Kmin j = Real.pi / Kmin j := by
  unfold wMaxFromK; rfl

@[simp] theorem wMaxFromK_apply (Kmin : Fin 3 → ℝ) (j : Fin 3) :
    wMaxFromK Kmin j = Real.pi / Kmin j := by unfold wMaxFromK; rfl

/-- Strict positivity and ordering `0 < w_j^min < w_j^max` when `0 < K_j^min < K_j^max`. -/
theorem wMinFromK_pos_and_lt_wMaxFromK {Kmin Kmax : Fin 3 → ℝ} {j : Fin 3}
    (hmin : 0 < Kmin j) (hlt : Kmin j < Kmax j) :
    0 < wMinFromK Kmax j ∧ wMinFromK Kmax j < wMaxFromK Kmin j :=
  ⟨div_pos Real.pi_pos (hmin.trans hlt), div_lt_div_of_pos_left Real.pi_pos hmin hlt⟩

/-- For wavenumbers `K_j ∈ [K_j^min, K_j^max]` with `0 < K_j^min`, the rescaled vector
`(π / K_j)_{j=1..3}` belongs to `paramSpaceW (wMinFromK Kmax) (wMaxFromK Kmin)`. -/
theorem pi_div_mem_paramSpaceW {Kmin Kmax K : Fin 3 → ℝ}
    (hmin : ∀ j : Fin 3, 0 < Kmin j) (hK : ∀ j : Fin 3, K j ∈ Icc (Kmin j) (Kmax j)) :
    (WithLp.toLp 2 fun j : Fin 3 ↦ Real.pi / K j) ∈
      paramSpaceW (wMinFromK Kmax) (wMaxFromK Kmin) := by
  rw [mem_paramSpaceW_iff]; intro j
  have hKj_pos : 0 < K j := lt_of_lt_of_le (hmin j) (hK j).1
  simp only [wMinFromK_apply, wMaxFromK_apply, mem_Icc]
  exact ⟨div_le_div_of_nonneg_left Real.pi_pos.le hKj_pos (hK j).2,
    div_le_div_of_nonneg_left Real.pi_pos.le (hmin j) (hK j).1⟩

/-- The spatial-scale parameter box `𝒞_w` is compact in `ℝ³`. -/
theorem isCompact_paramSpaceW (wMin wMax : Fin 3 → ℝ) : IsCompact (paramSpaceW wMin wMax) := by
  have hbox : IsCompact (Set.pi Set.univ fun j : Fin 3 ↦ Icc (wMin j) (wMax j)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : (EuclideanSpace.equiv (Fin 3) ℝ).symm ''
      (Set.pi Set.univ fun j : Fin 3 ↦ Icc (wMin j) (wMax j)) = paramSpaceW wMin wMax := by
    ext w; simp only [mem_image, mem_univ_pi, mem_paramSpaceW_iff]
    exact ⟨fun ⟨u, hu, h⟩ j ↦ h ▸ hu j, fun hw ↦ ⟨w.ofLp, hw, rfl⟩⟩
  exact himg ▸ hbox.image (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

private def matrixPiHomeomorph (νh : ℕ) : (Fin 3 → Fin νh → ℝ) ≃ₜ Matrix (Fin 3) (Fin νh) ℝ where
  toFun := Matrix.of
  invFun M i j := M i j
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private theorem isCompact_paramSpaceY_aux (νh : ℕ) : IsCompact (paramSpaceY νh) := by
  have hbox : IsCompact
      (Set.pi Set.univ fun _ : Fin 3 ↦ Set.pi Set.univ fun _ : Fin νh ↦ Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have himg : matrixPiHomeomorph νh ''
      (Set.pi Set.univ fun _ : Fin 3 ↦ Set.pi Set.univ fun _ : Fin νh ↦ Icc (0 : ℝ) 1) =
      paramSpaceY νh := by
    ext y; simp only [mem_image, mem_univ_pi, mem_paramSpaceY_iff]
    exact ⟨fun ⟨u, hu, h⟩ j b ↦ h ▸ hu j b, fun hy ↦ ⟨fun j b ↦ y j b, hy, rfl⟩⟩
  exact himg ▸ hbox.image (matrixPiHomeomorph νh).continuous

/-- The joint spectrum parameter space `𝒞_S = 𝒞_w × 𝒞_y` is compact. -/
theorem isCompact_paramSpaceS (νh : ℕ) (wMin wMax : Fin 3 → ℝ) :
    IsCompact (paramSpaceS νh wMin wMax) := by
  rw [paramSpaceS_def]
  exact (isCompact_paramSpaceW wMin wMax).prod (isCompact_paramSpaceY_aux νh)

/-- The phase parameter cube `𝒞_φ = [0, 2π]^ℬ` is compact. -/
theorem isCompact_paramSpacePhi (νh : ℕ) : IsCompact (paramSpacePhi νh) := by
  have hset : paramSpacePhi νh =
      Set.pi Set.univ fun _ : SpectralGrid νh ↦ Icc (0 : ℝ) (2 * Real.pi) := by
    ext φ; rw [mem_paramSpacePhi_iff, mem_univ_pi]
  exact hset ▸ isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Topological support of a product measure equals the Cartesian product of the marginal
supports. -/
theorem support_prod_eq {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] :
    (μ.prod ν).support = μ.support ×ˢ ν.support := by
  ext ⟨x, y⟩
  simp only [Measure.support_eq_forall_isOpen, Set.mem_ofPred_eq, mem_prod]
  refine ⟨fun h ↦ ⟨fun U hxU hU ↦ ?_, fun V hyV hV ↦ ?_⟩, fun ⟨hx, hy⟩ W hW_mem hW_open ↦ ?_⟩
  · have hpos := h (U ×ˢ Set.univ) ⟨hxU, trivial⟩ (hU.prod isOpen_univ)
    rw [Measure.prod_prod] at hpos
    exact pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp (pos_iff_ne_zero.mp hpos)).1
  · have hpos := h (Set.univ ×ˢ V) ⟨trivial, hyV⟩ (isOpen_univ.prod hV)
    rw [Measure.prod_prod] at hpos
    exact pos_iff_ne_zero.mpr (mul_ne_zero_iff.mp (pos_iff_ne_zero.mp hpos)).2
  · obtain ⟨U, V, hU, hV, hxU, hyV, hsub⟩ := isOpen_prod_iff.mp hW_open x y hW_mem
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (pos_iff_ne_zero.mp (hx U hxU hU)) (pos_iff_ne_zero.mp (hy V hyV hV))

/-- Product-measure law `P_S = P_W ⊗ P_{[Y]}` for independent random spectrum parameters `W` and
`[Y]`. -/
theorem map_spectrumParam_eq_prod {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsFiniteMeasure P] {W : Θ → Space3} {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hW : AEMeasurable W P) (hY : AEMeasurable Y P) (hIndep : W ⟂ᵢ[P] Y) :
    P.map (fun ω ↦ (W ω, Y ω)) = (P.map W).prod (P.map Y) :=
  hIndep.map_prod_eq_prod_map_map hW hY

/-- When `W ⟂ᵢ[P] [Y]` have marginal supports `𝒞_w` and `𝒞_y`, the joint law of `S = (W, [Y])` has
topological support `𝒞_S = 𝒞_w × 𝒞_y` and concentrates almost surely on `𝒞_S`. -/
theorem support_map_spectrumParam_eq_paramSpaceS {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsFiniteMeasure P] {wMin wMax : Fin 3 → ℝ}
    {W : Θ → Space3} {Y : Θ → Matrix (Fin 3) (Fin νh) ℝ}
    (hW : AEMeasurable W P) (hY : AEMeasurable Y P) (hIndep : W ⟂ᵢ[P] Y)
    (hSuppW : (P.map W).support = paramSpaceW wMin wMax)
    (hSuppY : (P.map Y).support = paramSpaceY νh) :
    (P.map (fun ω ↦ (W ω, Y ω))).support = paramSpaceS νh wMin wMax ∧
      (∀ᵐ ω ∂P, (W ω, Y ω) ∈ paramSpaceS νh wMin wMax) := by
  have : IsFiniteMeasure (P.map Y) := Measure.isFiniteMeasure_map P Y
  have : SecondCountableTopology (Matrix (Fin 3) (Fin νh) ℝ) :=
    (matrixPiHomeomorph νh).symm.secondCountableTopology
  have hsupp : (P.map (fun ω ↦ (W ω, Y ω))).support = paramSpaceS νh wMin wMax := by
    rw [map_spectrumParam_eq_prod hW hY hIndep, support_prod_eq, hSuppW, hSuppY, paramSpaceS_def]
  refine ⟨hsupp, ae_of_ae_map (hW.prodMk hY) ?_⟩
  rw [← hsupp]
  exact Measure.support_mem_ae

/-! ### 2. Rayleigh Amplitude Law, Moments, and Gaussian Spectral Field -/

/-- A random variable uniform on `[a, b]` has law `TauCeti.Probability.uniformMeasure a b`. -/
theorem hasLaw_uniformMeasure_of_isUniform_Icc {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {X : Θ → ℝ} {a b : ℝ} (hX : pdf.IsUniform X (Icc a b) P) :
    HasLaw X (TauCeti.Probability.uniformMeasure a b) P := by
  have hcond : ProbabilityTheory.cond (volume : Measure ℝ) (Icc a b) =
      TauCeti.Probability.uniformMeasure a b := by
    rw [ProbabilityTheory.cond, TauCeti.Probability.uniformMeasure_eq_smul, Real.volume_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
  simpa only [pdf.IsUniform, hcond] using hX

private lemma ae_mem_Ioo_of_isUniform_Icc {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {X : Θ → ℝ} {a b : ℝ} (hab : a < b) (hX : pdf.IsUniform X (Icc a b) P) :
    ∀ᵐ ω ∂P, X ω ∈ Ioo a b := by
  have hlaw := hasLaw_uniformMeasure_of_isUniform_Icc hX
  have hae : ∀ᵐ x ∂TauCeti.Probability.uniformMeasure a b, x ∈ Ioo a b := by
    rw [ae_iff, TauCeti.Probability.uniformMeasure_apply]
    have hnull : {x : ℝ | x ∉ Ioo a b} ∩ Ioc a b = {b} := by
      ext x; simp only [Set.mem_ofPred_eq, mem_inter_iff, mem_Ioo, mem_Ioc, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ le_antisymm h3 (not_lt.mp fun hlt ↦ h1 ⟨h2, hlt⟩),
        fun h ↦ by subst h; exact ⟨fun h2 ↦ h2.2.false, hab, le_rfl⟩⟩
    rw [hnull, Real.volume_singleton, mul_zero]
  exact (ae_map_iff hlaw.aemeasurable isOpen_Ioo.measurableSet).mp (hlaw.map_eq.symm ▸ hae)

/-- For `Ψ` uniform on `[0, 1]`, the Rayleigh amplitude `√(-log Ψ)` is almost surely positive. -/
theorem ae_rayleighAmplitude_pos {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) :
    ∀ᵐ ω ∂P, 0 < rayleighAmplitude (Ψ ω) := by
  filter_upwards [ae_mem_Ioo_of_isUniform_Icc zero_lt_one hΨ] with ω hω
  rw [rayleighAmplitude_apply]
  exact Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg hω.1 hω.2))

/-- A family of `Uniform[0, 1]` variables maps almost surely into the positive amplitude cone `𝒞_z`
under `rayleighAmplitude`. -/
theorem ae_mem_paramSpaceZ {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : SpectralGrid νh → Θ → ℝ} (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P) :
    ∀ᵐ ω ∂P, (fun β ↦ rayleighAmplitude (Ψ β ω)) ∈ paramSpaceZ νh := by
  simp_rw [mem_paramSpaceZ_iff]
  exact ae_all_iff.mpr fun β ↦ ae_rayleighAmplitude_pos (hΨ β)

/-- A family of `Uniform[0, 2π]` variables takes values almost surely in the phase cube `𝒞_φ`. -/
theorem ae_mem_paramSpacePhi {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Φ : SpectralGrid νh → Θ → ℝ} (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    ∀ᵐ ω ∂P, (fun β ↦ Φ β ω) ∈ paramSpacePhi νh := by
  simp_rw [mem_paramSpacePhi_iff]
  refine ae_all_iff.mpr fun β ↦ ?_
  filter_upwards [ae_mem_Ioo_of_isUniform_Icc (by positivity) (hΦ β)] with ω hω
  exact Ioo_subset_Icc_self hω

private theorem map_neg_log_uniformMeasure_zero_one :
    (TauCeti.Probability.uniformMeasure 0 1).map (fun u : ℝ ↦ -Real.log u) = expMeasure 1 := by
  have h1 : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Ioo (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul, Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
  have hsub : (volume.restrict (Ioo (0 : ℝ) 1)).map (fun u : ℝ ↦ 1 - u) =
      volume.restrict (Ioo (0 : ℝ) 1) := by
    ext A hA
    rw [Measure.map_apply (by fun_prop) hA, Measure.restrict_apply hA,
      Measure.restrict_apply ((by fun_prop : Measurable fun u : ℝ ↦ 1 - u) hA)]
    have hpre : (fun u : ℝ ↦ 1 - u) ⁻¹' A ∩ Ioo (0 : ℝ) 1 =
        (fun u : ℝ ↦ 1 - u) ⁻¹' (A ∩ Ioo (0 : ℝ) 1) := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      exact ⟨fun ⟨huA, hu0, hu1⟩ ↦ ⟨huA, by linarith, by linarith⟩,
        fun ⟨huA, hu0, hu1⟩ ↦ ⟨huA, by linarith, by linarith⟩⟩
    have hmp : MeasurePreserving (fun u : ℝ ↦ 1 - u) volume volume := by
      convert (measurePreserving_add_left (volume : Measure ℝ) 1).comp
        (Measure.measurePreserving_neg (volume : Measure ℝ)) using 1
      ext u; simp [Function.comp_apply]; ring
    rw [hpre, hmp.measure_preimage (hA.inter isOpen_Ioo.measurableSet).nullMeasurableSet]
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hquant : ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1),
      -Real.log (1 - u) = (expMeasure 1).quantile u := by
    filter_upwards [ae_restrict_mem isOpen_Ioo.measurableSet] with u hu
    rw [TauCeti.Probability.quantile_expMeasure one_pos hu, div_one]
  rw [h1, ← hsub, Measure.map_map (by fun_prop) (by fun_prop), Function.comp_def,
    Measure.map_congr hquant, Measure.map_quantile_volume_Ioo (expMeasure 1)]

/-- For `Ψ` uniform on `[0, 1]`, `(rayleighAmplitude (Ψ ω))² = -log (Ψ ω)` has the unit-rate
exponential law `expMeasure 1`. -/
theorem hasLaw_sq_rayleighAmplitude_expMeasure {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) :
    HasLaw (fun ω ↦ (rayleighAmplitude (Ψ ω)) ^ 2) (expMeasure 1) P := by
  have hneg : HasLaw (fun ω ↦ -Real.log (Ψ ω)) (expMeasure 1) P :=
    HasLaw.fun_comp (Y := fun u : ℝ ↦ -Real.log u)
      ⟨(by fun_prop : Measurable fun u : ℝ ↦ -Real.log u).aemeasurable,
        map_neg_log_uniformMeasure_zero_one⟩ (hasLaw_uniformMeasure_of_isUniform_Icc hΨ)
  refine hneg.congr ?_
  filter_upwards [ae_mem_Ioo_of_isUniform_Icc zero_lt_one hΨ] with ω hω
  rw [rayleighAmplitude_apply, Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2.le))]

/-- Explicit Rayleigh probability density `2 z exp(-z²)` on `(0, +∞)` of `rayleighAmplitude ∘ Ψ`
when `Ψ` is uniform on `[0, 1]`. -/
theorem map_rayleighAmplitude_eq_withDensity {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) :
    P.map (rayleighAmplitude ∘ Ψ) =
      (volume.restrict (Ioi 0)).withDensity
        (fun z ↦ ENNReal.ofReal (2 * z * Real.exp (-z ^ 2))) := by
  have hexp := hasLaw_sq_rayleighAmplitude_expMeasure hΨ
  have hsqrt : HasLaw (fun ω ↦ √((rayleighAmplitude (Ψ ω)) ^ 2))
      ((expMeasure 1).map Real.sqrt) P :=
    HasLaw.fun_comp ⟨measurable_id.sqrt.aemeasurable, rfl⟩ hexp
  have hcongr : (fun ω ↦ rayleighAmplitude (Ψ ω)) =ᵐ[P]
      fun ω ↦ √((rayleighAmplitude (Ψ ω)) ^ 2) := by
    filter_upwards [ae_rayleighAmplitude_pos hΨ] with ω hω
    exact (Real.sqrt_sq hω.le).symm
  have hlaw := hsqrt.congr hcongr
  rw [Function.comp_def, hlaw.map_eq, show expMeasure 1 = gammaMeasure 1 1 from rfl,
    TauCeti.Probability.map_sqrt_gammaMeasure 1 1]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (_ : 0 < z)
  congr 1
  norm_num [Real.Gamma_one]

/-- Every natural-power moment `E{Z^k}` of `Z = rayleighAmplitude ∘ Ψ` is integrable when `Ψ` is
uniform on `[0, 1]`. -/
theorem integrable_pow_rayleighAmplitude {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) (k : ℕ) :
    Integrable (fun ω ↦ (rayleighAmplitude (Ψ ω)) ^ k) P := by
  have hexp := hasLaw_sq_rayleighAmplitude_expMeasure hΨ
  have hrpow : Integrable (fun x : ℝ ↦ x ^ ((k : ℝ) / 2)) (expMeasure 1) := by
    rw [TauCeti.Probability.integrable_rpow_expMeasure_iff one_pos]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  refine (hexp.integrable_fun_comp hrpow).congr ?_
  filter_upwards [ae_rayleighAmplitude_pos hΨ] with ω hω
  rw [← Real.rpow_natCast (rayleighAmplitude (Ψ ω)) 2, ← Real.rpow_mul hω.le]
  push_cast
  rw [mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]

/-- First moment `E{Z} = √π / 2` of `Z = rayleighAmplitude ∘ Ψ` for `Ψ ~ Uniform[0, 1]`. -/
theorem integral_rayleighAmplitude {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) :
    ∫ ω, rayleighAmplitude (Ψ ω) ∂P = √Real.pi / 2 := by
  have hexp := hasLaw_sq_rayleighAmplitude_expMeasure hΨ
  have hae : (fun ω ↦ rayleighAmplitude (Ψ ω)) =ᵐ[P]
      fun ω ↦ ((rayleighAmplitude (Ψ ω)) ^ 2) ^ ((1 : ℝ) / 2) := by
    filter_upwards [ae_rayleighAmplitude_pos hΨ] with ω hω
    rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hω.le]
  have hc := hexp.integral_comp (f := fun x : ℝ ↦ x ^ ((1 : ℝ) / 2))
    (measurable_id.pow_const _).aestronglyMeasurable
  simp only [Function.comp_def] at hc
  rw [integral_congr_ae hae, hc, TauCeti.Probability.integral_rpow_expMeasure one_pos (by norm_num),
    Real.one_rpow, div_one, show (1 : ℝ) + 1 / 2 = 1 / 2 + 1 by ring,
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  ring

/-- Second moment `E{Z²} = 1` of `Z = rayleighAmplitude ∘ Ψ` for `Ψ ~ Uniform[0, 1]`. -/
theorem integral_sq_rayleighAmplitude {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) :
    ∫ ω, (rayleighAmplitude (Ψ ω)) ^ 2 ∂P = 1 := by
  rw [(hasLaw_sq_rayleighAmplitude_expMeasure hΨ).integral_eq,
    TauCeti.Probability.integral_id_expMeasure one_pos, inv_one]

/-- Fourth moment `E{Z⁴} = 2` of `Z = rayleighAmplitude ∘ Ψ` for `Ψ ~ Uniform[0, 1]`. -/
theorem integral_pow_four_rayleighAmplitude {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) :
    ∫ ω, (rayleighAmplitude (Ψ ω)) ^ 4 ∂P = 2 := by
  have hexp := hasLaw_sq_rayleighAmplitude_expMeasure hΨ
  have hc := hexp.integral_comp (f := fun x : ℝ ↦ x ^ 2) (continuous_pow 2).aestronglyMeasurable
  simp only [Function.comp_def] at hc
  rw [show (fun ω ↦ (rayleighAmplitude (Ψ ω)) ^ 4) =
      fun ω ↦ ((rayleighAmplitude (Ψ ω)) ^ 2) ^ 2 by ext ω; ring,
    hc, TauCeti.Probability.integral_sq_expMeasure one_pos]
  norm_num

/-- Parameterized scalar Gaussian spectral random field `G^ν(x; S) = g^ν(x; S, Z, Φ)`. -/
def gaussianSpectralField {νh : ℕ} {Θ : Type*} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Z Φ : SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) : ℝ :=
  gaussianSynthesisMap χ q x S (fun β ↦ Z β ω) (fun β ↦ Φ β ω)

theorem gaussianSpectralField_def {νh : ℕ} {Θ : Type*} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Z Φ : SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    gaussianSpectralField χ q S Z Φ x ω =
      gaussianSynthesisMap χ q x S (fun β ↦ Z β ω) (fun β ↦ Φ β ω) := by
  unfold gaussianSpectralField; rfl

@[simp] theorem gaussianSpectralField_apply {νh : ℕ} {Θ : Type*} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Z Φ : SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    gaussianSpectralField χ q S Z Φ x ω =
      gaussianSynthesisMap χ q x S (fun β ↦ Z β ω) (fun β ↦ Φ β ω) := by
  unfold gaussianSpectralField; rfl

/-! ### 3. Two-Dimensional Box–Muller Transform and Properties of `G^ν(·; S)` -/

private lemma hasLaw_sqrt_two_rayleighAmplitude {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P) :
    HasLaw (fun ω ↦ √2 * rayleighAmplitude (Ψ ω))
      ((volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)))
      P := by
  have hexp := hasLaw_sq_rayleighAmplitude_expMeasure hΨ
  have hchi : HasLaw (fun ω ↦ 2 * (rayleighAmplitude (Ψ ω)) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 2) P := by
    refine HasLaw.fun_comp ⟨(measurable_id.const_mul 2).aemeasurable, ?_⟩ hexp
    rw [TauCeti.Probability.expMeasure_map_const_mul zero_lt_two,
      TauCeti.Probability.chiSquaredMeasure_two]
  have hsqrt : HasLaw (fun ω ↦ √(2 * (rayleighAmplitude (Ψ ω)) ^ 2))
      ((TauCeti.Probability.chiSquaredMeasure 2).map Real.sqrt) P :=
    HasLaw.fun_comp ⟨measurable_id.sqrt.aemeasurable, rfl⟩ hchi
  have hcongr : (fun ω ↦ √2 * rayleighAmplitude (Ψ ω)) =ᵐ[P]
      fun ω ↦ √(2 * (rayleighAmplitude (Ψ ω)) ^ 2) := by
    filter_upwards [ae_rayleighAmplitude_pos hΨ] with ω hω
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_sq hω.le]
  have hlaw := hsqrt.congr hcongr
  refine ⟨hlaw.aemeasurable, hlaw.map_eq.trans ?_⟩
  rw [TauCeti.Probability.map_sqrt_chiSquaredMeasure two_pos]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (_ : 0 < r)
  congr 1
  rw [show (2 : ℝ) / 2 = 1 by norm_num, sub_self, Real.rpow_zero, Real.Gamma_one, div_one,
    one_mul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]

private lemma hasLaw_sub_pi_of_isUniform_two_pi {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Φ : Θ → ℝ} (hΦ : pdf.IsUniform Φ (Icc 0 (2 * Real.pi)) P) :
    HasLaw (fun ω ↦ Φ ω - Real.pi)
      ((ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioo (-Real.pi) Real.pi)) P := by
  refine HasLaw.fun_comp (Y := fun x : ℝ ↦ x - Real.pi)
    ⟨(by fun_prop : Measurable fun x : ℝ ↦ x - Real.pi).aemeasurable, ?_⟩
    (hasLaw_uniformMeasure_of_isUniform_Icc hΦ)
  rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, Measure.map_smul _ (by fun_prop),
    Measure.restrict_congr_set MeasureTheory.Ioo_ae_eq_Ioc.symm]
  congr 1; ext A hA
  rw [Measure.map_apply (by fun_prop) hA, Measure.restrict_apply hA,
    Measure.restrict_apply ((by fun_prop : Measurable fun x : ℝ ↦ x - Real.pi) hA)]
  have hpre : (fun x : ℝ ↦ x - Real.pi) ⁻¹' A ∩ Ioo 0 (2 * Real.pi) =
      (fun x : ℝ ↦ x - Real.pi) ⁻¹' (A ∩ Ioo (-Real.pi) Real.pi) := by
    ext x; simp only [mem_inter_iff, mem_preimage, mem_Ioo]
    exact ⟨fun ⟨hxA, hx0, hx2⟩ ↦ ⟨hxA, by linarith, by linarith⟩,
      fun ⟨hxA, hx1, hx2⟩ ↦ ⟨hxA, by linarith, by linarith⟩⟩
  have hmp : MeasurePreserving (fun x : ℝ ↦ x - Real.pi) volume volume := by
    simpa [sub_eq_add_neg] using measurePreserving_add_right (volume : Measure ℝ) (-Real.pi)
  rw [hpre, hmp.measure_preimage (hA.inter isOpen_Ioo.measurableSet).nullMeasurableSet]

private lemma gaussianReal_prod_apply {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)) A =
      ∫⁻ p : ℝ × ℝ, gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 * A.indicator 1 p := by
  rw [Measure.prod_apply hA, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  have hsec : ∀ x : ℝ, (volume.withDensity (gaussianPDF 0 1)) (Prod.mk x ⁻¹' A) =
      ∫⁻ y : ℝ, gaussianPDF 0 1 y * A.indicator 1 (x, y) := fun x ↦ by
    rw [withDensity_apply _ (measurable_prodMk_left hA),
      ← lintegral_indicator (measurable_prodMk_left hA)]
    refine lintegral_congr fun y ↦ ?_
    by_cases hxy : (x, y) ∈ A <;> simp [hxy]
  simp_rw [hsec]
  have hg : Measurable fun x : ℝ ↦ ∫⁻ y : ℝ, gaussianPDF 0 1 y * A.indicator 1 (x, y) :=
    Measurable.lintegral_prod_right'
      (((measurable_gaussianPDF 0 1).comp measurable_snd).mul (measurable_const.indicator hA))
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1) hg]
  have hmeas2 : Measurable fun p : ℝ × ℝ ↦
      gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 * A.indicator 1 p :=
    (((measurable_gaussianPDF 0 1).comp measurable_fst).mul
      ((measurable_gaussianPDF 0 1).comp measurable_snd)).mul (measurable_const.indicator hA)
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from Measure.volume_eq_prod ℝ ℝ,
    lintegral_prod _ hmeas2.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  dsimp only [Pi.mul_apply]
  have hm : Measurable fun y : ℝ ↦ gaussianPDF 0 1 y * A.indicator 1 (x, y) :=
    (measurable_gaussianPDF 0 1).mul
      ((measurable_const.indicator hA).comp (measurable_const.prodMk measurable_id))
  rw [← lintegral_const_mul _ hm]
  exact lintegral_congr fun y ↦ by rw [mul_assoc]

/-- Two-dimensional Box–Muller transform: if `Ψ ~ Uniform[0, 1]`, `Φ ~ Uniform[0, 2π]`, and
`Ψ ⟂ᵢ[P] Φ`, then `(√2 √(-log Ψ) cos Φ, -√2 √(-log Ψ) sin Φ)` has the standard planar Gaussian
product law `N(0, 1) ⊗ N(0, 1)`. -/
theorem hasLaw_boxMuller_prod_gaussianReal {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ Φ : Θ → ℝ} (hΨ : pdf.IsUniform Ψ (Icc 0 1) P)
    (hΦ : pdf.IsUniform Φ (Icc 0 (2 * Real.pi)) P) (hIndep : Ψ ⟂ᵢ[P] Φ) :
    HasLaw (fun ω ↦
        (√2 * rayleighAmplitude (Ψ ω) * Real.cos (Φ ω),
          -√2 * rayleighAmplitude (Ψ ω) * Real.sin (Φ ω)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := by
  have hProbP : IsProbabilityMeasure P :=
    hΨ.isProbabilityMeasure (by simp [Real.volume_Icc]) (by simp [Real.volume_Icc])
  let μR : Measure ℝ :=
    (volume.restrict (Ioi 0)).withDensity fun r ↦ ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2))
  let μΘ : Measure ℝ :=
    (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioo (-Real.pi) Real.pi)
  have hR := hasLaw_sqrt_two_rayleighAmplitude hΨ
  have hΘ := hasLaw_sub_pi_of_isUniform_two_pi hΦ
  have hmr : Measurable fun u : ℝ ↦ √2 * rayleighAmplitude u := by
    simp_rw [rayleighAmplitude_apply]
    exact measurable_const.mul (measurable_id.sqrt.comp (measurable_neg.comp Real.measurable_log))
  have hIndepRΘ : (fun ω ↦ √2 * rayleighAmplitude (Ψ ω)) ⟂ᵢ[P] (fun ω ↦ Φ ω - Real.pi) :=
    hIndep.comp hmr (by fun_prop : Measurable fun x : ℝ ↦ x - Real.pi)
  have hProd : HasLaw (fun ω ↦ (√2 * rayleighAmplitude (Ψ ω), Φ ω - Real.pi)) (μR.prod μΘ) P :=
    ⟨hR.aemeasurable.prodMk hΘ.aemeasurable,
      (hIndepRΘ.map_prod_eq_prod_map_map hR.aemeasurable hΘ.aemeasurable).trans
        (by rw [hR.map_eq, hΘ.map_eq])⟩
  have : IsProbabilityMeasure μΘ := hΘ.isProbabilityMeasure_iff.mp hProbP
  have hPolarMap : (μR.prod μΘ).map polarCoord.symm =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    ext A hA
    rw [Measure.map_apply continuous_polarCoord_symm.measurable hA]
    let B : Set (ℝ × ℝ) := polarCoord.symm ⁻¹' A
    have hB : MeasurableSet B := continuous_polarCoord_symm.measurable hA
    have hLHS : (μR.prod μΘ) B =
        ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          (gaussianPDF 0 1 (polarCoord.symm p).1 *
            gaussianPDF 0 1 (polarCoord.symm p).2 * A.indicator 1 (polarCoord.symm p)) := by
      rw [Measure.prod_apply hB]
      have h1 : ∀ r : ℝ, μΘ (Prod.mk r ⁻¹' B) =
          (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi, B.indicator 1 (r, θ) := fun r ↦ by
        simp only [μΘ, smul_apply, smul_eq_mul]; congr 1
        rw [← lintegral_indicator_one (measurable_prodMk_left hB)]
        refine setLIntegral_congr_fun isOpen_Ioo.measurableSet fun θ _ ↦ ?_
        by_cases hmem : (r, θ) ∈ B <;> simp [hmem]
      simp_rw [h1]; dsimp only [μR]
      have hg1 : Measurable fun r : ℝ ↦ ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) := by fun_prop
      have hg2 : Measurable fun r : ℝ ↦
          (ENNReal.ofReal (2 * Real.pi))⁻¹ *
            ∫⁻ θ in Ioo (-Real.pi) Real.pi, B.indicator 1 (r, θ) :=
        measurable_const.mul (Measurable.lintegral_prod_right' (measurable_const.indicator hB))
      rw [lintegral_withDensity_eq_lintegral_mul _ hg1 hg2]
      dsimp only [Pi.mul_apply]
      have h2 : ∀ r : ℝ,
          ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) *
              ((ENNReal.ofReal (2 * Real.pi))⁻¹ *
                ∫⁻ θ in Ioo (-Real.pi) Real.pi, B.indicator 1 (r, θ)) =
            ∫⁻ θ in Ioo (-Real.pi) Real.pi,
              ENNReal.ofReal (r * Real.exp (-r ^ 2 / 2)) *
                (ENNReal.ofReal (2 * Real.pi))⁻¹ * B.indicator 1 (r, θ) := fun r ↦ by
        have hmB : Measurable fun θ : ℝ ↦ B.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r, θ) :=
          (measurable_const.indicator hB).comp (measurable_const.prodMk measurable_id)
        rw [← mul_assoc, ← lintegral_const_mul _ hmB]
      simp_rw [h2]
      have hmeas_ind : Measurable fun p : ℝ × ℝ ↦
          ENNReal.ofReal (p.1 * Real.exp (-p.1 ^ 2 / 2)) *
            (ENNReal.ofReal (2 * Real.pi))⁻¹ * B.indicator 1 p :=
        ((measurable_fst.mul (Real.measurable_exp.comp
          ((measurable_fst.pow_const 2).neg.div_const 2))).ennreal_ofReal.mul
          measurable_const).mul (measurable_const.indicator hB)
      rw [← lintegral_prod _ hmeas_ind.aemeasurable, Measure.prod_restrict,
        show Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi = polarCoord.target from rfl]
      refine setLIntegral_congr_fun (measurableSet_Ioi.prod isOpen_Ioo.measurableSet)
        fun ⟨r, θ⟩ ⟨(hr : 0 < r), _⟩ ↦ ?_
      dsimp only [B]; rw [smul_eq_mul, ← mul_assoc]; congr 1
      simp only [polarCoord_symm_apply, gaussianPDF, gaussianPDFReal_def, NNReal.coe_one,
        mul_one, sub_zero]
      rw [← ENNReal.ofReal_inv_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr.le]
      congr 1
      have hsq_pi : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
      have hexp_sum : Real.exp (-((r * Real.cos θ) ^ 2 / 2)) *
          Real.exp (-((r * Real.sin θ) ^ 2 / 2)) = Real.exp (-r ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1
        linear_combination -(r ^ 2 / 2) * Real.cos_sq_add_sin_sq θ
      rw [← hsq_pi, ← hexp_sum]; ring
    rw [hLHS, gaussianReal_prod_apply hA]
    exact lintegral_comp_polarCoord_symm fun p ↦
      gaussianPDF 0 1 p.1 * gaussianPDF 0 1 p.2 * A.indicator 1 p
  let flipX : ℝ × ℝ → ℝ × ℝ := fun p ↦ (-p.1, p.2)
  have hFlipMap : ((gaussianReal 0 1).prod (gaussianReal 0 1)).map flipX =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
    have hmap := (Measure.map_prod_map (gaussianReal 0 1) (gaussianReal 0 1)
      measurable_neg measurable_id).symm
    have hneg0 : (gaussianReal 0 1).map (fun x : ℝ ↦ -x) = gaussianReal 0 1 := by
      simpa using gaussianReal_map_neg (μ := 0) (v := 1)
    simpa [flipX, Prod.map_def, hneg0] using hmap
  have hComp : HasLaw ((flipX ∘ polarCoord.symm) ∘ fun ω ↦
      (√2 * rayleighAmplitude (Ψ ω), Φ ω - Real.pi))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := by
    refine HasLaw.comp ⟨(by fun_prop : Measurable (flipX ∘ polarCoord.symm)).aemeasurable, ?_⟩
      hProd
    rw [← Measure.map_map (by fun_prop) continuous_polarCoord_symm.measurable, hPolarMap, hFlipMap]
  refine hComp.congr (Eventually.of_forall fun ω ↦ ?_)
  ext <;> simp only [Function.comp_apply, flipX, polarCoord_symm_apply]
  · rw [Real.cos_sub_pi]; ring
  · rw [Real.sin_sub_pi]; ring

private def rotPlaneEquiv (α : ℝ) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := WithLp.toLp 2 (fun i ↦
    if i = 0 then Real.cos α * x 0 + Real.sin α * x 1
    else -Real.sin α * x 0 + Real.cos α * x 1)
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring
  invFun x := WithLp.toLp 2 (fun i ↦
    if i = 0 then Real.cos α * x 0 - Real.sin α * x 1
    else Real.sin α * x 0 + Real.cos α * x 1)
  left_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x 0 * Real.cos_sq_add_sin_sq α
    · linear_combination x 1 * Real.cos_sq_add_sin_sq α
  right_inv x := by
    ext i; fin_cases i <;> simp
    · linear_combination x 0 * Real.cos_sq_add_sin_sq α
    · linear_combination x 1 * Real.cos_sq_add_sin_sq α
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Real.norm_eq_abs, sq_abs]
    change (Real.cos α * x 0 + Real.sin α * x 1) ^ 2 +
      (-Real.sin α * x 0 + Real.cos α * x 1) ^ 2 = x 0 ^ 2 + x 1 ^ 2
    linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq α

private lemma map_rot2D_gaussianReal_prod (α : ℝ) :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : ℝ × ℝ ↦
          (Real.cos α * p.1 + Real.sin α * p.2, -Real.sin α * p.1 + Real.cos α * p.2)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ (ℝ × ℝ) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph.toMeasurableEquiv.trans
      MeasurableEquiv.finTwoArrow
  have he_mp : MeasurePreserving e volume volume :=
    (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
  let w : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ := fun x ↦
    gaussianPDF 0 1 (x 0) * gaussianPDF 0 1 (x 1)
  have hw_rot : ∀ x, w ((rotPlaneEquiv α).symm x) = w x := fun x ↦ by
    have hnorm : ‖(rotPlaneEquiv α).symm x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [LinearIsometryEquiv.norm_map]
    have hsum : ((rotPlaneEquiv α).symm x 0) ^ 2 + ((rotPlaneEquiv α).symm x 1) ^ 2 =
        x 0 ^ 2 + x 1 ^ 2 := by
      simpa only [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hnorm
    dsimp only [w, gaussianPDF]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _),
      ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 _)]
    congr 1
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero]
    have hexp : Real.exp (-(((rotPlaneEquiv α).symm x 0) ^ 2 / 2)) *
          Real.exp (-(((rotPlaneEquiv α).symm x 1) ^ 2 / 2)) =
        Real.exp (-(x 0 ^ 2 / 2)) * Real.exp (-(x 1 ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith
    have hm1 : (√(2 * Real.pi))⁻¹ * Real.exp (-(((rotPlaneEquiv α).symm x 0) ^ 2 / 2)) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(((rotPlaneEquiv α).symm x 1) ^ 2 / 2))) =
        (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ *
          (Real.exp (-(((rotPlaneEquiv α).symm x 0) ^ 2 / 2)) *
            Real.exp (-(((rotPlaneEquiv α).symm x 1) ^ 2 / 2))) := by ring
    have hm2 : (√(2 * Real.pi))⁻¹ * Real.exp (-(x 0 ^ 2 / 2)) *
        ((√(2 * Real.pi))⁻¹ * Real.exp (-(x 1 ^ 2 / 2))) =
        (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ *
          (Real.exp (-(x 0 ^ 2 / 2)) * Real.exp (-(x 1 ^ 2 / 2))) := by ring
    simp only [neg_div] at hm1 hm2 hexp ⊢
    rw [hm1, hexp, ← hm2]
  have hprod_eq : (gaussianReal 0 1).prod (gaussianReal 0 1) = (volume.withDensity w).map e := by
    rw [MeasurableEquiv.map_withDensity e volume w, he_mp.map_eq]
    ext A hA
    rw [gaussianReal_prod_apply hA, withDensity_apply _ hA, ← lintegral_indicator hA]
    refine lintegral_congr fun ⟨u, v⟩ ↦ ?_
    by_cases huv : (u, v) ∈ A <;> simp [huv, w, e]
  let rotR2 : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (Real.cos α * p.1 + Real.sin α * p.2, -Real.sin α * p.1 + Real.cos α * p.2)
  have hcomm : rotR2 ∘ e = e ∘ rotPlaneEquiv α := by ext x <;> simp [rotR2, e, rotPlaneEquiv]
  have hrot_inv : (volume.withDensity w).map (rotPlaneEquiv α) = volume.withDensity w := by
    have h1 := MeasurableEquiv.map_withDensity
      (rotPlaneEquiv α).toHomeomorph.toMeasurableEquiv volume w
    have hmp : (volume : Measure (EuclideanSpace ℝ (Fin 2))).map
        (rotPlaneEquiv α).toHomeomorph.toMeasurableEquiv = volume :=
      (rotPlaneEquiv α).measurePreserving.map_eq
    rw [hmp] at h1
    simpa [hw_rot] using h1
  change ((gaussianReal 0 1).prod (gaussianReal 0 1)).map rotR2 = _
  rw [hprod_eq, Measure.map_map (by fun_prop) e.measurable, hcomm,
    ← Measure.map_map e.measurable (rotPlaneEquiv α).continuous.measurable, hrot_inv]

private def boxMullerPair {Θ : Type*} (ψ φ : Θ → ℝ) (ω : Θ) : ℝ × ℝ :=
  (√2 * rayleighAmplitude (ψ ω) * Real.cos (φ ω),
    -√2 * rayleighAmplitude (ψ ω) * Real.sin (φ ω))

private lemma iIndepFun_boxMullerPair {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {Ψ Φ : SpectralGrid νh → Θ → ℝ} (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    iIndepFun (fun β ↦ boxMullerPair (Ψ β) (Φ β)) P ∧
      ∀ β, HasLaw (boxMullerPair (Ψ β) (Φ β)) ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have hmeas : ∀ k : SpectralGrid νh ⊕ SpectralGrid νh, AEMeasurable (Sum.elim Ψ Φ k) P := by
    rintro (β | β)
    · exact (hΨ β).aemeasurable
    · exact (hΦ β).aemeasurable
  let S : SpectralGrid νh → Finset (SpectralGrid νh ⊕ SpectralGrid νh) :=
    fun β ↦ {Sum.inl β, Sum.inr β}
  have hdisj : Pairwise (Function.onFun Disjoint S) := by
    intro β₁ β₂ hne
    simp [Function.onFun, S, hne.symm]
  have hgrp := iIndepFun.finsets_comp hmeas hIndep S hdisj
  let g : ∀ β : SpectralGrid νh, (S β → ℝ) → ℝ × ℝ := fun β u ↦
    let ψ := u ⟨Sum.inl β, by simp [S]⟩
    let φ := u ⟨Sum.inr β, by simp [S]⟩
    (√2 * rayleighAmplitude ψ * Real.cos φ, -√2 * rayleighAmplitude ψ * Real.sin φ)
  have hg_meas : ∀ β, Measurable (g β) := fun β ↦ by
    dsimp only [g]
    have hm1 : Measurable fun u : S β → ℝ ↦ u ⟨Sum.inl β, by simp [S]⟩ := measurable_pi_apply _
    have hm2 : Measurable fun u : S β → ℝ ↦ u ⟨Sum.inr β, by simp [S]⟩ := measurable_pi_apply _
    have hmr : Measurable fun u : S β → ℝ ↦ rayleighAmplitude (u ⟨Sum.inl β, by simp [S]⟩) := by
      simp_rw [rayleighAmplitude_apply]
      exact measurable_id.sqrt.comp (measurable_neg.comp (Real.measurable_log.comp hm1))
    exact ((measurable_const.mul hmr).mul (Real.continuous_cos.measurable.comp hm2)).prodMk
      ((measurable_const.neg.mul hmr).mul (Real.continuous_sin.measurable.comp hm2))
  refine ⟨hgrp.comp g hg_meas, fun β ↦ hasLaw_boxMuller_prod_gaussianReal (hΨ β) (hΦ β) ?_⟩
  exact hIndep.indepFun (i := Sum.inl β) (j := Sum.inr β) Sum.inl_ne_inr

private lemma gaussianSpectralField_eq_sum_boxMullerPair {νh : ℕ} {Θ : Type*}
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (Ψ Φ : SpectralGrid νh → Θ → ℝ) (x : Space3) (ω : Θ) :
    gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω =
      ∑ β : SpectralGrid νh,
        √(perturbedSampleWeight χ q S.2 β) *
          (Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j) *
              (boxMullerPair (Ψ β) (Φ β) ω).1 +
            Real.sin (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j) *
              (boxMullerPair (Ψ β) (Φ β) ω).2) := by
  rw [gaussianSpectralField_apply, gaussianSynthesisMap_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Real.sqrt_mul zero_le_two, Real.cos_add]
  dsimp only [boxMullerPair]; ring

private lemma hasLaw_linear_gaussianReal_prod {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {UV : Θ → ℝ × ℝ} (hUV : HasLaw UV ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    (a b : ℝ) :
    HasLaw (fun ω ↦ a * (UV ω).1 + b * (UV ω).2)
      (gaussianReal 0 (⟨a ^ 2 + b ^ 2, by positivity⟩ : ℝ≥0)) P := by
  have hf : HasLaw Prod.fst (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨measurable_fst.aemeasurable, by simp [Measure.map_fst_prod]⟩
  have hs : HasLaw Prod.snd (gaussianReal 0 1) ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
  have h1 : HasLaw (fun p : ℝ × ℝ ↦ a * p.1) (gaussianReal 0 (NNReal.mk (a ^ 2) (sq_nonneg a)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa using gaussianReal_const_mul hf a
  have h2 : HasLaw (fun p : ℝ × ℝ ↦ b * p.2) (gaussianReal 0 (NNReal.mk (b ^ 2) (sq_nonneg b)))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
    simpa using gaussianReal_const_mul hs b
  have hind : (fun p : ℝ × ℝ ↦ a * p.1) ⟂ᵢ[(gaussianReal 0 1).prod (gaussianReal 0 1)]
      (fun p : ℝ × ℝ ↦ b * p.2) :=
    indepFun_prod (X := fun u : ℝ ↦ a * u) (Y := fun v : ℝ ↦ b * v) (by fun_prop) (by fun_prop)
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  refine HasLaw.fun_comp (Y := fun p : ℝ × ℝ ↦ a * p.1 + b * p.2)
    ⟨(by fun_prop : Measurable fun p : ℝ × ℝ ↦ a * p.1 + b * p.2).aemeasurable, ?_⟩ hUV
  rw [show (fun p : ℝ × ℝ ↦ a * p.1 + b * p.2) = (fun p : ℝ × ℝ ↦ a * p.1) + fun p ↦ b * p.2
      from rfl, hmap, zero_add]
  rfl

private lemma hasLaw_finsetSum_gaussianReal {ι Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    [IsProbabilityMeasure P] {W : ι → Θ → ℝ} {v : ι → ℝ≥0} (hIndep : iIndepFun W P)
    (hLaw : ∀ i, HasLaw (W i) (gaussianReal 0 (v i)) P) (s : Finset ι) :
    HasLaw (fun ω ↦ ∑ i ∈ s, W i ω) (gaussianReal 0 (∑ i ∈ s, v i)) P := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty, gaussianReal_zero_var]
    exact ⟨aemeasurable_const, Measure.map_const P 0 |>.trans (by simp)⟩
  | insert i₀ s' hi₀ ih =>
    have hsum_s' : (fun ω ↦ ∑ j ∈ s', W j ω) = ∑ j ∈ s', W j := by ext ω; simp
    have hind_sum : (fun ω ↦ ∑ j ∈ s', W j ω) ⟂ᵢ[P] W i₀ := by
      rw [hsum_s']
      exact hIndep.indepFun_finsetSum_of_notMem₀ (fun i ↦ (hLaw i).aemeasurable) hi₀
    have hsum_fn : (fun ω ↦ ∑ i ∈ insert i₀ s', W i ω) =
        ((fun ω ↦ ∑ j ∈ s', W j ω) + W i₀) := by ext ω; simp [Finset.sum_insert hi₀, add_comm]
    have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_sum ih (hLaw i₀)
    refine ⟨hsum_fn ▸ ih.aemeasurable.add (hLaw i₀).aemeasurable, ?_⟩
    rw [hsum_fn, hmap, zero_add, Finset.sum_insert hi₀, add_comm (v i₀)]

/-- Joint Gaussianity of the parameterized spectral random field `G^ν(·; S)` built from `2ν`
mutually independent `Uniform[0, 1]` and `Uniform[0, 2π]` variables. -/
theorem isGaussianScalarField_gaussianSpectralField {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    IsGaussianScalarField P
      (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  rcases iIndepFun_boxMullerPair hIndep hΨ hΦ with ⟨hBMIndep, hBMLaw⟩
  rw [isGaussianScalarField_iff]
  intro k pts c
  let a : SpectralGrid νh → ℝ := fun β ↦
    ∑ r : Fin k, c r * √(perturbedSampleWeight χ q S.2 β) *
      Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * pts r j)
  let b : SpectralGrid νh → ℝ := fun β ↦
    ∑ r : Fin k, c r * √(perturbedSampleWeight χ q S.2 β) *
      Real.sin (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * pts r j)
  let W : SpectralGrid νh → Θ → ℝ := fun β ω ↦
    a β * (boxMullerPair (Ψ β) (Φ β) ω).1 + b β * (boxMullerPair (Ψ β) (Φ β) ω).2
  have hWIndep : iIndepFun W P :=
    hBMIndep.comp (fun β p ↦ a β * p.1 + b β * p.2) fun _ ↦ by fun_prop
  have hWLaw : ∀ β, HasLaw (W β)
      (gaussianReal 0 (⟨a β ^ 2 + b β ^ 2, by positivity⟩ : ℝ≥0)) P :=
    fun β ↦ hasLaw_linear_gaussianReal_prod (hBMLaw β) (a β) (b β)
  refine ⟨0, ∑ β : SpectralGrid νh, (⟨a β ^ 2 + b β ^ 2, by positivity⟩ : ℝ≥0), ?_⟩
  refine (hasLaw_finsetSum_gaussianReal hWIndep hWLaw Finset.univ).congr
    (Eventually.of_forall fun ω ↦ ?_)
  dsimp only [W, a, b]
  simp_rw [gaussianSpectralField_eq_sum_boxMullerPair, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun β _ ↦ by ring

/-- Discretized spatial correlation function
`ρ_G^ν(ζ; S) = ∑_{β ∈ ℬ} χ̃_β^Δ([y]) cos(∑_{j=1}³ (π / w_j) τ_{β_j} ζ_j)`. -/
def discretizedCorrelation (νh : ℕ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ζ : Space3) : ℝ :=
  ∑ β : SpectralGrid νh,
    perturbedSampleWeight χ q S.2 β *
      Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * ζ j)

theorem discretizedCorrelation_def (νh : ℕ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ζ : Space3) :
    discretizedCorrelation νh χ q S ζ =
      ∑ β : SpectralGrid νh,
        perturbedSampleWeight χ q S.2 β *
          Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * ζ j) := by
  unfold discretizedCorrelation; rfl

@[simp] theorem discretizedCorrelation_apply (νh : ℕ) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ζ : Space3) :
    discretizedCorrelation νh χ q S ζ =
      ∑ β : SpectralGrid νh,
        perturbedSampleWeight χ q S.2 β *
          Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * ζ j) := by
  unfold discretizedCorrelation; rfl

private lemma perturbedSampleWeight_nonneg_aux {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (y : Matrix (Fin 3) (Fin νh) ℝ) (β : SpectralGrid νh) :
    0 ≤ perturbedSampleWeight χ q y β := by
  rw [perturbedSampleWeight_def]
  exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma sum_perturbedSampleWeight_eq_one_aux {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) {y : Matrix (Fin 3) (Fin νh) ℝ}
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2) :
    ∑ β : SpectralGrid νh, perturbedSampleWeight χ q y β = 1 := by
  simp_rw [perturbedSampleWeight_def, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hAmp.ne'

/-- Second-order square-integrability `MemLp (G^ν(x; S)) 2 P` at every point `x ∈ ℝ³`. -/
theorem isSecondOrderScalarField_gaussianSpectralField {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    IsSecondOrderScalarField P
      (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) := by
  rw [isSecondOrderScalarField_iff]; intro x
  have hG := isGaussianScalarField_gaussianSpectralField χ q S hIndep hΨ hΦ
  rw [isGaussianScalarField_iff] at hG
  rcases hG 1 (fun _ ↦ x) (fun _ ↦ 1) with ⟨m, v, hLaw⟩
  have hEq : (fun ω ↦ ∑ _r : Fin 1, (1 : ℝ) *
      gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω) =
      gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x := by ext ω; simp
  rw [hEq] at hLaw
  exact hLaw.memLp (memLp_id_gaussianReal' 2 (by norm_num))

/-- Zero-mean property `E{G^ν(x; S)} = 0` for all `x ∈ ℝ³`. -/
theorem integral_gaussianSpectralField_eq_zero {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) (x : Space3) :
    ∫ ω, gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω ∂P = 0 := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  rcases iIndepFun_boxMullerPair hIndep hΨ hΦ with ⟨hBMIndep, hBMLaw⟩
  let a : SpectralGrid νh → ℝ := fun β ↦ √(perturbedSampleWeight χ q S.2 β) *
    Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j)
  let b : SpectralGrid νh → ℝ := fun β ↦ √(perturbedSampleWeight χ q S.2 β) *
    Real.sin (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * x j)
  let W : SpectralGrid νh → Θ → ℝ := fun β ω ↦
    a β * (boxMullerPair (Ψ β) (Φ β) ω).1 + b β * (boxMullerPair (Ψ β) (Φ β) ω).2
  have hWIndep : iIndepFun W P :=
    hBMIndep.comp (fun β p ↦ a β * p.1 + b β * p.2) fun _ ↦ by fun_prop
  have hWLaw : ∀ β, HasLaw (W β)
      (gaussianReal 0 (⟨a β ^ 2 + b β ^ 2, by positivity⟩ : ℝ≥0)) P :=
    fun β ↦ hasLaw_linear_gaussianReal_prod (hBMLaw β) (a β) (b β)
  have hSum := hasLaw_finsetSum_gaussianReal hWIndep hWLaw Finset.univ
  have hEq : (fun ω ↦ gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω) =
      fun ω ↦ ∑ β : SpectralGrid νh, W β ω := by
    ext ω; rw [gaussianSpectralField_eq_sum_boxMullerPair]
    exact Finset.sum_congr rfl fun β _ ↦ by dsimp only [W, a, b]; ring
  rw [hEq, hSum.integral_eq, integral_id_gaussianReal]

private lemma bilinear_integral_gaussianReal_prod {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    {UV : Θ → ℝ × ℝ} (hUV : HasLaw UV ((gaussianReal 0 1).prod (gaussianReal 0 1)) P)
    (a₁ b₁ a₂ b₂ : ℝ) :
    MemLp (fun ω ↦ a₁ * (UV ω).1 + b₁ * (UV ω).2) 2 P ∧
      ∫ ω, (a₁ * (UV ω).1 + b₁ * (UV ω).2) * (a₂ * (UV ω).1 + b₂ * (UV ω).2) ∂P =
        a₁ * a₂ + b₁ * b₂ := by
  have hLp1 : MemLp (fun ω ↦ a₁ * (UV ω).1 + b₁ * (UV ω).2) 2 P :=
    (hasLaw_linear_gaussianReal_prod hUV a₁ b₁).memLp (memLp_id_gaussianReal' 2 (by norm_num))
  refine ⟨hLp1, ?_⟩
  let f : ℝ × ℝ → ℝ := fun p ↦ (a₁ * p.1 + b₁ * p.2) * (a₂ * p.1 + b₂ * p.2)
  have hf_meas : AEStronglyMeasurable f ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    (by fun_prop : Continuous f).aestronglyMeasurable
  rw [show (fun ω ↦ (a₁ * (UV ω).1 + b₁ * (UV ω).2) * (a₂ * (UV ω).1 + b₂ * (UV ω).2)) =
      f ∘ UV from rfl, hUV.integral_comp hf_meas]
  have hf_int : Integrable f ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ((hasLaw_linear_gaussianReal_prod
      (HasLaw.id (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))) a₁ b₁).memLp
      (memLp_id_gaussianReal' 2 (by norm_num))).integrable_mul
    ((hasLaw_linear_gaussianReal_prod
      (HasLaw.id (μ := (gaussianReal 0 1).prod (gaussianReal 0 1))) a₂ b₂).memLp
      (memLp_id_gaussianReal' 2 (by norm_num)))
  rw [integral_prod f hf_int]
  have hsq : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hm : ∫ x : ℝ, x ∂gaussianReal 0 1 = 0 := integral_id_gaussianReal
  have hid_lp : MemLp (fun x : ℝ ↦ x) 2 (gaussianReal 0 1) :=
    memLp_id_gaussianReal' 2 (by norm_num)
  have h_inner : ∀ u : ℝ, ∫ v : ℝ, f (u, v) ∂gaussianReal 0 1 =
      a₁ * a₂ * u ^ 2 + (a₁ * b₂ + b₁ * a₂) * u * (∫ v : ℝ, v ∂gaussianReal 0 1) +
        b₁ * b₂ * ∫ v : ℝ, v ^ 2 ∂gaussianReal 0 1 := fun u ↦ by
    have hexp : (fun v : ℝ ↦ f (u, v)) = fun v ↦
        (a₁ * a₂ * u ^ 2 + (a₁ * b₂ + b₁ * a₂) * u * v) + b₁ * b₂ * v ^ 2 := by
      ext v; dsimp only [f]; ring
    have hi1 : Integrable (fun v : ℝ ↦ a₁ * a₂ * u ^ 2 + (a₁ * b₂ + b₁ * a₂) * u * v)
        (gaussianReal 0 1) :=
      (integrable_const _).add ((hid_lp.integrable one_le_two).const_mul _)
    rw [hexp, integral_add hi1 (hid_lp.integrable_sq.const_mul _),
      integral_add (integrable_const _) ((hid_lp.integrable one_le_two).const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul]
  simp_rw [h_inner, hm, hsq, mul_zero, add_zero, mul_one]
  rw [integral_add (hid_lp.integrable_sq.const_mul _) (integrable_const _),
    integral_const_mul, hsq, integral_const, probReal_univ, one_smul, mul_one]

/-- Spatial two-point correlation identity
`E{G^ν(x + ζ; S) G^ν(x; S)} = discretizedCorrelation νh χ q S ζ`. -/
theorem integral_mul_gaussianSpectralField_eq_discretizedCorrelation {νh : ℕ} {Θ : Type*}
    [MeasurableSpace Θ] {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) (x ζ : Space3) :
    ∫ ω, gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ (x + ζ) ω *
        gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω ∂P =
      discretizedCorrelation νh χ q S ζ := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  rcases iIndepFun_boxMullerPair hIndep hΨ hΦ with ⟨hBMIndep, hBMLaw⟩
  let θFn : SpectralGrid νh → Space3 → ℝ := fun β y ↦
    ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * y j
  let W₁ : SpectralGrid νh → Θ → ℝ := fun β ω ↦
    √(perturbedSampleWeight χ q S.2 β) * Real.cos (θFn β (x + ζ)) *
        (boxMullerPair (Ψ β) (Φ β) ω).1 +
      √(perturbedSampleWeight χ q S.2 β) * Real.sin (θFn β (x + ζ)) *
        (boxMullerPair (Ψ β) (Φ β) ω).2
  let W₂ : SpectralGrid νh → Θ → ℝ := fun β ω ↦
    √(perturbedSampleWeight χ q S.2 β) * Real.cos (θFn β x) *
        (boxMullerPair (Ψ β) (Φ β) ω).1 +
      √(perturbedSampleWeight χ q S.2 β) * Real.sin (θFn β x) *
        (boxMullerPair (Ψ β) (Φ β) ω).2
  have hLp₁ : ∀ β, MemLp (W₁ β) 2 P :=
    fun β ↦ (bilinear_integral_gaussianReal_prod (hBMLaw β) _ _ 0 0).1
  have hLp₂ : ∀ β, MemLp (W₂ β) 2 P :=
    fun β ↦ (bilinear_integral_gaussianReal_prod (hBMLaw β) _ _ 0 0).1
  have hMean₁ : ∀ β, ∫ ω, W₁ β ω ∂P = 0 := fun β ↦
    (hasLaw_linear_gaussianReal_prod (hBMLaw β)
      (√(perturbedSampleWeight χ q S.2 β) * Real.cos (θFn β (x + ζ)))
      (√(perturbedSampleWeight χ q S.2 β) * Real.sin (θFn β (x + ζ)))).integral_eq.trans
      integral_id_gaussianReal
  have hExpand : (fun ω ↦
      gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ (x + ζ) ω *
        gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω) =
      fun ω ↦ ∑ p : SpectralGrid νh × SpectralGrid νh, W₁ p.1 ω * W₂ p.2 ω := by
    ext ω
    rw [gaussianSpectralField_eq_sum_boxMullerPair, gaussianSpectralField_eq_sum_boxMullerPair,
      Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β₂ _ ↦ by dsimp only [W₁, W₂, θFn]; ring
  rw [hExpand, integral_finsetSum _ fun p _ ↦ (hLp₁ p.1).integrable_mul (hLp₂ p.2),
    Fintype.sum_prod_type, discretizedCorrelation_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Finset.sum_eq_single β]
  · rw [(bilinear_integral_gaussianReal_prod (hBMLaw β) _ _ _ _).2]
    have hw_sq := Real.mul_self_sqrt (perturbedSampleWeight_nonneg_aux χ q S.2 β)
    have htrig : Real.cos (θFn β (x + ζ)) * Real.cos (θFn β x) +
        Real.sin (θFn β (x + ζ)) * Real.sin (θFn β x) = Real.cos (θFn β ζ) := by
      rw [← Real.cos_sub]; congr 1; dsimp only [θFn]; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.add_apply]; ring
    calc √(perturbedSampleWeight χ q S.2 β) * Real.cos (θFn β (x + ζ)) *
            (√(perturbedSampleWeight χ q S.2 β) * Real.cos (θFn β x)) +
          √(perturbedSampleWeight χ q S.2 β) * Real.sin (θFn β (x + ζ)) *
            (√(perturbedSampleWeight χ q S.2 β) * Real.sin (θFn β x))
        = (√(perturbedSampleWeight χ q S.2 β) * √(perturbedSampleWeight χ q S.2 β)) *
            (Real.cos (θFn β (x + ζ)) * Real.cos (θFn β x) +
              Real.sin (θFn β (x + ζ)) * Real.sin (θFn β x)) := by ring
      _ = perturbedSampleWeight χ q S.2 β * Real.cos (θFn β ζ) := by rw [hw_sq, htrig]
  · intro β₂ _ hne
    let φ₁ : ℝ × ℝ → ℝ := fun p ↦
      √(perturbedSampleWeight χ q S.2 β) * Real.cos (θFn β (x + ζ)) * p.1 +
        √(perturbedSampleWeight χ q S.2 β) * Real.sin (θFn β (x + ζ)) * p.2
    let φ₂ : ℝ × ℝ → ℝ := fun p ↦
      √(perturbedSampleWeight χ q S.2 β₂) * Real.cos (θFn β₂ x) * p.1 +
        √(perturbedSampleWeight χ q S.2 β₂) * Real.sin (θFn β₂ x) * p.2
    have hind_pair : W₁ β ⟂ᵢ[P] W₂ β₂ :=
      (hBMIndep.indepFun (Ne.symm hne)).comp
        (by dsimp only [φ₁]; fun_prop : Measurable φ₁)
        (by dsimp only [φ₂]; fun_prop : Measurable φ₂)
    rw [hind_pair.integral_fun_mul_eq_mul_integral (hLp₁ β).aestronglyMeasurable
      (hLp₂ β₂).aestronglyMeasurable, hMean₁ β, zero_mul]
  · intro hnot; exact absurd (Finset.mem_univ β) hnot

/-- Normalization `E{G^ν(x; S)} = 0` and `E{G^ν(x; S)²} = 1` for all `x ∈ ℝ³` whenever the
squared spectral amplitudes have positive sum. -/
theorem isNormalizedScalarField_gaussianSpectralField {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : SpectralGrid νh → Θ → ℝ} (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    IsNormalizedScalarField P
      (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) := by
  rw [isNormalizedScalarField_iff]; intro x
  refine ⟨integral_gaussianSpectralField_eq_zero χ q S hIndep hΨ hΦ x, ?_⟩
  have hcorr := integral_mul_gaussianSpectralField_eq_discretizedCorrelation χ q S hIndep hΨ hΦ x 0
  simp only [add_zero, sq] at hcorr ⊢
  rw [hcorr, discretizedCorrelation_def]
  simp only [PiLp.zero_apply, mul_zero, Finset.sum_const_zero, Real.cos_zero, mul_one]
  exact sum_perturbedSampleWeight_eq_one_aux χ q hAmp

/-- Wide-sense homogeneity (second-order stationarity) of `G^ν(·; S)` on `ℝ³`. -/
theorem isWideSenseHomogeneousScalar_gaussianSpectralField {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    IsWideSenseHomogeneousScalar P
      (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) := by
  rw [isWideSenseHomogeneousScalar_iff]
  exact ⟨isSecondOrderScalarField_gaussianSpectralField χ q S hIndep hΨ hΦ,
    ⟨0, integral_gaussianSpectralField_eq_zero χ q S hIndep hΨ hΦ⟩,
    ⟨discretizedCorrelation νh χ q S,
      integral_mul_gaussianSpectralField_eq_discretizedCorrelation χ q S hIndep hΨ hΦ⟩⟩

/-- Strict stationarity (shift invariance of all finite-dimensional marginal laws) of `G^ν(·; S)`
on `ℝ³`. -/
theorem isStrictlyHomogeneousScalar_gaussianSpectralField {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    IsStrictlyHomogeneousScalar P
      (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  rcases iIndepFun_boxMullerPair hIndep hΨ hΦ with ⟨hBMIndep, hBMLaw⟩
  rw [isStrictlyHomogeneousScalar_iff]; intro k pts ζ
  let rotβ : SpectralGrid νh → ℝ × ℝ → ℝ × ℝ := fun β p ↦
    let α := ∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * ζ j
    (Real.cos α * p.1 + Real.sin α * p.2, -Real.sin α * p.1 + Real.cos α * p.2)
  have hrot_meas : ∀ β, Measurable (rotβ β) := fun _ ↦ by dsimp only [rotβ]; fun_prop
  have hBM_pi : HasLaw (fun ω β ↦ boxMullerPair (Ψ β) (Φ β) ω)
      (Measure.pi fun _ : SpectralGrid νh ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (iIndepFun_iff_hasLaw_pi_pi hBMLaw).mp hBMIndep
  have hRotIndep : iIndepFun (fun β ↦ rotβ β ∘ boxMullerPair (Ψ β) (Φ β)) P :=
    hBMIndep.comp rotβ hrot_meas
  have hRotLaw : ∀ β, HasLaw (rotβ β ∘ boxMullerPair (Ψ β) (Φ β))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := fun β ↦
    HasLaw.comp ⟨(hrot_meas β).aemeasurable, map_rot2D_gaussianReal_prod _⟩ (hBMLaw β)
  have hRot_pi : HasLaw (fun ω β ↦ rotβ β (boxMullerPair (Ψ β) (Φ β) ω))
      (Measure.pi fun _ : SpectralGrid νh ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)) P :=
    (iIndepFun_iff_hasLaw_pi_pi hRotLaw).mp hRotIndep
  let evalF : (SpectralGrid νh → ℝ × ℝ) → (Fin k → ℝ) := fun uv r ↦
    ∑ β : SpectralGrid νh, √(perturbedSampleWeight χ q S.2 β) *
      (Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * pts r j) * (uv β).1 +
        Real.sin (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * pts r j) * (uv β).2)
  have heval_meas : Measurable evalF :=
    measurable_pi_iff.mpr fun _ ↦ Finset.measurable_sum _ fun β _ ↦
      measurable_const.mul
        ((measurable_const.mul (measurable_fst.comp (measurable_pi_apply β))).add
          (measurable_const.mul (measurable_snd.comp (measurable_pi_apply β))))
  have h1 : (fun ω (r : Fin k) ↦
      gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ (pts r) ω) =
      evalF ∘ fun ω β ↦ boxMullerPair (Ψ β) (Φ β) ω := by
    ext ω r; exact gaussianSpectralField_eq_sum_boxMullerPair χ q S Ψ Φ (pts r) ω
  have h2 : (fun ω (r : Fin k) ↦
      gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ (pts r + ζ) ω) =
      evalF ∘ fun ω β ↦ rotβ β (boxMullerPair (Ψ β) (Φ β) ω) := by
    ext ω r; rw [gaussianSpectralField_eq_sum_boxMullerPair]
    dsimp only [Function.comp_apply, evalF, rotβ]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hadd_θ : (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * (pts r + ζ) j) =
        (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * pts r j) +
          (∑ j : Fin 3, (Real.pi / S.1 j) * unitGridCoord νh (β j) * ζ j) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by simp only [PiLp.add_apply]; ring
    rw [hadd_θ, Real.cos_add, Real.sin_add]; ring
  have hLaw1 := HasLaw.comp (Y := evalF) ⟨heval_meas.aemeasurable, rfl⟩ hBM_pi
  have hLaw2 := HasLaw.comp (Y := evalF) ⟨heval_meas.aemeasurable, rfl⟩ hRot_pi
  rw [h1, h2, hLaw2.map_eq, hLaw1.map_eq]

/-- Mean-square continuity of `G^ν(·; S)` on `ℝ³`. -/
theorem isMeanSquareContinuousScalar_gaussianSpectralField {νh : ℕ} {Θ : Type*}
    [MeasurableSpace Θ] {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) {Ψ Φ : SpectralGrid νh → Θ → ℝ}
    (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    IsMeanSquareContinuousScalar P
      (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) := by
  rw [isMeanSquareContinuousScalar_iff]; intro x
  have hSec := (isSecondOrderScalarField_gaussianSpectralField χ q S hIndep hΨ hΦ)
  rw [isSecondOrderScalarField_iff] at hSec
  have hId : ∀ y : Space3,
      ∫ ω, (gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ y ω -
          gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω) ^ 2 ∂P =
        2 * discretizedCorrelation νh χ q S 0 -
          2 * discretizedCorrelation νh χ q S (y - x) := fun y ↦ by
    let Gy := gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ y
    let Gx := gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x
    have hexp : (fun ω ↦ (Gy ω - Gx ω) ^ 2) =
        fun ω ↦ (Gy ω * Gy ω + Gx ω * Gx ω) - 2 * (Gy ω * Gx ω) := by ext ω; ring
    have hyy : Integrable (fun ω ↦ Gy ω * Gy ω) P := (hSec y).integrable_mul (hSec y)
    have hxx : Integrable (fun ω ↦ Gx ω * Gx ω) P := (hSec x).integrable_mul (hSec x)
    have hyx : Integrable (fun ω ↦ Gy ω * Gx ω) P := (hSec y).integrable_mul (hSec x)
    have cyy := integral_mul_gaussianSpectralField_eq_discretizedCorrelation χ q S hIndep hΨ hΦ y 0
    have cxx := integral_mul_gaussianSpectralField_eq_discretizedCorrelation χ q S hIndep hΨ hΦ x 0
    have cyx :=
      integral_mul_gaussianSpectralField_eq_discretizedCorrelation χ q S hIndep hΨ hΦ x (y - x)
    simp only [add_zero, add_sub_cancel] at cyy cxx cyx
    rw [hexp, integral_sub (hyy.fun_add hxx) (hyx.const_mul 2), integral_add hyy hxx,
      integral_const_mul]
    dsimp only [Gy, Gx]; rw [cyy, cxx, cyx]; ring
  simp_rw [hId]
  have hContCorr : Continuous (discretizedCorrelation νh χ q S) := by
    rw [funext (discretizedCorrelation_def νh χ q S)]; fun_prop
  have hlim : Tendsto (fun y : Space3 ↦
      2 * discretizedCorrelation νh χ q S 0 - 2 * discretizedCorrelation νh χ q S (y - x))
      (𝓝 x) (𝓝 (2 * discretizedCorrelation νh χ q S 0 -
        2 * discretizedCorrelation νh χ q S (x - x))) :=
    tendsto_const_nhds.sub
      ((hContCorr.tendsto (x - x)).comp (continuous_id.sub continuous_const |>.tendsto x)
        |>.const_mul 2)
  simpa only [sub_self] using hlim

private lemma integral_sum_smul_dirac {ι : Type*} (s : Finset ι) (w : ι → ℝ≥0) (pt : ι → Space3)
    (f : Space3 → ℝ) :
    ∫ τ, f τ ∂(∑ i ∈ s, (w i) • diracFiniteMeasure (pt i) : FiniteMeasure Space3) =
      ∑ i ∈ s, (w i : ℝ) * f (pt i) := by
  suffices h : Integrable f (∑ i ∈ s, (w i) • diracFiniteMeasure (pt i) : FiniteMeasure Space3) ∧
      ∫ τ, f τ ∂(∑ i ∈ s, (w i) • diracFiniteMeasure (pt i) : FiniteMeasure Space3) =
        ∑ i ∈ s, (w i : ℝ) * f (pt i) from h.2
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i₀ s' hi₀ ih =>
    rw [Finset.sum_insert hi₀, FiniteMeasure.toMeasure_add, FiniteMeasure.toMeasure_smul,
      diracFiniteMeasure_toMeasure]
    have hi_dirac : Integrable f ((w i₀ : ℝ≥0) • Measure.dirac (pt i₀)) :=
      (integrable_dirac (a := pt i₀) (by simp [eNorm_lt_top])).smul_measure ENNReal.coe_ne_top
    refine ⟨integrable_add_measure.mpr ⟨hi_dirac, ih.1⟩, ?_⟩
    rw [integral_add_measure hi_dirac ih.1, ih.2, Finset.sum_insert hi₀]
    congr 1
    change ∫ τ, f τ ∂((w i₀ : ℝ≥0∞) • Measure.dirac (pt i₀)) = _
    rw [integral_smul_measure, ENNReal.coe_toReal, integral_dirac, smul_eq_mul]

/-- Integral representation of `discretizedCorrelation` against the parameterized dimensionless
spectral measure `perturbedDimensionlessMeasure χ q S.2`. -/
theorem discretizedCorrelation_eq_integral_perturbedDimensionlessMeasure (νh : ℕ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ζ : Space3) :
    discretizedCorrelation νh χ q S ζ =
      ∫ τ : Space3, Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * τ j * ζ j)
        ∂(perturbedDimensionlessMeasure χ q S.2 : Measure Space3) := by
  rw [perturbedDimensionlessMeasure_def, integral_sum_smul_dirac, discretizedCorrelation_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Real.coe_toNNReal _ (perturbedSampleWeight_nonneg_aux χ q S.2 β)]
  simp only [unitGridPoint_apply]

/-- Coordinate rescaling `τ ↦ ((π / w_j) τ_j)_{j=1..3}` from dimensionless wavevectors `τ` to
physical wavevectors `k`. -/
def spectralRescaleMap (w : Space3) (τ : Space3) : Space3 :=
  WithLp.toLp 2 fun j : Fin 3 ↦ (Real.pi / w j) * τ j

theorem spectralRescaleMap_def (w : Space3) (τ : Space3) :
    spectralRescaleMap w τ = WithLp.toLp 2 fun j : Fin 3 ↦ (Real.pi / w j) * τ j := by
  unfold spectralRescaleMap; rfl

@[simp] theorem spectralRescaleMap_apply (w : Space3) (τ : Space3) (j : Fin 3) :
    spectralRescaleMap w τ j = (Real.pi / w j) * τ j := by unfold spectralRescaleMap; rfl

/-- Physical rescaled discretized spectral measure
`∑_{β ∈ ℬ} χ̃_β^Δ([y]) δ_{((π / w_j) τ_{β_j})}` pushed forward from
`perturbedDimensionlessMeasure`. -/
def perturbedPhysicalSpectralMeasure {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) : FiniteMeasure Space3 :=
  ∑ β : SpectralGrid νh,
    Real.toNNReal (perturbedSampleWeight χ q S.2 β) •
      diracFiniteMeasure (spectralRescaleMap S.1 (unitGridPoint νh β))

theorem perturbedPhysicalSpectralMeasure_def {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh) :
    perturbedPhysicalSpectralMeasure χ q S =
      ∑ β : SpectralGrid νh,
        Real.toNNReal (perturbedSampleWeight χ q S.2 β) •
          diracFiniteMeasure (spectralRescaleMap S.1 (unitGridPoint νh β)) := by
  unfold perturbedPhysicalSpectralMeasure; rfl

/-- Pushing forward `perturbedDimensionlessMeasure χ q S.2` along `spectralRescaleMap S.1` yields
`perturbedPhysicalSpectralMeasure χ q S` with unmodified point-mass weights `χ̃_β^Δ([y])`, and
total mass `1` when `0 < ∑_{β'} a_{β'}([y])²`. -/
theorem map_spectralRescaleMap_perturbedDimensionlessMeasure {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh) :
    (perturbedDimensionlessMeasure χ q S.2 : Measure Space3).map (spectralRescaleMap S.1) =
      (perturbedPhysicalSpectralMeasure χ q S : Measure Space3) ∧
      (0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2 →
        (perturbedPhysicalSpectralMeasure χ q S : Measure Space3).real Set.univ = 1) := by
  have hm : Measurable (spectralRescaleMap S.1) := by
    rw [funext (spectralRescaleMap_def S.1)]
    exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦
        measurable_const.mul (PiLp.continuous_apply 2 _ j).measurable)
  refine ⟨?_, fun hAmp ↦ ?_⟩
  · ext A hA
    rw [Measure.map_apply hm hA, perturbedDimensionlessMeasure_def,
      perturbedPhysicalSpectralMeasure_def, FiniteMeasure.toMeasure_sum,
      FiniteMeasure.toMeasure_sum, sum_apply, sum_apply]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [FiniteMeasure.toMeasure_smul, diracFiniteMeasure_toMeasure, smul_apply,
      Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hm hA)]
    by_cases hmem : spectralRescaleMap S.1 (unitGridPoint νh β) ∈ A <;> simp [hmem]
  · have h1 := integral_sum_smul_dirac Finset.univ
      (fun β : SpectralGrid νh ↦ Real.toNNReal (perturbedSampleWeight χ q S.2 β))
      (fun β ↦ spectralRescaleMap S.1 (unitGridPoint νh β)) (fun _ ↦ (1 : ℝ))
    rw [← perturbedPhysicalSpectralMeasure_def, integral_const, smul_eq_mul, mul_one] at h1
    refine h1.trans ((Finset.sum_congr rfl fun β _ ↦ ?_).trans
      (sum_perturbedSampleWeight_eq_one_aux χ q hAmp))
    rw [mul_one, Real.coe_toNNReal _ (perturbedSampleWeight_nonneg_aux χ q S.2 β)]

/-- Physical-wavenumber Fourier-cosine integral representation
`ρ_G^ν(ζ; S) = ∫_{ℝ³} cos(⟨k, ζ⟩) m̃_G^ν(dk; S)` against `perturbedPhysicalSpectralMeasure`. -/
theorem discretizedCorrelation_eq_integral_perturbedPhysicalSpectralMeasure (νh : ℕ)
    (χ : Space3 → ℝ) (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) (ζ : Space3) :
    discretizedCorrelation νh χ q S ζ =
      ∫ k : Space3, Real.cos (inner ℝ k ζ)
        ∂(perturbedPhysicalSpectralMeasure χ q S : Measure Space3) := by
  rw [perturbedPhysicalSpectralMeasure_def, integral_sum_smul_dirac, discretizedCorrelation_def]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [Real.coe_toNNReal _ (perturbedSampleWeight_nonneg_aux χ q S.2 β)]
  congr 2; rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [spectralRescaleMap_apply, unitGridPoint_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Discretized measure obtained if one multiplies the Dirac weights `χ̃_β^Δ([y])` by the
continuous Lebesgue Jacobian factor `∏_{j=1}³ (π / w_j)`. -/
def jacobianWeightedSpectralMeasure {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    (S : SpectrumParam νh) : FiniteMeasure Space3 :=
  ∑ β : SpectralGrid νh,
    Real.toNNReal (perturbedSampleWeight χ q S.2 β * ∏ j : Fin 3, (Real.pi / S.1 j)) •
      diracFiniteMeasure (spectralRescaleMap S.1 (unitGridPoint νh β))

theorem jacobianWeightedSpectralMeasure_def {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh) :
    jacobianWeightedSpectralMeasure χ q S =
      ∑ β : SpectralGrid νh,
        Real.toNNReal (perturbedSampleWeight χ q S.2 β * ∏ j : Fin 3, (Real.pi / S.1 j)) •
          diracFiniteMeasure (spectralRescaleMap S.1 (unitGridPoint νh β)) := by
  unfold jacobianWeightedSpectralMeasure; rfl

/-- Multiplying Dirac weights `χ̃_β^Δ([y])` by `∏_{j=1}³ (π / w_j)` yields total mass
`∏_{j=1}³ (π / w_j)` rather than `1`. -/
theorem jacobianWeightedSpectralMeasure_univ_eq_prod {νh : ℕ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hw : ∀ j : Fin 3, 0 < S.1 j)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2) :
    (jacobianWeightedSpectralMeasure χ q S : Measure Space3).real Set.univ =
      ∏ j : Fin 3, (Real.pi / S.1 j) := by
  have hprod_nn : 0 ≤ ∏ j : Fin 3, (Real.pi / S.1 j) :=
    Finset.prod_nonneg fun j _ ↦ (div_pos Real.pi_pos (hw j)).le
  have h1 := integral_sum_smul_dirac Finset.univ
    (fun β : SpectralGrid νh ↦
      Real.toNNReal (perturbedSampleWeight χ q S.2 β * ∏ j : Fin 3, (Real.pi / S.1 j)))
    (fun β ↦ spectralRescaleMap S.1 (unitGridPoint νh β)) (fun _ ↦ (1 : ℝ))
  rw [← jacobianWeightedSpectralMeasure_def, integral_const, smul_eq_mul, mul_one] at h1
  rw [h1]; simp_rw [mul_one]
  have hcongr : (∑ β : SpectralGrid νh,
      (Real.toNNReal (perturbedSampleWeight χ q S.2 β *
        ∏ j : Fin 3, (Real.pi / S.1 j)) : ℝ)) =
      (∑ β : SpectralGrid νh, perturbedSampleWeight χ q S.2 β) *
        ∏ j : Fin 3, (Real.pi / S.1 j) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ ↦
      Real.coe_toNNReal _ (mul_nonneg (perturbedSampleWeight_nonneg_aux χ q S.2 β) hprod_nn)
  rw [hcongr, sum_perturbedSampleWeight_eq_one_aux χ q hAmp, one_mul]

/-- Concrete witness at `νh = 1` and `w = (1, 1, 1)` showing that the Jacobian-weighted point-mass
sum has total mass `π³ ≠ 1`. -/
theorem jacobianWeightedSpectralMeasure_univ_ne_one_unit :
    let w₁ : Space3 := WithLp.toLp 2 (fun _ : Fin 3 ↦ (1 : ℝ))
    let S₁ : SpectrumParam 1 := (w₁, nominalParamY 1)
    let χ₁ : Space3 → ℝ := fun _ ↦ 1
    let q₁ : HalfSpectralGrid 1 → Matrix (Fin 3) (Fin 1) ℝ → ℝ := fun _ _ ↦ 1
    S₁ ∈ paramSpaceS 1 (fun _ ↦ 1 / 2) (fun _ ↦ 2) ∧
      (0 < ∑ β' : SpectralGrid 1, fullAmplitude χ₁ q₁ S₁.2 β' ^ 2) ∧
      (jacobianWeightedSpectralMeasure χ₁ q₁ S₁ : Measure Space3).real Set.univ = Real.pi ^ 3 ∧
      (jacobianWeightedSpectralMeasure χ₁ q₁ S₁ : Measure Space3).real Set.univ ≠ 1 := by
  dsimp only
  have hS : ((WithLp.toLp 2 fun _ : Fin 3 ↦ (1 : ℝ)), nominalParamY 1) ∈
      paramSpaceS 1 (fun _ ↦ 1 / 2) (fun _ ↦ 2) := by
    rw [mem_paramSpaceS_iff, mem_paramSpaceW_iff, mem_paramSpaceY_iff]
    exact ⟨fun _ ↦ by simp; norm_num, fun _ _ ↦ by simp; norm_num⟩
  have hAmp : 0 < ∑ β' : SpectralGrid 1,
      fullAmplitude (fun _ ↦ 1) (fun _ _ ↦ 1) (nominalParamY 1) β' ^ 2 := by
    refine Finset.sum_pos (fun β _ ↦ ?_) Finset.univ_nonempty
    rw [fullAmplitude_def, halfAmplitude_def, unitSampleWeight_def]; positivity
  have hmass := jacobianWeightedSpectralMeasure_univ_eq_prod (νh := 1) (fun _ ↦ 1)
    (fun _ _ ↦ 1) ((WithLp.toLp 2 fun _ : Fin 3 ↦ (1 : ℝ)), nominalParamY 1)
    (fun _ ↦ by simp) hAmp
  simp only [div_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmass
  have hgt : 1 < Real.pi ^ 3 :=
    one_lt_pow₀ (lt_trans (by norm_num) Real.pi_gt_three) (by norm_num)
  exact ⟨hS, hAmp, hmass, hmass ▸ hgt.ne'⟩

/-- Complete summary of properties of the parameterized Gaussian spectral random field
`G^ν(·; S)` for `S ∈ 𝒞_S` with `0 < w_j^min` and positive spectral amplitude sum: joint
Gaussianity, strict and wide-sense homogeneity, second-order integrability, mean-square continuity,
normalization, correlation identity, and dimensionless spectral measure representation. -/
theorem gaussianSpectralField_properties {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ)
    {wMin wMax : Fin 3 → ℝ} {S : SpectrumParam νh}
    (hS : S ∈ paramSpaceS νh wMin wMax) (hwMin : ∀ j : Fin 3, 0 < wMin j)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2)
    {Ψ Φ : SpectralGrid νh → Θ → ℝ} (hIndep : iIndepFun (Sum.elim Ψ Φ) P)
    (hΨ : ∀ β, pdf.IsUniform (Ψ β) (Icc 0 1) P)
    (hΦ : ∀ β, pdf.IsUniform (Φ β) (Icc 0 (2 * Real.pi)) P) :
    (∀ j : Fin 3, 0 < S.1 j) ∧
      IsGaussianScalarField P
        (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) ∧
      IsStrictlyHomogeneousScalar P
        (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) ∧
      IsWideSenseHomogeneousScalar P
        (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) ∧
      IsSecondOrderScalarField P
        (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) ∧
      IsMeanSquareContinuousScalar P
        (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) ∧
      IsNormalizedScalarField P
        (gaussianSpectralField χ q S (fun β ω ↦ rayleighAmplitude (Ψ β ω)) Φ) ∧
      (∀ x ζ : Space3,
        ∫ ω, gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ (x + ζ) ω *
            gaussianSpectralField χ q S (fun β θ ↦ rayleighAmplitude (Ψ β θ)) Φ x ω ∂P =
          ∫ τ : Space3, Real.cos (∑ j : Fin 3, (Real.pi / S.1 j) * τ j * ζ j)
            ∂(perturbedDimensionlessMeasure χ q S.2 : Measure Space3)) := by
  have hw_mem := (mem_paramSpaceW_iff _ _ _).mp ((mem_paramSpaceS_iff _ _ _ _).mp hS).1
  refine ⟨fun j ↦ lt_of_lt_of_le (hwMin j) (hw_mem j).1,
    isGaussianScalarField_gaussianSpectralField χ q S hIndep hΨ hΦ,
    isStrictlyHomogeneousScalar_gaussianSpectralField χ q S hIndep hΨ hΦ,
    isWideSenseHomogeneousScalar_gaussianSpectralField χ q S hIndep hΨ hΦ,
    isSecondOrderScalarField_gaussianSpectralField χ q S hIndep hΨ hΦ,
    isMeanSquareContinuousScalar_gaussianSpectralField χ q S hIndep hΨ hΦ,
    isNormalizedScalarField_gaussianSpectralField χ q S hAmp hIndep hΨ hΦ,
    fun x ζ ↦ (integral_mul_gaussianSpectralField_eq_discretizedCorrelation χ q S hIndep hΨ hΦ
      x ζ).trans (discretizedCorrelation_eq_integral_perturbedDimensionlessMeasure νh χ q S ζ)⟩

end Papers.arxiv_2106_07706
end
