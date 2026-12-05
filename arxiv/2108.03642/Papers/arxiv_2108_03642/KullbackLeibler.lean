module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import Papers.arxiv_2108_03642.Defs

import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Kullback-Leibler Divergence on `L²(Ω) × L¹(Ω)`: Finite Entropy, Convexity, and Semicontinuity

This module establishes the analytical and variational properties of the continuous
Kullback-Leibler divergence `klDivergence` on open domains `Ω ⊆ ℝ³` under standard Lean axioms:

* Canonical continuous linear inclusion `l2ToL1 : L²(Ω) →L[ℝ] L¹(Ω)` on finite-volume open
  domains, its Cauchy-Schwarz operator-norm bound, injectivity, cone and simplex preservation,
  and density-measure invariance.
* Finite-entropy integrability `v * log v ∈ L¹(Ω)` on finite-volume open domains for `v ∈ L²(Ω)`,
  density-measure `klFun` integral characterization, and the difference-of-logarithms integral
  representation `klDivergence_eq_setIntegral_sub_log`.
* Properness in the first argument (`isProper_klDivergence_left`), joint convexity on
  `L²(Ω) × L¹(Ω)` (`klDivergence_smul_add_smul_le`, `convex_epigraph_klDivergence`,
  `convex_epigraph_klDivergence_left`), and joint lower semicontinuity on `L²(Ω) × L¹(Ω)`
  (`lowerSemicontinuous_klDivergence`, `lowerSemicontinuous_klDivergence_left`).

## Main declarations

* `Papers.arxiv_2108_03642.l2ToL1`: continuous linear inclusion `L²(Ω) →L[ℝ] L¹(Ω)` on finite
  volume open domains, with `l2ToL1_coeFn`, `norm_l2ToL1_le`, `l2ToL1_injective`,
  `l2ToL1_mem_lpNonnegCone_iff`, `l2ToL1_mem_l1ProbSimplex_iff`, and `densityMeasure_l2ToL1`.
* `Papers.arxiv_2108_03642.integrableOn_mul_log_of_memLp_two`,
  `Papers.arxiv_2108_03642.integrableOn_mul_log`,
  `Papers.arxiv_2108_03642.klDivergence_eq_setIntegral_sub_log`: finite-entropy integrability
  and difference-of-logarithms integral formula for `klDivergence`.
* `Papers.arxiv_2108_03642.isProper_klDivergence_left`,
  `Papers.arxiv_2108_03642.klDivergence_smul_add_smul_le`,
  `Papers.arxiv_2108_03642.convex_epigraph_klDivergence`,
  `Papers.arxiv_2108_03642.convex_epigraph_klDivergence_left`: properness and joint convexity
  of `klDivergence`.
* `Papers.arxiv_2108_03642.lowerSemicontinuous_klDivergence`,
  `Papers.arxiv_2108_03642.lowerSemicontinuous_klDivergence_left`: joint and first-argument
  lower semicontinuity of `klDivergence`.

## Source correspondence

* `arXiv:2108.03642v1`, Section 3.1 (``): `` (Eq. (3.5)
  second integral representation), `` (Eq. (3.6) finite-entropy embedding
  `L²(Ω) ↪ L log L(Ω)`), and Kullback-Leibler variational prerequisites used in
  Proposition 1 (``) and Proposition 2 (``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Canonical `L²(Ω) → L¹(Ω)` Inclusion and Finite Entropy -/

private noncomputable def l2ToL1Linear (Ω : Opens Space3)
    (hfin : volume (Ω : Set Space3) < ∞) : LpSpace Ω 2 →ₗ[ℝ] LpSpace Ω 1 :=
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  { toFun := fun f ↦ ((Lp.memLp f).mono_exponent one_le_two).toLp f
    map_add' := fun f g ↦ by
      rw [Lp.ext_iff]
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (f + g)).mono_exponent one_le_two),
        Lp.coeFn_add (((Lp.memLp f).mono_exponent one_le_two).toLp f)
          (((Lp.memLp g).mono_exponent one_le_two).toLp g),
        MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent one_le_two),
        MemLp.coeFn_toLp ((Lp.memLp g).mono_exponent one_le_two),
        Lp.coeFn_add f g] with x hfg hadd hf hg hadd2
      rw [hfg, hadd2, hadd, Pi.add_apply, Pi.add_apply, hf, hg]
    map_smul' := fun c f ↦ by
      rw [RingHom.id_apply, Lp.ext_iff]
      filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (c • f)).mono_exponent one_le_two),
        Lp.coeFn_smul c (((Lp.memLp f).mono_exponent one_le_two).toLp f),
        MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent one_le_two),
        Lp.coeFn_smul c f] with x hcf hsmul hf hsmul2
      rw [hcf, hsmul2, hsmul, Pi.smul_apply, Pi.smul_apply, hf] }

private lemma norm_l2ToL1Linear_le (Ω : Opens Space3) (hfin : volume (Ω : Set Space3) < ∞)
    (f : LpSpace Ω 2) :
    ‖l2ToL1Linear Ω hfin f‖ ≤ Real.sqrt (volume.real (Ω : Set Space3)) * ‖f‖ := by
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hnorm1 : ‖l2ToL1Linear Ω hfin f‖ = ∫ x, ‖(f : Space3 → ℝ) x‖ ∂μ := by
    have h := Lp.integral_norm_rpow_eq_norm_rpow one_ne_zero ENNReal.one_ne_top
      (l2ToL1Linear Ω hfin f)
    simp only [ENNReal.toReal_one, Real.rpow_one] at h
    rw [← h]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent one_le_two)] with x hx
    rw [l2ToL1Linear] at *; simp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [hx]
  have hle := Lp.integral_norm_le_mul_norm f
  have hexp : (μ Set.univ ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal =
      Real.sqrt (volume.real (Ω : Set Space3)) := by
    have h12 : (1 : ℝ) - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
    rw [h12, Measure.restrict_apply_univ, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow,
      measureReal_def]
  rw [hnorm1, ← hexp]
  exact hle

/-- Canonical continuous linear embedding `L²(Ω) →L[ℝ] L¹(Ω)` on finite-volume open domains `Ω`
(defaulting to `0` when `volume (Ω : Set Space3) = ∞`; all theorems guard `volume Ω < ∞`). -/
noncomputable def l2ToL1 (Ω : Opens Space3) : LpSpace Ω 2 →L[ℝ] LpSpace Ω 1 := by
  classical
  exact if hfin : volume (Ω : Set Space3) < ∞ then
    (l2ToL1Linear Ω hfin).mkContinuous (Real.sqrt (volume.real (Ω : Set Space3)))
      (norm_l2ToL1Linear_le Ω hfin)
  else 0

/-- On a finite-volume open domain, `l2ToL1 Ω f` agrees a.e. with `f` on `Ω`. -/
theorem l2ToL1_coeFn {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞) (f : LpSpace Ω 2) :
    (l2ToL1 Ω f : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] f := by
  classical
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have heq : l2ToL1 Ω f = ((Lp.memLp f).mono_exponent one_le_two).toLp f := by
    simp [l2ToL1, hfin, l2ToL1Linear]
  rw [heq]
  exact MemLp.coeFn_toLp ((Lp.memLp f).mono_exponent one_le_two)

/-- Cauchy-Schwarz `L² → L¹` norm bound on finite-volume open domains. -/
theorem norm_l2ToL1_le {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    (f : LpSpace Ω 2) :
    ‖l2ToL1 Ω f‖ ≤ Real.sqrt (volume.real (Ω : Set Space3)) * ‖f‖ := by
  classical
  have heq : l2ToL1 Ω f = l2ToL1Linear Ω hfin f := by simp [l2ToL1, hfin]
  rw [heq]
  exact norm_l2ToL1Linear_le Ω hfin f

/-- On a finite-volume open domain, `l2ToL1 Ω` is injective. -/
theorem l2ToL1_injective {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞) :
    Function.Injective (l2ToL1 Ω) := by
  intro f₁ f₂ h
  rw [Lp.ext_iff] at h ⊢
  exact (l2ToL1_coeFn hfin f₁).symm.trans (h.trans (l2ToL1_coeFn hfin f₂))

/-- On a finite-volume open domain, `l2ToL1 Ω v` lies in the nonnegative cone `lpNonnegCone Ω 1`
if and only if `v` lies in `lpNonnegCone Ω 2`. -/
theorem l2ToL1_mem_lpNonnegCone_iff {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {v : LpSpace Ω 2} :
    l2ToL1 Ω v ∈ lpNonnegCone Ω 1 ↔ v ∈ lpNonnegCone Ω 2 := by
  rw [mem_lpNonnegCone_iff, mem_lpNonnegCone_iff]
  exact Filter.eventually_congr (by filter_upwards [l2ToL1_coeFn hfin v] with x hx; simp [hx])

/-- On a finite-volume open domain, `l2ToL1 Ω v` lies in `l1ProbSimplex Ω` if and only if `v`
lies in `l2ProbSimplex Ω`. -/
theorem l2ToL1_mem_l1ProbSimplex_iff {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {v : LpSpace Ω 2} :
    l2ToL1 Ω v ∈ l1ProbSimplex Ω ↔ v ∈ l2ProbSimplex Ω := by
  rw [mem_l1ProbSimplex_iff, mem_l2ProbSimplex_iff, l2ToL1_mem_lpNonnegCone_iff hfin,
    integral_congr_ae (l2ToL1_coeFn hfin v)]

/-- On a finite-volume open domain, `l2ToL1 Ω` preserves the associated `densityMeasure Ω`. -/
theorem densityMeasure_l2ToL1 {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    (v : LpSpace Ω 2) :
    densityMeasure Ω (l2ToL1 Ω v) = densityMeasure Ω v :=
  densityMeasure_congr_ae (l2ToL1_coeFn hfin v)

/-- Measurable representative of an `LpSpace Ω p` element agreeing a.e. on `Ω` and preserving
`densityMeasure Ω`. -/
theorem exists_measurable_ae_eq_lp {Ω : Opens Space3} {p : ℝ≥0∞} (u : LpSpace Ω p) :
    ∃ um : Space3 → ℝ, Measurable um ∧
      (u : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] um ∧
      densityMeasure Ω u = densityMeasure Ω um :=
  ⟨(Lp.aestronglyMeasurable u).mk u, (Lp.aestronglyMeasurable u).measurable_mk,
    (Lp.aestronglyMeasurable u).ae_eq_mk,
    densityMeasure_congr_ae (Lp.aestronglyMeasurable u).ae_eq_mk⟩

/-- Pointwise bound `|t * log t| ≤ 1 + t²` for all real `t`. -/
private lemma abs_mul_log_le_one_add_sq (t : ℝ) : |t * Real.log t| ≤ 1 + t ^ 2 := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  have hpos : 0 < |t| := abs_pos.mpr ht
  rw [abs_mul, ← Real.log_abs]
  rcases le_or_gt |t| 1 with hle | hgt
  · have hlog_nonpos : Real.log |t| ≤ 0 := Real.log_nonpos hpos.le hle
    rw [abs_of_nonpos hlog_nonpos]
    have hinv_pos : 0 < |t|⁻¹ := inv_pos.mpr hpos
    have h1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hinv_pos) hpos.le
    rw [Real.log_inv, mul_sub, mul_neg, mul_inv_cancel₀ hpos.ne', mul_one] at h1
    nlinarith [sq_nonneg t]
  · have hlog_pos : 0 < Real.log |t| := Real.log_pos hgt
    rw [abs_of_pos hlog_pos]
    have h1 : Real.log |t| ≤ |t| := by linarith [Real.log_le_sub_one_of_pos hpos]
    have h2 : |t| * Real.log |t| ≤ t ^ 2 := by
      calc |t| * Real.log |t| ≤ |t| * |t| := mul_le_mul_of_nonneg_left h1 hpos.le
        _ = t ^ 2 := by rw [← sq, sq_abs]
    linarith

/-- On any finite-volume open domain `Ω`, every `MemLp f 2` function satisfies
`f * log f ∈ L¹(Ω)`. -/
theorem integrableOn_mul_log_of_memLp_two {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {f : Space3 → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ω : Set Space3))) :
    IntegrableOn (fun x ↦ f x * Real.log (f x)) (Ω : Set Space3) volume := by
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hdom : Integrable (fun x ↦ 1 + f x ^ 2) μ :=
    (integrable_const (1 : ℝ)).add (MemLp.integrable_sq hf)
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * Real.log (f x)) μ :=
    (hf.aestronglyMeasurable.aemeasurable.mul
      (Real.measurable_log.comp_aemeasurable
        hf.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  exact hdom.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs]; exact abs_mul_log_le_one_add_sq (f x))

/-- On any finite-volume open domain `Ω`, `v * log v` is integrable on `Ω` for every
`v : LpSpace Ω 2`. -/
theorem integrableOn_mul_log {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    (v : LpSpace Ω 2) :
    IntegrableOn (fun x ↦ (v : Space3 → ℝ) x * Real.log ((v : Space3 → ℝ) x))
      (Ω : Set Space3) volume :=
  integrableOn_mul_log_of_memLp_two hfin (Lp.memLp v)

/-- Density characterization of `klDiv (densityMeasure Ω v) (densityMeasure Ω g)` as a Lebesgue
integral of `g * klFun (v / g)` on `Ω` when `densityMeasure Ω v ≪ densityMeasure Ω g`. -/
theorem klDiv_densityMeasure_eq_lintegral {Ω : Opens Space3} {v : LpSpace Ω 2}
    {g : LpSpace Ω 1} (hv : v ∈ l2ProbSimplex Ω) (hg : g ∈ l1ProbSimplex Ω)
    (hac : densityMeasure Ω v ≪ densityMeasure Ω g) :
    (∀ᵐ x ∂volume.restrict (Ω : Set Space3),
      (g : Space3 → ℝ) x ≤ 0 → (v : Space3 → ℝ) x ≤ 0) ∧
    InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) =
      ∫⁻ x, ENNReal.ofReal ((g : Space3 → ℝ) x *
        InformationTheory.klFun ((v : Space3 → ℝ) x / (g : Space3 → ℝ) x))
        ∂volume.restrict (Ω : Set Space3) := by
  let μ := volume.restrict (Ω : Set Space3)
  obtain ⟨vm, hvm_meas, hvm_ae, hμv_eq⟩ := exists_measurable_ae_eq_lp v
  obtain ⟨gm, hgm_meas, hgm_ae, hμg_eq⟩ := exists_measurable_ae_eq_lp g
  have : IsProbabilityMeasure (densityMeasure Ω v) :=
    isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex hv
  have hg_prob : IsProbabilityMeasure (densityMeasure Ω g) :=
    isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex hg
  have : IsProbabilityMeasure (densityMeasure Ω gm) := hμg_eq ▸ hg_prob
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ vm x := by
    filter_upwards [(mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp hv).1), hvm_ae]
      with x h0 hx
    simpa [hx] using h0
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ gm x := by
    filter_upwards [(mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg).1), hgm_ae]
      with x h0 hx
    simpa [hx] using h0
  have hS : MeasurableSet {x : Space3 | gm x ≤ 0} := measurableSet_Iic.preimage hgm_meas
  have hμg_S : densityMeasure Ω gm {x | gm x ≤ 0} = 0 := by
    rw [densityMeasure_def, withDensity_apply _ hS,
      setLIntegral_congr_fun hS fun x hx ↦ ENNReal.ofReal_eq_zero.mpr hx]
    simp
  have hac' : densityMeasure Ω vm ≪ densityMeasure Ω gm := by rwa [← hμv_eq, ← hμg_eq]
  have hμv_S : densityMeasure Ω vm {x | gm x ≤ 0} = 0 := hac' hμg_S
  have hvm_ofReal : Measurable fun x ↦ ENNReal.ofReal (vm x) :=
    ENNReal.measurable_ofReal.comp hvm_meas
  rw [densityMeasure_def, withDensity_apply _ hS, lintegral_eq_zero_iff hvm_ofReal] at hμv_S
  have hzero_imp : ∀ᵐ x ∂μ, gm x ≤ 0 → vm x ≤ 0 := by
    filter_upwards [(ae_restrict_iff' hS).mp hμv_S] with x hx hgx
    exact ENNReal.ofReal_eq_zero.mp (hx hgx)
  refine ⟨?_, ?_⟩
  · filter_upwards [hzero_imp, hvm_ae, hgm_ae] with x himp hvx hgx
    rw [hvx, hgx]; exact himp
  · let fg : Space3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gm x)
    let r : Space3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (vm x / gm x)
    have hfg_meas : Measurable fg := ENNReal.measurable_ofReal.comp hgm_meas
    have hr_meas : Measurable r := ENNReal.measurable_ofReal.comp (hvm_meas.div hgm_meas)
    have hmul_ae : fg * r =ᵐ[μ] fun x ↦ ENNReal.ofReal (vm x) := by
      filter_upwards [hv_nn, hg_nn, hzero_imp] with x hv0 hg0 himp
      simp only [Pi.mul_apply, fg, r]
      rcases lt_or_eq_of_le hg0 with hg_pos | hg_zero
      · rw [← ENNReal.ofReal_mul hg0, mul_div_cancel₀ _ hg_pos.ne']
      · have hv_zero : vm x = 0 := le_antisymm (himp hg_zero.symm.le) hv0
        simp [← hg_zero, hv_zero]
    have hmul_meas : densityMeasure Ω vm = (densityMeasure Ω gm).withDensity r := by
      rw [densityMeasure_def, densityMeasure_def, ← withDensity_mul μ hfg_meas hr_meas]
      exact withDensity_congr_ae hmul_ae.symm
    have hrn : (densityMeasure Ω v).rnDeriv (densityMeasure Ω gm) =ᵐ[densityMeasure Ω gm] r := by
      rw [hμv_eq, hmul_meas]
      exact Measure.rnDeriv_withDensity (densityMeasure Ω gm) hr_meas
    have hr_toReal : ∀ᵐ x ∂densityMeasure Ω gm, (r x).toReal = vm x / gm x := by
      rw [densityMeasure_def]
      refine (withDensity_absolutelyContinuous μ fg).ae_le ?_
      filter_upwards [hv_nn, hg_nn] with x hv0 hg0
      exact ENNReal.toReal_ofReal (div_nonneg hv0 hg0)
    rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac, hμg_eq]
    have hlin : ∫⁻ x, ENNReal.ofReal
          (InformationTheory.klFun
            ((densityMeasure Ω v).rnDeriv (densityMeasure Ω gm) x).toReal)
          ∂densityMeasure Ω gm =
        ∫⁻ x, ENNReal.ofReal (InformationTheory.klFun (vm x / gm x)) ∂densityMeasure Ω gm := by
      refine lintegral_congr_ae ?_
      filter_upwards [hrn, hr_toReal] with x hx htr
      rw [hx, htr]
    have hkl_meas : Measurable fun x ↦ ENNReal.ofReal (InformationTheory.klFun (vm x / gm x)) :=
      ENNReal.measurable_ofReal.comp (InformationTheory.measurable_klFun.comp
        (hvm_meas.div hgm_meas))
    rw [hlin, densityMeasure_def, lintegral_withDensity_eq_lintegral_mul μ hfg_meas hkl_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [hvm_ae, hgm_ae, hg_nn] with x hvx hgx hg0
    simp only [Pi.mul_apply, fg, ← ENNReal.ofReal_mul hg0, hvx, hgx]

/-- Difference-of-logarithms integral formula for `klDivergence Ω v g` on an open domain `Ω`
when `v ∈ l2ProbSimplex Ω`, `g ∈ l1ProbSimplex Ω`, `densityMeasure Ω v ≪ densityMeasure Ω g`,
and the log-likelihood ratio is integrable. -/
theorem klDivergence_eq_setIntegral_sub_log {Ω : Opens Space3} {v : LpSpace Ω 2}
    {g : LpSpace Ω 1} (hv : v ∈ l2ProbSimplex Ω) (hg : g ∈ l1ProbSimplex Ω)
    (hac : densityMeasure Ω v ≪ densityMeasure Ω g)
    (hint : Integrable (MeasureTheory.llr (densityMeasure Ω v) (densityMeasure Ω g))
      (densityMeasure Ω v)) :
    klDivergence Ω v g =
      ((∫ x in (Ω : Set Space3),
        (v : Space3 → ℝ) x *
          (Real.log ((v : Space3 → ℝ) x) - Real.log ((g : Space3 → ℝ) x)) : ℝ) : EReal) := by
  let μ := volume.restrict (Ω : Set Space3)
  obtain ⟨himp, hlin⟩ := klDiv_densityMeasure_eq_lintegral hv hg hac
  have hne_top : InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) ≠ ∞ :=
    InformationTheory.klDiv_ne_top hac hint
  rw [hlin] at hne_top
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ (v : Space3 → ℝ) x :=
    mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp hv).1
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ (g : Space3 → ℝ) x :=
    mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg).1
  let kfun : Space3 → ℝ := fun x ↦
    (g : Space3 → ℝ) x * InformationTheory.klFun ((v : Space3 → ℝ) x / (g : Space3 → ℝ) x)
  have hk_meas : AEStronglyMeasurable kfun μ :=
    ((Lp.aestronglyMeasurable g).aemeasurable.mul
      (InformationTheory.measurable_klFun.comp_aemeasurable
        ((Lp.aestronglyMeasurable v).aemeasurable.div
          (Lp.aestronglyMeasurable g).aemeasurable))).aestronglyMeasurable
  have hk_nn : ∀ᵐ x ∂μ, 0 ≤ kfun x := by
    filter_upwards [hv_nn, hg_nn] with x hv0 hg0
    exact mul_nonneg hg0 (InformationTheory.klFun_nonneg (div_nonneg hv0 hg0))
  have hk_int : Integrable kfun μ := by
    refine ⟨hk_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hk_nn]
    exact hne_top.lt_top
  have hk_eq : kfun =ᵐ[μ] fun x ↦
      (g : Space3 → ℝ) x - (v : Space3 → ℝ) x +
        (v : Space3 → ℝ) x * Real.log ((v : Space3 → ℝ) x / (g : Space3 → ℝ) x) := by
    filter_upwards [hv_nn, hg_nn, himp] with x hv0 hg0 h0
    simp only [kfun, InformationTheory.klFun_apply]
    rcases lt_or_eq_of_le hg0 with hg_pos | hg_zero
    · field_simp [hg_pos.ne']; ring
    · have hv_zero : (v : Space3 → ℝ) x = 0 := le_antisymm (h0 hg_zero.symm.le) hv0
      simp [← hg_zero, hv_zero]
  have hsum_int : Integrable (fun x ↦
      (g : Space3 → ℝ) x - (v : Space3 → ℝ) x +
        (v : Space3 → ℝ) x * Real.log ((v : Space3 → ℝ) x / (g : Space3 → ℝ) x)) μ :=
    hk_int.congr hk_eq
  have hgv_int : Integrable (fun x ↦ (g : Space3 → ℝ) x - (v : Space3 → ℝ) x) μ :=
    (L1.integrable_coeFn g).sub (integrableOn_of_mem_l2ProbSimplex hv)
  have hratio_int : Integrable (fun x ↦
      (v : Space3 → ℝ) x * Real.log ((v : Space3 → ℝ) x / (g : Space3 → ℝ) x)) μ := by
    refine (hsum_int.sub hgv_int).congr ?_
    exact Filter.Eventually.of_forall fun x ↦ by simp [Pi.sub_apply]
  have hsub_ae : (fun x ↦
      (v : Space3 → ℝ) x * Real.log ((v : Space3 → ℝ) x / (g : Space3 → ℝ) x)) =ᵐ[μ]
      fun x ↦ (v : Space3 → ℝ) x *
        (Real.log ((v : Space3 → ℝ) x) - Real.log ((g : Space3 → ℝ) x)) := by
    filter_upwards [hv_nn, hg_nn, himp] with x hv0 hg0 h0
    rcases eq_or_lt_of_le hv0 with hv_zero | hv_pos
    · simp [← hv_zero]
    · have hg_pos : 0 < (g : Space3 → ℝ) x := by
        by_contra hle; push Not at hle; linarith [h0 hle]
      rw [Real.log_div hv_pos.ne' hg_pos.ne']
  rw [klDivergence_eq_setIntegral hv hg hac hint]
  congr 1
  rw [integral_add hgv_int hratio_int,
    integral_sub (L1.integrable_coeFn g) (integrableOn_of_mem_l2ProbSimplex hv),
    (mem_l1ProbSimplex_iff.mp hg).2, (mem_l2ProbSimplex_iff.mp hv).2, sub_self, zero_add,
    integral_congr_ae hsub_ae]

/-! ### Properness, Joint Convexity, and Lower Semicontinuity of `klDivergence` -/

/-- Absolute continuity `densityMeasure Ω f ≪ densityMeasure Ω g` whenever `f` and `g` are
measurable and `g x ≤ 0 → f x ≤ 0` holds almost everywhere on `Ω`. -/
theorem absolutelyContinuous_densityMeasure_of_ae_imp {Ω : Opens Space3}
    {f g : Space3 → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (himp : ∀ᵐ x ∂volume.restrict (Ω : Set Space3), g x ≤ 0 → f x ≤ 0) :
    densityMeasure Ω f ≪ densityMeasure Ω g := by
  have hfg : Measurable fun x ↦ ENNReal.ofReal (g x) := ENNReal.measurable_ofReal.comp hgm
  have hff : Measurable fun x ↦ ENNReal.ofReal (f x) := ENNReal.measurable_ofReal.comp hfm
  intro s hs
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  refine measure_mono_null hst ?_
  rw [densityMeasure_def, withDensity_apply _ htm, lintegral_eq_zero_iff hfg] at ht0
  rw [densityMeasure_def, withDensity_apply _ htm, lintegral_eq_zero_iff hff]
  filter_upwards [ht0, ae_restrict_of_ae himp] with x hx h0
  exact ENNReal.ofReal_eq_zero.mpr (h0 (ENNReal.ofReal_eq_zero.mp hx))

/-- For any finite-volume open domain `Ω` and `g ∈ l1ProbSimplex Ω`, the functional
`v ↦ klDivergence Ω v g` on `LpSpace Ω 2` is proper. -/
theorem isProper_klDivergence_left {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω) :
    TauCeti.IsProper (fun v : LpSpace Ω 2 ↦ klDivergence Ω v g) := by
  let μ := volume.restrict (Ω : Set Space3)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  rw [TauCeti.isProper_iff]
  refine ⟨fun v ↦ klDivergence_ne_bot Ω v g, ?_⟩
  obtain ⟨gm, hgm_meas, hgm_ae, hμg_eq⟩ := exists_measurable_ae_eq_lp g
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ gm x := by
    filter_upwards [mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg).1, hgm_ae] with x h0 hx
    simpa [hx] using h0
  have hpos_meas : μ {x | 0 < gm x} ≠ 0 := by
    intro hnull
    have hae_le : ∀ᵐ x ∂μ, gm x ≤ 0 := by
      rw [ae_iff]; convert hnull using 2; ext x; simp
    have hzero : gm =ᵐ[μ] 0 := by
      filter_upwards [hg_nn, hae_le] with x h0 hle; exact le_antisymm hle h0
    have hint1 : ∫ x, gm x ∂μ = 1 := by
      rw [← integral_congr_ae hgm_ae]; exact (mem_l1ProbSimplex_iff.mp hg).2
    have hint0 : ∫ x, gm x ∂μ = 0 := by rw [integral_congr_ae hzero]; simp
    linarith
  have hiUnion : {x : Space3 | 0 < gm x} = ⋃ n : ℕ, {x | (1 / (n + 1 : ℝ)) ≤ gm x} := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (by positivity) hn⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (gm x)⁻¹
    refine ⟨n, ?_⟩
    rw [one_div]
    exact inv_le_of_inv_le₀ hx (le_trans hn.le (by linarith))
  have hex_n : ∃ n : ℕ, μ {x | (1 / (n + 1 : ℝ)) ≤ gm x} ≠ 0 := by
    by_contra hno; push Not at hno
    exact hpos_meas (by rw [hiUnion, measure_iUnion_null_iff]; exact hno)
  obtain ⟨n, hn⟩ := hex_n
  let B : Set Space3 := {x | (1 / (n + 1 : ℝ)) ≤ gm x}
  have hB_meas : MeasurableSet B := measurableSet_Ici.preimage hgm_meas
  have hB_fin : μ B ≠ ∞ := measure_ne_top μ B
  have ha_pos : 0 < μ.real B := ENNReal.toReal_pos hn hB_fin
  let c : ℝ := (μ.real B)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr ha_pos
  have hf₀_lp : MemLp (B.indicator fun _ ↦ c) 2 μ :=
    memLp_indicator_const 2 hB_meas.nullMeasurableSet c (Or.inr hB_fin)
  let v₀ : LpSpace Ω 2 := hf₀_lp.toLp (B.indicator fun _ ↦ c)
  have hv₀_ae : (v₀ : Space3 → ℝ) =ᵐ[μ] B.indicator fun _ ↦ c := MemLp.coeFn_toLp hf₀_lp
  have hv₀_mem : v₀ ∈ l2ProbSimplex Ω := by
    rw [mem_l2ProbSimplex_iff, mem_lpNonnegCone_iff]
    refine ⟨?_, ?_⟩
    · filter_upwards [hv₀_ae] with x hx
      rw [hx]; exact indicator_nonneg (fun _ _ ↦ hc_pos.le) x
    · rw [integral_congr_ae hv₀_ae, integral_indicator_const _ hB_meas, smul_eq_mul,
        mul_inv_cancel₀ ha_pos.ne']
  have hac : densityMeasure Ω v₀ ≪ densityMeasure Ω g := by
    rw [densityMeasure_congr_ae hv₀_ae, hμg_eq]
    refine absolutelyContinuous_densityMeasure_of_ae_imp (measurable_const.indicator hB_meas)
      hgm_meas (Filter.Eventually.of_forall fun x hle ↦ ?_)
    have hxB : x ∉ B := fun hB ↦ by
      have hpos_n : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
      linarith [show 1 / (n + 1 : ℝ) ≤ gm x from hB]
    simp [hxB]
  refine ⟨v₀, ?_⟩
  rw [klDivergence_of_mem hv₀_mem hg, ne_eq, EReal.coe_ennreal_eq_top_iff,
    (klDiv_densityMeasure_eq_lintegral hv₀_mem hg hac).2]
  obtain ⟨M, hM⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := c * (n + 1 : ℝ))).exists_bound_of_continuousOn
      InformationTheory.continuous_klFun.continuousOn
  have hle : (∫⁻ x, ENNReal.ofReal ((g : Space3 → ℝ) x *
        InformationTheory.klFun ((v₀ : Space3 → ℝ) x / (g : Space3 → ℝ) x)) ∂μ) ≤
      ∫⁻ x, ENNReal.ofReal (max M 1 * gm x) ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hv₀_ae, hgm_ae, hg_nn] with x hvx hgx hg0
    rw [hvx, hgx]
    refine ENNReal.ofReal_le_ofReal ?_
    have hrat_mem : B.indicator (fun _ ↦ c) x / gm x ∈ Icc (0 : ℝ) (c * (n + 1 : ℝ)) := by
      by_cases hxB : x ∈ B
      · simp only [hxB, indicator_of_mem]
        have hB_ge : 1 / (n + 1 : ℝ) ≤ gm x := hxB
        have hgm_pos : 0 < gm x := lt_of_lt_of_le (by positivity) hB_ge
        refine ⟨div_nonneg hc_pos.le hgm_pos.le, (div_le_iff₀ hgm_pos).mpr ?_⟩
        have h1 : 1 ≤ (n + 1 : ℝ) * gm x := (div_le_iff₀' (by positivity)).mp hB_ge
        have h2 := mul_le_mul_of_nonneg_left h1 hc_pos.le
        linarith
      · simp only [hxB, not_false_eq_true, indicator_of_notMem, zero_div]
        exact ⟨le_rfl, by positivity⟩
    have hkl_le : InformationTheory.klFun (B.indicator (fun _ ↦ c) x / gm x) ≤ max M 1 := by
      have h1 := hM _ hrat_mem
      rw [Real.norm_eq_abs] at h1
      exact le_trans (le_abs_self _) (le_trans h1 (le_max_left M 1))
    calc gm x * InformationTheory.klFun (B.indicator (fun _ ↦ c) x / gm x)
        ≤ gm x * max M 1 := mul_le_mul_of_nonneg_left hkl_le hg0
      _ = max M 1 * gm x := mul_comm _ _
  have hdom_fin : (∫⁻ x, ENNReal.ofReal (max M 1 * gm x) ∂μ) < ∞ := by
    have hint_gm : Integrable (fun x ↦ max M 1 * gm x) μ :=
      ((L1.integrable_coeFn g).congr hgm_ae).const_mul (max M 1)
    have hnn : 0 ≤ᵐ[μ] fun x ↦ max M 1 * gm x := by
      filter_upwards [hg_nn] with x hg0; exact mul_nonneg (by positivity) hg0
    exact (hasFiniteIntegral_iff_ofReal hnn).mp hint_gm.2
  exact ne_of_lt (lt_of_le_of_lt hle hdom_fin)

private lemma densityMeasure_smul_add_smul {Ω : Opens Space3} {f₁ f₂ : Space3 → ℝ}
    (hf₁m : AEStronglyMeasurable f₁ (volume.restrict (Ω : Set Space3)))
    (hf₂m : AEStronglyMeasurable f₂ (volume.restrict (Ω : Set Space3)))
    (hf₁ : 0 ≤ᵐ[volume.restrict (Ω : Set Space3)] f₁)
    (hf₂ : 0 ≤ᵐ[volume.restrict (Ω : Set Space3)] f₂)
    {a b : ℝ≥0} :
    densityMeasure Ω (fun x ↦ (a : ℝ) * f₁ x + (b : ℝ) * f₂ x) =
      a • densityMeasure Ω f₁ + b • densityMeasure Ω f₂ := by
  let μ := volume.restrict (Ω : Set Space3)
  let m₁ := hf₁m.mk f₁
  let m₂ := hf₂m.mk f₂
  have hm₁ : Measurable m₁ := hf₁m.measurable_mk
  have hm₂ : Measurable m₂ := hf₂m.measurable_mk
  have hae₁ : f₁ =ᵐ[μ] m₁ := hf₁m.ae_eq_mk
  have hae₂ : f₂ =ᵐ[μ] m₂ := hf₂m.ae_eq_mk
  rw [densityMeasure_congr_ae (f := f₁) hae₁, densityMeasure_congr_ae (f := f₂) hae₂]
  have hae_sum : (fun x ↦ (a : ℝ) * f₁ x + (b : ℝ) * f₂ x) =ᵐ[μ]
      fun x ↦ (a : ℝ) * m₁ x + (b : ℝ) * m₂ x := by
    filter_upwards [hae₁, hae₂] with x hx₁ hx₂; rw [hx₁, hx₂]
  rw [densityMeasure_congr_ae hae_sum, densityMeasure_def, densityMeasure_def, densityMeasure_def]
  have hnn₁ : ∀ᵐ x ∂μ, 0 ≤ m₁ x := by
    filter_upwards [hf₁, hae₁] with x h0 hx; simpa [hx] using h0
  have hnn₂ : ∀ᵐ x ∂μ, 0 ≤ m₂ x := by
    filter_upwards [hf₂, hae₂] with x h0 hx; simpa [hx] using h0
  let w₁ : Space3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (m₁ x)
  let w₂ : Space3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (m₂ x)
  have hw₁ : Measurable w₁ := ENNReal.measurable_ofReal.comp hm₁
  have hw₂ : Measurable w₂ := ENNReal.measurable_ofReal.comp hm₂
  have hofReal : (fun x ↦ ENNReal.ofReal ((a : ℝ) * m₁ x + (b : ℝ) * m₂ x)) =ᵐ[μ]
      (a : ℝ≥0∞) • w₁ + (b : ℝ≥0∞) • w₂ := by
    filter_upwards [hnn₁, hnn₂] with x h₁ h₂
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, w₁, w₂]
    have hma : 0 ≤ (a : ℝ) * m₁ x := mul_nonneg a.2 h₁
    have hmb : 0 ≤ (b : ℝ) * m₂ x := mul_nonneg b.2 h₂
    rw [ENNReal.ofReal_add hma hmb, @ENNReal.ofReal_mul (a : ℝ) (m₁ x) a.2,
      @ENNReal.ofReal_mul (b : ℝ) (m₂ x) b.2, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  rw [withDensity_congr_ae hofReal, withDensity_add_left (hw₁.const_smul _) _,
    withDensity_smul _ hw₁, withDensity_smul _ hw₂]
  rfl

/-- Joint convexity inequality for `klDivergence` under positive convex weights `a + b = 1`. -/
theorem klDivergence_smul_add_smul_le {Ω : Opens Space3} {v₁ v₂ : LpSpace Ω 2}
    {g₁ g₂ : LpSpace Ω 1} {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    klDivergence Ω (a • v₁ + b • v₂) (a • g₁ + b • g₂) ≤
      (a : EReal) * klDivergence Ω v₁ g₁ + (b : EReal) * klDivergence Ω v₂ g₂ := by
  by_cases h₁ : v₁ ∈ l2ProbSimplex Ω ∧ g₁ ∈ l1ProbSimplex Ω
  · by_cases h₂ : v₂ ∈ l2ProbSimplex Ω ∧ g₂ ∈ l1ProbSimplex Ω
    · have hv_mem : a • v₁ + b • v₂ ∈ l2ProbSimplex Ω :=
        convex_l2ProbSimplex Ω h₁.1 h₂.1 ha.le hb.le hab
      have hg_mem : a • g₁ + b • g₂ ∈ l1ProbSimplex Ω :=
        convex_l1ProbSimplex Ω h₁.2 h₂.2 ha.le hb.le hab
      let a' : ℝ≥0 := ⟨a, ha.le⟩
      let b' : ℝ≥0 := ⟨b, hb.le⟩
      have hab' : a' + b' = 1 := Subtype.ext hab
      have := isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex h₁.1
      have := isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex h₂.1
      have := isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex h₁.2
      have := isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex h₂.2
      have hv_ae : ((a • v₁ + b • v₂ : LpSpace Ω 2) : Space3 → ℝ) =ᵐ[
            volume.restrict (Ω : Set Space3)]
          fun x ↦ (a' : ℝ) * v₁ x + (b' : ℝ) * v₂ x := by
        filter_upwards [Lp.coeFn_add (a • v₁) (b • v₂), Lp.coeFn_smul a v₁, Lp.coeFn_smul b v₂]
          with x hadd ha1 hb1
        rw [hadd, Pi.add_apply, ha1, hb1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        rfl
      have hg_ae : ((a • g₁ + b • g₂ : LpSpace Ω 1) : Space3 → ℝ) =ᵐ[
            volume.restrict (Ω : Set Space3)]
          fun x ↦ (a' : ℝ) * g₁ x + (b' : ℝ) * g₂ x := by
        filter_upwards [Lp.coeFn_add (a • g₁) (b • g₂), Lp.coeFn_smul a g₁, Lp.coeFn_smul b g₂]
          with x hadd ha1 hb1
        rw [hadd, Pi.add_apply, ha1, hb1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
        rfl
      have hμv : densityMeasure Ω ((a • v₁ + b • v₂ : LpSpace Ω 2) : Space3 → ℝ) =
          a' • densityMeasure Ω v₁ + b' • densityMeasure Ω v₂ := by
        rw [densityMeasure_congr_ae hv_ae]
        exact densityMeasure_smul_add_smul (Lp.aestronglyMeasurable v₁)
          (Lp.aestronglyMeasurable v₂)
          (mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp h₁.1).1)
          (mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp h₂.1).1)
      have hμg : densityMeasure Ω ((a • g₁ + b • g₂ : LpSpace Ω 1) : Space3 → ℝ) =
          a' • densityMeasure Ω g₁ + b' • densityMeasure Ω g₂ := by
        rw [densityMeasure_congr_ae hg_ae]
        exact densityMeasure_smul_add_smul (Lp.aestronglyMeasurable g₁)
          (Lp.aestronglyMeasurable g₂)
          (mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp h₁.2).1)
          (mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp h₂.2).1)
      rw [klDivergence_of_mem hv_mem hg_mem, klDivergence_of_mem h₁.1 h₁.2,
        klDivergence_of_mem h₂.1 h₂.2, hμv, hμg]
      have hkl := InformationTheory.klDiv_smul_add_smul_le_add
        (μ₁ := densityMeasure Ω v₁) (μ₂ := densityMeasure Ω v₂)
        (ν₁ := densityMeasure Ω g₁) (ν₂ := densityMeasure Ω g₂) hab'
      have ha_er : ((a' : ℝ≥0∞) : EReal) = (a : EReal) := by
        rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal]
        exact EReal.coe_eq_coe_iff.mpr (max_eq_left ha.le)
      have hb_er : ((b' : ℝ≥0∞) : EReal) = (b : EReal) := by
        rw [← ENNReal.ofReal_coe_nnreal, EReal.coe_ennreal_ofReal]
        exact EReal.coe_eq_coe_iff.mpr (max_eq_left hb.le)
      have hcast : (((a' : ℝ≥0∞) * InformationTheory.klDiv (densityMeasure Ω v₁)
            (densityMeasure Ω g₁) +
          (b' : ℝ≥0∞) * InformationTheory.klDiv (densityMeasure Ω v₂)
            (densityMeasure Ω g₂)).toEReal) =
          (a : EReal) * (InformationTheory.klDiv (densityMeasure Ω v₁)
            (densityMeasure Ω g₁)).toEReal +
          (b : EReal) * (InformationTheory.klDiv (densityMeasure Ω v₂)
            (densityMeasure Ω g₂)).toEReal := by
        rw [EReal.coe_ennreal_add, EReal.coe_ennreal_mul, EReal.coe_ennreal_mul, ha_er, hb_er]
      rw [← hcast]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hkl
    · rw [klDivergence_eq_top_of_not_mem h₂, EReal.coe_mul_top_of_pos hb,
        EReal.add_top_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
          (mul_nonneg (EReal.coe_nonneg.mpr ha.le) (klDivergence_nonneg Ω v₁ g₁))))]
      exact le_top
  · rw [klDivergence_eq_top_of_not_mem h₁, EReal.coe_mul_top_of_pos ha,
      EReal.top_add_of_ne_bot (ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero
        (mul_nonneg (EReal.coe_nonneg.mpr hb.le) (klDivergence_nonneg Ω v₂ g₂))))]
    exact le_top

/-- The epigraph of `(v, g) ↦ klDivergence Ω v g` on `(LpSpace Ω 2 × LpSpace Ω 1) × ℝ` is convex
(joint convexity of `klDivergence`). -/
theorem convex_epigraph_klDivergence (Ω : Opens Space3) :
    Convex ℝ {p : (LpSpace Ω 2 × LpSpace Ω 1) × ℝ |
      klDivergence Ω p.1.1 p.1.2 ≤ (p.2 : EReal)} := by
  rintro ⟨⟨v₁, g₁⟩, r₁⟩ hr₁ ⟨⟨v₂, g₂⟩, r₂⟩ hr₂ a b ha hb hab
  simp only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hr₁ hr₂ ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hr₂
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hr₁
  calc klDivergence Ω (a • v₁ + b • v₂) (a • g₁ + b • g₂)
      ≤ (a : EReal) * klDivergence Ω v₁ g₁ + (b : EReal) * klDivergence Ω v₂ g₂ :=
        klDivergence_smul_add_smul_le ha_pos hb_pos hab
    _ ≤ (a : EReal) * (r₁ : EReal) + (b : EReal) * (r₂ : EReal) :=
        add_le_add (mul_le_mul_of_nonneg_left hr₁ (EReal.coe_nonneg.mpr ha))
          (mul_le_mul_of_nonneg_left hr₂ (EReal.coe_nonneg.mpr hb))
    _ = ((a * r₁ + b * r₂ : ℝ) : EReal) := by rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_add]

/-- For every `g : LpSpace Ω 1`, the epigraph of `v ↦ klDivergence Ω v g` is convex. -/
theorem convex_epigraph_klDivergence_left (Ω : Opens Space3) (g : LpSpace Ω 1) :
    Convex ℝ {p : LpSpace Ω 2 × ℝ | klDivergence Ω p.1 g ≤ (p.2 : EReal)} := by
  rintro ⟨v₁, r₁⟩ hr₁ ⟨v₂, r₂⟩ hr₂ a b ha hb hab
  have h := convex_epigraph_klDivergence Ω (x := ((v₁, g), r₁)) hr₁ (y := ((v₂, g), r₂)) hr₂
    ha hb hab
  simpa only [mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, ← add_smul, hab, one_smul] using h

/-- Extended-real perspective integrand `κ(a, b)` for `klFun` on `ℝ²`. -/
private noncomputable def klPerspective (a b : ℝ) : ℝ≥0∞ :=
  if 0 < b then ENNReal.ofReal (b * InformationTheory.klFun (a / b))
  else if a ≤ 0 then 0 else ∞

private lemma measurable_klPerspective : Measurable fun p : ℝ × ℝ ↦ klPerspective p.1 p.2 := by
  refine Measurable.ite (measurableSet_Ioi.preimage measurable_snd) ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (measurable_snd.mul
      (InformationTheory.measurable_klFun.comp (measurable_fst.div measurable_snd)))
  · exact Measurable.ite (measurableSet_Iic.preimage measurable_fst) measurable_const
      measurable_const

private lemma klPerspective_le_liminf_of_tendsto {a_seq b_seq : ℕ → ℝ} {a b : ℝ}
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha_lim : Tendsto a_seq atTop (𝓝 a)) (hb_lim : Tendsto b_seq atTop (𝓝 b)) :
    klPerspective a b ≤ liminf (fun k ↦ klPerspective (a_seq k) (b_seq k)) atTop := by
  by_cases hb_pos : 0 < b
  · have hev : ∀ᶠ k in atTop, 0 < b_seq k := hb_lim.eventually (Ioi_mem_nhds hb_pos)
    have hcont : Tendsto (fun k ↦ ENNReal.ofReal
          (b_seq k * InformationTheory.klFun (a_seq k / b_seq k))) atTop
        (𝓝 (ENNReal.ofReal (b * InformationTheory.klFun (a / b)))) :=
      ENNReal.continuous_ofReal.tendsto _ |>.comp
        (hb_lim.mul (InformationTheory.continuous_klFun.tendsto _ |>.comp
          (ha_lim.div hb_lim hb_pos.ne')))
    have hpersp : Tendsto (fun k ↦ klPerspective (a_seq k) (b_seq k)) atTop
        (𝓝 (klPerspective a b)) := by
      have heq_b : klPerspective a b =
          ENNReal.ofReal (b * InformationTheory.klFun (a / b)) := by simp [klPerspective, hb_pos]
      rw [heq_b]
      exact hcont.congr' (by filter_upwards [hev] with k hk; simp [klPerspective, hk])
    rw [hpersp.liminf_eq]
  · push Not at hb_pos
    have hb_eq : b = 0 := le_antisymm hb_pos hb0
    subst hb_eq
    rcases eq_or_lt_of_le ha0 with rfl | ha_pos
    · simp [klPerspective]
    · have hkl : klPerspective a 0 = ∞ := by simp [klPerspective, not_le.mpr ha_pos]
      rw [hkl, top_le_iff]
      refine ENNReal.eq_top_of_forall_nnreal_le fun M ↦ le_liminf_of_le (by isBoundedDefault) ?_
      have hev_a : ∀ᶠ k in atTop, a / 2 ≤ a_seq k :=
        ha_lim.eventually (Ici_mem_nhds (half_lt_self ha_pos))
      let K : ℝ := ((M : ℝ) + 1 + a) / (a / 2)
      let δ : ℝ := min (a / 4) ((a / 2) * Real.exp (-K))
      have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
      have hev_b : ∀ᶠ k in atTop, b_seq k < δ := hb_lim.eventually (Iio_mem_nhds hδ_pos)
      filter_upwards [hev_a, hev_b] with k hak hbk
      have hak_pos : 0 < a_seq k := lt_of_lt_of_le (half_pos ha_pos) hak
      by_cases hbk_pos : 0 < b_seq k
      · have heq_k : klPerspective (a_seq k) (b_seq k) =
            ENNReal.ofReal (b_seq k * InformationTheory.klFun (a_seq k / b_seq k)) := by
          simp [klPerspective, hbk_pos]
        rw [heq_k]
        have hδ_exp : b_seq k < (a / 2) * Real.exp (-K) :=
          lt_of_lt_of_le hbk (min_le_right _ _)
        have hrat : Real.exp K < a_seq k / b_seq k := by
          rw [lt_div_iff₀ hbk_pos]
          calc Real.exp K * b_seq k
              < Real.exp K * ((a / 2) * Real.exp (-K)) :=
                mul_lt_mul_of_pos_left hδ_exp (Real.exp_pos _)
            _ = a / 2 := by
                rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
            _ ≤ a_seq k := hak
        have hlog : K < Real.log (a_seq k / b_seq k) := by
          have := Real.log_lt_log (Real.exp_pos _) hrat
          rwa [Real.log_exp] at this
        have hval : (M : ℝ) ≤ b_seq k * InformationTheory.klFun (a_seq k / b_seq k) := by
          rw [InformationTheory.klFun_apply]
          have hcalc : b_seq k * (a_seq k / b_seq k * Real.log (a_seq k / b_seq k) + 1 -
              a_seq k / b_seq k) =
              a_seq k * (Real.log (a_seq k / b_seq k) - 1) + b_seq k := by
            field_simp [hbk_pos.ne']; ring
          rw [hcalc]
          have hK_gt2 : 2 < K := by
            dsimp [K]
            rw [lt_div_iff₀ (half_pos ha_pos)]
            have hMnn : (0 : ℝ) ≤ (M : ℝ) := M.2
            linarith
          have hsub : (a / 2) * (Real.log (a_seq k / b_seq k) - 1) ≤
              a_seq k * (Real.log (a_seq k / b_seq k) - 1) :=
            mul_le_mul_of_nonneg_right hak (by linarith)
          have hmul2 : (M : ℝ) + 1 + a < Real.log (a_seq k / b_seq k) * (a / 2) :=
            (div_lt_iff₀ (half_pos ha_pos)).mp hlog
          nlinarith [hbk_pos]
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hval
      · simp [klPerspective, hbk_pos, not_le.mpr hak_pos]

/-- Sequential lower semicontinuity bound for `klDivergence`: if `v_n → v` in `L²(Ω)` and
`g_n → g` in `L¹(Ω)` on a finite-volume open domain with `klDivergence Ω (v_n) (g_n) ≤ r`, then
`klDivergence Ω v g ≤ r`. -/
theorem klDivergence_le_of_tendsto {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) {v_seq : ℕ → LpSpace Ω 2} {g_seq : ℕ → LpSpace Ω 1}
    {v : LpSpace Ω 2} {g : LpSpace Ω 1} {r : ℝ}
    (hv_lim : Tendsto v_seq atTop (𝓝 v)) (hg_lim : Tendsto g_seq atTop (𝓝 g))
    (hmem : ∀ n, klDivergence Ω (v_seq n) (g_seq n) ≤ (r : EReal)) :
    klDivergence Ω v g ≤ (r : EReal) := by
  let μ := volume.restrict (Ω : Set Space3)
  have hr_nn : 0 ≤ r :=
    EReal.coe_nonneg.mp (le_trans (klDivergence_nonneg Ω (v_seq 0) (g_seq 0)) (hmem 0))
  have hmem_pair : ∀ n, v_seq n ∈ l2ProbSimplex Ω ∧ g_seq n ∈ l1ProbSimplex Ω := by
    intro n; by_contra hnot
    have htop := klDivergence_eq_top_of_not_mem hnot
    have := hmem n; rw [htop] at this; exact EReal.coe_ne_top r (top_le_iff.mp this)
  have hg_p : g ∈ l1ProbSimplex Ω :=
    (isClosed_l1ProbSimplex Ω).mem_of_tendsto hg_lim (Filter.Eventually.of_forall fun n ↦
      (hmem_pair n).2)
  have hv_p : v ∈ l2ProbSimplex Ω := by
    rw [← l2ToL1_mem_l1ProbSimplex_iff hfin]
    exact (isClosed_l1ProbSimplex Ω).mem_of_tendsto
      ((l2ToL1 Ω).continuous.tendsto _ |>.comp hv_lim)
      (Filter.Eventually.of_forall fun n ↦
        (l2ToL1_mem_l1ProbSimplex_iff hfin).mpr (hmem_pair n).1)
  obtain ⟨ns₁, hns₁, hae_v₁⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hv_lim).exists_seq_tendsto_ae
  have hg_sub_lim : Tendsto (fun k ↦ g_seq (ns₁ k)) atTop (𝓝 g) :=
    hg_lim.comp hns₁.tendsto_atTop
  obtain ⟨ns₂, hns₂, hae_g⟩ :=
    (tendstoInMeasure_of_tendsto_Lp hg_sub_lim).exists_seq_tendsto_ae
  let ns : ℕ → ℕ := fun k ↦ ns₁ (ns₂ k)
  have hae_v : ∀ᵐ x ∂μ, Tendsto (fun k ↦ (v_seq (ns k) : Space3 → ℝ) x) atTop
      (𝓝 ((v : Space3 → ℝ) x)) := by
    filter_upwards [hae_v₁] with x hx; exact hx.comp hns₂.tendsto_atTop
  let vm_seq : ℕ → Space3 → ℝ := fun k ↦ (Lp.aestronglyMeasurable (v_seq (ns k))).mk _
  let gm_seq : ℕ → Space3 → ℝ := fun k ↦ (Lp.aestronglyMeasurable (g_seq (ns k))).mk _
  obtain ⟨vm, hvm_meas, hvm_ae, hμv_eq⟩ := exists_measurable_ae_eq_lp v
  obtain ⟨gm, hgm_meas, hgm_ae, hμg_eq⟩ := exists_measurable_ae_eq_lp g
  have hv_seq_ae : ∀ᵐ x ∂μ, ∀ k, (v_seq (ns k) : Space3 → ℝ) x = vm_seq k x :=
    ae_all_iff.mpr fun k ↦ (Lp.aestronglyMeasurable (v_seq (ns k))).ae_eq_mk
  have hg_seq_ae : ∀ᵐ x ∂μ, ∀ k, (g_seq (ns k) : Space3 → ℝ) x = gm_seq k x :=
    ae_all_iff.mpr fun k ↦ (Lp.aestronglyMeasurable (g_seq (ns k))).ae_eq_mk
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ vm x := by
    filter_upwards [mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp hv_p).1, hvm_ae]
      with x h0 hx
    simpa [hx] using h0
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ gm x := by
    filter_upwards [mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg_p).1, hgm_ae]
      with x h0 hx
    simpa [hx] using h0
  have hkl_k : ∀ k, ∫⁻ x, klPerspective (vm_seq k x) (gm_seq k x) ∂μ ≤ ENNReal.ofReal r := by
    intro k
    have hk_le := hmem (ns k)
    rw [klDivergence_of_mem (hmem_pair (ns k)).1 (hmem_pair (ns k)).2] at hk_le
    have hkl_ne_top : InformationTheory.klDiv (densityMeasure Ω (v_seq (ns k)))
        (densityMeasure Ω (g_seq (ns k))) ≠ ∞ := by
      intro htop; rw [htop, EReal.coe_ennreal_top] at hk_le
      exact EReal.coe_ne_top r (top_le_iff.mp hk_le)
    have hac_k : densityMeasure Ω (v_seq (ns k)) ≪ densityMeasure Ω (g_seq (ns k)) :=
      (InformationTheory.klDiv_ne_top_iff.mp hkl_ne_top).1
    obtain ⟨himp_k, hlin_k⟩ := klDiv_densityMeasure_eq_lintegral (hmem_pair (ns k)).1
      (hmem_pair (ns k)).2 hac_k
    have heq_k : (∫⁻ x, klPerspective (vm_seq k x) (gm_seq k x) ∂μ) =
        InformationTheory.klDiv (densityMeasure Ω (v_seq (ns k)))
          (densityMeasure Ω (g_seq (ns k))) := by
      rw [hlin_k]
      refine lintegral_congr_ae ?_
      filter_upwards [(Lp.aestronglyMeasurable (v_seq (ns k))).ae_eq_mk,
        (Lp.aestronglyMeasurable (g_seq (ns k))).ae_eq_mk, himp_k,
        mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp (hmem_pair (ns k)).2).1]
        with x hvx hgx himp hg0
      have hvx' : vm_seq k x = (v_seq (ns k) : Space3 → ℝ) x := hvx.symm
      have hgx' : gm_seq k x = (g_seq (ns k) : Space3 → ℝ) x := hgx.symm
      rw [hvx', hgx']
      by_cases hgp : 0 < (g_seq (ns k) : Space3 → ℝ) x
      · simp [klPerspective, hgp]
      · push Not at hgp
        have hg_z : (g_seq (ns k) : Space3 → ℝ) x = 0 := le_antisymm hgp hg0
        simp [klPerspective, himp hgp, hg_z]
    rw [heq_k]
    have hr_cast : (r : EReal) = (ENNReal.ofReal r).toEReal := by
      rw [EReal.coe_ennreal_ofReal, max_eq_left hr_nn]
    rw [hr_cast] at hk_le
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mp hk_le
  have hmeas_k : ∀ k, Measurable fun x ↦ klPerspective (vm_seq k x) (gm_seq k x) := fun k ↦
    measurable_klPerspective.comp
      (((Lp.aestronglyMeasurable (v_seq (ns k))).measurable_mk).prodMk
        ((Lp.aestronglyMeasurable (g_seq (ns k))).measurable_mk))
  have hfatou : (∫⁻ x, klPerspective (vm x) (gm x) ∂μ) ≤ ENNReal.ofReal r := by
    calc ∫⁻ x, klPerspective (vm x) (gm x) ∂μ
        ≤ ∫⁻ x, liminf (fun k ↦ klPerspective (vm_seq k x) (gm_seq k x)) atTop ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hae_v, hae_g, hv_seq_ae, hg_seq_ae, hvm_ae, hgm_ae, hv_nn, hg_nn]
            with x hvl hgl hvs hgs hvx hgx hvn hgn
          refine klPerspective_le_liminf_of_tendsto hvn hgn ?_ ?_
          · rw [← hvx]; exact hvl.congr hvs
          · rw [← hgx]; exact hgl.congr hgs
      _ ≤ liminf (fun k ↦ ∫⁻ x, klPerspective (vm_seq k x) (gm_seq k x) ∂μ) atTop :=
          lintegral_liminf_le hmeas_k
      _ ≤ ENNReal.ofReal r := liminf_le_of_frequently_le' (Frequently.of_forall hkl_k)
  have hbad_null : μ {x | gm x ≤ 0 ∧ 0 < vm x} = 0 := by
    have hbad_meas : MeasurableSet {x | gm x ≤ 0 ∧ 0 < vm x} :=
      (measurableSet_Iic.preimage hgm_meas).inter (measurableSet_Ioi.preimage hvm_meas)
    have htop_int : ∞ * μ {x | gm x ≤ 0 ∧ 0 < vm x} ≤ ENNReal.ofReal r := by
      calc ∞ * μ {x | gm x ≤ 0 ∧ 0 < vm x}
          = ∫⁻ _ in {x | gm x ≤ 0 ∧ 0 < vm x}, (∞ : ℝ≥0∞) ∂μ := by simp
        _ = ∫⁻ x in {x | gm x ≤ 0 ∧ 0 < vm x}, klPerspective (vm x) (gm x) ∂μ := by
            refine setLIntegral_congr_fun hbad_meas fun x hx ↦ ?_
            simp [klPerspective, not_lt.mpr hx.1, not_le.mpr hx.2]
        _ ≤ ∫⁻ x, klPerspective (vm x) (gm x) ∂μ :=
            lintegral_mono' Measure.restrict_le_self le_rfl
        _ ≤ ENNReal.ofReal r := hfatou
    by_contra hne
    rw [ENNReal.top_mul hne] at htop_int
    exact ENNReal.ofReal_ne_top (top_le_iff.mp htop_int)
  have hae_imp : ∀ᵐ x ∂μ, gm x ≤ 0 → vm x ≤ 0 := by
    rw [ae_iff]
    convert hbad_null using 2
    ext x; simp [not_imp, not_le]
  have hac_p : densityMeasure Ω v ≪ densityMeasure Ω g := by
    rw [hμv_eq, hμg_eq]
    exact absolutelyContinuous_densityMeasure_of_ae_imp hvm_meas hgm_meas hae_imp
  obtain ⟨himp_p, hlin_p⟩ := klDiv_densityMeasure_eq_lintegral hv_p hg_p hac_p
  have hr_cast : (r : EReal) = (ENNReal.ofReal r).toEReal := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hr_nn]
  rw [klDivergence_of_mem hv_p hg_p, hr_cast]
  refine EReal.coe_ennreal_le_coe_ennreal_iff.mpr ?_
  rw [hlin_p]
  refine le_trans (le_of_eq ?_) hfatou
  refine lintegral_congr_ae ?_
  filter_upwards [hvm_ae, hgm_ae, himp_p, hg_nn] with x hvx hgx himp hg0
  rw [hvx, hgx]
  by_cases hgp : 0 < gm x
  · simp [klPerspective, hgp]
  · push Not at hgp
    have hg_z : gm x = 0 := le_antisymm hgp hg0
    have hv_le : vm x ≤ 0 := by rw [← hvx]; exact himp (by rwa [hgx])
    simp [klPerspective, hv_le, hg_z]

/-- On any finite-volume open domain `Ω`, the functional `(v, g) ↦ klDivergence Ω v g` is jointly
lower semicontinuous on `LpSpace Ω 2 × LpSpace Ω 1`. -/
theorem lowerSemicontinuous_klDivergence {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) :
    LowerSemicontinuous (fun p : LpSpace Ω 2 × LpSpace Ω 1 ↦ klDivergence Ω p.1 p.2) := by
  rw [lowerSemicontinuous_iff_isClosed_preimage]
  intro y
  induction y with
  | bot =>
    have hemp :
        (fun p : LpSpace Ω 2 × LpSpace Ω 1 ↦ klDivergence Ω p.1 p.2) ⁻¹' Iic ⊥ = ∅ := by
      ext p; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_empty_iff_false, iff_false]
      exact klDivergence_ne_bot Ω p.1 p.2
    rw [hemp]; exact isClosed_empty
  | top =>
    have huniv :
        (fun p : LpSpace Ω 2 × LpSpace Ω 1 ↦ klDivergence Ω p.1 p.2) ⁻¹' Iic ⊤ = univ :=
      ext fun _ ↦ by simp
    rw [huniv]; exact isClosed_univ
  | coe r =>
    refine IsSeqClosed.isClosed fun seq p hmem hlim ↦ ?_
    exact klDivergence_le_of_tendsto hfin ((continuous_fst.tendsto _).comp hlim)
      ((continuous_snd.tendsto _).comp hlim) hmem

/-- For any finite-volume open domain `Ω` and `g : LpSpace Ω 1`, the functional
`v ↦ klDivergence Ω v g` is lower semicontinuous on `LpSpace Ω 2`. -/
theorem lowerSemicontinuous_klDivergence_left {Ω : Opens Space3}
    (hfin : volume (Ω : Set Space3) < ∞) (g : LpSpace Ω 1) :
    LowerSemicontinuous (fun v : LpSpace Ω 2 ↦ klDivergence Ω v g) :=
  (lowerSemicontinuous_klDivergence hfin).comp (continuous_id.prodMk continuous_const)

end Papers.arxiv_2108_03642
