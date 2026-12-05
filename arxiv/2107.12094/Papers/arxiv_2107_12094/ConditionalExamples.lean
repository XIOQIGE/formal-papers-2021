module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Herdegen, Johannes Muhle-Karbe,
   Florian Stebegg, "Liquidity Provision with Adverse Selection and Inventory Costs",
   arXiv:2107.12094 (v1), https://arxiv.org/abs/2107.12094. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12094.Defs
public import PaperLib.Probability.Density.LogConcaveConvolution
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.ConditionalExpectation
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Conditional Mean Examples (`arXiv:2107.12094`, Section 3.1)

Formalizes the effective-type bridge (`effDensity`, `condMean`, and `condExp`) together with
Examples 3.2 and 3.3 (repaired) of Herdegen, Muhle-Karbe, and Stebegg (`arXiv:2107.12094v1`,
`July26.tex:301-317`).

In `July26.tex:315-316` (Example 3.3), conditioning on `S - γc M = y` with
`S = Sbar + S^(1) + ... + S^(k)` gives `g(y) = Sbar + (k / (k + l)) * (y - Sbar)`, not
`Sbar + (k / (k + l)) * y`.
-/

public section

namespace Papers.arxiv_2107_12094

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory NNReal Real Topology

section GeneralBridge

private theorem integral_scaledPDF_neg_mul (F fM : ℝ → ℝ) {γc : ℝ} (hγ : γc ≠ 0) :
    (∫ v : ℝ, F v * scaledPDF (-γc) fM v) = ∫ m : ℝ, F (-γc * m) * fM m := by
  have h1 : (fun v : ℝ ↦ F v * scaledPDF (-γc) fM v) =
      fun v : ℝ ↦ |-γc|⁻¹ * (F (-γc * (v / (-γc))) * fM (v / (-γc))) := funext fun v ↦ by
    rw [scaledPDF_apply, mul_div_cancel₀ _ (neg_ne_zero.mpr hγ)]; ring
  rw [h1, integral_const_mul, Measure.integral_comp_div (fun m ↦ F (-γc * m) * fM m) (-γc),
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr (neg_ne_zero.mpr hγ)).ne', one_mul]

/-- Rewrites `pdfConv fS (scaledPDF (-γc) fM) y` as `effDensity fM fS γc y` for `γc ≠ 0`. -/
theorem pdfConv_scaledPDF_eq_effDensity (fM fS : ℝ → ℝ) {γc : ℝ} (hγ : γc ≠ 0) (y : ℝ) :
    pdfConv fS (scaledPDF (-γc) fM) y = effDensity fM fS γc y := by
  rw [pdfConv_apply, effDensity_def, integral_scaledPDF_neg_mul (fun v ↦ fS (y - v)) fM hγ]
  simp_rw [neg_mul, sub_neg_eq_add]

/-- Rewrites `condMeanConvPDF fS (scaledPDF (-γc) fM) y` as `condMean fM fS γc y` for `γc ≠ 0`. -/
theorem condMeanConvPDF_scaledPDF_eq_condMean (fM fS : ℝ → ℝ) {γc : ℝ} (hγ : γc ≠ 0) (y : ℝ) :
    condMeanConvPDF fS (scaledPDF (-γc) fM) y = condMean fM fS γc y := by
  rw [condMeanConvPDF_apply, condMean_def,
    integral_scaledPDF_neg_mul (fun v ↦ (y - v) * fS (y - v)) fM hγ,
    show (∫ v : ℝ, fS (y - v) * scaledPDF (-γc) fM v) = ∫ m : ℝ, fS (y + γc * m) * fM m by
      simpa only [pdfConv_apply, effDensity_def] using pdfConv_scaledPDF_eq_effDensity fM fS hγ y]
  simp_rw [neg_mul, sub_neg_eq_add]

/-- `effDensity fM fS γc` is an `IsLogConcavePDF` when `fM`, `fS` are and `γc ≠ 0`. -/
theorem isLogConcavePDF_effDensity_of_pdf {fM fS : ℝ → ℝ} (hfM : IsLogConcavePDF fM)
    (hfS : IsLogConcavePDF fS) {γc : ℝ} (hγ : γc ≠ 0) :
    IsLogConcavePDF (effDensity fM fS γc) := by
  rw [show effDensity fM fS γc = pdfConv fS (scaledPDF (-γc) fM) from
    funext fun y ↦ (pdfConv_scaledPDF_eq_effDensity fM fS hγ y).symm]
  exact isLogConcavePDF_pdfConv hfS (isLogConcavePDF_scaledPDF hfM (neg_ne_zero.mpr hγ))

/-- Strictly positive `IsLogConcavePDF`s yield strictly positive `effDensity` when `γc ≠ 0`. -/
theorem effDensity_pos_of_pdf {fM fS : ℝ → ℝ} (hfM : IsLogConcavePDF fM)
    (hfS : IsLogConcavePDF fS) (hfM_pos : ∀ m, 0 < fM m) (hfS_pos : ∀ s, 0 < fS s)
    {γc : ℝ} (hγ : γc ≠ 0) (y : ℝ) :
    0 < effDensity fM fS γc y :=
  (pdfConv_scaledPDF_eq_effDensity fM fS hγ y) ▸ pdfConv_pos hfS
    (isLogConcavePDF_scaledPDF hfM (neg_ne_zero.mpr hγ)) hfS_pos
    (scaledPDF_pos (neg_ne_zero.mpr hγ) hfM_pos) y

private theorem condExp_eq_zero_of_indep_comap {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε Y : Ω → ℝ} (hY : Measurable Y) (hε_int : Integrable ε μ)
    (hε_mean : ∫ ω, ε ω ∂μ = 0)
    (hε_ind : ∀ ε' : Ω → ℝ, ε' =ᵐ[μ] ε → Measurable ε' →
      Indep (MeasurableSpace.comap ε' inferInstance)
        (MeasurableSpace.comap Y inferInstance) μ) :
    μ[ε | MeasurableSpace.comap Y inferInstance] =ᵐ[μ] 0 := by
  let ε' := hε_int.aestronglyMeasurable.mk ε
  have hε'_ae : ε' =ᵐ[μ] ε := hε_int.aestronglyMeasurable.ae_eq_mk.symm
  have hε'_meas : Measurable ε' := hε_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  refine (condExp_congr_ae hε'_ae.symm).trans ((condExp_indep_eq hε'_meas.comap_le hY.comap_le
    (Measurable.of_comap_le le_rfl).stronglyMeasurable (hε_ind ε' hε'_ae hε'_meas)).trans ?_)
  filter_upwards with ω; rw [integral_congr_ae hε'_ae, hε_mean]; rfl

private theorem integrable_of_map_eq_withDensity_id {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : Ω → ℝ} (hX : Measurable X) {f : ℝ → ℝ} (hf : IsLogConcavePDF f)
    (hX_law : μ.map X = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) :
    Integrable X μ := by
  refine (integrable_map_measure measurable_id.aestronglyMeasurable hX.aemeasurable).mp ?_
  rw [hX_law, integrable_withDensity_iff_integrable_smul₀'
    hf.measurable.ennreal_ofReal.aemeasurable (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul, id_eq, mul_comm _ (f _),
    pow_one] using hf.integrable_pow_mul 1

private theorem iIndepFun_vecCons_three {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f0 f1 f2 : Ω → ℝ}
    (h0 : IndepFun f0 (fun ω ↦ (f1 ω, f2 ω)) μ) (h12 : IndepFun f1 f2 μ) :
    iIndepFun ![f0, f1, f2] μ := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro T sets hsets; classical
  let A : Fin 3 → Set ℝ := fun i ↦ if i ∈ T then sets i else Set.univ
  have hA (i : Fin 3) : MeasurableSet (A i) := by by_cases hi : i ∈ T <;> simp [A, hi, hsets]
  have hm (i : Fin 3) (ω : Ω) :
      (i ∈ T → ![f0, f1, f2] i ω ∈ sets i) ↔ ![f0, f1, f2] i ω ∈ A i := by
    by_cases hi : i ∈ T <;> simp [A, hi]
  have hinter : (⋂ i ∈ T, ![f0, f1, f2] i ⁻¹' sets i) =
      f0 ⁻¹' A 0 ∩ (f1 ⁻¹' A 1 ∩ f2 ⁻¹' A 2) := by
    ext ω; simp only [mem_iInter, mem_preimage, mem_inter_iff]
    refine ⟨fun h ↦ ⟨(hm 0 ω).mp (h 0), (hm 1 ω).mp (h 1), (hm 2 ω).mp (h 2)⟩, ?_⟩
    rintro ⟨a0, a1, a2⟩ i hi; fin_cases i
    · exact (hm 0 ω).mpr a0 hi
    · exact (hm 1 ω).mpr a1 hi
    · exact (hm 2 ω).mpr a2 hi
  have hall : (∏ i : Fin 3, μ (![f0, f1, f2] i ⁻¹' A i)) =
      ∏ i ∈ T, μ (![f0, f1, f2] i ⁻¹' sets i) :=
    (Finset.prod_subset (Finset.subset_univ T) fun i _ hi ↦ by simp [A, hi]).symm.trans
      (Finset.prod_congr rfl fun i hi ↦ by simp [A, hi])
  rw [hinter, ← hall, Fin.prod_univ_three, mul_assoc]
  change μ (f0 ⁻¹' A 0 ∩ (fun ω ↦ (f1 ω, f2 ω)) ⁻¹' (A 1 ×ˢ A 2)) =
    μ (f0 ⁻¹' A 0) * (μ (f1 ⁻¹' A 1) * μ (f2 ⁻¹' A 2))
  rw [h0.measure_inter_preimage_eq_mul (A 0) (A 1 ×ˢ A 2) (hA 0) ((hA 1).prod (hA 2)),
    show (fun ω ↦ (f1 ω, f2 ω)) ⁻¹' (A 1 ×ˢ A 2) = f1 ⁻¹' A 1 ∩ f2 ⁻¹' A 2 from rfl,
    h12.measure_inter_preimage_eq_mul (A 1) (A 2) (hA 1) (hA 2)]

private theorem integrable_fst_gaussian_prod {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    Integrable (Prod.fst : ℝ × α → ℝ) ((gaussianReal 0 1).prod ν) :=
  (integrable_map_measure measurable_id.aestronglyMeasurable measurable_fst.aemeasurable).mp
    (by rw [measurePreserving_fst.map_eq]; exact (memLp_id_gaussianReal 1).integrable le_rfl)

private theorem integral_fst_gaussian_prod {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] :
    ∫ ω : ℝ × α, ω.1 ∂((gaussianReal 0 1).prod ν) = 0 := by
  have h := integral_map (μ := (gaussianReal 0 1).prod ν)
    measurable_fst.aemeasurable measurable_id.aestronglyMeasurable
  rw [measurePreserving_fst.map_eq] at h
  simpa only [id_eq, integral_id_gaussianReal] using h.symm

/-- Under `AssType fM fS ε S M μ` with measurable `S`, `M` and `γc ≠ 0`, the conditional
expectation `E[S + ε | S - γc M]` agrees a.s. with `condMean fM fS γc (S - γc M)`. -/
theorem condExp_add_noise_ae_eq_condMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {fM fS : ℝ → ℝ} {ε S M : Ω → ℝ} (hAss : AssType fM fS ε S M μ)
    (hS : Measurable S) (hM : Measurable M) {γc : ℝ} (hγ : γc ≠ 0) :
    μ[fun ω ↦ S ω + ε ω | MeasurableSpace.comap (fun ω ↦ S ω - γc * M ω) inferInstance] =ᵐ[μ]
      fun ω ↦ condMean fM fS γc (S ω - γc * M ω) := by
  obtain ⟨_, hfM, hfM_pos, hfS, hfS_pos, hM_law, hS_law, hε_int, hε_mean, hInd⟩ :=
    assType_iff.mp hAss
  have hS_cond : μ[S | MeasurableSpace.comap (fun ω ↦ S ω - γc * M ω) inferInstance] =ᵐ[μ]
      fun ω ↦ condMean fM fS γc (S ω - γc * M ω) := by
    have h0 := condExp_add_ae_eq_condMeanConvPDF hS (hM.const_mul (-γc))
      ((hInd.indepFun (i := 1) (j := 2) (by decide)).comp measurable_id
        (measurable_const_mul (-γc))) hfS (isLogConcavePDF_scaledPDF hfM (neg_ne_zero.mpr hγ))
      hfS_pos (scaledPDF_pos (neg_ne_zero.mpr hγ) hfM_pos) hS_law
      (map_smul_eq_withDensity_scaledPDF hM.aemeasurable (neg_ne_zero.mpr hγ) hM_law)
    rw [show (fun ω ↦ S ω - γc * M ω) = fun ω ↦ S ω + -γc * M ω from funext fun ω ↦ by ring]
    filter_upwards [h0] with ω hω
    rw [hω, condMeanConvPDF_scaledPDF_eq_condMean fM fS hγ,
      show S ω + -γc * M ω = S ω - γc * M ω by ring]
  have hε_cond : μ[ε | MeasurableSpace.comap (fun ω ↦ S ω - γc * M ω) inferInstance] =ᵐ[μ] 0 := by
    refine condExp_eq_zero_of_indep_comap (hS.sub (hM.const_mul γc)) hε_int hε_mean
      fun ε' hε'_ae hε'_meas ↦ ?_
    have hInd' : iIndepFun ![ε', S, M] μ := (iIndepFun_congr fun i ↦ by
      fin_cases i <;> first | exact hε'_ae.symm | exact EventuallyEq.rfl).mp hInd
    exact (IndepFun_iff_Indep ε' (fun ω ↦ S ω - γc * M ω) μ).mp
      ((hInd'.indepFun_prodMk (fun i ↦ by fin_cases i <;> assumption) 1 2 0
        (by decide) (by decide)).symm.comp measurable_id
          (measurable_fst.sub (measurable_snd.const_mul γc)))
  refine (condExp_add (integrable_of_map_eq_withDensity_id hS hfS hS_law) hε_int _).trans ?_
  filter_upwards [hS_cond, hε_cond] with ω hSω hεω
  simp only [Pi.add_apply, hSω, hεω, Pi.zero_apply, add_zero]

end GeneralBridge

section GaussianExample

/-- Every nondegenerate Gaussian density `gaussianPDFReal m v` (`v ≠ 0`) is log-concave. -/
theorem isLogConcavePDF_gaussianPDFReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    IsLogConcavePDF (gaussianPDFReal m v) := by
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  refine isLogConcavePDF_iff.mpr ⟨gaussianPDFReal_nonneg m v, integrable_gaussianPDFReal m v,
    integral_gaussianPDFReal_eq_one m hv, ?_⟩
  have hconc : ConcaveOn ℝ univ (fun x : ℝ ↦ -(x - m) ^ 2 / (2 * (v : ℝ))) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; simp only [smul_eq_mul]
    have hlin : a * x + b * y - m = a * (x - m) + b * (y - m) :=
      calc _ = a * x + b * y - (a + b) * m := by rw [hab, one_mul]
        _ = _ := by ring
    have hid : a * (x - m) ^ 2 + b * (y - m) ^ 2 - (a * x + b * y - m) ^ 2 =
        a * b * (x - y) ^ 2 := by
      rw [hlin]
      calc _ = (a + b) * (a * (x - m) ^ 2 + b * (y - m) ^ 2) -
            (a * (x - m) + b * (y - m)) ^ 2 := by rw [hab, one_mul]
        _ = _ := by ring
    have hquad : (a * x + b * y - m) ^ 2 ≤ a * (x - m) ^ 2 + b * (y - m) ^ 2 := by
      linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]
    rw [neg_div, neg_div, neg_div]
    linarith [div_le_div_of_nonneg_right hquad (by positivity : (0 : ℝ) ≤ 2 * (v : ℝ)),
      show (a * (x - m) ^ 2 + b * (y - m) ^ 2) / (2 * (v : ℝ)) =
        a * ((x - m) ^ 2 / (2 * (v : ℝ))) + b * ((y - m) ^ 2 / (2 * (v : ℝ))) by ring]
  rw [show (fun x : ℝ ↦ ENNReal.ofReal (gaussianPDFReal m v x)) =
      (fun _ ↦ ENNReal.ofReal (√(2 * π * (v : ℝ)))⁻¹) *
        (fun x ↦ ENNReal.ofReal (Real.exp (-(x - m) ^ 2 / (2 * (v : ℝ))))) from funext fun x ↦ by
    simp only [gaussianPDFReal, Pi.mul_apply,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ (√(2 * π * (v : ℝ)))⁻¹)]]
  exact (TauCeti.logConcave_const _).mul (TauCeti.logConcave_ofReal_exp_iff.mpr hconc)

/-- **Example 2.10 (`\label{ex:normal}`), assumption verification**: nondegenerate Gaussian `M`
and `S` with independent zero-mean noise `ε` satisfy `AssType`. -/
theorem assType_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {μM μS : ℝ} {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    {ε S M : Ω → ℝ} (hM : Measure.map M μ = gaussianReal μM vM)
    (hS : Measure.map S μ = gaussianReal μS vS) (hε_int : Integrable ε μ)
    (hε_mean : ∫ x, ε x ∂μ = 0) (hInd : iIndepFun ![ε, S, M] μ) :
    AssType (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) ε S M μ :=
  assType_iff.mpr ⟨inferInstance, isLogConcavePDF_gaussianPDFReal μM hvM,
    fun m ↦ gaussianPDFReal_pos μM vM m hvM, isLogConcavePDF_gaussianPDFReal μS hvS,
    fun s ↦ gaussianPDFReal_pos μS vS s hvS,
    by simpa only [gaussianPDF_def] using hM.trans (gaussianReal_of_var_ne_zero μM hvM),
    by simpa only [gaussianPDF_def] using hS.trans (gaussianReal_of_var_ne_zero μS hvS),
    hε_int, hε_mean, hInd⟩

private theorem gaussianPDFReal_conv_factor (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0)
    (hvS : vS ≠ 0) (γc y m : ℝ) :
    let vY : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
    let vStar : ℝ≥0 := ⟨((vS : ℝ) * (vM : ℝ)) / (vY : ℝ), by positivity⟩
    let mStar : ℝ := ((vS : ℝ) * μM + γc * (vM : ℝ) * (μS - y)) / (vY : ℝ)
    gaussianPDFReal μS vS (y + γc * m) * gaussianPDFReal μM vM m =
      gaussianPDFReal (μS - γc * μM) vY y * gaussianPDFReal mStar vStar m := by
  intro vY vStar mStar
  have hvS_pos : (0 : ℝ) < vS := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvS)
  have hvM_pos : (0 : ℝ) < vM := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvM)
  have hvY_coe : (vY : ℝ) = (vS : ℝ) + γc ^ 2 * (vM : ℝ) := rfl
  have hvStar_coe : (vStar : ℝ) = ((vS : ℝ) * (vM : ℝ)) / (vY : ℝ) := rfl
  have hvY_pos : (0 : ℝ) < (vY : ℝ) := by rw [hvY_coe]; positivity
  have hvStar_pos : (0 : ℝ) < (vStar : ℝ) := by rw [hvStar_coe]; positivity
  have hsqrt : √(2 * π * (vS : ℝ)) * √(2 * π * (vM : ℝ)) =
      √(2 * π * (vY : ℝ)) * √(2 * π * (vStar : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; rw [hvStar_coe]; field_simp
  have hexp : -(y + γc * m - μS) ^ 2 / (2 * (vS : ℝ)) + -(m - μM) ^ 2 / (2 * (vM : ℝ)) =
      -(y - (μS - γc * μM)) ^ 2 / (2 * (vY : ℝ)) + -(m - mStar) ^ 2 / (2 * (vStar : ℝ)) := by
    dsimp only [mStar]; rw [hvStar_coe, hvY_coe]; field_simp; ring
  simp only [gaussianPDFReal]
  rw [mul_mul_mul_comm, ← Real.exp_add, hexp, Real.exp_add, ← mul_inv, hsqrt, mul_inv]; ring

/-- **Example 2.10 (`\label{ex:normal}`), effective type density**: for Gaussian `M` and `S`,
`Y = S - γc M` has Gaussian density with mean `μS - γc * μM` and variance `vS + γc^2 * vM`. -/
theorem effDensity_gaussian (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (γc y : ℝ) :
    effDensity (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc y =
      gaussianPDFReal (μS - γc * μM) (vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM) y := by
  let vY : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  let vStar : ℝ≥0 := ⟨((vS : ℝ) * (vM : ℝ)) / (vY : ℝ), by positivity⟩
  let mStar : ℝ := ((vS : ℝ) * μM + γc * (vM : ℝ) * (μS - y)) / (vY : ℝ)
  have hvS_pos : (0 : ℝ) < vS := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvS)
  have hvM_pos : (0 : ℝ) < vM := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvM)
  have hvY_coe : (vY : ℝ) = (vS : ℝ) + γc ^ 2 * (vM : ℝ) := rfl
  have hvY_pos : (0 : ℝ) < (vY : ℝ) := by rw [hvY_coe]; positivity
  have hvStar_ne : vStar ≠ 0 := by
    rw [← NNReal.coe_ne_zero]; change ((vS : ℝ) * (vM : ℝ)) / (vY : ℝ) ≠ 0; positivity
  rw [effDensity_def]; simp_rw [gaussianPDFReal_conv_factor μM μS hvM hvS γc y]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one mStar hvStar_ne, mul_one]

/-- **Example 2.10 (`\label{eq:projection}`), conditional mean**: for Gaussian `M` and `S`,
`condMean` equals `(1 - β) * μS + β * γc * μM + β * y` where `β = vS / (vS + γc^2 * vM)`. -/
theorem condMean_gaussian (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (γc y : ℝ) :
    let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc y =
      (1 - β) * μS + β * γc * μM + β * y := by
  intro β
  let vY : ℝ≥0 := vS + ⟨γc ^ 2, sq_nonneg γc⟩ * vM
  let vStar : ℝ≥0 := ⟨((vS : ℝ) * (vM : ℝ)) / (vY : ℝ), by positivity⟩
  let mStar : ℝ := ((vS : ℝ) * μM + γc * (vM : ℝ) * (μS - y)) / (vY : ℝ)
  have hvS_pos : (0 : ℝ) < vS := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvS)
  have hvM_pos : (0 : ℝ) < vM := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvM)
  have hvY_coe : (vY : ℝ) = (vS : ℝ) + γc ^ 2 * (vM : ℝ) := rfl
  have hvY_pos : (0 : ℝ) < (vY : ℝ) := by rw [hvY_coe]; positivity
  have hvStar_ne : vStar ≠ 0 := by
    rw [← NNReal.coe_ne_zero]; change ((vS : ℝ) * (vM : ℝ)) / (vY : ℝ) ≠ 0; positivity
  have hm_int : Integrable (fun m : ℝ ↦ m * gaussianPDFReal mStar vStar m) volume := by
    have h1 := (memLp_id_gaussianReal (μ := mStar) (v := vStar) 1).integrable le_rfl
    rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      hvStar_ne] at h1
    simpa only [smul_eq_mul, id_eq, mul_comm _ (gaussianPDFReal mStar vStar _)] using h1
  have hm_val : ∫ m : ℝ, m * gaussianPDFReal mStar vStar m = mStar := by
    have h1 := integral_id_gaussianReal (μ := mStar) (v := vStar)
    rw [integral_gaussianReal_eq_integral_smul hvStar_ne] at h1
    simpa only [smul_eq_mul, mul_comm _ (gaussianPDFReal mStar vStar _)] using h1
  have hnum : (∫ m : ℝ, (y + γc * m) * gaussianPDFReal μS vS (y + γc * m) *
      gaussianPDFReal μM vM m) = gaussianPDFReal (μS - γc * μM) vY y * (y + γc * mStar) := by
    simp_rw [show ∀ m, (y + γc * m) * gaussianPDFReal μS vS (y + γc * m) *
        gaussianPDFReal μM vM m = gaussianPDFReal (μS - γc * μM) vY y *
        ((y + γc * m) * gaussianPDFReal mStar vStar m) from fun m ↦ by
      rw [mul_assoc, gaussianPDFReal_conv_factor μM μS hvM hvS γc y m]; ring, integral_const_mul]
    congr 1
    rw [show (fun m : ℝ ↦ (y + γc * m) * gaussianPDFReal mStar vStar m) = fun m ↦
        y * gaussianPDFReal mStar vStar m + γc * (m * gaussianPDFReal mStar vStar m) from
        funext fun m ↦ by ring,
      integral_add ((integrable_gaussianPDFReal mStar vStar).const_mul y) (hm_int.const_mul γc),
      integral_const_mul, integral_const_mul,
      integral_gaussianPDFReal_eq_one mStar hvStar_ne, hm_val, mul_one]
  rw [condMean_def, hnum,
    show (∫ m : ℝ, gaussianPDFReal μS vS (y + γc * m) * gaussianPDFReal μM vM m) =
      gaussianPDFReal (μS - γc * μM) vY y from by
      simpa only [effDensity_def] using effDensity_gaussian μM μS hvM hvS γc y,
    mul_div_cancel_left₀ _ (gaussianPDFReal_pos (μS - γc * μM) vY y
      (NNReal.coe_ne_zero.mp hvY_pos.ne')).ne']
  dsimp only [β, mStar]; rw [hvY_coe]; field_simp; ring

/-- **Example 2.10 (`\label{eq:projection}`), second form**: rewrites `condMean` in terms of
`μY = μS - γc * μM` as `(1 - β) * μY + γc * μM + β * y`. -/
theorem condMean_gaussian_eq_proj (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    (γc y : ℝ) :
    let μY := μS - γc * μM
    let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc y =
      (1 - β) * μY + γc * μM + β * y := by
  rw [condMean_gaussian μM μS hvM hvS γc y]; ring

/-- For nondegenerate Gaussian `M`, `S` and `γc ≠ 0`, `β = vS / (vS + γc^2 * vM) ∈ (0, 1)`. -/
theorem condMean_gaussian_slope_mem_Ioo {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    {γc : ℝ} (hγ : γc ≠ 0) :
    let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
    0 < β ∧ β < 1 := by
  have hvS_pos : (0 : ℝ) < vS := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvS)
  have hterm_pos : 0 < γc ^ 2 * (vM : ℝ) :=
    mul_pos (sq_pos_of_ne_zero hγ) (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvM))
  exact ⟨div_pos hvS_pos (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-- For nondegenerate Gaussian `M`, `S` and `γc ≠ 0`, `condMean` satisfies `AssGOli`. -/
theorem assGOli_condMean_gaussian (μM μS : ℝ) {vM vS : ℝ≥0} (hvM : vM ≠ 0) (hvS : vS ≠ 0)
    {γc : ℝ} (hγ : γc ≠ 0) :
    AssGOli (condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc) := by
  let β := (vS : ℝ) / ((vS : ℝ) + γc ^ 2 * (vM : ℝ))
  let c₀ := (1 - β) * μS + β * γc * μM
  have hderiv (w : ℝ) : deriv (fun y : ℝ ↦ c₀ + β * y) w = β :=
    (by simpa using ((hasDerivAt_id w).const_mul β).const_add c₀ :
      HasDerivAt (fun y : ℝ ↦ c₀ + β * y) β w).deriv
  rw [assGOli_iff, show condMean (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) γc =
    fun y ↦ c₀ + β * y from funext fun y ↦ condMean_gaussian μM μS hvM hvS γc y]
  exact ⟨contDiff_const.add (contDiff_const.mul contDiff_id), β,
    (condMean_gaussian_slope_mem_Ioo hvM hvS hγ).2,
    Eventually.of_forall fun w ↦ (hderiv w).le, Eventually.of_forall fun w ↦ (hderiv w).le⟩

/-- Concrete joint product-space witness for Example 2.10 (`\label{ex:normal}`) on `ℝ × ℝ × ℝ`. -/
theorem exists_assType_gaussian_witness (μM μS : ℝ) {vM vS : ℝ≥0}
    (hvM : vM ≠ 0) (hvS : vS ≠ 0) :
    ∃ (ε S M : ℝ × ℝ × ℝ → ℝ) (μ : Measure (ℝ × ℝ × ℝ)),
      IsProbabilityMeasure μ ∧ Measurable ε ∧ Measurable S ∧ Measurable M ∧
      Measure.map M μ = gaussianReal μM vM ∧ Measure.map S μ = gaussianReal μS vS ∧
      Integrable ε μ ∧ (∫ x, ε x ∂μ = 0) ∧ iIndepFun ![ε, S, M] μ ∧
      AssType (gaussianPDFReal μM vM) (gaussianPDFReal μS vS) ε S M μ := by
  let μ : Measure (ℝ × ℝ × ℝ) :=
    (gaussianReal 0 1).prod ((gaussianReal μS vS).prod (gaussianReal μM vM))
  let S : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.1; let M : ℝ × ℝ × ℝ → ℝ := fun ω ↦ ω.2.2
  have hS_meas : Measurable S := measurable_fst.comp measurable_snd
  have hM_meas : Measurable M := measurable_snd.comp measurable_snd
  have hS_law : μ.map S = gaussianReal μS vS := by
    change μ.map (Prod.fst ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_fst measurable_snd, measurePreserving_snd.map_eq,
      measurePreserving_fst.map_eq]
  have hM_law : μ.map M = gaussianReal μM vM := by
    change μ.map (Prod.snd ∘ Prod.snd) = _
    rw [← Measure.map_map measurable_snd measurable_snd, measurePreserving_snd.map_eq,
      measurePreserving_snd.map_eq]
  have h0 : IndepFun Prod.fst (fun ω ↦ (S ω, M ω)) μ := indepFun_prod measurable_id measurable_id
  have h12 : IndepFun S M μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hS_meas.aemeasurable hM_meas.aemeasurable]
    change μ.map Prod.snd = (μ.map S).prod (μ.map M)
    rw [measurePreserving_snd.map_eq, hS_law, hM_law]
  have hInd := iIndepFun_vecCons_three h0 h12
  exact ⟨Prod.fst, S, M, μ, inferInstance, measurable_fst, hS_meas, hM_meas, hM_law, hS_law,
    integrable_fst_gaussian_prod _, integral_fst_gaussian_prod _, hInd, assType_gaussian hvM hvS
    hM_law hS_law (integrable_fst_gaussian_prod _) (integral_fst_gaussian_prod _) hInd⟩

end GaussianExample

section SameDistributionExample

/-- `(n + 1)`-fold additive convolution density (`iterConv f₀ 0 = f₀`). -/
noncomputable def iterConv (f₀ : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => f₀
  | n + 1 => pdfConv f₀ (iterConv f₀ n)

/-- Base case of `iterConv`. -/
@[simp, grind =] theorem iterConv_zero (f₀ : ℝ → ℝ) : iterConv f₀ 0 = f₀ := by rfl

/-- Recursive step of `iterConv`. -/
@[simp, grind =] theorem iterConv_succ (f₀ : ℝ → ℝ) (n : ℕ) :
    iterConv f₀ (n + 1) = pdfConv f₀ (iterConv f₀ n) := by rfl

/-- Iterated convolution preserves `IsLogConcavePDF`. -/
theorem isLogConcavePDF_iterConv {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀) :
    ∀ n : ℕ, IsLogConcavePDF (iterConv f₀ n)
  | 0 => hf₀
  | n + 1 => isLogConcavePDF_pdfConv hf₀ (isLogConcavePDF_iterConv hf₀ n)

/-- Iterated convolution preserves strict positivity. -/
theorem iterConv_pos {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀) (hf₀_pos : ∀ x, 0 < f₀ x) :
    ∀ (n : ℕ) (x : ℝ), 0 < iterConv f₀ n x
  | 0, x => hf₀_pos x
  | n + 1, x => pdfConv_pos hf₀ (isLogConcavePDF_iterConv hf₀ n) hf₀_pos
      (iterConv_pos hf₀ hf₀_pos n) x

/-- Translation preserves `IsLogConcavePDF`. -/
theorem isLogConcavePDF_comp_sub_right {f : ℝ → ℝ} (hf : IsLogConcavePDF f) (c : ℝ) :
    IsLogConcavePDF (fun x ↦ f (x - c)) := by
  refine isLogConcavePDF_iff.mpr ⟨fun x ↦ hf.nonneg (x - c), hf.integrable.comp_sub_right c,
    (integral_sub_right_eq_self f c).trans hf.integral_eq_one, ?_⟩
  rw [TauCeti.logConcave_def]; intro x y a b ha hb hab; simp only [smul_eq_mul]
  have hsub : a * x + b * y - c = a * (x - c) + b * (y - c) :=
    calc _ = a * x + b * y - (a + b) * c := by rw [hab, one_mul]
      _ = _ := by ring
  rw [hsub]; exact hf.logConcave.rpow_mul_rpow_le (x := x - c) (y := y - c) ha hb hab

/-- Law of the sum of `n + 1` i.i.d. variables with `IsLogConcavePDF` `f₀`. -/
theorem map_sum_eq_withDensity_iterConv (n : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Fin (n + 1) → Ω → ℝ}
    (hZ_meas : ∀ i, Measurable (Z i)) (hZ_indep : iIndepFun Z μ)
    {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀)
    (hZ_law : ∀ i, μ.map (Z i) = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :
    μ.map (fun ω ↦ ∑ i : Fin (n + 1), Z i ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f₀ n x) := by
  induction n with
  | zero =>
    rw [show (fun ω ↦ ∑ i : Fin 1, Z i ω) = Z 0 from funext fun ω ↦ Fin.sum_univ_one _,
      iterConv_zero]; exact hZ_law 0
  | succ n ih =>
    have htail := ih (fun i ↦ hZ_meas i.succ) (hZ_indep.precomp (Fin.succ_injective (n + 1)))
      (fun i ↦ hZ_law i.succ)
    have h0_tail : IndepFun (Z 0) (fun ω ↦ ∑ i : Fin (n + 1), Z i.succ ω) μ := by
      have hind := (hZ_indep.indepFun_finsetSum_of_notMem hZ_meas
        (by simp : (0 : Fin (n + 2)) ∉ Finset.univ.image Fin.succ)).symm
      rwa [show (∑ j ∈ Finset.univ.image Fin.succ, Z j) =
          fun ω ↦ ∑ i : Fin (n + 1), Z i.succ ω from funext fun ω ↦ by
        simp only [Finset.sum_apply]
        exact Finset.sum_image fun a _ b _ hab ↦ Fin.succ_injective (n + 1) hab] at hind
    rw [show (fun ω ↦ ∑ i : Fin (n + 2), Z i ω) = fun ω ↦ Z 0 ω + ∑ i : Fin (n + 1), Z i.succ ω
        from funext fun ω ↦ Fin.sum_univ_succ _, iterConv_succ]
    exact h0_tail.map_add_eq_withDensity_pdfConv (hZ_meas 0).aemeasurable
      (Finset.measurable_sum Finset.univ fun i _ ↦ hZ_meas i.succ).aemeasurable hf₀
      (isLogConcavePDF_iterConv hf₀ n) (hZ_law 0) htail

private theorem sum_castAdd_sub_natAdd {k l : ℕ} {γc : ℝ} (hγ : γc ≠ 0) (Sbar : ℝ)
    (x : Fin (k + l) → ℝ) :
    (Sbar + ∑ i : Fin k, x (Fin.castAdd l i)) -
        γc * (-(γc⁻¹) * ∑ j : Fin l, x (Fin.natAdd k j)) =
      Sbar + ∑ r : Fin (k + l), x r := by
  rw [show γc * (-(γc⁻¹) * ∑ j : Fin l, x (Fin.natAdd k j)) =
      -(∑ j : Fin l, x (Fin.natAdd k j)) by field_simp,
    sub_neg_eq_add, add_assoc, ← Fin.sum_univ_add (fun r ↦ x r)]

/-- **Example 2.11 (`\label{ex:same}`), coordinate symmetry**: swapping `r₁` and `r₂` preserves
both the joint law and `S - γc M`, so `E[X r₁ | S - γc M] = E[X r₂ | S - γc M]` a.s. -/
theorem condExp_same_coord_eq {k l : ℕ} {γc : ℝ} (hγ : γc ≠ 0) (Sbar : ℝ)
    {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (k + l) → Ω → ℝ} (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ r, μ.map (X r) = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    (r₁ r₂ : Fin (k + l)) :
    let S : Ω → ℝ := fun ω ↦ Sbar + ∑ i : Fin k, X (Fin.castAdd l i) ω
    let M : Ω → ℝ := fun ω ↦ -(γc⁻¹) * ∑ j : Fin l, X (Fin.natAdd k j) ω
    μ[X r₁ | MeasurableSpace.comap (fun ω ↦ S ω - γc * M ω) inferInstance] =ᵐ[μ]
      μ[X r₂ | MeasurableSpace.comap (fun ω ↦ S ω - γc * M ω) inferInstance] := by
  intro S M; let Y : Ω → ℝ := fun ω ↦ S ω - γc * M ω
  have hY_sum (ω : Ω) : Y ω = Sbar + ∑ r : Fin (k + l), X r ω :=
    sum_castAdd_sub_natAdd hγ Sbar fun r ↦ X r ω
  have hY_meas : Measurable Y := (show Y = fun ω ↦ Sbar + ∑ r : Fin (k + l), X r ω from
    funext hY_sum) ▸ measurable_const.add (Finset.measurable_sum Finset.univ fun r _ ↦ hX_meas r)
  let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
  have hν_prob : IsProbabilityMeasure ν := hf₀.isProbabilityMeasure_withDensity
  let Φ : Ω → (Fin (k + l) → ℝ) := fun ω r ↦ X r ω
  have hΦ_law : μ.map Φ = Measure.pi fun _ : Fin (k + l) ↦ ν := by
    rw [hX_indep.map_fun_eq_pi_map fun r ↦ (hX_meas r).aemeasurable]
    congr 1; funext r; exact hX_law r
  let sumPlus : (Fin (k + l) → ℝ) → ℝ := fun x ↦ Sbar + ∑ r : Fin (k + l), x r
  have hsumPlus_meas : Measurable sumPlus :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun r _ ↦ measurable_pi_apply r)
  let σ : Equiv.Perm (Fin (k + l)) := Equiv.swap r₁ r₂
  let e : (Fin (k + l) → ℝ) ≃ᵐ (Fin (k + l) → ℝ) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin (k + l) ↦ ℝ) σ
  refine (ae_eq_condExp_of_forall_setIntegral_eq hY_meas.comap_le
    (integrable_of_map_eq_withDensity_id (hX_meas r₁) hf₀ (hX_law r₁))
    (fun _ _ _ ↦ integrable_condExp.integrableOn) (fun s hs _ ↦ ?_)
    stronglyMeasurable_condExp.aestronglyMeasurable).symm
  obtain ⟨B, hB, rfl⟩ := hs
  rw [setIntegral_condExp hY_meas.comap_le
    (integrable_of_map_eq_withDensity_id (hX_meas r₂) hf₀ (hX_law r₂)) ⟨B, hB, rfl⟩]
  have hinter_eq (r : Fin (k + l)) :
      ∫ ω in Y ⁻¹' B, X r ω ∂μ = ∫ x in sumPlus ⁻¹' B, x r ∂(Measure.pi fun _ ↦ ν) := by
    rw [show Y ⁻¹' B = Φ ⁻¹' (sumPlus ⁻¹' B) from by ext ω; simp [hY_sum ω, sumPlus, Φ], ← hΦ_law]
    exact (setIntegral_map (hsumPlus_meas hB) (measurable_pi_apply r).aestronglyMeasurable
      (measurable_pi_iff.mpr hX_meas).aemeasurable).symm
  have hswap := (measurePreserving_piCongrLeft (fun _ : Fin (k + l) ↦ ν) σ)
    |>.setIntegral_preimage_emb e.measurableEmbedding (fun x : Fin (k + l) → ℝ ↦ x r₂)
      (sumPlus ⁻¹' B)
  have he_sum (x : Fin (k + l) → ℝ) : sumPlus (e x) = sumPlus x := by
    dsimp only [sumPlus]; congr 1
    exact (Equiv.sum_comp σ _).symm.trans (Finset.sum_congr rfl fun r _ ↦
      MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ ↦ ℝ) x r)
  rw [show e ⁻¹' (sumPlus ⁻¹' B) = sumPlus ⁻¹' B from by ext x; simp [he_sum x]] at hswap
  rw [hinter_eq r₂, hinter_eq r₁, ← hswap]
  exact setIntegral_congr_fun (hsumPlus_meas hB) fun x _ ↦ by
    simpa [σ] using MeasurableEquiv.piCongrLeft_apply_apply σ (β := fun _ ↦ ℝ) x r₁

/-- **Example 2.11 (`\label{ex:same}`, repaired), conditional expectation identity**:
`E[S + ε | S - γc M] = Sbar + (k / (k + l)) * ((S - γc M) - Sbar)` almost surely. -/
theorem condExp_same_ae_eq {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {γc : ℝ} (hγ : γc ≠ 0)
    (Sbar : ℝ) {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (k + l) → Ω → ℝ} (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ r, μ.map (X r) = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    {ε : Ω → ℝ} (hε_int : Integrable ε μ) (hε_mean : ∫ ω, ε ω ∂μ = 0)
    (hε_indep : IndepFun ε (fun ω r ↦ X r ω) μ) :
    let S : Ω → ℝ := fun ω ↦ Sbar + ∑ i : Fin k, X (Fin.castAdd l i) ω
    let M : Ω → ℝ := fun ω ↦ -(γc⁻¹) * ∑ j : Fin l, X (Fin.natAdd k j) ω
    μ[fun ω ↦ S ω + ε ω | MeasurableSpace.comap (fun ω ↦ S ω - γc * M ω) inferInstance] =ᵐ[μ]
      fun ω ↦ Sbar + ((k : ℝ) / ((k : ℝ) + (l : ℝ))) * ((S ω - γc * M ω) - Sbar) := by
  intro S M; let Y : Ω → ℝ := fun ω ↦ S ω - γc * M ω
  have hY_sum (ω : Ω) : Y ω = Sbar + ∑ r : Fin (k + l), X r ω :=
    sum_castAdd_sub_natAdd hγ Sbar fun r ↦ X r ω
  have hY_meas : Measurable Y := (show Y = fun ω ↦ Sbar + ∑ r : Fin (k + l), X r ω from
    funext hY_sum) ▸ measurable_const.add (Finset.measurable_sum Finset.univ fun r _ ↦ hX_meas r)
  have hX_int (r : Fin (k + l)) : Integrable (X r) μ :=
    integrable_of_map_eq_withDensity_id (hX_meas r) hf₀ (hX_law r)
  let r₀ : Fin (k + l) := ⟨0, Nat.lt_of_lt_of_le hk (Nat.le_add_right k l)⟩
  have hcoord (r : Fin (k + l)) : μ[X r | MeasurableSpace.comap Y inferInstance] =ᵐ[μ]
      μ[X r₀ | MeasurableSpace.comap Y inferInstance] :=
    condExp_same_coord_eq hγ Sbar hf₀ hX_meas hX_indep hX_law r r₀
  have hsum_ce : μ[fun ω ↦ ∑ r : Fin (k + l), X r ω | MeasurableSpace.comap Y inferInstance] =ᵐ[μ]
      fun ω ↦ ((k : ℝ) + (l : ℝ)) * μ[X r₀ | MeasurableSpace.comap Y inferInstance] ω := by
    have h1 := condExp_finsetSum (s := Finset.univ) (fun r _ ↦ hX_int r)
      (MeasurableSpace.comap Y inferInstance)
    rw [show (∑ r : Fin (k + l), X r) = fun ω ↦ ∑ r : Fin (k + l), X r ω from
      funext fun ω ↦ Finset.sum_apply ω Finset.univ X] at h1
    refine h1.trans ?_; filter_upwards [ae_all_iff.mpr hcoord] with ω hω
    simp only [Finset.sum_apply, hω, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_add]
  have hsum_self : μ[fun ω ↦ ∑ r : Fin (k + l), X r ω | MeasurableSpace.comap Y inferInstance] =
      fun ω ↦ Y ω - Sbar := by
    have hsm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun ω ↦ ∑ r : Fin (k + l), X r ω) :=
      (show (fun ω ↦ ∑ r : Fin (k + l), X r ω) = fun ω ↦ Y ω - Sbar from
        funext fun ω ↦ by rw [hY_sum ω]; ring) ▸ ((Measurable.of_comap_le
          (m₁ := MeasurableSpace.comap Y inferInstance) le_rfl).sub_const Sbar).stronglyMeasurable
    rw [condExp_of_stronglyMeasurable hY_meas.comap_le hsm
      (integrable_finsetSum Finset.univ fun r _ ↦ hX_int r)]; ext ω; rw [hY_sum ω]; ring
  have hkl_pos : (0 : ℝ) < (k : ℝ) + (l : ℝ) :=
    add_pos (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hl)
  have hXr_val (r : Fin (k + l)) : μ[X r | MeasurableSpace.comap Y inferInstance] =ᵐ[μ]
      fun ω ↦ (Y ω - Sbar) / ((k : ℝ) + (l : ℝ)) := by
    refine (hcoord r).trans ?_; filter_upwards [hsum_ce] with ω hω
    rw [hsum_self] at hω; dsimp only at hω; rw [hω, mul_div_cancel_left₀ _ hkl_pos.ne']
  have hS_int : Integrable S μ := (integrable_const Sbar).add
    (integrable_finsetSum Finset.univ fun (i : Fin k) _ ↦ hX_int (Fin.castAdd l i))
  have hS_ce : μ[S | MeasurableSpace.comap Y inferInstance] =ᵐ[μ]
      fun ω ↦ Sbar + ((k : ℝ) / ((k : ℝ) + (l : ℝ))) * (Y ω - Sbar) := by
    have hS_add := condExp_add (integrable_const Sbar)
      (integrable_finsetSum Finset.univ fun (i : Fin k) _ ↦ hX_int (Fin.castAdd l i))
      (MeasurableSpace.comap Y inferInstance)
    have hS_sum := condExp_finsetSum (s := Finset.univ)
      (fun (i : Fin k) _ ↦ hX_int (Fin.castAdd l i)) (MeasurableSpace.comap Y inferInstance)
    rw [show (∑ i : Fin k, X (Fin.castAdd l i)) = fun ω ↦ ∑ i : Fin k, X (Fin.castAdd l i) ω from
      funext fun ω ↦ Finset.sum_apply ω Finset.univ _] at hS_sum
    rw [condExp_const hY_meas.comap_le Sbar] at hS_add
    refine hS_add.trans ?_
    filter_upwards [hS_sum, ae_all_iff.mpr fun (i : Fin k) ↦ hXr_val (Fin.castAdd l i)]
      with ω hsum hω
    simp only [Pi.add_apply, Finset.sum_apply] at hsum ⊢
    rw [hsum]; simp_rw [hω, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
  have hε_ce : μ[ε | MeasurableSpace.comap Y inferInstance] =ᵐ[μ] 0 := by
    refine condExp_eq_zero_of_indep_comap hY_meas hε_int hε_mean fun ε' hε'_ae _ ↦ ?_
    rw [show Y = (fun x : Fin (k + l) → ℝ ↦ Sbar + ∑ r, x r) ∘ (fun ω r ↦ X r ω) from
      funext hY_sum]
    exact (IndepFun_iff_Indep ε' _ μ).mp ((hε_indep.congr hε'_ae.symm EventuallyEq.rfl).comp
      measurable_id (measurable_const.add (Finset.measurable_sum Finset.univ fun r _ ↦
        measurable_pi_apply r)))
  refine (condExp_add hS_int hε_int (MeasurableSpace.comap Y inferInstance)).trans ?_
  filter_upwards [hS_ce, hε_ce] with ω hSω hεω
  simp only [Pi.add_apply, hSω, hεω, Pi.zero_apply, add_zero, Y]

private theorem map_finSum_eq_withDensity {m n : ℕ} (hm : 1 ≤ m) (ι : Fin m → Fin n)
    (hι : Function.Injective ι) {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin n → Ω → ℝ} (hX_meas : ∀ r, Measurable (X r)) (hX_indep : iIndepFun X μ)
    (hX_law : ∀ r, μ.map (X r) = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) :
    μ.map (fun ω ↦ ∑ i : Fin m, X (ι i) ω) =
      volume.withDensity fun x ↦ ENNReal.ofReal (iterConv f₀ (m - 1) x) := by
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm)
  have hlaw := map_sum_eq_withDensity_iterConv (m - 1) (fun i ↦ hX_meas (ι (e i)))
    (hX_indep.precomp (g := fun i ↦ ι (e i)) (hι.comp e.injective)) hf₀ (fun i ↦ hX_law _)
  rwa [show (fun ω ↦ ∑ i : Fin (m - 1 + 1), X (ι (e i)) ω) = fun ω ↦ ∑ i : Fin m, X (ι i) ω from
    funext fun ω ↦ e.sum_comp (fun i ↦ X (ι i) ω)] at hlaw

/-- **Example 2.11 (`\label{ex:same}`), `AssType` verification**: the signal `S` and inventory `M`
constructed from `k + l` i.i.d. log-concave components satisfy `AssType`. -/
theorem assType_same {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {γc : ℝ} (hγ : γc ≠ 0)
    (Sbar : ℝ) {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀) (hf₀_pos : ∀ x, 0 < f₀ x)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Fin (k + l) → Ω → ℝ} (hX_meas : ∀ r, Measurable (X r))
    (hX_indep : iIndepFun X μ)
    (hX_law : ∀ r, μ.map (X r) = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
    {ε : Ω → ℝ} (hε_int : Integrable ε μ) (hε_mean : ∫ ω, ε ω ∂μ = 0)
    (hε_indep : IndepFun ε (fun ω r ↦ X r ω) μ) :
    let fS : ℝ → ℝ := fun s ↦ iterConv f₀ (k - 1) (s - Sbar)
    let fM : ℝ → ℝ := scaledPDF (-γc⁻¹) (iterConv f₀ (l - 1))
    let S : Ω → ℝ := fun ω ↦ Sbar + ∑ i : Fin k, X (Fin.castAdd l i) ω
    let M : Ω → ℝ := fun ω ↦ -(γc⁻¹) * ∑ j : Fin l, X (Fin.natAdd k j) ω
    AssType fM fS ε S M μ := by
  intro fS fM S M; have hc_ne : (-γc⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hγ)
  have hS_law : μ.map S = volume.withDensity fun s ↦ ENNReal.ofReal (fS s) := by
    rw [show S = (fun x : ℝ ↦ x + Sbar) ∘ fun ω ↦ ∑ i : Fin k, X (Fin.castAdd l i) ω from
        funext fun ω ↦ by simp only [Function.comp_apply, S]; ring,
      ← Measure.map_map (measurable_id'.add_const Sbar)
        (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas _),
      map_finSum_eq_withDensity hk (Fin.castAdd l) (Fin.castAdd_injective k l)
        hf₀ hX_meas hX_indep hX_law, Measure.map_add_right_withDensity]
  have hM_law : μ.map M = volume.withDensity fun m ↦ ENNReal.ofReal (fM m) :=
    map_smul_eq_withDensity_scaledPDF
      (Finset.measurable_sum Finset.univ fun j _ ↦ hX_meas _).aemeasurable hc_ne
      (map_finSum_eq_withDensity hl (Fin.natAdd k) (Fin.natAdd_injective l k)
        hf₀ hX_meas hX_indep hX_law)
  have hSM_indep : IndepFun S M μ := by
    let SK : Finset (Fin (k + l)) := Finset.univ.filter (fun r : Fin (k + l) ↦ r.1 < k)
    let SL : Finset (Fin (k + l)) := Finset.univ.filter (fun r : Fin (k + l) ↦ k ≤ r.1)
    have hdisj : Disjoint SK SL := by
      rw [Finset.disjoint_left]; intro r; simp only [SK, SL, Finset.mem_filter, Finset.mem_univ,
        true_and]; omega
    exact (hX_indep.indepFun_finset SK SL hdisj hX_meas).comp
      ((Finset.measurable_sum Finset.univ fun (i : Fin k) _ ↦ measurable_pi_apply
        (⟨Fin.castAdd l i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.isLt i⟩⟩ : SK)).const_add
        Sbar)
      ((Finset.measurable_sum Finset.univ fun (j : Fin l) _ ↦ measurable_pi_apply
        (⟨Fin.natAdd k j, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Nat.le_add_right k j⟩⟩ : SL)).const_mul (-(γc⁻¹)))
  have hε_SM : IndepFun ε (fun ω ↦ (S ω, M ω)) μ := by
    have h1 : Measurable (fun x : Fin (k + l) → ℝ ↦ Sbar + ∑ i : Fin k, x (Fin.castAdd l i)) :=
      (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_pi_apply (Fin.castAdd l i)).const_add Sbar
    have h2 : Measurable (fun x : Fin (k + l) → ℝ ↦ -(γc⁻¹) * ∑ j : Fin l, x (Fin.natAdd k j)) :=
      (Finset.measurable_sum Finset.univ fun j _ ↦
        measurable_pi_apply (Fin.natAdd k j)).const_mul (-(γc⁻¹))
    exact hε_indep.comp measurable_id (h1.prodMk h2)
  exact assType_iff.mpr ⟨inferInstance,
    isLogConcavePDF_scaledPDF (isLogConcavePDF_iterConv hf₀ (l - 1)) hc_ne,
    scaledPDF_pos hc_ne (iterConv_pos hf₀ hf₀_pos (l - 1)),
    isLogConcavePDF_comp_sub_right (isLogConcavePDF_iterConv hf₀ (k - 1)) Sbar,
    fun s ↦ iterConv_pos hf₀ hf₀_pos (k - 1) (s - Sbar),
    hM_law, hS_law, hε_int, hε_mean, iIndepFun_vecCons_three hε_SM hSM_indep⟩

private theorem prod_pi_witness {n : ℕ} {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀) :
    let ν : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)
    let μ : Measure (ℝ × (Fin n → ℝ)) := (gaussianReal 0 1).prod (Measure.pi fun _ ↦ ν)
    let X : Fin n → ℝ × (Fin n → ℝ) → ℝ := fun r ω ↦ ω.2 r
    IsProbabilityMeasure μ ∧ (∀ r, Measurable (X r)) ∧ iIndepFun X μ ∧ (∀ r, μ.map (X r) = ν) ∧
      Integrable (Prod.fst : ℝ × (Fin n → ℝ) → ℝ) μ ∧
      (∫ ω : ℝ × (Fin n → ℝ), ω.1 ∂μ = 0) ∧ IndepFun Prod.fst (fun ω r ↦ X r ω) μ := by
  intro ν μ X; have hν_prob : IsProbabilityMeasure ν := hf₀.isProbabilityMeasure_withDensity
  have hX_meas : ∀ r, Measurable (X r) := fun r ↦ (measurable_pi_apply r).comp measurable_snd
  have hX_law : ∀ r, μ.map (X r) = ν := fun r ↦ by
    change μ.map ((fun x : Fin n → ℝ ↦ x r) ∘ Prod.snd) = ν
    rw [← Measure.map_map (measurable_pi_apply r) measurable_snd, measurePreserving_snd.map_eq]
    exact (measurePreserving_eval (fun _ : Fin n ↦ ν) r).map_eq
  have hX_indep : iIndepFun X μ := (iIndepFun_iff_map_fun_eq_pi_map fun r ↦
    (hX_meas r).aemeasurable).mpr (by
    rw [show (fun ω r ↦ X r ω) = Prod.snd from rfl, measurePreserving_snd.map_eq]
    congr 1; funext r; exact (hX_law r).symm)
  exact ⟨inferInstance, hX_meas, hX_indep, hX_law, integrable_fst_gaussian_prod _,
    integral_fst_gaussian_prod _, indepFun_prod measurable_id measurable_id⟩

/-- Concrete `Measure.pi` product-space witness for repaired Example 2.11 (`\label{ex:same}`). -/
theorem exists_assType_same_witness {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l)
    {γc : ℝ} (hγ : 0 < γc) (Sbar : ℝ) {f₀ : ℝ → ℝ}
    (hf₀ : IsLogConcavePDF f₀) (hf₀_pos : ∀ x, 0 < f₀ x) :
    ∃ (X : Fin (k + l) → ℝ × (Fin (k + l) → ℝ) → ℝ)
      (ε : ℝ × (Fin (k + l) → ℝ) → ℝ) (μ : Measure (ℝ × (Fin (k + l) → ℝ))),
      IsProbabilityMeasure μ ∧ (∀ r, Measurable (X r)) ∧ iIndepFun X μ ∧
      (∀ r, μ.map (X r) = volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x)) ∧
      Integrable ε μ ∧ (∫ ω, ε ω ∂μ = 0) ∧ IndepFun ε (fun ω r ↦ X r ω) μ ∧
      AssType (scaledPDF (-γc⁻¹) (iterConv f₀ (l - 1)))
        (fun s ↦ iterConv f₀ (k - 1) (s - Sbar)) ε
        (fun ω ↦ Sbar + ∑ i : Fin k, X (Fin.castAdd l i) ω)
        (fun ω ↦ -(γc⁻¹) * ∑ j : Fin l, X (Fin.natAdd k j) ω) μ := by
  obtain ⟨hprob, hX_meas, hX_indep, hX_law, hε_int, hε_mean, hε_indep⟩ := prod_pi_witness hf₀
  exact ⟨_, _, _, hprob, hX_meas, hX_indep, hX_law, hε_int, hε_mean, hε_indep,
    assType_same hk hl hγ.ne' Sbar hf₀ hf₀_pos hX_meas hX_indep hX_law hε_int hε_mean hε_indep⟩

/-- **Example 2.11 (`\label{ex:same}`, repaired)**: for `1 ≤ k`, `1 ≤ l`, `γc ≠ 0`, `Sbar : ℝ`,
and positive log-concave density `f₀`,
`condMean fM fS γc y = Sbar + (k / (k + l)) * (y - Sbar)` for every `y : ℝ`. -/
theorem condMean_same {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {γc : ℝ} (hγ : γc ≠ 0)
    (Sbar : ℝ) {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀) (hf₀_pos : ∀ x, 0 < f₀ x)
    (y : ℝ) :
    condMean (scaledPDF (-γc⁻¹) (iterConv f₀ (l - 1)))
        (fun s ↦ iterConv f₀ (k - 1) (s - Sbar)) γc y =
      Sbar + ((k : ℝ) / ((k : ℝ) + (l : ℝ))) * (y - Sbar) := by
  let fS : ℝ → ℝ := fun s ↦ iterConv f₀ (k - 1) (s - Sbar)
  let fM : ℝ → ℝ := scaledPDF (-γc⁻¹) (iterConv f₀ (l - 1))
  let μ : Measure (ℝ × (Fin (k + l) → ℝ)) :=
    (gaussianReal 0 1).prod (Measure.pi fun _ ↦ volume.withDensity fun x ↦ ENNReal.ofReal (f₀ x))
  obtain ⟨hprob, hX_meas, hX_indep, hX_law, hε_int, hε_mean, hε_indep⟩ :=
    prod_pi_witness (n := k + l) hf₀
  have hAss := assType_same hk hl hγ Sbar hf₀ hf₀_pos hX_meas hX_indep hX_law hε_int hε_mean
    hε_indep
  let X : Fin (k + l) → ℝ × (Fin (k + l) → ℝ) → ℝ := fun r ω ↦ ω.2 r
  let S : ℝ × (Fin (k + l) → ℝ) → ℝ := fun ω ↦ Sbar + ∑ i : Fin k, X (Fin.castAdd l i) ω
  let M : ℝ × (Fin (k + l) → ℝ) → ℝ := fun ω ↦ -(γc⁻¹) * ∑ j : Fin l, X (Fin.natAdd k j) ω
  have hS_meas : Measurable S :=
    measurable_const.add (Finset.measurable_sum Finset.univ fun i _ ↦ hX_meas _)
  have hM_meas : Measurable M :=
    (measurable_const_mul _).comp (Finset.measurable_sum Finset.univ fun j _ ↦ hX_meas _)
  have h_ae_comp : (fun ω ↦ condMean fM fS γc (S ω - γc * M ω)) =ᵐ[μ]
      fun ω ↦ Sbar + ((k : ℝ) / ((k : ℝ) + (l : ℝ))) * ((S ω - γc * M ω) - Sbar) :=
    (condExp_add_noise_ae_eq_condMean hAss hS_meas hM_meas hγ).symm.trans
      (condExp_same_ae_eq hk hl hγ Sbar hf₀ hX_meas hX_indep hX_law hε_int hε_mean hε_indep)
  obtain ⟨_, hfM_lc, hfM_pos, hfS_lc, hfS_pos, hM_law, hS_law, _, _, hInd⟩ :=
    assType_iff.mp hAss
  have hSV_indep : IndepFun S (fun ω ↦ -γc * M ω) μ :=
    (hInd.indepFun (i := 1) (j := 2) (by decide)).comp measurable_id (measurable_const_mul (-γc))
  have hY_law : μ.map (fun ω ↦ S ω - γc * M ω) =
      volume.withDensity fun z ↦ ENNReal.ofReal (effDensity fM fS γc z) := by
    rw [show (fun ω ↦ S ω - γc * M ω) = fun ω ↦ S ω + -γc * M ω from funext fun ω ↦ by ring,
      hSV_indep.map_add_eq_withDensity_pdfConv hS_meas.aemeasurable
        (hM_meas.const_mul (-γc)).aemeasurable hfS_lc
        (isLogConcavePDF_scaledPDF hfM_lc (neg_ne_zero.mpr hγ)) hS_law
        (map_smul_eq_withDensity_scaledPDF hM_meas.aemeasurable (neg_ne_zero.mpr hγ) hM_law)]
    exact withDensity_congr_ae (ae_of_all _ fun z ↦ by
      dsimp only; rw [pdfConv_scaledPDF_eq_effDensity _ _ hγ z])
  have hac : volume ≪ μ.map (fun ω ↦ S ω - γc * M ω) :=
    hY_law ▸ absolutelyContinuous_withDensity_ofReal
      (isLogConcavePDF_effDensity_of_pdf hfM_lc hfS_lc hγ).measurable.aemeasurable
      (ae_of_all _ (effDensity_pos_of_pdf hfM_lc hfS_lc hfM_pos hfS_pos hγ))
  have hcm_cont : Continuous (condMean fM fS γc) := by
    rw [show condMean fM fS γc = condMeanConvPDF fS (scaledPDF (-γc) fM) from
      funext fun z ↦ (condMeanConvPDF_scaledPDF_eq_condMean fM fS hγ z).symm]
    exact (contDiff_condMeanConvPDF hfS_lc (isLogConcavePDF_scaledPDF hfM_lc (neg_ne_zero.mpr hγ))
      hfS_pos (scaledPDF_pos (neg_ne_zero.mpr hγ) hfM_pos)).continuous
  have hlin_cont : Continuous (fun z : ℝ ↦ Sbar + ((k : ℝ) / ((k : ℝ) + (l : ℝ))) * (z - Sbar)) :=
    continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  exact congrFun (Measure.eq_of_ae_eq (hac ((ae_map_iff (hS_meas.sub
    (hM_meas.const_mul γc)).aemeasurable (measurableSet_eq_fun hcm_cont.measurable
      hlin_cont.measurable)).mpr h_ae_comp)) hcm_cont hlin_cont) y

/-- For `1 ≤ k`, `1 ≤ l`, `γc ≠ 0`, `Sbar : ℝ`, and positive log-concave `f₀`, the repaired
conditional mean in Example 2.11 (`\label{ex:same}`) satisfies `AssGOli`. -/
theorem assGOli_condMean_same {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) {γc : ℝ} (hγ : γc ≠ 0)
    (Sbar : ℝ) {f₀ : ℝ → ℝ} (hf₀ : IsLogConcavePDF f₀) (hf₀_pos : ∀ x, 0 < f₀ x) :
    AssGOli (condMean (scaledPDF (-γc⁻¹) (iterConv f₀ (l - 1)))
      (fun s ↦ iterConv f₀ (k - 1) (s - Sbar)) γc) := by
  let β : ℝ := (k : ℝ) / ((k : ℝ) + (l : ℝ))
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hl_pos : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hderiv (w : ℝ) : deriv (fun y : ℝ ↦ Sbar + β * (y - Sbar)) w = β :=
    (by simpa using (((hasDerivAt_id w).sub_const Sbar).const_mul β).const_add Sbar :
      HasDerivAt (fun y : ℝ ↦ Sbar + β * (y - Sbar)) β w).deriv
  rw [assGOli_iff, show condMean (scaledPDF (-γc⁻¹) (iterConv f₀ (l - 1)))
      (fun s ↦ iterConv f₀ (k - 1) (s - Sbar)) γc = fun y ↦ Sbar + β * (y - Sbar) from
    funext fun y ↦ condMean_same hk hl hγ Sbar hf₀ hf₀_pos y]
  exact ⟨contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const)), β,
    (div_lt_one (by linarith)).mpr (by linarith),
    Eventually.of_forall fun w ↦ (hderiv w).le, Eventually.of_forall fun w ↦ (hderiv w).le⟩

end SameDistributionExample

end Papers.arxiv_2107_12094
