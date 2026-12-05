module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessio Squarcini, "Multipoint correlation
   functions at phase separation. Exact results from field theory", arXiv:2104.05073 (v1),
   https://arxiv.org/abs/2104.05073, DOI: https://doi.org/10.1007/JHEP11(2021)096. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Papers.arxiv_2104_05073.SpinCorrelators
public import Papers.arxiv_2104_05073.StripGeometry
public import Papers.arxiv_2104_05073.TripletCorrelations
public import Papers.arxiv_2104_05073.TripletSpecialFunctions
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2104_05073.ClusterFunctions
import Papers.arxiv_2104_05073.OrthantAndLowDim
import Papers.arxiv_2104_05073.StripKernel
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Collinear `O(R⁻¹/²)` Triplet Corrections, Ising, and `q`-State Potts Specializations

This module formalizes the `O(R⁻¹/²)` collinear three-point subleading correlation functions in the
probabilistic picture (both for general ordered heights and for the symmetric triplet geometry),
together with the Ising and `q`-state Potts specializations (including boundary and non-boundary
colors, the `q → 2` continuity limit, and the `O(R⁻¹/²)` collinear Potts formula) from Alessio
Squarcini, *"Multipoint correlation functions at phase separation. Exact results from field
theory"*, `arXiv:2104.05073v1`, under standard Lean axioms.

## Main declarations

* **Collinear `O(R⁻¹/²)` subleading corrections**: `collinearParamJ1`, `collinearParamJ3`,
  `probSubleadingCorrelator_collinear_three`, `probSubleadingCorrelator_symmetricTriplet_zero`,
  `probSubleadingCorrelator_symmetricTriplet_zero_ne_halved`.
* **Ising and `q`-state Potts specializations**: `tripletCorrelator_ising`, `pottsVev`,
  `tripletCorrelator_potts`, `tripletCorrelator_potts_ne_negated`,
  `tripletCorrelator_potts_boundary`, `tripletCorrelator_potts_boundary_ne_alt_signs`,
  `tendsto_tripletCorrelator_potts_boundary_two`, `tripletCorrelator_potts_nonboundary`,
  `pottsStructureAmp`, `probSubleadingCorrelator_potts_zero`.

## Source correspondence

* `multipoint.tex` (`arXiv:2104.05073v1`):
  * Sec. 3.4 (`(09042021_1009)`, `(29012021_1837)`, `(29012021_1239)`, `(29012021_1254)`,
    `(09042021_1016)`, `(09042021_1021)`).
  * Appendix B.2 (`(08042021_2254)`).

## Formalization Notes

* In Sec. 3.4 (`(09042021_1009)`, line 1969), specializing `(08042021_2254)` to `y₁ = y`, `y₂ = 0`,
  `y₃ = -y` yields `(vevA - vevB) ^ 2 / (π * κ) * arctan ρ₁₂` (the two boundary terms add),
  whereas `(09042021_1009)` prints `2 * π * κ` in the denominator;
  `probSubleadingCorrelator_symmetricTriplet_zero` states the exact formula, with counterexample
  `probSubleadingCorrelator_symmetricTriplet_zero_ne_halved`.
* In Sec. 3.4 (`(29012021_1239)`, lines 2009–2012), the displayed general Potts triplet correlator
  carries an overall negated sign; `tripletCorrelator_potts` records the exact signs, with
  counterexample `tripletCorrelator_potts_ne_negated`.
* In Sec. 3.4 (`(29012021_1254)`, lines 2019–2020), the boundary-color Potts specialization flips
  the signs of the `q ^ 2 * (q - 2) * 𝒦` and `(q - 2) ^ 3` terms;
  `tripletCorrelator_potts_boundary` records the positive signs, with counterexample
  `tripletCorrelator_potts_boundary_ne_alt_signs`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2104_05073

/-! ### 1. Collinear `O(R⁻¹/²)` Subleading Corrections -/

section CollinearSubleading

/-- Conditional correlation ratio `J₁ = ρ₂₃ * √((1 - ρ₁₂ ^ 2) / (1 - ρ₂₃ ^ 2))` for the top-pinned
collinear three-point correction. -/
def collinearParamJ1 (ρ12 ρ23 : ℝ) : ℝ := ρ23 * √((1 - ρ12 ^ 2) / (1 - ρ23 ^ 2))

/-- Definitional unfolding of `collinearParamJ1`. -/
theorem collinearParamJ1_def (ρ12 ρ23 : ℝ) :
    collinearParamJ1 ρ12 ρ23 = ρ23 * √((1 - ρ12 ^ 2) / (1 - ρ23 ^ 2)) := by rfl

/-- Conditional correlation ratio `J₃ = ρ₁₂ * √((1 - ρ₂₃ ^ 2) / (1 - ρ₁₂ ^ 2))` for the
bottom-pinned collinear three-point correction. -/
def collinearParamJ3 (ρ12 ρ23 : ℝ) : ℝ := ρ12 * √((1 - ρ23 ^ 2) / (1 - ρ12 ^ 2))

/-- Definitional unfolding of `collinearParamJ3`. -/
theorem collinearParamJ3_def (ρ12 ρ23 : ℝ) :
    collinearParamJ3 ρ12 ρ23 = ρ12 * √((1 - ρ23 ^ 2) / (1 - ρ12 ^ 2)) := by rfl

private lemma real_sign_mul_pos {s x : ℝ} (hs : 0 < s) : Real.sign (s * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [Real.sign_of_neg (mul_neg_of_pos_of_neg hs hx), Real.sign_of_neg hx]
  · simp [Real.sign_zero]
  · rw [Real.sign_of_pos (mul_pos hs hx), Real.sign_of_pos hx]

private lemma inner_toEuclideanLin_eq_dotProduct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) :
    ⟪WithLp.toLp 2 v, A.toEuclideanLin (WithLp.toLp 2 v)⟫ = v ⬝ᵥ A.mulVec v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm (A.mulVec v i) (v i)

private lemma integral_equicorr_fin2_sign_prod {ρ : ℝ} (hρ : |ρ| < 1) (avg jmp : ℝ) :
    ∫ w : EuclideanSpace ℝ (Fin 2),
        ((avg + jmp * Real.sign (w 0)) * (avg + jmp * Real.sign (w 1)))
        ∂(ProbabilityTheory.multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ)) =
      avg ^ 2 + jmp ^ 2 * (2 / Real.pi) * Real.arcsin ρ := by
  let μ := ProbabilityTheory.multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ)
  have hpsd : (Matrix.equicorr (Fin 2) ρ).PosSemidef := equicorr_fin2_posSemidef hρ.le
  have hneg_map : μ.map (fun w : EuclideanSpace ℝ (Fin 2) => -w) = μ := by
    simpa [μ] using TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) hpsd 0 (-1)
  have hnull : ∀ i : Fin 2, μ {w | w i = 0} = 0 := fun i => by
    have hdiag : Matrix.equicorr (Fin 2) ρ i i = 1 := by
      fin_cases i <;> simp [Matrix.equicorr_apply]
    have hmp : MeasurePreserving (fun w : EuclideanSpace ℝ (Fin 2) => w i) μ
        (gaussianReal 0 1) := by
      simpa [μ, hdiag] using measurePreserving_eval_multivariateGaussian
        (μ := (0 : EuclideanSpace ℝ (Fin 2))) hpsd (i := i)
    rw [show {w : EuclideanSpace ℝ (Fin 2) | w i = 0} = (· i) ⁻¹' {0} from rfl,
      hmp.measure_preimage (measurableSet_singleton 0).nullMeasurableSet]
    exact @measure_singleton _ _ (gaussianReal 0 1) (nullSingletonClass_gaussianReal one_ne_zero) 0
  have hae_ne : ∀ᵐ w ∂μ, ∀ i : Fin 2, w i ≠ 0 :=
    ae_all_iff.mpr fun i => compl_mem_ae_iff.mpr (hnull i)
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w =>
    (avg + jmp * Real.sign (w 0)) * (avg + jmp * Real.sign (w 1))
  have hF_meas : Measurable F :=
    let m := fun i : Fin 2 => measurable_const.add (measurable_const.mul
      (TauCeti.measurable_real_sign.comp (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable))
    (m 0).mul (m 1)
  have hF_int : Integrable F μ := by
    refine Integrable.of_bound hF_meas.aestronglyMeasurable ((|avg| + |jmp|) * (|avg| + |jmp|))
      (ae_of_all _ fun w => ?_)
    have hb : ∀ i : Fin 2, |avg + jmp * Real.sign (w i)| ≤ |avg| + |jmp| := fun i =>
      (abs_add_le _ _).trans (add_le_add le_rfl (by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
          (by rcases Real.sign_apply_eq (w i) with h | h | h <;> simp [h])))
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb 0) (hb 1) (abs_nonneg _) (by positivity)
  have hF_neg_int : Integrable (fun w => F (-w)) μ :=
    Integrable.comp_measurable (by rw [hneg_map]; exact hF_int) measurable_neg
  have hint_neg : ∫ w, F (-w) ∂μ = ∫ w, F w ∂μ := by
    simpa [hneg_map] using (integral_map (μ := μ) (φ := fun w : EuclideanSpace ℝ (Fin 2) => -w)
      measurable_neg.aemeasurable hF_meas.aestronglyMeasurable).symm
  have hhalf : ∫ w, F w ∂μ = (1 / 2 : ℝ) * ∫ w, (F w + F (-w)) ∂μ := by
    rw [integral_add hF_int hF_neg_int, hint_neg]; ring
  let P2 : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun w => ∏ i : Fin 2, if w i ≤ (0 : Fin 2 → ℝ) i then (1 : ℝ) else -1
  have hae_even : ∀ᵐ w ∂μ, F w + F (-w) = 2 * avg ^ 2 + 2 * jmp ^ 2 * P2 w := by
    filter_upwards [hae_ne] with w hw
    have hs : ∀ i : Fin 2, Real.sign (w i) = -(if w i ≤ 0 then (1 : ℝ) else -1) := fun i => by
      rcases lt_or_gt_of_ne (hw i) with hlt | hgt
      · simp [hlt.le, Real.sign_of_neg hlt]
      · simp [hgt.not_ge, Real.sign_of_pos hgt]
    simp only [F, P2, Fin.prod_univ_two, Pi.zero_apply, PiLp.neg_apply, Real.sign_neg,
      hs 0, hs 1]; ring
  have hP2_meas : Measurable P2 := Finset.measurable_prod Finset.univ fun i _ =>
    Measurable.ite (measurableSet_Iic.preimage
      (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable) measurable_const measurable_const
  have hP2_int : Integrable P2 μ := Integrable.of_bound hP2_meas.aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      simp only [P2, Fin.prod_univ_two, Pi.zero_apply, Real.norm_eq_abs]
      by_cases h0 : w 0 ≤ 0 <;> by_cases h1 : w 1 ≤ 0 <;> simp [h0, h1])
  have hc2 : ∫ w, P2 w ∂μ = (2 / Real.pi) * Real.arcsin ρ := by
    have hs : ∀ j : Fin 2, gaussianCDFSubset (Matrix.equicorr (Fin 2) ρ) 0 {j} = 1 / 2 :=
      fun j => by
        let e1 : Fin ({j} : Finset (Fin 2)).card ≃ Fin 1 :=
          (Fin.castOrderIso (Finset.card_singleton j)).toEquiv
        have he : ∀ k, subsetEmbed ({j} : Finset (Fin 2)) k = j := fun k =>
          Finset.mem_singleton.mp (Finset.orderEmbOfFin_mem ({j} : Finset (Fin 2)) rfl k)
        rw [gaussianCDFSubset_def, ← gaussianCDF_equiv e1.symm,
          gaussianCDF_finOne _ (by simp [he, Matrix.equicorr_apply])]
        simp [TauCeti.Real.erf_zero]
    dsimp only [P2, μ]
    rw [← clusterPoly_eq_integral_sign hpsd 0, clusterPoly_two, hs 0, hs 1,
      gaussianCDF_equicorr_zero hρ.le]; ring
  have hprob : IsProbabilityMeasure μ := by dsimp only [μ]; infer_instance
  rw [hhalf, integral_congr_ae hae_even, integral_add (integrable_const _) (hP2_int.const_mul _),
    integral_const, integral_const_mul, hc2]
  simp only [measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul]; ring

private lemma integral_quad2_sign_prod {a b c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hdet : 0 < a * c - b ^ 2) (avg jmp : ℝ) :
    (∫ u : Fin 2 → ℝ,
        Real.exp (-(1 / 2 : ℝ) * (a * (u 0) ^ 2 - 2 * b * (u 0) * (u 1) + c * (u 1) ^ 2)) *
          ((avg + jmp * Real.sign (u 0)) * (avg + jmp * Real.sign (u 1)))) =
      (2 * Real.pi / √(a * c - b ^ 2)) *
        (avg ^ 2 + jmp ^ 2 * (2 / Real.pi) * Real.arctan (b / √(a * c - b ^ 2))) := by
  let D : ℝ := a * c - b ^ 2; let ρ : ℝ := b / √(a * c)
  have hD_pos : 0 < D := hdet; have hD_ne : D ≠ 0 := hD_pos.ne'
  have hac : 0 < a * c := mul_pos ha hc
  have hρ_sq : ρ ^ 2 = b ^ 2 / (a * c) := by dsimp only [ρ]; rw [div_pow, Real.sq_sqrt hac.le]
  have h1ρ : 1 - ρ ^ 2 = D / (a * c) := by rw [hρ_sq]; dsimp only [D]; field_simp [hac.ne']
  have h1ρ_pos : 0 < 1 - ρ ^ 2 := by rw [h1ρ]; exact div_pos hD_pos hac
  have hρ_lt : |ρ| < 1 := by rw [← sq_lt_one_iff_abs_lt_one]; linarith
  let s : Fin 2 → ℝ := ![√(D / c), √(D / a)]
  have hs_pos : ∀ i : Fin 2, 0 < s i := fun i => by
    fin_cases i <;> exact Real.sqrt_pos.mpr (div_pos hD_pos (by first | exact hc | exact ha))
  have hprod_s : s 0 * s 1 = √(D * (1 - ρ ^ 2)) := by
    change √(D / c) * √(D / a) = √(D * (1 - ρ ^ 2))
    rw [← Real.sqrt_mul (div_nonneg hD_pos.le hc.le), h1ρ]; congr 1; field_simp [ha.ne', hc.ne']
  have hprod_pos : 0 < s 0 * s 1 := mul_pos (hs_pos 0) (hs_pos 1)
  have hmMul : ∀ w : Fin 2 → ℝ, Measurable (fun (u : Fin 2 → ℝ) j => w j * u j) := fun w =>
    measurable_pi_iff.mpr fun j => measurable_const.mul (measurable_pi_apply j)
  let e : (Fin 2 → ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    { toFun := fun u j => s j * u j, invFun := fun v j => (s j)⁻¹ * v j
      left_inv := fun u => by ext j; simp [(hs_pos j).ne']
      right_inv := fun v => by ext j; simp [(hs_pos j).ne']
      measurable_toFun := hmMul s, measurable_invFun := hmMul fun j => (s j)⁻¹ }
  have hmap : Measure.map e (volume : Measure (Fin 2 → ℝ)) =
      ENNReal.ofReal (s 0 * s 1)⁻¹ • (volume : Measure (Fin 2 → ℝ)) := by
    have hLe : (Matrix.toLin' (Matrix.diagonal s) : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = e := by
      ext u j; simp [e, Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    have hdetL : LinearMap.det (Matrix.toLin' (Matrix.diagonal s)) = s 0 * s 1 := by
      rw [LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_two]
    rw [← hLe, Real.map_linearMap_volume_pi_eq_smul_volume_pi (hdetL ▸ hprod_pos.ne'),
      hdetL, abs_of_pos (inv_pos.mpr hprod_pos)]
  let F : EuclideanSpace ℝ (Fin 2) → ℝ := fun w =>
    (avg + jmp * Real.sign (w 0)) * (avg + jmp * Real.sign (w 1))
  let g : (Fin 2 → ℝ) → ℝ := fun v =>
    TauCeti.Probability.multivariateGaussianPDFReal 0 (Matrix.equicorr (Fin 2) ρ)
      (WithLp.toLp 2 v) * F (WithLp.toLp 2 v)
  have hpdf_eq : ∀ u : Fin 2 → ℝ,
      Real.exp (-(1 / 2 : ℝ) * (a * (u 0) ^ 2 - 2 * b * (u 0) * (u 1) + c * (u 1) ^ 2)) *
          ((avg + jmp * Real.sign (u 0)) * (avg + jmp * Real.sign (u 1))) =
        (2 * Real.pi / √D) * ((s 0 * s 1) * g (e u)) := fun u => by
    have hsign_eq : ((avg + jmp * Real.sign (u 0)) * (avg + jmp * Real.sign (u 1))) =
        F (WithLp.toLp 2 (e u)) := by
      change _ = (avg + jmp * Real.sign (e u 0)) * (avg + jmp * Real.sign (e u 1))
      simp only [e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
        real_sign_mul_pos (hs_pos 0), real_sign_mul_pos (hs_pos 1)]
    have hinv_mat : (Matrix.equicorr (Fin 2) ρ)⁻¹ = Matrix.of
        ![![1 / (1 - ρ ^ 2), -ρ / (1 - ρ ^ 2)], ![-ρ / (1 - ρ ^ 2), 1 / (1 - ρ ^ 2)]] := by
      have h1 : 1 - ρ ≠ 0 := by linarith [abs_lt.mp hρ_lt]
      have h1p : 1 + ρ ≠ 0 := by linarith [abs_lt.mp hρ_lt]
      have hsub : 1 - ρ ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hρ_lt]
      rw [Matrix.inv_equicorr h1 (by simp only [Fintype.card_fin]; norm_num; exact h1p),
        show ((Fintype.card (Fin 2) : ℝ) - 1) = 1 by simp only [Fintype.card_fin]; norm_num]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue,
          Fin.reduceFinMk, zero_ne_one, one_ne_zero, ↓reduceIte, smul_eq_mul, mul_one, mul_zero] <;>
        field_simp [h1, h1p, hsub] <;> ring
    have hquad : ⟪WithLp.toLp 2 (e u) - 0,
        (Matrix.equicorr (Fin 2) ρ)⁻¹.toEuclideanLin (WithLp.toLp 2 (e u) - 0)⟫ / 2 =
        (1 / 2 : ℝ) * (a * (u 0) ^ 2 - 2 * b * (u 0) * (u 1) + c * (u 1) ^ 2) := by
      rw [sub_zero, inner_toEuclideanLin_eq_dotProduct, hinv_mat, dotProduct, Fin.sum_univ_two]
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        e, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, s]
      have hcoeff0 : √(D / c) ^ 2 / (1 - ρ ^ 2) = a := by
        rw [Real.sq_sqrt (div_nonneg hD_pos.le hc.le), h1ρ]; field_simp [hD_ne, ha.ne', hc.ne']
      have hcoeff1 : √(D / a) ^ 2 / (1 - ρ ^ 2) = c := by
        rw [Real.sq_sqrt (div_nonneg hD_pos.le ha.le), h1ρ]; field_simp [hD_ne, ha.ne', hc.ne']
      have hcoeff01 : ρ * (√(D / c) * √(D / a)) / (1 - ρ ^ 2) = b := by
        rw [← Real.sqrt_mul (div_nonneg hD_pos.le hc.le), show (D / c) * (D / a) = D ^ 2 / (a * c)
            by field_simp [ha.ne', hc.ne'], Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD_pos.le,
          h1ρ]; dsimp only [ρ]
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt hac.le, div_div_div_cancel_right₀ hac.ne',
          mul_div_cancel_right₀ b hD_ne]
      calc ((√(D / c) * u 0) * (1 / (1 - ρ ^ 2) * (√(D / c) * u 0) + -ρ / (1 - ρ ^ 2) *
              (√(D / a) * u 1)) + (√(D / a) * u 1) * (-ρ / (1 - ρ ^ 2) * (√(D / c) * u 0) +
              1 / (1 - ρ ^ 2) * (√(D / a) * u 1))) / 2 = (1 / 2 : ℝ) * ((√(D / c) ^ 2 /
            (1 - ρ ^ 2)) * (u 0) ^ 2 - 2 * (ρ * (√(D / c) * √(D / a)) / (1 - ρ ^ 2)) * (u 0) *
            (u 1) + (√(D / a) ^ 2 / (1 - ρ ^ 2)) * (u 1) ^ 2) := by ring
        _ = _ := by rw [hcoeff0, hcoeff01, hcoeff1]
    have hdet_eq : (Matrix.equicorr (Fin 2) ρ).det = 1 - ρ ^ 2 := by
      rw [Matrix.det_equicorr]
      simp only [Fintype.card_fin, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
    have hconst : (2 * Real.pi / √D) * ((s 0 * s 1) *
        ((2 * Real.pi) ^ (-(2 : ℝ) / 2) * (Matrix.equicorr (Fin 2) ρ).det ^ (-(1 : ℝ) / 2))) =
        1 := by
      rw [hprod_s, Real.sqrt_mul hD_pos.le, hdet_eq,
        show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1ρ_pos.le,
        ← Real.sqrt_eq_rpow, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
      field_simp [Real.pi_ne_zero, show √D ≠ 0 by positivity, show √(1 - ρ ^ 2) ≠ 0 by positivity]
    simp only [g, TauCeti.Probability.multivariateGaussianPDFReal_def, Fintype.card_fin,
      Nat.cast_ofNat]
    rw [neg_div 2 ⟪_, _⟫, hquad, ← neg_mul, ← hsign_eq]
    conv_lhs => rw [← one_mul (Real.exp _ * _)]; lhs; rw [← hconst]
    ring
  simp_rw [hpdf_eq]
  rw [integral_const_mul, integral_const_mul, ← MeasureTheory.integral_map_equiv e g, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hprod_pos.le), smul_eq_mul,
    ← mul_assoc (s 0 * s 1), mul_inv_cancel₀ hprod_pos.ne', one_mul]
  have hmp := (PiLp.volume_preserving_toLp (Fin 2)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurableEmbedding (fun w : EuclideanSpace ℝ (Fin 2) =>
      TauCeti.Probability.multivariateGaussianPDFReal 0 (Matrix.equicorr (Fin 2) ρ) w * F w)
  have hposDef : (Matrix.equicorr (Fin 2) ρ).PosDef :=
    Matrix.posDef_equicorr_of_mem_Ioo (by norm_num)
      (by simp only [Set.mem_Ioo, Fintype.card_fin]; norm_num; exact abs_lt.mp hρ_lt)
  have hd : (∫ w : EuclideanSpace ℝ (Fin 2),
      TauCeti.Probability.multivariateGaussianPDFReal 0 (Matrix.equicorr (Fin 2) ρ) w * F w) =
      ∫ w, F w ∂(ProbabilityTheory.multivariateGaussian 0 (Matrix.equicorr (Fin 2) ρ)) := by
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hposDef 0,
      integral_withDensity_eq_integral_toReal_smul
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 (Matrix.equicorr (Fin 2) ρ))
        (ae_of_all _ fun w =>
          TauCeti.Probability.multivariateGaussianPDF_lt_top 0 (Matrix.equicorr (Fin 2) ρ) w)]
    exact integral_congr_ae (ae_of_all _ fun w => by
      dsimp only; rw [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul])
  have harctan : Real.arcsin ρ = Real.arctan (b / √D) := by
    rw [← show Real.tan (Real.arcsin ρ) = b / √D by
      rw [Real.tan_eq_sin_div_cos, Real.sin_arcsin (by linarith [abs_lt.mp hρ_lt])
        (by linarith [abs_lt.mp hρ_lt]), Real.cos_arcsin, h1ρ, Real.sqrt_div hD_pos.le]
      dsimp only [ρ]; field_simp [show √(a * c) ≠ 0 by positivity, show √D ≠ 0 by positivity],
      Real.arctan_tan (Real.neg_pi_div_two_lt_arcsin.mpr (abs_lt.mp hρ_lt).1)
        (Real.arcsin_lt_pi_div_two.mpr (abs_lt.mp hρ_lt).2)]
  dsimp only [g]; rw [hmp, hd, integral_equicorr_fin2_sign_prod hρ_lt avg jmp, harctan]

private lemma quadFormB_three (η τ : Fin 3 → ℝ) :
    quadFormB η τ = (1 / 2 : ℝ) * (η 0 ^ 2 / deltaTau τ 0 + (η 0 - η 1) ^ 2 / deltaTau τ 1 +
      (η 1 - η 2) ^ 2 / deltaTau τ 2 + η 2 ^ 2 / deltaTau τ 3) := by
  rw [quadFormB_def, Fin.sum_univ_four]
  simp only [etaAug_def, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.val_succ,
    Fin.val_castSucc, ↓reduceDIte]; norm_num

private lemma deltaTau_three_vals (τ : Fin 3 → ℝ) :
    deltaTau τ 0 = 1 - τ 0 ∧ deltaTau τ 1 = τ 0 - τ 1 ∧
      deltaTau τ 2 = τ 1 - τ 2 ∧ deltaTau τ 3 = 1 + τ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [deltaTau_def, tauAug_def]; ring

private lemma normFactorN_three_mul_two_pi (c : StripConfig 3) {K : ℝ} (hK : 0 < K) :
    let lam := corrScale c.R c.m
    let d0 := deltaTau c.tau 0; let d1 := deltaTau c.tau 1
    let d2 := deltaTau c.tau 2; let d3 := deltaTau c.tau 3
    lam ^ (-3 : ℤ) * normFactorN c.tau * (2 * Real.pi / √(K / lam ^ 4)) =
      1 / (√Real.pi * lam * √(d0 * d1 * d2 * d3 * K)) := by
  intro lam d0 d1 d2 d3
  have hlam : 0 < lam := corrScale_pos c.hR c.hm
  have hd := fun j : Fin 4 => deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
  have hsqrt_K : √(K / lam ^ 4) = √K / lam ^ 2 := by
    rw [Real.sqrt_div hK.le, show lam ^ 4 = (lam ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg lam)]
  have hneg : ∀ j : Fin 4, deltaTau c.tau j ^ (-(1 / 2 : ℝ)) = 1 / √(deltaTau c.tau j) :=
    fun j => by rw [Real.rpow_neg (hd j).le, ← Real.sqrt_eq_rpow, one_div]
  have hprod : (∏ j : Fin 4, deltaTau c.tau j ^ (-(1 / 2 : ℝ))) = 1 / √(d0 * d1 * d2 * d3) := by
    rw [Fin.prod_univ_four]; simp_rw [hneg]; dsimp only [d0, d1, d2, d3]
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, mul_one, mul_one, mul_one,
      ← Real.sqrt_mul (hd 0).le, ← Real.sqrt_mul (mul_nonneg (hd 0).le (hd 1).le),
      ← Real.sqrt_mul (mul_nonneg (mul_nonneg (hd 0).le (hd 1).le) (hd 2).le)]
  have h2pi_rpow : (2 * Real.pi) ^ (-((3 : ℕ) + 1 : ℝ) / 2) = ((2 * Real.pi) ^ 2)⁻¹ := by
    rw [show -((3 : ℕ) + 1 : ℝ) / 2 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have hlam3 : lam ^ (-3 : ℤ) = (lam ^ 3)⁻¹ := by
    rw [show (-3 : ℤ) = -((3 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast]
  have hdp : 0 < d0 * d1 * d2 * d3 :=
    mul_pos (mul_pos (mul_pos (hd 0) (hd 1)) (hd 2)) (hd 3)
  rw [normFactorN_def, h2pi_rpow, hprod, hsqrt_K, hlam3, Real.sqrt_mul hdp.le K]
  field_simp [hlam.ne', Real.pi_ne_zero, show √Real.pi ≠ 0 by positivity,
    show √K ≠ 0 by positivity, show √(d0 * d1 * d2 * d3) ≠ 0 from (Real.sqrt_pos.mpr hdp).ne']
  rw [Real.sq_sqrt Real.pi_pos.le]

private lemma collinearParamJ_three_sq (c : StripConfig 3) :
    collinearParamJ1 (c.corrMatrix 0 1) (c.corrMatrix 1 2) ^ 2 =
      deltaTau c.tau 1 * deltaTau c.tau 3 /
        (deltaTau c.tau 2 * (deltaTau c.tau 1 + deltaTau c.tau 2 + deltaTau c.tau 3)) ∧
      collinearParamJ3 (c.corrMatrix 0 1) (c.corrMatrix 1 2) ^ 2 =
        deltaTau c.tau 0 * deltaTau c.tau 2 /
          (deltaTau c.tau 1 * (deltaTau c.tau 0 + deltaTau c.tau 1 + deltaTau c.tau 2)) := by
  let d0 := deltaTau c.tau 0; let d1 := deltaTau c.tau 1
  let d2 := deltaTau c.tau 2; let d3 := deltaTau c.tau 3; let S := d0 + d1 + d2 + d3
  have hd0 := deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot 0
  have hd1 := deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot 1
  have hd2 := deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot 2
  have hd3 := deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot 3
  have hS : 0 < S := by dsimp only [S]; positivity
  have hv := deltaTau_three_vals c.tau
  have h1p0 : 1 + c.tau 0 = d1 + d2 + d3 := by dsimp only [d1, d2, d3]; linarith [hv.2]
  have h1m1 : 1 - c.tau 1 = d0 + d1 := by dsimp only [d0, d1]; linarith [hv.1, hv.2.1]
  have h1p1 : 1 + c.tau 1 = d2 + d3 := by dsimp only [d2, d3]; linarith [hv.2.2]
  have h1m2 : 1 - c.tau 2 = d0 + d1 + d2 := by
    dsimp only [d0, d1, d2]; linarith [hv.1, hv.2.1, hv.2.2.1]
  have hk_sq : ∀ i : Fin 3, kappaFactor (c.tau i) ^ 2 = (1 - c.tau i) * (1 + c.tau i) :=
    fun i => by rw [kappaFactor_sq (c.abs_tau_lt_one i).le]; ring
  have hk0 : kappaFactor (c.tau 0) ^ 2 = d0 * (d1 + d2 + d3) := by rw [hk_sq 0, hv.1.symm, h1p0]
  have hk1 : kappaFactor (c.tau 1) ^ 2 = (d0 + d1) * (d2 + d3) := by rw [hk_sq 1, h1m1, h1p1]
  have hk2 : kappaFactor (c.tau 2) ^ 2 = (d0 + d1 + d2) * d3 := by rw [hk_sq 2, h1m2, hv.2.2.2.symm]
  have h01 : c.corrMatrix 0 1 ^ 2 = d0 * (d2 + d3) / ((d0 + d1) * (d1 + d2 + d3)) := by
    have hle : c.tau 1 ≤ c.tau 0 := (c.tau_strictAnti Fin.zero_lt_one).le
    rw [StripConfig.corrMatrix_def, bridgeCorrMatrix_def, Matrix.of_apply, bridgeCorrCoeff_def,
      max_eq_left hle, min_eq_right hle, hv.1.symm, h1p1, div_pow, mul_pow, mul_pow, hk0, hk1]
    dsimp only [d0, d1, d2, d3]; field_simp [hd0.ne', (by linarith : d1 + d2 + d3 ≠ 0),
      (by linarith : d0 + d1 ≠ 0), (by linarith : d2 + d3 ≠ 0)]
  have h12 : c.corrMatrix 1 2 ^ 2 = (d0 + d1) * d3 / ((d0 + d1 + d2) * (d2 + d3)) := by
    have hle : c.tau 2 ≤ c.tau 1 := (c.tau_strictAnti (Fin.mk_lt_mk.mpr (by norm_num))).le
    rw [StripConfig.corrMatrix_def, bridgeCorrMatrix_def, Matrix.of_apply, bridgeCorrCoeff_def,
      max_eq_left hle, min_eq_right hle, h1m1, hv.2.2.2.symm, div_pow, mul_pow, mul_pow, hk1, hk2]
    dsimp only [d0, d1, d2, d3]; field_simp [hd3.ne', (by linarith : d0 + d1 ≠ 0),
      (by linarith : d2 + d3 ≠ 0), (by linarith : d0 + d1 + d2 ≠ 0)]
  have h1m01 : 1 - c.corrMatrix 0 1 ^ 2 = d1 * S / ((d0 + d1) * (d1 + d2 + d3)) := by
    rw [h01]; field_simp [(by linarith : d0 + d1 ≠ 0), (by linarith : d1 + d2 + d3 ≠ 0)]
    dsimp only [S]; ring
  have h1m12 : 1 - c.corrMatrix 1 2 ^ 2 = d2 * S / ((d0 + d1 + d2) * (d2 + d3)) := by
    rw [h12]; field_simp [(by linarith : d0 + d1 + d2 ≠ 0), (by linarith : d2 + d3 ≠ 0)]
    dsimp only [S]; ring
  refine ⟨?_, ?_⟩
  · change collinearParamJ1 _ _ ^ 2 = d1 * d3 / (d2 * (d1 + d2 + d3))
    rw [collinearParamJ1_def, mul_pow, Real.sq_sqrt (by rw [h1m01, h1m12]; positivity),
      h1m01, h1m12, h12]
    field_simp [hd2.ne', hS.ne', (by linarith : d0 + d1 ≠ 0), (by linarith : d0 + d1 + d2 ≠ 0),
      (by linarith : d2 + d3 ≠ 0), (by linarith : d1 + d2 + d3 ≠ 0)]
  · change collinearParamJ3 _ _ ^ 2 = d0 * d2 / (d1 * (d0 + d1 + d2))
    rw [collinearParamJ3_def, mul_pow, Real.sq_sqrt (by rw [h1m01, h1m12]; positivity),
      h1m12, h1m01, h01]
    field_simp [hd1.ne', hS.ne', (by linarith : d0 + d1 ≠ 0), (by linarith : d0 + d1 + d2 ≠ 0),
      (by linarith : d2 + d3 ≠ 0), (by linarith : d1 + d2 + d3 ≠ 0)]

private lemma eta_insertNth_same (c : StripConfig 3) (u' : Fin 2 → ℝ) (k : Fin 3) :
    ({ c with x := Fin.insertNth k (c.x k) u' } : StripConfig 3).eta k =
      c.x k / corrScale c.R c.m := by
  simp [StripConfig.eta_def, rescaledX_def, Fin.insertNth_apply_same]

private lemma eta_insertNth_succAbove (c : StripConfig 3) (u' : Fin 2 → ℝ) (k : Fin 3)
    (j : Fin 2) :
    ({ c with x := Fin.insertNth k (c.x k) u' } : StripConfig 3).eta (k.succAbove j) =
      u' j / corrScale c.R c.m := by
  simp [StripConfig.eta_def, rescaledX_def, Fin.insertNth_apply_succAbove]

private lemma integral_passageProb_insertNth_two (c : StripConfig 3) (hx : c.x = 0)
    (vevA vevB : ℝ) (k : Fin 3) {a b cc K : ℝ} (ha : 0 < a) (hcc : 0 < cc) (hK : 0 < K)
    (hdet : a * cc - b ^ 2 = K / corrScale c.R c.m ^ 4)
    (hB : ∀ u' : Fin 2 → ℝ,
      quadFormB ({ c with x := Fin.insertNth k (c.x k) u' } : StripConfig 3).eta c.tau =
        (1 / 2 : ℝ) * (a * (u' 0) ^ 2 - 2 * b * (u' 0) * (u' 1) + cc * (u' 1) ^ 2))
    (hden : deltaTau c.tau 0 * deltaTau c.tau 1 * deltaTau c.tau 2 * deltaTau c.tau 3 * K =
      1 - c.tau k ^ 2) :
    (∫ u' : Fin 2 → ℝ,
        passageProb { c with x := Fin.insertNth k (c.x k) u' } *
          ∏ i : Fin 2, probSharpProfile vevA vevB (c.x (k.succAbove i)) (u' i)) =
      1 / (√Real.pi * corrScale c.R c.m * kappaFactor (c.tau k)) *
        (vevAvg vevA vevB ^ 2 +
          vevHalfJump vevA vevB ^ 2 * (2 / Real.pi) *
            Real.arctan (b / √(K / corrScale c.R c.m ^ 4))) := by
  let lam := corrScale c.R c.m
  have hdet_pos : 0 < a * cc - b ^ 2 := by
    rw [hdet]; exact div_pos hK (pow_pos (corrScale_pos c.hR c.hm) 4)
  have hint_eq : ∀ u' : Fin 2 → ℝ,
      passageProb { c with x := Fin.insertNth k (c.x k) u' } *
          ∏ i : Fin 2, probSharpProfile vevA vevB (c.x (k.succAbove i)) (u' i) =
        (lam ^ (-3 : ℤ) * normFactorN c.tau) *
          (Real.exp (-(1 / 2 : ℝ) *
              (a * (u' 0) ^ 2 - 2 * b * (u' 0) * (u' 1) + cc * (u' 1) ^ 2)) *
            ((vevAvg vevA vevB + vevHalfJump vevA vevB * Real.sign (u' 0)) *
              (vevAvg vevA vevB + vevHalfJump vevA vevB * Real.sign (u' 1)))) := fun u' => by
    have hprod : (∏ i : Fin 2, probSharpProfile vevA vevB (c.x (k.succAbove i)) (u' i)) =
        (vevAvg vevA vevB + vevHalfJump vevA vevB * Real.sign (u' 0)) *
          (vevAvg vevA vevB + vevHalfJump vevA vevB * Real.sign (u' 1)) := by
      rw [Fin.prod_univ_two]; simp only [probSharpProfile_def, hx, Pi.zero_apply, zero_sub,
        Real.sign_neg]; ring
    rw [passageProb_eq_normFactor_exp { c with x := Fin.insertNth k (c.x k) u' }]
    change (lam ^ (-3 : ℤ) * normFactorN c.tau * Real.exp (-quadFormB _ c.tau)) * _ = _
    rw [hB u', hprod, ← neg_mul]; ring
  simp_rw [hint_eq]
  rw [integral_const_mul, integral_quad2_sign_prod ha hcc hdet_pos, hdet, ← mul_assoc]
  have hnorm := normFactorN_three_mul_two_pi c hK
  dsimp only at hnorm; rw [hnorm, hden, ← kappaFactor_def]

private lemma integral_passageProb_insertNth_adj (c : StripConfig 3) (hx : c.x = 0)
    (vevA vevB : ℝ) (k : Fin 3) {da db dc dd J : ℝ}
    (hda : 0 < da) (hdb : 0 < db) (hdc : 0 < dc) (hdd : 0 < dd) (hJ : 0 ≤ J)
    (hJ_sq : J ^ 2 = da * dc / (db * (da + db + dc)))
    (hprod : deltaTau c.tau 0 * deltaTau c.tau 1 * deltaTau c.tau 2 * deltaTau c.tau 3 =
      da * db * dc * dd)
    (hden : dd * (da + db + dc) = 1 - c.tau k ^ 2)
    (hB : ∀ u' : Fin 2 → ℝ,
      quadFormB ({ c with x := Fin.insertNth k (c.x k) u' } : StripConfig 3).eta c.tau =
        (1 / 2 : ℝ) * (((1 / da + 1 / db) / corrScale c.R c.m ^ 2) * (u' 0) ^ 2 -
          2 * ((1 / db) / corrScale c.R c.m ^ 2) * (u' 0) * (u' 1) +
          ((1 / db + 1 / dc) / corrScale c.R c.m ^ 2) * (u' 1) ^ 2)) :
    (∫ u' : Fin 2 → ℝ,
        passageProb { c with x := Fin.insertNth k (c.x k) u' } *
          ∏ i : Fin 2, probSharpProfile vevA vevB (c.x (k.succAbove i)) (u' i)) =
      1 / (√Real.pi * corrScale c.R c.m * kappaFactor (c.tau k)) *
        (vevAvg vevA vevB ^ 2 + vevHalfJump vevA vevB ^ 2 * (2 / Real.pi) * Real.arctan J) := by
  let lam := corrScale c.R c.m
  have hlam : 0 < lam := corrScale_pos c.hR c.hm
  let b := (1 / db) / lam ^ 2; let K := (da + db + dc) / (da * db * dc)
  have hden' : deltaTau c.tau 0 * deltaTau c.tau 1 * deltaTau c.tau 2 * deltaTau c.tau 3 * K =
      1 - c.tau k ^ 2 := by
    rw [hprod]; dsimp only [K]; rw [show da * db * dc * dd * ((da + db + dc) / (da * db * dc)) =
      dd * (da + db + dc) by field_simp [hda.ne', hdb.ne', hdc.ne'], hden]
  have hb_ratio : b / √(K / lam ^ 4) = J := by
    refine (sq_eq_sq₀ (by dsimp only [b]; positivity) hJ).mp ?_
    rw [div_pow, Real.sq_sqrt (by dsimp only [K]; positivity), hJ_sq]
    dsimp only [b, K]; field_simp [hda.ne', hdb.ne', hdc.ne', hlam.ne']
  rw [integral_passageProb_insertNth_two c hx vevA vevB k
    (div_pos (add_pos (one_div_pos.mpr hda) (one_div_pos.mpr hdb)) (sq_pos_of_pos hlam))
    (div_pos (add_pos (one_div_pos.mpr hdb) (one_div_pos.mpr hdc)) (sq_pos_of_pos hlam))
    (div_pos (by linarith) (mul_pos (mul_pos hda hdb) hdc))
    (by dsimp only [lam]; field_simp [hda.ne', hdb.ne', hdc.ne', hlam.ne']; ring) hB hden',
    hb_ratio]

private lemma probSubleading_term_zero (c : StripConfig 3) (hx : c.x = 0) (vevA vevB : ℝ) :
    (∫ u' : Fin 2 → ℝ,
        passageProb { c with x := Fin.insertNth 0 (c.x 0) u' } *
          ∏ i : Fin 2, probSharpProfile vevA vevB (c.x ((0 : Fin 3).succAbove i)) (u' i)) =
      1 / (√Real.pi * corrScale c.R c.m * kappaFactor (c.tau 0)) *
        (vevAvg vevA vevB ^ 2 +
          vevHalfJump vevA vevB ^ 2 * (2 / Real.pi) *
            Real.arctan (collinearParamJ1 (c.corrMatrix 0 1) (c.corrMatrix 1 2))) := by
  have hd := fun j : Fin 4 => deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
  have hlam : 0 < corrScale c.R c.m := corrScale_pos c.hR c.hm
  have hv := deltaTau_three_vals c.tau
  refine integral_passageProb_insertNth_adj c hx vevA vevB 0 (hd 1) (hd 2) (hd 3) (hd 0)
    (mul_nonneg (bridgeCorrCoeff_pos (c.abs_tau_lt_one 1) (c.abs_tau_lt_one 2)).le
      (Real.sqrt_nonneg _)) (collinearParamJ_three_sq c).1 (by ring)
    (by rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]; ring) fun u' => ?_
  have h1 : ({ c with x := Fin.insertNth 0 (c.x 0) u' } : StripConfig 3).eta 1 =
      u' 0 / corrScale c.R c.m := eta_insertNth_succAbove c u' 0 0
  have h2 : ({ c with x := Fin.insertNth 0 (c.x 0) u' } : StripConfig 3).eta 2 =
      u' 1 / corrScale c.R c.m := eta_insertNth_succAbove c u' 0 1
  rw [quadFormB_three, eta_insertNth_same, h1, h2, hx]; simp only [Pi.zero_apply, zero_div]
  field_simp [hlam.ne', (hd 0).ne', (hd 1).ne', (hd 2).ne', (hd 3).ne']; ring

private lemma probSubleading_term_two (c : StripConfig 3) (hx : c.x = 0) (vevA vevB : ℝ) :
    (∫ u' : Fin 2 → ℝ,
        passageProb { c with x := Fin.insertNth 2 (c.x 2) u' } *
          ∏ i : Fin 2, probSharpProfile vevA vevB (c.x ((2 : Fin 3).succAbove i)) (u' i)) =
      1 / (√Real.pi * corrScale c.R c.m * kappaFactor (c.tau 2)) *
        (vevAvg vevA vevB ^ 2 +
          vevHalfJump vevA vevB ^ 2 * (2 / Real.pi) *
            Real.arctan (collinearParamJ3 (c.corrMatrix 0 1) (c.corrMatrix 1 2))) := by
  have hd := fun j : Fin 4 => deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
  have hlam : 0 < corrScale c.R c.m := corrScale_pos c.hR c.hm
  have hv := deltaTau_three_vals c.tau
  refine integral_passageProb_insertNth_adj c hx vevA vevB 2 (hd 0) (hd 1) (hd 2) (hd 3)
    (mul_nonneg (bridgeCorrCoeff_pos (c.abs_tau_lt_one 0) (c.abs_tau_lt_one 1)).le
      (Real.sqrt_nonneg _)) (collinearParamJ_three_sq c).2 rfl
    (by rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]; ring) fun u' => ?_
  have h0 := eta_insertNth_succAbove c u' 2 0; have h1 := eta_insertNth_succAbove c u' 2 1
  rw [quadFormB_three, show ({ c with x := Fin.insertNth 2 (c.x 2) u' } : StripConfig 3).eta 0 =
    u' 0 / corrScale c.R c.m from h0, show ({ c with x := Fin.insertNth 2 (c.x 2) u' } :
    StripConfig 3).eta 1 = u' 1 / corrScale c.R c.m from h1, eta_insertNth_same, hx]
  simp only [Pi.zero_apply, zero_div]
  field_simp [hlam.ne', (hd 0).ne', (hd 1).ne', (hd 2).ne', (hd 3).ne']; ring

private lemma probSubleading_term_one (c : StripConfig 3) (hx : c.x = 0) (vevA vevB : ℝ) :
    (∫ u' : Fin 2 → ℝ,
        passageProb { c with x := Fin.insertNth 1 (c.x 1) u' } *
          ∏ i : Fin 2, probSharpProfile vevA vevB (c.x ((1 : Fin 3).succAbove i)) (u' i)) =
      1 / (√Real.pi * corrScale c.R c.m * kappaFactor (c.tau 1)) * vevAvg vevA vevB ^ 2 := by
  have hd := fun j : Fin 4 => deltaTau_pos c.tau_top c.tau_strictAnti c.tau_bot j
  have hlam : 0 < corrScale c.R c.m := corrScale_pos c.hR c.hm
  have hv := deltaTau_three_vals c.tau
  let lam := corrScale c.R c.m; let d0 := deltaTau c.tau 0; let d1 := deltaTau c.tau 1
  let d2 := deltaTau c.tau 2; let d3 := deltaTau c.tau 3
  let a := (1 / d0 + 1 / d1) / lam ^ 2; let cc := (1 / d2 + 1 / d3) / lam ^ 2
  let K := (d0 + d1) * (d2 + d3) / (d0 * d1 * d2 * d3)
  have hB : ∀ u' : Fin 2 → ℝ,
      quadFormB ({ c with x := Fin.insertNth 1 (c.x 1) u' } : StripConfig 3).eta c.tau =
        (1 / 2 : ℝ) * (a * (u' 0) ^ 2 - 2 * 0 * (u' 0) * (u' 1) + cc * (u' 1) ^ 2) := fun u' => by
    have h0 : ({ c with x := Fin.insertNth 1 (c.x 1) u' } : StripConfig 3).eta 0 = u' 0 / lam :=
      eta_insertNth_succAbove c u' 1 0
    have h2 : ({ c with x := Fin.insertNth 1 (c.x 1) u' } : StripConfig 3).eta 2 = u' 1 / lam :=
      eta_insertNth_succAbove c u' 1 1
    rw [quadFormB_three, h0, eta_insertNth_same, h2, hx]
    dsimp only [a, cc, d0, d1, d2, d3, lam]; simp only [Pi.zero_apply, zero_div]
    field_simp [hlam.ne', (hd 0).ne', (hd 1).ne', (hd 2).ne', (hd 3).ne']; ring
  have hden : d0 * d1 * d2 * d3 * K = 1 - c.tau 1 ^ 2 := by
    calc d0 * d1 * d2 * d3 * K = (d0 + d1) * (d2 + d3) := by
          dsimp only [K, d0, d1, d2, d3]
          field_simp [(hd 0).ne', (hd 1).ne', (hd 2).ne', (hd 3).ne']
      _ = 1 - c.tau 1 ^ 2 := by
          dsimp only [d0, d1, d2, d3]; rw [hv.1, hv.2.1, hv.2.2.1, hv.2.2.2]; ring
  rw [integral_passageProb_insertNth_two c hx vevA vevB 1
    (by dsimp only [a, d0, d1, lam]; positivity [hd 0, hd 1])
    (by dsimp only [cc, d2, d3, lam]; positivity [hd 2, hd 3])
    (by dsimp only [K, d0, d1, d2, d3]; positivity [hd 0, hd 1, hd 2, hd 3])
    (by dsimp only [a, cc, K, d0, d1, d2, d3, lam]
        field_simp [hlam.ne', (hd 0).ne', (hd 1).ne', (hd 2).ne', (hd 3).ne']; ring)
    hB hden, zero_div, Real.arctan_zero, mul_zero, add_zero]

/-- Collinear `O(R⁻¹/²)` subleading three-point correlation function
`[⟨σ_c(0, y₁) σ_c(0, y₂) σ_c(0, y₃)⟩_{ab}]_1` in the probabilistic picture for arbitrary ordered
heights `c : StripConfig 3` with `c.x = 0`. -/
theorem probSubleadingCorrelator_collinear_three (c : StripConfig 3) (hx : c.x = 0)
    (vevA vevB ampA : ℝ) :
    probSubleadingCorrelator c (fun _ => vevA) (fun _ => vevB) (fun _ => ampA) =
      ampA / (√Real.pi * corrScale c.R c.m) * ((vevA + vevB) / 2) ^ 2 *
          (1 / kappaFactor (c.tau 0) + 1 / kappaFactor (c.tau 1) + 1 / kappaFactor (c.tau 2)) +
        ampA / (√Real.pi * corrScale c.R c.m) * ((vevA - vevB) ^ 2 / (2 * Real.pi)) *
          (Real.arctan (collinearParamJ1 (c.corrMatrix 0 1) (c.corrMatrix 1 2)) /
              kappaFactor (c.tau 0) +
            Real.arctan (collinearParamJ3 (c.corrMatrix 0 1) (c.corrMatrix 1 2)) /
              kappaFactor (c.tau 2)) := by
  rw [probSubleadingCorrelator_succ, Fin.sum_univ_three]
  simp only [probSubleading_term_zero c hx vevA vevB, probSubleading_term_one c hx vevA vevB,
    probSubleading_term_two c hx vevA vevB, vevAvg_def, vevHalfJump_def]; ring

/-- Repaired `O(R⁻¹/²)` subleading collinear triplet correlator for `symmetricTripletConfig`: the
two boundary terms combine into `(vevA - vevB) ^ 2 / (π * κ) * arctan (tripletCorrRho τ)`. -/
theorem probSubleadingCorrelator_symmetricTriplet_zero (R m y : ℝ)
    (hR : 0 < R) (hm : 0 < m) (hy0 : 0 < y) (hyR : y < R / 2) (vevA vevB ampA : ℝ) :
    probSubleadingCorrelator (symmetricTripletConfig R m 0 y hR hm hy0 hyR)
        (fun _ => vevA) (fun _ => vevB) (fun _ => ampA) =
      ampA * √(2 * m / (Real.pi * R)) *
        (((vevA + vevB) / 2) ^ 2 * (1 + 2 / kappaFactor (rescaledY R y)) +
          (vevA - vevB) ^ 2 / (Real.pi * kappaFactor (rescaledY R y)) *
            Real.arctan (tripletCorrRho (rescaledY R y))) := by
  let c := symmetricTripletConfig R m 0 y hR hm hy0 hyR
  have hx : c.x = 0 := by ext j; fin_cases j <;> simp [c, symmetricTripletConfig_def]
  have hlt : |tripletCorrRho (rescaledY R y)| < 1 := abs_tripletCorrRho_lt_one
    (by rw [rescaledY_def]; positivity) (by rw [rescaledY_def, div_lt_one hR]; linarith)
  have hden : 1 - tripletCorrRho (rescaledY R y) ^ 2 ≠ 0 := by nlinarith [abs_lt.mp hlt]
  have hJ1 : collinearParamJ1 (tripletCorrRho (rescaledY R y)) (tripletCorrRho (rescaledY R y)) =
      tripletCorrRho (rescaledY R y) := by
    rw [collinearParamJ1_def, div_self hden, Real.sqrt_one, mul_one]
  have hJ3 : collinearParamJ3 (tripletCorrRho (rescaledY R y)) (tripletCorrRho (rescaledY R y)) =
      tripletCorrRho (rescaledY R y) := by
    rw [collinearParamJ3_def, div_self hden, Real.sqrt_one, mul_one]
  have hpre : 1 / (√Real.pi * corrScale R m) = √(2 * m / (Real.pi * R)) := by
    rw [corrScale_def, ← Real.sqrt_mul Real.pi_pos.le, one_div, ← Real.sqrt_inv]
    congr 1; field_simp [hR.ne', hm.ne', Real.pi_ne_zero]
  have hk_ne : kappaFactor (rescaledY R y) ≠ 0 :=
    (kappaFactor_pos (abs_rescaledY_lt_one hR (abs_lt.mpr ⟨by linarith, hyR⟩))).ne'
  rw [probSubleadingCorrelator_collinear_three c hx vevA vevB ampA, show c.R = R from rfl,
    show c.m = m from rfl, show c.tau 0 = rescaledY R y by rw [symmetricTriplet_tau]; rfl,
    show c.tau 1 = 0 by rw [symmetricTriplet_tau]; rfl,
    show c.tau 2 = -rescaledY R y by rw [symmetricTriplet_tau]; rfl,
    show c.corrMatrix 0 1 = tripletCorrRho (rescaledY R y) by rw [symmetricTriplet_corrMatrix]; rfl,
    show c.corrMatrix 1 2 = tripletCorrRho (rescaledY R y) by rw [symmetricTriplet_corrMatrix]; rfl,
    hJ1, hJ3, show kappaFactor 0 = 1 by simp [kappaFactor_def],
    show kappaFactor (-rescaledY R y) = kappaFactor (rescaledY R y) by simp [kappaFactor_def],
    div_one,
    show ampA / (√Real.pi * corrScale R m) = ampA * (1 / (√Real.pi * corrScale R m)) by ring,
    hpre]
  field_simp [Real.pi_ne_zero, hk_ne]; ring

/-- Genuine-carrier counterexample showing that denominator `2 * π * κ` in `(09042021_1009)`
(Sec. 3.4, line 1969) differs from the exact specialization
`probSubleadingCorrelator_symmetricTriplet_zero`. -/
theorem probSubleadingCorrelator_symmetricTriplet_zero_ne_halved :
    probSubleadingCorrelator (symmetricTripletConfig 4 1 0 1 (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) (fun _ => (1 : ℝ)) ≠
      (1 : ℝ) * √(2 * 1 / (Real.pi * 4)) *
        ((((-1 : ℝ) + 1) / 2) ^ 2 * (1 + 2 / kappaFactor (rescaledY 4 1)) +
          ((-1 : ℝ) - 1) ^ 2 / (2 * Real.pi * kappaFactor (rescaledY 4 1)) *
            Real.arctan (tripletCorrRho (rescaledY 4 1))) := by
  rw [probSubleadingCorrelator_symmetricTriplet_zero]
  have h1 := Real.arctan_pos.mpr (tripletCorrRho_pos (abs_rescaledY_lt_one (R := 4) (y := 1)
    (by norm_num) (by norm_num)))
  have h2 : 0 < √(2 * (1 : ℝ) / (Real.pi * 4)) := Real.sqrt_pos.mpr (by positivity)
  have h3 := kappaFactor_pos (abs_rescaledY_lt_one (R := 4) (y := 1) (by norm_num) (by norm_num))
  intro heq
  have hdiff : √(2 * (1 : ℝ) / (Real.pi * 4)) * (2 * Real.arctan (tripletCorrRho (rescaledY 4 1)) /
      (Real.pi * kappaFactor (rescaledY 4 1))) = 0 := by linear_combination heq
  exact absurd hdiff (ne_of_gt (by positivity))

end CollinearSubleading

/-! ### 2. Ising and `q`-State Potts Specializations -/

section IsingAndPotts

/-- Ising specialization of `tripletCorrelator` (`vevA = -M`, `vevB = M`):
`g_3(x, y) = M ^ 3 * 𝒴(η, τ)`. -/
theorem tripletCorrelator_ising (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (M : ℝ) :
    tripletCorrelator R m x y hR hm hy0 hyR (-M) M =
      M ^ 3 * tripletFunY (rescaledX R m x) (rescaledY R y) := by
  rw [tripletCorrelator_eq]; ring

/-- `q`-state Potts vacuum expectation value `⟨σ_c⟩_a = (q * δ_{ac} - 1) / (q - 1) * M`. -/
def pottsVev (q M : ℝ) {α : Type*} [DecidableEq α] (a c : α) : ℝ :=
  (q * (if a = c then 1 else 0) - 1) / (q - 1) * M

/-- Definitional unfolding of `pottsVev`. -/
theorem pottsVev_def (q M : ℝ) {α : Type*} [DecidableEq α] (a c : α) :
    pottsVev q M a c = (q * (if a = c then 1 else 0) - 1) / (q - 1) * M := by rfl

/-- Repaired general same-spin `q`-state Potts triplet correlator
`⟨σ_c(0, y) σ_c(x, 0) σ_c(0, -y)⟩_{ab}` for `q ≠ 1`. -/
theorem tripletCorrelator_potts (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) {q : ℝ} (hq : q ≠ 1) (M : ℝ)
    {α : Type*} [DecidableEq α] (a b c : α) :
    let δac : ℝ := if a = c then 1 else 0
    let δbc : ℝ := if b = c then 1 else 0
    let η : ℝ := rescaledX R m x
    let τ : ℝ := rescaledY R y
    tripletCorrelator R m x y hR hm hy0 hyR (pottsVev q M a c) (pottsVev q M b c) =
      -(q ^ 3 * M ^ 3 / (8 * (q - 1) ^ 3)) * (δac - δbc) ^ 3 * tripletFunY η τ +
        q ^ 2 * M ^ 3 / (8 * (q - 1) ^ 3) * (δac - δbc) ^ 2 * (q * (δac + δbc) - 2) *
          tripletFunK η τ -
        q * M ^ 3 / (8 * (q - 1) ^ 3) * (δac - δbc) * (q * (δac + δbc) - 2) ^ 2 *
          TauCeti.Real.erf η +
        M ^ 3 / (8 * (q - 1) ^ 3) * (q * (δac + δbc) - 2) ^ 3 := by
  intro δac δbc η τ
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have hsub : pottsVev q M a c - pottsVev q M b c = q * M / (q - 1) * (δac - δbc) := by
    simp only [pottsVev_def]; change (q * δac - 1) / _ * M - (q * δbc - 1) / _ * M = _
    field_simp [hq1]; ring
  have hadd : pottsVev q M a c + pottsVev q M b c = M / (q - 1) * (q * (δac + δbc) - 2) := by
    simp only [pottsVev_def]; change (q * δac - 1) / _ * M + (q * δbc - 1) / _ * M = _
    field_simp [hq1]; ring
  rw [tripletCorrelator_eq, hsub, hadd]; dsimp only [η, τ]; field_simp [hq1]; ring

/-- Genuine-carrier counterexample showing that the overall minus sign in `(29012021_1239)`
(Sec. 3.4, lines 2009–2012) disagrees with `tripletCorrelator` for the non-boundary `q = 3` Potts
case `c ≠ a, c ≠ b`. -/
theorem tripletCorrelator_potts_ne_negated :
    let δac : ℝ := if (0 : Fin 3) = 2 then 1 else 0
    let δbc : ℝ := if (1 : Fin 3) = 2 then 1 else 0
    let η : ℝ := rescaledX 4 1 0
    let τ : ℝ := rescaledY 4 1
    let q : ℝ := 3
    let M : ℝ := 1
    tripletCorrelator 4 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (pottsVev q M (0 : Fin 3) 2) (pottsVev q M (1 : Fin 3) 2) ≠
      q ^ 3 * M ^ 3 / (8 * (q - 1) ^ 3) * (δac - δbc) ^ 3 * tripletFunY η τ -
        q ^ 2 * M ^ 3 / (8 * (q - 1) ^ 3) * (δac - δbc) ^ 2 * (q * (δac + δbc) - 2) *
          tripletFunK η τ +
        q * M ^ 3 / (8 * (q - 1) ^ 3) * (δac - δbc) * (q * (δac + δbc) - 2) ^ 2 *
          TauCeti.Real.erf η -
        M ^ 3 / (8 * (q - 1) ^ 3) * (q * (δac + δbc) - 2) ^ 3 := by
  intro δac δbc η τ q M
  rw [tripletCorrelator_potts 4 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num : (3 : ℝ) ≠ 1) 1 (0 : Fin 3) 1 2]
  simp [δac, δbc, q, M]; norm_num

/-- Repaired boundary-color specialization (`c = b` with `a ≠ b`) of the `q`-state Potts triplet
correlator for `q ≠ 1`. -/
theorem tripletCorrelator_potts_boundary (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) {q : ℝ} (hq : q ≠ 1) (M : ℝ)
    {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    let η : ℝ := rescaledX R m x
    let τ : ℝ := rescaledY R y
    tripletCorrelator R m x y hR hm hy0 hyR (pottsVev q M a b) (pottsVev q M b b) =
      M ^ 3 / (8 * (q - 1) ^ 3) *
        (q ^ 3 * tripletFunY η τ + q ^ 2 * (q - 2) * tripletFunK η τ +
          q * (q - 2) ^ 2 * TauCeti.Real.erf η + (q - 2) ^ 3) := by
  intro η τ
  rw [tripletCorrelator_potts R m x y hR hm hy0 hyR hq M a b b]
  simp [hab]; dsimp only [η, τ]; ring

/-- Genuine-carrier counterexample showing that the flipped signs on `q ^ 2 * (q - 2) * 𝒦` and
`(q - 2) ^ 3` in `(29012021_1254)` (Sec. 3.4, lines 2019–2020) disagree with
`tripletCorrelator` at `q = 3, x = 0`. -/
theorem tripletCorrelator_potts_boundary_ne_alt_signs :
    let η : ℝ := rescaledX 4 1 0
    let τ : ℝ := rescaledY 4 1
    let q : ℝ := 3
    let M : ℝ := 1
    tripletCorrelator 4 1 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (pottsVev q M (0 : Fin 3) 1) (pottsVev q M (1 : Fin 3) 1) ≠
      M ^ 3 / (8 * (q - 1) ^ 3) *
        (q ^ 3 * tripletFunY η τ - q ^ 2 * (q - 2) * tripletFunK η τ +
          q * (q - 2) ^ 2 * TauCeti.Real.erf η - (q - 2) ^ 3) := by
  intro η τ q M
  rw [tripletCorrelator_potts_boundary 4 1 0 1 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num : (3 : ℝ) ≠ 1) 1 Fin.zero_ne_one]
  have hη0 : rescaledX 4 1 0 = 0 := by simp [rescaledX_def]
  have hK_pos : 0 < tripletFunK 0 (rescaledY 4 1) := by
    rw [tripletFunK_zero_left (by rw [rescaledY_def]; positivity) (by rw [rescaledY_def]; norm_num)]
    have hρ := tripletCorrRho_pos
      (abs_rescaledY_lt_one (R := 4) (y := 1) (by norm_num) (by norm_num))
    have ha1 := Real.arcsin_pos.mpr hρ; have ha2 := Real.arcsin_pos.mpr (sq_pos_of_pos hρ)
    positivity
  dsimp only [η, τ, q, M]; rw [hη0, tripletFunY_zero_left, TauCeti.Real.erf_zero]; intro heq
  linarith

/-- Continuity limit `q → 2` of the Potts boundary-color triplet correlator recovers the Ising
formula `M ^ 3 * 𝒴(η, τ)`. -/
theorem tendsto_tripletCorrelator_potts_boundary_two (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) (M : ℝ) {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    Tendsto
      (fun q => tripletCorrelator R m x y hR hm hy0 hyR (pottsVev q M a b) (pottsVev q M b b))
      (𝓝[{1}ᶜ] 2) (𝓝 (M ^ 3 * tripletFunY (rescaledX R m x) (rescaledY R y))) := by
  let η : ℝ := rescaledX R m x; let τ : ℝ := rescaledY R y
  let g : ℝ → ℝ := fun q => M ^ 3 / (8 * (q - 1) ^ 3) *
    (q ^ 3 * tripletFunY η τ + q ^ 2 * (q - 2) * tripletFunK η τ +
      q * (q - 2) ^ 2 * TauCeti.Real.erf η + (q - 2) ^ 3)
  have hg_cont : ContinuousAt g 2 := by fun_prop (disch := norm_num)
  have hlim : Tendsto g (𝓝[{1}ᶜ] 2) (𝓝 (M ^ 3 * tripletFunY η τ)) := by
    rw [← show g 2 = M ^ 3 * tripletFunY η τ by dsimp only [g]; ring]
    exact hg_cont.tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (by filter_upwards [self_mem_nhdsWithin] with q hq; exact
    (tripletCorrelator_potts_boundary R m x y hR hm hy0 hyR (by simpa using hq) M hab).symm)

/-- Non-boundary-color specialization (`c ≠ a, c ≠ b`) of the `q`-state Potts triplet correlator:
at leading order `g_3 = -M ^ 3 / (q - 1) ^ 3` (constant in `(x, y)`). -/
theorem tripletCorrelator_potts_nonboundary (R m x y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) {q : ℝ} (hq : q ≠ 1) (M : ℝ)
    {α : Type*} [DecidableEq α] {a b c : α} (hac : a ≠ c) (hbc : b ≠ c) :
    tripletCorrelator R m x y hR hm hy0 hyR (pottsVev q M a c) (pottsVev q M b c) =
      -M ^ 3 / (q - 1) ^ 3 := by
  rw [tripletCorrelator_potts R m x y hR hm hy0 hyR hq M a b c]
  simp only [hac, hbc, ↓reduceIte]; field_simp [sub_ne_zero.mpr hq]; ring

/-- Interface structure amplitude `A_{ab}^{(σ_c)} = (2 - q * (δ_{ca} + δ_{cb})) / 2 * (B_q * M / m)`
for the `q`-state Potts field theory (`(09042021_1016)`). -/
def pottsStructureAmp (q Bq M m : ℝ) {α : Type*} [DecidableEq α] (a b c : α) : ℝ :=
  (2 - q * ((if c = a then 1 else 0) + (if c = b then 1 else 0))) / 2 * (Bq * M / m)

/-- Definitional unfolding of `pottsStructureAmp`. -/
theorem pottsStructureAmp_def (q Bq M m : ℝ) {α : Type*} [DecidableEq α] (a b c : α) :
    pottsStructureAmp q Bq M m a b c =
      (2 - q * ((if c = a then 1 else 0) + (if c = b then 1 else 0))) / 2 * (Bq * M / m) := by rfl

/-- Subleading `O(R⁻¹/²)` collinear Potts triplet correlator `[g_3(0, y)]_1` for `q ≠ 1`, matching
`(09042021_1021)` verbatim. -/
theorem probSubleadingCorrelator_potts_zero (R m y : ℝ) (hR : 0 < R) (hm : 0 < m)
    (hy0 : 0 < y) (hyR : y < R / 2) {q : ℝ} (hq : q ≠ 1) (Bq M : ℝ)
    {α : Type*} [DecidableEq α] (a b c : α) :
    let δca : ℝ := if c = a then 1 else 0
    let δcb : ℝ := if c = b then 1 else 0
    let κ : ℝ := kappaFactor (rescaledY R y)
    let ρ12 : ℝ := tripletCorrRho (rescaledY R y)
    probSubleadingCorrelator (symmetricTripletConfig R m 0 y hR hm hy0 hyR)
        (fun _ => pottsVev q M a c) (fun _ => pottsVev q M b c)
        (fun _ => pottsStructureAmp q Bq M m a b c) =
      -(M ^ 3 / √(2 * Real.pi * m * R)) * ((q * (δca + δcb) - 2) * Bq / (q - 1) ^ 2) *
        ((q * (δca + δcb) - 2) ^ 2 * (1 / 4 + 1 / (2 * κ)) +
          q ^ 2 * (δca - δcb) ^ 2 * (Real.arctan ρ12 / (Real.pi * κ))) := by
  intro δca δcb κ ρ12
  rw [probSubleadingCorrelator_symmetricTriplet_zero]
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  have ha : (if a = c then (1 : ℝ) else 0) = δca := by by_cases h : a = c <;> simp [h, eq_comm, δca]
  have hb : (if b = c then (1 : ℝ) else 0) = δcb := by by_cases h : b = c <;> simp [h, eq_comm, δcb]
  have hsub : pottsVev q M a c - pottsVev q M b c = q * M / (q - 1) * (δca - δcb) := by
    simp only [pottsVev_def, ha, hb]; field_simp [hq1]; ring
  have hadd : pottsVev q M a c + pottsVev q M b c = M / (q - 1) * (q * (δca + δcb) - 2) := by
    simp only [pottsVev_def, ha, hb]; field_simp [hq1]; ring
  have hsqrt : √(2 * m / (Real.pi * R)) * (1 / m) = 2 / √(2 * Real.pi * m * R) := by
    refine eq_div_of_mul_eq (by positivity) ?_
    rw [mul_right_comm, ← Real.sqrt_mul (by positivity), show (2 * m / (Real.pi * R)) *
        (2 * Real.pi * m * R) = (2 * m) ^ 2 by field_simp [Real.pi_ne_zero, hR.ne'],
      Real.sqrt_sq (by positivity)]; field_simp [hm.ne']
  have hk_ne : κ ≠ 0 :=
    (kappaFactor_pos (abs_rescaledY_lt_one hR (abs_lt.mpr ⟨by linarith, hyR⟩))).ne'
  rw [pottsStructureAmp_def, hsub, hadd, show (2 - q * ((if c = a then (1 : ℝ) else 0) +
      (if c = b then 1 else 0))) / 2 * (Bq * M / m) * √(2 * m / (Real.pi * R)) =
      (2 - q * (δca + δcb)) / 2 * (Bq * M) * (√(2 * m / (Real.pi * R)) * (1 / m)) by
      dsimp only [δca, δcb]; ring, hsqrt]; dsimp only [κ, ρ12] at hk_ne ⊢
  field_simp [hq1, Real.pi_ne_zero, hk_ne, show √(2 * Real.pi * m * R) ≠ 0 by positivity]; ring

end IsingAndPotts

end Papers.arxiv_2104_05073
