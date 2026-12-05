module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Deen Bastian, Grzegorz Rempala,
   Herschel Rabitz, "The Jacobi Theta Distribution", arXiv:2111.05336,
   https://arxiv.org/abs/2111.05336. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2111_05336.ProductMoments
public import Papers.arxiv_2111_05336.ThetaKernel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic
import TauCeti.Probability.RandomMeasure.Superposition

/-!
# The Jacobi Theta Distribution: Law and Spectra

Formalization of Section 3 (``, lines 180–185) of Caleb Deen Bastian,
Grzegorz A. Rempala, and Herschel Rabitz, *"The Jacobi theta distribution"*, `arXiv:2111.05336`,
proved in Lean 4 under standard Lean axioms on canonical `Mathlib` and `TauCeti` carriers. For
exact moments, shape statistics (`Corollary`, line 201), and all-order moment bounds
(``, line 215), see `Papers.arxiv_2111_05336.JacobiThetaMoments`; for moment
determinacy, the moment generating function, and the exact CDF parameter estimator (line 232), see
`Papers.arxiv_2111_05336.MomentsAndEstimator`.

## Main declarations

* **Random-measure representation (``)**:
  `ProbabilityTheory.hasLaw_tsum_div_nat_add_one_sq_jacobiTheta`,
  `ProbabilityTheory.hasLaw_randomMeasureIntegral_jacobiTheta`,
  `ProbabilityTheory.hasLaw_iidExp_tsum_jacobiTheta`,
  `ProbabilityTheory.hasLaw_iidExp_randomMeasureIntegral_jacobiTheta`.
* **Frequency and phase spectra**:
  `ProbabilityTheory.jacobiThetaFreqSpectrum`, `ProbabilityTheory.jacobiThetaPhaseSpectrum`,
  `ProbabilityTheory.charFun_jacobiThetaMeasure`,
  `ProbabilityTheory.normSq_jacobiThetaFreqSpectrum`,
  `ProbabilityTheory.ofReal_normSq_jacobiThetaFreqSpectrum`.

## Source correspondence

* Theorem `` (line 180): `hasLaw_tsum_div_nat_add_one_sq_jacobiTheta`,
  `hasLaw_randomMeasureIntegral_jacobiTheta`.
* Frequency and phase spectra (line 185): `jacobiThetaFreqSpectrum`, `jacobiThetaPhaseSpectrum`,
  `charFun_jacobiThetaMeasure`, `normSq_jacobiThetaFreqSpectrum`,
  `ofReal_normSq_jacobiThetaFreqSpectrum`.

## Source discrepancies

* **Frequency spectrum magnitude squared (line 185)**: the formula
  `|C(ω)|^2 = |ω| m π^2 csch (√(-i ω m) π) csch (√(i ω m) π)` holds for all `ω ≠ 0`
  (`ProbabilityTheory.ofReal_normSq_jacobiThetaFreqSpectrum`), whereas at `ω = 0` the expression has
  a removable `0 · ∞` indeterminacy while `C(0) = 1` gives `|C(0)|^2 = 1`.
* For the discrepancy concerning Proposition `` (line 215, moment generating
  function finiteness domain), see `Papers.arxiv_2111_05336.MomentsAndEstimator`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2111_05336

open Papers.arxiv_2111_05336.MeasureTheory.Measure

namespace ProbabilityTheory

/-! ### 1. Random-measure representation (``, line 180) -/

section RandomMeasureLaw

private lemma hasLaw_expMeasure_moments {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} (hm : 0 < m) (hY : HasLaw Y (expMeasure m⁻¹) P) :
    (∀ᵐ ω ∂P, 0 ≤ Y ω) ∧
      (∀ n : ℕ, Integrable (fun ω ↦ Y ω ^ n) P ∧
        ∫ ω, Y ω ^ n ∂P = (n.factorial : ℝ) * m ^ n) := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  have h0 : ∀ᵐ ω ∂P, 0 ≤ Y ω :=
    (TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hY).mono fun _ h ↦ h.le
  refine ⟨h0, fun n ↦ ?_⟩
  have hint_exp : Integrable (fun z : ℝ ↦ z ^ n) (expMeasure m⁻¹) :=
    TauCeti.Probability.integrable_pow_expMeasure hr n
  rw [← hY.map_eq] at hint_exp
  have hint_P : Integrable (fun ω ↦ Y ω ^ n) P :=
    (integrable_map_measure (continuous_pow n).aestronglyMeasurable hY.aemeasurable).mp hint_exp
  have heq : ∫ ω, Y ω ^ n ∂P = ∫ z : ℝ, z ^ n ∂expMeasure m⁻¹ := by
    rw [← hY.map_eq, integral_map hY.aemeasurable (continuous_pow n).aestronglyMeasurable]
  rw [heq, TauCeti.Probability.integral_pow_expMeasure hr n, inv_pow, div_inv_eq_mul]
  exact ⟨hint_P, rfl⟩

private lemma integral_norm_expLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → ℝ} {m : ℝ} (hm : 0 < m) (hY : HasLaw Y (expMeasure m⁻¹) P) :
    ∫ ω, ‖Y ω‖ ∂P = m := by
  have hae : (fun ω ↦ ‖Y ω‖) =ᵐ[P] fun ω ↦ Y ω ^ 1 := by
    filter_upwards [(hasLaw_expMeasure_moments hm hY).1] with ω hω
    rw [Real.norm_of_nonneg hω, pow_one]
  rw [integral_congr_ae hae]
  simpa using ((hasLaw_expMeasure_moments hm hY).2 1).2

private lemma integral_exp_neg_mul_expMeasure_inv {m c : ℝ} (hm : 0 < m) (hc : 0 ≤ c) :
    ∫ z : ℝ, Real.exp (-c * z) ∂expMeasure m⁻¹ = (1 + c * m)⁻¹ := by
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  have hneg : -c < m⁻¹ := by linarith
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hr hneg
  simp only [mgf, id_eq] at hmgf
  rw [hmgf, sub_neg_eq_add]
  field_simp [hm.ne']

/-- **Theorem (``, line 180 — infinite-series law)**: for `0 < m` and mutually
independent exponential weights `W k ~ expMeasure m⁻¹`, the series `∑' k, W k / (k + 1)^2` has
law `jacobiThetaMeasure m`. -/
theorem hasLaw_tsum_div_nat_add_one_sq_jacobiTheta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℕ → Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hW_meas : ∀ k, Measurable (W k)) (hind : iIndepFun W P)
    (hW_law : ∀ k, HasLaw (W k) (expMeasure m⁻¹) P) :
    HasLaw (fun ω ↦ ∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2) (jacobiThetaMeasure m) P := by
  let _ := hind.isProbabilityMeasure
  let _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  let d : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let f : ℝ → ℝ := fun x ↦ 1 / x ^ 2
  have hW0 : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω := fun k ↦ (hasLaw_expMeasure_moments hm (hW_law k)).1
  have hW_int : ∀ k, Integrable (W k) P := fun k ↦ by
    simpa using ((hasLaw_expMeasure_moments hm (hW_law k)).2 1).1
  have hW_norm : ∀ k, ∫ ω, ‖W k ω‖ ∂P = m := fun k ↦ integral_norm_expLaw hm (hW_law k)
  have hs1 : Summable fun k : ℕ ↦ (∫ ω, ‖W k ω‖ ∂P) * |f (d k)| := by
    simp_rw [hW_norm]
    refine (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ ?_
    dsimp [f, d]
    rw [abs_of_pos (by positivity)]
  have hint_tsum := iIndepFun.integrable_tsum_fixedAtomRandomMeasure d hW_meas hind hW_int f hs1
  let X : Ω → ℝ := fun ω ↦ ∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2
  have hX_eq : X = fun ω ↦ ∑' k : ℕ, W k ω * f (d k) := by
    funext ω
    refine tsum_congr fun k ↦ ?_
    dsimp [f, d]
    ring
  have hX_meas : Measurable X := Measurable.tsum fun k ↦ (hW_meas k).div_const _
  have hX0 : ∀ᵐ ω ∂P, 0 ≤ X ω := by
    filter_upwards [ae_all_iff.mpr hW0] with ω hω
    exact tsum_nonneg fun k ↦ div_nonneg (hω k) (sq_nonneg _)
  have hlap : ∀ α : ℝ, 0 ≤ α →
      ∫ ω, Real.exp (-α * X ω) ∂P = ∫ x, Real.exp (-α * x) ∂jacobiThetaMeasure m := by
    intro α hα
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · rw [integral_exp_neg_zero_mul_jacobiThetaMeasure hm]
      simp
    · let fα : ℝ → ℝ := fun x ↦ α / x ^ 2
      have hfα_meas : Measurable fα := measurable_const.div (measurable_id.pow_const 2)
      have hfα0 : ∀ k, 0 ≤ fα (d k) := fun k ↦ by dsimp [fα, d]; positivity
      have hsα : ∀ᵐ ω ∂P, Summable fun k : ℕ ↦ W k ω * fα (d k) := by
        filter_upwards [hint_tsum.1] with ω hω
        refine (hω.mul_left α).congr fun k ↦ ?_
        dsimp [f, fα, d]
        ring
      have hXα : ∀ ω, -α * X ω = -(∑' k : ℕ, W k ω * fα (d k)) := fun ω ↦ by
        dsimp [X, fα, d]
        rw [← tsum_mul_left, ← tsum_neg]
        refine tsum_congr fun k ↦ ?_
        ring
      simp_rw [hXα]
      rw [iIndepFun.integral_exp_neg_tsum_fixedAtomRandomMeasure
        d hW_meas hind hW0 hfα_meas hfα0 hsα,
        integral_exp_neg_mul_jacobiThetaMeasure hm hα_pos,
        ← Real.tprod_inv_one_add_mul_div_nat_add_one_sq hα_pos hm]
      refine tprod_congr fun k ↦ ?_
      have heq_map :
          ∫ ω, Real.exp (-fα (d k) * W k ω) ∂P =
            ∫ z : ℝ, Real.exp (-fα (d k) * z) ∂expMeasure m⁻¹ := by
        rw [← (hW_law k).map_eq]
        exact (integral_map (hW_meas k).aemeasurable
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul measurable_id)).aestronglyMeasurable).symm
      rw [heq_map, integral_exp_neg_mul_expMeasure_inv hm (hfα0 k)]
      dsimp [fα, d]
      congr 1
      ring
  have hη0 : ∀ᵐ x ∂jacobiThetaMeasure m, 0 ≤ x :=
    (ae_pos_jacobiThetaMeasure hm).mono fun _ hx ↦ hx.le
  let μ₁ : Measure ℝ≥0 := (P.map X).map Real.toNNReal
  let μ₂ : Measure ℝ≥0 := (jacobiThetaMeasure m).map Real.toNNReal
  have hμ₁_prob : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr
      ((Measure.isProbabilityMeasure_map_iff hX_meas.aemeasurable).mpr inferInstance)
  have hμ₂_prob : IsProbabilityMeasure μ₂ :=
    (Measure.isProbabilityMeasure_map_iff measurable_real_toNNReal.aemeasurable).mpr inferInstance
  have hμ_eq : μ₁ = μ₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hexp_meas : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-t * (y : ℝ))) μ₁ :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable
    have hexp_meas2 : AEStronglyMeasurable (fun y : ℝ≥0 ↦ Real.exp (-t * (y : ℝ))) μ₂ :=
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul measurable_coe_nnreal_real)).aestronglyMeasurable
    have hint1 : ∫ y : ℝ≥0, Real.exp (-t * (y : ℝ)) ∂μ₁ = ∫ ω, Real.exp (-t * X ω) ∂P := by
      dsimp [μ₁]
      rw [integral_map measurable_real_toNNReal.aemeasurable hexp_meas]
      refine (integral_map hX_meas.aemeasurable
        (hexp_meas.comp_measurable measurable_real_toNNReal)).trans (integral_congr_ae ?_)
      filter_upwards [hX0] with ω hω
      dsimp only [Function.comp_apply]
      rw [Real.coe_toNNReal _ hω]
    have hint2 :
        ∫ y : ℝ≥0, Real.exp (-t * (y : ℝ)) ∂μ₂ =
          ∫ x, Real.exp (-t * x) ∂jacobiThetaMeasure m := by
      dsimp [μ₂]
      rw [integral_map measurable_real_toNNReal.aemeasurable hexp_meas2]
      refine integral_congr_ae ?_
      filter_upwards [hη0] with x hx
      rw [Real.coe_toNNReal _ hx]
    rw [hint1, hint2, hlap t ht]
  have hmap_back (ν : Measure ℝ) (hν : ∀ᵐ x ∂ν, 0 ≤ x) :
      (ν.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ν := by
    rw [Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
    have hae_id : (NNReal.toReal ∘ Real.toNNReal) =ᵐ[ν] id :=
      hν.mono fun x hx ↦ Real.coe_toNNReal x hx
    rw [Measure.map_congr hae_id, Measure.map_id]
  refine ⟨hX_meas.aemeasurable, ?_⟩
  rw [← hmap_back (P.map X) ((ae_map_iff hX_meas.aemeasurable measurableSet_Ici).mpr hX0),
    ← hmap_back (jacobiThetaMeasure m) hη0]
  exact congrArg (Measure.map ((↑) : ℝ≥0 → ℝ)) hμ_eq

/-- **Theorem (``, line 180 — random-measure integral law)**: for `0 < m` and a
fixed-atom additive random measure `N = fixedAtomRandomMeasure (fun k ↦ k + 1) W` with independent
exponential weights `W k ~ expMeasure m⁻¹`, the random integral `Nf` with `f(x) = 1 / x^2` has
law `jacobiThetaMeasure m`. -/
theorem hasLaw_randomMeasureIntegral_jacobiTheta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {W : ℕ → Ω → ℝ} {m : ℝ} (hm : 0 < m)
    (hW_meas : ∀ k, Measurable (W k)) (hind : iIndepFun W P)
    (hW_law : ∀ k, HasLaw (W k) (expMeasure m⁻¹) P) :
    HasLaw
      (randomMeasureIntegral (fixedAtomRandomMeasure (fun k : ℕ ↦ (k : ℝ) + 1) W)
        (fun x : ℝ ↦ 1 / x ^ 2))
      (jacobiThetaMeasure m) P := by
  let _ := hind.isProbabilityMeasure
  let d : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let f : ℝ → ℝ := fun x ↦ 1 / x ^ 2
  have hf_meas : Measurable f := measurable_const.div (measurable_id.pow_const 2)
  have hW0 : ∀ k, ∀ᵐ ω ∂P, 0 ≤ W k ω := fun k ↦ (hasLaw_expMeasure_moments hm (hW_law k)).1
  have hW_int : ∀ k, Integrable (W k) P := fun k ↦ by
    simpa using ((hasLaw_expMeasure_moments hm (hW_law k)).2 1).1
  have hW_norm : ∀ k, ∫ ω, ‖W k ω‖ ∂P = m := fun k ↦ integral_norm_expLaw hm (hW_law k)
  have hs1 : Summable fun k : ℕ ↦ (∫ ω, ‖W k ω‖ ∂P) * |f (d k)| := by
    simp_rw [hW_norm]
    refine (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ ?_
    dsimp [f, d]
    rw [abs_of_pos (by positivity)]
  have hint_tsum := iIndepFun.integrable_tsum_fixedAtomRandomMeasure d hW_meas hind hW_int f hs1
  have hae_eq :
      randomMeasureIntegral (fixedAtomRandomMeasure d W) f =ᵐ[P]
        fun ω ↦ ∑' k : ℕ, W k ω / ((k : ℝ) + 1) ^ 2 := by
    filter_upwards [ae_all_iff.mpr hW0, hint_tsum.1] with ω hω0 hωs
    rw [randomMeasureIntegral_apply,
      integral_fixedAtomRandomMeasure d W ω hf_meas hω0 (fun k ↦ by dsimp [f, d]; positivity) hωs]
    refine tsum_congr fun k ↦ ?_
    dsimp [f, d]
    ring
  have hbase := hasLaw_tsum_div_nat_add_one_sq_jacobiTheta hm hW_meas hind hW_law
  exact ⟨hbase.aemeasurable.congr hae_eq.symm,
    (Measure.map_congr hae_eq).trans hbase.map_eq⟩

/-- Canonical instantiation of `hasLaw_tsum_div_nat_add_one_sq_jacobiTheta` on
`(iidExpSpace, iidExpMeasure m⁻¹)`. -/
theorem hasLaw_iidExp_tsum_jacobiTheta {m : ℝ} (hm : 0 < m) :
    HasLaw (fun ω : iidExpSpace ↦ ∑' k : ℕ, iidExpCoord k ω / ((k : ℝ) + 1) ^ 2)
      (jacobiThetaMeasure m) (iidExpMeasure m⁻¹) :=
  hasLaw_tsum_div_nat_add_one_sq_jacobiTheta hm measurable_iidExpCoord
    (iIndepFun_iidExpCoord (inv_pos.mpr hm)) (hasLaw_iidExpCoord (inv_pos.mpr hm))

/-- Canonical instantiation of `hasLaw_randomMeasureIntegral_jacobiTheta` on
`(iidExpSpace, iidExpMeasure m⁻¹)`. -/
theorem hasLaw_iidExp_randomMeasureIntegral_jacobiTheta {m : ℝ} (hm : 0 < m) :
    HasLaw
      (randomMeasureIntegral (fixedAtomRandomMeasure (fun k : ℕ ↦ (k : ℝ) + 1) iidExpCoord)
        (fun x : ℝ ↦ 1 / x ^ 2))
      (jacobiThetaMeasure m) (iidExpMeasure m⁻¹) :=
  hasLaw_randomMeasureIntegral_jacobiTheta hm measurable_iidExpCoord
    (iIndepFun_iidExpCoord (inv_pos.mpr hm)) (hasLaw_iidExpCoord (inv_pos.mpr hm))

end RandomMeasureLaw

/-! ### 2. Frequency and phase spectra (line 185) -/

section Spectra

/-- Frequency spectrum `C(ω) = F(-i ω)` of the Jacobi theta distribution with parameter `m`,
normalized by `C(0) = 1` and `C(ω) = √(-i ω m) π csch(√(-i ω m) π)` for `ω ≠ 0`. -/
def jacobiThetaFreqSpectrum (m ω : ℝ) : ℂ :=
  if ω = 0 then 1
  else
    Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ) *
      Complex.csch (Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ))

theorem jacobiThetaFreqSpectrum_def (m ω : ℝ) :
    jacobiThetaFreqSpectrum m ω =
      if ω = 0 then 1
      else
        Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ) *
          Complex.csch (Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ)) := rfl

@[simp, grind =]
theorem jacobiThetaFreqSpectrum_zero (m : ℝ) : jacobiThetaFreqSpectrum m 0 = 1 := by
  simp [jacobiThetaFreqSpectrum]

theorem jacobiThetaFreqSpectrum_of_ne_zero (m : ℝ) {ω : ℝ} (hω : ω ≠ 0) :
    jacobiThetaFreqSpectrum m ω =
      Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ) *
        Complex.csch (Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ)) := by
  simp [jacobiThetaFreqSpectrum_def, hω]

/-- Phase spectrum `P(ω) = arctan (Im C(ω) / Re C(ω))` (line 185). -/
def jacobiThetaPhaseSpectrum (m ω : ℝ) : ℝ :=
  Real.arctan ((jacobiThetaFreqSpectrum m ω).im / (jacobiThetaFreqSpectrum m ω).re)

theorem jacobiThetaPhaseSpectrum_def (m ω : ℝ) :
    jacobiThetaPhaseSpectrum m ω =
      Real.arctan ((jacobiThetaFreqSpectrum m ω).im / (jacobiThetaFreqSpectrum m ω).re) := rfl

@[simp, grind =]
theorem jacobiThetaPhaseSpectrum_zero (m : ℝ) : jacobiThetaPhaseSpectrum m 0 = 0 := by
  simp [jacobiThetaPhaseSpectrum]

private lemma star_sqrt_neg_I_mul_eq_sqrt_I_mul {m ω : ℝ} (hm : 0 < m) (hω : ω ≠ 0) :
    star (Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ))) =
      Complex.sqrt (Complex.I * (ω : ℂ) * (m : ℂ)) := by
  let z₁ : ℂ := -Complex.I * (ω : ℂ) * (m : ℂ)
  let z₂ : ℂ := Complex.I * (ω : ℂ) * (m : ℂ)
  have hz₁_re : z₁.re = 0 := by simp [z₁]
  have hz₂_re : z₂.re = 0 := by simp [z₂]
  have hz₁_im : z₁.im = -(ω * m) := by simp [z₁]
  have hz₂_im : z₂.im = ω * m := by simp [z₂]
  have hnorm : ‖z₁‖ = ‖z₂‖ := by simp [z₁, z₂]
  rcases lt_or_gt_of_ne hω with hneg | hpos
  · have him1 : 0 ≤ z₁.im := by rw [hz₁_im]; nlinarith
    have him2 : ¬ 0 ≤ z₂.im := by rw [hz₂_im]; nlinarith
    change star z₁.sqrt = z₂.sqrt
    rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite, hz₁_re, hz₂_re, hnorm]
    simp [him1, him2, sub_eq_add_neg]
  · have him1 : ¬ 0 ≤ z₁.im := by rw [hz₁_im]; nlinarith
    have him2 : 0 ≤ z₂.im := by rw [hz₂_im]; nlinarith
    change star z₁.sqrt = z₂.sqrt
    rw [Complex.sqrt_eq_real_add_ite, Complex.sqrt_eq_real_add_ite, hz₁_re, hz₂_re, hnorm]
    simp [him1, him2, sub_eq_add_neg]

/-- Real squared magnitude of the frequency spectrum for `0 < m` and `ω ≠ 0`. -/
theorem normSq_jacobiThetaFreqSpectrum {m ω : ℝ} (hm : 0 < m) (hω : ω ≠ 0) :
    Complex.normSq (jacobiThetaFreqSpectrum m ω) =
      |ω| * m * π ^ 2 *
        Complex.normSq
          (Complex.csch (Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ))) := by
  rw [jacobiThetaFreqSpectrum_of_ne_zero m hω, Complex.normSq_mul, Complex.normSq_mul]
  let z : ℂ := -Complex.I * (ω : ℂ) * (m : ℂ)
  have hz_re : z.re = 0 := by simp [z]
  have hz_norm : Complex.normSq z.sqrt = |ω| * m := by
    rw [Complex.sqrt_eq_real_add_ite, hz_re]
    set s : ℝ := if 0 ≤ z.im then 1 else -1
    have hs2 : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_coe : (if 0 ≤ z.im then (1 : ℂ) else -1) = (s : ℂ) := by
      dsimp [s]; split_ifs <;> norm_num
    have hns :
        Complex.normSq
            ((√((‖z‖ + 0) / 2) : ℂ) + (s : ℂ) * (√((‖z‖ - 0) / 2) : ℂ) * Complex.I) =
          (√(‖z‖ / 2)) ^ 2 + (s * √(‖z‖ / 2)) ^ 2 := by
      simp [Complex.normSq_apply, sq]
    rw [hs_coe, hns]
    have hsq : (√(‖z‖ / 2)) ^ 2 = ‖z‖ / 2 := Real.sq_sqrt (by positivity)
    calc
      (√(‖z‖ / 2)) ^ 2 + (s * √(‖z‖ / 2)) ^ 2 = (1 + s ^ 2) * (√(‖z‖ / 2)) ^ 2 := by ring
      _ = ‖z‖ := by rw [hs2, hsq]; ring
      _ = |ω| * m := by simp [z, abs_of_pos hm]
  dsimp only [z] at hz_norm
  rw [hz_norm, Complex.normSq_ofReal]
  ring

/-- Symmetric complex product form of the squared frequency spectrum magnitude (line 185) for
`0 < m` and `ω ≠ 0`:
`|C(ω)|^2 = |ω| m π^2 csch(√(-i ω m) π) csch(√(i ω m) π)`. -/
theorem ofReal_normSq_jacobiThetaFreqSpectrum {m ω : ℝ} (hm : 0 < m) (hω : ω ≠ 0) :
    ((Complex.normSq (jacobiThetaFreqSpectrum m ω) : ℝ) : ℂ) =
      ((|ω| : ℝ) : ℂ) * (m : ℂ) * (π : ℂ) ^ 2 *
        Complex.csch (Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ)) *
        Complex.csch (Complex.sqrt (Complex.I * (ω : ℂ) * (m : ℂ)) * (π : ℂ)) := by
  rw [normSq_jacobiThetaFreqSpectrum hm hω]
  push_cast
  set z₁ := Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ))
  set z₂ := Complex.sqrt (Complex.I * (ω : ℂ) * (m : ℂ))
  have hconj : star (Complex.csch (z₁ * (π : ℂ))) = Complex.csch (z₂ * (π : ℂ)) := by
    rw [Complex.csch_def, Complex.csch_def, star_inv₀]
    change ((starRingEnd ℂ) (Complex.sinh (z₁ * (π : ℂ))))⁻¹ = _
    rw [← Complex.sinh_conj, map_mul, Complex.conj_ofReal]
    change (Complex.sinh (star z₁ * (π : ℂ)))⁻¹ = _
    rw [star_sqrt_neg_I_mul_eq_sqrt_I_mul hm hω]
  have hnsq :
      ((Complex.normSq (Complex.csch (z₁ * (π : ℂ))) : ℝ) : ℂ) =
        Complex.csch (z₁ * (π : ℂ)) * Complex.csch (z₂ * (π : ℂ)) := by
    rw [Complex.normSq_eq_conj_mul_self]
    change star (Complex.csch (z₁ * (π : ℂ))) * Complex.csch (z₁ * (π : ℂ)) = _
    rw [hconj, mul_comm]
  rw [hnsq]
  ring

/-- **Characteristic function (`csch.tex:185`)**: for `0 < m` and every `ω : ℝ`, the
characteristic function of `jacobiThetaMeasure m` equals `jacobiThetaFreqSpectrum m ω`, verifying
`C(ω) = F(-i ω) = E[exp (i ω Nf)]`. -/
theorem charFun_jacobiThetaMeasure {m : ℝ} (hm : 0 < m) (ω : ℝ) :
    charFun (jacobiThetaMeasure m) ω = jacobiThetaFreqSpectrum m ω := by
  let _ : IsProbabilityMeasure (jacobiThetaMeasure m) := isProbabilityMeasure_jacobiThetaMeasure hm
  by_cases hω : ω = 0
  · subst hω; simp [charFun_zero]
  rw [jacobiThetaFreqSpectrum_of_ne_zero m hω]
  have hr : 0 < m⁻¹ := inv_pos.mpr hm
  let P := iidExpMeasure m⁻¹
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_iidExpMeasure_of_pos hr
  have hlaw := hasLaw_iidExp_tsum_jacobiTheta hm
  have hW_int : ∀ k, Integrable (iidExpCoord k) P := fun k ↦
    (hasLaw_iidExpCoord hr k).integrable
      ((TauCeti.Probability.integrable_pow_expMeasure hr 1).congr (ae_of_all _ pow_one))
  have h_summ : ∀ᵐ s ∂P, Summable fun k : ℕ ↦ iidExpCoord k s / ((k : ℝ) + 1) ^ 2 := by
    have hs1 : Summable fun k : ℕ ↦
        (∫ s, ‖iidExpCoord k s‖ ∂P) * |(fun x : ℝ ↦ 1 / x ^ 2) ((k : ℝ) + 1)| := by
      have hnorm (k : ℕ) : ∫ s, ‖iidExpCoord k s‖ ∂P = m :=
        integral_norm_expLaw hm (hasLaw_iidExpCoord hr k)
      simp_rw [hnorm]
      exact (Real.hasSum_one_div_nat_add_one_sq.summable.mul_left m).congr fun k ↦ by
        rw [abs_of_pos (by positivity)]
    exact (iIndepFun.integrable_tsum_fixedAtomRandomMeasure (fun k : ℕ ↦ (k : ℝ) + 1)
      measurable_iidExpCoord (iIndepFun_iidExpCoord hr) hW_int
      (fun x : ℝ ↦ 1 / x ^ 2) hs1).1.mono fun _ h ↦ h.congr fun _ ↦ by ring
  let F : ℕ → iidExpSpace → ℂ := fun N s ↦
    Complex.exp (((ω * ∑ k ∈ Finset.range N, iidExpCoord k s / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
      Complex.I)
  have hF_meas (N : ℕ) : AEStronglyMeasurable (F N) P :=
    (Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
        (measurable_iidExpCoord k).div_const _))).mul_const _)).aestronglyMeasurable
  have htend_int :
      Tendsto (fun N ↦ ∫ s, F N s ∂P) atTop (𝓝 (charFun (jacobiThetaMeasure m) ω)) := by
    rw [charFun_apply_real, ← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) hF_meas
      (integrable_const 1) (fun N ↦ ae_of_all _ fun s ↦ by rw [Complex.norm_exp_ofReal_mul_I]) ?_
    filter_upwards [h_summ] with s hs
    have harg : Tendsto (fun N ↦
        ((ω * ∑ k ∈ Finset.range N, iidExpCoord k s / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) * Complex.I)
        atTop (𝓝 ((ω : ℂ) * ((∑' k : ℕ, iidExpCoord k s / ((k : ℝ) + 1) ^ 2 : ℝ) : ℂ) *
          Complex.I)) := by
      have h1 : Tendsto (fun N ↦ ω * ∑ k ∈ Finset.range N, iidExpCoord k s / ((k : ℝ) + 1) ^ 2)
          atTop (𝓝 (ω * ∑' k : ℕ, iidExpCoord k s / ((k : ℝ) + 1) ^ 2)) :=
        tendsto_const_nhds.mul hs.hasSum.tendsto_sum_nat
      have h2 := (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).mul_const Complex.I
      simpa only [Function.comp_def, Complex.ofReal_mul] using h2
    exact Complex.continuous_exp.continuousAt.tendsto.comp harg
  let z : ℂ := Complex.sqrt (-Complex.I * (ω : ℂ) * (m : ℂ))
  have hF_eq (N : ℕ) :
      ∫ s, F N s ∂P = ∏ k ∈ Finset.range N, (1 + z ^ 2 / ((k : ℂ) + 1) ^ 2)⁻¹ := by
    let g : ℕ → iidExpSpace → ℂ := fun k s ↦
      Complex.exp (((ω / ((k : ℝ) + 1) ^ 2 * iidExpCoord k s : ℝ) : ℂ) * Complex.I)
    have hg_fn (s : iidExpSpace) : F N s = ∏ k ∈ Finset.range N, g k s := by
      simp only [F, g, ← Complex.exp_sum, Finset.mul_sum]
      congr 1
      rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
    have hg_meas (k : ℕ) : Measurable (g k) :=
      Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul (measurable_iidExpCoord k))).mul_const _)
    have hind_g : iIndepFun g P := (iIndepFun_iidExpCoord hr).comp
      (fun k x ↦ Complex.exp (((ω / ((k : ℝ) + 1) ^ 2 * x : ℝ) : ℂ) * Complex.I))
      (fun k ↦ Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul measurable_id)).mul_const _))
    have hprod_eq : (fun s ↦ ∏ k ∈ Finset.range N, g k s) =
        fun s ↦ ∏ k : Finset.range N, g k.1 s :=
      funext fun s ↦ (Finset.prod_coe_sort (Finset.range N) fun k ↦ g k s).symm
    simp_rw [hg_fn]
    rw [hprod_eq, (hind_g.precomp Subtype.val_injective).integral_fun_prod_eq_prod_integral
        fun k ↦ (hg_meas k.1).aestronglyMeasurable,
      Finset.prod_coe_sort (Finset.range N) fun k ↦ ∫ s, g k s ∂P]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    have hmap_k : ∫ s, g k s ∂P = charFun (expMeasure m⁻¹) (ω / ((k : ℝ) + 1) ^ 2) := by
      rw [charFun_apply_real, ← (hasLaw_iidExpCoord hr k).map_eq,
        integral_map (measurable_iidExpCoord k).aemeasurable (by fun_prop)]
      congr 1; ext x; dsimp [g]; push_cast; ring
    rw [hmap_k, TauCeti.Probability.charFun_expMeasure hr, Complex.sq_sqrt]
    have hm_c : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    have hk_c : ((k : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_add_one_ne_zero k)
    push_cast; field_simp [hm_c, hk_c]; ring
  have hz_re : z.re ≠ 0 := fun h0 ↦ by
    have h2 : (z ^ 2).im = -(ω * m) := by rw [Complex.sq_sqrt]; simp
    rw [sq, Complex.mul_im, h0, zero_mul, mul_zero, add_zero] at h2
    exact mul_ne_zero hω hm.ne' (by linarith)
  have hsinh_ne : Complex.sinh ((π : ℂ) * z) ≠ 0 := by
    intro h0
    rw [← Complex.re_add_im ((π : ℂ) * z), Complex.sinh_eq_zero_iff_re_im] at h0
    exact hz_re (by simpa [Real.pi_ne_zero] using h0.1)
  have hres := tendsto_nhds_unique htend_int
    ((Complex.hasProd_inv_one_add_sq_div_nat_add_one_sq hsinh_ne).tendsto_prod_nat.congr
      fun N ↦ (hF_eq N).symm)
  rw [hres, mul_comm (π : ℂ) z]

end Spectra

end ProbabilityTheory

end Papers.arxiv_2111_05336

end
