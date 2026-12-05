module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bassel Al Homssi, Akram Al-Hourani,
   Sathyanarayanan Chandrasekharan, Karina Mabell Gomez, Sithamparanathan Kandeepan, "On the
   Bound of Energy Consumption in Cellular IoT Networks", arXiv:2106.06008 (v1),
   https://arxiv.org/abs/2106.06008, DOI: https://doi.org/10.1109/TGCN.2019.2960061. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2106_06008.ContactDistancePPP_MHC
public import Papers.arxiv_2106_06008.EnergyModel
public import TauCeti.Probability.Distributions.Exponential.Basic

import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Gamma.Basic

/-!
# Cellular Expected Energy Factorization, Rayleigh Fading Erratum, and Network Witness

Formalizes Sections 5.2-5.3 of `arXiv:2106.06008v1` (`Energy_Bounds.tex`):
- Random-variable energies `minEnergyRV`, `restrictedEnergyRV` (`restrictedEnergyRV_eq_mul`,
  `measurable_minEnergyRV`);
- Eq. `(21)` (``, lines 303-305): `map_prod_triple_eq_of_indepFun`,
  `unrestricted_expected_energy_eq_prod`, `unrestricted_expected_energy_eq_iterated_density`;
- Eq. `(25)` (``, lines 339-341; ``, line 314):
  `restricted_expected_energy_factorization`,
  `restricted_expected_energy_factorization_of_indepFun`,
  `restricted_expected_energy_factorization_of_iIndepFun`,
  `integral_minEnergyRV_le_integral_restrictedEnergyRV`, `restricted_expected_energy_ppp`;
- Erratum (`Energy_Bounds.tex:297`, `304`, `340`): under `h ~ exp(1)`, `∫_0^∞ x⁻¹ exp(-x) dx = +∞`,
  so `x ↦ x⁻¹`, `restrictedEnergyRV`, and `minEnergyRV` are not integrable
  (`not_integrableOn_inv_mul_exp_neg_Ioi`, `not_integrable_inv_expMeasure_one`,
  `lintegral_inv_expMeasure_one`, `not_integrable_restrictedEnergyRV_of_expMeasure_one`,
  `not_integrable_minEnergyRV_of_expMeasure_one`);
- Gamma(2, 2) witness (`E[1/h] = 2`): `gammaTwoFadingMeasure`,
  `isProbabilityMeasure_gammaTwoFadingMeasure`, `integral_gammaTwoFadingPDF_eq_one`,
  `integrable_inv_gammaTwoFadingMeasure`, `integral_inv_gammaTwoFadingMeasure`,
  `pppContactMeasure`, `isProbabilityMeasure_pppContactMeasure`, `cellularProductLaw`,
  `isProbabilityMeasure_cellularProductLaw`, `cellularProductLaw_restricted_expected_energy`,
  `cellular_energy_joint_witness`.
-/

namespace Papers.arxiv_2106_06008

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### Random-variable energy functions and measurability -/

/-- Link-level minimum energy consumption as a function of contact distance `r`, fading gain `h`,
and interference power `P_I`. -/
def minEnergyRV (N_m B L_o P_N η P_o α r h P_I : ℝ) : ℝ :=
  minEnergy N_m B (pathLossFactor L_o h r α) P_I P_N η P_o

/-- Definitional unfolding of `minEnergyRV`. -/
theorem minEnergyRV_def (N_m B L_o P_N η P_o α r h P_I : ℝ) :
    minEnergyRV N_m B L_o P_N η P_o α r h P_I =
      minEnergy N_m B (pathLossFactor L_o h r α) P_I P_N η P_o := by rfl

/-- `minEnergyRV` is nonnegative for nonnegative parameters, contact distance, and fading gain. -/
theorem minEnergyRV_nonneg {N_m B L_o P_N η P_o α r h P_I : ℝ} (hNm : 0 ≤ N_m) (hB : 0 < B)
    (hLo : 0 ≤ L_o) (hh : 0 ≤ h) (hr : 0 ≤ r) (hPIN : 0 ≤ P_I + P_N) (hη : 0 ≤ η) :
    0 ≤ minEnergyRV N_m B L_o P_N η P_o α r h P_I := by
  rw [minEnergyRV_def, minEnergy_def, coeffA1_def, pathLossFactor_def]
  have hrpow : 0 ≤ r ^ (-α) := Real.rpow_nonneg hr (-α)
  have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
  positivity

/-- `minEnergyRV` is strictly positive for positive system parameters, `h > 0`, and `r > 0`. -/
theorem minEnergyRV_pos {N_m B L_o P_N η P_o α r h P_I : ℝ} (hNm : 0 < N_m) (hB : 0 < B)
    (hLo : 0 < L_o) (hh : 0 < h) (hr : 0 < r) (hPIN : 0 < P_I + P_N) (hη : 0 < η) :
    0 < minEnergyRV N_m B L_o P_N η P_o α r h P_I := by
  rw [minEnergyRV_def]
  exact minEnergy_pos hNm hB (pathLossFactor_pos hLo hh hr) hPIN hη

/-- Restricted-QoS energy consumption as a function of contact distance `r`, fading gain `h`, and
interference power `P_I`. -/
def restrictedEnergyRV (L_o P_N η P_o γ_o T_m α r h P_I : ℝ) : ℝ :=
  restrictedEnergy (pathLossFactor L_o h r α) P_I P_N η P_o γ_o T_m

/-- Definitional unfolding of `restrictedEnergyRV`. -/
theorem restrictedEnergyRV_def (L_o P_N η P_o γ_o T_m α r h P_I : ℝ) :
    restrictedEnergyRV L_o P_N η P_o γ_o T_m α r h P_I =
      restrictedEnergy (pathLossFactor L_o h r α) P_I P_N η P_o γ_o T_m := by rfl

/-- Separates `restrictedEnergyRV` into the product of `r ^ α`, `h⁻¹`, and `P_I + P_N` whenever
`0 ≤ r`. -/
theorem restrictedEnergyRV_eq_mul (L_o P_N η P_o γ_o T_m α : ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h P_I : ℝ) :
    restrictedEnergyRV L_o P_N η P_o γ_o T_m α r h P_I =
      (η / L_o * γ_o * (r ^ α * (h⁻¹ * (P_I + P_N))) + P_o) * T_m := by
  rw [restrictedEnergyRV_def, restrictedEnergy_def, pathLossFactor_def,
    Real.rpow_neg hr, div_eq_mul_inv, mul_inv, mul_inv, inv_inv]
  ring

private lemma neg_exp_neg_one_le_mul_exp (w : ℝ) : -Real.exp (-1) ≤ w * Real.exp w := by
  have h : -w ≤ Real.exp (-w - 1) := by linarith [Real.add_one_le_exp (-w - 1)]
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos w).le
  rw [← Real.exp_add, show (-w - 1) + w = -1 by ring] at hmul; linarith

private lemma measurable_lambertW : Measurable Real.lambertW := by
  classical
  let s : Set ℝ := Set.Ici (-Real.exp (-1))
  let c : ℝ := Classical.choice (inferInstance : Nonempty ℝ)
  have hpiece : Real.lambertW = Set.piecewise s Real.lambertW (fun _ ↦ c) := by
    ext x; by_cases hx : x ∈ s
    · simp [Set.piecewise_eq_of_mem, hx]
    · simp only [Set.piecewise_eq_of_notMem _ _ _ hx, Real.lambertW_def]
      refine Function.invFunOn_neg fun ⟨w, _, hw⟩ ↦
        hx (Set.mem_Ici.mpr (hw ▸ neg_exp_neg_one_le_mul_exp w))
  rw [hpiece]; intro u hu
  let φ := Set.piecewise s Real.lambertW (fun _ ↦ c)
  have hcont : Continuous (s.domRestrict Real.lambertW) :=
    continuousOn_iff_continuous_domRestrict.mp Real.continuousOn_lambertW
  have himg : s ∩ φ ⁻¹' u = Subtype.val '' ((s.domRestrict Real.lambertW) ⁻¹' u) := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image, Subtype.exists,
      Set.domRestrict_apply, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨hx, hux⟩ ↦ ⟨hx, by simpa [φ, Set.piecewise_eq_of_mem _ _ _ hx] using hux⟩,
      fun ⟨hx, hux⟩ ↦ ⟨hx, by simpa [φ, Set.piecewise_eq_of_mem _ _ _ hx] using hux⟩⟩
  have hs_meas : MeasurableSet (s ∩ φ ⁻¹' u) :=
    himg ▸ (MeasurableEmbedding.subtype_coe measurableSet_Ici).measurableSet_image.mpr
      (hcont.measurable hu)
  have hc_meas : MeasurableSet (sᶜ ∩ φ ⁻¹' u) := by
    by_cases hcu : c ∈ u
    · rw [show sᶜ ∩ φ ⁻¹' u = sᶜ by ext x; by_cases hx : x ∈ s <;> simp [φ, hx, hcu]]
      exact measurableSet_Ici.compl
    · rw [show sᶜ ∩ φ ⁻¹' u = ∅ by ext x; by_cases hx : x ∈ s <;> simp [φ, hx, hcu]]
      exact MeasurableSet.empty
  rw [show φ ⁻¹' u = (s ∩ φ ⁻¹' u) ∪ (sᶜ ∩ φ ⁻¹' u) by ext x; by_cases hx : x ∈ s <;> simp [hx]]
  exact hs_meas.union hc_meas

/-- Joint measurability of `minEnergyRV` in `(r, h, P_I)`. -/
theorem measurable_minEnergyRV (N_m B L_o P_N η P_o α : ℝ) :
    Measurable fun x : ℝ × ℝ × ℝ ↦ minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2 := by
  have hfun : (fun x : ℝ × ℝ × ℝ ↦ minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) =
      fun x : ℝ × ℝ × ℝ ↦
        (η * N_m / (B * (L_o * x.2.1 * x.1 ^ (-α))) * (x.2.2 + P_N)) * Real.log 2 *
          Real.exp (1 + Real.lambertW ((N_m * P_o / B /
            (η * N_m / (B * (L_o * x.2.1 * x.1 ^ (-α))) * (x.2.2 + P_N)) - 1) /
              Real.exp 1)) := by
    ext x; rw [minEnergyRV_def, minEnergy_def, optExponent_def, coeffA1_def, coeffA2_def,
      pathLossFactor_def]
  rw [hfun]
  have hmL : Measurable fun x : ℝ × ℝ × ℝ ↦ L_o * x.2.1 * x.1 ^ (-α) :=
    ((measurable_const.mul (measurable_fst.comp measurable_snd)).mul
      (measurable_fst.pow_const (-α)))
  have hmA1 : Measurable fun x : ℝ × ℝ × ℝ ↦
      η * N_m / (B * (L_o * x.2.1 * x.1 ^ (-α))) * (x.2.2 + P_N) :=
    (measurable_const.div (measurable_const.mul hmL)).mul
      ((measurable_snd.comp measurable_snd).add measurable_const)
  have hmW : Measurable fun x : ℝ × ℝ × ℝ ↦
      Real.lambertW ((N_m * P_o / B /
        (η * N_m / (B * (L_o * x.2.1 * x.1 ^ (-α))) * (x.2.2 + P_N)) - 1) / Real.exp 1) :=
    measurable_lambertW.comp
      (((measurable_const.div hmA1).sub measurable_const).div measurable_const)
  exact (hmA1.mul measurable_const).mul ((measurable_const.add hmW).exp)

/-! ### Unrestricted expected energy (Eq. 21) -/

/-- Product-law identification for `(r, (h, P_I))` from independence of `r` with `(h, P_I)` and
of `h` with `P_I`. -/
theorem map_prod_triple_eq_of_indepFun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {r h P_I : Ω → ℝ}
    (hr : AEMeasurable r P) (hh : AEMeasurable h P) (hPI : AEMeasurable P_I P)
    (h_r_hPI : IndepFun r (fun ω ↦ (h ω, P_I ω)) P) (h_h_PI : IndepFun h P_I P) :
    P.map (fun ω ↦ (r ω, (h ω, P_I ω))) = (P.map r).prod ((P.map h).prod (P.map P_I)) := by
  rw [h_r_hPI.map_prod_eq_prod_map_map hr (hh.prodMk hPI),
    h_h_PI.map_prod_eq_prod_map_map hh hPI]

/-- Product-measure formula for unrestricted expected energy consumption. -/
theorem unrestricted_expected_energy_eq_prod {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (N_m B L_o P_N η P_o α : ℝ) {r h P_I : Ω → ℝ}
    (hr : AEMeasurable r P) (hh : AEMeasurable h P) (hPI : AEMeasurable P_I P)
    (hmap : P.map (fun ω ↦ (r ω, (h ω, P_I ω))) =
      (P.map r).prod ((P.map h).prod (P.map P_I))) :
    ∫ ω, minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω) ∂P =
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂((P.map r).prod ((P.map h).prod (P.map P_I))) := by
  rw [← hmap, integral_map (hr.prodMk (hh.prodMk hPI))
    (measurable_minEnergyRV N_m B L_o P_N η P_o α).aestronglyMeasurable]

private lemma isProbabilityMeasure_map_of_aeMeas {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α}
    (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf .univ, Set.preimage_univ, measure_univ]⟩

/-- Three-fold iterated density integral for unrestricted expected energy when `r`, `h`, and `P_I`
have nonnegative densities `f_r`, `f_h`, `f_I` on `(0, ∞)`. -/
theorem unrestricted_expected_energy_eq_iterated_density {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (N_m B L_o P_N η P_o α : ℝ)
    {r h P_I : Ω → ℝ} {f_r f_h f_I : ℝ → ℝ}
    (hr : AEMeasurable r P) (hh : AEMeasurable h P) (hPI : AEMeasurable P_I P)
    (hmap : P.map (fun ω ↦ (r ω, (h ω, P_I ω))) =
      (P.map r).prod ((P.map h).prod (P.map P_I)))
    (hfr_m : AEMeasurable f_r (volume.restrict (Ioi 0)))
    (hfh_m : AEMeasurable f_h (volume.restrict (Ioi 0)))
    (hfI_m : AEMeasurable f_I (volume.restrict (Ioi 0)))
    (hfr_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f_r)
    (hfh_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f_h)
    (hfI_nn : 0 ≤ᵐ[volume.restrict (Ioi 0)] f_I)
    (hlaw_r : P.map r = (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f_r x)))
    (hlaw_h : P.map h = (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f_h x)))
    (hlaw_I : P.map P_I = (volume.restrict (Ioi 0)).withDensity (fun x ↦ ENNReal.ofReal (f_I x)))
    (hint : Integrable (fun ω ↦ minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω)) P) :
    ∫ ω, minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω) ∂P =
      ∫ r in Ioi 0, ∫ h in Ioi 0, ∫ pI in Ioi 0,
        f_r r * f_h h * f_I pI * minEnergyRV N_m B L_o P_N η P_o α r h pI := by
  have : IsProbabilityMeasure (P.map r) := isProbabilityMeasure_map_of_aeMeas hr
  have : IsProbabilityMeasure (P.map h) := isProbabilityMeasure_map_of_aeMeas hh
  have : IsProbabilityMeasure (P.map P_I) := isProbabilityMeasure_map_of_aeMeas hPI
  have hint_prod : Integrable
      (fun x : ℝ × ℝ × ℝ ↦ minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2)
      ((P.map r).prod ((P.map h).prod (P.map P_I))) := by
    rw [← hmap]
    exact (integrable_map_measure
      (measurable_minEnergyRV N_m B L_o P_N η P_o α).aestronglyMeasurable
      (hr.prodMk (hh.prodMk hPI))).mpr hint
  rw [unrestricted_expected_energy_eq_prod N_m B L_o P_N η P_o α hr hh hPI hmap,
    MeasureTheory.integral_prod _ hint_prod]
  have hstep1 : (∫ x, ∫ y : ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x y.1 y.2
      ∂((P.map h).prod (P.map P_I)) ∂(P.map r)) =
      ∫ x, ∫ y, ∫ z, minEnergyRV N_m B L_o P_N η P_o α x y z ∂(P.map P_I)
        ∂(P.map h) ∂(P.map r) := by
    refine integral_congr_ae ?_
    filter_upwards [hint_prod.prod_right_ae] with x hx
    exact MeasureTheory.integral_prod _ hx
  rw [hstep1, hlaw_r, hlaw_h, hlaw_I, TauCeti.Probability.integral_withDensity_ofReal hfr_m hfr_nn]
  simp only [smul_eq_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [TauCeti.Probability.integral_withDensity_ofReal hfh_m hfh_nn]
  simp only [smul_eq_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun h _ ↦ ?_
  rw [TauCeti.Probability.integral_withDensity_ofReal hfI_m hfI_nn]
  simp only [smul_eq_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun pI _ ↦ by ring

/-! ### Restricted QoS expected energy factorization -/

/-- Expected energy factorization under restricted QoS: establishes both integrability of
`restrictedEnergyRV` and exact factorization into moments of `r ^ α`, `h⁻¹`, and `P_I`. -/
theorem restricted_expected_energy_factorization {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (L_o P_N η P_o γ_o T_m α : ℝ)
    {r h P_I : Ω → ℝ} (hr_nn : ∀ᵐ ω ∂P, 0 ≤ r ω)
    (h_ind₁ : IndepFun (fun ω ↦ r ω ^ α) (fun ω ↦ (h ω)⁻¹ * (P_I ω + P_N)) P)
    (h_ind₂ : IndepFun (fun ω ↦ (h ω)⁻¹) (fun ω ↦ P_I ω + P_N) P)
    (hint_r : Integrable (fun ω ↦ r ω ^ α) P) (hint_h : Integrable (fun ω ↦ (h ω)⁻¹) P)
    (hint_PI : Integrable P_I P) :
    Integrable (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P ∧
      ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P =
        (η * (∫ ω, r ω ^ α ∂P) / L_o * (∫ ω, (h ω)⁻¹ ∂P) *
          ((∫ ω, P_I ω ∂P) + P_N) * γ_o + P_o) * T_m := by
  have hint_PIN : Integrable (fun ω ↦ P_I ω + P_N) P := hint_PI.add (integrable_const P_N)
  have hint_hPIN : Integrable (fun ω ↦ (h ω)⁻¹ * (P_I ω + P_N)) P :=
    h_ind₂.integrable_mul hint_h hint_PIN
  have hint_prod : Integrable (fun ω ↦ r ω ^ α * ((h ω)⁻¹ * (P_I ω + P_N))) P :=
    h_ind₁.integrable_mul hint_r hint_hPIN
  have hint_lin : Integrable
      (fun ω ↦ (η / L_o * γ_o * (r ω ^ α * ((h ω)⁻¹ * (P_I ω + P_N))) + P_o) * T_m) P :=
    ((hint_prod.const_mul (η / L_o * γ_o)).add (integrable_const P_o)).mul_const T_m
  have hae : (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) =ᵐ[P]
      fun ω ↦ (η / L_o * γ_o * (r ω ^ α * ((h ω)⁻¹ * (P_I ω + P_N))) + P_o) * T_m :=
    hr_nn.mono fun ω hrω ↦ restrictedEnergyRV_eq_mul L_o P_N η P_o γ_o T_m α hrω (h ω) (P_I ω)
  refine ⟨hint_lin.congr hae.symm, ?_⟩
  calc ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P
      = ∫ ω, (η / L_o * γ_o * (r ω ^ α * ((h ω)⁻¹ * (P_I ω + P_N))) + P_o) * T_m ∂P :=
        integral_congr_ae hae
    _ = (η / L_o * γ_o * (∫ ω, r ω ^ α * ((h ω)⁻¹ * (P_I ω + P_N)) ∂P) + P_o) * T_m := by
        rw [integral_mul_const, integral_add (hint_prod.const_mul _) (integrable_const P_o),
          integral_const_mul, integral_const]; simp
    _ = (η / L_o * γ_o * ((∫ ω, r ω ^ α ∂P) * ∫ ω, (h ω)⁻¹ * (P_I ω + P_N) ∂P) + P_o) * T_m := by
        rw [h_ind₁.integral_fun_mul_eq_mul_integral hint_r.1 hint_hPIN.1]
    _ = (η / L_o * γ_o *
          ((∫ ω, r ω ^ α ∂P) * ((∫ ω, (h ω)⁻¹ ∂P) * ∫ ω, P_I ω + P_N ∂P)) + P_o) * T_m := by
        rw [h_ind₂.integral_fun_mul_eq_mul_integral hint_h.1 hint_PIN.1]
    _ = (η * (∫ ω, r ω ^ α ∂P) / L_o * (∫ ω, (h ω)⁻¹ ∂P) *
          ((∫ ω, P_I ω ∂P) + P_N) * γ_o + P_o) * T_m := by
        rw [integral_add hint_PI (integrable_const P_N), integral_const]
        simp only [probReal_univ, smul_eq_mul, one_mul]; ring

/-- Companion to `restricted_expected_energy_factorization` deriving the transformed independence
conditions from `IndepFun r (fun ω ↦ (h ω, P_I ω)) P` and `IndepFun h P_I P`. -/
theorem restricted_expected_energy_factorization_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (L_o P_N η P_o γ_o T_m α : ℝ)
    {r h P_I : Ω → ℝ} (hr_m : AEMeasurable r P) (hh_m : AEMeasurable h P)
    (hPI_m : AEMeasurable P_I P) (hr_nn : ∀ᵐ ω ∂P, 0 ≤ r ω)
    (h_r_hPI : IndepFun r (fun ω ↦ (h ω, P_I ω)) P) (h_h_PI : IndepFun h P_I P)
    (hint_r : Integrable (fun ω ↦ r ω ^ α) P) (hint_h : Integrable (fun ω ↦ (h ω)⁻¹) P)
    (hint_PI : Integrable P_I P) :
    Integrable (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P ∧
      ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P =
        (η * (∫ ω, r ω ^ α ∂P) / L_o * (∫ ω, (h ω)⁻¹ ∂P) *
          ((∫ ω, P_I ω ∂P) + P_N) * γ_o + P_o) * T_m :=
  restricted_expected_energy_factorization L_o P_N η P_o γ_o T_m α hr_nn
    (h_r_hPI.comp₀ hr_m (hh_m.prodMk hPI_m) (measurable_id.pow_const α).aemeasurable
      (measurable_fst.inv.mul (measurable_snd.add measurable_const)).aemeasurable)
    (h_h_PI.comp₀ hh_m hPI_m measurable_inv.aemeasurable
      (measurable_id.add measurable_const).aemeasurable)
    hint_r hint_h hint_PI

/-- Companion to `restricted_expected_energy_factorization` deriving independence from mutual
independence `iIndepFun` on `Fin 3`. -/
theorem restricted_expected_energy_factorization_of_iIndepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (L_o P_N η P_o γ_o T_m α : ℝ)
    {X : Fin 3 → Ω → ℝ} (hX_m : ∀ i, AEMeasurable (X i) P) (hX_indep : iIndepFun X P)
    (h0_nn : ∀ᵐ ω ∂P, 0 ≤ X 0 ω)
    (hint_0 : Integrable (fun ω ↦ X 0 ω ^ α) P) (hint_1 : Integrable (fun ω ↦ (X 1 ω)⁻¹) P)
    (hint_2 : Integrable (X 2) P) :
    Integrable (fun ω ↦
      restrictedEnergyRV L_o P_N η P_o γ_o T_m α (X 0 ω) (X 1 ω) (X 2 ω)) P ∧
      ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (X 0 ω) (X 1 ω) (X 2 ω) ∂P =
        (η * (∫ ω, X 0 ω ^ α ∂P) / L_o * (∫ ω, (X 1 ω)⁻¹ ∂P) *
          ((∫ ω, X 2 ω ∂P) + P_N) * γ_o + P_o) * T_m := by
  have : IsProbabilityMeasure P := hX_indep.isProbabilityMeasure
  exact restricted_expected_energy_factorization_of_indepFun L_o P_N η P_o γ_o T_m α
    (hX_m 0) (hX_m 1) (hX_m 2) h0_nn
    ((hX_indep.indepFun_prodMk₀ hX_m 1 2 0 (by decide) (by decide)).symm)
    (hX_indep.indepFun (by decide : (1 : Fin 3) ≠ 2)) hint_0 hint_1 hint_2

/-- Expected unrestricted minimum energy is dominated by expected restricted-QoS energy whenever
`restrictedEnergyRV` is integrable and `shannonTimeOnAir N_m B γ_o ≤ T_m`. -/
theorem integral_minEnergyRV_le_integral_restrictedEnergyRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (N_m B L_o P_N η P_o γ_o T_m α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N)
    (hη : 0 < η) (hPo : 0 < P_o) (hγo : 0 < γ_o)
    (hTm : shannonTimeOnAir N_m B γ_o ≤ T_m)
    {r h P_I : Ω → ℝ} (hr_m : AEMeasurable r P) (hh_m : AEMeasurable h P)
    (hPI_m : AEMeasurable P_I P)
    (hr_pos : ∀ᵐ ω ∂P, 0 < r ω) (hh_pos : ∀ᵐ ω ∂P, 0 < h ω) (hPI_nn : ∀ᵐ ω ∂P, 0 ≤ P_I ω)
    (hint_rest : Integrable
      (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P) :
    Integrable (fun ω ↦ minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω)) P ∧
      ∫ ω, minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω) ∂P ≤
        ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P := by
  have hle : (fun ω ↦ minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω)) ≤ᵐ[P]
      fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) := by
    filter_upwards [hr_pos, hh_pos, hPI_nn] with ω hrω hhω hPIω
    rw [minEnergyRV_def, restrictedEnergyRV_def]
    exact minEnergy_le_restrictedEnergy hNm hB (pathLossFactor_pos hLo hhω hrω)
      (by linarith) hη hPo hγo hTm
  have haesm : AEStronglyMeasurable
      (fun ω ↦ minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω)) P :=
    (measurable_minEnergyRV N_m B L_o P_N η P_o α).comp_aemeasurable
      (hr_m.prodMk (hh_m.prodMk hPI_m)) |>.aestronglyMeasurable
  have hnorm : ∀ᵐ ω ∂P, ‖minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω)‖ ≤
      restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) := by
    filter_upwards [hr_pos, hh_pos, hPI_nn, hle] with ω hrω hhω hPIω hωle
    rw [Real.norm_of_nonneg (minEnergyRV_nonneg hNm.le hB hLo.le hhω.le hrω.le
      (by linarith) hη.le)]
    exact hωle
  have hint_min := hint_rest.mono' haesm hnorm
  exact ⟨hint_min, integral_mono_ae hint_min hint_rest hle⟩

private lemma ae_pos_of_map_eq_withDensity_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ENNReal} (hX : AEMeasurable X P)
    (hlaw : P.map X = (volume.restrict (Ioi (0 : ℝ))).withDensity f) :
    ∀ᵐ ω ∂P, 0 < X ω := by
  have hnull : P.map X (Ioi (0 : ℝ))ᶜ = 0 := by
    rw [hlaw, withDensity_apply _ measurableSet_Ioi.compl,
      Measure.restrict_restrict measurableSet_Ioi.compl, Set.compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hXnull : P (X ⁻¹' (Ioi (0 : ℝ))ᶜ) = 0 := by
    rwa [← Measure.map_apply_of_aemeasurable hX measurableSet_Ioi.compl]
  rw [ae_iff]; simpa [Set.preimage, mem_Ioi] using hXnull

private lemma aemeasurable_pppContactPDF (lam : ℝ) :
    AEMeasurable (pppContactPDF lam) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aemeasurable ?_ measurableSet_Ioi
  refine ContinuousOn.congr (by fun_prop : ContinuousOn
      (fun x : ℝ ↦ 2 * lam * Real.pi * x * Real.exp (-lam * Real.pi * x ^ 2)) _)
    fun x hx ↦ by rw [pppContactPDF_def, ite_eq_left (mem_Ioi.mp hx).le]

private lemma ae_nonneg_pppContactPDF {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] pppContactPDF lam := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [pppContactPDF_def, ite_eq_left (mem_Ioi.mp hx).le]
  positivity [Real.pi_pos, hlam, mem_Ioi.mp hx]

/-- Specialization of restricted-QoS expected energy factorization to a planar PPP contact distance
distribution with intensity `0 < lam` and path-loss exponent `-2 < α`. -/
theorem restricted_expected_energy_ppp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L_o P_N η P_o γ_o T_m lam α : ℝ)
    (hlam : 0 < lam) (hα : -2 < α) {r h P_I : Ω → ℝ}
    (hr_m : AEMeasurable r P) (hh_m : AEMeasurable h P) (hPI_m : AEMeasurable P_I P)
    (hlaw_r : P.map r = (volume.restrict (Ioi 0)).withDensity
      (fun x ↦ ENNReal.ofReal (pppContactPDF lam x)))
    (h_r_hPI : IndepFun r (fun ω ↦ (h ω, P_I ω)) P) (h_h_PI : IndepFun h P_I P)
    (hint_h : Integrable (fun ω ↦ (h ω)⁻¹) P) (hint_PI : Integrable P_I P) :
    Integrable (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P ∧
      ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P =
        (η * (Real.Gamma ((α + 2) / 2) / (Real.pi * lam) ^ (α / 2)) / L_o *
          (∫ ω, (h ω)⁻¹ ∂P) * ((∫ ω, P_I ω ∂P) + P_N) * γ_o + P_o) * T_m := by
  have hf_m := aemeasurable_pppContactPDF lam
  have hf_nn := ae_nonneg_pppContactPDF hlam
  have hg_m : Measurable (fun x : ℝ ↦ x ^ α) := measurable_id.pow_const α
  have hint_r : Integrable (fun ω ↦ r ω ^ α) P := by
    refine (integrable_map_measure hg_m.aestronglyMeasurable hr_m).mp ?_
    rw [hlaw_r, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_m hf_nn]
    exact (integrableOn_rpow_mul_pppContactPDF hlam hα).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have hmom : ∫ ω, r ω ^ α ∂P = Real.Gamma ((α + 2) / 2) / (Real.pi * lam) ^ (α / 2) := by
    rw [← integral_map hr_m hg_m.aestronglyMeasurable, hlaw_r,
      TauCeti.Probability.integral_withDensity_ofReal hf_m hf_nn,
      ← integral_rpow_mul_pppContactPDF hlam hα]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [smul_eq_mul, mul_comm]
  have hr_pos := ae_pos_of_map_eq_withDensity_Ioi hr_m hlaw_r
  have hfac := restricted_expected_energy_factorization_of_indepFun L_o P_N η P_o γ_o T_m α
    hr_m hh_m hPI_m (hr_pos.mono fun _ hx ↦ hx.le) h_r_hPI h_h_PI hint_r hint_h hint_PI
  rwa [hmom] at hfac

/-! ### Rayleigh power fading erratum (`h ~ Exp(1)`) -/

/-- Erratum analytic obstruction: `x ↦ x⁻¹ * exp (-x)` is not integrable on `(0, ∞)` due to the
non-integrable `1/x` singularity near `0`. -/
theorem not_integrableOn_inv_mul_exp_neg_Ioi :
    ¬ IntegrableOn (fun x : ℝ ↦ x⁻¹ * Real.exp (-x)) (Ioi 0) := by
  intro hint
  have hlow : IntegrableOn (fun x : ℝ ↦ Real.exp (-1) * x⁻¹) (Ioc 0 1) := by
    refine (hint.mono_set Ioc_subset_Ioi_self).mono'
      (measurable_const.mul measurable_inv).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 < x := hx.1; have hx1 : x ≤ 1 := hx.2
    rw [Real.norm_of_nonneg (by positivity)]
    calc Real.exp (-1) * x⁻¹ ≤ Real.exp (-x) * x⁻¹ :=
          mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (inv_nonneg.mpr hx0.le)
      _ = x⁻¹ * Real.exp (-x) := mul_comm _ _
  have hinv_ioc : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc 0 1) :=
    (hlow.const_mul (Real.exp 1)).congr (ae_of_all _ fun x ↦ by
      dsimp only; rw [← mul_assoc, ← Real.exp_add]; simp)
  have hinv_int : IntervalIntegrable (fun x : ℝ ↦ x⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr hinv_ioc
  rw [intervalIntegrable_inv_iff] at hinv_int
  rcases hinv_int with h01 | h0mem
  · norm_num at h01
  · exact h0mem Set.left_mem_uIcc

private lemma expMeasure_one_eq_withDensity :
    ProbabilityTheory.expMeasure (1 : ℝ) =
      (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (Real.exp (-x))) := by
  rw [TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ProbabilityTheory.exponentialPDF_of_nonneg (mem_Ioi.mp hx).le]; simp

/-- Erratum disproof: under Rayleigh power fading `expMeasure 1`, `x ↦ x⁻¹` is not integrable. -/
theorem not_integrable_inv_expMeasure_one :
    ¬ Integrable (fun x : ℝ ↦ x⁻¹) (ProbabilityTheory.expMeasure 1) := by
  intro hint
  have hm : AEMeasurable (fun x : ℝ ↦ Real.exp (-x)) (volume.restrict (Ioi 0)) := by fun_prop
  rw [expMeasure_one_eq_withDensity, TauCeti.Probability.integrable_withDensity_ofReal_iff hm
    (ae_of_all _ fun x ↦ (Real.exp_pos (-x)).le)] at hint
  exact not_integrableOn_inv_mul_exp_neg_Ioi (hint.congr (ae_of_all _ fun x ↦ by simp [mul_comm]))

/-- Under Rayleigh power fading `expMeasure 1`, the extended expectation `∫⁻ x, x⁻¹` equals `⊤`. -/
theorem lintegral_inv_expMeasure_one :
    ∫⁻ x, ENNReal.ofReal x⁻¹ ∂(ProbabilityTheory.expMeasure 1) = ⊤ := by
  by_contra hne
  have hae : (fun x : ℝ ↦ ‖x⁻¹‖ₑ) =ᵐ[ProbabilityTheory.expMeasure 1]
      fun x : ℝ ↦ ENNReal.ofReal x⁻¹ := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (inv_pos.mpr hx)]
  exact not_integrable_inv_expMeasure_one ⟨measurable_inv.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hae]; exact lt_top_iff_ne_top.mpr hne⟩

private lemma not_integrable_inv_mul_of_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (P_N α : ℝ) (hPN : 0 < P_N)
    {r h P_I : Ω → ℝ} (hr_m : AEMeasurable r P) (hPI_m : AEMeasurable P_I P)
    (hr_pos : ∀ᵐ ω ∂P, 0 < r ω) (hPI_nn : ∀ᵐ ω ∂P, 0 ≤ P_I ω)
    (hlaw_h : HasLaw h (ProbabilityTheory.expMeasure 1) P)
    (h_ind : IndepFun (fun ω ↦ (h ω)⁻¹) (fun ω ↦ r ω ^ α * (P_I ω + P_N)) P) :
    ¬ Integrable (fun ω ↦ (h ω)⁻¹ * (r ω ^ α * (P_I ω + P_N))) P := by
  intro hint_mul
  have hY_ne : ¬ (fun ω ↦ r ω ^ α * (P_I ω + P_N)) =ᵐ[P] 0 := by
    intro hzero
    have hfalse : ∀ᵐ ω ∂P, False := by
      filter_upwards [hr_pos, hPI_nn, hzero] with ω hrω hPIω hz
      exact (mul_pos (Real.rpow_pos_of_pos hrω α) (by linarith)).ne' hz
    exact absurd (ae_iff.mp hfalse) (by simp)
  have hint_hinv := h_ind.integrable_left_of_integrable_op (· * ·) 1 one_ne_zero
    (fun x y ↦ by simp [eNorm_mul]) hint_mul (hlaw_h.aemeasurable.inv.aestronglyMeasurable)
    (((hr_m.pow_const α).mul (hPI_m.add aemeasurable_const)).aestronglyMeasurable) hY_ne
  exact not_integrable_inv_expMeasure_one
    (hlaw_h.map_eq ▸ (integrable_map_measure measurable_inv.aestronglyMeasurable
      hlaw_h.aemeasurable).mpr hint_hinv)

/-- Restricted-QoS disproof under Rayleigh fading: for any independent positive contact distance
`r` and nonnegative interference `P_I` with `h ~ expMeasure 1`, `restrictedEnergyRV` fails to be
integrable. -/
theorem not_integrable_restrictedEnergyRV_of_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (L_o P_N η P_o γ_o T_m α : ℝ)
    (hLo : L_o ≠ 0) (hPN : 0 < P_N) (hη : η ≠ 0) (hγo : γ_o ≠ 0) (hTm : T_m ≠ 0)
    {r h P_I : Ω → ℝ} (hr_m : AEMeasurable r P) (hPI_m : AEMeasurable P_I P)
    (hr_pos : ∀ᵐ ω ∂P, 0 < r ω) (hPI_nn : ∀ᵐ ω ∂P, 0 ≤ P_I ω)
    (hlaw_h : HasLaw h (ProbabilityTheory.expMeasure 1) P)
    (h_ind : IndepFun (fun ω ↦ (h ω)⁻¹) (fun ω ↦ r ω ^ α * (P_I ω + P_N)) P) :
    ¬ Integrable (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P := by
  intro hint_rest
  have hae : (fun ω ↦ (η / L_o * γ_o * (r ω ^ α * (P_I ω + P_N)) * (h ω)⁻¹ + P_o) * T_m) =ᵐ[P]
      fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) :=
    hr_pos.mono fun ω hrω ↦ by
      dsimp only; rw [restrictedEnergyRV_eq_mul L_o P_N η P_o γ_o T_m α hrω.le (h ω) (P_I ω)]; ring
  have hc : η / L_o * γ_o ≠ 0 := mul_ne_zero (div_ne_zero hη hLo) hγo
  have hint_mul : Integrable (fun ω ↦ (h ω)⁻¹ * (r ω ^ α * (P_I ω + P_N))) P := by
    refine ((((hint_rest.congr hae.symm).div_const T_m).sub
      (integrable_const P_o)).div_const (η / L_o * γ_o)).congr (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.sub_apply]; field_simp [hTm, hc, hLo]; ring
  exact not_integrable_inv_mul_of_expMeasure_one P_N α hPN hr_m hPI_m hr_pos hPI_nn hlaw_h h_ind
    hint_mul

/-- Unrestricted-QoS disproof under Rayleigh fading: for any independent positive contact distance
`r` and nonnegative interference `P_I` with `h ~ expMeasure 1`, `minEnergyRV` fails to be
integrable. -/
theorem not_integrable_minEnergyRV_of_expMeasure_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (N_m B L_o P_N η P_o α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N)
    (hη : 0 < η) (hPo : 0 < P_o)
    {r h P_I : Ω → ℝ} (hr_m : AEMeasurable r P) (hPI_m : AEMeasurable P_I P)
    (hr_pos : ∀ᵐ ω ∂P, 0 < r ω) (hPI_nn : ∀ᵐ ω ∂P, 0 ≤ P_I ω)
    (hlaw_h : HasLaw h (ProbabilityTheory.expMeasure 1) P)
    (h_ind : IndepFun (fun ω ↦ (h ω)⁻¹) (fun ω ↦ r ω ^ α * (P_I ω + P_N)) P) :
    ¬ Integrable (fun ω ↦ minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω)) P := by
  intro hint_min
  set c : ℝ := η * N_m * Real.log 2 / (B * L_o)
  have hc : 0 < c := by have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  have hh_pos := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hlaw_h
  have hnorm : ∀ᵐ ω ∂P,
      ‖c * ((h ω)⁻¹ * (r ω ^ α * (P_I ω + P_N)))‖ ≤
        minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω) := by
    filter_upwards [hr_pos, hh_pos, hPI_nn] with ω hrω hhω hPIω
    have hPIN : 0 < P_I ω + P_N := by linarith
    have hL : 0 < pathLossFactor L_o (h ω) (r ω) α := pathLossFactor_pos hLo hhω hrω
    have hA1 := coeffA1_pos hNm hB hL hPIN hη
    have hA2 := coeffA2_pos hNm hB hPo
    have hlow : c * ((h ω)⁻¹ * (r ω ^ α * (P_I ω + P_N))) =
        coeffA1 N_m B (pathLossFactor L_o (h ω) (r ω) α) (P_I ω) P_N η * Real.log 2 := by
      dsimp only [c]; rw [coeffA1_def, pathLossFactor_def, Real.rpow_neg hrω.le]
      field_simp [hB.ne', hLo.ne', hhω.ne', (Real.rpow_pos_of_pos hrω α).ne']
    have hmin_ge : coeffA1 N_m B (pathLossFactor L_o (h ω) (r ω) α) (P_I ω) P_N η * Real.log 2 ≤
        minEnergyRV N_m B L_o P_N η P_o α (r ω) (h ω) (P_I ω) := by
      rw [minEnergyRV_def, minEnergy_def]
      have hexp : 1 ≤ Real.exp (optExponent
          (coeffA1 N_m B (pathLossFactor L_o (h ω) (r ω) α) (P_I ω) P_N η)
          (coeffA2 N_m B P_o)) := Real.one_le_exp (optExponent_pos hA1 hA2).le
      exact le_mul_of_one_le_right (mul_nonneg hA1.le (Real.log_pos (by norm_num)).le) hexp
    rw [Real.norm_of_nonneg (mul_nonneg hc.le (mul_nonneg (inv_nonneg.mpr hhω.le)
      (mul_nonneg (Real.rpow_nonneg hrω.le α) hPIN.le))), hlow]
    exact hmin_ge
  have haesm : AEStronglyMeasurable
      (fun ω ↦ c * ((h ω)⁻¹ * (r ω ^ α * (P_I ω + P_N)))) P :=
    (aemeasurable_const.mul (hlaw_h.aemeasurable.inv.mul
      ((hr_m.pow_const α).mul (hPI_m.add aemeasurable_const)))).aestronglyMeasurable
  have hint_c : Integrable (fun ω ↦ c * ((h ω)⁻¹ * (r ω ^ α * (P_I ω + P_N)))) P :=
    hint_min.mono' haesm hnorm
  have hint_mul : Integrable (fun ω ↦ (h ω)⁻¹ * (r ω ^ α * (P_I ω + P_N))) P :=
    (hint_c.const_mul c⁻¹).congr (ae_of_all _ fun ω ↦ by
      simp only [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul])
  exact not_integrable_inv_mul_of_expMeasure_one P_N α hPN hr_m hPI_m hr_pos hPI_nn hlaw_h h_ind
    hint_mul

/-! ### Constructive Gamma(2, 2) fading witness and joint product law -/

private lemma gamma_two : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]

/-- Gamma(2, 2) (Nakagami-2 power) fading measure on `ℝ` with density
`4 * x * exp (-2 * x)` on `(0, ∞)`. -/
def gammaTwoFadingMeasure : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity
    (fun x ↦ ENNReal.ofReal (4 * x * Real.exp (-2 * x)))

/-- Definitional unfolding of `gammaTwoFadingMeasure`. -/
theorem gammaTwoFadingMeasure_def :
    gammaTwoFadingMeasure = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun x ↦ ENNReal.ofReal (4 * x * Real.exp (-2 * x))) := by rfl

/-- Identification of `gammaTwoFadingMeasure` with `ProbabilityTheory.gammaMeasure 2 2`. -/
theorem gammaTwoFadingMeasure_eq_gammaMeasure :
    gammaTwoFadingMeasure = ProbabilityTheory.gammaMeasure 2 2 := by
  rw [gammaTwoFadingMeasure_def, TauCeti.Probability.gammaMeasure_eq_withDensity_restrict_Ioi 2 2]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [ProbabilityTheory.gammaPDF_of_nonneg (mem_Ioi.mp hx).le,
    show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, gamma_two]
  congr 1; rw [show -(2 * x) = -2 * x by ring]; ring

/-- `gammaTwoFadingMeasure` is a probability measure. -/
theorem isProbabilityMeasure_gammaTwoFadingMeasure :
    IsProbabilityMeasure gammaTwoFadingMeasure := by
  rw [gammaTwoFadingMeasure_eq_gammaMeasure]
  exact ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)

/-- Total integral normalization of the Gamma(2, 2) fading density on `(0, ∞)`. -/
theorem integral_gammaTwoFadingPDF_eq_one :
    ∫ x in Ioi (0 : ℝ), 4 * x * Real.exp (-2 * x) = 1 := by
  have : IsProbabilityMeasure (ProbabilityTheory.gammaMeasure 2 2) :=
    ProbabilityTheory.isProbabilityMeasure_gammaMeasure (by norm_num) (by norm_num)
  have h1 : ∫ x : ℝ, (1 : ℝ) ∂(ProbabilityTheory.gammaMeasure 2 2) = 1 := by simp
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) (fun _ ↦ (1 : ℝ))] at h1
  rw [← h1]; refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  simp only [smul_eq_mul, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
    Real.rpow_two, gamma_two, show -(2 * x) = -2 * x by ring]; ring

/-- Under Gamma(2, 2) fading, `x ↦ x⁻¹` is integrable. -/
theorem integrable_inv_gammaTwoFadingMeasure :
    Integrable (fun x : ℝ ↦ x⁻¹) gammaTwoFadingMeasure := by
  rw [gammaTwoFadingMeasure_eq_gammaMeasure]
  simpa only [pow_one] using (TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) 1).mpr (by norm_num)

/-- Under Gamma(2, 2) fading, `E[1/h] = 2`. -/
theorem integral_inv_gammaTwoFadingMeasure :
    ∫ x : ℝ, x⁻¹ ∂gammaTwoFadingMeasure = 2 := by
  rw [gammaTwoFadingMeasure_eq_gammaMeasure]
  have h := TauCeti.Probability.integral_inv_pow_gammaMeasure (a := 2) (r := 2)
    (by norm_num) 1 (by norm_num)
  simpa only [pow_one, Nat.cast_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.Gamma_one,
    gamma_two, mul_one, div_one] using h

/-- Gamma(2, 2) fading is almost surely strictly positive. -/
theorem ae_pos_gammaTwoFadingMeasure : ∀ᵐ x ∂gammaTwoFadingMeasure, 0 < x := by
  rw [gammaTwoFadingMeasure_eq_gammaMeasure]
  exact TauCeti.Probability.ae_pos_gammaMeasure 2 2

/-- Planar PPP contact distance probability measure on `ℝ` with density `pppContactPDF lam`
on `(0, ∞)`. -/
def pppContactMeasure (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (pppContactPDF lam x))

/-- Definitional unfolding of `pppContactMeasure`. -/
theorem pppContactMeasure_def (lam : ℝ) :
    pppContactMeasure lam =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (pppContactPDF lam x)) := by rfl

/-- For `0 < lam`, `pppContactMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_pppContactMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (pppContactMeasure lam) := by
  refine ⟨?_⟩
  rw [pppContactMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint0 : IntegrableOn (pppContactPDF lam) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_pppContactPDF hlam (by norm_num : (-2 : ℝ) < 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hint0 (ae_nonneg_pppContactPDF hlam),
    integral_pppContactPDF_eq_one hlam, ENNReal.ofReal_one]

/-- Joint product probability law on `ℝ × ℝ × ℝ` for `(r, h, P_I)` with PPP contact distance,
Gamma(2, 2) fading, and `Exp(1)` interference. -/
def cellularProductLaw (lam : ℝ) : Measure (ℝ × ℝ × ℝ) :=
  (pppContactMeasure lam).prod (gammaTwoFadingMeasure.prod (ProbabilityTheory.expMeasure 1))

/-- Definitional unfolding of `cellularProductLaw`. -/
theorem cellularProductLaw_def (lam : ℝ) :
    cellularProductLaw lam =
      (pppContactMeasure lam).prod
        (gammaTwoFadingMeasure.prod (ProbabilityTheory.expMeasure 1)) := by rfl

private lemma isProbabilityMeasure_gamma_prod_exp :
    IsProbabilityMeasure (gammaTwoFadingMeasure.prod (ProbabilityTheory.expMeasure 1)) := by
  have := isProbabilityMeasure_gammaTwoFadingMeasure
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  infer_instance

/-- For `0 < lam`, `cellularProductLaw lam` is a probability measure. -/
theorem isProbabilityMeasure_cellularProductLaw {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (cellularProductLaw lam) := by
  have := isProbabilityMeasure_pppContactMeasure hlam
  have := isProbabilityMeasure_gamma_prod_exp
  rw [cellularProductLaw_def]; infer_instance

/-- Marginal law of the contact distance coordinate `x ↦ x.1` under `cellularProductLaw lam`. -/
theorem map_fst_cellularProductLaw {lam : ℝ} (hlam : 0 < lam) :
    (cellularProductLaw lam).map (fun x : ℝ × ℝ × ℝ ↦ x.1) = pppContactMeasure lam := by
  have := isProbabilityMeasure_pppContactMeasure hlam
  have := isProbabilityMeasure_gamma_prod_exp
  rw [cellularProductLaw_def, Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal law of the fading coordinate `x ↦ x.2.1` under `cellularProductLaw lam`. -/
theorem map_h_cellularProductLaw {lam : ℝ} (hlam : 0 < lam) :
    (cellularProductLaw lam).map (fun x : ℝ × ℝ × ℝ ↦ x.2.1) = gammaTwoFadingMeasure := by
  have := isProbabilityMeasure_pppContactMeasure hlam
  have := isProbabilityMeasure_gammaTwoFadingMeasure
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [cellularProductLaw_def, show (fun x : ℝ × ℝ × ℝ ↦ x.2.1) = Prod.fst ∘ Prod.snd by rfl,
    ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_fst_prod, measure_univ, one_smul]

/-- Marginal law of the interference coordinate `x ↦ x.2.2` under `cellularProductLaw lam`. -/
theorem map_pI_cellularProductLaw {lam : ℝ} (hlam : 0 < lam) :
    (cellularProductLaw lam).map (fun x : ℝ × ℝ × ℝ ↦ x.2.2) =
      ProbabilityTheory.expMeasure 1 := by
  have := isProbabilityMeasure_pppContactMeasure hlam
  have := isProbabilityMeasure_gammaTwoFadingMeasure
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  rw [cellularProductLaw_def, show (fun x : ℝ × ℝ × ℝ ↦ x.2.2) = Prod.snd ∘ Prod.snd by rfl,
    ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ, one_smul,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Independence of `x ↦ x.1` and `x ↦ (x.2.1, x.2.2)` under `cellularProductLaw lam`. -/
theorem indepFun_r_h_pI_cellularProductLaw {lam : ℝ} (hlam : 0 < lam) :
    IndepFun (fun x : ℝ × ℝ × ℝ ↦ x.1) (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.2.2))
      (cellularProductLaw lam) := by
  have := isProbabilityMeasure_pppContactMeasure hlam
  have := isProbabilityMeasure_gamma_prod_exp
  rw [cellularProductLaw_def]
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- Independence of `x ↦ x.2.1` and `x ↦ x.2.2` under `cellularProductLaw lam`. -/
theorem indepFun_h_pI_cellularProductLaw {lam : ℝ} (hlam : 0 < lam) :
    IndepFun (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (fun x : ℝ × ℝ × ℝ ↦ x.2.2)
      (cellularProductLaw lam) := by
  have := isProbabilityMeasure_cellularProductLaw hlam
  refine (indepFun_iff_map_prod_eq_prod_map_map
    (by fun_prop : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.2.1) _)
    (by fun_prop : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.2.2) _)).mpr ?_
  rw [map_h_cellularProductLaw hlam, map_pI_cellularProductLaw hlam]
  have := isProbabilityMeasure_pppContactMeasure hlam
  have := isProbabilityMeasure_gamma_prod_exp
  rw [cellularProductLaw_def, show (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.2.2)) = Prod.snd by rfl,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- General constructive theorem on `cellularProductLaw lam`: all factorization, domination,
positivity, and iterated-density identities hold simultaneously for any `0 < lam`, `-2 < α`, and
positive parameters with `shannonTimeOnAir N_m B γ_o ≤ T_m`. -/
theorem cellularProductLaw_restricted_expected_energy
    (N_m B L_o P_N η P_o γ_o T_m lam α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N)
    (hη : 0 < η) (hPo : 0 < P_o) (hγo : 0 < γ_o) (hTm : shannonTimeOnAir N_m B γ_o ≤ T_m)
    (hlam : 0 < lam) (hα : -2 < α) :
    IsProbabilityMeasure (cellularProductLaw lam) ∧
      Integrable (fun x : ℝ × ℝ × ℝ ↦
        restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2) (cellularProductLaw lam) ∧
      Integrable (fun x : ℝ × ℝ × ℝ ↦
        minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) (cellularProductLaw lam) ∧
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂(cellularProductLaw lam) =
          (η * (Real.Gamma ((α + 2) / 2) / (Real.pi * lam) ^ (α / 2)) / L_o * 2 *
            (1 + P_N) * γ_o + P_o) * T_m ∧
      0 < ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂(cellularProductLaw lam) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂(cellularProductLaw lam) ≤
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
          ∂(cellularProductLaw lam) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂(cellularProductLaw lam) =
          ∫ r in Ioi 0, ∫ h in Ioi 0, ∫ pI in Ioi 0,
            pppContactPDF lam r * (4 * h * Real.exp (-2 * h)) * Real.exp (-pI) *
              minEnergyRV N_m B L_o P_N η P_o α r h pI := by
  have hprob := isProbabilityMeasure_cellularProductLaw hlam
  have hrm : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.1) (cellularProductLaw lam) :=
    measurable_fst.aemeasurable
  have hhm : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (cellularProductLaw lam) :=
    (measurable_fst.comp measurable_snd).aemeasurable
  have hPIm : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (cellularProductLaw lam) :=
    (measurable_snd.comp measurable_snd).aemeasurable
  have hlaw_r := map_fst_cellularProductLaw hlam
  have hlaw_h := map_h_cellularProductLaw hlam
  have hlaw_I := map_pI_cellularProductLaw hlam
  have hr_pos := ae_pos_of_map_eq_withDensity_Ioi hrm hlaw_r
  have hh_pos : ∀ᵐ x ∂(cellularProductLaw lam), 0 < x.2.1 :=
    (ae_map_iff hhm measurableSet_Ioi).mp (hlaw_h ▸ ae_pos_gammaTwoFadingMeasure)
  have hPI_pos := TauCeti.Probability.ae_pos_of_hasLaw_expMeasure ⟨hPIm, hlaw_I⟩
  have hint_h : Integrable (fun x : ℝ × ℝ × ℝ ↦ (x.2.1)⁻¹) (cellularProductLaw lam) :=
    (integrable_map_measure measurable_inv.aestronglyMeasurable hhm).mp
      (hlaw_h ▸ integrable_inv_gammaTwoFadingMeasure)
  have hint_PI : Integrable (fun x : ℝ × ℝ × ℝ ↦ x.2.2) (cellularProductLaw lam) :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hPIm).mp
      (hlaw_I ▸ (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr
        (ae_of_all _ fun y ↦ pow_one y))
  have hppp := restricted_expected_energy_ppp L_o P_N η P_o γ_o T_m lam α hlam hα
    hrm hhm hPIm hlaw_r (indepFun_r_h_pI_cellularProductLaw hlam)
    (indepFun_h_pI_cellularProductLaw hlam) hint_h hint_PI
  have hdom := integral_minEnergyRV_le_integral_restrictedEnergyRV N_m B L_o P_N η P_o γ_o T_m α
    hNm hB hLo hPN hη hPo hγo hTm hrm hhm hPIm hr_pos hh_pos
    (hPI_pos.mono fun _ hx ↦ hx.le) hppp.1
  have h_inv_int : ∫ x : ℝ × ℝ × ℝ, (x.2.1)⁻¹ ∂(cellularProductLaw lam) = 2 := by
    rw [← integral_map hhm measurable_inv.aestronglyMeasurable, hlaw_h,
      integral_inv_gammaTwoFadingMeasure]
  have h_PI_int : ∫ x : ℝ × ℝ × ℝ, x.2.2 ∂(cellularProductLaw lam) = 1 := by
    have h := integral_map (f := fun y : ℝ ↦ y) hPIm measurable_id.aestronglyMeasurable
    rw [hlaw_I, TauCeti.Probability.integral_id_expMeasure one_pos, inv_one] at h; exact h.symm
  have hpos_int : 0 < ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
      ∂(cellularProductLaw lam) := by
    have hnn : ∀ᵐ x ∂(cellularProductLaw lam),
        0 ≤ minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2 := by
      filter_upwards [hr_pos, hh_pos, hPI_pos] with x h1 h2 h3
      exact (minEnergyRV_pos hNm hB hLo h2 h1 (by linarith) hη).le
    rw [integral_pos_iff_support_of_nonneg_ae hnn hdom.1, pos_iff_ne_zero]
    intro hzero
    have hfalse : ∀ᵐ x ∂(cellularProductLaw lam), False := by
      filter_upwards [hr_pos, hh_pos, hPI_pos,
        ae_iff.mpr (by simpa [Function.support] using hzero)] with x h1 h2 h3 heq
      exact (minEnergyRV_pos hNm hB hLo h2 h1 (by linarith) hη).ne' heq
    exact absurd (ae_iff.mp hfalse) (by simp)
  have hiter := unrestricted_expected_energy_eq_iterated_density N_m B L_o P_N η P_o α
    hrm hhm hPIm
    (by rw [show (fun x : ℝ × ℝ × ℝ ↦ (x.1, (x.2.1, x.2.2))) = id by ext ⟨_, _, _⟩ <;> rfl,
          Measure.map_id, hlaw_r, hlaw_h, hlaw_I, ← cellularProductLaw_def])
    (aemeasurable_pppContactPDF lam) (by fun_prop) (by fun_prop)
    (ae_nonneg_pppContactPDF hlam)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
        have : 0 < x := mem_Ioi.mp hx; positivity)
    (ae_of_all _ fun x ↦ (Real.exp_pos (-x)).le)
    hlaw_r (hlaw_h.trans gammaTwoFadingMeasure_def)
    (hlaw_I.trans expMeasure_one_eq_withDensity) hdom.1
  refine ⟨hprob, hppp.1, hdom.1, ?_, hpos_int, hdom.2, hiter⟩
  rw [hppp.2, h_inv_int, h_PI_int]

/-- Concrete intended-domain joint non-vacuity witness using Table 1 nominal parameters
(`lam = 1`, `α = 3.68`, `N_m = 144`, `B = 125000`, `L_o = 10 ^ (-26 / 10)`,
`P_N = 10 ^ (-117 / 10)`, `η = 4`, `P_o = 0.21`, `γ_o = 1`,
`T_m = shannonTimeOnAir 144 125000 1 + 1`). -/
theorem cellular_energy_joint_witness :
    IsProbabilityMeasure (cellularProductLaw 1) ∧
      Integrable (fun x : ℝ × ℝ × ℝ ↦
        restrictedEnergyRV (10 ^ (-26 / 10 : ℝ)) (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100) 1
          (shannonTimeOnAir 144 125000 1 + 1) (368 / 100 : ℝ) x.1 x.2.1 x.2.2)
        (cellularProductLaw 1) ∧
      Integrable (fun x : ℝ × ℝ × ℝ ↦
        minEnergyRV 144 125000 (10 ^ (-26 / 10 : ℝ)) (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100)
          (368 / 100 : ℝ) x.1 x.2.1 x.2.2) (cellularProductLaw 1) ∧
      0 < ∫ x : ℝ × ℝ × ℝ, minEnergyRV 144 125000 (10 ^ (-26 / 10 : ℝ)) (10 ^ (-117 / 10 : ℝ))
        4 (21 / 100) (368 / 100 : ℝ) x.1 x.2.1 x.2.2 ∂(cellularProductLaw 1) ∧
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV (10 ^ (-26 / 10 : ℝ)) (10 ^ (-117 / 10 : ℝ)) 4
        (21 / 100) 1 (shannonTimeOnAir 144 125000 1 + 1) (368 / 100 : ℝ) x.1 x.2.1 x.2.2
        ∂(cellularProductLaw 1) =
          (4 * (Real.Gamma (((368 / 100 : ℝ) + 2) / 2) /
            (Real.pi * 1) ^ ((368 / 100 : ℝ) / 2)) /
            (10 ^ (-26 / 10 : ℝ)) * 2 * (1 + 10 ^ (-117 / 10 : ℝ)) * 1 + 21 / 100) *
            (shannonTimeOnAir 144 125000 1 + 1) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV 144 125000 (10 ^ (-26 / 10 : ℝ)) (10 ^ (-117 / 10 : ℝ))
        4 (21 / 100) (368 / 100 : ℝ) x.1 x.2.1 x.2.2 ∂(cellularProductLaw 1) ≤
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV (10 ^ (-26 / 10 : ℝ)) (10 ^ (-117 / 10 : ℝ)) 4
          (21 / 100) 1 (shannonTimeOnAir 144 125000 1 + 1) (368 / 100 : ℝ) x.1 x.2.1 x.2.2
          ∂(cellularProductLaw 1) := by
  have hw := cellularProductLaw_restricted_expected_energy 144 125000 (10 ^ (-26 / 10 : ℝ))
    (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100) 1 (shannonTimeOnAir 144 125000 1 + 1) 1
    (368 / 100 : ℝ) (by norm_num) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
    (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num) (by norm_num) (by norm_num)
    (by linarith) (by norm_num) (by norm_num)
  exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1⟩

end

end

end Papers.arxiv_2106_06008
