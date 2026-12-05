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
public import Papers.arxiv_2106_06008.CellularEnergy
public import Papers.arxiv_2106_06008.TriangularLatticeMoments

import Mathlib.MeasureTheory.Integral.Layercake
import TauCeti.Probability.Density

/-!
# Contact Measures, Network Regularity Ordering, and Intensity Monotonicity

Formalizes the remaining Section 5.3 comparisons and Eq. `(25)` specializations of
`arXiv:2106.06008v1` (`Energy_Bounds.tex`):
- Contact distance probability measures `mhcContactMeasure` and `triContactMeasure`;
- Restricted-QoS expected energy specializations (`` with
  `` and ``): `restricted_expected_energy_mhc`,
  `restricted_expected_energy_tri`, `restricted_expected_energy_tri_eq_paper`;
- Variational contact-distance monotonicity of link minimum energy (`monotoneOn_minEnergyRV_r`)
  and layercake stochastic-dominance comparison yielding regularity ordering (`TRI ≤ MHC ≤ PPP`,
  Section 5.3 line 324) and gateway-intensity monotonicity (`lam₁ ≤ lam₂`) for unrestricted
  expected energy (`unrestricted_expected_energy_tri_le_mhc`,
  `unrestricted_expected_energy_mhc_le_ppp`, `unrestricted_expected_energy_ppp_antitone_lam`,
  `unrestricted_expected_energy_mhc_antitone_lam`,
  `unrestricted_expected_energy_tri_antitone_lam`,
  `unrestricted_expected_energy_tri_le_mhc_le_ppp_gammaTwo_exp`);
- Regularity ordering (`TRI ≤ MHC ≤ PPP`) and strict intensity anti-monotonicity for
  restricted-QoS expected energy (`restricted_expected_energy_tri_le_mhc_le_ppp`,
  `restricted_expected_energy_ppp_strictAnti_lam`,
  `restricted_expected_energy_mhc_strictAnti_lam`,
  `restricted_expected_energy_tri_strictAnti_lam`);
- Joint non-vacuity witness `regularity_comparison_joint_witness`.
-/

namespace Papers.arxiv_2106_06008

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### MHC and TRI contact distance probability measures and restricted-QoS formulas -/

private lemma ae_pos_of_withDensity_Ioi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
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

private lemma aemeasurable_mhcContactPDF {lam : ℝ} (hlam : 0 < lam) :
    AEMeasurable (mhcContactPDF lam) (volume.restrict (Ioi 0)) := by
  refine ((measurable_deriv (mhcContactCDF lam)).aemeasurable.mono_measure
    Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (hasDerivAt_mhcContactCDF hlam (mem_Ioi.mp hr)).deriv

private lemma ae_nonneg_mhcContactPDF {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] mhcContactPDF lam := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [mhcContactPDF_def, ite_eq_left (mem_Ioi.mp hr).le]
  have hthin : 0 < mhcThinning lam r := hlam.trans_le (lam_le_mhcThinning hlam r)
  positivity [Real.pi_pos, mem_Ioi.mp hr]

/-- Planar MHC type-II contact distance probability measure on `ℝ` with density `mhcContactPDF lam`
on `(0, ∞)`. -/
def mhcContactMeasure (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (mhcContactPDF lam x))

/-- Definitional unfolding of `mhcContactMeasure`. -/
theorem mhcContactMeasure_def (lam : ℝ) :
    mhcContactMeasure lam =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (mhcContactPDF lam x)) := by rfl

/-- For `0 < lam`, `mhcContactMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_mhcContactMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (mhcContactMeasure lam) := by
  refine ⟨?_⟩
  rw [mhcContactMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint0 : IntegrableOn (mhcContactPDF lam) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_mhcContactPDF hlam (by norm_num : (-2 : ℝ) < 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hint0 (ae_nonneg_mhcContactPDF hlam),
    integral_mhcContactPDF_eq_one hlam, ENNReal.ofReal_one]

private lemma aemeasurable_triContactPDF {lam : ℝ} (hlam : 0 < lam) :
    AEMeasurable (triContactPDF lam) (volume.restrict (Ioi 0)) := by
  refine ((measurable_deriv (triContactCDF lam)).aemeasurable.mono_measure
    Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r _
  exact (hasDerivAt_triContactCDF hlam r).deriv

private lemma ae_nonneg_triContactPDF {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] triContactPDF lam :=
  ae_of_all _ fun r ↦ triContactPDF_nonneg hlam r

/-- Planar triangular-lattice contact distance probability measure on `ℝ` with density
`triContactPDF lam` on `(0, ∞)`. -/
def triContactMeasure (lam : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (triContactPDF lam x))

/-- Definitional unfolding of `triContactMeasure`. -/
theorem triContactMeasure_def (lam : ℝ) :
    triContactMeasure lam =
      (volume.restrict (Ioi (0 : ℝ))).withDensity
        (fun x ↦ ENNReal.ofReal (triContactPDF lam x)) := by rfl

/-- For `0 < lam`, `triContactMeasure lam` is a probability measure. -/
theorem isProbabilityMeasure_triContactMeasure {lam : ℝ} (hlam : 0 < lam) :
    IsProbabilityMeasure (triContactMeasure lam) := by
  refine ⟨?_⟩
  rw [triContactMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint0 : IntegrableOn (triContactPDF lam) (Ioi 0) := by
    simpa only [Real.rpow_zero, one_mul] using
      integrableOn_rpow_mul_triContactPDF hlam (by norm_num : (-2 : ℝ) < 0)
  rw [← ofReal_integral_eq_lintegral_ofReal hint0 (ae_nonneg_triContactPDF hlam),
    integral_triContactPDF_eq_one hlam, ENNReal.ofReal_one]

/-- Specialization of restricted-QoS expected energy factorization to a planar MHC contact distance
distribution with intensity `0 < lam` and path-loss exponent `-2 < α`. -/
theorem restricted_expected_energy_mhc {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L_o P_N η P_o γ_o T_m lam α : ℝ)
    (hlam : 0 < lam) (hα : -2 < α) {r h P_I : Ω → ℝ}
    (hr_m : AEMeasurable r P) (hh_m : AEMeasurable h P) (hPI_m : AEMeasurable P_I P)
    (hlaw_r : P.map r = mhcContactMeasure lam)
    (h_r_hPI : IndepFun r (fun ω ↦ (h ω, P_I ω)) P) (h_h_PI : IndepFun h P_I P)
    (hint_h : Integrable (fun ω ↦ (h ω)⁻¹) P) (hint_PI : Integrable P_I P) :
    Integrable (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P ∧
      ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P =
        (η * (2 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ (α + 1) * mhcThinning lam r *
          Real.exp (-2 * Real.pi * ∫ u in (0 : ℝ)..r, u * mhcThinning lam u)) / L_o *
          (∫ ω, (h ω)⁻¹ ∂P) * ((∫ ω, P_I ω ∂P) + P_N) * γ_o + P_o) * T_m := by
  have hf_m := aemeasurable_mhcContactPDF hlam
  have hf_nn := ae_nonneg_mhcContactPDF hlam
  have hg_m : Measurable (fun x : ℝ ↦ x ^ α) := measurable_id.pow_const α
  have hint_r : Integrable (fun ω ↦ r ω ^ α) P := by
    refine (integrable_map_measure hg_m.aestronglyMeasurable hr_m).mp ?_
    rw [hlaw_r, mhcContactMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hf_m hf_nn]
    exact (integrableOn_rpow_mul_mhcContactPDF hlam hα).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have hmom : ∫ ω, r ω ^ α ∂P =
      2 * Real.pi * ∫ r in Ioi (0 : ℝ), r ^ (α + 1) * mhcThinning lam r *
        Real.exp (-2 * Real.pi * ∫ u in (0 : ℝ)..r, u * mhcThinning lam u) := by
    rw [← integral_map hr_m hg_m.aestronglyMeasurable, hlaw_r, mhcContactMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal hf_m hf_nn, ← integral_rpow_mul_mhcContactPDF]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [smul_eq_mul, mul_comm]
  have hr_pos := ae_pos_of_withDensity_Ioi hr_m (hlaw_r.trans (mhcContactMeasure_def lam))
  have hfac := restricted_expected_energy_factorization_of_indepFun L_o P_N η P_o γ_o T_m α
    hr_m hh_m hPI_m (hr_pos.mono fun _ hx ↦ hx.le) h_r_hPI h_h_PI hint_r hint_h hint_PI
  rwa [hmom] at hfac

/-- Specialization of restricted-QoS expected energy factorization to a planar triangular-lattice
contact distance distribution with intensity `0 < lam` and path-loss exponent `-2 < α`, using the
pole-free Gauss hypergeometric moment formula. -/
theorem restricted_expected_energy_tri {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L_o P_N η P_o γ_o T_m lam α : ℝ)
    (hlam : 0 < lam) (hα : -2 < α) {r h P_I : Ω → ℝ}
    (hr_m : AEMeasurable r P) (hh_m : AEMeasurable h P) (hPI_m : AEMeasurable P_I P)
    (hlaw_r : P.map r = triContactMeasure lam)
    (h_r_hPI : IndepFun r (fun ω ↦ (h ω, P_I ω)) P) (h_h_PI : IndepFun h P_I P)
    (hint_h : Integrable (fun ω ↦ (h ω)⁻¹) P) (hint_PI : Integrable P_I P) :
    Integrable (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P ∧
      ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P =
        (η * (Real.sqrt 3 * triInradius lam ^ α / (2 + α) *
            ordinaryHypergeometric (1 / 2 : ℝ) ((α + 3) / 2) (3 / 2) (1 / 4)) / L_o *
          (∫ ω, (h ω)⁻¹ ∂P) * ((∫ ω, P_I ω ∂P) + P_N) * γ_o + P_o) * T_m := by
  have hf_m := aemeasurable_triContactPDF hlam
  have hf_nn := ae_nonneg_triContactPDF hlam
  have hg_m : Measurable (fun x : ℝ ↦ x ^ α) := measurable_id.pow_const α
  have hint_r : Integrable (fun ω ↦ r ω ^ α) P := by
    refine (integrable_map_measure hg_m.aestronglyMeasurable hr_m).mp ?_
    rw [hlaw_r, triContactMeasure_def,
      TauCeti.Probability.integrable_withDensity_ofReal_iff hf_m hf_nn]
    exact (integrableOn_rpow_mul_triContactPDF hlam hα).congr (ae_of_all _ fun x ↦ mul_comm _ _)
  have hmom : ∫ ω, r ω ^ α ∂P = Real.sqrt 3 * triInradius lam ^ α / (2 + α) *
      ordinaryHypergeometric (1 / 2 : ℝ) ((α + 3) / 2) (3 / 2) (1 / 4) := by
    rw [← integral_map hr_m hg_m.aestronglyMeasurable, hlaw_r, triContactMeasure_def,
      TauCeti.Probability.integral_withDensity_ofReal hf_m hf_nn,
      ← integral_rpow_mul_triContactPDF_eq_hypergeometric hlam hα]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by rw [smul_eq_mul, mul_comm]
  have hr_pos := ae_pos_of_withDensity_Ioi hr_m (hlaw_r.trans (triContactMeasure_def lam))
  have hfac := restricted_expected_energy_factorization_of_indepFun L_o P_N η P_o γ_o T_m α
    hr_m hh_m hPI_m (hr_pos.mono fun _ hx ↦ hx.le) h_r_hPI h_h_PI hint_r hint_h hint_PI
  rwa [hmom] at hfac

/-- Specialization of restricted-QoS expected energy factorization to a planar triangular-lattice
contact distance distribution for non-integer path-loss exponents `-2 < α`. -/
theorem restricted_expected_energy_tri_eq_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (L_o P_N η P_o γ_o T_m lam α : ℝ)
    (hlam : 0 < lam) (hα : -2 < α) (hnot_int : ∀ k : ℤ, α ≠ k) {r h P_I : Ω → ℝ}
    (hr_m : AEMeasurable r P) (hh_m : AEMeasurable h P) (hPI_m : AEMeasurable P_I P)
    (hlaw_r : P.map r = triContactMeasure lam)
    (h_r_hPI : IndepFun r (fun ω ↦ (h ω, P_I ω)) P) (h_h_PI : IndepFun h P_I P)
    (hint_h : Integrable (fun ω ↦ (h ω)⁻¹) P) (hint_PI : Integrable P_I P) :
    Integrable (fun ω ↦ restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω)) P ∧
      ∫ ω, restrictedEnergyRV L_o P_N η P_o γ_o T_m α (r ω) (h ω) (P_I ω) ∂P =
        (η * triExpectCDTLiteral lam α / L_o *
          (∫ ω, (h ω)⁻¹ ∂P) * ((∫ ω, P_I ω ∂P) + P_N) * γ_o + P_o) * T_m := by
  have htri := restricted_expected_energy_tri L_o P_N η P_o γ_o T_m lam α hlam hα
    hr_m hh_m hPI_m hlaw_r h_r_hPI h_h_PI hint_h hint_PI
  refine ⟨htri.1, htri.2.trans ?_⟩
  have heq : Real.sqrt 3 * triInradius lam ^ α / (2 + α) *
      ordinaryHypergeometric (1 / 2 : ℝ) ((α + 3) / 2) (3 / 2) (1 / 4) =
      triExpectCDTLiteral lam α := by
    rw [← integral_rpow_mul_triContactPDF_eq_hypergeometric hlam hα, triExpectCDTLiteral_def,
      integral_rpow_mul_triContactPDF_eq_paper hlam hα hnot_int]
  rw [heq]

/-! ### Monotonicity of `minEnergyRV` and layercake stochastic dominance comparison -/

/-- For nonnegative path-loss exponent `0 ≤ α` and positive parameters (`h > 0`, `P_I + P_N > 0`),
`minEnergyRV` is monotone increasing in contact distance `r` on `(0, ∞)`. -/
theorem monotoneOn_minEnergyRV_r {N_m B L_o P_N η P_o α h P_I : ℝ}
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPIN : 0 < P_I + P_N)
    (hη : 0 < η) (hPo : 0 < P_o) (hα : 0 ≤ α) (hh : 0 < h) :
    MonotoneOn (fun r : ℝ ↦ minEnergyRV N_m B L_o P_N η P_o α r h P_I) (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hr
  have hr₁_pos : 0 < r₁ := mem_Ioi.mp hr₁
  have hr₂_pos : 0 < r₂ := mem_Ioi.mp hr₂
  set L₁ := pathLossFactor L_o h r₁ α
  set L₂ := pathLossFactor L_o h r₂ α
  have hL₁ : 0 < L₁ := pathLossFactor_pos hLo hh hr₁_pos
  have hL₂ : 0 < L₂ := pathLossFactor_pos hLo hh hr₂_pos
  have hrpow : r₂ ^ (-α) ≤ r₁ ^ (-α) := by
    rw [Real.rpow_neg hr₁_pos.le, Real.rpow_neg hr₂_pos.le]
    exact inv_anti₀ (Real.rpow_pos_of_pos hr₁_pos α) (Real.rpow_le_rpow hr₁_pos.le hr hα)
  have hL_le : L₂ ≤ L₁ := by
    dsimp only [L₁, L₂]; rw [pathLossFactor_def, pathLossFactor_def]
    exact mul_le_mul_of_nonneg_left hrpow (mul_pos hLo hh).le
  set γstar := optimalSINR N_m B L₂ P_I P_N η P_o
  have hγstar : 0 < γstar := optimalSINR_pos hNm hB hL₂ hPIN hη hPo
  have hmin := minEnergy_le_energyConsumption hNm hB hL₁ hPIN hη hPo hγstar
  have hcomp : energyConsumption N_m B L₁ P_I P_N η P_o γstar ≤
      energyConsumption N_m B L₂ P_I P_N η P_o γstar := by
    rw [energyConsumption_def, energyConsumption_def]
    have hlog : 0 < Real.logb 2 (1 + γstar) := Real.logb_pos (by norm_num) (by linarith)
    have hdiv : η / L₁ ≤ η / L₂ := div_le_div_of_nonneg_left hη.le hL₂ hL_le
    refine mul_le_mul_of_nonneg_right (add_le_add
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv hPIN.le) hγstar.le) le_rfl)
      (by positivity)
  have heval := energyConsumption_optimalSINR hNm hB hL₂ hPIN hη hPo
  dsimp only
  rw [minEnergyRV_def, minEnergyRV_def]
  exact hmin.trans (hcomp.trans heval.le)

private lemma support_Ioi_of_withDensity {f : ℝ → ℝ} :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))) (Ioi 0)ᶜ = 0 := by
  rw [withDensity_apply _ measurableSet_Ioi.compl,
    Measure.restrict_restrict measurableSet_Ioi.compl, Set.compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

private lemma null_singleton_of_withDensity {f : ℝ → ℝ} (c : ℝ) :
    ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (f x))) {c} = 0 := by
  have h0 : volume.restrict (Ioi (0 : ℝ)) {c} = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton c)]
    exact measure_mono_null Set.inter_subset_left Real.volume_singleton
  rw [withDensity_apply _ (measurableSet_singleton c), Measure.restrict_eq_zero.mpr h0,
    lintegral_zero_measure]

private lemma lintegral_monotone_le_of_measure_Ioc_le {μ₁ μ₂ : Measure ℝ}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hsupp₁ : μ₁ (Ioi 0)ᶜ = 0) (hsupp₂ : μ₂ (Ioi 0)ᶜ = 0)
    (hnull₁ : ∀ c : ℝ, μ₁ {c} = 0) (hnull₂ : ∀ c : ℝ, μ₂ {c} = 0)
    (hcdf : ∀ c : ℝ, 0 ≤ c → μ₂ (Ioc 0 c) ≤ μ₁ (Ioc 0 c))
    {g : ℝ → ℝ} (hg_m : Measurable g) (hg_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ g r)
    (hg_mono : MonotoneOn g (Ioi 0)) :
    ∫⁻ r, ENNReal.ofReal (g r) ∂μ₁ ≤ ∫⁻ r, ENNReal.ofReal (g r) ∂μ₂ := by
  have hIoi₁ : μ₁ (Ioi 0) = 1 := by
    have hu := measure_union (disjoint_compl_right : Disjoint (Ioi (0 : ℝ)) (Ioi 0)ᶜ)
      measurableSet_Ioi.compl (μ := μ₁)
    rw [Set.union_compl_self, measure_univ, hsupp₁, add_zero] at hu; exact hu.symm
  have hIoi₂ : μ₂ (Ioi 0) = 1 := by
    have hu := measure_union (disjoint_compl_right : Disjoint (Ioi (0 : ℝ)) (Ioi 0)ᶜ)
      measurableSet_Ioi.compl (μ := μ₂)
    rw [Set.union_compl_self, measure_univ, hsupp₂, add_zero] at hu; exact hu.symm
  have hnn₁ : 0 ≤ᵐ[μ₁] g := by
    filter_upwards [ae_iff.mpr hsupp₁] with r hr; exact hg_nn r hr
  have hnn₂ : 0 ≤ᵐ[μ₂] g := by
    filter_upwards [ae_iff.mpr hsupp₂] with r hr; exact hg_nn r hr
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt μ₁ hnn₁ hg_m.aemeasurable,
    MeasureTheory.lintegral_eq_lintegral_meas_lt μ₂ hnn₂ hg_m.aemeasurable]
  refine lintegral_mono fun t ↦ ?_
  set S : Set ℝ := {r : ℝ | t < g r} ∩ Ioi 0
  have hsub_S : {r : ℝ | t < g r} ⊆ S ∪ (Ioi 0)ᶜ := fun r hr ↦ by
    by_cases h0 : r ∈ Ioi 0
    · exact Or.inl ⟨hr, h0⟩
    · exact Or.inr h0
  have hS₁ : μ₁ {r : ℝ | t < g r} = μ₁ S := le_antisymm
    ((measure_mono hsub_S).trans ((measure_union_le _ _).trans (by rw [hsupp₁, add_zero])))
    (measure_mono Set.inter_subset_left)
  have hS₂ : μ₂ {r : ℝ | t < g r} = μ₂ S := le_antisymm
    ((measure_mono hsub_S).trans ((measure_union_le _ _).trans (by rw [hsupp₂, add_zero])))
    (measure_mono Set.inter_subset_left)
  rw [hS₁, hS₂]
  set A : Set ℝ := {r : ℝ | 0 < r ∧ g r ≤ t}
  by_cases hA : A.Nonempty
  · by_cases hBdd : BddAbove A
    · set c : ℝ := sSup A
      have ⟨a, ha⟩ := hA
      have hc_nn : 0 ≤ c := ha.1.le.trans (le_csSup hBdd ha)
      have hsub : Ioi c ⊆ S := fun r hr ↦ by
        have hr0 : 0 < r := hc_nn.trans_lt hr
        refine ⟨not_le.mp fun hle ↦ hr.not_ge (le_csSup hBdd ⟨hr0, hle⟩), hr0⟩
      have hsup : S ⊆ Ici c := fun r hr ↦ not_lt.mp fun hlt ↦ by
        obtain ⟨r', hr'A, hrr'⟩ := exists_lt_of_lt_csSup hA hlt
        exact hr.1.not_ge ((hg_mono hr.2 hr'A.1 hrr'.le).trans hr'A.2)
      have hS_sub : S ⊆ Ioi c ∪ {c} := fun r hr ↦ by
        rcases (hsup hr).eq_or_lt with rfl | hlt
        · exact Or.inr (Set.mem_singleton c)
        · exact Or.inl hlt
      have heq_Ioi₁ : μ₁ S = μ₁ (Ioi c) := le_antisymm
        ((measure_mono hS_sub).trans ((measure_union_le _ _).trans (by rw [hnull₁ c, add_zero])))
        (measure_mono hsub)
      have heq_Ioi₂ : μ₂ S = μ₂ (Ioi c) := le_antisymm
        ((measure_mono hS_sub).trans ((measure_union_le _ _).trans (by rw [hnull₂ c, add_zero])))
        (measure_mono hsub)
      rw [heq_Ioi₁, heq_Ioi₂]
      have hu₁ := measure_union (Set.Ioc_disjoint_Ioi_same (a := 0) (b := c))
        measurableSet_Ioi (μ := μ₁)
      have hu₂ := measure_union (Set.Ioc_disjoint_Ioi_same (a := 0) (b := c))
        measurableSet_Ioi (μ := μ₂)
      rw [Set.Ioc_union_Ioi_eq_Ioi hc_nn, hIoi₁] at hu₁
      rw [Set.Ioc_union_Ioi_eq_Ioi hc_nn, hIoi₂] at hu₂
      have hle : μ₁ (Ioc 0 c) + μ₁ (Ioi c) ≤ μ₁ (Ioc 0 c) + μ₂ (Ioi c) := by
        rw [← hu₁, hu₂]; exact add_le_add (hcdf c hc_nn) le_rfl
      exact (ENNReal.add_le_add_iff_left (measure_ne_top μ₁ _)).mp hle
    · have hS_empty : S = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun r hr ↦ by
        rw [not_bddAbove_iff] at hBdd
        obtain ⟨r', hr'A, hrr'⟩ := hBdd r
        exact hr.1.not_ge ((hg_mono hr.2 hr'A.1 hrr'.le).trans hr'A.2)
      simp [hS_empty]
  · have hS_eq : S = Ioi 0 := Set.Subset.antisymm Set.inter_subset_right fun r hr ↦
      ⟨not_le.mp fun hle ↦ hA ⟨r, hr, hle⟩, hr⟩
    rw [hS_eq, hIoi₁, hIoi₂]

private lemma integral_prod_monotone_le_of_measure_Ioc_le {μ₁ μ₂ : Measure ℝ}
    {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] [SFinite ν]
    (hsupp₁ : μ₁ (Ioi 0)ᶜ = 0) (hsupp₂ : μ₂ (Ioi 0)ᶜ = 0)
    (hnull₁ : ∀ c : ℝ, μ₁ {c} = 0) (hnull₂ : ∀ c : ℝ, μ₂ {c} = 0)
    (hcdf : ∀ c : ℝ, 0 ≤ c → μ₂ (Ioc 0 c) ≤ μ₁ (Ioc 0 c))
    {Φ : ℝ × ℝ × ℝ → ℝ} (hΦ_m : Measurable Φ)
    (hν_good : ∀ᵐ y ∂ν, (∀ r ∈ Ioi (0 : ℝ), 0 ≤ Φ (r, y)) ∧
      MonotoneOn (fun r ↦ Φ (r, y)) (Ioi 0))
    (hint₂ : Integrable Φ (μ₂.prod ν)) :
    Integrable Φ (μ₁.prod ν) ∧ ∫ x, Φ x ∂(μ₁.prod ν) ≤ ∫ x, Φ x ∂(μ₂.prod ν) := by
  have hnn_prod : ∀ {μ : Measure ℝ} [IsProbabilityMeasure μ],
      μ (Ioi 0)ᶜ = 0 → 0 ≤ᵐ[μ.prod ν] Φ := fun {μ} _ hsupp ↦ by
    rw [Filter.EventuallyLE, ae_iff]
    change (μ.prod ν) {x : ℝ × ℝ × ℝ | ¬ 0 ≤ Φ x} = 0
    have hm_set : MeasurableSet {x : ℝ × ℝ × ℝ | ¬ 0 ≤ Φ x} :=
      (measurableSet_Ici.preimage hΦ_m).compl
    rw [Measure.prod_apply_symm hm_set]
    have hae0 : (fun y : ℝ × ℝ ↦ μ ((fun r ↦ (r, y)) ⁻¹' {x | ¬ 0 ≤ Φ x})) =ᵐ[ν] 0 := by
      filter_upwards [hν_good] with y hy
      refine measure_mono_null (fun r hr ↦ ?_) hsupp
      intro hr0; exact hr (hy.1 r hr0)
    rw [lintegral_congr_ae hae0]; simp
  have hnn₁ : 0 ≤ᵐ[μ₁.prod ν] Φ := hnn_prod hsupp₁
  have hnn₂ : 0 ≤ᵐ[μ₂.prod ν] Φ := hnn_prod hsupp₂
  have hen₁ : (fun x ↦ ‖Φ x‖ₑ) =ᵐ[μ₁.prod ν] fun x ↦ ENNReal.ofReal (Φ x) :=
    hnn₁.mono fun x hx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  have hen₂ : (fun x ↦ ‖Φ x‖ₑ) =ᵐ[μ₂.prod ν] fun x ↦ ENNReal.ofReal (Φ x) :=
    hnn₂.mono fun x hx ↦ by dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hx]
  have hlint_le : ∫⁻ x, ENNReal.ofReal (Φ x) ∂(μ₁.prod ν) ≤
      ∫⁻ x, ENNReal.ofReal (Φ x) ∂(μ₂.prod ν) := by
    change ∫⁻ x, (ENNReal.ofReal ∘ Φ) x ∂(μ₁.prod ν) ≤
      ∫⁻ x, (ENNReal.ofReal ∘ Φ) x ∂(μ₂.prod ν)
    rw [lintegral_prod_symm _ (ENNReal.measurable_ofReal.comp hΦ_m).aemeasurable,
      lintegral_prod_symm _ (ENNReal.measurable_ofReal.comp hΦ_m).aemeasurable]
    refine lintegral_mono_ae ?_
    filter_upwards [hν_good] with y hy
    exact lintegral_monotone_le_of_measure_Ioc_le hsupp₁ hsupp₂ hnull₁ hnull₂ hcdf
      (hΦ_m.comp (measurable_id.prodMk measurable_const)) hy.1 hy.2
  have hfin₂ : ∫⁻ x, ENNReal.ofReal (Φ x) ∂(μ₂.prod ν) < ⊤ := by
    rw [← lintegral_congr_ae hen₂]; exact hint₂.2
  have hint₁ : Integrable Φ (μ₁.prod ν) :=
    ⟨hΦ_m.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, lintegral_congr_ae hen₁]; exact hlint_le.trans_lt hfin₂⟩
  refine ⟨hint₁, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae hnn₂),
    ofReal_integral_eq_lintegral_ofReal hint₁ hnn₁,
    ofReal_integral_eq_lintegral_ofReal hint₂ hnn₂]
  exact hlint_le

private lemma aemeasurable_pppContactPDF' (lam : ℝ) :
    AEMeasurable (pppContactPDF lam) (volume.restrict (Ioi 0)) := by
  refine ((measurable_deriv (pppContactCDF lam)).aemeasurable.mono_measure
    Measure.restrict_le_self).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact (hasDerivAt_pppContactCDF lam (mem_Ioi.mp hr)).deriv

private lemma ae_nonneg_pppContactPDF' {lam : ℝ} (hlam : 0 < lam) :
    0 ≤ᵐ[volume.restrict (Ioi 0)] pppContactPDF lam := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [pppContactPDF_def, ite_eq_left (mem_Ioi.mp hr).le]
  positivity [Real.pi_pos, mem_Ioi.mp hr]

private lemma support_Ioi_pppContactMeasure (lam : ℝ) :
    pppContactMeasure lam (Ioi 0)ᶜ = 0 := by
  rw [pppContactMeasure_def]; exact support_Ioi_of_withDensity

private lemma support_Ioi_mhcContactMeasure (lam : ℝ) :
    mhcContactMeasure lam (Ioi 0)ᶜ = 0 := by
  rw [mhcContactMeasure_def]; exact support_Ioi_of_withDensity

private lemma support_Ioi_triContactMeasure (lam : ℝ) :
    triContactMeasure lam (Ioi 0)ᶜ = 0 := by
  rw [triContactMeasure_def]; exact support_Ioi_of_withDensity

private lemma null_singleton_pppContactMeasure (lam c : ℝ) :
    pppContactMeasure lam {c} = 0 := by
  rw [pppContactMeasure_def]; exact null_singleton_of_withDensity c

private lemma null_singleton_mhcContactMeasure (lam c : ℝ) :
    mhcContactMeasure lam {c} = 0 := by
  rw [mhcContactMeasure_def]; exact null_singleton_of_withDensity c

private lemma null_singleton_triContactMeasure (lam c : ℝ) :
    triContactMeasure lam {c} = 0 := by
  rw [triContactMeasure_def]; exact null_singleton_of_withDensity c

private lemma pppContactMeasure_Ioc {lam : ℝ} (hlam : 0 < lam) {c : ℝ} (hc : 0 ≤ c) :
    pppContactMeasure lam (Ioc 0 c) = ENNReal.ofReal (pppContactCDF lam c) := by
  rw [pppContactMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self]
  have hint : IntegrableOn (pppContactPDF lam) (Ioc 0 c) :=
    (integrableOn_rpow_mul_pppContactPDF hlam (by norm_num : (-2 : ℝ) < 0)).mono_set
      Ioc_subset_Ioi_self |>.congr (ae_of_all _ fun x ↦ by simp)
  have hcont : ContinuousOn (pppContactCDF lam) (Icc 0 c) :=
    (by fun_prop : Continuous fun x : ℝ ↦ 1 - Real.exp (-lam * Real.pi * x ^ 2)).continuousOn.congr
      fun x hx ↦ by rw [pppContactCDF_def, ite_eq_left hx.1]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc hcont
    (fun x hx ↦ hasDerivAt_pppContactCDF lam hx.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mpr hint)
  have h0 : pppContactCDF lam 0 = 0 := by simp [pppContactCDF_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (ae_nonneg_pppContactPDF' hlam)),
    ← intervalIntegral.integral_of_le hc, hftc, h0, sub_zero]

private lemma mhcContactMeasure_Ioc {lam : ℝ} (hlam : 0 < lam) {c : ℝ} (hc : 0 ≤ c) :
    mhcContactMeasure lam (Ioc 0 c) = ENNReal.ofReal (mhcContactCDF lam c) := by
  rw [mhcContactMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self]
  have hint : IntegrableOn (mhcContactPDF lam) (Ioc 0 c) :=
    (integrableOn_rpow_mul_mhcContactPDF hlam (by norm_num : (-2 : ℝ) < 0)).mono_set
      Ioc_subset_Ioi_self |>.congr (ae_of_all _ fun x ↦ by simp)
  have hcont0 : ContinuousWithinAt (mhcContactCDF lam) (Ici 0) 0 := by
    have hlow : ∀ᶠ s in 𝓝[≥] (0 : ℝ), 0 ≤ mhcContactCDF lam s := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      have hppp0 : 0 ≤ pppContactCDF lam s := by
        rw [pppContactCDF_def, ite_eq_left hs, sub_nonneg, Real.exp_le_one_iff]
        have hsq : 0 ≤ lam * Real.pi * s ^ 2 := by positivity
        linarith
      exact hppp0.trans (pppContactCDF_le_mhcContactCDF hlam s)
    have hup : ∀ᶠ s in 𝓝[≥] (0 : ℝ),
        mhcContactCDF lam s ≤ 1 - Real.exp (-2 * Real.pi * (lam * s ^ 2)) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 ≤ s)
      have hmono := intervalIntegral.integral_mono_on hs
        (((continuousOn_id.mul (continuousOn_mhcThinning hlam)).mono
          fun _ (hu : _ ∈ Set.Icc 0 s) ↦ hu.1).intervalIntegrable_of_Icc (μ := volume) hs)
        ((continuous_id.mul continuous_const : Continuous fun u : ℝ ↦ u * (2 * lam))
          |>.intervalIntegrable 0 s)
        fun u hu ↦ mul_le_mul_of_nonneg_left (mhcThinning_lt_two_mul hlam u).le hu.1
      simp only [Pi.mul_apply, id_eq] at hmono
      rw [intervalIntegral.integral_mul_const, integral_id] at hmono
      have hhaz : mhcIntegralHazard lam s ≤ 2 * Real.pi * (lam * s ^ 2) := by
        rw [mhcIntegralHazard_def]
        exact (mul_le_mul_of_nonneg_left hmono (by positivity)).trans_eq (by ring)
      rw [mhcContactCDF_def, ite_eq_left hs, sub_le_sub_iff_left, Real.exp_le_exp]
      linarith
    have hlim : Tendsto (fun s : ℝ ↦ 1 - Real.exp (-2 * Real.pi * (lam * s ^ 2)))
        (𝓝[≥] 0) (𝓝 0) := by
      have hc0 : Continuous (fun s : ℝ ↦ 1 - Real.exp (-2 * Real.pi * (lam * s ^ 2))) := by
        fun_prop
      simpa using hc0.continuousWithinAt (s := Ici 0) (x := 0) |>.tendsto
    have h0 : mhcContactCDF lam 0 = 0 := by simp [mhcContactCDF_def, mhcIntegralHazard_def]
    simpa [ContinuousWithinAt, h0] using
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hlow hup
  have hcont : ContinuousOn (mhcContactCDF lam) (Icc 0 c) := fun x hx ↦ by
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · exact hcont0.mono Set.Icc_subset_Ici_self
    · exact (hasDerivAt_mhcContactCDF hlam hx_pos).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc hcont
    (fun x hx ↦ hasDerivAt_mhcContactCDF hlam hx.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hc).mpr hint)
  have h0 : mhcContactCDF lam 0 = 0 := by simp [mhcContactCDF_def, mhcIntegralHazard_def]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (ae_nonneg_mhcContactPDF hlam)),
    ← intervalIntegral.integral_of_le hc, hftc, h0, sub_zero]

private lemma triContactMeasure_Ioc {lam : ℝ} (hlam : 0 < lam) {c : ℝ} (hc : 0 ≤ c) :
    triContactMeasure lam (Ioc 0 c) = ENNReal.ofReal (triContactCDF lam c) := by
  rw [triContactMeasure_def, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioi, max_self]
  have hint : IntegrableOn (triContactPDF lam) (Ioc 0 c) :=
    (integrableOn_rpow_mul_triContactPDF hlam (by norm_num : (-2 : ℝ) < 0)).mono_set
      Ioc_subset_Ioi_self |>.congr (ae_of_all _ fun x ↦ by simp)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (ae_nonneg_triContactPDF hlam)),
    ← intervalIntegral.integral_of_le hc, ← triContactCDF_eq_integral_triContactPDF hlam c]

private lemma minEnergyRV_good_of_ae {N_m B L_o P_N η P_o α : ℝ} {ν : Measure (ℝ × ℝ)}
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hα : 0 ≤ α) (hν : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 ≤ y.2) :
    ∀ᵐ y ∂ν,
      (∀ r ∈ Ioi (0 : ℝ), 0 ≤ minEnergyRV N_m B L_o P_N η P_o α r y.1 y.2) ∧
        MonotoneOn (fun r ↦ minEnergyRV N_m B L_o P_N η P_o α r y.1 y.2) (Ioi 0) := by
  filter_upwards [hν] with y hy
  have hPIN : 0 < y.2 + P_N := by linarith
  exact ⟨fun r hr ↦ minEnergyRV_nonneg hNm.le hB hLo.le hy.1.le (mem_Ioi.mp hr).le hPIN.le hη.le,
    monotoneOn_minEnergyRV_r hNm hB hLo hPIN hη hPo hα hy.1⟩

/-! ### Unrestricted-QoS regularity ordering and intensity monotonicity -/

/-- Regularity ordering for unrestricted expected minimum energy (`TRI ≤ MHC`): for `0 < lam`,
`0 ≤ α`, positive hardware parameters, and any `SFinite` joint law `ν` for `(h, P_I)` with
`0 < h` and `0 ≤ P_I` a.e., integrability under `mhcContactMeasure lam` implies integrability
under `triContactMeasure lam` and `E_TRI[ε^*] ≤ E_MHC[ε^*]`. -/
theorem unrestricted_expected_energy_tri_le_mhc
    (N_m B L_o P_N η P_o lam α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hlam : 0 < lam) (hα : 0 ≤ α) {ν : Measure (ℝ × ℝ)} [SFinite ν]
    (hν : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 ≤ y.2)
    (hint_mhc : Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((mhcContactMeasure lam).prod ν)) :
    Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((triContactMeasure lam).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂((triContactMeasure lam).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure lam).prod ν) := by
  have := isProbabilityMeasure_triContactMeasure hlam
  have := isProbabilityMeasure_mhcContactMeasure hlam
  exact integral_prod_monotone_le_of_measure_Ioc_le
    (support_Ioi_triContactMeasure lam) (support_Ioi_mhcContactMeasure lam)
    (null_singleton_triContactMeasure lam) (null_singleton_mhcContactMeasure lam)
    (fun c hc ↦ by
      rw [mhcContactMeasure_Ioc hlam hc, triContactMeasure_Ioc hlam hc]
      exact ENNReal.ofReal_le_ofReal (mhcContactCDF_le_triContactCDF hlam c))
    (measurable_minEnergyRV N_m B L_o P_N η P_o α)
    (minEnergyRV_good_of_ae hNm hB hLo hPN hη hPo hα hν) hint_mhc

/-- Regularity ordering for unrestricted expected minimum energy (`MHC ≤ PPP`): for `0 < lam`,
`0 ≤ α`, positive hardware parameters, and any `SFinite` joint law `ν` for `(h, P_I)` with
`0 < h` and `0 ≤ P_I` a.e., integrability under `pppContactMeasure lam` implies integrability
under `mhcContactMeasure lam` and `E_MHC[ε^*] ≤ E_PPP[ε^*]`. -/
theorem unrestricted_expected_energy_mhc_le_ppp
    (N_m B L_o P_N η P_o lam α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hlam : 0 < lam) (hα : 0 ≤ α) {ν : Measure (ℝ × ℝ)} [SFinite ν]
    (hν : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 ≤ y.2)
    (hint_ppp : Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((pppContactMeasure lam).prod ν)) :
    Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((mhcContactMeasure lam).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂((mhcContactMeasure lam).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((pppContactMeasure lam).prod ν) := by
  have := isProbabilityMeasure_mhcContactMeasure hlam
  have := isProbabilityMeasure_pppContactMeasure hlam
  exact integral_prod_monotone_le_of_measure_Ioc_le
    (support_Ioi_mhcContactMeasure lam) (support_Ioi_pppContactMeasure lam)
    (null_singleton_mhcContactMeasure lam) (null_singleton_pppContactMeasure lam)
    (fun c hc ↦ by
      rw [pppContactMeasure_Ioc hlam hc, mhcContactMeasure_Ioc hlam hc]
      exact ENNReal.ofReal_le_ofReal (pppContactCDF_le_mhcContactCDF hlam c))
    (measurable_minEnergyRV N_m B L_o P_N η P_o α)
    (minEnergyRV_good_of_ae hNm hB hLo hPN hη hPo hα hν) hint_ppp

/-- Intensity anti-monotonicity of PPP unrestricted expected minimum energy: for `0 < lam₁ ≤ lam₂`,
`0 ≤ α`, positive hardware parameters, and any `SFinite` joint law `ν` for `(h, P_I)` with
`0 < h` and `0 ≤ P_I` a.e., integrability at `lam₁` implies integrability at `lam₂` and
`E_{PPP(lam₂)}[ε^*] ≤ E_{PPP(lam₁)}[ε^*]`. -/
theorem unrestricted_expected_energy_ppp_antitone_lam
    (N_m B L_o P_N η P_o lam₁ lam₂ α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hα : 0 ≤ α) {ν : Measure (ℝ × ℝ)} [SFinite ν]
    (hν : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 ≤ y.2)
    (hint₁ : Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((pppContactMeasure lam₁).prod ν)) :
    Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((pppContactMeasure lam₂).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂((pppContactMeasure lam₂).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((pppContactMeasure lam₁).prod ν) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  have := isProbabilityMeasure_pppContactMeasure hlam₁
  have := isProbabilityMeasure_pppContactMeasure hlam₂
  exact integral_prod_monotone_le_of_measure_Ioc_le
    (support_Ioi_pppContactMeasure lam₂) (support_Ioi_pppContactMeasure lam₁)
    (null_singleton_pppContactMeasure lam₂) (null_singleton_pppContactMeasure lam₁)
    (fun c hc ↦ by
      rw [pppContactMeasure_Ioc hlam₁ hc, pppContactMeasure_Ioc hlam₂ hc]
      exact ENNReal.ofReal_le_ofReal (pppContactCDF_mono_lam hlam c))
    (measurable_minEnergyRV N_m B L_o P_N η P_o α)
    (minEnergyRV_good_of_ae hNm hB hLo hPN hη hPo hα hν) hint₁

/-- Intensity anti-monotonicity of MHC unrestricted expected minimum energy: for `0 < lam₁ ≤ lam₂`,
`0 ≤ α`, positive hardware parameters, and any `SFinite` joint law `ν` for `(h, P_I)` with
`0 < h` and `0 ≤ P_I` a.e., integrability at `lam₁` implies integrability at `lam₂` and
`E_{MHC(lam₂)}[ε^*] ≤ E_{MHC(lam₁)}[ε^*]`. -/
theorem unrestricted_expected_energy_mhc_antitone_lam
    (N_m B L_o P_N η P_o lam₁ lam₂ α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hα : 0 ≤ α) {ν : Measure (ℝ × ℝ)} [SFinite ν]
    (hν : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 ≤ y.2)
    (hint₁ : Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((mhcContactMeasure lam₁).prod ν)) :
    Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((mhcContactMeasure lam₂).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂((mhcContactMeasure lam₂).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure lam₁).prod ν) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  have := isProbabilityMeasure_mhcContactMeasure hlam₁
  have := isProbabilityMeasure_mhcContactMeasure hlam₂
  exact integral_prod_monotone_le_of_measure_Ioc_le
    (support_Ioi_mhcContactMeasure lam₂) (support_Ioi_mhcContactMeasure lam₁)
    (null_singleton_mhcContactMeasure lam₂) (null_singleton_mhcContactMeasure lam₁)
    (fun c hc ↦ by
      rw [mhcContactMeasure_Ioc hlam₁ hc, mhcContactMeasure_Ioc hlam₂ hc]
      exact ENNReal.ofReal_le_ofReal (mhcContactCDF_mono_lam hlam₁ hlam c))
    (measurable_minEnergyRV N_m B L_o P_N η P_o α)
    (minEnergyRV_good_of_ae hNm hB hLo hPN hη hPo hα hν) hint₁

/-- Intensity anti-monotonicity of triangular-lattice unrestricted expected minimum energy: for
`0 < lam₁ ≤ lam₂`, `0 ≤ α`, positive hardware parameters, and any `SFinite` joint law `ν` for
`(h, P_I)` with `0 < h` and `0 ≤ P_I` a.e., integrability at `lam₁` implies integrability at `lam₂`
and `E_{TRI(lam₂)}[ε^*] ≤ E_{TRI(lam₁)}[ε^*]`. -/
theorem unrestricted_expected_energy_tri_antitone_lam
    (N_m B L_o P_N η P_o lam₁ lam₂ α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ ≤ lam₂) (hα : 0 ≤ α) {ν : Measure (ℝ × ℝ)} [SFinite ν]
    (hν : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 ≤ y.2)
    (hint₁ : Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((triContactMeasure lam₁).prod ν)) :
    Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((triContactMeasure lam₂).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
        ∂((triContactMeasure lam₂).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((triContactMeasure lam₁).prod ν) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans_le hlam
  have := isProbabilityMeasure_triContactMeasure hlam₁
  have := isProbabilityMeasure_triContactMeasure hlam₂
  exact integral_prod_monotone_le_of_measure_Ioc_le
    (support_Ioi_triContactMeasure lam₂) (support_Ioi_triContactMeasure lam₁)
    (null_singleton_triContactMeasure lam₂) (null_singleton_triContactMeasure lam₁)
    (fun c hc ↦ by
      rw [triContactMeasure_Ioc hlam₁ hc, triContactMeasure_Ioc hlam₂ hc]
      exact ENNReal.ofReal_le_ofReal (triContactCDF_mono_lam hlam₁ hlam c))
    (measurable_minEnergyRV N_m B L_o P_N η P_o α)
    (minEnergyRV_good_of_ae hNm hB hLo hPN hη hPo hα hν) hint₁

/-- Full unconditional regularity chain `TRI ≤ MHC ≤ PPP` for unrestricted expected minimum energy
under `gammaTwoFadingMeasure.prod (expMeasure 1)` for all `0 < lam`, `0 ≤ α`, and positive hardware
parameters. -/
theorem unrestricted_expected_energy_tri_le_mhc_le_ppp_gammaTwo_exp
    (N_m B L_o P_N η P_o lam α : ℝ)
    (hNm : 0 < N_m) (hB : 0 < B) (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hPo : 0 < P_o)
    (hlam : 0 < lam) (hα : 0 ≤ α) :
    let ν : Measure (ℝ × ℝ) := gammaTwoFadingMeasure.prod (ProbabilityTheory.expMeasure 1)
    Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((triContactMeasure lam).prod ν) ∧
      Integrable (fun x : ℝ × ℝ × ℝ ↦
        minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((mhcContactMeasure lam).prod ν) ∧
      Integrable (fun x : ℝ × ℝ × ℝ ↦
        minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((pppContactMeasure lam).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((triContactMeasure lam).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure lam).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure lam).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2
          ∂((pppContactMeasure lam).prod ν) := by
  intro ν
  have := isProbabilityMeasure_gammaTwoFadingMeasure
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hν_good : ∀ᵐ y ∂ν, 0 < y.1 ∧ 0 ≤ y.2 := by
    have h1 : ∀ᵐ y ∂ν, 0 < y.1 := by
      rw [ae_iff, show {y : ℝ × ℝ | ¬ 0 < y.1} = Prod.fst ⁻¹' (Ioi (0 : ℝ))ᶜ by rfl,
        ← Measure.map_apply measurable_fst measurableSet_Ioi.compl, Measure.map_fst_prod,
        measure_univ, one_smul]
      exact ae_iff.mp ae_pos_gammaTwoFadingMeasure
    have h2 : ∀ᵐ y ∂ν, 0 ≤ y.2 := by
      rw [ae_iff, show {y : ℝ × ℝ | ¬ 0 ≤ y.2} = Prod.snd ⁻¹' (Ici (0 : ℝ))ᶜ by rfl,
        ← Measure.map_apply measurable_snd measurableSet_Ici.compl, Measure.map_snd_prod,
        measure_univ, one_smul]
      exact ae_iff.mp ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le)
    exact h1.and h2
  have hint_ppp : Integrable (fun x : ℝ × ℝ × ℝ ↦
      minEnergyRV N_m B L_o P_N η P_o α x.1 x.2.1 x.2.2) ((pppContactMeasure lam).prod ν) := by
    have hw := cellularProductLaw_restricted_expected_energy N_m B L_o P_N η P_o 1
      (shannonTimeOnAir N_m B 1 + 1) lam α hNm hB hLo hPN hη hPo one_pos
      (by linarith) hlam (by linarith)
    simpa [cellularProductLaw_def, pppContactMeasure_def, ν] using hw.2.2.1
  have hmhc := unrestricted_expected_energy_mhc_le_ppp N_m B L_o P_N η P_o lam α
    hNm hB hLo hPN hη hPo hlam hα hν_good hint_ppp
  have htri := unrestricted_expected_energy_tri_le_mhc N_m B L_o P_N η P_o lam α
    hNm hB hLo hPN hη hPo hlam hα hν_good hmhc.1
  exact ⟨htri.1, hmhc.1, hint_ppp, htri.2, hmhc.2⟩

/-! ### Restricted-QoS regularity ordering and strict intensity anti-monotonicity -/

private lemma restricted_expected_energy_product_eq {μ ν_h ν_I : Measure ℝ}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν_h] [IsProbabilityMeasure ν_I]
    (L_o P_N η P_o γ_o T_m α : ℝ) (hsupp : μ (Ioi 0)ᶜ = 0)
    (hmom_int : Integrable (fun r : ℝ ↦ r ^ α) μ)
    (hint_h : Integrable (fun h : ℝ ↦ h⁻¹) ν_h)
    (hint_I : Integrable (fun p : ℝ ↦ p) ν_I) :
    Integrable (fun x : ℝ × ℝ × ℝ ↦
      restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2) (μ.prod (ν_h.prod ν_I)) ∧
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂(μ.prod (ν_h.prod ν_I)) =
        (η * (∫ r : ℝ, r ^ α ∂μ) / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) *
          ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m := by
  let P := μ.prod (ν_h.prod ν_I)
  have hr_m : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.1) P := measurable_fst.aemeasurable
  have hh_m : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.2.1) P :=
    (measurable_fst.comp measurable_snd).aemeasurable
  have hPI_m : AEMeasurable (fun x : ℝ × ℝ × ℝ ↦ x.2.2) P :=
    (measurable_snd.comp measurable_snd).aemeasurable
  have hmap_r : P.map (fun x : ℝ × ℝ × ℝ ↦ x.1) = μ := by
    rw [show (fun x : ℝ × ℝ × ℝ ↦ x.1) = Prod.fst by rfl, Measure.map_fst_prod, measure_univ,
      one_smul]
  have hmap_h : P.map (fun x : ℝ × ℝ × ℝ ↦ x.2.1) = ν_h := by
    rw [show (fun x : ℝ × ℝ × ℝ ↦ x.2.1) = Prod.fst ∘ Prod.snd by rfl,
      ← Measure.map_map measurable_fst measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_fst_prod, measure_univ, one_smul]
  have hmap_I : P.map (fun x : ℝ × ℝ × ℝ ↦ x.2.2) = ν_I := by
    rw [show (fun x : ℝ × ℝ × ℝ ↦ x.2.2) = Prod.snd ∘ Prod.snd by rfl,
      ← Measure.map_map measurable_snd measurable_snd, Measure.map_snd_prod, measure_univ,
      one_smul, Measure.map_snd_prod, measure_univ, one_smul]
  have hr_nn : ∀ᵐ x ∂P, 0 ≤ x.1 := by
    rw [ae_iff, show {x : ℝ × ℝ × ℝ | ¬ 0 ≤ x.1} = Prod.fst ⁻¹' (Ici (0 : ℝ))ᶜ by rfl,
      ← Measure.map_apply measurable_fst measurableSet_Ici.compl, hmap_r]
    exact measure_mono_null
      (show (Ici (0 : ℝ))ᶜ ⊆ (Ioi (0 : ℝ))ᶜ from fun r hr h0 ↦ hr (mem_Ioi.mp h0).le) hsupp
  have hind₁ : IndepFun (fun x : ℝ × ℝ × ℝ ↦ x.1) (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.2.2)) P :=
    indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hind₂ : IndepFun (fun x : ℝ × ℝ × ℝ ↦ x.2.1) (fun x : ℝ × ℝ × ℝ ↦ x.2.2) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hh_m hPI_m).mpr ?_
    rw [hmap_h, hmap_I, show (fun x : ℝ × ℝ × ℝ ↦ (x.2.1, x.2.2)) = Prod.snd by rfl,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hint_r : Integrable (fun x : ℝ × ℝ × ℝ ↦ x.1 ^ α) P :=
    (integrable_map_measure (measurable_id.pow_const α).aestronglyMeasurable hr_m).mp
      (by rwa [hmap_r])
  have hint_h' : Integrable (fun x : ℝ × ℝ × ℝ ↦ (x.2.1)⁻¹) P :=
    (integrable_map_measure measurable_inv.aestronglyMeasurable hh_m).mp (by rwa [hmap_h])
  have hint_I' : Integrable (fun x : ℝ × ℝ × ℝ ↦ x.2.2) P :=
    (integrable_map_measure measurable_id.aestronglyMeasurable hPI_m).mp (by rwa [hmap_I])
  have hfac := restricted_expected_energy_factorization_of_indepFun L_o P_N η P_o γ_o T_m α
    hr_m hh_m hPI_m hr_nn hind₁ hind₂ hint_r hint_h' hint_I'
  have hr_eq : ∫ x : ℝ × ℝ × ℝ, x.1 ^ α ∂P = ∫ r : ℝ, r ^ α ∂μ := by
    calc ∫ x : ℝ × ℝ × ℝ, x.1 ^ α ∂P
        = ∫ r : ℝ, r ^ α ∂(P.map (fun x : ℝ × ℝ × ℝ ↦ x.1)) :=
          (integral_map hr_m (measurable_id.pow_const α).aestronglyMeasurable).symm
      _ = ∫ r : ℝ, r ^ α ∂μ := by rw [hmap_r]
  have hh_eq : ∫ x : ℝ × ℝ × ℝ, (x.2.1)⁻¹ ∂P = ∫ h : ℝ, h⁻¹ ∂ν_h := by
    calc ∫ x : ℝ × ℝ × ℝ, (x.2.1)⁻¹ ∂P
        = ∫ h : ℝ, h⁻¹ ∂(P.map (fun x : ℝ × ℝ × ℝ ↦ x.2.1)) :=
          (integral_map hh_m measurable_inv.aestronglyMeasurable).symm
      _ = ∫ h : ℝ, h⁻¹ ∂ν_h := by rw [hmap_h]
  have hI_eq : ∫ x : ℝ × ℝ × ℝ, x.2.2 ∂P = ∫ p : ℝ, p ∂ν_I := by
    calc ∫ x : ℝ × ℝ × ℝ, x.2.2 ∂P
        = ∫ p : ℝ, p ∂(P.map (fun x : ℝ × ℝ × ℝ ↦ x.2.2)) :=
          (integral_map hPI_m measurable_id.aestronglyMeasurable).symm
      _ = ∫ p : ℝ, p ∂ν_I := by rw [hmap_I]
  rw [hr_eq, hh_eq, hI_eq] at hfac
  exact hfac

private lemma moment_eq_pppContactMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α) :
    Integrable (fun r : ℝ ↦ r ^ α) (pppContactMeasure lam) ∧
      ∫ r : ℝ, r ^ α ∂(pppContactMeasure lam) =
        ∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam r := by
  have hf_m := aemeasurable_pppContactPDF' lam
  have hf_nn := ae_nonneg_pppContactPDF' hlam
  refine ⟨?_, ?_⟩
  · rw [pppContactMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_m hf_nn]
    exact (integrableOn_rpow_mul_pppContactPDF hlam hα).congr (ae_of_all _ fun r ↦ mul_comm _ _)
  · rw [pppContactMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hf_m hf_nn]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [smul_eq_mul, mul_comm]

private lemma moment_eq_mhcContactMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α) :
    Integrable (fun r : ℝ ↦ r ^ α) (mhcContactMeasure lam) ∧
      ∫ r : ℝ, r ^ α ∂(mhcContactMeasure lam) =
        ∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam r := by
  have hf_m := aemeasurable_mhcContactPDF hlam
  have hf_nn := ae_nonneg_mhcContactPDF hlam
  refine ⟨?_, ?_⟩
  · rw [mhcContactMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_m hf_nn]
    exact (integrableOn_rpow_mul_mhcContactPDF hlam hα).congr (ae_of_all _ fun r ↦ mul_comm _ _)
  · rw [mhcContactMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hf_m hf_nn]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [smul_eq_mul, mul_comm]

private lemma moment_eq_triContactMeasure {lam α : ℝ} (hlam : 0 < lam) (hα : -2 < α) :
    Integrable (fun r : ℝ ↦ r ^ α) (triContactMeasure lam) ∧
      ∫ r : ℝ, r ^ α ∂(triContactMeasure lam) =
        ∫ r in Ioi (0 : ℝ), r ^ α * triContactPDF lam r := by
  have hf_m := aemeasurable_triContactPDF hlam
  have hf_nn := ae_nonneg_triContactPDF hlam
  refine ⟨?_, ?_⟩
  · rw [triContactMeasure_def, TauCeti.Probability.integrable_withDensity_ofReal_iff hf_m hf_nn]
    exact (integrableOn_rpow_mul_triContactPDF hlam hα).congr (ae_of_all _ fun r ↦ mul_comm _ _)
  · rw [triContactMeasure_def, TauCeti.Probability.integral_withDensity_ofReal hf_m hf_nn]
    exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by rw [smul_eq_mul, mul_comm]

/-- Regularity ordering for restricted-QoS expected energy (`TRI ≤ MHC ≤ PPP`) on product
probability laws `(contactMeasure lam).prod (ν_h.prod ν_I)` with `0 < lam`, `0 < α`,
nonnegative `η, P_N, γ_o, T_m`, `0 < L_o`, and `0 ≤ h`, `0 ≤ P_I` a.e. -/
theorem restricted_expected_energy_tri_le_mhc_le_ppp
    (L_o P_N η P_o γ_o T_m lam α : ℝ)
    (hLo : 0 < L_o) (hPN : 0 ≤ P_N) (hη : 0 ≤ η) (hγo : 0 ≤ γ_o) (hTm : 0 ≤ T_m)
    (hlam : 0 < lam) (hα : 0 < α) {ν_h ν_I : Measure ℝ}
    [IsProbabilityMeasure ν_h] [IsProbabilityMeasure ν_I]
    (hν_h : ∀ᵐ h ∂ν_h, 0 ≤ h) (hν_I : ∀ᵐ p ∂ν_I, 0 ≤ p)
    (hint_h : Integrable (fun h : ℝ ↦ h⁻¹) ν_h) (hint_I : Integrable (fun p : ℝ ↦ p) ν_I) :
    ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((triContactMeasure lam).prod (ν_h.prod ν_I)) ≤
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((mhcContactMeasure lam).prod (ν_h.prod ν_I)) ∧
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((mhcContactMeasure lam).prod (ν_h.prod ν_I)) ≤
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
          ∂((pppContactMeasure lam).prod (ν_h.prod ν_I)) := by
  have := isProbabilityMeasure_triContactMeasure hlam
  have := isProbabilityMeasure_mhcContactMeasure hlam
  have := isProbabilityMeasure_pppContactMeasure hlam
  obtain ⟨htri_int, htri_mom⟩ :=
    moment_eq_triContactMeasure (lam := lam) (α := α) hlam (by linarith)
  obtain ⟨hmhc_int, hmhc_mom⟩ :=
    moment_eq_mhcContactMeasure (lam := lam) (α := α) hlam (by linarith)
  obtain ⟨hppp_int, hppp_mom⟩ :=
    moment_eq_pppContactMeasure (lam := lam) (α := α) hlam (by linarith)
  have htri_eq := (restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
    (support_Ioi_triContactMeasure lam) htri_int hint_h hint_I).2
  have hmhc_eq := (restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
    (support_Ioi_mhcContactMeasure lam) hmhc_int hint_h hint_I).2
  have hppp_eq := (restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
    (support_Ioi_pppContactMeasure lam) hppp_int hint_h hint_I).2
  have hh_nn : 0 ≤ ∫ h : ℝ, h⁻¹ ∂ν_h :=
    integral_nonneg_of_ae (hν_h.mono fun _ hh ↦ inv_nonneg.mpr hh)
  have hI_nn : 0 ≤ ∫ p : ℝ, p ∂ν_I := integral_nonneg_of_ae hν_I
  have hpref_nn : 0 ≤ η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m := by
    have hPIN_nn : 0 ≤ (∫ p : ℝ, p ∂ν_I) + P_N := add_nonneg hI_nn hPN
    positivity
  have hlin : ∀ a b : ℝ, a ≤ b →
      (η * a / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m ≤
        (η * b / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m :=
    fun a b hab ↦ by
      have h1 : (η * a / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) *
          T_m = (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) * a +
            P_o * T_m := by ring
      have h2 : (η * b / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) *
          T_m = (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) * b +
            P_o * T_m := by ring
      rw [h1, h2]; exact add_le_add (mul_le_mul_of_nonneg_left hab hpref_nn) le_rfl
  rw [htri_eq, hmhc_eq, hppp_eq, htri_mom, hmhc_mom, hppp_mom]
  exact ⟨hlin _ _ (tri_moment_le_mhc_moment hlam hα),
    hlin _ _ (mhc_moment_le_ppp_moment hlam hα)⟩

private lemma integral_inv_pos_of_ae_pos {ν_h : Measure ℝ} [IsProbabilityMeasure ν_h]
    (hν_h : ∀ᵐ h ∂ν_h, 0 < h) (hint_h : Integrable (fun h : ℝ ↦ h⁻¹) ν_h) :
    0 < ∫ h : ℝ, h⁻¹ ∂ν_h := by
  rw [integral_pos_iff_support_of_nonneg_ae (hν_h.mono fun _ hh ↦ inv_nonneg.mpr hh.le) hint_h,
    pos_iff_ne_zero]
  intro hzero
  have hfalse : ∀ᵐ h ∂ν_h, False := by
    filter_upwards [hν_h, ae_iff.mpr (by simpa [Function.support] using hzero)] with h hh h0
    exact hh.ne' h0
  exact absurd (ae_iff.mp hfalse) (by simp)

/-- Strict intensity anti-monotonicity of PPP restricted-QoS expected energy for `0 < lam₁ < lam₂`,
`0 < α`, positive parameters (`η, L_o, P_N, γ_o, T_m > 0`), `0 < h` a.e., and `0 ≤ P_I` a.e. -/
theorem restricted_expected_energy_ppp_strictAnti_lam
    (L_o P_N η P_o γ_o T_m lam₁ lam₂ α : ℝ)
    (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hγo : 0 < γ_o) (hTm : 0 < T_m)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hα : 0 < α) {ν_h ν_I : Measure ℝ}
    [IsProbabilityMeasure ν_h] [IsProbabilityMeasure ν_I]
    (hν_h : ∀ᵐ h ∂ν_h, 0 < h) (hν_I : ∀ᵐ p ∂ν_I, 0 ≤ p)
    (hint_h : Integrable (fun h : ℝ ↦ h⁻¹) ν_h) (hint_I : Integrable (fun p : ℝ ↦ p) ν_I) :
    ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((pppContactMeasure lam₂).prod (ν_h.prod ν_I)) <
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((pppContactMeasure lam₁).prod (ν_h.prod ν_I)) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  have := isProbabilityMeasure_pppContactMeasure hlam₁
  have := isProbabilityMeasure_pppContactMeasure hlam₂
  obtain ⟨hint₁, hmom₁⟩ :=
    moment_eq_pppContactMeasure (lam := lam₁) (α := α) hlam₁ (by linarith)
  obtain ⟨hint₂, hmom₂⟩ :=
    moment_eq_pppContactMeasure (lam := lam₂) (α := α) hlam₂ (by linarith)
  rw [(restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
      (support_Ioi_pppContactMeasure lam₂) hint₂ hint_h hint_I).2,
    (restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
      (support_Ioi_pppContactMeasure lam₁) hint₁ hint_h hint_I).2, hmom₁, hmom₂]
  have hh_pos := integral_inv_pos_of_ae_pos hν_h hint_h
  have hI_nn : 0 ≤ ∫ p : ℝ, p ∂ν_I := integral_nonneg_of_ae hν_I
  have hPIN : 0 < (∫ p : ℝ, p ∂ν_I) + P_N := by linarith
  have hpref : 0 < η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m := by
    positivity
  have h1 : (η * (∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam₂ r) / L_o *
        (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m =
      (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) *
        (∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam₂ r) + P_o * T_m := by ring
  have h2 : (η * (∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam₁ r) / L_o *
        (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m =
      (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) *
        (∫ r in Ioi (0 : ℝ), r ^ α * pppContactPDF lam₁ r) + P_o * T_m := by ring
  rw [h1, h2]
  linarith [mul_lt_mul_of_pos_left (ppp_moment_strictAnti_lam hlam₁ hlam hα) hpref]

/-- Strict intensity anti-monotonicity of MHC restricted-QoS expected energy for `0 < lam₁ < lam₂`,
`0 < α`, positive parameters (`η, L_o, P_N, γ_o, T_m > 0`), `0 < h` a.e., and `0 ≤ P_I` a.e. -/
theorem restricted_expected_energy_mhc_strictAnti_lam
    (L_o P_N η P_o γ_o T_m lam₁ lam₂ α : ℝ)
    (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hγo : 0 < γ_o) (hTm : 0 < T_m)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hα : 0 < α) {ν_h ν_I : Measure ℝ}
    [IsProbabilityMeasure ν_h] [IsProbabilityMeasure ν_I]
    (hν_h : ∀ᵐ h ∂ν_h, 0 < h) (hν_I : ∀ᵐ p ∂ν_I, 0 ≤ p)
    (hint_h : Integrable (fun h : ℝ ↦ h⁻¹) ν_h) (hint_I : Integrable (fun p : ℝ ↦ p) ν_I) :
    ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((mhcContactMeasure lam₂).prod (ν_h.prod ν_I)) <
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((mhcContactMeasure lam₁).prod (ν_h.prod ν_I)) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  have := isProbabilityMeasure_mhcContactMeasure hlam₁
  have := isProbabilityMeasure_mhcContactMeasure hlam₂
  obtain ⟨hint₁, hmom₁⟩ :=
    moment_eq_mhcContactMeasure (lam := lam₁) (α := α) hlam₁ (by linarith)
  obtain ⟨hint₂, hmom₂⟩ :=
    moment_eq_mhcContactMeasure (lam := lam₂) (α := α) hlam₂ (by linarith)
  rw [(restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
      (support_Ioi_mhcContactMeasure lam₂) hint₂ hint_h hint_I).2,
    (restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
      (support_Ioi_mhcContactMeasure lam₁) hint₁ hint_h hint_I).2, hmom₁, hmom₂]
  have hh_pos := integral_inv_pos_of_ae_pos hν_h hint_h
  have hI_nn : 0 ≤ ∫ p : ℝ, p ∂ν_I := integral_nonneg_of_ae hν_I
  have hPIN : 0 < (∫ p : ℝ, p ∂ν_I) + P_N := by linarith
  have hpref : 0 < η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m := by
    positivity
  have h1 : (η * (∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam₂ r) / L_o *
        (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m =
      (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) *
        (∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam₂ r) + P_o * T_m := by ring
  have h2 : (η * (∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam₁ r) / L_o *
        (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m =
      (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) *
        (∫ r in Ioi (0 : ℝ), r ^ α * mhcContactPDF lam₁ r) + P_o * T_m := by ring
  rw [h1, h2]
  linarith [mul_lt_mul_of_pos_left (mhc_moment_strictAnti_lam hlam₁ hlam hα) hpref]

/-- Strict intensity anti-monotonicity of triangular-lattice restricted-QoS expected energy for
`0 < lam₁ < lam₂`, `0 < α`, positive parameters (`η, L_o, P_N, γ_o, T_m > 0`), `0 < h` a.e., and
`0 ≤ P_I` a.e. -/
theorem restricted_expected_energy_tri_strictAnti_lam
    (L_o P_N η P_o γ_o T_m lam₁ lam₂ α : ℝ)
    (hLo : 0 < L_o) (hPN : 0 < P_N) (hη : 0 < η) (hγo : 0 < γ_o) (hTm : 0 < T_m)
    (hlam₁ : 0 < lam₁) (hlam : lam₁ < lam₂) (hα : 0 < α) {ν_h ν_I : Measure ℝ}
    [IsProbabilityMeasure ν_h] [IsProbabilityMeasure ν_I]
    (hν_h : ∀ᵐ h ∂ν_h, 0 < h) (hν_I : ∀ᵐ p ∂ν_I, 0 ≤ p)
    (hint_h : Integrable (fun h : ℝ ↦ h⁻¹) ν_h) (hint_I : Integrable (fun p : ℝ ↦ p) ν_I) :
    ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((triContactMeasure lam₂).prod (ν_h.prod ν_I)) <
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N η P_o γ_o T_m α x.1 x.2.1 x.2.2
        ∂((triContactMeasure lam₁).prod (ν_h.prod ν_I)) := by
  have hlam₂ : 0 < lam₂ := hlam₁.trans hlam
  have := isProbabilityMeasure_triContactMeasure hlam₁
  have := isProbabilityMeasure_triContactMeasure hlam₂
  obtain ⟨hint₁, hmom₁⟩ :=
    moment_eq_triContactMeasure (lam := lam₁) (α := α) hlam₁ (by linarith)
  obtain ⟨hint₂, hmom₂⟩ :=
    moment_eq_triContactMeasure (lam := lam₂) (α := α) hlam₂ (by linarith)
  rw [(restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
      (support_Ioi_triContactMeasure lam₂) hint₂ hint_h hint_I).2,
    (restricted_expected_energy_product_eq L_o P_N η P_o γ_o T_m α
      (support_Ioi_triContactMeasure lam₁) hint₁ hint_h hint_I).2, hmom₁, hmom₂]
  have hh_pos := integral_inv_pos_of_ae_pos hν_h hint_h
  have hI_nn : 0 ≤ ∫ p : ℝ, p ∂ν_I := integral_nonneg_of_ae hν_I
  have hPIN : 0 < (∫ p : ℝ, p ∂ν_I) + P_N := by linarith
  have hpref : 0 < η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m := by
    positivity
  have h1 : (η * (∫ r in Ioi (0 : ℝ), r ^ α * triContactPDF lam₂ r) / L_o *
        (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m =
      (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) *
        (∫ r in Ioi (0 : ℝ), r ^ α * triContactPDF lam₂ r) + P_o * T_m := by ring
  have h2 : (η * (∫ r in Ioi (0 : ℝ), r ^ α * triContactPDF lam₁ r) / L_o *
        (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o + P_o) * T_m =
      (η / L_o * (∫ h : ℝ, h⁻¹ ∂ν_h) * ((∫ p : ℝ, p ∂ν_I) + P_N) * γ_o * T_m) *
        (∫ r in Ioi (0 : ℝ), r ^ α * triContactPDF lam₁ r) + P_o * T_m := by ring
  rw [h1, h2]
  linarith [mul_lt_mul_of_pos_left (tri_moment_strictAnti_lam hlam₁ hlam hα) hpref]

/-- Joint non-vacuity witness for regularity ordering (`TRI ≤ MHC ≤ PPP`) and intensity
monotonicity (`lam = 1` vs `lam = 2`) in both unrestricted and restricted QoS regimes using
Table 1 parameters under `gammaTwoFadingMeasure.prod (expMeasure 1)`. -/
theorem regularity_comparison_joint_witness :
    let ν : Measure (ℝ × ℝ) := gammaTwoFadingMeasure.prod (ProbabilityTheory.expMeasure 1)
    let L_o : ℝ := 10 ^ (-26 / 10 : ℝ)
    let P_N : ℝ := 10 ^ (-117 / 10 : ℝ)
    let T_m : ℝ := shannonTimeOnAir 144 125000 1 + 1
    let α : ℝ := 368 / 100
    (∫ x : ℝ × ℝ × ℝ, minEnergyRV 144 125000 L_o P_N 4 (21 / 100) α x.1 x.2.1 x.2.2
        ∂((triContactMeasure 1).prod ν) ≤
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV 144 125000 L_o P_N 4 (21 / 100) α x.1 x.2.1 x.2.2
        ∂((mhcContactMeasure 1).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, minEnergyRV 144 125000 L_o P_N 4 (21 / 100) α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure 1).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, minEnergyRV 144 125000 L_o P_N 4 (21 / 100) α x.1 x.2.1 x.2.2
          ∂((pppContactMeasure 1).prod ν)) ∧
      (∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((triContactMeasure 1).prod ν) ≤
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure 1).prod ν) ∧
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
            ∂((mhcContactMeasure 1).prod ν) ≤
          ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
            ∂((pppContactMeasure 1).prod ν)) ∧
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((pppContactMeasure 2).prod ν) <
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((pppContactMeasure 1).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure 2).prod ν) <
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((mhcContactMeasure 1).prod ν) ∧
      ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((triContactMeasure 2).prod ν) <
        ∫ x : ℝ × ℝ × ℝ, restrictedEnergyRV L_o P_N 4 (21 / 100) 1 T_m α x.1 x.2.1 x.2.2
          ∂((triContactMeasure 1).prod ν) := by
  have := isProbabilityMeasure_gammaTwoFadingMeasure
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  have hLo : (0 : ℝ) < 10 ^ (-26 / 10 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hPN : (0 : ℝ) < 10 ^ (-117 / 10 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hTm : (0 : ℝ) < shannonTimeOnAir 144 125000 1 + 1 := by
    have := shannonTimeOnAir_pos (by norm_num : (0 : ℝ) < 144) (by norm_num : (0 : ℝ) < 125000)
      one_pos
    linarith
  have hu := unrestricted_expected_energy_tri_le_mhc_le_ppp_gammaTwo_exp 144 125000
    (10 ^ (-26 / 10 : ℝ)) (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100) 1 (368 / 100)
    (by norm_num) (by norm_num) hLo hPN (by norm_num) (by norm_num) one_pos (by norm_num)
  have hint_h := integrable_inv_gammaTwoFadingMeasure
  have hint_I : Integrable (fun p : ℝ ↦ p) (ProbabilityTheory.expMeasure 1) :=
    (TauCeti.Probability.integrable_pow_expMeasure one_pos 1).congr (ae_of_all _ fun y ↦ pow_one y)
  have hh_pos := ae_pos_gammaTwoFadingMeasure
  have hI_nn : ∀ᵐ p ∂(ProbabilityTheory.expMeasure 1), 0 ≤ p :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ hx.le
  have hr := restricted_expected_energy_tri_le_mhc_le_ppp (10 ^ (-26 / 10 : ℝ))
    (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100) 1 (shannonTimeOnAir 144 125000 1 + 1) 1 (368 / 100)
    hLo hPN.le (by norm_num) (by norm_num) hTm.le one_pos (by norm_num)
    (hh_pos.mono fun _ hx ↦ hx.le) hI_nn hint_h hint_I
  have hppp_lam := restricted_expected_energy_ppp_strictAnti_lam (10 ^ (-26 / 10 : ℝ))
    (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100) 1 (shannonTimeOnAir 144 125000 1 + 1) 1 2 (368 / 100)
    hLo hPN (by norm_num) (by norm_num) hTm one_pos (by norm_num) (by norm_num)
    hh_pos hI_nn hint_h hint_I
  have hmhc_lam := restricted_expected_energy_mhc_strictAnti_lam (10 ^ (-26 / 10 : ℝ))
    (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100) 1 (shannonTimeOnAir 144 125000 1 + 1) 1 2 (368 / 100)
    hLo hPN (by norm_num) (by norm_num) hTm one_pos (by norm_num) (by norm_num)
    hh_pos hI_nn hint_h hint_I
  have htri_lam := restricted_expected_energy_tri_strictAnti_lam (10 ^ (-26 / 10 : ℝ))
    (10 ^ (-117 / 10 : ℝ)) 4 (21 / 100) 1 (shannonTimeOnAir 144 125000 1 + 1) 1 2 (368 / 100)
    hLo hPN (by norm_num) (by norm_num) hTm one_pos (by norm_num) (by norm_num)
    hh_pos hI_nn hint_h hint_I
  exact ⟨⟨hu.2.2.2.1, hu.2.2.2.2⟩, hr, hppp_lam, hmhc_lam, htri_lam⟩

end

end

end Papers.arxiv_2106_06008
