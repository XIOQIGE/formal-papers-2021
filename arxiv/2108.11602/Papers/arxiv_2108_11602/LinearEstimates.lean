module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Augusto Del Zotto, "Enhanced Dissipation
   and Transition Threshold for the Poiseuille Flow in a Periodic Strip", arXiv:2108.11602,
   https://arxiv.org/abs/2108.11602, DOI: https://doi.org/10.1137/21m1444011. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_11602.DuhamelMinkowski
public import Papers.arxiv_2108_11602.StripEnergyBridge
public import Papers.arxiv_2108_11602.StripHypocoercivity

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries

/-!
# Additional Linear Estimates and Inhomogeneous Duhamel Bounds

Section 3 linear semigroup estimates (`Lemma 3.1` and `Remark 3.2`) and Section 4 mild Duhamel
formula with inhomogeneous $\partial_x$ $L^1_t L^2_x$ and Biot–Savart $L^2_t L^\infty_x$ bounds
under standard Lean axioms (`arXiv:2108.11602`).

## Main declarations

- Section 3 linear estimates (Lemma 3.1 and Remark 3.2):
  `lemma_3_1_primastima`, `norm_stripPartialX_poiseuilleSemigroup_le_inv_sq`, `linearDxConst`,
  `norm_stripPartialX_poiseuilleSemigroup_le_min`, `lemma_3_1_secondastima`,
  `bandFirstConst`, `bandSecondConst`,
  `integral_stripPairLinfty_streamGrad_projModeL2_sq_le_first`,
  `integral_stripPairLinfty_streamGrad_projModeL2_sq_le_second`, `linearLinftyConst`,
  `lemma_3_1_terzastima`, `lemma_3_1`, `remark_3_2_harmonic_diverges`
- Section 4 mild Duhamel formula and inhomogeneous estimates:
  `duhamelMild`, `duhamelMild_def`, `duhamelMild_zero`, `projNonzeroL2_duhamelMild`,
  `duhamelMild_add`, `norm_duhamelMild_projNonzeroL2_le`, `duhamelMild_dx_L1_le`,
  `duhamelMild_streamGrad_L2_Linfty_le`, `duhamelConstK`, `duhamelMild_ineq_nonlinear`

## Source correspondence

- Lemma 3.1 `\label{main lemma}` `\eqref{primastima}`–`\eqref{terzastima}` (ll. 348–456):
  `lemma_3_1_primastima`, `lemma_3_1_secondastima`, `lemma_3_1_terzastima`, `lemma_3_1`
- Remark 3.2 (ll. 457–459): `remark_3_2_harmonic_diverges`
- Duhamel formula `(474)`–`(478)` (ll. 472–479): `duhamelMild`, `duhamelMild_zero`,
  `projNonzeroL2_duhamelMild`, `duhamelMild_add`
- Inhomogeneous linear estimates `(498)`, `(505)`, `\eqref{ineq nonlinear}` `(511)` (ll. 480–513):
  `norm_duhamelMild_projNonzeroL2_le`, `duhamelMild_dx_L1_le`,
  `duhamelMild_streamGrad_L2_Linfty_le`, `duhamelMild_ineq_nonlinear`
-/

public noncomputable section

namespace Papers.arxiv_2108_11602

open MeasureTheory Filter Set
open scoped Topology ENNReal

/-! ### Private Continuity, Measurability, Hölder, and Closedness Helpers -/

private lemma continuous_poiseuilleSemigroup_uncurry (ν : ℝ) (hν : 0 < ν) :
    Continuous (fun p : ℝ × StripL2 ↦
      (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator p.1 p.2) := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  rw [Metric.continuous_iff]
  intro ⟨τ₀, x₀⟩ ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.continuous_iff.mp (S.continuous_realOperator_apply x₀) τ₀ (ε / 2) (half_pos hε)
  refine ⟨min δ₁ (ε / 2), lt_min hδ₁_pos (half_pos hε), fun ⟨τ, x⟩ hdist ↦ ?_⟩
  rw [Prod.dist_eq, max_lt_iff] at hdist
  have h1 := hδ₁ τ (lt_of_lt_of_le hdist.1 (min_le_left _ _))
  have h2 : ‖S.realOperator τ x - S.realOperator τ x₀‖ ≤ ‖x - x₀‖ := by
    rw [← map_sub]; exact norm_poiseuilleSemigroup_le ν hν τ (x - x₀)
  have h3 : ‖x - x₀‖ < ε / 2 := by
    simpa [dist_eq_norm] using lt_of_lt_of_le hdist.2 (min_le_right _ _)
  rw [dist_eq_norm] at h1 ⊢
  calc ‖S.realOperator τ x - S.realOperator τ₀ x₀‖
      ≤ ‖S.realOperator τ x - S.realOperator τ x₀‖ +
          ‖S.realOperator τ x₀ - S.realOperator τ₀ x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h2 h3) h1
    _ = ε := add_halves ε

private lemma continuous_poiseuilleSemigroup_orbit (ν : ℝ) (hν : 0 < ν) (g : StripL2) :
    Continuous (fun t : ℝ ↦
      (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) :=
  (continuous_poiseuilleSemigroup_uncurry ν hν).comp (continuous_id.prodMk continuous_const)

private lemma measurable_stripPairLinfty_streamGrad :
    Measurable (fun x : StripL2 ↦ stripPairLinfty (stripStreamDx x) (stripStreamDy x)) :=
  measurable_stripPairLinfty.comp
    (stripStreamDx.continuous.prodMk stripStreamDy.continuous).measurable

private def stripPartialXCutoff (N : ℕ) : StripL2 →L[ℝ] StripL2 :=
  ∑ k ∈ Finset.range N,
    (embedModePosCLM (k + 1)).comp
      (((Complex.I * ((k + 1 : ℕ) : ℂ)) • ContinuousLinearMap.id ℝ ModeL2).comp
        (stripModeCLM ((k + 1 : ℕ) : ℤ)))

private lemma tendsto_stripPartialXCutoff {f : StripL2} (hf : MemStripH1x f) :
    Tendsto (fun N : ℕ ↦ stripPartialXCutoff N f) atTop (𝓝 (stripPartialX f)) := by
  have hsum : HasSum (fun k : ℕ ↦ stripPartialX (projModeL2 (k + 1) f)) (stripPartialX f) := by
    have h0 := hasSum_projModeL2_succ (stripPartialX f)
    rw [projNonzeroL2_stripPartialX] at h0
    exact h0.congr_fun fun k ↦ (projModeL2_stripPartialX hf (k + 1)).symm
  have happ : ∀ N, stripPartialXCutoff N f =
      ∑ k ∈ Finset.range N, stripPartialX (projModeL2 (k + 1) f) := fun N ↦ by
    simp only [stripPartialXCutoff, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      stripPartialX_projModeL2]
  simpa only [happ] using hsum.tendsto_sum_nat

private lemma aestronglyMeasurable_stripPartialX_comp {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {u : α → StripL2} (hu : AEStronglyMeasurable u μ)
    (hh1x : ∀ᵐ a ∂μ, MemStripH1x (u a)) :
    AEStronglyMeasurable (fun a ↦ stripPartialX (u a)) μ :=
  aestronglyMeasurable_of_tendsto_ae atTop
    (fun N ↦ (stripPartialXCutoff N).continuous.comp_aestronglyMeasurable hu)
    (hh1x.mono fun _ ha ↦ tendsto_stripPartialXCutoff ha)

private lemma memStripH1x_and_stripPartialX_integral_Ioc {t : ℝ} {v : ℝ → StripL2}
    (hv : IntegrableOn v (Set.Ioc 0 t) volume)
    (hh1x : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), MemStripH1x (v s))
    (hdx : IntegrableOn (fun s ↦ stripPartialX (v s)) (Set.Ioc 0 t) volume) :
    MemStripH1x (∫ s in Set.Ioc 0 t, v s) ∧
      stripPartialX (∫ s in Set.Ioc 0 t, v s) = ∫ s in Set.Ioc 0 t, stripPartialX (v s) := by
  set I : StripL2 := ∫ s in Set.Ioc 0 t, v s
  set J : StripL2 := ∫ s in Set.Ioc 0 t, stripPartialX (v s)
  have hmode : ∀ j : ℤ, stripModeCLM j J = (Complex.I * (j : ℂ)) • stripModeCLM j I := fun j ↦ by
    have h2 : (fun s ↦ stripModeCLM j (stripPartialX (v s))) =ᵐ[volume.restrict (Set.Ioc 0 t)]
        (fun s ↦ (Complex.I * (j : ℂ)) • stripModeCLM j (v s)) :=
      hh1x.mono fun _ hs ↦ stripModeCLM_stripPartialX hs j
    let L : ModeL2 →L[ℝ] ModeL2 := (Complex.I * (j : ℂ)) • ContinuousLinearMap.id ℝ ModeL2
    have h3 : ∫ s in Set.Ioc 0 t, (Complex.I * (j : ℂ)) • stripModeCLM j (v s) =
        (Complex.I * (j : ℂ)) • ∫ s in Set.Ioc 0 t, stripModeCLM j (v s) :=
      L.integral_comp_comm ((stripModeCLM j).integrable_comp hv)
    rw [((stripModeCLM j).integral_comp_comm hdx).symm, integral_congr_ae h2, h3,
      (stripModeCLM j).integral_comp_comm hv]
  have hI : MemStripH1x I := memStripH1x_iff.mpr <|
    (summable_norm_stripModeCLM_sq J).congr fun j ↦ by
      rw [hmode j, norm_smul, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow,
        sq_abs]
  exact ⟨hI, stripL2_ext_modes fun j ↦ by rw [stripModeCLM_stripPartialX hI j, hmode j]⟩

private lemma stripPairLinfty_add_le (u₁ u₂ v₁ v₂ : StripL2) :
    stripPairLinfty (u₁ + v₁) (u₂ + v₂) ≤ stripPairLinfty u₁ u₂ + stripPairLinfty v₁ v₂ := by
  rw [stripPairLinfty_def, stripPairLinfty_def, stripPairLinfty_def]
  have hae : ∀ᵐ z ∂(volume : Measure PeriodicStrip),
      ‖Real.sqrt ((u₁ + v₁) z ^ 2 + (u₂ + v₂) z ^ 2)‖ ≤
        ‖Real.sqrt (u₁ z ^ 2 + u₂ z ^ 2) + Real.sqrt (v₁ z ^ 2 + v₂ z ^ 2)‖ := by
    filter_upwards [Lp.coeFn_add u₁ v₁, Lp.coeFn_add u₂ v₂] with z h1 h2
    have hnn : 0 ≤ Real.sqrt (u₁ z ^ 2 + u₂ z ^ 2) + Real.sqrt (v₁ z ^ 2 + v₂ z ^ 2) :=
      add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [h1, h2, Pi.add_apply, Pi.add_apply, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg hnn]
    refine (sq_le_sq₀ (Real.sqrt_nonneg _) hnn).mp ?_
    rw [Real.sq_sqrt (by positivity), add_sq (Real.sqrt _), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    have hcs : u₁ z * v₁ z + u₂ z * v₂ z ≤
        Real.sqrt (u₁ z ^ 2 + u₂ z ^ 2) * Real.sqrt (v₁ z ^ 2 + v₂ z ^ 2) := by
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (u₁ z * v₂ z - u₂ z * v₁ z)])
    nlinarith
  exact (eLpNorm_mono_ae (Real.continuous_sqrt.comp_aestronglyMeasurable
    (((Lp.aestronglyMeasurable (u₁ + v₁)).pow 2).add
      ((Lp.aestronglyMeasurable (u₂ + v₂)).pow 2))) hae).trans (eLpNorm_add_le le_top)

private lemma integrableOn_poiseuilleSemigroup_sub (ν : ℝ) (hν : 0 < ν) {f : ℝ → StripL2} {t : ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    IntegrableOn
      (fun s : ℝ ↦ (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator
        (t - s) (f s))
      (Set.Ioc 0 t) volume :=
  hf.norm.mono'
    ((continuous_poiseuilleSemigroup_uncurry ν hν).comp_aestronglyMeasurable
      ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hf.1))
    (Eventually.of_forall fun _ ↦ norm_poiseuilleSemigroup_le ν hν _ _)

private lemma ae_Ioc_lt (t : ℝ) : ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t), s < t := by
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact (ae_restrict_mem measurableSet_Ioo).mono fun _ hs ↦ hs.2

private lemma lintegral_Ioc_ite_lt {T s : ℝ} (hs : s ∈ Set.Ioc 0 T) (h : ℝ → ℝ≥0∞) :
    ∫⁻ t in Set.Ioc 0 T, (if s < t then h t else 0) = ∫⁻ t in Set.Ioc s T, h t := by
  rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
  refine lintegral_congr fun t ↦ ?_
  by_cases ht : t ∈ Set.Ioc s T
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.Ioc_subset_Ioc_left hs.1.le ht),
      ite_eq_left_iff.mpr fun h ↦ (h ht.1).elim]
  · rw [Set.indicator_of_notMem ht]
    by_cases ht0 : t ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem ht0, ite_eq_right_iff.mpr fun hlt ↦ (ht ⟨hlt, ht0.2⟩).elim]
    · rw [Set.indicator_of_notMem ht0]

private lemma integral_rpow_mul_rpow_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {u v : α → ℝ}
    (hu_nn : ∀ a, 0 ≤ u a) (hv_nn : ∀ a, 0 ≤ v a) (hu : Integrable u μ) (hv : Integrable v μ) :
    Integrable (fun a ↦ u a ^ (1 / p) * v a ^ (1 / q)) μ ∧
    ∫ a, u a ^ (1 / p) * v a ^ (1 / q) ∂μ ≤
      (∫ a, u a ∂μ) ^ (1 / p) * (∫ a, v a ∂μ) ^ (1 / q) := by
  have hp_pos : 0 < p := hpq.pos
  have hq_pos : 0 < q := hpq.symm.pos
  have hu_p : AEStronglyMeasurable (fun a ↦ u a ^ (1 / p)) μ :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hu.1
  have hv_q : AEStronglyMeasurable (fun a ↦ v a ^ (1 / q)) μ :=
    (Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable hv.1
  have hprod_nn : ∀ a, 0 ≤ u a ^ (1 / p) * v a ^ (1 / q) := fun a ↦
    mul_nonneg (Real.rpow_nonneg (hu_nn a) _) (Real.rpow_nonneg (hv_nn a) _)
  have hlint : ∫⁻ a, ENNReal.ofReal (u a ^ (1 / p) * v a ^ (1 / q)) ∂μ ≤
      ENNReal.ofReal ((∫ a, u a ∂μ) ^ (1 / p) * (∫ a, v a ∂μ) ^ (1 / q)) := by
    have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
      (f := fun a ↦ ENNReal.ofReal (u a ^ (1 / p)))
      (g := fun a ↦ ENNReal.ofReal (v a ^ (1 / q)))
      (ENNReal.measurable_ofReal.comp_aemeasurable hu_p.aemeasurable)
      (ENNReal.measurable_ofReal.comp_aemeasurable hv_q.aemeasurable)
    have hpow : ∀ (r : ℝ) (_ : 0 < r) (w : α → ℝ) (_ : ∀ a, 0 ≤ w a) (a : α),
        ENNReal.ofReal (w a ^ (1 / r)) ^ r = ENNReal.ofReal (w a) := fun r hr w hw a ↦ by
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hw a) _) hr.le,
        ← Real.rpow_mul (hw a), one_div_mul_cancel hr.ne', Real.rpow_one]
    simp_rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hu_nn _) _)]
    simp_rw [Pi.mul_apply, hpow p hp_pos u hu_nn, hpow q hq_pos v hv_nn] at hhold
    rw [← ofReal_integral_eq_lintegral_ofReal hu (Eventually.of_forall hu_nn),
      ← ofReal_integral_eq_lintegral_ofReal hv (Eventually.of_forall hv_nn),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hu_nn) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg hv_nn) (by positivity),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg hu_nn) _)] at hhold
    exact hhold
  have hint : Integrable (fun a ↦ u a ^ (1 / p) * v a ^ (1 / q)) μ :=
    ⟨hu_p.mul hv_q, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hprod_nn)]
      exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.rpow_nonneg (integral_nonneg hu_nn) _)
      (Real.rpow_nonneg (integral_nonneg hv_nn) _)),
    ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hprod_nn)]
  exact hlint

private lemma sqrt_integral_add_sq_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {A B : α → ℝ} (hA_nn : ∀ a, 0 ≤ A a) (hB_nn : ∀ a, 0 ≤ B a)
    (hA : Integrable (fun a ↦ A a ^ 2) μ) (hB : Integrable (fun a ↦ B a ^ 2) μ) :
    Integrable (fun a ↦ (A a + B a) ^ 2) μ ∧
    Real.sqrt (∫ a, (A a + B a) ^ 2 ∂μ) ≤
      Real.sqrt (∫ a, A a ^ 2 ∂μ) + Real.sqrt (∫ a, B a ^ 2 ∂μ) := by
  have hcs := integral_rpow_mul_rpow_le Real.HolderConjugate.two_two
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) hA hB
  have hsimp : ∀ a, (A a ^ 2) ^ (1 / (2 : ℝ)) * (B a ^ 2) ^ (1 / (2 : ℝ)) = A a * B a := fun a ↦ by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sqrt_sq (hA_nn a), Real.sqrt_sq (hB_nn a)]
  simp_rw [hsimp] at hcs
  have h12 : Integrable (fun a ↦ A a ^ 2 + 2 * (A a * B a)) μ := hA.add (hcs.1.const_mul 2)
  have hfun : (fun a ↦ (A a + B a) ^ 2) = fun a ↦ (A a ^ 2 + 2 * (A a * B a)) + B a ^ 2 := by
    ext a; ring
  refine ⟨hfun ▸ h12.add hB, (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp ?_⟩
  rw [Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _), add_sq,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _),
    hfun, integral_add h12 hB, integral_add hA (hcs.1.const_mul 2), integral_const_mul]
  have hcs' : ∫ a, A a * B a ∂μ ≤ Real.sqrt (∫ a, A a ^ 2 ∂μ) * Real.sqrt (∫ a, B a ^ 2 ∂μ) := by
    simpa only [← Real.sqrt_eq_rpow] using hcs.2
  linarith

private lemma aestronglyMeasurable_setIntegral_Ioc_left {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {K : ℝ × ℝ → E}
    (hK : AEStronglyMeasurable K
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T)))) :
    AEStronglyMeasurable (fun t ↦ ∫ s in Set.Ioc 0 t, K (t, s))
      (volume.restrict (Set.Ioc 0 T)) := by
  refine (hK.indicator
    (measurableSet_le measurable_snd measurable_fst)).integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  by_cases hs : s ∈ Set.Ioc 0 t
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (Set.Ioc_subset_Ioc_right ht.2 hs),
      Set.indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from hs.2)]
  · rw [Set.indicator_of_notMem hs]
    by_cases hs0 : s ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem hs0, Set.indicator_of_notMem
        (show (t, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from fun hle ↦ hs ⟨hs0.1, hle⟩)]
    · rw [Set.indicator_of_notMem hs0]

private lemma aestronglyMeasurable_setIntegral_Ioc_right {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {K : ℝ × ℝ → E}
    (hK : AEStronglyMeasurable K
      ((volume.restrict (Set.Ioc 0 T)).prod (volume.restrict (Set.Ioc 0 T)))) :
    AEStronglyMeasurable (fun s ↦ ∫ t in Set.Ioc s T, K (t, s))
      (volume.restrict (Set.Ioc 0 T)) := by
  refine (hK.prod_swap.indicator
    (measurableSet_lt measurable_fst measurable_snd)).integral_prod_right'.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  by_cases ht : t ∈ Set.Ioc s T
  · rw [Set.indicator_of_mem ht, Set.indicator_of_mem (Set.Ioc_subset_Ioc_left hs.1.le ht),
      Set.indicator_of_mem (show (s, t) ∈ {p : ℝ × ℝ | p.1 < p.2} from ht.1)]; rfl
  · rw [Set.indicator_of_notMem ht]
    by_cases ht0 : t ∈ Set.Ioc 0 T
    · rw [Set.indicator_of_mem ht0, Set.indicator_of_notMem
        (show (s, t) ∉ {p : ℝ × ℝ | p.1 < p.2} from fun hlt ↦ ht ⟨hlt, ht0.2⟩)]
    · rw [Set.indicator_of_notMem ht0]

/-! ### 1. Section 3 Linear Estimates (Lemma 3.1 and Remark 3.2) -/

/-- Lemma 3.1, first estimate: global gradient energy bound for the linearized Poiseuille
semigroup. -/
theorem lemma_3_1_primastima (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) (g : StripL2) :
    ∫ t in (0 : ℝ)..T, stripGradNormSq
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g) ≤
      (1 / 2) * ν⁻¹ * ‖g‖ ^ 2 := by
  calc _ ≤ (2 * ν)⁻¹ * ‖g‖ ^ 2 := integral_stripGradNormSq_poiseuilleSemigroup_le ν hν hT g
    _ = (1 / 2) * ν⁻¹ * ‖g‖ ^ 2 := by rw [mul_inv]; ring

/-- Pointwise enhanced-dissipation horizontal derivative bound
$\|\partial_x e^{\mathcal{L}_\nu t} g\|_{L^2} \le C (\nu t^2)^{-1} \|\mathbb{P}_{\neq} g\|_{L^2}$
for $t > 0$. -/
theorem norm_stripPartialX_poiseuilleSemigroup_le_inv_sq (ν : ℝ) (hν : 0 < ν) {t : ℝ}
    (ht : 0 < t) (g : StripL2) :
    ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ≤
      (4 * modeHypoConstC0 / (modeHypoConstc0 ^ 2 * Real.exp 2)) * (ν * t ^ 2)⁻¹ *
        ‖projNonzeroL2 g‖ := by
  have hc0 := modeHypoConstc0_pos; have hC0 := modeHypoConstC0_pos
  set K : ℝ := (4 * modeHypoConstC0 / (modeHypoConstc0 ^ 2 * Real.exp 2)) * (ν * t ^ 2)⁻¹
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hx := memStripH1x_poiseuilleSemigroup ν hν ht g
  rw [mul_pow, norm_stripPartialX_sq hx, norm_stripL2_sq_eq_tsum (projNonzeroL2 g)]
  have hmode : ∀ j : ℤ,
      (j : ℝ) ^ 2 * ‖stripModeCLM j
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2 ≤
        K ^ 2 * ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2 := by
    intro j
    by_cases hj : j = 0
    · subst hj
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    · rw [stripModeCLM_poiseuilleSemigroup, stripModeCLM_projNonzeroL2,
        ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
      set x : ℝ := (1 / 2) * modeHypoConstc0 * Real.sqrt ν * Real.sqrt |(j : ℝ)| * t
      have hsq : ‖(modePoiseuilleSemigroup ν hν j).toStronglyContinuousSemigroup.realOperator t
          (stripModeCLM j g)‖ ^ 2 ≤
          modeHypoConstC0 ^ 2 * Real.exp (-4 * x) * ‖stripModeCLM j g‖ ^ 2 := by
        refine ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
          (norm_modePoiseuilleSemigroup_le_enhanced_exp_const ν hν j ht.le
            (stripModeCLM j g))).trans_eq ?_
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; congr 3; dsimp only [x]; push_cast; ring
      have hx4 : x ^ 4 * Real.exp (-4 * x) ≤ Real.exp (-4) := by
        have hx_exp : x * Real.exp (-x) ≤ Real.exp (-1) :=
          (mul_le_mul_of_nonneg_right
            (show x ≤ Real.exp (x - 1) by linarith [Real.add_one_le_exp (x - 1)])
            (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)
        have hpow : x ^ 4 * Real.exp (-4 * x) = (x * Real.exp (-x)) ^ 4 := by
          conv_rhs => rw [mul_pow, ← Real.exp_nat_mul]
          congr 2; push_cast; ring
        rw [hpow]
        exact (pow_le_pow_left₀ (by positivity) hx_exp 4).trans_eq
          (by rw [← Real.exp_nat_mul]; norm_num)
      have hx4_eq : x ^ 4 = (modeHypoConstc0 ^ 4 / 16) * ν ^ 2 * (j : ℝ) ^ 2 * t ^ 4 := by
        have hν2 : Real.sqrt ν ^ 4 = ν ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hν.le]
        have hj2 : Real.sqrt |(j : ℝ)| ^ 4 = (j : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (abs_nonneg _), sq_abs]
        calc x ^ 4 = (modeHypoConstc0 ^ 4 / 16) * Real.sqrt ν ^ 4 * Real.sqrt |(j : ℝ)| ^ 4 *
              t ^ 4 := by dsimp only [x]; ring
          _ = _ := by rw [hν2, hj2]
      have hfactor : (j : ℝ) ^ 2 * modeHypoConstC0 ^ 2 * Real.exp (-4 * x) ≤ K ^ 2 := by
        have hexp4 : Real.exp (-4) = ((Real.exp 2) ^ 2)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; norm_num
        have hden : modeHypoConstc0 ^ 4 * ν ^ 2 * t ^ 4 ≠ 0 := by positivity
        have hscale : (j : ℝ) ^ 2 * Real.exp (-4 * x) =
            (16 / (modeHypoConstc0 ^ 4 * ν ^ 2 * t ^ 4)) * (x ^ 4 * Real.exp (-4 * x)) := by
          rw [hx4_eq]; field_simp [hden]
        calc _ = modeHypoConstC0 ^ 2 * ((j : ℝ) ^ 2 * Real.exp (-4 * x)) := by ring
          _ ≤ modeHypoConstC0 ^ 2 *
                ((16 / (modeHypoConstc0 ^ 4 * ν ^ 2 * t ^ 4)) * Real.exp (-4)) := by
              rw [hscale]; exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hx4 (by positivity)) (sq_nonneg _)
          _ = K ^ 2 := by
              dsimp only [K]; rw [hexp4, mul_pow, div_pow, mul_pow, inv_pow, mul_pow]
              field_simp; ring
      calc _ ≤ ((j : ℝ) ^ 2 * modeHypoConstC0 ^ 2 * Real.exp (-4 * x)) * ‖stripModeCLM j g‖ ^ 2 :=
            (mul_le_mul_of_nonneg_left hsq (sq_nonneg _)).trans_eq (by ring)
        _ ≤ K ^ 2 * ‖stripModeCLM j g‖ ^ 2 := mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
  have htsum : (∑' j : ℤ, (j : ℝ) ^ 2 *
        ‖stripModeCLM j
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ^ 2) ≤
      K ^ 2 * ∑' j : ℤ, ‖stripModeCLM j (projNonzeroL2 g)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (memStripH1x_iff.mp hx).tsum_le_tsum hmode
      ((summable_norm_stripModeCLM_sq (projNonzeroL2 g)).mul_left _)
  exact (mul_le_mul_of_nonneg_left htsum Real.two_pi_pos.le).trans_eq (by ring)

/-- Explicit universal constant in the combined pointwise $\partial_x$ smoothing bound. -/
def linearDxConst : ℝ :=
  max ((Real.sqrt (2 * Real.exp 1))⁻¹)
    (4 * modeHypoConstC0 / (modeHypoConstc0 ^ 2 * Real.exp 2))

/-- Definitional formula for `linearDxConst`. -/
lemma linearDxConst_def :
    linearDxConst =
      max ((Real.sqrt (2 * Real.exp 1))⁻¹)
        (4 * modeHypoConstC0 / (modeHypoConstc0 ^ 2 * Real.exp 2)) := by rfl

/-- Positivity of `linearDxConst`. -/
theorem linearDxConst_pos : 0 < linearDxConst :=
  linearDxConst_def ▸ lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Combined pointwise horizontal derivative bound:
$\|\partial_x e^{\mathcal{L}_\nu t} g\|_{L^2} \le C \min((\nu t)^{-1/2}, (\nu t^2)^{-1})
\|\mathbb{P}_{\neq} g\|_{L^2}$ for $t > 0$. -/
theorem norm_stripPartialX_poiseuilleSemigroup_le_min (ν : ℝ) (hν : 0 < ν) {t : ℝ} (ht : 0 < t)
    (g : StripL2) :
    ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ≤
      linearDxConst * min ((Real.sqrt (ν * t))⁻¹) ((ν * t ^ 2)⁻¹) * ‖projNonzeroL2 g‖ := by
  rw [mul_min_of_nonneg _ _ linearDxConst_pos.le, min_mul_of_nonneg _ _ (norm_nonneg _)]
  refine le_min ?_ ?_
  · have h1 := norm_stripPartialX_poiseuilleSemigroup_le_inv_sqrt ν hν ht g
    rw [show 2 * Real.exp 1 * ν * t = (2 * Real.exp 1) * (ν * t) by ring,
      Real.sqrt_mul (by positivity), mul_inv] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (norm_nonneg _))
  · exact (norm_stripPartialX_poiseuilleSemigroup_le_inv_sq ν hν ht g).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg _))

/-- Lemma 3.1, second estimate: $L^1_t L^2_x$ horizontal derivative bound
$\int_0^T \|\partial_x e^{\mathcal{L}_\nu t} g\|_{L^2}\,dt \le C \nu^{-2/3}
\|\mathbb{P}_{\neq} g\|_{L^2}$. -/
theorem lemma_3_1_secondastima (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) (g : StripL2) :
    IntervalIntegrable
      (fun t : ℝ ↦ ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖)
      volume 0 T ∧
    ∫ t in (0 : ℝ)..T, ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖ ≤
      (3 * linearDxConst) * ν ^ (-(2 : ℝ) / 3) * ‖projNonzeroL2 g‖ := by
  have hmin := integral_min_inv_sqrt_inv_sq_le hν hT
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖)
      (volume.restrict (Set.Ioc 0 T)) :=
    (aestronglyMeasurable_stripPartialX_comp
      (continuous_poiseuilleSemigroup_orbit ν hν g).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
        memStripH1x_poiseuilleSemigroup ν hν ht.1 g)).norm
  have hmaj : IntegrableOn
      (fun t : ℝ ↦ linearDxConst * min ((Real.sqrt (ν * t))⁻¹) ((ν * t ^ 2)⁻¹) *
        ‖projNonzeroL2 g‖) (Set.Ioc 0 T) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hmin.1).const_mul
      linearDxConst).mul_const ‖projNonzeroL2 g‖
  have hint_on : IntegrableOn
      (fun t : ℝ ↦ ‖stripPartialX
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)‖)
      (Set.Ioc 0 T) volume :=
    hmaj.mono' hmeas ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact norm_stripPartialX_poiseuilleSemigroup_le_min ν hν ht.1 g)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_on, ?_⟩
  rw [intervalIntegral.integral_of_le hT]
  calc _ ≤ ∫ t in Set.Ioc 0 T, linearDxConst * min ((Real.sqrt (ν * t))⁻¹) ((ν * t ^ 2)⁻¹) *
          ‖projNonzeroL2 g‖ :=
        setIntegral_mono_on hint_on hmaj measurableSet_Ioc fun t ht ↦
          norm_stripPartialX_poiseuilleSemigroup_le_min ν hν ht.1 g
    _ = linearDxConst * (∫ t in (0 : ℝ)..T, min ((Real.sqrt (ν * t))⁻¹) ((ν * t ^ 2)⁻¹)) *
          ‖projNonzeroL2 g‖ := by
        rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const_mul]
    _ ≤ linearDxConst * (3 * ν ^ (-(2 : ℝ) / 3)) * ‖projNonzeroL2 g‖ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmin.2 linearDxConst_pos.le) (norm_nonneg _)
    _ = (3 * linearDxConst) * ν ^ (-(2 : ℝ) / 3) * ‖projNonzeroL2 g‖ := by ring

private lemma hypoGamma_fortieth_pos : 0 < hypoGamma (1 / 40) := by
  rw [hypoGamma_def]; positivity

private lemma norm_streamGrad_projModeL2_poiseuilleSemigroup_sq_le_min (ν : ℝ) (hν : 0 < ν)
    {k : ℕ} (hk : k ≠ 0) {t : ℝ} (ht : 0 < t) (g : StripL2) :
    ‖stripStreamDx
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
          (projModeL2 k g))‖ ^ 2 +
      ‖stripStreamDy
        ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
          (projModeL2 k g))‖ ^ 2 ≤
      max 1 (2 / hypoGamma (1 / 40)) * ((k : ℝ) ^ 2)⁻¹ *
        min (1 : ℝ) ((ν * t ^ 3)⁻¹) * ‖projModeL2 k g‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have hM_nn : 0 ≤ max (1 : ℝ) (2 / hypoGamma (1 / 40)) := le_trans zero_le_one (le_max_left _ _)
  rw [mul_min_of_nonneg _ _ (by positivity), min_mul_of_nonneg _ _ (sq_nonneg _)]
  refine le_min ?_ ?_
  · have h1 := mul_sq_norm_stripStreamGrad_projModeL2_le k
      ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t g)
    rw [← poiseuilleSemigroup_projModeL2] at h1
    have h2 : ‖(poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
        (projModeL2 k g)‖ ^ 2 ≤ ‖projModeL2 k g‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (norm_poiseuilleSemigroup_le ν hν t _)
    have h3 : ‖stripStreamDx
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g))‖ ^ 2 +
        ‖stripStreamDy
          ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g))‖ ^ 2 ≤ ((k : ℝ) ^ 2)⁻¹ * ‖projModeL2 k g‖ ^ 2 := by
      rw [← inv_mul_cancel_left₀ (sq_pos_of_pos hk_pos).ne' (_ + _)]
      exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    have hle1 : (1 : ℝ) ≤ max 1 (2 / hypoGamma (1 / 40)) := le_max_left _ _
    have hnn : 0 ≤ ((k : ℝ) ^ 2)⁻¹ * ‖projModeL2 k g‖ ^ 2 := by positivity
    exact h3.trans (by rw [mul_one]; nlinarith)
  · have hvel := norm_stripVelNonzero_projModeL2_poiseuilleSemigroup_sq_le
      (by norm_num : (0 : ℝ) < 1 / 40) (by norm_num : (1 : ℝ) / 40 < 1 / 36) hν hk ht g
    rw [norm_stripVelNonzero_sq_eq_streamGrad_sq,
      show 2 / (hypoGamma (1 / 40) * ν * (k : ℝ) ^ 2 * t ^ 3) =
        (2 / hypoGamma (1 / 40)) * ((k : ℝ) ^ 2)⁻¹ * (ν * t ^ 3)⁻¹ by
        have hγ := hypoGamma_fortieth_pos.ne'; field_simp] at hvel
    exact hvel.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
        (by positivity)) (sq_nonneg _))

/-- Explicit universal constant for the first single-band $L^2_t L^\infty_x$ Biot–Savart bound. -/
def bandFirstConst : ℝ := (6 / Real.pi) * Real.sqrt (max 1 (2 / hypoGamma (1 / 40)))

/-- Definitional formula for `bandFirstConst`. -/
lemma bandFirstConst_def :
    bandFirstConst = (6 / Real.pi) * Real.sqrt (max 1 (2 / hypoGamma (1 / 40))) := by rfl

/-- Positivity of `bandFirstConst`. -/
theorem bandFirstConst_pos : 0 < bandFirstConst := by
  rw [bandFirstConst_def]
  have hM : 0 < max (1 : ℝ) (2 / hypoGamma (1 / 40)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- First single-band $L^2_t L^\infty_x$ Biot–Savart bound:
$\int_0^T \|\nabla \Delta^{-1} e^{\mathcal{L}_\nu t} \mathbb{P}_k g\|_{L^\infty}^2\,dt \le
C k^{-1} \nu^{-1/3} \|\mathbb{P}_k g\|_{L^2}^2$. -/
theorem integral_stripPairLinfty_streamGrad_projModeL2_sq_le_first (ν : ℝ) (hν : 0 < ν)
    {k : ℕ} (hk : k ≠ 0) {T : ℝ} (hT : 0 ≤ T) (g : StripL2) :
    IntervalIntegrable
      (fun t : ℝ ↦
        (stripPairLinfty
          (stripStreamDx ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g)))
          (stripStreamDy ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g)))).toReal ^ 2)
      volume 0 T ∧
    ∫ t in (0 : ℝ)..T,
        (stripPairLinfty
          (stripStreamDx ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g)))
          (stripStreamDy ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g)))).toReal ^ 2 ≤
      bandFirstConst * (k : ℝ)⁻¹ * ν ^ (-(1 : ℝ) / 3) * ‖projModeL2 k g‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  set S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  set M : ℝ := max 1 (2 / hypoGamma (1 / 40))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ψ : ℝ → ℝ := fun t ↦ (stripPairLinfty (stripStreamDx (S.realOperator t (projModeL2 k g)))
    (stripStreamDy (S.realOperator t (projModeL2 k g)))).toReal ^ 2
  have hpt : ∀ t : ℝ, 0 < t → ψ t ≤ (2 / Real.pi) * Real.sqrt M * (k : ℝ)⁻¹ *
      min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2)) * ‖projModeL2 k g‖ ^ 2 := fun t ht ↦ by
    have hgn := stripPairLinfty_streamGrad_projModeL2_sq_le hk (S.realOperator t g)
    rw [← poiseuilleSemigroup_projModeL2] at hgn
    have hsqrt_min : Real.sqrt (min (1 : ℝ) ((ν * t ^ 3)⁻¹)) =
        min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2)) := by
      rw [Monotone.map_min (fun _ _ h ↦ Real.sqrt_le_sqrt h), Real.sqrt_one, Real.sqrt_inv,
        Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]; norm_num
    have hsqrt_grad :
        Real.sqrt (‖stripStreamDx (S.realOperator t (projModeL2 k g))‖ ^ 2 +
          ‖stripStreamDy (S.realOperator t (projModeL2 k g))‖ ^ 2) ≤
        Real.sqrt M * (k : ℝ)⁻¹ * min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2)) *
          ‖projModeL2 k g‖ := by
      refine (Real.sqrt_le_sqrt
        (norm_streamGrad_projModeL2_poiseuilleSemigroup_sq_le_min ν hν hk ht g)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_mul hM_pos.le,
        Real.sqrt_inv, Real.sqrt_sq hk_pos.le, Real.sqrt_sq (norm_nonneg _), hsqrt_min]
    exact (hgn.trans (mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_grad (by positivity))
      (norm_poiseuilleSemigroup_le ν hν t _) (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have hmeas : AEStronglyMeasurable ψ (volume.restrict (Set.Ioc 0 T)) :=
    ((ENNReal.measurable_toReal.comp (measurable_stripPairLinfty_streamGrad.comp
      (continuous_poiseuilleSemigroup_orbit ν hν (projModeL2 k g)).measurable)).pow_const 2
      ).aestronglyMeasurable
  have hmin := integral_min_one_inv_sqrt_cube_le hν hT
  have hmaj : IntegrableOn (fun t : ℝ ↦ (2 / Real.pi) * Real.sqrt M * (k : ℝ)⁻¹ *
      min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2)) * ‖projModeL2 k g‖ ^ 2) (Set.Ioc 0 T) volume :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hmin.1).const_mul
      ((2 / Real.pi) * Real.sqrt M * (k : ℝ)⁻¹)).mul_const (‖projModeL2 k g‖ ^ 2)
  have hint_on : IntegrableOn ψ (Set.Ioc 0 T) volume :=
    hmaj.mono' hmeas ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt t ht.1)
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_on, ?_⟩
  rw [intervalIntegral.integral_of_le hT]
  calc _ ≤ ∫ t in Set.Ioc 0 T, (2 / Real.pi) * Real.sqrt M * (k : ℝ)⁻¹ *
          min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2)) * ‖projModeL2 k g‖ ^ 2 :=
        setIntegral_mono_on hint_on hmaj measurableSet_Ioc fun t ht ↦ hpt t ht.1
    _ = (2 / Real.pi) * Real.sqrt M * (k : ℝ)⁻¹ *
          (∫ t in (0 : ℝ)..T, min (1 : ℝ) ((ν * t ^ 3) ^ (-(1 : ℝ) / 2))) *
          ‖projModeL2 k g‖ ^ 2 := by
        rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_mul_const,
          intervalIntegral.integral_const_mul]
    _ ≤ (2 / Real.pi) * Real.sqrt M * (k : ℝ)⁻¹ * (3 * ν ^ (-(1 : ℝ) / 3)) *
          ‖projModeL2 k g‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmin.2 (by positivity)) (sq_nonneg _)
    _ = bandFirstConst * (k : ℝ)⁻¹ * ν ^ (-(1 : ℝ) / 3) * ‖projModeL2 k g‖ ^ 2 := by
        rw [bandFirstConst_def]; ring

/-- Explicit universal constant for the second single-band $L^2_t L^\infty_x$ Biot–Savart bound. -/
def bandSecondConst : ℝ :=
  (2 / Real.pi) * (max 1 (2 / hypoGamma (1 / 40)) * (3 / 2)) ^ ((3 : ℝ) / 4) *
    (1 / 2 : ℝ) ^ ((1 : ℝ) / 4)

/-- Definitional formula for `bandSecondConst`. -/
lemma bandSecondConst_def :
    bandSecondConst =
      (2 / Real.pi) * (max 1 (2 / hypoGamma (1 / 40)) * (3 / 2)) ^ ((3 : ℝ) / 4) *
        (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) := by rfl

/-- Positivity of `bandSecondConst`. -/
theorem bandSecondConst_pos : 0 < bandSecondConst := by
  rw [bandSecondConst_def]
  have hM : 0 < max (1 : ℝ) (2 / hypoGamma (1 / 40)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  positivity

/-- Second single-band $L^2_t L^\infty_x$ Biot–Savart bound:
$\int_0^T \|\nabla \Delta^{-1} e^{\mathcal{L}_\nu t} \mathbb{P}_k g\|_{L^\infty}^2\,dt \le
C k^{-3/2} \nu^{-1/2} \|\mathbb{P}_k g\|_{L^2}^2$. -/
theorem integral_stripPairLinfty_streamGrad_projModeL2_sq_le_second (ν : ℝ) (hν : 0 < ν)
    {k : ℕ} (hk : k ≠ 0) {T : ℝ} (hT : 0 ≤ T) (g : StripL2) :
    ∫ t in (0 : ℝ)..T,
        (stripPairLinfty
          (stripStreamDx ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g)))
          (stripStreamDy ((poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t
            (projModeL2 k g)))).toReal ^ 2 ≤
      bandSecondConst * (k : ℝ) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2) * ‖projModeL2 k g‖ ^ 2 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  set S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  set M : ℝ := max 1 (2 / hypoGamma (1 / 40))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set u : ℝ → ℝ := fun t ↦ ‖stripStreamDx (S.realOperator t (projModeL2 k g))‖ ^ 2 +
    ‖stripStreamDy (S.realOperator t (projModeL2 k g))‖ ^ 2
  set v : ℝ → ℝ := fun t ↦ stripGradNormSq (S.realOperator t (projModeL2 k g))
  have hu_cont : Continuous u :=
    ((stripStreamDx.continuous.comp
        (continuous_poiseuilleSemigroup_orbit ν hν (projModeL2 k g))).norm.pow 2).add
      ((stripStreamDy.continuous.comp
        (continuous_poiseuilleSemigroup_orbit ν hν (projModeL2 k g))).norm.pow 2)
  have hmin := integral_min_one_inv_cube_le hν hT
  have hmaj_u : Integrable
      (fun t ↦ M * ((k : ℝ) ^ 2)⁻¹ * min (1 : ℝ) ((ν * t ^ 3)⁻¹) * ‖projModeL2 k g‖ ^ 2) μ :=
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hmin.1).const_mul
      (M * ((k : ℝ) ^ 2)⁻¹)).mul_const (‖projModeL2 k g‖ ^ 2)
  have hu_int : Integrable u μ :=
    hmaj_u.mono' hu_cont.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        exact norm_streamGrad_projModeL2_poiseuilleSemigroup_sq_le_min ν hν hk ht.1 g)
  have hhold := integral_rpow_mul_rpow_le (p := (4 : ℝ) / 3) (q := 4)
    (by constructor <;> norm_num) (fun _ ↦ by positivity) (fun _ ↦ stripGradNormSq_nonneg _)
    hu_int (integrableOn_stripGradNormSq_poiseuilleSemigroup ν hν hT (projModeL2 k g))
  have hu_bd : ∫ t, u t ∂μ ≤
      (M * (3 / 2)) * (((k : ℝ) ^ 2)⁻¹ * (ν ^ (-(1 : ℝ) / 3) * ‖projModeL2 k g‖ ^ 2)) := by
    calc ∫ t, u t ∂μ
        ≤ ∫ t, M * ((k : ℝ) ^ 2)⁻¹ * min (1 : ℝ) ((ν * t ^ 3)⁻¹) * ‖projModeL2 k g‖ ^ 2 ∂μ :=
          integral_mono_ae hu_int hmaj_u ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
            norm_streamGrad_projModeL2_poiseuilleSemigroup_sq_le_min ν hν hk ht.1 g)
      _ = M * ((k : ℝ) ^ 2)⁻¹ * (∫ t in (0 : ℝ)..T, min (1 : ℝ) ((ν * t ^ 3)⁻¹)) *
            ‖projModeL2 k g‖ ^ 2 := by
          rw [← intervalIntegral.integral_of_le hT, intervalIntegral.integral_mul_const,
            intervalIntegral.integral_const_mul]
      _ ≤ M * ((k : ℝ) ^ 2)⁻¹ * ((3 / 2) * ν ^ (-(1 : ℝ) / 3)) * ‖projModeL2 k g‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hmin.2 (by positivity)) (sq_nonneg _)
      _ = _ := by ring
  have hv_bd : ∫ t, v t ∂μ ≤ (1 / 2) * (ν⁻¹ * ‖projModeL2 k g‖ ^ 2) := by
    rw [← intervalIntegral.integral_of_le hT, ← mul_assoc]
    exact lemma_3_1_primastima ν hν hT (projModeL2 k g)
  have hint_lhs := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
    (integral_stripPairLinfty_streamGrad_projModeL2_sq_le_first ν hν hk hT g).1
  have h1p : (1 : ℝ) / ((4 : ℝ) / 3) = (3 : ℝ) / 4 := by norm_num
  have hae_le : ∀ᵐ t ∂μ,
      (stripPairLinfty (stripStreamDx (S.realOperator t (projModeL2 k g)))
        (stripStreamDy (S.realOperator t (projModeL2 k g)))).toReal ^ 2 ≤
      (2 / Real.pi) * (u t ^ (1 / ((4 : ℝ) / 3)) * v t ^ (1 / (4 : ℝ))) := by
    filter_upwards [ae_memModeH1_modePoiseuilleSemigroup ν hν (k : ℤ) hT
      (stripModeCLM (k : ℤ) g)] with t ht
    rw [← stripModeCLM_poiseuilleSemigroup] at ht
    have h := stripPairLinfty_streamGrad_projModeL2_sq_le_of_memModeH1 hk ht
    rw [← poiseuilleSemigroup_projModeL2] at h; simpa only [u, v, h1p, mul_assoc] using h
  have hu_rpow : ((M * (3 / 2)) * (((k : ℝ) ^ 2)⁻¹ *
        (ν ^ (-(1 : ℝ) / 3) * ‖projModeL2 k g‖ ^ 2))) ^ ((3 : ℝ) / 4) =
      (M * (3 / 2)) ^ ((3 : ℝ) / 4) * (k : ℝ) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 4) *
        (‖projModeL2 k g‖ ^ 2) ^ ((3 : ℝ) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (x := ((k : ℝ) ^ 2)⁻¹) (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (sq_nonneg _), Real.inv_rpow (by positivity),
      ← Real.rpow_neg (by positivity), ← Real.rpow_natCast (k : ℝ) 2,
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hν.le]; norm_num; ring
  have hv_rpow : ((1 / 2) * (ν⁻¹ * ‖projModeL2 k g‖ ^ 2)) ^ ((1 : ℝ) / 4) =
      (1 / 2 : ℝ) ^ ((1 : ℝ) / 4) * ν ^ (-(1 : ℝ) / 4) *
        (‖projModeL2 k g‖ ^ 2) ^ ((1 : ℝ) / 4) := by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (sq_nonneg _),
      Real.inv_rpow hν.le, ← Real.rpow_neg hν.le, neg_div, mul_assoc]
  rw [intervalIntegral.integral_of_le hT]
  calc _ ≤ ∫ t, (2 / Real.pi) * (u t ^ (1 / ((4 : ℝ) / 3)) * v t ^ (1 / (4 : ℝ))) ∂μ :=
        integral_mono_ae hint_lhs (hhold.1.const_mul _) hae_le
    _ = (2 / Real.pi) * ∫ t, u t ^ (1 / ((4 : ℝ) / 3)) * v t ^ (1 / (4 : ℝ)) ∂μ :=
        integral_const_mul _ _
    _ ≤ (2 / Real.pi) * ((∫ t, u t ∂μ) ^ ((3 : ℝ) / 4) * (∫ t, v t ∂μ) ^ ((1 : ℝ) / 4)) := by
        rw [← h1p]; exact mul_le_mul_of_nonneg_left hhold.2 (by positivity)
    _ ≤ (2 / Real.pi) *
          (((M * (3 / 2)) * (((k : ℝ) ^ 2)⁻¹ * (ν ^ (-(1 : ℝ) / 3) * ‖projModeL2 k g‖ ^ 2))) ^
              ((3 : ℝ) / 4) *
            ((1 / 2) * (ν⁻¹ * ‖projModeL2 k g‖ ^ 2)) ^ ((1 : ℝ) / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hu_bd (by norm_num))
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ stripGradNormSq_nonneg _) hv_bd (by norm_num))
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ stripGradNormSq_nonneg _) _)
          (Real.rpow_nonneg (by positivity) _)) (by positivity)
    _ = bandSecondConst * (k : ℝ) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2) * ‖projModeL2 k g‖ ^ 2 := by
        rw [hu_rpow, hv_rpow, bandSecondConst_def]
        have hν_mul : ν ^ (-(1 : ℝ) / 4) * ν ^ (-(1 : ℝ) / 4) = ν ^ (-(1 : ℝ) / 2) := by
          rw [← Real.rpow_add hν]; norm_num
        have hn_mul : (‖projModeL2 k g‖ ^ 2) ^ ((3 : ℝ) / 4) *
            (‖projModeL2 k g‖ ^ 2) ^ ((1 : ℝ) / 4) = ‖projModeL2 k g‖ ^ 2 := by
          by_cases h0 : ‖projModeL2 k g‖ = 0
          · simp [h0]
          · rw [← Real.rpow_add (sq_pos_of_ne_zero h0)]; norm_num
        calc _ = (2 / Real.pi) * (M * (3 / 2)) ^ ((3 : ℝ) / 4) * (1 / 2) ^ ((1 : ℝ) / 4) *
                (k : ℝ) ^ (-(3 : ℝ) / 2) * (ν ^ (-(1 : ℝ) / 4) * ν ^ (-(1 : ℝ) / 4)) *
                ((‖projModeL2 k g‖ ^ 2) ^ ((3 : ℝ) / 4) *
                  (‖projModeL2 k g‖ ^ 2) ^ ((1 : ℝ) / 4)) := by ring
          _ = _ := by rw [hν_mul, hn_mul]

/-- Explicit universal constant in Lemma 3.1's third estimate `\eqref{terzastima}`. -/
def linearLinftyConst : ℝ := max bandFirstConst bandSecondConst * (2 + 2 * Real.sqrt 2)

/-- Definitional formula for `linearLinftyConst`. -/
lemma linearLinftyConst_def :
    linearLinftyConst = max bandFirstConst bandSecondConst * (2 + 2 * Real.sqrt 2) := by rfl

/-- Positivity of `linearLinftyConst`. -/
theorem linearLinftyConst_pos : 0 < linearLinftyConst := by
  rw [linearLinftyConst_def]
  have h1 : 0 < max bandFirstConst bandSecondConst :=
    lt_of_lt_of_le bandFirstConst_pos (le_max_left _ _)
  positivity

private lemma lintegral_tsum_sq_rpow_half_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ℕ → α → ℝ≥0∞) (hf : ∀ k, AEMeasurable (f k) μ) :
    (∫⁻ a, (∑' k : ℕ, f k a) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ∑' k : ℕ, (∫⁻ a, (f k a) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
  have hfin : ∀ N : ℕ, (∫⁻ a, (∑ k ∈ Finset.range N, f k a) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
      ∑ k ∈ Finset.range N, (∫⁻ a, (f k a) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      have hmink : (∫⁻ a, ((∑ k ∈ Finset.range N, f k a) + f N a) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
          (∫⁻ a, (∑ k ∈ Finset.range N, f k a) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) +
            (∫⁻ a, (f N a) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := by
        simpa only [Pi.add_apply] using ENNReal.lintegral_Lp_add_le
          (Finset.aemeasurable_fun_sum (Finset.range N) fun k _ ↦ hf k) (hf N)
          (by norm_num : (1 : ℝ) ≤ 2)
      simp_rw [Finset.sum_range_succ]; exact hmink.trans (add_le_add ih le_rfl)
  have htend_int := lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
    (fun N ↦ (Finset.aemeasurable_fun_sum (Finset.range N) fun k _ ↦ hf k).pow_const (2 : ℝ))
    (Eventually.of_forall fun a m n hmn ↦
      ENNReal.rpow_le_rpow (Finset.sum_le_sum_of_subset (Finset.range_mono hmn)) (by norm_num))
    (Eventually.of_forall fun a ↦
      (ENNReal.continuous_rpow_const.tendsto _).comp (ENNReal.tendsto_nat_tsum (fun k ↦ f k a)))
  exact le_of_tendsto ((ENNReal.continuous_rpow_const.tendsto _).comp htend_int)
    (Eventually.of_forall fun N ↦ (hfin N).trans (sum_le_tsum (Finset.range N)))

/-- Lemma 3.1, third estimate: $L^2_t L^\infty_x$ Biot–Savart velocity bound
$\int_0^T \|\nabla \Delta^{-1} e^{\mathcal{L}_\nu t} g\|_{L^\infty}^2\,dt \le
C (|\log \nu| + 1) \nu^{-1/3} \|\mathbb{P}_{\neq} g\|_{L^2}^2$. -/
theorem lemma_3_1_terzastima (ν : ℝ) (hν0 : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (g : StripL2) :
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      stripPairLinfty
        (stripStreamDx ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g))
        (stripStreamDy ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g))
        ≠ ⊤) ∧
    IntervalIntegrable
      (fun t : ℝ ↦
        (stripPairLinfty
          (stripStreamDx
            ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g))
          (stripStreamDy
            ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g))).toReal ^
          2)
      volume 0 T ∧
    ∫ t in (0 : ℝ)..T,
        (stripPairLinfty
          (stripStreamDx
            ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g))
          (stripStreamDy
            ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g))).toReal ^
          2 ≤
      linearLinftyConst * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) * ‖projNonzeroL2 g‖ ^ 2 := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  set S := (poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup
  set Φ : ℝ → ℝ≥0∞ := fun t ↦
    stripPairLinfty (stripStreamDx (S.realOperator t g)) (stripStreamDy (S.realOperator t g))
  set φ : ℕ → ℝ → ℝ≥0∞ := fun k t ↦
    stripPairLinfty (stripStreamDx (S.realOperator t (projModeL2 (k + 1) g)))
      (stripStreamDy (S.realOperator t (projModeL2 (k + 1) g)))
  set C_band : ℝ := max bandFirstConst bandSecondConst
  have hC_pos : 0 < C_band := lt_of_lt_of_le bandFirstConst_pos (le_max_left _ _)
  have hΦ_meas : Measurable Φ :=
    measurable_stripPairLinfty_streamGrad.comp
      (continuous_poiseuilleSemigroup_orbit ν hν0 g).measurable
  have hφ_meas : ∀ k : ℕ, Measurable (φ k) := fun k ↦
    measurable_stripPairLinfty_streamGrad.comp
      (continuous_poiseuilleSemigroup_orbit ν hν0 (projModeL2 (k + 1) g)).measurable
  have hΦ_le : ∀ t : ℝ, Φ t ≤ ∑' k : ℕ, φ k t := fun t ↦ by
    dsimp only [Φ, φ, S]; simp_rw [poiseuilleSemigroup_projModeL2]
    exact stripPairLinfty_streamGrad_le_tsum
      ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g)
  set I : ℕ → ℝ := fun k ↦ ∫ t in (0 : ℝ)..T, (φ k t).toReal ^ 2
  have hI_nn : ∀ k, 0 ≤ I k := fun _ ↦ intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
  have hI_le : ∀ k : ℕ, I k ≤ C_band * min (((k + 1 : ℝ))⁻¹ * ν ^ (-(1 : ℝ) / 3))
      (((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2)) *
        ‖projModeL2 (k + 1) g‖ ^ 2 := fun k ↦ by
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hcast : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; rfl
    rw [mul_min_of_nonneg _ _ hC_pos.le, min_mul_of_nonneg _ _ (sq_nonneg _)]
    refine le_min ?_ ?_
    · have h1 := (integral_stripPairLinfty_streamGrad_projModeL2_sq_le_first ν hν0 hk hT g).2
      rw [hcast] at h1; refine h1.trans ?_; rw [← mul_assoc C_band]; gcongr; exact le_max_left _ _
    · have h2 := integral_stripPairLinfty_streamGrad_projModeL2_sq_le_second ν hν0 hk hT g
      rw [hcast] at h2; refine h2.trans ?_; rw [← mul_assoc C_band]; gcongr; exact le_max_right _ _
  have hlint_k : ∀ k : ℕ,
      (∫⁻ t, (φ k t) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) = ENNReal.ofReal (Real.sqrt (I k)) := fun k ↦ by
    have hk : k + 1 ≠ 0 := Nat.succ_ne_zero k
    have hint_k := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
      (integral_stripPairLinfty_streamGrad_projModeL2_sq_le_first ν hν0 hk hT g).1
    have hpt : ∀ t : ℝ, (φ k t) ^ (2 : ℝ) = ENNReal.ofReal ((φ k t).toReal ^ 2) := fun t ↦ by
      have hne := stripPairLinfty_streamGrad_projModeL2_ne_top hk (S.realOperator t g)
      rw [← poiseuilleSemigroup_projModeL2] at hne
      have hne' : φ k t ≠ ⊤ := hne
      conv_lhs => rw [← ENNReal.ofReal_toReal hne']
      rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.rpow_two]
    simp_rw [hpt]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_k (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ← intervalIntegral.integral_of_le hT,
      ENNReal.ofReal_rpow_of_nonneg (hI_nn k) (by norm_num), Real.sqrt_eq_rpow]
  have hcut := tsum_sqrt_min_cutoff_sq_le hν0 (b := fun n ↦ ‖projModeL2 n g‖)
    ((summable_norm_projModeL2_sq g).comp_injective (add_left_injective 1))
  have hsqrtI_le : ∀ k : ℕ, Real.sqrt (I k) ≤ Real.sqrt C_band *
      Real.sqrt (min (((k + 1 : ℝ))⁻¹ * ν ^ (-(1 : ℝ) / 3))
        (((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2)) * ‖projModeL2 (k + 1) g‖ ^ 2) :=
    fun k ↦ by rw [← Real.sqrt_mul hC_pos.le, ← mul_assoc]; exact Real.sqrt_le_sqrt (hI_le k)
  have hsqrtI_sum : Summable (fun k : ℕ ↦ Real.sqrt (I k)) :=
    (hcut.1.mul_left (Real.sqrt C_band)).of_nonneg_of_le (fun _ ↦ Real.sqrt_nonneg _) hsqrtI_le
  have htsum_sqrt_le : (∑' k : ℕ, Real.sqrt (I k)) ^ 2 ≤
      linearLinftyConst * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) * ‖projNonzeroL2 g‖ ^ 2 := by
    have h1 : ∑' k : ℕ, Real.sqrt (I k) ≤ Real.sqrt C_band *
        ∑' k : ℕ, Real.sqrt (min (((k + 1 : ℝ))⁻¹ * ν ^ (-(1 : ℝ) / 3))
          (((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2)) * ‖projModeL2 (k + 1) g‖ ^ 2) := by
      rw [← tsum_mul_left]; exact hsqrtI_sum.tsum_le_tsum hsqrtI_le (hcut.1.mul_left _)
    have hsq := (sq_le_sq₀ (tsum_nonneg fun _ ↦ Real.sqrt_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg fun _ ↦ Real.sqrt_nonneg _))).mpr h1
    calc (∑' k : ℕ, Real.sqrt (I k)) ^ 2
        ≤ C_band * (∑' k : ℕ, Real.sqrt (min (((k + 1 : ℝ))⁻¹ * ν ^ (-(1 : ℝ) / 3))
            (((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 2)) *
            ‖projModeL2 (k + 1) g‖ ^ 2)) ^ 2 := by
          simpa only [mul_pow, Real.sq_sqrt hC_pos.le] using hsq
      _ ≤ C_band * ((2 + 2 * Real.sqrt 2) * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) *
            ∑' k : ℕ, ‖projModeL2 (k + 1) g‖ ^ 2) := mul_le_mul_of_nonneg_left hcut.2 hC_pos.le
      _ = linearLinftyConst * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) * ‖projNonzeroL2 g‖ ^ 2 := by
          rw [← norm_projNonzeroL2_sq_eq_tsum_projModeL2_succ, linearLinftyConst_def]; ring
  have hΦ_lint : ∫⁻ t, (Φ t) ^ (2 : ℝ) ∂μ ≤ ENNReal.ofReal ((∑' k : ℕ, Real.sqrt (I k)) ^ 2) := by
    have hstep1 : (∫⁻ t, (Φ t) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) ≤
        ENNReal.ofReal (∑' k : ℕ, Real.sqrt (I k)) := calc
      _ ≤ (∫⁻ t, (∑' k : ℕ, φ k t) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) := ENNReal.rpow_le_rpow
            (lintegral_mono fun t ↦ ENNReal.rpow_le_rpow (hΦ_le t) (by norm_num)) (by norm_num)
      _ ≤ ∑' k : ℕ, (∫⁻ t, (φ k t) ^ (2 : ℝ) ∂μ) ^ ((1 : ℝ) / 2) :=
            lintegral_tsum_sq_rpow_half_le μ φ fun k ↦ (hφ_meas k).aemeasurable
      _ = ∑' k : ℕ, ENNReal.ofReal (Real.sqrt (I k)) := by simp_rw [hlint_k]
      _ = ENNReal.ofReal (∑' k : ℕ, Real.sqrt (I k)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.sqrt_nonneg _) hsqrtI_sum).symm
    have hstep2 := ENNReal.rpow_le_rpow hstep1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show ((1 : ℝ) / 2) * 2 = 1 by norm_num, ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ Real.sqrt_nonneg _)
        (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two] at hstep2; exact hstep2
  have hae_fin : ∀ᵐ t ∂μ, Φ t ≠ ⊤ := by
    filter_upwards [ae_lt_top (hΦ_meas.pow_const _)
      (hΦ_lint.trans_lt ENNReal.ofReal_lt_top).ne] with t ht htop
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at ht; exact lt_irrefl ⊤ ht
  have hofReal_le : ∫⁻ t, ENNReal.ofReal ((Φ t).toReal ^ 2) ∂μ ≤
      ENNReal.ofReal ((∑' k : ℕ, Real.sqrt (I k)) ^ 2) := by
    refine (lintegral_mono_ae ?_).trans hΦ_lint
    filter_upwards [hae_fin] with t ht
    conv_rhs => rw [← ENNReal.ofReal_toReal ht]
    rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num), Real.rpow_two]
  have hint_on : IntegrableOn (fun t : ℝ ↦ (Φ t).toReal ^ 2) (Set.Ioc 0 T) volume :=
    ⟨((ENNReal.measurable_toReal.comp hΦ_meas).pow_const 2).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact hofReal_le.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hae_fin, (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_on, ?_⟩
  rw [intervalIntegral.integral_of_le hT]
  have hint_le : ∫ t, (Φ t).toReal ^ 2 ∂μ ≤ (∑' k : ℕ, Real.sqrt (I k)) ^ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
      ofReal_integral_eq_lintegral_ofReal hint_on (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact hofReal_le
  exact hint_le.trans htsum_sqrt_le

/-- Lemma 3.1: the three global linear semigroup estimates for every
mean-free $g \in L^2$ ($\mathbb{P}_0 g = 0$), $\nu > 0$, and $T > 0$. -/
theorem lemma_3_1 (ν : ℝ) (hν0 : 0 < ν) {T : ℝ} (hT : 0 < T) {g : StripL2}
    (hg0 : projZeroL2 g = 0) :
    ∫ t in (0 : ℝ)..T, stripGradNormSq
        ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g) ≤
      (1 / 2) * ν⁻¹ * ‖g‖ ^ 2 ∧
    ∫ t in (0 : ℝ)..T, ‖stripPartialX
        ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t g)‖ ≤
      (3 * linearDxConst) * ν ^ (-(2 : ℝ) / 3) * ‖g‖ ∧
    ∫ t in (0 : ℝ)..T,
        (stripPairLinfty
          (stripStreamDx
            ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t
              (projNonzeroL2 g)))
          (stripStreamDy
            ((poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup.realOperator t
              (projNonzeroL2 g)))).toReal ^ 2 ≤
      linearLinftyConst * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3) * ‖projNonzeroL2 g‖ ^ 2 := by
  have hgnz : projNonzeroL2 g = g := by
    rw [projNonzeroL2_def, sub_apply, ContinuousLinearMap.id_apply, hg0, sub_zero]
  refine ⟨lemma_3_1_primastima ν hν0 hT.le g, ?_, ?_⟩
  · simpa only [hgnz] using (lemma_3_1_secondastima ν hν0 hT.le g).2
  · simpa only [hgnz] using (lemma_3_1_terzastima ν hν0 hT.le g).2.2

/-- Remark 3.2: the harmonic series $\sum_{k \ge 1} k^{-1}$ diverges while
$\sum_{k \ge 1} k^{-3/2}$ converges, explaining why the second single-band estimate is needed
in Lemma 3.1. -/
theorem remark_3_2_harmonic_diverges :
    ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℝ))⁻¹) ∧
      Summable (fun k : ℕ ↦ ((k + 1 : ℝ)) ^ (-(3 : ℝ) / 2)) := by
  refine ⟨fun hsum ↦ Real.not_summable_natCast_inv ?_,
    by simpa using summable_rpow_neg_three_halves_shift 0⟩
  rw [← summable_nat_add_iff 1]
  exact hsum.congr fun k ↦ by push_cast; rfl

/-! ### 2. Mild Duhamel Formula and Section 4 Inhomogeneous Linear Estimates -/

/-- Mild Duhamel solution to $\partial_t \tilde{\omega} - \mathcal{L}_\nu \tilde{\omega} = f$
with initial datum $\omega_0$:
$\tilde{\omega}(t) = e^{t \mathcal{L}_\nu} \omega_0 +
\int_0^t e^{(t - s) \mathcal{L}_\nu} f(s)\,ds$. -/
def duhamelMild (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) (f : ℝ → StripL2) (t : ℝ) : StripL2 :=
  (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t ω₀ +
    ∫ s in Set.Ioc 0 t,
      (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator (t - s) (f s)

/-- Definitional formula for `duhamelMild`. -/
lemma duhamelMild_def (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) (f : ℝ → StripL2) (t : ℝ) :
    duhamelMild ν hν ω₀ f t =
      (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator t ω₀ +
        ∫ s in Set.Ioc 0 t,
          (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup.realOperator (t - s) (f s) := by
  rfl

/-- Initial value of `duhamelMild` at $t = 0$. -/
@[simp] theorem duhamelMild_zero (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) (f : ℝ → StripL2) :
    duhamelMild ν hν ω₀ f 0 = ω₀ := by
  rw [duhamelMild_def, Set.Ioc_self, setIntegral_empty, add_zero,
    TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_zero_apply]

/-- Non-shear projection commutes with the mild Duhamel formula. -/
theorem projNonzeroL2_duhamelMild (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2} {t : ℝ}
    (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    projNonzeroL2 (duhamelMild ν hν ω₀ f t) =
      duhamelMild ν hν (projNonzeroL2 ω₀) (fun s ↦ projNonzeroL2 (f s)) t := by
  rw [duhamelMild_def, duhamelMild_def, map_add, poiseuilleSemigroup_projNonzeroL2,
    ← projNonzeroL2.integral_comp_comm (integrableOn_poiseuilleSemigroup_sub ν hν hf)]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    (poiseuilleSemigroup_projNonzeroL2 ν hν (t - s) (f s)).symm

/-- Semigroup shift (cocycle) identity for the mild Duhamel formula. -/
theorem duhamelMild_add (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2} {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hf : IntegrableOn f (Set.Ioc 0 (s + t)) volume) :
    duhamelMild ν hν ω₀ f (s + t) =
      duhamelMild ν hν (duhamelMild ν hν ω₀ f s) (fun τ ↦ f (τ + s)) t := by
  let S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  have hfs := hf.mono_set (Set.Ioc_subset_Ioc_right (by linarith : s ≤ s + t))
  have h1 : S.realOperator t (duhamelMild ν hν ω₀ f s) =
      S.realOperator (s + t) ω₀ +
        ∫ u in Set.Ioc 0 s, S.realOperator (s + t - u) (f u) := by
    rw [duhamelMild_def, map_add, add_comm s t, S.realOperator_add_apply t s ht hs ω₀,
      ← (S.realOperator t).integral_comp_comm (integrableOn_poiseuilleSemigroup_sub ν hν hfs)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [← S.realOperator_add_apply t (s - u) ht (sub_nonneg.mpr hu.2) (f u)]
    congr 2; ring
  have h2 : ∫ τ in Set.Ioc 0 t, S.realOperator (t - τ) (f (τ + s)) =
      ∫ u in Set.Ioc s (s + t), S.realOperator (s + t - u) (f u) := by
    rw [← intervalIntegral.integral_of_le ht, ← intervalIntegral.integral_of_le (by linarith)]
    have hcomp := intervalIntegral.integral_comp_add_right
      (fun u ↦ S.realOperator (s + t - u) (f u)) s (a := 0) (b := t)
    have hsub : ∀ x : ℝ, s + t - (x + s) = t - x := fun x ↦ by ring
    simpa only [zero_add, hsub, add_comm t s] using hcomp
  have hint_full := integrableOn_poiseuilleSemigroup_sub ν hν hf
  have hsplit : ∫ u in Set.Ioc 0 (s + t), S.realOperator (s + t - u) (f u) =
      (∫ u in Set.Ioc 0 s, S.realOperator (s + t - u) (f u)) +
        ∫ u in Set.Ioc s (s + t), S.realOperator (s + t - u) (f u) := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc hs (by linarith),
      setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hint_full.mono_set (Set.Ioc_subset_Ioc_right (by linarith)))
        (hint_full.mono_set (Set.Ioc_subset_Ioc_left hs))]
  rw [duhamelMild_def, duhamelMild_def, h1, h2, add_assoc, ← hsplit]

/-- Norm bound on the non-shear projection of a mild Duhamel solution combining linear enhanced
dissipation with contraction of the Duhamel integral. -/
theorem norm_duhamelMild_projNonzeroL2_le (ν : ℝ) (hν : 0 < ν) (ω₀ : StripL2) {f : ℝ → StripL2}
    {t : ℝ} (ht : 0 ≤ t) (hf : IntegrableOn f (Set.Ioc 0 t) volume) :
    ‖projNonzeroL2 (duhamelMild ν hν ω₀ f t)‖ ≤
      modeHypoConstC0 * Real.exp (-modeHypoConstc0 * Real.sqrt ν * t) * ‖projNonzeroL2 ω₀‖ +
        ∫ s in (0 : ℝ)..t, ‖projNonzeroL2 (f s)‖ := by
  rw [projNonzeroL2_duhamelMild ν hν ω₀ hf, duhamelMild_def]
  refine (norm_add_le _ _).trans (add_le_add
    (norm_poiseuilleSemigroup_projNonzeroL2_le_enhanced_exp ν hν ht ω₀) ?_)
  have hf_nz := projNonzeroL2.integrable_comp hf
  rw [intervalIntegral.integral_of_le ht]
  exact (norm_integral_le_integral_norm _).trans
    (setIntegral_mono_on (integrableOn_poiseuilleSemigroup_sub ν hν hf_nz).norm hf_nz.norm
      measurableSet_Ioc fun _ _ ↦ norm_poiseuilleSemigroup_le ν hν _ _)

/-- Inhomogeneous $\partial_x$ $L^1_t L^2_x$ Duhamel estimate `(498)`. -/
theorem duhamelMild_dx_L1_le (ν : ℝ) (hν : 0 < ν) {T : ℝ} (hT : 0 ≤ T) (ω₀ : StripL2)
    {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T), MemStripH1x (duhamelMild ν hν ω₀ f t)) ∧
    IntervalIntegrable (fun t : ℝ ↦ ‖stripPartialX (duhamelMild ν hν ω₀ f t)‖) volume 0 T ∧
    ν ^ ((2 : ℝ) / 3) * ∫ t in (0 : ℝ)..T, ‖stripPartialX (duhamelMild ν hν ω₀ f t)‖ ≤
      (3 * linearDxConst) * (‖projNonzeroL2 ω₀‖ + ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  set S := (poiseuilleSemigroup ν hν).toStronglyContinuousSemigroup
  set v : ℝ → ℝ → StripL2 := fun t s ↦
    if s < t then stripPartialX (S.realOperator (t - s) (f s)) else 0
  have hv_meas : AEStronglyMeasurable (Function.uncurry v) (μ.prod μ) := by
    have hbase : AEStronglyMeasurable
        (fun p : ℝ × ℝ ↦ S.realOperator (p.1 - p.2) (f p.2)) (μ.prod μ) :=
      (continuous_poiseuilleSemigroup_uncurry ν hν).comp_aestronglyMeasurable
        ((continuous_fst.sub continuous_snd).aestronglyMeasurable.prodMk hf.1.comp_snd)
    have htri : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt measurable_snd measurable_fst
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun N ↦ ((stripPartialXCutoff N).continuous.comp_aestronglyMeasurable hbase).indicator htri)
      (Eventually.of_forall fun ⟨t, s⟩ ↦ ?_)
    by_cases hst : s < t
    · have hmem : (t, s) ∈ {p : ℝ × ℝ | p.2 < p.1} := hst
      simp only [Function.uncurry, v, Set.indicator_of_mem hmem,
        ite_eq_left_iff.mpr (fun h ↦ (h hst).elim)]
      exact tendsto_stripPartialXCutoff
        (memStripH1x_poiseuilleSemigroup ν hν (sub_pos.mpr hst) (f s))
    · have hnmem : (t, s) ∉ {p : ℝ × ℝ | p.2 < p.1} := hst
      simp only [Function.uncurry, v, Set.indicator_of_notMem hnmem,
        ite_eq_right_iff.mpr (fun h ↦ (hst h).elim)]
      exact tendsto_const_nhds
  have hv_slice : ∀ s ∈ Set.Ioc 0 T,
      IntegrableOn (fun t ↦ ‖v t s‖) (Set.Ioc s T) volume ∧
      ∫ t in s..T, ‖v t s‖ ≤
        (3 * linearDxConst) * ν ^ (-(2 : ℝ) / 3) * ‖projNonzeroL2 (f s)‖ := by
    intro s hs
    have hsec := lemma_3_1_secondastima ν hν (sub_nonneg.mpr hs.2) (f s)
    have hshift : IntegrableOn
        (fun t ↦ ‖stripPartialX (S.realOperator (t - s) (f s))‖) (Set.Ioc s T) volume := by
      have h1 := hsec.1.comp_sub_right s
      rw [zero_add, sub_add_cancel] at h1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp h1
    have hcongr : (fun t ↦ ‖v t s‖) =ᵐ[volume.restrict (Set.Ioc s T)]
        (fun t ↦ ‖stripPartialX (S.realOperator (t - s) (f s))‖) :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦ by
        simp only [v, ite_eq_left_iff.mpr (fun h ↦ (h ht.1).elim)]
    refine ⟨hshift.congr hcongr.symm, ?_⟩
    rw [intervalIntegral.integral_of_le hs.2, integral_congr_ae hcongr,
      ← intervalIntegral.integral_of_le hs.2]
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ ‖stripPartialX (S.realOperator u (f s))‖) s (a := s) (b := T)
    rw [sub_self] at hcomp; rw [hcomp]; exact hsec.2
  have hf_nz_int : IntegrableOn (fun s ↦ ‖projNonzeroL2 (f s)‖) (Set.Ioc 0 T) volume :=
    (projNonzeroL2.integrable_comp hf).norm
  have hv_outer : IntegrableOn (fun s ↦ ∫ t in s..T, ‖v t s‖) (Set.Ioc 0 T) volume :=
    (hf_nz_int.const_mul ((3 * linearDxConst) * ν ^ (-(2 : ℝ) / 3))).mono'
      ((aestronglyMeasurable_setIntegral_Ioc_right hv_meas.norm).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦
          (intervalIntegral.integral_of_le hs.2).symm))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _)]
        exact (hv_slice s hs).2)
  have hv_int_ae : ∀ᵐ s ∂μ, IntegrableOn (fun t ↦ ‖v t s‖) (Set.Ioc s T) volume :=
    (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ (hv_slice s hs).1
  have htonelli : ∫⁻ t, ∫⁻ s, ‖v t s‖ₑ ∂μ ∂μ < ⊤ := by
    rw [lintegral_lintegral_swap hv_meas.eNorm]
    have hle : ∫⁻ s, ∫⁻ t, ‖v t s‖ₑ ∂μ ∂μ =
        ∫⁻ s, ENNReal.ofReal (∫ t in s..T, ‖v t s‖) ∂μ := by
      refine lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
      dsimp only
      have hite : ∀ t, ‖v t s‖ₑ = if s < t then ‖v t s‖ₑ else 0 := fun t ↦ by
        by_cases h : s < t
        · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim]
        · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]
          simp only [v, ite_eq_right_iff.mpr fun hc ↦ (h hc).elim, eNorm_zero]
      rw [lintegral_congr hite, lintegral_Ioc_ite_lt hs, intervalIntegral.integral_of_le hs.2,
        ofReal_integral_eq_lintegral_ofReal (hv_slice s hs).1
          (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun t ↦ (ofReal_norm (v t s)).symm
    rw [hle, ← ofReal_integral_eq_lintegral_ofReal hv_outer
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦
        intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hslice_dx : ∀ᵐ t ∂μ,
      IntegrableOn (fun s ↦ stripPartialX (S.realOperator (t - s) (f s))) (Set.Ioc 0 t) volume := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_lt_top' hv_meas.eNorm.lintegral_prod_right' htonelli.ne] with t ht hlt
    refine ⟨aestronglyMeasurable_stripPartialX_comp
      (integrableOn_poiseuilleSemigroup_sub ν hν (hf.mono_set (Set.Ioc_subset_Ioc_right ht.2))).1
      ((ae_Ioc_lt t).mono fun s hs ↦ memStripH1x_poiseuilleSemigroup ν hν (sub_pos.mpr hs) (f s)),
      ?_⟩
    calc ∫⁻ s in Set.Ioc 0 t, ‖stripPartialX (S.realOperator (t - s) (f s))‖ₑ
        = ∫⁻ s in Set.Ioc 0 t, ‖v t s‖ₑ :=
          lintegral_congr_ae ((ae_Ioc_lt t).mono fun s hs ↦ by
            simp only [v, ite_eq_left_iff.mpr (fun h ↦ (h hs).elim)])
      _ ≤ ∫⁻ s, ‖v t s‖ₑ ∂μ := lintegral_mono_set (Set.Ioc_subset_Ioc_right ht.2)
      _ < ⊤ := hlt
  have hduhamel_ae : ∀ᵐ t ∂μ,
      MemStripH1x (duhamelMild ν hν ω₀ f t) ∧
      stripPartialX (duhamelMild ν hν ω₀ f t) =
        stripPartialX (S.realOperator t ω₀) + ∫ s in Set.Ioc 0 t, v t s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hslice_dx] with t ht hdx_t
    have hω_h1x := memStripH1x_poiseuilleSemigroup ν hν ht.1 ω₀
    have hcomm := memStripH1x_and_stripPartialX_integral_Ioc
      (integrableOn_poiseuilleSemigroup_sub ν hν (hf.mono_set (Set.Ioc_subset_Ioc_right ht.2)))
      ((ae_Ioc_lt t).mono fun s hs ↦ memStripH1x_poiseuilleSemigroup ν hν (sub_pos.mpr hs) (f s))
      hdx_t
    refine ⟨by rw [duhamelMild_def]; exact memStripH1x_add hω_h1x hcomm.1, ?_⟩
    rw [duhamelMild_def, stripPartialX_add hω_h1x hcomm.1, hcomm.2]
    congr 1
    exact integral_congr_ae ((ae_Ioc_lt t).mono fun s hs ↦ by
      dsimp only [v]; exact (ite_eq_left_iff.mpr fun h ↦ (h hs).elim).symm)
  have hhom := lemma_3_1_secondastima ν hν hT ω₀
  have hmink_int := intervalIntegrable_norm_integral_Ioc hT hv_meas hv_int_ae hv_outer
  have hmink_le := integral_norm_integral_Ioc_le hT hv_meas hv_int_ae hv_outer
  have hmeas_lhs : AEStronglyMeasurable (fun t ↦ ‖stripPartialX (duhamelMild ν hν ω₀ f t)‖) μ := by
    have hm1 : AEStronglyMeasurable (fun t ↦ stripPartialX (S.realOperator t ω₀)) μ :=
      aestronglyMeasurable_stripPartialX_comp
        (continuous_poiseuilleSemigroup_orbit ν hν ω₀).aestronglyMeasurable
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ ht ↦
          memStripH1x_poiseuilleSemigroup ν hν ht.1 ω₀)
    exact (hm1.add (aestronglyMeasurable_setIntegral_Ioc_left hv_meas)).norm.congr
      (hduhamel_ae.mono fun _ ht ↦ by dsimp only [Pi.add_apply, Function.uncurry]; rw [ht.2])
  have hsum_int : IntegrableOn
      (fun t ↦ ‖stripPartialX (S.realOperator t ω₀)‖ + ‖∫ s in Set.Ioc 0 t, v t s‖)
      (Set.Ioc 0 T) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hhom.1).add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hmink_int)
  have hint_lhs_on : IntegrableOn
      (fun t ↦ ‖stripPartialX (duhamelMild ν hν ω₀ f t)‖) (Set.Ioc 0 T) volume :=
    hsum_int.mono' hmeas_lhs (hduhamel_ae.mono fun _ ht ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), ht.2]; exact norm_add_le _ _)
  refine ⟨hduhamel_ae.mono fun _ h ↦ h.1,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hint_lhs_on, ?_⟩
  have hint_le : ∫ t in (0 : ℝ)..T, ‖stripPartialX (duhamelMild ν hν ω₀ f t)‖ ≤
      (3 * linearDxConst) * ν ^ (-(2 : ℝ) / 3) *
        (‖projNonzeroL2 ω₀‖ + ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖) := by
    have htri : ∫ t in (0 : ℝ)..T, ‖stripPartialX (duhamelMild ν hν ω₀ f t)‖ ≤
        (∫ t in (0 : ℝ)..T, ‖stripPartialX (S.realOperator t ω₀)‖) +
          ∫ t in (0 : ℝ)..T, ‖∫ s in Set.Ioc 0 t, v t s‖ := by
      rw [← intervalIntegral.integral_add hhom.1 hmink_int, intervalIntegral.integral_of_le hT,
        intervalIntegral.integral_of_le hT]
      exact integral_mono_ae hint_lhs_on hsum_int
        (hduhamel_ae.mono fun _ ht ↦ by dsimp only; rw [ht.2]; exact norm_add_le _ _)
    have houter_le : ∫ s in (0 : ℝ)..T, ∫ t in s..T, ‖v t s‖ ≤
        (3 * linearDxConst) * ν ^ (-(2 : ℝ) / 3) * ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖ := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
        ← integral_const_mul]
      exact setIntegral_mono_on hv_outer (hf_nz_int.const_mul _) measurableSet_Ioc fun s hs ↦
        (hv_slice s hs).2
    exact (htri.trans (add_le_add hhom.2 (hmink_le.trans houter_le))).trans_eq (by ring)
  have hcancel : ν ^ ((2 : ℝ) / 3) * ν ^ (-(2 : ℝ) / 3) = 1 := by rw [← Real.rpow_add hν]; norm_num
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by
    calc _ = (3 * linearDxConst) * (ν ^ ((2 : ℝ) / 3) * ν ^ (-(2 : ℝ) / 3)) *
              (‖projNonzeroL2 ω₀‖ + ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖) := by ring
      _ = _ := by rw [hcancel, mul_one])

/-- Inhomogeneous Biot–Savart $L^2_t L^\infty_x$ Duhamel estimate `(505)`. -/
theorem duhamelMild_streamGrad_L2_Linfty_le (ν : ℝ) (hν0 : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (ω₀ : StripL2) {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    (∀ᵐ t ∂volume.restrict (Set.Ioc 0 T),
      stripPairLinfty (stripStreamDx (duhamelMild ν hν0 ω₀ f t))
        (stripStreamDy (duhamelMild ν hν0 ω₀ f t)) ≠ ⊤) ∧
    IntervalIntegrable
      (fun t : ℝ ↦
        (stripPairLinfty (stripStreamDx (duhamelMild ν hν0 ω₀ f t))
          (stripStreamDy (duhamelMild ν hν0 ω₀ f t))).toReal ^ 2)
      volume 0 T ∧
    (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * ν ^ ((1 : ℝ) / 6) *
        Real.sqrt (∫ t in (0 : ℝ)..T,
          (stripPairLinfty (stripStreamDx (duhamelMild ν hν0 ω₀ f t))
            (stripStreamDy (duhamelMild ν hν0 ω₀ f t))).toReal ^ 2) ≤
      Real.sqrt linearLinftyConst *
        (‖projNonzeroL2 ω₀‖ + ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖) := by
  set μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  set S := (poiseuilleSemigroup ν hν0).toStronglyContinuousSemigroup
  set g : ℝ → StripL2 := Set.indicator (Set.Ioc 0 T) (hf.1.mk f)
  have hg_smeas : StronglyMeasurable g := hf.1.stronglyMeasurable_mk.indicator measurableSet_Ioc
  have hfg_ae : f =ᵐ[μ] g := by
    filter_upwards [hf.1.ae_eq_mk, ae_restrict_mem measurableSet_Ioc] with s hs hsm
    simp [g, hsm, hs]
  have hduhamel_eq : ∀ t ∈ Set.Ioc 0 T,
      duhamelMild ν hν0 ω₀ f t = duhamelMild ν hν0 ω₀ g t := fun t ht ↦ by
    rw [duhamelMild_def, duhamelMild_def]; congr 1
    exact integral_congr_ae
      ((ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht.2) hfg_ae).mono
        fun _ hs ↦ by dsimp only; rw [hs])
  set C_ν : ℝ := linearLinftyConst * (|Real.log ν| + 1) * ν ^ (-(1 : ℝ) / 3)
  have hlog_pos : 0 < |Real.log ν| + 1 := by positivity
  have hCν_pos : 0 < C_ν := by have := linearLinftyConst_pos; positivity
  set Ψ : ℝ → ℝ≥0∞ := fun t ↦
    stripPairLinfty (stripStreamDx (duhamelMild ν hν0 ω₀ f t))
      (stripStreamDy (duhamelMild ν hν0 ω₀ f t))
  set A : ℝ → ℝ := fun t ↦
    (stripPairLinfty (stripStreamDx (S.realOperator t ω₀))
      (stripStreamDy (S.realOperator t ω₀))).toReal
  set F : ℝ → ℝ → ℝ := fun t s ↦
    (stripPairLinfty (stripStreamDx (S.realOperator (t - s) (g s)))
      (stripStreamDy (S.realOperator (t - s) (g s)))).toReal
  set B : ℝ → ℝ := fun t ↦ ∫ s in Set.Ioc 0 t, F t s
  have hF_nn : ∀ t s, 0 ≤ F t s := fun _ _ ↦ ENNReal.toReal_nonneg
  have hbase_meas : Measurable (fun p : ℝ × ℝ ↦ S.realOperator (p.1 - p.2) (g p.2)) :=
    (continuous_poiseuilleSemigroup_uncurry ν hν0).measurable.comp
      ((measurable_fst.sub measurable_snd).prodMk (hg_smeas.measurable.comp measurable_snd))
  have hF_meas : Measurable (Function.uncurry F) :=
    ENNReal.measurable_toReal.comp (measurable_stripPairLinfty_streamGrad.comp hbase_meas)
  have hF_slice : ∀ s ∈ Set.Icc 0 T,
      IntegrableOn (fun t ↦ F t s ^ 2) (Set.Icc s T) volume ∧
      Real.sqrt (∫ t in s..T, F t s ^ 2) ≤ Real.sqrt C_ν * ‖projNonzeroL2 (g s)‖ := by
    intro s hs
    have hter := lemma_3_1_terzastima ν hν0 (sub_nonneg.mpr hs.2) (g s)
    have hshift : IntegrableOn (fun t ↦ F t s ^ 2) (Set.Ioc s T) volume := by
      have h1 := hter.2.1.comp_sub_right s; rw [zero_add, sub_add_cancel] at h1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.2).mp h1
    refine ⟨by rwa [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm], ?_⟩
    have hcomp := intervalIntegral.integral_comp_sub_right
      (fun u ↦ (stripPairLinfty (stripStreamDx (S.realOperator u (g s)))
        (stripStreamDy (S.realOperator u (g s)))).toReal ^ 2) s (a := s) (b := T)
    rw [sub_self] at hcomp
    exact (Real.sqrt_le_sqrt (by simpa only [F, hcomp] using hter.2.2)).trans_eq
      (by rw [Real.sqrt_mul hCν_pos.le, Real.sqrt_sq (norm_nonneg _)])
  have hg_int : IntegrableOn g (Set.Ioc 0 T) volume := hf.congr_fun_ae hfg_ae
  have hg_nz_int : IntegrableOn (fun s ↦ ‖projNonzeroL2 (g s)‖) (Set.Icc 0 T) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact (projNonzeroL2.integrable_comp hg_int).norm
  have hF_outer : IntegrableOn (fun s ↦ Real.sqrt (∫ t in s..T, F t s ^ 2))
      (Set.Icc 0 T) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
    exact ((hg_nz_int.mono_set Set.Ioc_subset_Icc_self).const_mul (Real.sqrt C_ν)).mono'
      ((Real.continuous_sqrt.comp_aestronglyMeasurable
        (aestronglyMeasurable_setIntegral_Ioc_right
          (hF_meas.pow_const 2).aestronglyMeasurable)).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ by
          dsimp only [Function.uncurry]; rw [intervalIntegral.integral_of_le hs.2]))
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]; exact (hF_slice s ⟨hs.1.le, hs.2⟩).2)
  have hB_int := intervalIntegrable_sq_integral_Ioc hT hF_nn hF_meas
    (fun s hs ↦ (hF_slice s hs).1) hF_outer
  have hB_le := sqrt_integral_sq_integral_Ioc_le hT hF_nn hF_meas
    (fun s hs ↦ (hF_slice s hs).1) hF_outer
  have hae_fin_slice : ∀ᵐ t ∂μ, ∀ᵐ s ∂volume.restrict (Set.Ioc 0 t),
      stripPairLinfty (stripStreamDx (S.realOperator (t - s) (g s)))
        (stripStreamDy (S.realOperator (t - s) (g s))) ≠ ⊤ := by
    let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1 ∧
      stripPairLinfty (stripStreamDx (S.realOperator (p.1 - p.2) (g p.2)))
        (stripStreamDy (S.realOperator (p.1 - p.2) (g p.2))) = ⊤}
    have hE_meas : MeasurableSet E :=
      (measurableSet_lt measurable_snd measurable_fst).inter
        ((measurable_stripPairLinfty_streamGrad.comp hbase_meas) (measurableSet_singleton ⊤))
    have hE_zero : (μ.prod μ) E = 0 := by
      rw [Measure.prod_apply_symm hE_meas,
        lintegral_eq_zero_iff (measurable_measure_prodMk_right hE_meas)]
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      simp only [Pi.zero_apply]
      have hshift_zero : volume {u | u ∈ Set.Ioc 0 (T - s) ∧
          stripPairLinfty (stripStreamDx (S.realOperator u (g s)))
            (stripStreamDy (S.realOperator u (g s))) = ⊤} = 0 := by
        simpa only [ae_restrict_iff' measurableSet_Ioc, ae_iff, not_imp, not_ne_iff] using
          (lemma_3_1_terzastima ν hν0 (sub_nonneg.mpr hs.2) (g s)).1
      have hpre : (fun x ↦ (x, s)) ⁻¹' E ∩ Set.Ioc 0 T =
          (fun t ↦ t - s) ⁻¹' {u | u ∈ Set.Ioc 0 (T - s) ∧
            stripPairLinfty (stripStreamDx (S.realOperator u (g s)))
              (stripStreamDy (S.realOperator u (g s))) = ⊤} := by
        ext t; simp only [E, Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Ioc]
        exact ⟨fun ⟨⟨hlt, htop⟩, ⟨_, htT⟩⟩ ↦ ⟨⟨sub_pos.mpr hlt, sub_le_sub_right htT s⟩, htop⟩,
          fun ⟨⟨h1, h2⟩, htop⟩ ↦ ⟨⟨by linarith, htop⟩, ⟨by linarith [hs.1], by linarith⟩⟩⟩
      change (volume.restrict (Set.Ioc 0 T)) ((fun x ↦ (x, s)) ⁻¹' E) = 0
      rw [Measure.restrict_apply (hE_meas.preimage measurable_prodMk_right), hpre]
      simpa only [sub_eq_add_neg] using
        (measure_preimage_add_right (volume : Measure ℝ) (-s) _).trans hshift_zero
    have hae_prod : ∀ᵐ p ∂(μ.prod μ), p ∉ E := by
      rw [ae_iff]; simpa only [Classical.not_not, Set.ofPred_mem_eq] using hE_zero
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod, ae_restrict_mem measurableSet_Ioc]
      with t ht ht_mem
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Set.Ioc_subset_Ioc_right ht_mem.2) ht,
      ae_Ioc_lt t] with s hs hlt
    exact fun htop ↦ hs ⟨hlt, htop⟩
  have hae_int_slice : ∀ᵐ t ∂μ, IntegrableOn (fun s ↦ F t s) (Set.Ioc 0 t) volume := by
    have hm : Measurable (fun p : ℝ × ℝ ↦
        if p.2 < p.1 then ENNReal.ofReal (F p.1 p.2) else 0) :=
      (ENNReal.measurable_ofReal.comp hF_meas).ite
        (measurableSet_lt measurable_snd measurable_fst) measurable_const
    have hF_tri_lint : ∫⁻ t, ∫⁻ s,
        (if s < t then ENNReal.ofReal (F t s) else 0) ∂μ ∂μ < ⊤ := by
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hbound : ∀ᵐ s ∂μ, ∫⁻ t, (if s < t then ENNReal.ofReal (F t s) else 0) ∂μ ≤
          ENNReal.ofReal (Real.sqrt T * Real.sqrt (∫ t in s..T, F t s ^ 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [lintegral_Ioc_ite_lt hs]
        have hcs := integral_rpow_mul_rpow_le Real.HolderConjugate.two_two
          (u := fun _ : ℝ ↦ (1 : ℝ)) (v := fun t ↦ F t s ^ 2)
          (fun _ ↦ zero_le_one) (fun _ ↦ sq_nonneg _)
          (integrableOn_const (by simp : volume (Set.Ioc s T) ≠ ⊤))
          ((hF_slice s ⟨hs.1.le, hs.2⟩).1.mono_set Set.Ioc_subset_Icc_self)
        have hsimp : ∀ t, (1 : ℝ) ^ (1 / (2 : ℝ)) * (F t s ^ 2) ^ (1 / (2 : ℝ)) = F t s :=
          fun t ↦ by rw [Real.one_rpow, one_mul, ← Real.sqrt_eq_rpow, Real.sqrt_sq (hF_nn t s)]
        simp_rw [hsimp] at hcs
        rw [← ofReal_integral_eq_lintegral_ofReal hcs.1 (Eventually.of_forall fun _ ↦ hF_nn _ _)]
        refine ENNReal.ofReal_le_ofReal (hcs.2.trans ?_)
        have h1 : (∫ _ in Set.Ioc s T, (1 : ℝ)) ^ (1 / (2 : ℝ)) ≤ Real.sqrt T := by
          rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2), ← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_sqrt (by linarith [hs.1])
        have h2 : (∫ t in Set.Ioc s T, F t s ^ 2) ^ (1 / (2 : ℝ)) =
            Real.sqrt (∫ t in s..T, F t s ^ 2) := by
          rw [← intervalIntegral.integral_of_le hs.2, ← Real.sqrt_eq_rpow]
        rw [h2]; exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      calc _ ≤ ∫⁻ s, ENNReal.ofReal (Real.sqrt T * Real.sqrt (∫ t in s..T, F t s ^ 2)) ∂μ :=
            lintegral_mono_ae hbound
        _ = ENNReal.ofReal (∫ s in Set.Ioc 0 T,
              Real.sqrt T * Real.sqrt (∫ t in s..T, F t s ^ 2)) :=
            (ofReal_integral_eq_lintegral_ofReal
              ((hF_outer.mono_set Set.Ioc_subset_Icc_self).const_mul _)
              (Eventually.of_forall fun _ ↦ by positivity)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_lt_top' hm.aemeasurable.lintegral_prod_right' hF_tri_lint.ne] with t ht hlt
    refine ⟨(hF_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ hF_nn _ _)]
    calc ∫⁻ s in Set.Ioc 0 t, ENNReal.ofReal (F t s)
        = ∫⁻ s in Set.Ioc 0 t, (if s < t then ENNReal.ofReal (F t s) else 0) :=
          lintegral_congr_ae ((ae_Ioc_lt t).mono fun _ hs ↦ by
            dsimp only; rw [ite_eq_left_iff.mpr fun h ↦ (h hs).elim])
      _ ≤ ∫⁻ s, (if s < t then ENNReal.ofReal (F t s) else 0) ∂μ :=
          lintegral_mono_set (Set.Ioc_subset_Ioc_right ht.2)
      _ < ⊤ := hlt
  have hhom := lemma_3_1_terzastima ν hν0 hT ω₀
  have hpt_bound : ∀ᵐ t ∂μ, Ψ t ≤ ENNReal.ofReal (A t + B t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hhom.1, hae_fin_slice, hae_int_slice]
      with t ht hA_fin hfin_t hint_t
    dsimp only [Ψ]; rw [hduhamel_eq t ht, duhamelMild_def, map_add, map_add]
    have hsub_t := integrableOn_poiseuilleSemigroup_sub ν hν0
      (hg_int.mono_set (Set.Ioc_subset_Ioc_right ht.2))
    rw [← stripStreamDx.integral_comp_comm hsub_t, ← stripStreamDy.integral_comp_comm hsub_t]
    have htri := stripPairLinfty_add_le
      (stripStreamDx (S.realOperator t ω₀)) (stripStreamDy (S.realOperator t ω₀))
      (∫ s in Set.Ioc 0 t, stripStreamDx (S.realOperator (t - s) (g s)))
      (∫ s in Set.Ioc 0 t, stripStreamDy (S.realOperator (t - s) (g s)))
    have hint_bd := stripPairLinfty_integral_Ioc_le_of_integrableOn
      (stripStreamDx.integrable_comp hsub_t) (stripStreamDy.integrable_comp hsub_t) hint_t hfin_t
    exact (htri.trans (add_le_add (ENNReal.ofReal_toReal hA_fin).symm.le hint_bd)).trans_eq
      (ENNReal.ofReal_add ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ hF_nn _ _)).symm
  have hae_toReal : ∀ᵐ t ∂μ, (Ψ t).toReal ≤ A t + B t :=
    hpt_bound.mono fun _ ht ↦ (ENNReal.toReal_mono ENNReal.ofReal_ne_top ht).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ hF_nn _ _)))
  have hduhamel_meas : AEStronglyMeasurable (fun t ↦ duhamelMild ν hν0 ω₀ f t) μ :=
    ((continuous_poiseuilleSemigroup_orbit ν hν0 ω₀).aestronglyMeasurable.add
      (aestronglyMeasurable_setIntegral_Ioc_left hbase_meas.aestronglyMeasurable)).congr
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ (hduhamel_eq t ht).symm)
  have hAB_mink := sqrt_integral_add_sq_le (fun _ ↦ ENNReal.toReal_nonneg)
    (fun _ ↦ integral_nonneg fun _ ↦ hF_nn _ _)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hhom.2.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hB_int)
  have hlhs_int : Integrable (fun t ↦ (Ψ t).toReal ^ 2) μ :=
    hAB_mink.1.mono' (((ENNReal.measurable_toReal.comp
      measurable_stripPairLinfty_streamGrad).comp_aemeasurable
        hduhamel_meas.aemeasurable).pow_const 2).aestronglyMeasurable
      (hae_toReal.mono fun _ ht ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (sq_le_sq₀ ENNReal.toReal_nonneg
          (add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ hF_nn _ _))).mpr ht)
  refine ⟨hpt_bound.mono fun _ ht ↦ (ht.trans_lt ENNReal.ofReal_lt_top).ne,
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr hlhs_int, ?_⟩
  have hsqrt_le : Real.sqrt (∫ t in (0 : ℝ)..T, (Ψ t).toReal ^ 2) ≤
      Real.sqrt C_ν * (‖projNonzeroL2 ω₀‖ + ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖) := by
    have h1 : ∫ t in (0 : ℝ)..T, (Ψ t).toReal ^ 2 ≤ ∫ t in (0 : ℝ)..T, (A t + B t) ^ 2 := by
      rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
      exact integral_mono_ae hlhs_int hAB_mink.1 (hae_toReal.mono fun _ ht ↦
        (sq_le_sq₀ ENNReal.toReal_nonneg
          (add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ hF_nn _ _))).mpr ht)
    have hA_bd : Real.sqrt (∫ t in (0 : ℝ)..T, A t ^ 2) ≤ Real.sqrt C_ν * ‖projNonzeroL2 ω₀‖ :=
      (Real.sqrt_le_sqrt hhom.2.2).trans_eq
        (by rw [Real.sqrt_mul hCν_pos.le, Real.sqrt_sq (norm_nonneg _)])
    have hB_bd : Real.sqrt (∫ t in (0 : ℝ)..T, B t ^ 2) ≤
        Real.sqrt C_ν * ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖ := by
      calc _ ≤ ∫ s in (0 : ℝ)..T, Real.sqrt (∫ t in s..T, F t s ^ 2) := hB_le
        _ ≤ ∫ s in (0 : ℝ)..T, Real.sqrt C_ν * ‖projNonzeroL2 (g s)‖ := by
            rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
            exact setIntegral_mono_on (hF_outer.mono_set Set.Ioc_subset_Icc_self)
              ((hg_nz_int.mono_set Set.Ioc_subset_Icc_self).const_mul _) measurableSet_Ioc
              fun s hs ↦ (hF_slice s ⟨hs.1.le, hs.2⟩).2
        _ = Real.sqrt C_ν * ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖ := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hT,
              intervalIntegral.integral_of_le hT]
            congr 1; exact integral_congr_ae (hfg_ae.mono fun _ hs ↦ by dsimp only; rw [hs])
    calc _ ≤ Real.sqrt (∫ t in (0 : ℝ)..T, (A t + B t) ^ 2) := Real.sqrt_le_sqrt h1
      _ ≤ Real.sqrt (∫ t in (0 : ℝ)..T, A t ^ 2) + Real.sqrt (∫ t in (0 : ℝ)..T, B t ^ 2) := by
          rw [intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT,
            intervalIntegral.integral_of_le hT]; exact hAB_mink.2
      _ ≤ Real.sqrt C_ν * ‖projNonzeroL2 ω₀‖ +
            Real.sqrt C_ν * ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖ := add_le_add hA_bd hB_bd
      _ = _ := by ring
  have hscale : (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * ν ^ ((1 : ℝ) / 6) * Real.sqrt C_ν =
      Real.sqrt linearLinftyConst := by
    have h1 : Real.sqrt C_ν = Real.sqrt linearLinftyConst *
        (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) * ν ^ (-(1 : ℝ) / 6) := by
      dsimp only [C_ν]
      rw [Real.sqrt_mul (mul_nonneg linearLinftyConst_pos.le hlog_pos.le),
        Real.sqrt_mul linearLinftyConst_pos.le, Real.sqrt_eq_rpow (|Real.log ν| + 1),
        Real.sqrt_eq_rpow (ν ^ (-(1 : ℝ) / 3)), ← Real.rpow_mul hν0.le]; norm_num
    have hlc : (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hlog_pos]; norm_num
    have hνc : ν ^ ((1 : ℝ) / 6) * ν ^ (-(1 : ℝ) / 6) = 1 := by rw [← Real.rpow_add hν0]; norm_num
    calc _ = Real.sqrt linearLinftyConst *
            ((|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * (|Real.log ν| + 1) ^ ((1 : ℝ) / 2)) *
            (ν ^ ((1 : ℝ) / 6) * ν ^ (-(1 : ℝ) / 6)) := by rw [h1]; ring
      _ = Real.sqrt linearLinftyConst := by rw [hlc, hνc, mul_one, mul_one]
  exact (mul_le_mul_of_nonneg_left hsqrt_le (by positivity)).trans_eq (by
    calc _ = ((|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * ν ^ ((1 : ℝ) / 6) * Real.sqrt C_ν) *
              (‖projNonzeroL2 ω₀‖ + ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖) := by ring
      _ = _ := by rw [hscale])

/-- Explicit universal constant $K$ in the combined inhomogeneous linear inequality
`\eqref{ineq nonlinear}`. -/
def duhamelConstK : ℝ := 3 * linearDxConst + Real.sqrt linearLinftyConst

/-- Definitional formula for `duhamelConstK`. -/
lemma duhamelConstK_def :
    duhamelConstK = 3 * linearDxConst + Real.sqrt linearLinftyConst := by rfl

/-- Positivity of `duhamelConstK`. -/
theorem duhamelConstK_pos : 0 < duhamelConstK := by
  rw [duhamelConstK_def]
  have h1 := linearDxConst_pos; have h2 := linearLinftyConst_pos; positivity

/-- Combined inhomogeneous linear inequality `\eqref{ineq nonlinear}` `(511)`:
$\nu^{2/3} \int_0^T \|\partial_x \tilde{\omega}\|_{L^2}\,dt +
(|\log \nu| + 1)^{-1/2} \nu^{1/6}
(\int_0^T \|\nabla \Delta^{-1} \tilde{\omega}\|_{L^\infty}^2\,dt)^{1/2} \le
K (\|\mathbb{P}_{\neq} \omega_0\|_{L^2} + \int_0^T \|\mathbb{P}_{\neq} f(s)\|_{L^2}\,ds)$. -/
theorem duhamelMild_ineq_nonlinear (ν : ℝ) (hν0 : 0 < ν) {T : ℝ} (hT : 0 ≤ T)
    (ω₀ : StripL2) {f : ℝ → StripL2} (hf : IntegrableOn f (Set.Ioc 0 T) volume) :
    (ν ^ ((2 : ℝ) / 3) * ∫ t in (0 : ℝ)..T, ‖stripPartialX (duhamelMild ν hν0 ω₀ f t)‖) +
      (|Real.log ν| + 1) ^ (-(1 : ℝ) / 2) * ν ^ ((1 : ℝ) / 6) *
        Real.sqrt (∫ t in (0 : ℝ)..T,
          (stripPairLinfty (stripStreamDx (duhamelMild ν hν0 ω₀ f t))
            (stripStreamDy (duhamelMild ν hν0 ω₀ f t))).toReal ^ 2) ≤
      duhamelConstK * (‖projNonzeroL2 ω₀‖ + ∫ s in (0 : ℝ)..T, ‖projNonzeroL2 (f s)‖) := by
  have h1 := (duhamelMild_dx_L1_le ν hν0 hT ω₀ hf).2.2
  have h2 := (duhamelMild_streamGrad_L2_Linfty_le ν hν0 hT ω₀ hf).2.2
  rw [duhamelConstK_def]
  linarith

end Papers.arxiv_2108_11602
