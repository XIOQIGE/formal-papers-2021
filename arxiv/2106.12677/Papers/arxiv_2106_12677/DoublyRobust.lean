module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Statistics.Asymptotic.MEstimator
public import Papers.arxiv_2106_12677.EstimatingEquations
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Nuisance Tangent Space, Orthogonality, and Doubly Robust Sandwich Efficiency

Formalization of §6.1–§6.2 (``, `Eq. (\ref{Gstar})`, Theorem `\ref{1or3}`) and
Web-Appendix A (`Eq. (\ref{2})`, `Eq. (\ref{crossterm})`) of Judith J. Lok, *Optimal estimation of
coarse structural nested mean models with application to initiating ART in HIV infected patients*
(`arXiv:2106.12677`).

## Main declarations

* §1 (`NuisanceTangentSpace`): `nuisanceTerm`, `nuisanceScoreSum`, `nuisanceScoreSpace`
  (`Eq. (\ref{2})`), `estFnG_sub_estFnGStar_mem_nuisanceScoreSpace`,
  `integral_crossterm_memLp_eq_zero`, `integral_crossterm_eq_zero`,
  `condExp_overlineAZero_crossterm_ae_eq_zero` (`Eq. (\ref{crossterm})`),
  `integral_estFnGStar_mul_nuisance_eq_zero`, `integral_inner_estFnGStar_nuisance_eq_zero`,
  `integral_estFnGStar_eq_integral_estFnG`, `integral_estFnGStar_eq_zero` (`Eq. (\ref{Gstar})`).
* §2 (`SandwichEfficiency`, Theorem `\ref{1or3}`): `crossSecondMomentMatrix`,
  `secondMomentMatrix`, `estFnCovMatrix`, `sandwichVar`, `expected_fderiv_estFnGStar_eq_estFnG`,
  `linearSNMM_hasFDerivAt_integral_estFnGStar_eq`,
  `theorem_1or3_covariance_and_sandwich_posSemidef`, `theorem_1or3_asymptotic_normal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. Nuisance Tangent Space, Cross-Term Vanishing, Orthogonality, and Unbiasedness -/

section NuisanceTangentSpace

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Clamps a real number into the unit interval `[0, 1]`. -/
def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)
lemma clampUnit_def : clampUnit = fun x ↦ max 0 (min 1 x) := rfl
lemma clampUnit_apply (x : ℝ) : clampUnit x = max 0 (min 1 x) := rfl
lemma clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
lemma clampUnit_eq_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : clampUnit x = x := by
  simp only [clampUnit, min_eq_right hx.2, max_eq_right hx.1]
private lemma abs_boolInd_sub_clampUnit_le_one (b : Bool) (x : ℝ) :
    |boolInd b - clampUnit x| ≤ 1 := abs_le.mpr
  ⟨by linarith [boolInd_nonneg b, (clampUnit_mem_Icc x).2],
    by linarith [boolInd_le_one b, (clampUnit_mem_Icc x).1]⟩
lemma measurableSet_overlineAZero (m : ℕ) : MeasurableSet (sys.overlineAZero m) :=
  sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
private lemma measurable_clampUnit_propensity (P : Measure Ω) (m : ℕ) :
    Measurable[sys.sigmaL m] (fun ω ↦ clampUnit (propensityCondExp sys P m ω)) :=
  measurable_const.max (measurable_const.min (measurable_propensityCondExp sys P m))
private lemma measurable_boolInd_sub_clampUnit_sigmaH (P : Measure Ω) (m : ℕ) :
    Measurable[sys.sigmaH m]
      (fun ω ↦ boolInd (sys.A m ω) - clampUnit (propensityCondExp sys P m ω)) :=
  (sys.measurable_boolInd_A_sigmaH m).sub ((measurable_clampUnit_propensity sys P m).mono
    (by rw [sys.sigmaH_def]; exact le_sup_left) le_rfl)
private lemma clampUnit_propensity_ae_eq {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    {pm : (Fin (m + 1) → Cov) → ℝ} (hp : (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict
      (sys.overlineAZero m)] propensityCondExp sys P m) :
    (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ clampUnit (propensityCondExp sys P m ω) := by
  filter_upwards [hp, propensityCondExp_mem_Icc_ae sys m] with ω h1 h2
  rw [h1]; simp only [clampUnit, min_eq_right h2.2, max_eq_right h2.1]
lemma outcomeCondExpFn_apply (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) (m k : ℕ) (ω : Ω) :
    outcomeCondExpFn sys P γ ψ m k (sys.histL m ω) = outcomeCondExp sys P γ ψ m k ω :=
  (congrFun (outcomeCondExp_eq_comp sys P γ ψ m k) ω).symm
private lemma memLp_outcomeCondExp {P : Measure Ω}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin p)} {m k : ℕ} (hH : MemLp (mimickingHParam sys γ ψ k) 2 P) :
    MemLp (outcomeCondExp sys P γ ψ m k) 2 (P.restrict (sys.overlineAZero m)) := by
  rw [outcomeCondExp_def, condExpOn_def]; exact (hH.restrict _).condExp one_le_two
lemma memLp_coord {I₁ : Type*} [Fintype I₁] {μ : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I₁} (hX : MemLp X 2 μ) (i : I₁) : MemLp (fun ω ↦ X ω i) 2 μ :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' hX
private lemma memLp_scalar_smul_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Ω} {f : Ω → ℝ} {g : Ω → E} (hf : MemLp f 2 μ)
    (hm : AEStronglyMeasurable (fun ω ↦ f ω • g ω) μ) {C : ℝ} (hC : ∀ ω, ‖g ω‖ ≤ C) :
    MemLp (fun ω ↦ f ω • g ω) 2 μ :=
  (hf.const_mul (max C 0)).mono hm (Eventually.of_forall fun ω ↦ by
    rw [norm_smul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right C 0)]
    exact (mul_le_mul_of_nonneg_left ((hC ω).trans (le_max_left C 0)) (abs_nonneg _)).trans_eq
      (mul_comm _ _))
private lemma memLp_ind_A_sub_pMod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    {pm : (Fin (m + 1) → Cov) → ℝ} {f : Ω → E}
    (hp : (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m) (hfm : AEStronglyMeasurable f (P.restrict (sys.overlineAZero m)))
    (hflp : MemLp f 2 (P.restrict (sys.overlineAZero m))) :
    MemLp ((sys.overlineAZero m).indicator fun ω ↦
      (boolInd (sys.A m ω) - pm (sys.histL m ω)) • f ω) 2 P := by
  have h1 : (fun ω ↦ (boolInd (sys.A m ω) - pm (sys.histL m ω)) • f ω) =ᵐ[P.restrict
      (sys.overlineAZero m)] fun ω ↦ (boolInd (sys.A m ω) -
        clampUnit (propensityCondExp sys P m ω)) • f ω := by
    filter_upwards [clampUnit_propensity_ae_eq sys hp] with ω hω; rw [hω]
  have h2 := hflp.mono (((((measurable_boolInd_sub_clampUnit_sigmaH sys P m).mono
    (sys.sigmaH_le m) le_rfl).aestronglyMeasurable
      (μ := P.restrict (sys.overlineAZero m)))).smul hfm)
    (Eventually.of_forall fun ω ↦ by
      change ‖(boolInd (sys.A m ω) - clampUnit (propensityCondExp sys P m ω)) • f ω‖ ≤ ‖f ω‖
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_boolInd_sub_clampUnit_le_one _ _))
  exact (memLp_indicator_iff_restrict (measurableSet_overlineAZero sys m).nullMeasurableSet).mpr
    (h2.ae_eq h1.symm)
lemma integrable_overlineAZero_smul_A_sub_pMod {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {pm : (Fin (m + 1) → Cov) → ℝ} {B : Ω → ℝ} (qmk : Ω → E)
    (hp : (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m) (hBm : AEStronglyMeasurable B (P.restrict (sys.overlineAZero m)))
    (hB_int : Integrable B (P.restrict (sys.overlineAZero m)))
    (hq_m : AEStronglyMeasurable qmk (P.restrict (sys.overlineAZero m)))
    (hq_bdd : ∃ C : ℝ, ∀ ω, ‖qmk ω‖ ≤ C) :
    Integrable (fun ω ↦ (B ω * (boolInd (sys.A m ω) - pm (sys.histL m ω))) • qmk ω)
      (P.restrict (sys.overlineAZero m)) := by
  obtain ⟨Cq, hCq⟩ := hq_bdd
  have hp_m := ((measurable_boolInd_sub_clampUnit_sigmaH sys P m).mono (sys.sigmaH_le m)
    le_rfl).aestronglyMeasurable (μ := P.restrict (sys.overlineAZero m))
  have hm_fun : AEStronglyMeasurable (fun ω ↦ (B ω * (boolInd (sys.A m ω) -
      clampUnit (propensityCondExp sys P m ω))) • qmk ω) (P.restrict (sys.overlineAZero m)) :=
    ((hBm.mul hp_m).smul hq_m).congr (Eventually.of_forall fun _ ↦ rfl)
  refine ((hB_int.norm.const_mul Cq).mono' hm_fun (Eventually.of_forall fun ω ↦ ?_)).congr (by
    filter_upwards [clampUnit_propensity_ae_eq sys hp] with ω hω; rw [hω])
  rw [norm_smul, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (abs_boolInd_sub_clampUnit_le_one (sys.A m ω) _)
    (abs_nonneg _)) (hCq ω) (norm_nonneg _) (by positivity)).trans_eq (by ring)
private lemma integrable_overlineAZero_mul_A_sub_pMod_real {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {pm : (Fin (m + 1) → Cov) → ℝ} {B : Ω → ℝ}
    (hp : (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m) (hB : Integrable B P) :
    Integrable (fun ω ↦ B ω * (boolInd (sys.A m ω) - pm (sys.histL m ω)))
      (P.restrict (sys.overlineAZero m)) := by
  simpa only [smul_eq_mul, mul_one] using integrable_overlineAZero_smul_A_sub_pMod sys
    (fun _ ↦ (1 : ℝ)) hp hB.aestronglyMeasurable.restrict hB.integrableOn
    aestronglyMeasurable_const ⟨1, fun _ ↦ by norm_num⟩
private lemma memLp_ind_clamp_mul {P : Measure Ω} {E : Set Ω} (hEm : MeasurableSet E)
    {g f : Ω → ℝ} (hg : MemLp g 2 (P.restrict E))
    (hfm : AEStronglyMeasurable (E.indicator fun ω ↦ f ω * g ω) P) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ ω ∈ E, |f ω| ≤ C) : MemLp (E.indicator fun ω ↦ f ω * g ω) 2 P :=
  (((memLp_indicator_iff_restrict hEm.nullMeasurableSet).mpr hg).const_mul C).mono hfm
    (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg hC]
      by_cases h : ω ∈ E
      · simp only [Set.indicator_of_mem h, abs_mul]; exact mul_le_mul_of_nonneg_right (hbd ω h)
          (abs_nonneg _)
      · simp [h])
omit [MeasurableSpace Ω] in
lemma integral_mul_sub_condExp_eq_zero {mΩ : MeasurableSpace Ω} {P : Measure[mΩ] Ω}
    [IsFiniteMeasure P] {m' : MeasurableSpace Ω} (hm' : m' ≤ mΩ) {W H : Ω → ℝ}
    (hWm : AEStronglyMeasurable[m'] W P) (hH : Integrable H P)
    (hWH : Integrable (fun ω ↦ W ω * (H ω - P[H | m'] ω)) P) :
    ∫ ω, W ω * (H ω - P[H | m'] ω) ∂P = 0 := by
  have hWH' : Integrable (W * (H - P[H | m'])) P := hWH
  change ∫ ω, (W * (H - P[H | m'])) ω ∂P = 0
  rw [← integral_condExp hm', integral_congr_ae
    (condExp_mul_of_aestronglyMeasurable_left hWm hWH' (hH.sub integrable_condExp))]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [condExp_sub hH (integrable_condExp : Integrable (P[H | m']) P) m',
    condExp_condExp_of_le (μ := P) (le_rfl : m' ≤ m') hm' (f := H)] with ω h1 h2
  have hd : P[H - P[H | m'] | m'] ω = 0 := by rw [h1, Pi.sub_apply, h2, sub_self]
  change W ω * P[H - P[H | m'] | m'] ω = 0; simp [hd]

/-- Time-`m` nuisance tangent term `1_{\overline{A}_{m-1}=0} (A_m - p_m) r_m(\overline{L}_m)`. -/
def nuisanceTerm {E : Type*} [SMul ℝ E] [Zero E] (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E) (m : ℕ) (ω : Ω) : E := by
  classical exact if ω ∈ sys.overlineAZero m then
    (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) • r m (sys.histL m ω) else 0
lemma nuisanceTerm_def {E : Type*} [SMul ℝ E] [Zero E] (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E) (m : ℕ) (ω : Ω) :
    nuisanceTerm sys pMod r m ω = (sys.overlineAZero m).indicator (fun ω' ↦
      (boolInd (sys.A m ω') - pMod m (sys.histL m ω')) • r m (sys.histL m ω')) ω := by
  classical simp [nuisanceTerm, Set.indicator_apply]
/-- Sum of nuisance tangent terms over `m = 0, ..., K`. -/
def nuisanceScoreSum {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E)
    (ω : Ω) : E := ∑ m ∈ Finset.range (K + 1), nuisanceTerm sys pMod r m ω
lemma nuisanceScoreSum_def {E : Type*} [AddCommMonoid E] [SMul ℝ E]
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) (r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E) (ω : Ω) :
    nuisanceScoreSum sys pMod r ω = ∑ m ∈ Finset.range (K + 1), nuisanceTerm sys pMod r m ω := rfl
/-- Nuisance tangent space `R` of square-integrable propensity score perturbations. -/
def nuisanceScoreSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (P : Measure Ω) (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) : Set (Ω → E) :=
  {h | ∃ r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E, (∀ m ≤ K, Measurable (r m)) ∧ (∀ m ≤ K,
    MemLp (fun ω ↦ r m (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m))) ∧
    h = nuisanceScoreSum sys pMod r}
lemma nuisanceScoreSpace_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P : Measure Ω) (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) :
    nuisanceScoreSpace sys P pMod (E := E) = {h | ∃ r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E,
      (∀ m ≤ K, Measurable (r m)) ∧ (∀ m ≤ K, MemLp (fun ω ↦ r m (sys.histL m ω)) 2
        (P.restrict (sys.overlineAZero m))) ∧ h = nuisanceScoreSum sys pMod r} := rfl
@[simp] lemma mem_nuisanceScoreSpace_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {P : Measure Ω} {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {h : Ω → E} :
    h ∈ nuisanceScoreSpace sys P pMod ↔ ∃ r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E,
      (∀ m ≤ K, Measurable (r m)) ∧ (∀ m ≤ K, MemLp (fun ω ↦ r m (sys.histL m ω)) 2
        (P.restrict (sys.overlineAZero m))) ∧ h = nuisanceScoreSum sys pMod r := Iff.rfl
lemma zero_mem_nuisanceScoreSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (P : Measure Ω) (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) :
    (0 : Ω → E) ∈ nuisanceScoreSpace sys P pMod :=
  ⟨fun _ _ ↦ 0, fun _ _ ↦ measurable_const, fun _ _ ↦ MemLp.zero,
    funext fun ω ↦ by simp [nuisanceScoreSum, nuisanceTerm]⟩
lemma add_mem_nuisanceScoreSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {h₁ h₂ : Ω → E}
    (h1 : h₁ ∈ nuisanceScoreSpace sys P pMod) (h2 : h₂ ∈ nuisanceScoreSpace sys P pMod) :
    h₁ + h₂ ∈ nuisanceScoreSpace sys P pMod := by
  obtain ⟨r₁, hm1, hl1, rfl⟩ := h1; obtain ⟨r₂, hm2, hl2, rfl⟩ := h2
  refine ⟨fun m x ↦ r₁ m x + r₂ m x, fun m h ↦ (hm1 m h).add (hm2 m h),
    fun m h ↦ (hl1 m h).add (hl2 m h), funext fun ω ↦ ?_⟩
  simp only [Pi.add_apply, nuisanceScoreSum, nuisanceTerm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ ↦ by
    by_cases h : ω ∈ sys.overlineAZero m <;> simp [h, smul_add]
lemma smul_mem_nuisanceScoreSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} (c : ℝ) {h : Ω → E}
    (hh : h ∈ nuisanceScoreSpace sys P pMod) : c • h ∈ nuisanceScoreSpace sys P pMod := by
  obtain ⟨r, hrm, hrl, rfl⟩ := hh
  refine ⟨fun m x ↦ c • r m x, fun m hm ↦ (hrm m hm).const_smul c,
    fun m hm ↦ (hrl m hm).const_smul c, funext fun ω ↦ ?_⟩
  simp only [Pi.smul_apply, nuisanceScoreSum, nuisanceTerm_def, Finset.smul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    by_cases h : ω ∈ sys.overlineAZero m <;> simp [h, smul_comm c]
lemma sub_mem_nuisanceScoreSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {h₁ h₂ : Ω → E}
    (h1 : h₁ ∈ nuisanceScoreSpace sys P pMod) (h2 : h₂ ∈ nuisanceScoreSpace sys P pMod) :
    h₁ - h₂ ∈ nuisanceScoreSpace sys P pMod := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ h₂]
  exact add_mem_nuisanceScoreSpace sys h1 (smul_mem_nuisanceScoreSpace sys (-1) h2)
lemma continuousLinearMap_comp_mem_nuisanceScoreSpace {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} (L : E →L[ℝ] F) {h : Ω → E}
    (hh : h ∈ nuisanceScoreSpace sys P pMod) :
    (fun ω ↦ L (h ω)) ∈ nuisanceScoreSpace sys P pMod := by
  obtain ⟨r, hrm, hrl, rfl⟩ := hh
  refine ⟨fun m x ↦ L (r m x), fun m hm ↦ L.continuous.measurable.comp (hrm m hm),
    fun m hm ↦ L.comp_memLp' (hrl m hm), funext fun ω ↦ ?_⟩
  simp only [nuisanceScoreSum, nuisanceTerm_def, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ by
    by_cases h : ω ∈ sys.overlineAZero m <;> simp [h, map_smul]
lemma memLp_nuisanceTerm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω} [IsFiniteMeasure P]
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {r : ∀ m : ℕ, (Fin (m + 1) → Cov) → E}
    (hpMod : IsCorrectPropensityModel sys P pMod) {m : ℕ} (hm : m ≤ K) (hr_m : Measurable (r m))
    (hr_lp : MemLp (fun ω ↦ r m (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m))) :
    MemLp (nuisanceTerm sys pMod r m) 2 P :=
  MemLp.ae_eq (Eventually.of_forall fun ω ↦ (nuisanceTerm_def sys pMod r m ω).symm)
    (memLp_ind_A_sub_pMod sys (hpMod m hm)
      (hr_m.comp (sys.measurable_histL m)).aestronglyMeasurable hr_lp)
lemma memLp_nuisanceScoreSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] {P : Measure Ω}
    [IsFiniteMeasure P] {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    (hpMod : IsCorrectPropensityModel sys P pMod) {h : Ω → E}
    (hh : h ∈ nuisanceScoreSpace sys P pMod) : MemLp h 2 P := by
  obtain ⟨r, hrm, hrl, rfl⟩ := hh
  exact memLp_finsetSum _ fun m hm ↦ let hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    memLp_nuisanceTerm sys hpMod hmK (hrm m hmK) (hrl m hmK)

section GStarAndCrossterm

variable {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
  {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
  {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
  {ψStar : EuclideanSpace ℝ (Fin p)}

private lemma estFnG_eq_sum_ind (ψ : EuclideanSpace ℝ (Fin p)) :
    estFnG sys γ pMod q ψ = fun ω ↦ ∑ m ∈ Finset.range (K + 1),
      ∑ k ∈ Finset.Icc (m + 1) (K + 1), ((sys.overlineAZero m).indicator fun ω' ↦
        (mimickingHParam sys γ ψ k ω' * (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) •
          q m k (sys.histL m ω')) ω := by
  classical refine funext fun ω ↦ ?_; rw [estFnG_def]
  exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
    by_cases h : ω ∈ sys.overlineAZero m <;> simp [h]
private lemma integrable_overlineAZero_smul_term {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {pm : (Fin (m + 1) → Cov) → ℝ} {B : Ω → ℝ}
    {qmk : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hp : (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m) (hBm : AEStronglyMeasurable B (P.restrict (sys.overlineAZero m)))
    (hB_int : Integrable B (P.restrict (sys.overlineAZero m))) (hq_m : Measurable qmk)
    (hq_bdd : ∃ C : ℝ, ∀ x, ‖qmk x‖ ≤ C) :
    Integrable ((sys.overlineAZero m).indicator fun ω ↦
      (B ω * (boolInd (sys.A m ω) - pm (sys.histL m ω))) • qmk (sys.histL m ω)) P := by
  obtain ⟨Cq, hCq⟩ := hq_bdd; rw [integrable_indicator_iff (measurableSet_overlineAZero sys m)]
  exact integrable_overlineAZero_smul_A_sub_pMod sys (fun ω ↦ qmk (sys.histL m ω)) hp hBm hB_int
    (hq_m.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict ⟨Cq, fun _ ↦ hCq _⟩

lemma memLp_estFnG {P : Measure Ω} [IsFiniteMeasure P] {ψ : EuclideanSpace ℝ (Fin p)}
    (hpMod : IsCorrectPropensityModel sys P pMod) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψ m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψ k) 2 P) :
    MemLp (estFnG sys γ pMod q ψ) 2 P := by
  rw [estFnG_eq_sum_ind]; refine memLp_finsetSum _ fun m hm ↦ memLp_finsetSum _ fun k hk ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_icc := Finset.mem_Icc.mp hk
  obtain ⟨Cq, hCq⟩ := hq_bdd m hmK k hk_icc.1 hk_icc.2
  have hprod_m : AEStronglyMeasurable (fun ω ↦ mimickingHParam sys γ ψ k ω •
      q m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)) :=
    ((measurable_mimickingH sys hγ_meas hk_icc.2).smul
      ((hq_meas m hmK k hk_icc.1 hk_icc.2).comp (sys.measurable_histL m))).aestronglyMeasurable
  exact (memLp_ind_A_sub_pMod sys (hpMod m hmK) hprod_m (memLp_scalar_smul_bounded
    ((hH_lp k hk_icc.2).restrict _) hprod_m fun _ ↦ hCq _)).ae_eq
    (Eventually.of_forall fun ω ↦ by
      by_cases h : ω ∈ sys.overlineAZero m <;> simp [h, smul_smul, mul_comm])

/-- Pointwise decomposition `G - G^* ∈ R`. -/
theorem estFnG_sub_estFnGStar_mem_nuisanceScoreSpace {P : Measure Ω}
    (ψ : EuclideanSpace ℝ (Fin p))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψ k) 2 P) :
    (fun ω ↦ estFnG sys γ pMod q ψ ω - estFnGStar sys P γ pMod q ψ ω) ∈
      nuisanceScoreSpace sys P pMod := by
  let r : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p) := fun m hl ↦
    ∑ k ∈ Finset.Icc (m + 1) (K + 1), outcomeCondExpFn sys P γ ψ m k hl • q m k hl
  refine ⟨r, fun m hm ↦ Finset.measurable_sum _ fun k hk ↦ (measurable_outcomeCondExpFn sys P γ ψ
    m k).smul (hq_meas m hm k (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2),
    fun m hm ↦ memLp_finsetSum _ fun k hk ↦ ?_, funext fun ω ↦ ?_⟩
  · have hk_icc := Finset.mem_Icc.mp hk; obtain ⟨Cq, hCq⟩ := hq_bdd m hm k hk_icc.1 hk_icc.2
    have hce_lp : MemLp (fun ω ↦ outcomeCondExpFn sys P γ ψ m k (sys.histL m ω)) 2
        (P.restrict (sys.overlineAZero m)) := by
      simp_rw [outcomeCondExpFn_apply]; exact memLp_outcomeCondExp sys (hH_lp k hk_icc.2)
    exact memLp_scalar_smul_bounded hce_lp (((measurable_outcomeCondExpFn sys P γ ψ m k).smul
      (hq_meas m hm k hk_icc.1 hk_icc.2)).comp (sys.measurable_histL m)).aestronglyMeasurable
      fun _ ↦ hCq _
  · classical rw [estFnG_def, estFnGStar_def, estFnGStarModel_def]
    simp only [nuisanceScoreSum, nuisanceTerm_def, r, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; by_cases h : ω ∈ sys.overlineAZero m
    · simp only [h, ↓reduceIte, Set.indicator_of_mem h, Finset.smul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [← sub_smul, ← sub_mul, sub_sub_cancel, mul_comm, smul_smul]
    · simp [h]

lemma memLp_estFnGStar {P : Measure Ω} [IsFiniteMeasure P] {ψ : EuclideanSpace ℝ (Fin p)}
    (hpMod : IsCorrectPropensityModel sys P pMod) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψ m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψ k) 2 P) :
    MemLp (estFnGStar sys P γ pMod q ψ) 2 P :=
  ((memLp_estFnG sys hpMod hγ_meas hq_meas hq_bdd hH_lp).sub (memLp_nuisanceScoreSpace sys hpMod
    (estFnG_sub_estFnGStar_mem_nuisanceScoreSpace sys ψ hq_meas hq_bdd hH_lp))).ae_eq
    (Eventually.of_forall fun _ ↦ by simp)

lemma outcomeCondExp_ae_eq_condExp_sigmaH_of [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (hcons : IsConsistent sys) {m k : ℕ} (hm : m ≤ K) (hmk : m < k)
    (hk : k ≤ K + 1) (hCI : CondIndep (sys.sigmaG m)
      (MeasurableSpace.comap (sys.A m) inferInstance)
      (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P)
    (hmod_k : ∀ j, m ≤ j → j < k → (fun ω ↦ γ ψStar j k (sys.histL0 j ω))
      =ᵐ[P.restrict (sys.initTimeEq j)] coarseSNMMCondExp sys P j k)
    (hγ_meas_k : ∀ j, m ≤ j → j < k → Measurable (γ ψStar j k))
    (hY0_int : Integrable (sys.Y0 k) P) (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    outcomeCondExp sys P γ ψStar m k =ᵐ[P.restrict (sys.overlineAZero m)]
      P[mimickingHParam sys γ ψStar k | sys.sigmaH m] := by
  rw [ae_eq_restrict_iff_indicator_ae_eq (measurableSet_overlineAZero sys m), outcomeCondExp_def]
  exact (condExpOn_overlineAZero_sigmaL_indicator_ae_eq sys m hH_int).trans <|
    (mimickingH_condExp_sigmaG_ae_eq_of sys hcons hmk.le hk hmod_k hγ_meas_k hY0_int hYm_int
      hH_int).trans <|
    (mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae_of sys hcons hm hmk hk hCI hmod_k hγ_meas_k
      hY0_int hYm_int hH_int).symm

lemma integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero_local {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {B : Ω → ℝ} {pm : (Fin (m + 1) → Cov) → ℝ}
    {qmk : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hp_m : (fun ω ↦ pm (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m) (hBm : AEStronglyMeasurable[sys.sigmaG m] B P)
    (hB_int : Integrable B P) (hq_m : Measurable qmk) (hq_bdd : ∃ C : ℝ, ∀ x, ‖qmk x‖ ≤ C) :
    ∫ ω in sys.overlineAZero m,
      (B ω * (boolInd (sys.A m ω) - pm (sys.histL m ω))) • qmk (sys.histL m ω) ∂P = 0 := by
  obtain ⟨Cq, hCq⟩ := hq_bdd
  have hq_comp : Measurable[sys.sigmaL m] (fun ω ↦ qmk (sys.histL m ω)) :=
    hq_m.comp (Measurable.of_comap_le le_rfl)
  have hres_int := integrable_overlineAZero_smul_A_sub_pMod sys (fun ω ↦ qmk (sys.histL m ω)) hp_m
    (hBm.mono (sys.sigmaG_le m)).restrict hB_int.integrableOn
    (hq_comp.mono (sys.sigmaL_le m) le_rfl).aestronglyMeasurable.restrict ⟨Cq, fun _ ↦ hCq _⟩
  apply PiLp.ext fun i ↦ ?_
  change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω in sys.overlineAZero m,
    (B ω * (boolInd (sys.A m ω) - pm (sys.histL m ω))) • qmk (sys.histL m ω) ∂P) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hres_int]
  have hqi := (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hq_comp
  rw [show (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) ((B ω * (boolInd (sys.A m ω) -
      pm (sys.histL m ω))) • qmk (sys.histL m ω))) = fun ω ↦ (qmk (sys.histL m ω) i * B ω) *
      (boolInd (sys.A m ω) - pm (sys.histL m ω)) from funext fun ω ↦ by
        simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]; ring]
  exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys hp_m
    ((hqi.mono (by rw [sys.sigmaG_def]; exact le_sup_left) le_rfl).aestronglyMeasurable.mul hBm)
    (hB_int.bdd_mul (c := Cq) (hqi.mono (sys.sigmaL_le m) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (qmk (sys.histL m ω)) i).trans (hCq _)))

private lemma integral_crossterm_core [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {s k : ℕ} {ps : (Fin (s + 1) → Cov) → ℝ} (hcons : IsConsistent sys) (hs : s ≤ K)
    (hsk : s < k) (hk : k ≤ K + 1)
    (hCI : CondIndep (sys.sigmaG s) (MeasurableSpace.comap (sys.A s) inferInstance)
      (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le s) P)
    (hmod_k : ∀ j, s ≤ j → j < k → (fun ω ↦ γ ψStar j k (sys.histL0 j ω))
      =ᵐ[P.restrict (sys.initTimeEq j)] coarseSNMMCondExp sys P j k)
    (hpMod_s : (fun ω ↦ ps (sys.histL s ω)) =ᵐ[P.restrict (sys.overlineAZero s)]
      propensityCondExp sys P s) (hγ_meas_k : ∀ j, s ≤ j → j < k → Measurable (γ ψStar j k))
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable[sys.sigmaG s] Z P) (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, s ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P)
    (hWH_int : Integrable (fun ω ↦ (sys.overlineAZero s).indicator
      (fun ω' ↦ Z ω' * (boolInd (sys.A s ω') - clampUnit (propensityCondExp sys P s ω'))) ω *
      mimickingHParam sys γ ψStar k ω) P)
    (hZY_int : Integrable (fun ω ↦ Z ω * P[sys.Y0 k | sys.sigmaG s] ω) P) :
    ∫ ω in sys.overlineAZero s, Z ω * mimickingHParam sys γ ψStar k ω *
      (boolInd (sys.A s ω) - ps (sys.histL s ω)) ∂P = 0 := by
  have hs_set := measurableSet_overlineAZero sys s
  let W : Ω → ℝ := (sys.overlineAZero s).indicator fun ω ↦
    Z ω * (boolInd (sys.A s ω) - clampUnit (propensityCondExp sys P s ω))
  have hWm_H : AEStronglyMeasurable[sys.sigmaH s] W P := ((hZm.mono (sys.sigmaG_le_sigmaH s)).mul
    ((measurable_boolInd_sub_clampUnit_sigmaH sys P s).indicator
      (sys.measurableSet_overlineAZero_sigmaH s)).stronglyMeasurable.aestronglyMeasurable).congr
    (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ sys.overlineAZero s <;> simp [W, h])
  have hcongr : (fun ω ↦ Z ω * mimickingHParam sys γ ψStar k ω * (boolInd (sys.A s ω) -
      ps (sys.histL s ω))) =ᵐ[P.restrict (sys.overlineAZero s)]
      fun ω ↦ W ω * mimickingHParam sys γ ψStar k ω := by
    filter_upwards [ae_restrict_mem hs_set, clampUnit_propensity_ae_eq sys hpMod_s] with ω hm hω
    simp only [W, Set.indicator_of_mem hm, hω]; ring
  have hind_eq : (sys.overlineAZero s).indicator (fun ω ↦ W ω * mimickingHParam sys γ ψStar k ω) =
      W * mimickingHParam sys γ ψStar k :=
    funext fun ω ↦ by by_cases h : ω ∈ sys.overlineAZero s <;> simp [W, h]
  rw [setIntegral_congr_ae hs_set ((ae_restrict_iff' hs_set).mp hcongr),
    ← integral_indicator hs_set, hind_eq, ← integral_condExp (sys.sigmaH_le s),
    integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hWm_H hWH_int hH_int)]
  let ZY : Ω → ℝ := fun ω ↦ Z ω * P[sys.Y0 k | sys.sigmaG s] ω
  have h1 : (fun ω ↦ W ω * P[mimickingHParam sys γ ψStar k | sys.sigmaH s] ω) =ᵐ[P]
      (sys.overlineAZero s).indicator fun ω ↦
        ZY ω * (boolInd (sys.A s ω) - clampUnit (propensityCondExp sys P s ω)) := by
    filter_upwards [mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae_of sys hcons hs hsk hk hCI hmod_k
      hγ_meas_k hY0_int hYm_int hH_int] with ω hω
    by_cases hmem : ω ∈ sys.overlineAZero s
    · simp only [Set.indicator_of_mem hmem] at hω; dsimp only [W, ZY]
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, hω]; ring
    · simp [W, hmem]
  have h2 : ((sys.overlineAZero s).indicator fun ω ↦
      ZY ω * (boolInd (sys.A s ω) - clampUnit (propensityCondExp sys P s ω))) =ᵐ[P]
      (sys.overlineAZero s).indicator fun ω ↦ ZY ω * (boolInd (sys.A s ω) - ps (sys.histL s ω)) :=
    (ae_eq_restrict_iff_indicator_ae_eq hs_set).mp (by
      filter_upwards [clampUnit_propensity_ae_eq sys hpMod_s] with ω hω; rw [hω])
  change ∫ ω, W ω * P[mimickingHParam sys γ ψStar k | sys.sigmaH s] ω ∂P = 0
  rw [integral_congr_ae (h1.trans h2), integral_indicator hs_set]
  exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys hpMod_s
    (hZm.mul stronglyMeasurable_condExp.aestronglyMeasurable) hZY_int

/-- Cross-term vanishing in `L^2` test-function form for all `s ≤ K` and `k ≤ K + 1`. -/
theorem integral_crossterm_memLp_eq_zero [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k)) {s k : ℕ} (hs : s ≤ K) (hk : k ≤ K + 1)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable[sys.sigmaG s] Z P) (hZ_lp : MemLp Z 2 P)
    (hY0_lp : MemLp (sys.Y0 k) 2 P) (hYm_int : ∀ j, s ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_lp : MemLp (mimickingHParam sys γ ψStar k) 2 P) :
    ∫ ω in sys.overlineAZero s, Z ω * mimickingHParam sys γ ψStar k ω *
      (boolInd (sys.A s ω) - pMod s (sys.histL s ω)) ∂P = 0 := by
  have hs_set := measurableSet_overlineAZero sys s
  by_cases hsk : s < k
  · let W : Ω → ℝ := (sys.overlineAZero s).indicator fun ω ↦
      Z ω * (boolInd (sys.A s ω) - clampUnit (propensityCondExp sys P s ω))
    have hW_lp : MemLp W 2 P := (memLp_ind_clamp_mul hs_set
      (f := fun ω ↦ boolInd (sys.A s ω) - clampUnit (propensityCondExp sys P s ω))
      (hZ_lp.restrict _) ((((hZm.mono (sys.sigmaG_le s)).mul
        ((measurable_boolInd_sub_clampUnit_sigmaH sys P s).mono (sys.sigmaH_le s)
          le_rfl).aestronglyMeasurable).indicator hs_set).congr
        (Eventually.of_forall fun ω ↦ by
          by_cases h : ω ∈ sys.overlineAZero s <;> simp [h, mul_comm]))
      zero_le_one fun ω _ ↦ abs_boolInd_sub_clampUnit_le_one _ _).ae_eq (Eventually.of_forall
        fun ω ↦ by by_cases h : ω ∈ sys.overlineAZero s <;> simp [W, h, mul_comm])
    exact integral_crossterm_core sys hcons hs hsk hk (hnuc s hs k hsk hk)
      (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (hpMod s hs) (fun j _ _ ↦ hγ_meas j (by omega) k)
      hZm (hY0_lp.integrable one_le_two) hYm_int (hH_lp.integrable one_le_two)
      (hW_lp.integrable_mul hH_lp) (hZ_lp.integrable_mul (hY0_lp.condExp one_le_two))
  · have hks : k ≤ s := Nat.le_of_not_lt hsk
    have hY_ind_eq : (sys.overlineAZero s).indicator (sys.Y k) =
        (sys.overlineAZero s).indicator (mimickingHParam sys γ ψStar k) := by
      ext ω; by_cases hmem : ω ∈ sys.overlineAZero s
      · simp only [Set.indicator_of_mem hmem, mimickingHParam_def]
        exact (mimickingH_of_initTime_ge sys (γ ψStar) (hks.trans
          ((sys.mem_overlineAZero_iff_le_initTime (hs.trans (Nat.le_succ K))).mp hmem))).symm
      · simp [hmem]
    have hcongr : (fun ω ↦ Z ω * mimickingHParam sys γ ψStar k ω * (boolInd (sys.A s ω) -
        pMod s (sys.histL s ω))) =ᵐ[P.restrict (sys.overlineAZero s)]
        fun ω ↦ (Z ω * (sys.overlineAZero s).indicator (sys.Y k) ω) *
          (boolInd (sys.A s ω) - pMod s (sys.histL s ω)) :=
      ae_restrict_of_forall_mem hs_set fun ω hmem ↦ by simp only [Set.indicator_of_mem hmem,
        mimickingHParam_def, mimickingH_of_initTime_ge sys (γ ψStar) (hks.trans
          ((sys.mem_overlineAZero_iff_le_initTime (hs.trans (Nat.le_succ K))).mp hmem))]
    rw [setIntegral_congr_ae hs_set ((ae_restrict_iff' hs_set).mp hcongr)]
    exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys (hpMod s hs)
      (hZm.mul ((((sys.measurable_Y_sigmaL hks).mono (by rw [sys.sigmaG_def]; exact le_sup_left)
        le_rfl).indicator (sys.measurableSet_overlineAZero_sigmaG s)).aestronglyMeasurable))
      (hZ_lp.integrable_mul (hY_ind_eq ▸ hH_lp.indicator hs_set.nullMeasurableSet))

/-- Cross-term vanishing for any bounded `sigmaG s`-measurable test function `Z`. -/
theorem integral_crossterm_eq_zero [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k)) {s k : ℕ} (hs : s ≤ K) (hsk : s < k)
    (hk : k ≤ K + 1) {Z : Ω → ℝ} (hZm : AEStronglyMeasurable[sys.sigmaG s] Z P)
    (hZ_bdd : ∃ C : ℝ, ∀ ω, |Z ω| ≤ C) (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, s ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω in sys.overlineAZero s, Z ω * mimickingHParam sys γ ψStar k ω *
      (boolInd (sys.A s ω) - pMod s (sys.histL s ω)) ∂P = 0 := by
  obtain ⟨C, hC⟩ := hZ_bdd; have hs_set := measurableSet_overlineAZero sys s
  refine integral_crossterm_core sys hcons hs hsk hk (hnuc s hs k hsk hk)
    (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (hpMod s hs) (fun j _ _ ↦ hγ_meas j (by omega) k)
    hZm hY0_int hYm_int hH_int (hH_int.bdd_mul (c := C) (((hZm.mono (sys.sigmaG_le s)).mul
      ((measurable_boolInd_sub_clampUnit_sigmaH sys P s).mono (sys.sigmaH_le s)
        le_rfl).aestronglyMeasurable).indicator hs_set) (Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs]; by_cases hmem : ω ∈ sys.overlineAZero s
      · simp only [Set.indicator_of_mem hmem, abs_mul]
        exact (mul_le_mul (hC ω) (abs_boolInd_sub_clampUnit_le_one (sys.A s ω) _) (abs_nonneg _)
          ((abs_nonneg _).trans (hC ω))).trans_eq (mul_one C)
      · simp [hmem, (abs_nonneg (Z ω)).trans (hC ω)]))
    ((integrable_condExp : Integrable (P[sys.Y0 k | sys.sigmaG s]) P).bdd_mul (c := C)
      (hZm.mono (sys.sigmaG_le s)) (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hC ω))

/-- Conditional expectation formulation of cross-term vanishing on `\overline{A}_{s-1} = 0`. -/
theorem condExp_overlineAZero_crossterm_ae_eq_zero [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k)) {s k : ℕ} (hs : s ≤ K) (hsk : s < k)
    (hk : k ≤ K + 1) (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, s ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    P[(sys.overlineAZero s).indicator fun ω ↦ mimickingHParam sys γ ψStar k ω *
      (boolInd (sys.A s ω) - pMod s (sys.histL s ω)) | sys.sigmaG s] =ᵐ[P] 0 := by
  have hs_set := measurableSet_overlineAZero sys s
  refine (ae_eq_condExp_of_forall_setIntegral_eq (sys.sigmaG_le s)
    ((integrable_indicator_iff hs_set).mpr (integrable_overlineAZero_mul_A_sub_pMod_real sys
      (hpMod s hs) hH_int)) (fun _ _ _ ↦ integrableOn_zero) (fun t ht _ ↦ ?_)
    stronglyMeasurable_zero.aestronglyMeasurable).symm
  have hind : t.indicator ((sys.overlineAZero s).indicator fun ω ↦
      mimickingHParam sys γ ψStar k ω * (boolInd (sys.A s ω) - pMod s (sys.histL s ω))) =
      (sys.overlineAZero s).indicator (fun ω ↦ t.indicator (fun _ ↦ (1 : ℝ)) ω *
        mimickingHParam sys γ ψStar k ω * (boolInd (sys.A s ω) - pMod s (sys.histL s ω))) := by
    ext ω; by_cases hts : ω ∈ t <;> by_cases hs' : ω ∈ sys.overlineAZero s <;> simp [hts, hs']
  simp only [integral_zero]; rw [← integral_indicator (sys.sigmaG_le s _ ht), hind,
    integral_indicator hs_set]
  exact (integral_crossterm_eq_zero sys hcons hnuc hmod hpMod hγ_meas hs hsk hk
    (stronglyMeasurable_const.indicator ht).aestronglyMeasurable
    ⟨1, fun ω ↦ by by_cases h : ω ∈ t <;> simp [h]⟩ hY0_int hYm_int hH_int).symm

private lemma integral_estFnGStar_summand_mul_nuisanceTerm_eq_zero [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k)) {m k s : ℕ} (hm : m ≤ K) (hmk : m < k)
    (hk : k ≤ K + 1) (hs : s ≤ K) {q_mk : (Fin (m + 1) → Cov) → ℝ}
    {r_s : (Fin (s + 1) → Cov) → ℝ} (hq_meas : Measurable q_mk)
    (hq_bdd : ∃ C : ℝ, ∀ x, |q_mk x| ≤ C) (hr_meas : Measurable r_s)
    (hr_lp : MemLp (fun ω ↦ r_s (sys.histL s ω)) 2 (P.restrict (sys.overlineAZero s)))
    (hY0_lp : MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ j, min m s ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_lp : MemLp (mimickingHParam sys γ ψStar k) 2 P) :
    ∫ ω in sys.overlineAZero m, (mimickingHParam sys γ ψStar k ω - outcomeCondExpFn sys P γ
      ψStar m k (sys.histL m ω)) * (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) * q_mk
      (sys.histL m ω) * ((sys.overlineAZero s).indicator (fun ω' ↦ (boolInd (sys.A s ω') -
        pMod s (sys.histL s ω')) * r_s (sys.histL s ω')) ω) ∂P = 0 := by
  obtain ⟨Cq0, hCq0⟩ := hq_bdd; let Cq := max Cq0 0
  have hCq : ∀ x, |q_mk x| ≤ Cq := fun x ↦ (hCq0 x).trans (le_max_left _ _)
  have hCq_nn : 0 ≤ Cq := le_max_right _ _
  have hm_set := measurableSet_overlineAZero sys m
  have hs_set := measurableSet_overlineAZero sys s
  have hH_int := hH_lp.integrable one_le_two
  have hLm_H : sys.sigmaL m ≤ sys.sigmaH m := by rw [sys.sigmaH_def]; exact le_sup_left
  let fIn : Ω → ℝ := fun ω ↦
    (boolInd (sys.A m ω) - clampUnit (propensityCondExp sys P m ω)) * q_mk (sys.histL m ω)
  have hfIn_H : Measurable[sys.sigmaH m] fIn :=
    (measurable_boolInd_sub_clampUnit_sigmaH sys P m).mul
      ((hq_meas.comp (Measurable.of_comap_le le_rfl)).mono hLm_H le_rfl)
  have hfIn_bd : ∀ ω, |fIn ω| ≤ Cq := fun ω ↦ by
    rw [abs_mul]; exact (mul_le_mul (abs_boolInd_sub_clampUnit_le_one _ _) (hCq _)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul Cq)
  by_cases hsm : s ≤ m
  · have hsub := sys.overlineAZero_antitone hsm
    let W : Ω → ℝ := (sys.overlineAZero m).indicator fun ω ↦ fIn ω *
      (boolInd (sys.A s ω) - clampUnit (propensityCondExp sys P s ω)) * r_s (sys.histL s ω)
    have hAs_H : Measurable[sys.sigmaH m] (fun ω ↦ boolInd (sys.A s ω)) := @measurable_boolInd Ω
      (sys.sigmaH m) (sys.A s) ((sys.measurable_A_sigmaABefore (Nat.lt_succ_of_le hsm)).mono
        (by rw [sys.sigmaH_def]; exact le_sup_right) le_rfl)
    have hLs_H : sys.sigmaL s ≤ sys.sigmaH m := (sys.sigmaL_mono hsm).trans hLm_H
    have hWm_H : AEStronglyMeasurable[sys.sigmaH m] W P := ((hfIn_H.mul (hAs_H.sub
      ((measurable_clampUnit_propensity sys P s).mono hLs_H le_rfl))).mul ((hr_meas.comp
      (Measurable.of_comap_le le_rfl)).mono hLs_H le_rfl)).indicator
      (sys.measurableSet_overlineAZero_sigmaH m) |>.aestronglyMeasurable (μ := P)
    have hW_lp := memLp_ind_clamp_mul hm_set
      (hr_lp.mono_measure (Measure.restrict_mono hsub le_rfl))
      (hWm_H.mono (sys.sigmaH_le m)) hCq_nn fun ω _ ↦ by
        rw [abs_mul]; exact (mul_le_mul (hfIn_bd ω) (abs_boolInd_sub_clampUnit_le_one _ _)
          (abs_nonneg _) hCq_nn).trans_eq (mul_one Cq)
    have hce_H := outcomeCondExp_ae_eq_condExp_sigmaH_of sys hcons hm hmk hk (hnuc m hm k hmk hk)
      (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (fun j _ _ ↦ hγ_meas j (by omega) k)
      (hY0_lp.integrable one_le_two) (fun j hj hjk ↦ hYm_int j (le_trans (min_le_left _ _) hj)
      hjk) hH_int
    have hcongr : (fun ω ↦ (mimickingHParam sys γ ψStar k ω - outcomeCondExpFn sys P γ ψStar m k
        (sys.histL m ω)) * (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) * q_mk (sys.histL m ω)
        * ((sys.overlineAZero s).indicator (fun ω' ↦ (boolInd (sys.A s ω') - pMod s
          (sys.histL s ω')) * r_s (sys.histL s ω')) ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
        fun ω ↦ W ω * (mimickingHParam sys γ ψStar k ω -
          P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω) := by
      filter_upwards [ae_restrict_mem hm_set, clampUnit_propensity_ae_eq sys (hpMod m hm),
        ae_restrict_of_ae_restrict_of_subset hsub (clampUnit_propensity_ae_eq sys (hpMod s hs)),
        hce_H] with ω hmem hpm hps hce
      simp only [W, fIn, Set.indicator_of_mem hmem, Set.indicator_of_mem (hsub hmem), hpm, hps,
        outcomeCondExpFn_apply, hce]; ring
    rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hcongr),
      ← integral_indicator hm_set, show (sys.overlineAZero m).indicator (fun ω ↦ W ω *
        (mimickingHParam sys γ ψStar k ω - P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω)) =
        fun ω ↦ W ω * (mimickingHParam sys γ ψStar k ω -
          P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω) from funext fun ω ↦ by
            by_cases h : ω ∈ sys.overlineAZero m <;> simp [W, h]]
    exact integral_mul_sub_condExp_eq_zero (sys.sigmaH_le m) hWm_H hH_int
      (hW_lp.integrable_mul (hH_lp.sub (hH_lp.condExp (m := sys.sigmaH m) one_le_two)))
  · have hms : m < s := lt_of_not_ge hsm; have hsub := sys.overlineAZero_antitone hms.le
    have hHm_Gs := (sys.sigmaH_le_sigmaG_succ m).trans (sys.sigmaG_mono (Nat.succ_le_of_lt hms))
    let Z₁ : Ω → ℝ := (sys.overlineAZero s).indicator fun ω ↦ fIn ω * r_s (sys.histL s ω)
    let Z₂ : Ω → ℝ := (sys.overlineAZero s).indicator fun ω ↦
      outcomeCondExpFn sys P γ ψStar m k (sys.histL m ω) * fIn ω * r_s (sys.histL s ω)
    have hr_Gs : Measurable[sys.sigmaG s] (fun ω ↦ r_s (sys.histL s ω)) := (hr_meas.comp
      (Measurable.of_comap_le le_rfl)).mono (by rw [sys.sigmaG_def]; exact le_sup_left) le_rfl
    have hZ₁_mG : AEStronglyMeasurable[sys.sigmaG s] Z₁ P := (((hfIn_H.mono hHm_Gs le_rfl).mul
      hr_Gs).indicator (sys.measurableSet_overlineAZero_sigmaG s)).aestronglyMeasurable
    have hZ₁_lp : MemLp Z₁ 2 P := memLp_ind_clamp_mul hs_set hr_lp (hZ₁_mG.mono (sys.sigmaG_le s))
      hCq_nn fun ω _ ↦ hfIn_bd ω
    have he_H : Measurable[sys.sigmaH m] (fun ω ↦ outcomeCondExpFn sys P γ ψStar m k
        (sys.histL m ω)) := ((measurable_outcomeCondExpFn sys P γ ψStar m k).comp
        (Measurable.of_comap_le le_rfl)).mono hLm_H le_rfl
    have hZ₂_mG : AEStronglyMeasurable[sys.sigmaG s] Z₂ P :=
      ((((he_H.mono hHm_Gs le_rfl).mul (hfIn_H.mono hHm_Gs le_rfl)).mul hr_Gs).indicator
        (sys.measurableSet_overlineAZero_sigmaG s)).aestronglyMeasurable (μ := P)
    have hZ₂_int : Integrable Z₂ P := ((memLp_ind_clamp_mul hs_set
      (((memLp_outcomeCondExp sys hH_lp).mono_measure (Measure.restrict_mono hsub le_rfl)).ae_eq
        (Eventually.of_forall fun ω ↦ (outcomeCondExpFn_apply sys P γ ψStar m k ω).symm))
      ((((hfIn_H.mono hHm_Gs le_rfl).mul (he_H.mono hHm_Gs le_rfl)).indicator
        (sys.measurableSet_overlineAZero_sigmaG s)).mono (sys.sigmaG_le s)
        le_rfl).aestronglyMeasurable hCq_nn fun ω _ ↦ hfIn_bd ω).integrable_mul
      ((memLp_indicator_iff_restrict hs_set.nullMeasurableSet).mpr hr_lp)).congr
      (Eventually.of_forall fun ω ↦ by
        by_cases h : ω ∈ sys.overlineAZero s <;> simp [Z₂, h, mul_comm])
    have h1_int : Integrable (fun ω ↦ Z₁ ω * mimickingHParam sys γ ψStar k ω *
        (boolInd (sys.A s ω) - pMod s (sys.histL s ω))) (P.restrict (sys.overlineAZero s)) :=
      (integrable_overlineAZero_mul_A_sub_pMod_real sys (hpMod s hs)
        (hZ₁_lp.integrable_mul hH_lp)).congr (Eventually.of_forall fun _ ↦ rfl)
    have h2_int := integrable_overlineAZero_mul_A_sub_pMod_real sys (hpMod s hs) hZ₂_int
    have hres_eq : ∫ ω in sys.overlineAZero m, (mimickingHParam sys γ ψStar k ω - outcomeCondExpFn
        sys P γ ψStar m k (sys.histL m ω)) * (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) *
        q_mk (sys.histL m ω) * ((sys.overlineAZero s).indicator (fun ω' ↦ (boolInd (sys.A s ω') -
        pMod s (sys.histL s ω')) * r_s (sys.histL s ω')) ω) ∂P =
        ∫ ω in sys.overlineAZero s, Z₁ ω * mimickingHParam sys γ ψStar k ω *
          (boolInd (sys.A s ω) - pMod s (sys.histL s ω)) ∂P -
        ∫ ω in sys.overlineAZero s, Z₂ ω * (boolInd (sys.A s ω) - pMod s (sys.histL s ω)) ∂P := by
      rw [← integral_sub h1_int h2_int, ← integral_indicator hm_set, ← integral_indicator hs_set]
      refine integral_congr_ae ?_
      filter_upwards [(ae_eq_restrict_iff_indicator_ae_eq hs_set).mp
        (ae_restrict_of_ae_restrict_of_subset hsub (clampUnit_propensity_ae_eq sys (hpMod m hm)))]
        with ω hpm
      by_cases hmem_s : ω ∈ sys.overlineAZero s
      · simp only [Set.indicator_of_mem hmem_s, Set.indicator_of_mem (hsub hmem_s),
          Z₁, Z₂, fIn] at hpm ⊢; rw [hpm]; ring
      · by_cases hmem_m : ω ∈ sys.overlineAZero m <;> simp [hmem_m, hmem_s]
    rw [hres_eq, integral_crossterm_memLp_eq_zero sys hcons hnuc hmod hpMod hγ_meas hs hk hZ₁_mG
      hZ₁_lp hY0_lp (fun j hj hjk ↦ hYm_int j (le_trans (min_le_right _ _) hj) hjk) hH_lp,
      integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys (hpMod s hs) hZ₂_mG
        hZ₂_int, sub_zero]

private lemma integral_estFnGStar_component_mul_nuisance_eq_zero [StandardBorelSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {h : Ω → ℝ} (hh : h ∈ nuisanceScoreSpace sys P pMod) (i : Fin p) :
    ∫ ω, estFnGStar sys P γ pMod q ψStar ω i * h ω ∂P = 0 := by
  obtain ⟨r, hr_meas, hr_lp, rfl⟩ := hh
  have hterm_int : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      ∀ s ∈ Finset.range (K + 1), Integrable ((sys.overlineAZero m).indicator fun ω ↦
        (mimickingHParam sys γ ψStar k ω - outcomeCondExpFn sys P γ ψStar m k (sys.histL m ω)) *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) * q m k (sys.histL m ω) i *
          nuisanceTerm sys pMod r s ω) P := fun m hm k hk s hs ↦ by
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); have hk_icc := Finset.mem_Icc.mp hk
    obtain ⟨Cq, hCq⟩ := hq_bdd m hmK k hk_icc.1 hk_icc.2
    have hdiff_lp : MemLp ((sys.overlineAZero m).indicator fun ω ↦ mimickingHParam sys γ ψStar k ω
        - outcomeCondExpFn sys P γ ψStar m k (sys.histL m ω)) 2 P := by
      rw [memLp_indicator_iff_restrict (measurableSet_overlineAZero sys m).nullMeasurableSet]
      simp_rw [outcomeCondExpFn_apply]
      exact ((hH_lp k hk_icc.2).restrict _).sub (memLp_outcomeCondExp sys (hH_lp k hk_icc.2))
    have hnuis_lp := memLp_nuisanceTerm sys hpMod hsK (hr_meas s hsK) (hr_lp s hsK)
    have hqr_m : AEStronglyMeasurable (fun ω ↦ nuisanceTerm sys pMod r s ω *
        q m k (sys.histL m ω) i) (P.restrict (sys.overlineAZero m)) :=
      hnuis_lp.aestronglyMeasurable.restrict.mul (((EuclideanSpace.proj (𝕜 := ℝ)
        i).continuous.measurable.comp ((hq_meas m hmK k hk_icc.1 hk_icc.2).comp
          (sys.measurable_histL m))).aestronglyMeasurable.restrict)
    refine (hdiff_lp.integrable_mul (memLp_ind_A_sub_pMod sys (hpMod m hmK) hqr_m
      (memLp_scalar_smul_bounded (hnuis_lp.restrict _) hqr_m fun ω ↦
        (PiLp.norm_apply_le (q m k (sys.histL m ω)) i).trans (hCq _)))).congr
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [Pi.mul_apply, Set.indicator_of_mem hmem, smul_eq_mul]; ring
    · simp [hmem]
  have hsum_eq : (fun ω ↦ estFnGStar sys P γ pMod q ψStar ω i * nuisanceScoreSum sys pMod r ω) =
      fun ω ↦ ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
        ∑ s ∈ Finset.range (K + 1), ((sys.overlineAZero m).indicator fun ω' ↦ (mimickingHParam sys
          γ ψStar k ω' - outcomeCondExpFn sys P γ ψStar m k (sys.histL m ω')) * (boolInd (sys.A m
          ω') - pMod m (sys.histL m ω')) * q m k (sys.histL m ω') i *
          nuisanceTerm sys pMod r s ω') ω := by
    classical refine funext fun ω ↦ ?_; rw [estFnGStar_def, estFnGStarModel_def, nuisanceScoreSum]
    simp only [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases hm_mem : ω ∈ sys.overlineAZero m <;> simp [hm_mem, smul_eq_mul, mul_assoc]
  rw [hsum_eq, integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun k hk ↦
    integrable_finsetSum _ (hterm_int m hm k hk)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [integral_finsetSum _ fun k hk ↦ integrable_finsetSum _ (hterm_int m hm k hk)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_; rw [integral_finsetSum _ (hterm_int m hm k hk)]
  refine Finset.sum_eq_zero fun s hs ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs); have hk_icc := Finset.mem_Icc.mp hk
  obtain ⟨Cq, hCq⟩ := hq_bdd m hmK k hk_icc.1 hk_icc.2
  rw [integral_indicator (measurableSet_overlineAZero sys m)]
  simpa only [nuisanceTerm_def, smul_eq_mul, Function.comp_apply, EuclideanSpace.coe_proj] using
    integral_estFnGStar_summand_mul_nuisanceTerm_eq_zero sys hcons hnuc hmod hpMod hγ_meas hmK
      hk_icc.1 hk_icc.2 hsK ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (hq_meas m hmK k hk_icc.1 hk_icc.2))
      ⟨Cq, fun x ↦ (PiLp.norm_apply_le (q m k x) i).trans (hCq x)⟩ (hr_meas s hsK) (hr_lp s hsK)
      (hY0_lp k hk_icc.2) (fun j _ hjk ↦ hYm_int j k hjk hk_icc.2) (hH_lp k hk_icc.2)

/-- Entrywise outer-product orthogonality `E[G^*_i h_j] = 0` for any `h ∈ nuisanceScoreSpace`. -/
theorem integral_estFnGStar_mul_nuisance_eq_zero [StandardBorelSpace Ω] {p' : ℕ} {P : Measure Ω}
    [IsFiniteMeasure P] (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {h : Ω → EuclideanSpace ℝ (Fin p')} (hh : h ∈ nuisanceScoreSpace sys P pMod)
    (i : Fin p) (j : Fin p') : ∫ ω, estFnGStar sys P γ pMod q ψStar ω i * h ω j ∂P = 0 :=
  integral_estFnGStar_component_mul_nuisance_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas
    hq_bdd hY0_lp hYm_int hH_lp
    (continuousLinearMap_comp_mem_nuisanceScoreSpace sys (EuclideanSpace.proj (𝕜 := ℝ) j) hh) i

/-- Orthogonality of `estFnGStar` to the nuisance tangent space `nuisanceScoreSpace`. -/
theorem integral_inner_estFnGStar_nuisance_eq_zero [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {h : Ω → EuclideanSpace ℝ (Fin p)} (hh : h ∈ nuisanceScoreSpace sys P pMod) :
    ∫ ω, ⟪estFnGStar sys P γ pMod q ψStar ω, h ω⟫_ℝ ∂P = 0 := by
  have hG_lp := memLp_estFnGStar sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hh_lp := memLp_nuisanceScoreSpace sys hpMod hh
  simp_rw [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [integral_finsetSum (f := fun i ω ↦ h ω i * estFnGStar sys P γ pMod q ψStar ω i) _
    fun i _ ↦ ((memLp_coord hh_lp i).integrable_mul (memLp_coord hG_lp i)).congr
      (Eventually.of_forall fun _ ↦ rfl)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_; simp_rw [mul_comm (h _ i)]
  exact integral_estFnGStar_mul_nuisance_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd
    hY0_lp hYm_int hH_lp hh i i

lemma integral_estFnGStarModel_eq_integral_estFnG {P : Measure Ω} [IsFiniteMeasure P]
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ) (ψ : EuclideanSpace ℝ (Fin p))
    (hpMod : IsCorrectPropensityModel sys P pMod) (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψ m k))
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψ k) P) :
    ∫ ω, estFnGStarModel sys γ pMod eMod q ψ ω ∂P = ∫ ω, estFnG sys γ pMod q ψ ω ∂P := by
  have hdiff_int : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      Integrable ((sys.overlineAZero m).indicator fun ω ↦ (eMod m k (sys.histL m ω) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)) P :=
    fun m hm k hk ↦ have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hk_icc := Finset.mem_Icc.mp hk
      integrable_overlineAZero_smul_term sys (hpMod m hmK) (((he_meas m hmK k hk_icc.1
        hk_icc.2).comp (sys.measurable_histL m)).aestronglyMeasurable.restrict) (he_int m hmK k
        hk_icc.1 hk_icc.2) (hq_meas m hmK k hk_icc.1 hk_icc.2) (hq_bdd m hmK k hk_icc.1 hk_icc.2)
  have hG_int : Integrable (estFnG sys γ pMod q ψ) P := by
    rw [estFnG_eq_sum_ind]; exact integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun
      k hk ↦ have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hk_icc := Finset.mem_Icc.mp hk
      integrable_overlineAZero_smul_term sys (hpMod m hmK) (measurable_mimickingH sys hγ_meas
        hk_icc.2).aestronglyMeasurable.restrict (hH_int k hk_icc.2).integrableOn
        (hq_meas m hmK k hk_icc.1 hk_icc.2) (hq_bdd m hmK k hk_icc.1 hk_icc.2)
  have hdiff_eq : (fun ω ↦ estFnG sys γ pMod q ψ ω - estFnGStarModel sys γ pMod eMod q ψ ω) =
      fun ω ↦ ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
        ((sys.overlineAZero m).indicator fun ω' ↦ (eMod m k (sys.histL m ω') *
          (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω := by
    classical refine funext fun ω ↦ ?_; rw [estFnG_def, estFnGStarModel_def,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; by_cases h : ω ∈ sys.overlineAZero m
    · simp only [h, ↓reduceIte, Set.indicator_of_mem h, sub_mul, sub_smul, sub_sub_cancel]
    · simp [h]
  have hdiff_all : Integrable (fun ω ↦ estFnG sys γ pMod q ψ ω -
      estFnGStarModel sys γ pMod eMod q ψ ω) P := by
    rw [hdiff_eq]; exact integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _ (hdiff_int m hm)
  have hdiff_zero : ∫ ω, (estFnG sys γ pMod q ψ ω -
      estFnGStarModel sys γ pMod eMod q ψ ω) ∂P = 0 := by
    rw [hdiff_eq, integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ (hdiff_int m hm)]
    refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [integral_finsetSum _ (hdiff_int m hm)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_icc := Finset.mem_Icc.mp hk
    let B : Ω → ℝ := (sys.overlineAZero m).indicator fun ω ↦ eMod m k (sys.histL m ω)
    have hBm_G : AEStronglyMeasurable[sys.sigmaG m] B P :=
      ((((he_meas m hmK k hk_icc.1 hk_icc.2).comp (Measurable.of_comap_le le_rfl)).mono
        (by rw [sys.sigmaG_def]; exact le_sup_left) le_rfl).indicator
        (sys.measurableSet_overlineAZero_sigmaG m)).aestronglyMeasurable (μ := P)
    rw [show ((sys.overlineAZero m).indicator fun ω ↦ (eMod m k (sys.histL m ω) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)) =
        (sys.overlineAZero m).indicator fun ω ↦ (B ω * (boolInd (sys.A m ω) -
          pMod m (sys.histL m ω))) • q m k (sys.histL m ω) from funext fun ω ↦ by
        by_cases hmem : ω ∈ sys.overlineAZero m <;> simp [B, hmem],
      integral_indicator (measurableSet_overlineAZero sys m)]
    exact integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero_local sys (hpMod m hmK) hBm_G
      ((integrable_indicator_iff (measurableSet_overlineAZero sys m)).mpr
        (he_int m hmK k hk_icc.1 hk_icc.2)) (hq_meas m hmK k hk_icc.1 hk_icc.2)
      (hq_bdd m hmK k hk_icc.1 hk_icc.2)
  have hsub := integral_sub hG_int ((hG_int.sub hdiff_all).congr (Eventually.of_forall fun _ ↦ by
    simp) : Integrable (estFnGStarModel sys γ pMod eMod q ψ) P)
  change ∫ ω, (estFnG sys γ pMod q ψ ω - estFnGStarModel sys γ pMod eMod q ψ ω) ∂P = _ at hsub
  rw [hdiff_zero] at hsub; exact (sub_eq_zero.mp hsub.symm).symm

/-- Under correct propensity specification `pMod`, `E[estFnGStar ψ] = E[estFnG ψ]` for all `ψ`. -/
theorem integral_estFnGStar_eq_integral_estFnG {P : Measure Ω} [IsFiniteMeasure P]
    (ψ : EuclideanSpace ℝ (Fin p)) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψ m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψ k) P) :
    ∫ ω, estFnGStar sys P γ pMod q ψ ω ∂P = ∫ ω, estFnG sys γ pMod q ψ ω ∂P :=
  integral_estFnGStarModel_eq_integral_estFnG sys (fun m k ↦ outcomeCondExpFn sys P γ ψ m k) ψ
    hpMod hγ_meas (fun m _ k _ _ ↦ measurable_outcomeCondExpFn sys P γ ψ m k)
    (fun m _ k _ _ ↦ by simp_rw [outcomeCondExpFn_apply]; exact integrable_condExp)
    hq_meas hq_bdd hH_int

/-- Unbiasedness of `estFnGStar`: at `(ψ_*, θ_*)`, `E[G^*(ψ_*, θ_*, q)] = 0`. -/
theorem integral_estFnGStar_eq_zero [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGStar sys P γ pMod q ψStar ω ∂P = 0 := by
  rw [integral_estFnGStar_eq_integral_estFnG sys ψStar hpMod hγ_meas hq_meas hq_bdd hH_int]
  exact integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd hY0_int
    hYm_int hH_int

end GStarAndCrossterm

end NuisanceTangentSpace

/-! ### 2. Covariance Projection, Expected Derivative Equality, and Efficiency (`G^*` vs `G`) -/

section SandwichEfficiency

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Cross second-moment matrix `E[X Y^T]` of two Euclidean-valued random vectors. -/
def crossSecondMomentMatrix {I₁ I₂ : Type*} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ I₁) (Y : Ω → EuclideanSpace ℝ I₂) : Matrix I₁ I₂ ℝ :=
  fun i j ↦ ∫ ω, X ω i * Y ω j ∂P
lemma crossSecondMomentMatrix_def {I₁ I₂ : Type*} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ I₁) (Y : Ω → EuclideanSpace ℝ I₂) :
    crossSecondMomentMatrix P X Y = fun i j ↦ ∫ ω, X ω i * Y ω j ∂P := rfl
@[simp] lemma crossSecondMomentMatrix_apply {I₁ I₂ : Type*} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ I₁) (Y : Ω → EuclideanSpace ℝ I₂) (i : I₁) (j : I₂) :
    crossSecondMomentMatrix P X Y i j = ∫ ω, X ω i * Y ω j ∂P := rfl

/-- Second-moment matrix `E[X X^T]` of a Euclidean-valued random vector. -/
def secondMomentMatrix {I₁ : Type*} (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I₁) :
    Matrix I₁ I₁ ℝ := crossSecondMomentMatrix P X X
lemma secondMomentMatrix_def {I₁ : Type*} (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I₁) :
    secondMomentMatrix P X = crossSecondMomentMatrix P X X := rfl
@[simp] lemma secondMomentMatrix_apply {I₁ : Type*} (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I₁)
    (i j : I₁) : secondMomentMatrix P X i j = ∫ ω, X ω i * X ω j ∂P := rfl

/-- Covariance matrix of a Euclidean-valued random vector `X` under `P`. -/
def estFnCovMatrix {I₁ : Type*} (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I₁) :
    Matrix I₁ I₁ ℝ := TauCeti.covMatrix (P.map X)
lemma estFnCovMatrix_def {I₁ : Type*} (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I₁) :
    estFnCovMatrix P X = TauCeti.covMatrix (P.map X) := rfl
@[simp] lemma estFnCovMatrix_apply {I₁ : Type*} (P : Measure Ω)
    (X : Ω → EuclideanSpace ℝ I₁) (i j : I₁) :
    estFnCovMatrix P X i j = cov[fun z ↦ z i, fun z ↦ z j; P.map X] := by
  rw [estFnCovMatrix_def, TauCeti.covMatrix_apply]

/-- Huber–White sandwich asymptotic variance matrix `D⁻¹ S (D⁻¹)^T`. -/
def sandwichVar {I₁ : Type*} [Fintype I₁] [DecidableEq I₁] (D S : Matrix I₁ I₁ ℝ) :
    Matrix I₁ I₁ ℝ := D⁻¹ * S * D⁻¹.transpose
lemma sandwichVar_def {I₁ : Type*} [Fintype I₁] [DecidableEq I₁] (D S : Matrix I₁ I₁ ℝ) :
    sandwichVar D S = D⁻¹ * S * D⁻¹.transpose := rfl

lemma posSemidef_secondMomentMatrix {I₁ : Type*} [Fintype I₁] {P : Measure Ω}
    {X : Ω → EuclideanSpace ℝ I₁} (hX : MemLp X 2 P) : (secondMomentMatrix P X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨by ext i j; simp [mul_comm], fun v ↦ ?_⟩
  have hpi : ∀ i j : I₁, Integrable (fun ω ↦ v i * v j * (X ω i * X ω j)) P :=
    fun i j ↦ ((memLp_coord hX i).integrable_mul (memLp_coord hX j)).const_mul _
  have hsum : ∀ i : I₁, ∑ j : I₁, v i * ((∫ ω, X ω i * X ω j ∂P) * v j) =
      ∫ ω, ∑ j : I₁, v i * v j * (X ω i * X ω j) ∂P := fun i ↦ by
    rw [integral_finsetSum _ fun j _ ↦ hpi i j]; exact Finset.sum_congr rfl fun j _ ↦ by
      rw [show v i * ((∫ ω, X ω i * X ω j ∂P) * v j) = (v i * v j) * ∫ ω, X ω i * X ω j ∂P from
        by ring, ← MeasureTheory.integral_const_mul]
  have hq : (star v ⬝ᵥ (secondMomentMatrix P X).mulVec v) =
      ∫ ω, (∑ i : I₁, v i * X ω i) ^ 2 ∂P := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, secondMomentMatrix_apply, Finset.mul_sum,
      hsum]; rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hpi i j]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hq]; exact integral_nonneg fun _ ↦ sq_nonneg _

lemma estFnCovMatrix_eq_secondMomentMatrix {I₁ : Type*} [Fintype I₁] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ I₁} (hX : MemLp X 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) : estFnCovMatrix P X = secondMomentMatrix P X := by
  ext i j; rw [estFnCovMatrix_apply, secondMomentMatrix_apply]
  have hcov := covariance_map_fun
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.aestronglyMeasurable)
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.aestronglyMeasurable)
    hX.aestronglyMeasurable.aemeasurable
  simp only [EuclideanSpace.coe_proj] at hcov
  have hmean : ∀ k : I₁, ∫ ω, X ω k ∂P = 0 := fun k ↦ by
    have hk := (EuclideanSpace.proj (𝕜 := ℝ) k).integral_comp_comm (hX.integrable one_le_two)
    change ∫ ω, X ω k ∂P = (∫ ω, X ω ∂P) k at hk; rw [hk, hX0]; rfl
  rw [hcov, covariance_eq_sub (memLp_coord hX i) (memLp_coord hX j), hmean i, hmean j,
    mul_zero, sub_zero]; rfl

lemma secondMomentMatrix_sub_eq_of_orthogonal {I₁ : Type*} [Fintype I₁] {P : Measure Ω}
    {X Y : Ω → EuclideanSpace ℝ I₁} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (horth : ∀ i j : I₁, ∫ ω, Y ω i * (X ω j - Y ω j) ∂P = 0) :
    secondMomentMatrix P X - secondMomentMatrix P Y =
      secondMomentMatrix P (fun ω ↦ X ω - Y ω) := by
  ext i j; simp only [Matrix.sub_apply, secondMomentMatrix_apply, PiLp.sub_apply]
  have hXX : Integrable (fun ω ↦ X ω i * X ω j) P :=
    (memLp_coord hX i).integrable_mul (memLp_coord hX j)
  have hYY : Integrable (fun ω ↦ Y ω i * Y ω j) P :=
    (memLp_coord hY i).integrable_mul (memLp_coord hY j)
  have hYX : Integrable (fun ω ↦ Y ω i * (X ω j - Y ω j)) P :=
    ((memLp_coord hY i).integrable_mul (memLp_coord (hX.sub hY) j)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hXY : Integrable (fun ω ↦ Y ω j * (X ω i - Y ω i)) P :=
    ((memLp_coord hY j).integrable_mul (memLp_coord (hX.sub hY) i)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have h12 : Integrable (fun ω ↦ Y ω i * (X ω j - Y ω j) + Y ω j * (X ω i - Y ω i)) P :=
    hYX.add hXY
  have h4 : Integrable (fun ω ↦ (X ω i - Y ω i) * (X ω j - Y ω j)) P :=
    ((memLp_coord (hX.sub hY) i).integrable_mul (memLp_coord (hX.sub hY) j)).congr
      (Eventually.of_forall fun _ ↦ rfl)
  have hpt : (fun ω ↦ X ω i * X ω j - Y ω i * Y ω j) = fun ω ↦
      (Y ω i * (X ω j - Y ω j) + Y ω j * (X ω i - Y ω i)) + (X ω i - Y ω i) * (X ω j - Y ω j) :=
    funext fun ω ↦ by ring
  rw [← integral_sub hXX hYY]
  change ∫ ω, (fun ω' ↦ X ω' i * X ω' j - Y ω' i * Y ω' j) ω ∂P = _
  rw [hpt, integral_add h12 h4, integral_add hYX hXY, horth i j, horth j i, zero_add, zero_add]

lemma sandwichVar_sub_posSemidef {I₁ : Type*} [Fintype I₁] [DecidableEq I₁] (D : Matrix I₁ I₁ ℝ)
    {S₁ S₂ : Matrix I₁ I₁ ℝ} (hS : (S₁ - S₂).PosSemidef) :
    (sandwichVar D S₁ - sandwichVar D S₂).PosSemidef := by
  rw [show sandwichVar D S₁ - sandwichVar D S₂ = D⁻¹ * (S₁ - S₂) * D⁻¹ᴴ from by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, sandwichVar, sandwichVar,
      Matrix.mul_sub, Matrix.sub_mul]]
  exact hS.mul_mul_conjTranspose_same D⁻¹

lemma crossSecondMomentMatrix_toEuclideanLin_left {I₁ I₂ I₃ : Type*} [Fintype I₂]
    [DecidableEq I₂] [Fintype I₃] {P : Measure Ω} (A : Matrix I₁ I₂ ℝ)
    (X : Ω → EuclideanSpace ℝ I₂) (Y : Ω → EuclideanSpace ℝ I₃)
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) :
    crossSecondMomentMatrix P (fun ω ↦ A.toEuclideanLin (X ω)) Y =
      A * crossSecondMomentMatrix P X Y := by
  ext i j; simp only [crossSecondMomentMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.mul_apply, Finset.sum_mul]
  rw [integral_finsetSum _ fun k _ ↦ (((memLp_coord hX k).integrable_mul
    (memLp_coord hY j)).const_mul (A i k)).congr (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.mul_apply]; ring)]
  exact Finset.sum_congr rfl fun k _ ↦ by
    simp_rw [mul_assoc]; exact MeasureTheory.integral_const_mul (A i k) _

section Theorem1or3

variable {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
  {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
  {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
  {ψStar : EuclideanSpace ℝ (Fin p)}

/-- Under correct propensity specification `pMod`, the expected Fréchet derivative of `estFnGStar`
at `ψ₀` equals that of `estFnG`. -/
theorem expected_fderiv_estFnGStar_eq_estFnG {P : Measure Ω} [IsFiniteMeasure P]
    {ψ₀ : EuclideanSpace ℝ (Fin p)} {s : Set (EuclideanSpace ℝ (Fin p))}
    {DG DStar : EuclideanSpace ℝ (Fin p) → Ω →
      EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    {boundG boundGStar : Ω → ℝ} (hpMod : IsCorrectPropensityModel sys P pMod)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hs : s ∈ 𝓝 ψ₀) (hγ_meas : ∀ ψ ∈ s, ∀ m ≤ K, ∀ k, Measurable (γ ψ m k))
    (hH_int : ∀ ψ ∈ s, ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψ k) P)
    (hG_meas : ∀ᶠ ψ in 𝓝 ψ₀, AEStronglyMeasurable (estFnG sys γ pMod q ψ) P)
    (hG_int : Integrable (estFnG sys γ pMod q ψ₀) P) (hDG_meas : AEStronglyMeasurable (DG ψ₀) P)
    (hDG_bd : ∀ᵐ ω ∂P, ∀ ψ ∈ s, ‖DG ψ ω‖ ≤ boundG ω) (hb_int : Integrable boundG P)
    (hG_diff : ∀ᵐ ω ∂P, ∀ ψ ∈ s, HasFDerivAt (fun ψ' ↦ estFnG sys γ pMod q ψ' ω) (DG ψ ω) ψ)
    (hGStar_meas : ∀ᶠ ψ in 𝓝 ψ₀, AEStronglyMeasurable (estFnGStar sys P γ pMod q ψ) P)
    (hGStar_int : Integrable (estFnGStar sys P γ pMod q ψ₀) P)
    (hDStar_meas : AEStronglyMeasurable (DStar ψ₀) P)
    (hDStar_bd : ∀ᵐ ω ∂P, ∀ ψ ∈ s, ‖DStar ψ ω‖ ≤ boundGStar ω)
    (hbStar_int : Integrable boundGStar P) (hDStar_diff : ∀ᵐ ω ∂P, ∀ ψ ∈ s,
      HasFDerivAt (fun ψ' ↦ estFnGStar sys P γ pMod q ψ' ω) (DStar ψ ω) ψ) :
    ∫ ω, DStar ψ₀ ω ∂P = ∫ ω, DG ψ₀ ω ∂P :=
  ((hasFDerivAt_integral_of_dominated_of_fderiv_le hs hGStar_meas hGStar_int hDStar_meas hDStar_bd
    hbStar_int hDStar_diff).congr_of_eventuallyEq (eventually_of_mem hs fun ψ hψ ↦
      (integral_estFnGStar_eq_integral_estFnG sys ψ hpMod (hγ_meas ψ hψ) hq_meas hq_bdd
        (hH_int ψ hψ)).symm)).unique
    (hasFDerivAt_integral_of_dominated_of_fderiv_le hs hG_meas hG_int hDG_meas hDG_bd hb_int
      hG_diff)

/-- Concrete linear-SNMM derivative equality: under correct propensity `pMod`,
`ψ ↦ E[estFnG ψ]` and `ψ ↦ E[estFnGStar ψ]` share the same Fréchet derivative everywhere. -/
theorem linearSNMM_hasFDerivAt_integral_estFnGStar_eq {P : Measure Ω} [IsFiniteMeasure P]
    (ϕ : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (hpMod : IsCorrectPropensityModel sys P pMod) (hϕ_meas : ∀ m ≤ K, ∀ k, Measurable (ϕ m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY_int : ∀ k ≤ K + 1, Integrable (sys.Y k) P)
    (hϕ_int : ∀ m ≤ K, ∀ k ≤ K + 1, Integrable (fun ω ↦ ϕ m k (sys.histL m ω)) P) :
    let γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ :=
      fun ψ m k hl ↦ ⟪ψ, ϕ m k hl⟫_ℝ
    ∀ ψ₀ : EuclideanSpace ℝ (Fin p),
      ∃ D : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p),
        HasFDerivAt (fun ψ ↦ ∫ ω, estFnG sys γ pMod q ψ ω ∂P) D ψ₀ ∧
        HasFDerivAt (fun ψ ↦ ∫ ω, estFnGStar sys P γ pMod q ψ ω ∂P) D ψ₀ := by
  intro γ ψ₀
  let Φ : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun k ω ↦
    ∑ j ∈ Finset.range (K + 1), if sys.initTime ω = j ∧ j < k then ϕ j k (sys.histL j ω) else 0
  have hΦ_int : ∀ k ≤ K + 1, Integrable (Φ k) P := fun k hk ↦ integrable_finsetSum _ fun j hj ↦ by
    have hjK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj); by_cases hjk : j < k
    · exact ((hϕ_int j hjK k hk).indicator (sys.measurable_initTime
        (measurableSet_singleton j))).congr (Eventually.of_forall fun ω ↦ by
        by_cases h : sys.initTime ω = j <;> simp [h, hjk])
    · simp [hjk]
  have hH_eq : ∀ ψ k, k ≤ K + 1 → ∀ ω, mimickingHParam sys γ ψ k ω = sys.Y k ω - ⟪ψ, Φ k ω⟫_ℝ :=
    fun ψ k hk ω ↦ by
      rw [mimickingHParam_def, mimickingH_eq_sum sys (γ ψ) hk ω]; congr 1
      simp only [Φ, inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp [γ]
  let term : (ℕ → Ω → ℝ) → ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun B m k ω ↦
    ((sys.overlineAZero m).indicator fun ω' ↦
      (B k ω' * (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω
  have hterm_int : ∀ (B : ℕ → Ω → ℝ), (∀ k ≤ K + 1, AEStronglyMeasurable (B k) P ∧
      Integrable (B k) P) → ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      Integrable (term B m k) P := fun B hB m hm k hk ↦
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_icc := Finset.mem_Icc.mp hk
    integrable_overlineAZero_smul_term sys (hpMod m hmK) (hB k hk_icc.2).1.restrict
      (hB k hk_icc.2).2.integrableOn (hq_meas m hmK k hk_icc.1 hk_icc.2)
      (hq_bdd m hmK k hk_icc.1 hk_icc.2)
  let G₀ := fun ω ↦ ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1), term sys.Y m k ω
  let Lcol : Fin p → Ω → EuclideanSpace ℝ (Fin p) := fun j ω ↦ ∑ m ∈ Finset.range (K + 1),
    ∑ k ∈ Finset.Icc (m + 1) (K + 1), term (fun k ω' ↦ Φ k ω' j) m k ω
  have hG₀_int : Integrable G₀ P := integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _
    (hterm_int sys.Y (fun k hk' ↦ ⟨(sys.measurable_Y k).aestronglyMeasurable, hY_int k hk'⟩) m hm)
  have hLcol_int : ∀ j : Fin p, Integrable (Lcol j) P := fun j ↦ integrable_finsetSum _ fun m hm ↦
    integrable_finsetSum _ (hterm_int (fun k ω' ↦ Φ k ω' j) (fun k hk' ↦
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).continuous.aestronglyMeasurable.comp_aemeasurable
        (hΦ_int k hk').aestronglyMeasurable.aemeasurable,
        (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hΦ_int k hk')⟩) m hm)
  let D : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    -∑ j : Fin p, (EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (∫ ω, Lcol j ω ∂P)
  have hG_eval : ∀ ψ : EuclideanSpace ℝ (Fin p),
      ∫ ω, estFnG sys γ pMod q ψ ω ∂P = (∫ ω, G₀ ω ∂P) + D ψ := fun ψ ↦ by
    have hpt : estFnG sys γ pMod q ψ = fun ω ↦ G₀ ω - ∑ j : Fin p, ψ j • Lcol j ω := by
      refine funext fun ω ↦ ?_; rw [estFnG_eq_sum_ind]; dsimp only
      have hterm_pt : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
          ((sys.overlineAZero m).indicator fun ω' ↦ (mimickingHParam sys γ ψ k ω' *
            (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω =
          term sys.Y m k ω - ∑ j : Fin p, ψ j • term (fun k ω' ↦ Φ k ω' j) m k ω :=
        fun m _ k hk ↦ by
          by_cases hmem : ω ∈ sys.overlineAZero m
          · apply PiLp.ext fun i ↦ ?_
            simp only [term, Set.indicator_of_mem hmem, PiLp.sub_apply, PiLp.smul_apply,
              WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
              hH_eq ψ k (Finset.mem_Icc.mp hk).2 ω, PiLp.inner_apply, RCLike.inner_apply,
              conj_trivial]
            rw [sub_mul, sub_mul, Finset.sum_mul, Finset.sum_mul]; congr 1
            exact Finset.sum_congr rfl fun j _ ↦ by ring
          · simp [term, hmem]
      rw [Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl (hterm_pt m hm)]
      simp only [Finset.sum_sub_distrib, G₀, Lcol, Finset.smul_sum]; congr 1
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm.symm
    have hL_int : Integrable (fun ω ↦ ∑ j : Fin p, ψ j • Lcol j ω) P :=
      integrable_finsetSum _ fun j _ ↦ (hLcol_int j).smul (ψ j)
    rw [hpt]; change ∫ ω, G₀ ω - (fun ω ↦ ∑ j : Fin p, ψ j • Lcol j ω) ω ∂P = _
    rw [integral_sub hG₀_int hL_int, integral_finsetSum (s := Finset.univ)
      (f := fun j ω ↦ ψ j • Lcol j ω) fun j _ ↦ (hLcol_int j).smul (ψ j)]
    simp only [D, neg_apply, sum_apply, ContinuousLinearMap.smulRight_apply,
      EuclideanSpace.coe_proj, integral_smul, sub_eq_add_neg]
  have hGStar_eval : (fun ψ ↦ ∫ ω, estFnGStar sys P γ pMod q ψ ω ∂P) =
      fun ψ ↦ ∫ ω, estFnG sys γ pMod q ψ ω ∂P := funext fun ψ ↦
    integral_estFnGStar_eq_integral_estFnG sys ψ hpMod
      (fun m hm k ↦ (innerSL ℝ ψ).continuous.measurable.comp (hϕ_meas m hm k)) hq_meas hq_bdd
      fun k hk ↦ ((hY_int k hk).sub ((innerSL ℝ ψ).integrable_comp (hΦ_int k hk))).congr
        (Eventually.of_forall fun ω ↦ (hH_eq ψ k hk ω).symm)
  exact ⟨D, by simpa only [funext hG_eval] using (D.hasFDerivAt (x := ψ₀)).const_add _,
    by rw [hGStar_eval]; simpa only [funext hG_eval] using
      (D.hasFDerivAt (x := ψ₀)).const_add _⟩

/-- Unbiasedness and Loewner covariance / sandwich dominance of `estFnGStar` vs `estFnG`. -/
theorem theorem_1or3_covariance_and_sandwich_posSemidef [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (D : Matrix (Fin p) (Fin p) ℝ)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P) :
    ∫ ω, estFnGStar sys P γ pMod q ψStar ω ∂P = 0 ∧
    (estFnCovMatrix P (estFnG sys γ pMod q ψStar) -
      estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar)).PosSemidef ∧
    (sandwichVar D (estFnCovMatrix P (estFnG sys γ pMod q ψStar)) -
      sandwichVar D (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef := by
  have hY0_int := fun k hk ↦ (hY0_lp k hk).integrable one_le_two
  have hH_int := fun k hk ↦ (hH_lp k hk).integrable one_le_two
  have hG0 := integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd hY0_int
    hYm_int hH_int
  have hStar0 := integral_estFnGStar_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd
    hY0_int hYm_int hH_int
  have hG_lp := memLp_estFnG sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hStar_lp := memLp_estFnGStar sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hcov_diff : (estFnCovMatrix P (estFnG sys γ pMod q ψStar) -
      estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar)).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hG_lp hG0,
      estFnCovMatrix_eq_secondMomentMatrix hStar_lp hStar0,
      secondMomentMatrix_sub_eq_of_orthogonal hG_lp hStar_lp fun i j ↦
        integral_estFnGStar_mul_nuisance_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas
          hq_bdd hY0_lp hYm_int hH_lp (estFnG_sub_estFnGStar_mem_nuisanceScoreSpace sys ψStar
            hq_meas hq_bdd hH_lp) i j]
    exact posSemidef_secondMomentMatrix (hG_lp.sub hStar_lp)
  exact ⟨hStar0, hcov_diff, sandwichVar_sub_posSemidef D hcov_diff⟩

/-- Asymptotic Gaussian convergence and efficiency ordering between Z-estimators solving
`estFnG` and `estFnGStar`. -/
theorem theorem_1or3_asymptotic_normal [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (V : Matrix (Fin p) (Fin p) ℝ)
    (hV : IsUnit V.det) (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {ΨG ΨGStar : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est_G Ψ_est_GStar : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {ψ_hat_G ψ_hat_GStar : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {ZG ZGStar : Ω' → EuclideanSpace ℝ (Fin p)} {WG WGStar : ΩG → EuclideanSpace ℝ (Fin p)}
    (hr : Tendsto r l atTop) (hΨG0 : ΨG ψStar = 0) (hΨGStar0 : ΨGStar ψStar = 0)
    (hΨG_deriv : HasFDerivAt ΨG (Matrix.toEuclideanCLM (𝕜 := ℝ) V) ψStar)
    (hΨGStar_deriv : HasFDerivAt ΨGStar (Matrix.toEuclideanCLM (𝕜 := ℝ) V) ψStar)
    (hψG_meas : ∀ i, AEMeasurable (ψ_hat_G i) (Pn i))
    (hψGStar_meas : ∀ i, AEMeasurable (ψ_hat_GStar i) (Pn i))
    (hψG_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖ψ_hat_G i ω - ψStar‖}) l (𝓝 0))
    (hψGStar_cons : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖ψ_hat_GStar i ω - ψStar‖}) l (𝓝 0))
    (hZG_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est_G i ω (ψ_hat_G i ω)‖}) l (𝓝 0))
    (hZGStar_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est_GStar i ω (ψ_hat_GStar i ω)‖}) l (𝓝 0))
    (heqG : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + ‖ψ_hat_G i ω - ψStar‖) ≤
      ‖(Ψ_est_G i ω (ψ_hat_G i ω) - ΨG (ψ_hat_G i ω)) -
        (Ψ_est_G i ω ψStar - ΨG ψStar)‖}) l (𝓝 0))
    (heqGStar : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω |
      ε * ((r i)⁻¹ + ‖ψ_hat_GStar i ω - ψStar‖) ≤ ‖(Ψ_est_GStar i ω (ψ_hat_GStar i ω) -
        ΨGStar (ψ_hat_GStar i ω)) - (Ψ_est_GStar i ω ψStar - ΨGStar ψStar)‖}) l (𝓝 0))
    (hCLTG : TendstoInDistribution (fun i ω ↦ r i • Ψ_est_G i ω ψStar) l ZG Pn P')
    (hCLTGStar : TendstoInDistribution (fun i ω ↦ r i • Ψ_est_GStar i ω ψStar) l ZGStar Pn P')
    (hZG : HasLaw ZG (multivariateGaussian 0 (estFnCovMatrix P (estFnG sys γ pMod q ψStar))) P')
    (hZGStar : HasLaw ZGStar
      (multivariateGaussian 0 (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))) P')
    (hWG : HasLaw WG
      (multivariateGaussian 0 (sandwichVar V (estFnCovMatrix P (estFnG sys γ pMod q ψStar)))) PG)
    (hWGStar : HasLaw WGStar (multivariateGaussian 0
      (sandwichVar V (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar)))) PG) :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat_G i ω - ψStar)) l WG Pn PG ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat_GStar i ω - ψStar)) l WGStar Pn PG ∧
    (sandwichVar V (estFnCovMatrix P (estFnG sys γ pMod q ψStar)) -
      sandwichVar V (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef := by
  have h1 := theorem_1or3_covariance_and_sandwich_posSemidef sys V hcons hnuc hmod hpMod
    hγ_meas hq_meas hq_bdd hY0_lp hYm_int hH_lp
  have hG_lp := memLp_estFnG sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hStar_lp := memLp_estFnGStar sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hG0 := integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd
    (fun k hk ↦ (hY0_lp k hk).integrable one_le_two) hYm_int
    (fun k hk ↦ (hH_lp k hk).integrable one_le_two)
  have hSG_psd : (estFnCovMatrix P (estFnG sys γ pMod q ψStar)).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hG_lp hG0]; exact posSemidef_secondMomentMatrix hG_lp
  have hSStar_psd : (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar)).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hStar_lp h1.1]
    exact posSemidef_secondMomentMatrix hStar_lp
  exact ⟨tendstoInDistribution_huber_sandwich_multivariateGaussian hV hSG_psd hr hΨG0 hΨG_deriv
      hψG_meas hψG_cons hZG_approx heqG hCLTG hZG hWG,
    tendstoInDistribution_huber_sandwich_multivariateGaussian hV hSStar_psd hr hΨGStar0
      hΨGStar_deriv hψGStar_meas hψGStar_cons hZGStar_approx heqGStar hCLTGStar hZGStar hWGStar,
    h1.2.2⟩

end Theorem1or3

end SandwichEfficiency

end Papers.arxiv_2106_12677

end
