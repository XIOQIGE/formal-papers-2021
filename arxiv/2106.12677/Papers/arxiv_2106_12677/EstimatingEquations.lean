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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2106_12677.Mimicking

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Unbiased Estimating Equations, Shift Invariance, Naive Weights, and 1-Year Window

Formalization of §5 (`Theorem \ref{see}`), §7.3 (`Eq. (\ref{naive1sim})`–`(\ref{naive2})`),
§8.1 (CD4 baseline-shift invariance), and §9 (`Assumption \ref{modelappl}`) of Judith J. Lok,
*Optimal estimation of coarse structural nested mean models with application to initiating ART in
HIV infected patients* (`arXiv:2106.12677`):

1. **Theorem `\ref{see}`** (`integral_estFnG_eq_zero`, `integral_estFnG_true_eq_zero`,
   `integral_sampleAvg_estFnG_eq_zero`): unbiasedness of `estFnG` under `IsConsistent`,
   `IsNoUnmeasuredConfounding`, `IsCorrectSNMMModel`, and `IsCorrectPropensityModel`.
2. **`k ≤ m` vanishing remark** (`integral_estFnG_le_m_eq_zero`): for `k ≤ m`, the `(m, k)` term
   has expectation `0` for **every** parameter value `ψ`.
3. **CD4 baseline-shift invariance (§8.1)**: subtracting a `\sigma(\overline{L}_m)`-measurable
   shift `B` leaves `coarseSNMMCondExp`, `H_ψ(k) - E[H_ψ(k) | \overline{L}_m,
   \overline{A}_{m-1}=0]`, and `E[estFnG]` invariant.
4. **Naive weights (§7.3)** (`naiveSim1`, `naiveSim2`, `naiveAppl1`, `naiveAppl2`) and unbiasedness.
5. **1-year restricted window (§9)** (`IsRestrictedWindowNoUnmeasuredConfounding`,
   `integral_estFnGWindow_eq_zero`): unbiasedness using only `HasRestrictedWindow` and
   `IsRestrictedWindowNoUnmeasuredConfounding` inside `[max (m + 1) rMin, min (m + rMax) (K + 1)]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2106_12677

section UnbiasedEstimatingEquations

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

private def clampedPropensity (P : Measure Ω) (m : ℕ) (ω : Ω) : ℝ :=
  max 0 (min 1 (propensityCondExp sys P m ω))

private lemma measurable_clampedPropensity_sigmaL (P : Measure Ω) (m : ℕ) :
    Measurable[sys.sigmaL m] (clampedPropensity sys P m) :=
  measurable_const.max (measurable_const.min (measurable_propensityCondExp sys P m))

private lemma clampedPropensity_mem_Icc (P : Measure Ω) (m : ℕ) (ω : Ω) :
    clampedPropensity sys P m ω ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma abs_boolInd_sub_clampedPropensity_le_one (P : Measure Ω) (m : ℕ) (ω : Ω) :
    |boolInd (sys.A m ω) - clampedPropensity sys P m ω| ≤ 1 := by
  have hmem := clampedPropensity_mem_Icc sys P m ω
  rw [abs_le]
  exact ⟨by linarith [boolInd_nonneg (sys.A m ω), hmem.2],
    by linarith [boolInd_le_one (sys.A m ω), hmem.1]⟩

private lemma clampedPropensity_ae_eq {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    (hpMod_m : (fun ω ↦ pMod_m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m) :
    (fun ω ↦ pMod_m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      clampedPropensity sys P m := by
  filter_upwards [hpMod_m, propensityCondExp_mem_Icc_ae sys m] with ω h1 h2
  rw [h1]
  simp only [clampedPropensity, min_eq_right h2.2, max_eq_right h2.1]

private lemma integrable_overlineAZero_mul_A_sub_propensity_smul {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} {B : Ω → ℝ} {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    {qmk : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hpMod_m : (fun ω ↦ pMod_m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    (hBm : AEStronglyMeasurable B (P.restrict (sys.overlineAZero m))) (hB_int : Integrable B P)
    (hp_m : Measurable pMod_m) (hq_m : Measurable qmk) (hq_bdd : ∃ C : ℝ, ∀ x, ‖qmk x‖ ≤ C) :
    Integrable ((sys.overlineAZero m).indicator fun ω ↦
      (B ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω))) • qmk (sys.histL m ω)) P := by
  obtain ⟨Cq, hCq⟩ := hq_bdd
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  have hp_meas : Measurable (fun ω ↦ pMod_m (sys.histL m ω)) := hp_m.comp (sys.measurable_histL m)
  have hq_meas : Measurable (fun ω ↦ qmk (sys.histL m ω)) := hq_m.comp (sys.measurable_histL m)
  rw [integrable_indicator_iff hm_set]
  have hmeas_res : AEStronglyMeasurable (fun ω ↦
      (B ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω))) • qmk (sys.histL m ω))
      (P.restrict (sys.overlineAZero m)) :=
    (hBm.mul (((measurable_boolInd (sys.measurable_A m)).sub hp_meas).aestronglyMeasurable)).smul
      hq_meas.aestronglyMeasurable
  refine ((hB_int.norm.const_mul Cq).integrableOn).mono' hmeas_res ?_
  filter_upwards [clampedPropensity_ae_eq sys hpMod_m] with ω hω
  rw [norm_smul, Real.norm_eq_abs, abs_mul, hω]
  calc |B ω| * |boolInd (sys.A m ω) - clampedPropensity sys P m ω| * ‖qmk (sys.histL m ω)‖
      ≤ (|B ω| * 1) * Cq :=
        mul_le_mul (mul_le_mul_of_nonneg_left
          (abs_boolInd_sub_clampedPropensity_le_one sys P m ω) (abs_nonneg _))
          (hCq _) (norm_nonneg _) (by positivity)
    _ = Cq * ‖B ω‖ := by rw [Real.norm_eq_abs]; ring

private lemma integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {B : Ω → ℝ} {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    {qmk : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hpMod_m : (fun ω ↦ pMod_m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    (hBm : StronglyMeasurable[sys.sigmaG m] B) (hB_int : Integrable B P)
    (hq_m : Measurable qmk) (hq_bdd : ∃ C : ℝ, ∀ x, ‖qmk x‖ ≤ C) :
    ∫ ω in sys.overlineAZero m,
      (B ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω))) • qmk (sys.histL m ω) ∂P = 0 := by
  obtain ⟨Cq, hCq⟩ := hq_bdd
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  have hq_comp : Measurable[sys.sigmaL m] (fun ω ↦ qmk (sys.histL m ω)) :=
    hq_m.comp (Measurable.of_comap_le le_rfl)
  let fTrue : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    (B ω * (boolInd (sys.A m ω) - clampedPropensity sys P m ω)) • qmk (sys.histL m ω)
  have hcongr : (fun ω ↦ (B ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω))) •
      qmk (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)] fTrue := by
    filter_upwards [clampedPropensity_ae_eq sys hpMod_m] with ω hω
    simp only [fTrue, hω]
  rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hcongr)]
  have hfTrue_int : Integrable fTrue (P.restrict (sys.overlineAZero m)) := by
    have hmeas : AEStronglyMeasurable fTrue (P.restrict (sys.overlineAZero m)) :=
      (((hBm.measurable.mono (sys.sigmaG_le m) le_rfl).mul
        ((measurable_boolInd (sys.measurable_A m)).sub
          ((measurable_clampedPropensity_sigmaL sys P m).mono
            (sys.sigmaL_le m) le_rfl))).smul
        (hq_comp.mono (sys.sigmaL_le m) le_rfl)).aestronglyMeasurable
    refine ((hB_int.norm.const_mul Cq).integrableOn).mono' hmeas
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |B ω| * |boolInd (sys.A m ω) - clampedPropensity sys P m ω| * ‖qmk (sys.histL m ω)‖
        ≤ (|B ω| * 1) * Cq :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (abs_boolInd_sub_clampedPropensity_le_one sys P m ω) (abs_nonneg _))
            (hCq _) (norm_nonneg _) (by positivity)
      _ = Cq * ‖B ω‖ := by rw [Real.norm_eq_abs]; ring
  apply PiLp.ext fun i ↦ ?_
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hfTrue_int
  simp only [EuclideanSpace.coe_proj] at hproj
  rw [← hproj]
  let Z : Ω → ℝ := fun ω ↦ qmk (sys.histL m ω) i * B ω
  have hLG : sys.sigmaL m ≤ sys.sigmaG m := by rw [sys.sigmaG_def]; exact le_sup_left
  have hZ_mG : AEStronglyMeasurable[sys.sigmaG m] Z P :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hq_comp).mono
      hLG le_rfl).aestronglyMeasurable.mul hBm.aestronglyMeasurable
  have hZ_int : Integrable Z P := by
    refine hB_int.bdd_mul (c := Cq) (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      hq_comp).mono (sys.sigmaL_le m) le_rfl).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    have hpi : |qmk (sys.histL m ω) i| ≤ ‖qmk (sys.histL m ω)‖ :=
      PiLp.norm_apply_le (qmk (sys.histL m ω)) i
    simpa [Real.norm_eq_abs] using hpi.trans (hCq _)
  have hp_true : (fun ω ↦ propensityFn sys P m (sys.histL m ω))
      =ᵐ[P.restrict (sys.overlineAZero m)] propensityCondExp sys P m := by
    rw [propensityCondExp_eq_comp]; exact EventuallyEq.rfl
  have hZ_eq : (fun ω ↦ fTrue ω i) =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ Z ω * (boolInd (sys.A m ω) - propensityFn sys P m (sys.histL m ω)) := by
    filter_upwards [propensityCondExp_mem_Icc_ae sys m] with ω hmem
    have hclamp : clampedPropensity sys P m ω = propensityCondExp sys P m ω := by
      simp [clampedPropensity, min_eq_right hmem.2, max_eq_right hmem.1]
    have hfn : propensityFn sys P m (sys.histL m ω) = propensityCondExp sys P m ω :=
      (congrFun (propensityCondExp_eq_comp sys P m) ω).symm
    simp only [fTrue, Z, PiLp.smul_apply, smul_eq_mul, hclamp, hfn]; ring
  rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hZ_eq)]
  exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys hp_true hZ_mG hZ_int

private lemma integral_estFnG_term_eq_zero_of [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    {qmk : (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hCI : CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
      (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P)
    (hmod_k : ∀ j, m ≤ j → j < k →
      (fun ω ↦ γ ψStar j k (sys.histL0 j ω)) =ᵐ[P.restrict (sys.initTimeEq j)]
        coarseSNMMCondExp sys P j k)
    (hpMod_m : (fun ω ↦ pMod_m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    (hγ_meas_k : ∀ j, m ≤ j → j < k → Measurable (γ ψStar j k))
    (hq_meas : Measurable qmk) (hq_bdd : ∃ C : ℝ, ∀ x, ‖qmk x‖ ≤ C)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω in sys.overlineAZero m,
      (mimickingHParam sys γ ψStar k ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω))) •
        qmk (sys.histL m ω) ∂P = 0 := by
  obtain ⟨Cq, hCq⟩ := hq_bdd
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  have hq_comp : Measurable[sys.sigmaL m] (fun ω ↦ qmk (sys.histL m ω)) :=
    hq_meas.comp (Measurable.of_comap_le le_rfl)
  let fTrue : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    (mimickingHParam sys γ ψStar k ω * (boolInd (sys.A m ω) - clampedPropensity sys P m ω)) •
      qmk (sys.histL m ω)
  have hcongr : (fun ω ↦ (mimickingHParam sys γ ψStar k ω *
      (boolInd (sys.A m ω) - pMod_m (sys.histL m ω))) • qmk (sys.histL m ω))
      =ᵐ[P.restrict (sys.overlineAZero m)] fTrue := by
    filter_upwards [clampedPropensity_ae_eq sys hpMod_m] with ω hω
    simp only [fTrue, hω]
  rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hcongr)]
  have hfTrue_int : Integrable fTrue (P.restrict (sys.overlineAZero m)) := by
    have hmeas : AEStronglyMeasurable fTrue (P.restrict (sys.overlineAZero m)) :=
      (hH_int.aestronglyMeasurable.restrict.mul
        ((measurable_boolInd (sys.measurable_A m)).sub
          ((measurable_clampedPropensity_sigmaL sys P m).mono
            (sys.sigmaL_le m) le_rfl)).aestronglyMeasurable.restrict).smul
        (hq_comp.mono (sys.sigmaL_le m) le_rfl).aestronglyMeasurable.restrict
    refine ((hH_int.norm.const_mul Cq).integrableOn).mono' hmeas
      (Eventually.of_forall fun ω ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_mul]
    calc |mimickingHParam sys γ ψStar k ω| * |boolInd (sys.A m ω) - clampedPropensity sys P m ω| *
          ‖qmk (sys.histL m ω)‖
        ≤ (|mimickingHParam sys γ ψStar k ω| * 1) * Cq :=
          mul_le_mul (mul_le_mul_of_nonneg_left
            (abs_boolInd_sub_clampedPropensity_le_one sys P m ω) (abs_nonneg _))
            (hCq _) (norm_nonneg _) (by positivity)
      _ = Cq * ‖mimickingHParam sys γ ψStar k ω‖ := by rw [Real.norm_eq_abs]; ring
  rw [← integral_indicator hm_set]
  apply PiLp.ext fun i ↦ ?_
  have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
    ((integrable_indicator_iff hm_set).mpr hfTrue_int)
  simp only [EuclideanSpace.coe_proj] at hproj
  rw [← hproj]
  let c : Ω → ℝ := fun ω ↦ qmk (sys.histL m ω) i
  have hc_mL : Measurable[sys.sigmaL m] c :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp hq_comp
  have hc_bdd : ∀ ω, |c ω| ≤ Cq := fun ω ↦
    (PiLp.norm_apply_le (qmk (sys.histL m ω)) i).trans (hCq _)
  let M : Ω → ℝ := (sys.overlineAZero m).indicator fun ω ↦
    (boolInd (sys.A m ω) - clampedPropensity sys P m ω) * c ω
  have hM_mH : Measurable[sys.sigmaH m] M := by
    refine Measurable.indicator ?_ (sys.measurableSet_overlineAZero_sigmaH m)
    exact ((@measurable_boolInd Ω (sys.sigmaH m) (sys.A m) (sys.measurable_A_sigmaH m)).sub
      ((measurable_clampedPropensity_sigmaL sys P m).mono
        (le_sup_left.trans (sys.sigmaG_le_sigmaH m)) le_rfl)).mul
      (hc_mL.mono (le_sup_left.trans (sys.sigmaG_le_sigmaH m)) le_rfl)
  have hM_bdd : ∀ ω, |M ω| ≤ Cq := fun ω ↦ by
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [M, Set.indicator_of_mem hmem, abs_mul]
      calc |boolInd (sys.A m ω) - clampedPropensity sys P m ω| * |c ω| ≤ 1 * Cq :=
            mul_le_mul (abs_boolInd_sub_clampedPropensity_le_one sys P m ω)
              (hc_bdd ω) (abs_nonneg _) zero_le_one
        _ = Cq := one_mul Cq
    · simp only [M, Set.indicator_of_notMem hmem, abs_zero]
      exact (norm_nonneg _).trans (hCq (sys.histL m ω))
  have hMH_eq : (fun ω ↦ (sys.overlineAZero m).indicator fTrue ω i) =
      fun ω ↦ M ω * mimickingHParam sys γ ψStar k ω := by
    ext ω
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [Set.indicator_of_mem hmem, fTrue, M, PiLp.smul_apply, smul_eq_mul, c]; ring
    · simp [Set.indicator_of_notMem hmem, M]
  have hMH_int : Integrable (fun ω ↦ M ω * mimickingHParam sys γ ψStar k ω) P :=
    hH_int.bdd_mul ((hM_mH.mono (sys.sigmaH_le m) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hM_bdd ω)
  change ∫ ω, (sys.overlineAZero m).indicator fTrue ω i ∂P = 0
  rw [hMH_eq, ← integral_condExp (sys.sigmaH_le m)]
  have hce_pull : P[fun ω ↦ M ω * mimickingHParam sys γ ψStar k ω | sys.sigmaH m] =ᵐ[P]
      fun ω ↦ M ω * P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω :=
    condExp_mul_of_stronglyMeasurable_left hM_mH.stronglyMeasurable hMH_int hH_int
  rw [integral_congr_ae hce_pull]
  have hmim := mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae_of sys hcons hm hmk hk hCI hmod_k
    hγ_meas_k hY0_int hYm_int hH_int
  let Z : Ω → ℝ := fun ω ↦ c ω * P[sys.Y0 k | sys.sigmaG m] ω
  have hLG : sys.sigmaL m ≤ sys.sigmaG m := by rw [sys.sigmaG_def]; exact le_sup_left
  have hZ_mG : AEStronglyMeasurable[sys.sigmaG m] Z P :=
    ((hc_mL.mono hLG le_rfl).stronglyMeasurable.aestronglyMeasurable).mul
      (stronglyMeasurable_condExp :
        StronglyMeasurable[sys.sigmaG m] (P[sys.Y0 k | sys.sigmaG m])).aestronglyMeasurable
  have hZ_int : Integrable Z P :=
    (integrable_condExp : Integrable (P[sys.Y0 k | sys.sigmaG m]) P).bdd_mul
      ((hc_mL.mono (sys.sigmaL_le m) le_rfl).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hc_bdd ω)
  have hrewrite : (fun ω ↦ M ω * P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω) =ᵐ[P]
      (sys.overlineAZero m).indicator
        fun ω ↦ Z ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) := by
    have h1 : (fun ω ↦ M ω * P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω) =ᵐ[P]
        (sys.overlineAZero m).indicator
          fun ω ↦ Z ω * (boolInd (sys.A m ω) - clampedPropensity sys P m ω) := by
      filter_upwards [hmim] with ω hω
      by_cases hmem : ω ∈ sys.overlineAZero m
      · simp only [M, Set.indicator_of_mem hmem] at hω ⊢
        simp only [Z, hω]; ring
      · simp [M, Set.indicator_of_notMem hmem]
    have h2 : (fun ω ↦ Z ω * (boolInd (sys.A m ω) - clampedPropensity sys P m ω))
        =ᵐ[P.restrict (sys.overlineAZero m)]
        fun ω ↦ Z ω * (boolInd (sys.A m ω) - pMod_m (sys.histL m ω)) := by
      filter_upwards [clampedPropensity_ae_eq sys hpMod_m] with ω hω
      rw [hω]
    rw [ae_eq_restrict_iff_indicator_ae_eq hm_set] at h2
    exact h1.trans h2
  rw [integral_congr_ae hrewrite, integral_indicator hm_set]
  exact integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero sys hpMod_m hZ_mG hZ_int

private lemma estFnG_eq_sum_indicator
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) :
    estFnG sys γ pMod q ψ = fun ω ↦
      ∑ m ∈ Finset.range (K + 1), ∑ k ∈ Finset.Icc (m + 1) (K + 1),
        ((sys.overlineAZero m).indicator fun ω' ↦
          (mimickingHParam sys γ ψ k ω' *
            (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω := by
  classical
  ext ω; rw [estFnG_def]; simp [Set.indicator_apply]

/-- Each `(m, k)` term (`m ≤ K`, `m < k ≤ K + 1`) of `estFnG` has expectation `0` at `(ψ_*, θ_*)`
under Assumptions `\ref{intconf}`, `\ref{cons}`, `\ref{model}`, and correct propensity. -/
theorem integral_estFnG_summand_eq_zero [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    (hq_meas : Measurable (q m k)) (hq_bdd : ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω in sys.overlineAZero m,
      (mimickingHParam sys γ ψStar k ω * (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) •
        q m k (sys.histL m ω) ∂P = 0 :=
  integral_estFnG_term_eq_zero_of sys hcons hm hmk hk (hnuc m hm k hmk hk)
    (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (hpMod m hm)
    (fun j _ _ ↦ hγ_meas j (by omega) k) hq_meas hq_bdd hY0_int hYm_int hH_int

lemma integrable_estFnG {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hp_meas : ∀ m ≤ K, Measurable (pMod m))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    Integrable (estFnG sys γ pMod q ψStar) P := by
  rw [estFnG_eq_sum_indicator]
  refine integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun k hk ↦ ?_
  have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmk : m < k := (Finset.mem_Icc.mp hk).1
  have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2
  have hHm : Measurable (mimickingHParam sys γ ψStar k) := measurable_mimickingH sys hγ_meas hkK
  exact integrable_overlineAZero_mul_A_sub_propensity_smul sys (hpMod m hmK)
    hHm.aestronglyMeasurable.restrict (hH_int k hkK)
    (hp_meas m hmK) (hq_meas m hmK k hmk hkK) (hq_bdd m hmK k hmk hkK)

/-- **Theorem `\ref{see}` (Unbiased Estimating Equations, parametric form)**: under Assumptions
`\ref{cons}`, `\ref{intconf}`, `\ref{model}`, and correct propensity `pMod`, the estimating
function `estFnG` has mean `0` at `(ψ_*, θ_*)`. -/
theorem integral_estFnG_eq_zero [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnG sys γ pMod q ψStar ω ∂P = 0 := by
  have hterm_int : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      Integrable ((sys.overlineAZero m).indicator fun ω ↦
        (mimickingHParam sys γ ψStar k ω *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) •
          q m k (sys.histL m ω)) P := fun m hm k hk ↦ by
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmk : m < k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2
    have hcongr_p : ((sys.overlineAZero m).indicator fun ω ↦
        (mimickingHParam sys γ ψStar k ω *
          (boolInd (sys.A m ω) - propensityFn sys P m (sys.histL m ω))) •
          q m k (sys.histL m ω)) =ᵐ[P]
        (sys.overlineAZero m).indicator fun ω ↦
          (mimickingHParam sys γ ψStar k ω *
            (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) •
            q m k (sys.histL m ω) := by
      have hm_set : MeasurableSet (sys.overlineAZero m) :=
        sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
      have hpeq : (fun ω ↦ propensityFn sys P m (sys.histL m ω)) = propensityCondExp sys P m :=
        (propensityCondExp_eq_comp sys P m).symm
      have hae := (ae_restrict_iff' hm_set).mp (hpMod m hmK)
      filter_upwards [hae] with ω hω
      by_cases hmem : ω ∈ sys.overlineAZero m
      · simp only [Set.indicator_of_mem hmem]
        have hcomp : propensityFn sys P m (sys.histL m ω) = propensityCondExp sys P m ω :=
          congrFun hpeq ω
        rw [hcomp, ← hω hmem]
      · simp [Set.indicator_of_notMem hmem]
    refine Integrable.congr ?_ hcongr_p
    have hHm : Measurable (mimickingHParam sys γ ψStar k) := measurable_mimickingH sys hγ_meas hkK
    exact integrable_overlineAZero_mul_A_sub_propensity_smul sys
      (propensityCondExp_eq_comp sys P m ▸ EventuallyEq.rfl)
      hHm.aestronglyMeasurable.restrict (hH_int k hkK)
      (measurable_propensityFn sys P m) (hq_meas m hmK k hmk hkK) (hq_bdd m hmK k hmk hkK)
  rw [estFnG_eq_sum_indicator,
    integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun k hk ↦ hterm_int m hm k hk]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [integral_finsetSum _ fun k hk ↦ hterm_int m hm k hk]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hmk : m < k := (Finset.mem_Icc.mp hk).1
  have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  rw [integral_indicator hm_set]
  exact integral_estFnG_summand_eq_zero sys hcons hnuc hmod hpMod hγ_meas hmK hmk hkK
    (hq_meas m hmK k hmk hkK) (hq_bdd m hmK k hmk hkK) (hY0_int k hkK)
    (fun j hj hjk ↦ hYm_int j k hjk hkK) (hH_int k hkK)

/-- **Theorem `\ref{see}` (True nonparametric coarse SNMM & true propensity form)**: plugging
the true `coarseSNMMFn sys P` and `propensityFn sys P` into `estFnG` gives mean `0` under
Consistency and No Unmeasured Confounding alone. -/
theorem integral_estFnG_true_eq_zero [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (ψ : EuclideanSpace ℝ (Fin p))
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingH sys (coarseSNMMFn sys P) k) P) :
    ∫ ω, estFnG sys (fun _ ↦ coarseSNMMFn sys P) (propensityFn sys P) q ψ ω ∂P = 0 := by
  have hmod : IsCorrectSNMMModel sys P (fun _ ↦ coarseSNMMFn sys P) ψ := fun m _ k _ _ ↦ by
    rw [coarseSNMMCondExp_eq_comp]
    exact EventuallyEq.rfl
  have hpMod : IsCorrectPropensityModel sys P (propensityFn sys P) := fun m _ ↦ by
    rw [propensityCondExp_eq_comp]
    exact EventuallyEq.rfl
  exact integral_estFnG_eq_zero sys hcons hnuc hmod hpMod
    (fun m _ k ↦ measurable_coarseSNMMFn sys P m k) hq_meas hq_bdd hY0_int hYm_int hH_int

/-- Empirical sample-average unbiasedness (`Theorem \ref{see}`): for identically distributed
observations `X_1, ..., X_n` with marginal law `P`, `E[P_n(G(\psi_*, \theta_*, q))] = 0`. -/
theorem integral_sampleAvg_estFnG_eq_zero [StandardBorelSpace Ω] {ΩS : Type*}
    [MeasurableSpace ΩS] {PS : Measure ΩS} {P : Measure Ω} [IsFiniteMeasure P]
    {n : ℕ} {X : Fin n → ΩS → Ω} (hX_map : ∀ i, PS.map (X i) = P)
    (hX_meas : ∀ i, AEMeasurable (X i) PS)
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hp_meas : ∀ m ≤ K, Measurable (pMod m))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ωs, ((n : ℝ)⁻¹ • ∑ i : Fin n, estFnG sys γ pMod q ψStar (X i ωs)) ∂PS = 0 := by
  have hG_meas : Measurable (estFnG sys γ pMod q ψStar) := by
    rw [estFnG_eq_sum_indicator]
    refine Finset.measurable_sum _ fun m hm ↦ Finset.measurable_sum _ fun k hk ↦ ?_
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hmk : m < k := (Finset.mem_Icc.mp hk).1
    have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2
    have hm_set : MeasurableSet (sys.overlineAZero m) :=
      sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
    exact Measurable.indicator
      (((measurable_mimickingH sys hγ_meas hkK).mul
        ((measurable_boolInd (sys.measurable_A m)).sub
          ((hp_meas m hmK).comp (sys.measurable_histL m)))).smul
        ((hq_meas m hmK k hmk hkK).comp (sys.measurable_histL m))) hm_set
  have hG_int_P : Integrable (estFnG sys γ pMod q ψStar) P :=
    integrable_estFnG sys hpMod hγ_meas hp_meas hq_meas hq_bdd hH_int
  have hG_int_S : ∀ i : Fin n, Integrable (fun ωs ↦ estFnG sys γ pMod q ψStar (X i ωs)) PS :=
    fun i ↦ (integrable_map_measure hG_meas.aestronglyMeasurable (hX_meas i)).mp
      ((hX_map i).symm ▸ hG_int_P)
  rw [integral_smul, integral_finsetSum _ fun i _ ↦ hG_int_S i]
  have hzero : ∀ i : Fin n, ∫ ωs, estFnG sys γ pMod q ψStar (X i ωs) ∂PS = 0 := fun i ↦ by
    rw [← integral_map (hX_meas i) hG_meas.aestronglyMeasurable, hX_map i]
    exact integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd hY0_int
      hYm_int hH_int
  simp [hzero]

/-- Remark after Theorem `\ref{see}` (`k ≤ m` vanishing): for any `k ≤ m ≤ K`, on
`\overline{A}_{m-1} = \overline{0}` we have `H_ψ(k) = Y_k = Y_k^{(\emptyset)}` regardless of `ψ`,
and `Y_k` is `\overline{L}_m`-measurable, so any `(m, k)` term with `k ≤ m` has expectation `0`
for **every** `ψ : EuclideanSpace ℝ (Fin p)`. -/
theorem integral_estFnG_le_m_eq_zero {P : Measure Ω} [IsFiniteMeasure P]
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (hpMod : IsCorrectPropensityModel sys P pMod)
    {m k : ℕ} (hm : m ≤ K) (hkm : k ≤ m)
    (hq_meas : Measurable (q m k)) (hq_bdd : ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY_int : Integrable (sys.Y k) P) (ψ : EuclideanSpace ℝ (Fin p)) :
    ∫ ω in sys.overlineAZero m,
      (mimickingHParam sys γ ψ k ω * (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) •
        q m k (sys.histL m ω) ∂P = 0 := by
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  have hH_eq_Y : ∀ ω ∈ sys.overlineAZero m, mimickingHParam sys γ ψ k ω = sys.Y k ω := fun ω hω ↦
    mimickingH_of_initTime_ge sys (γ ψ)
      (hkm.trans ((sys.mem_overlineAZero_iff_le_initTime (hm.trans (Nat.le_succ K))).mp hω))
  have hcongr : (fun ω ↦ (mimickingHParam sys γ ψ k ω *
      (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω))
      =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ (sys.Y k ω * (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) •
        q m k (sys.histL m ω) :=
    ae_restrict_of_forall_mem hm_set fun ω hω ↦ by dsimp only; rw [hH_eq_Y ω hω]
  rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hcongr)]
  have hLG : sys.sigmaL m ≤ sys.sigmaG m := by rw [sys.sigmaG_def]; exact le_sup_left
  exact integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero sys (hpMod m hm)
    ((sys.measurable_Y_sigmaL hkm).mono hLG le_rfl).stronglyMeasurable
    hY_int hq_meas hq_bdd

/-- CD4 baseline-shift invariance (§8.1): subtracting any `\sigma(\overline{L}_m)`-measurable
baseline shift `B_m` (such as `CD4_m` or `Y_m`) from both counterfactuals cancels identically in
`coarseSNMMCondExp`, leaves `H_ψ(k) - E[H_ψ(k) | \overline{L}_m, \overline{A}_{m-1}=0]`
unchanged on `\overline{A}_{m-1} = \overline{0}`, and leaves the `G` expectation invariant. -/
theorem cd4_shift_invariance_coarseSNMMCondExp {P : Measure Ω} (m k : ℕ) (B : Ω → ℝ) :
    condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P
        (fun ω ↦ (sys.Ym m k ω - B ω) - (sys.Y0 k ω - B ω)) =
      coarseSNMMCondExp sys P m k := by
  have h1 : (fun ω ↦ (sys.Ym m k ω - B ω) - (sys.Y0 k ω - B ω)) =
      fun ω ↦ sys.Ym m k ω - sys.Y0 k ω := by ext ω; ring
  rw [h1, coarseSNMMCondExp_def]

theorem cd4_shift_invariance_GStar_term {P : Measure Ω} [IsFiniteMeasure P]
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψ : EuclideanSpace ℝ (Fin p)) {m k : ℕ} (B : Ω → ℝ)
    (hBm : StronglyMeasurable[sys.sigmaL m] B) (hBint : Integrable B P)
    (hH_int : Integrable (mimickingHParam sys γ ψ k) P) :
    (fun ω ↦ (mimickingHParam sys γ ψ k ω - B ω) -
        condExpOn (sys.overlineAZero m) (sys.sigmaL m) P
          (fun ω' ↦ mimickingHParam sys γ ψ k ω' - B ω') ω)
      =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ mimickingHParam sys γ ψ k ω - outcomeCondExp sys P γ ψ m k ω := by
  rw [outcomeCondExp_def, condExpOn_def, condExpOn_def]
  have hsub : (P.restrict (sys.overlineAZero m))[fun ω' ↦ mimickingHParam sys γ ψ k ω' - B ω' |
      sys.sigmaL m] =ᵐ[P.restrict (sys.overlineAZero m)]
      (P.restrict (sys.overlineAZero m))[mimickingHParam sys γ ψ k | sys.sigmaL m] -
        (P.restrict (sys.overlineAZero m))[B | sys.sigmaL m] :=
    condExp_sub hH_int.integrableOn hBint.integrableOn (sys.sigmaL m)
  have hBce := condExp_of_stronglyMeasurable (sys.sigmaL_le m) hBm
    (hBint.integrableOn (s := sys.overlineAZero m))
  filter_upwards [hsub] with ω hω
  rw [hω]
  simp only [Pi.sub_apply]
  rw [hBce]; ring

theorem cd4_shift_invariance_estFnG_summand {P : Measure Ω} [IsFiniteMeasure P]
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hpMod : IsCorrectPropensityModel sys P pMod)
    {m k : ℕ} (hm : m ≤ K) (hq_meas : Measurable (q m k))
    (hq_bdd : ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (B : Ω → ℝ) (hBm : StronglyMeasurable[sys.sigmaL m] B) (hB_int : Integrable B P) :
    ∫ ω in sys.overlineAZero m,
      (B ω * (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) ∂P = 0 :=
  integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero sys (hpMod m hm)
    (hBm.mono (by rw [sys.sigmaG_def]; exact le_sup_left)) hB_int hq_meas hq_bdd

/-! #### Naive `q` Estimators (§7.3, Eq. `(\ref{naive1sim})`–`(\ref{naive2})`) -/

/-- First naive weight in simulations (Eq. `(\ref{naive1sim})`):
`\vec{q}_m^{\;m+12} = (\mathrm{CD4}_m, m, \mathrm{injdrug})^\top`, zero for `k ≠ m + 12`. -/
def naiveSim1 (cd4 injdrug : Cov → ℝ) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 3) :=
  if k = m + 12 then
    toLp 2 ![cd4 (hl ⟨m, Nat.lt_succ_self m⟩), (m : ℝ), injdrug (hl ⟨0, Nat.zero_lt_succ m⟩)]
  else 0

/-- Second naive weight in simulations (Eq. `(\ref{naive2sim})`):
`\vec{q}_m^{\;m+12} = (\mathrm{CD4}_m, \mathrm{injdrug}, \mathrm{CD4}_6)^\top` for `m ≥ 6`
(or `0` for `k ≠ m + 12` or `m < 6`). -/
def naiveSim2 (cd4 injdrug : Cov → ℝ) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 3) :=
  if h : k = m + 12 ∧ 6 ≤ m then
    toLp 2 ![cd4 (hl ⟨m, Nat.lt_succ_self m⟩), injdrug (hl ⟨0, Nat.zero_lt_succ m⟩),
      cd4 (hl ⟨6, by omega⟩)]
  else 0

/-- First naive weight in AIEDRP application (Eq. `(\ref{naive1})`):
`\vec{q}_m^{\;m+12} = (\sqrt{\mathrm{CD4}_m}, m, \mathrm{lvl}_m)^\top`, zero for `k ≠ m + 12`. -/
def naiveAppl1 (cd4 lvl : Cov → ℝ) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 3) :=
  if k = m + 12 then
    toLp 2 ![Real.sqrt (cd4 (hl ⟨m, Nat.lt_succ_self m⟩)), (m : ℝ),
      lvl (hl ⟨m, Nat.lt_succ_self m⟩)]
  else 0

/-- Second naive weight in AIEDRP application (Eq. `(\ref{naive2})`):
`\vec{q}_m^{\;m+12} = (\sqrt{\mathrm{CD4}_m}, \mathrm{lvl}_m, \mathrm{firstvisit}_m)^\top`,
zero for `k ≠ m + 12`. -/
def naiveAppl2 (cd4 lvl firstvisit : Cov → ℝ) (m k : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 3) :=
  if k = m + 12 then
    toLp 2 ![Real.sqrt (cd4 (hl ⟨m, Nat.lt_succ_self m⟩)), lvl (hl ⟨m, Nat.lt_succ_self m⟩),
      firstvisit (hl ⟨m, Nat.lt_succ_self m⟩)]
  else 0

private lemma measurable_toLp3 {α : Type*} [MeasurableSpace α] {f0 f1 f2 : α → ℝ}
    (h0 : Measurable f0) (h1 : Measurable f1) (h2 : Measurable f2) :
    Measurable fun x ↦ toLp 2 ![f0 x, f1 x, f2 x] := by
  refine (WithLp.measurable_toLp 2 (Fin 3 → ℝ)).comp (measurable_pi_iff.mpr fun j ↦ ?_)
  fin_cases j <;> [exact h0; exact h1; exact h2]

private lemma norm_toLp3_le {a b c A B C : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) (hc : |c| ≤ C) :
    ‖toLp 2 ![a, b, c]‖ ≤ √(A ^ 2 + B ^ 2 + C ^ 2) := by
  simp only [EuclideanSpace.norm_eq, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  refine Real.sqrt_le_sqrt ?_
  have h1 : a ^ 2 ≤ A ^ 2 := by rw [← sq_abs a]; exact sq_le_sq' (by linarith [abs_nonneg a]) ha
  have h2 : b ^ 2 ≤ B ^ 2 := by rw [← sq_abs b]; exact sq_le_sq' (by linarith [abs_nonneg b]) hb
  have h3 : c ^ 2 ≤ C ^ 2 := by rw [← sq_abs c]; exact sq_le_sq' (by linarith [abs_nonneg c]) hc
  linarith

lemma measurable_naiveSim1 {cd4 injdrug : Cov → ℝ} (hcd4 : Measurable cd4)
    (hinj : Measurable injdrug) (m k : ℕ) : Measurable (naiveSim1 cd4 injdrug m k) := by
  by_cases h : k = m + 12
  · have heq : naiveSim1 cd4 injdrug m k = fun hl ↦ toLp 2
        ![cd4 (hl ⟨m, Nat.lt_succ_self m⟩), (m : ℝ), injdrug (hl ⟨0, Nat.zero_lt_succ m⟩)] :=
      funext fun hl ↦ by simp only [naiveSim1, ite_eq_left h]
    rw [heq]
    exact measurable_toLp3 (hcd4.comp (measurable_pi_apply _)) measurable_const
      (hinj.comp (measurable_pi_apply _))
  · have heq : naiveSim1 cd4 injdrug m k = fun _ ↦ 0 :=
      funext fun hl ↦ by simp only [naiveSim1, ite_eq_right h]
    rw [heq]; exact measurable_const

lemma measurable_naiveSim2 {cd4 injdrug : Cov → ℝ} (hcd4 : Measurable cd4)
    (hinj : Measurable injdrug) (m k : ℕ) : Measurable (naiveSim2 cd4 injdrug m k) := by
  by_cases h : k = m + 12 ∧ 6 ≤ m
  · have heq : naiveSim2 cd4 injdrug m k = fun hl ↦ toLp 2
        ![cd4 (hl ⟨m, Nat.lt_succ_self m⟩), injdrug (hl ⟨0, Nat.zero_lt_succ m⟩),
          cd4 (hl ⟨6, by omega⟩)] :=
      funext fun hl ↦ by simp only [naiveSim2, dite_eq_left h]
    rw [heq]
    exact measurable_toLp3 (hcd4.comp (measurable_pi_apply _))
      (hinj.comp (measurable_pi_apply _)) (hcd4.comp (measurable_pi_apply _))
  · have heq : naiveSim2 cd4 injdrug m k = fun _ ↦ 0 :=
      funext fun hl ↦ by simp only [naiveSim2, dite_eq_right h]
    rw [heq]; exact measurable_const

lemma measurable_naiveAppl1 {cd4 lvl : Cov → ℝ} (hcd4 : Measurable cd4) (hlvl : Measurable lvl)
    (m k : ℕ) : Measurable (naiveAppl1 cd4 lvl m k) := by
  by_cases h : k = m + 12
  · have heq : naiveAppl1 cd4 lvl m k = fun hl ↦ toLp 2
        ![Real.sqrt (cd4 (hl ⟨m, Nat.lt_succ_self m⟩)), (m : ℝ),
          lvl (hl ⟨m, Nat.lt_succ_self m⟩)] :=
      funext fun hl ↦ by simp only [naiveAppl1, ite_eq_left h]
    rw [heq]
    exact measurable_toLp3
      (Real.continuous_sqrt.measurable.comp (hcd4.comp (measurable_pi_apply _)))
      measurable_const (hlvl.comp (measurable_pi_apply _))
  · have heq : naiveAppl1 cd4 lvl m k = fun _ ↦ 0 :=
      funext fun hl ↦ by simp only [naiveAppl1, ite_eq_right h]
    rw [heq]; exact measurable_const

lemma measurable_naiveAppl2 {cd4 lvl firstvisit : Cov → ℝ} (hcd4 : Measurable cd4)
    (hlvl : Measurable lvl) (hfv : Measurable firstvisit) (m k : ℕ) :
    Measurable (naiveAppl2 cd4 lvl firstvisit m k) := by
  by_cases h : k = m + 12
  · have heq : naiveAppl2 cd4 lvl firstvisit m k = fun hl ↦ toLp 2
        ![Real.sqrt (cd4 (hl ⟨m, Nat.lt_succ_self m⟩)), lvl (hl ⟨m, Nat.lt_succ_self m⟩),
          firstvisit (hl ⟨m, Nat.lt_succ_self m⟩)] :=
      funext fun hl ↦ by simp only [naiveAppl2, ite_eq_left h]
    rw [heq]
    exact measurable_toLp3
      (Real.continuous_sqrt.measurable.comp (hcd4.comp (measurable_pi_apply _)))
      (hlvl.comp (measurable_pi_apply _)) (hfv.comp (measurable_pi_apply _))
  · have heq : naiveAppl2 cd4 lvl firstvisit m k = fun _ ↦ 0 :=
      funext fun hl ↦ by simp only [naiveAppl2, ite_eq_right h]
    rw [heq]; exact measurable_const

lemma naiveSim1_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {cd4 injdrug : Cov → ℝ} (hcd4 : Measurable cd4) (hinj : Measurable injdrug)
    (hcd4_bdd : ∃ C, ∀ c, |cd4 c| ≤ C) (hinj_bdd : ∃ C, ∀ c, |injdrug c| ≤ C)
    {γ : EuclideanSpace ℝ (Fin 3) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin 3)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnG sys γ pMod (naiveSim1 cd4 injdrug) ψStar ω ∂P = 0 := by
  obtain ⟨C1, hC1⟩ := hcd4_bdd; obtain ⟨C2, hC2⟩ := hinj_bdd
  refine integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas
    (fun m _ k _ _ ↦ measurable_naiveSim1 hcd4 hinj m k)
    (fun m _ k _ _ ↦ ⟨√(C1 ^ 2 + (m : ℝ) ^ 2 + C2 ^ 2), fun x ↦ ?_⟩)
    hY0_int hYm_int hH_int
  by_cases h : k = m + 12
  · simp only [naiveSim1, ite_eq_left h]; exact norm_toLp3_le (hC1 _) (by simp) (hC2 _)
  · simp [naiveSim1, h, Real.sqrt_nonneg]

lemma naiveSim2_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {cd4 injdrug : Cov → ℝ} (hcd4 : Measurable cd4) (hinj : Measurable injdrug)
    (hcd4_bdd : ∃ C, ∀ c, |cd4 c| ≤ C) (hinj_bdd : ∃ C, ∀ c, |injdrug c| ≤ C)
    {γ : EuclideanSpace ℝ (Fin 3) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin 3)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnG sys γ pMod (naiveSim2 cd4 injdrug) ψStar ω ∂P = 0 := by
  obtain ⟨C1, hC1⟩ := hcd4_bdd; obtain ⟨C2, hC2⟩ := hinj_bdd
  refine integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas
    (fun m _ k _ _ ↦ measurable_naiveSim2 hcd4 hinj m k)
    (fun m _ k _ _ ↦ ⟨√(C1 ^ 2 + C2 ^ 2 + C1 ^ 2), fun x ↦ ?_⟩)
    hY0_int hYm_int hH_int
  by_cases h : k = m + 12 ∧ 6 ≤ m
  · simp only [naiveSim2, dite_eq_left h]; exact norm_toLp3_le (hC1 _) (hC2 _) (hC1 _)
  · simp [naiveSim2, h, Real.sqrt_nonneg]

lemma naiveAppl1_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {cd4 lvl : Cov → ℝ} (hcd4 : Measurable cd4) (hlvl : Measurable lvl)
    (hcd4_bdd : ∃ C : ℝ, ∀ c, |cd4 c| ≤ C) (hlvl_bdd : ∃ C : ℝ, ∀ c, |lvl c| ≤ C)
    {γ : EuclideanSpace ℝ (Fin 3) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin 3)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnG sys γ pMod (naiveAppl1 cd4 lvl) ψStar ω ∂P = 0 := by
  obtain ⟨C1, hC1⟩ := hcd4_bdd; obtain ⟨C2, hC2⟩ := hlvl_bdd
  refine integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas
    (fun m _ k _ _ ↦ measurable_naiveAppl1 hcd4 hlvl m k)
    (fun m _ k _ _ ↦ ⟨√((√C1) ^ 2 + (m : ℝ) ^ 2 + C2 ^ 2), fun x ↦ ?_⟩)
    hY0_int hYm_int hH_int
  by_cases h : k = m + 12
  · simp only [naiveAppl1, ite_eq_left h]
    have hsq : |√(cd4 (x ⟨m, Nat.lt_succ_self m⟩))| ≤ √C1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC1 _))
    exact norm_toLp3_le hsq (by simp) (hC2 _)
  · simp [naiveAppl1, h, Real.sqrt_nonneg]

lemma naiveAppl2_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {cd4 lvl firstvisit : Cov → ℝ} (hcd4 : Measurable cd4) (hlvl : Measurable lvl)
    (hfv : Measurable firstvisit)
    (hcd4_bdd : ∃ C : ℝ, ∀ c, |cd4 c| ≤ C) (hlvl_bdd : ∃ C : ℝ, ∀ c, |lvl c| ≤ C)
    (hfv_bdd : ∃ C : ℝ, ∀ c, |firstvisit c| ≤ C)
    {γ : EuclideanSpace ℝ (Fin 3) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} {ψStar : EuclideanSpace ℝ (Fin 3)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnG sys γ pMod (naiveAppl2 cd4 lvl firstvisit) ψStar ω ∂P = 0 := by
  obtain ⟨C1, hC1⟩ := hcd4_bdd; obtain ⟨C2, hC2⟩ := hlvl_bdd; obtain ⟨C3, hC3⟩ := hfv_bdd
  refine integral_estFnG_eq_zero sys hcons hnuc hmod hpMod hγ_meas
    (fun m _ k _ _ ↦ measurable_naiveAppl2 hcd4 hlvl hfv m k)
    (fun m _ k _ _ ↦ ⟨√((√C1) ^ 2 + C2 ^ 2 + C3 ^ 2), fun x ↦ ?_⟩)
    hY0_int hYm_int hH_int
  by_cases h : k = m + 12
  · simp only [naiveAppl2, ite_eq_left h]
    have hsq : |√(cd4 (x ⟨m, Nat.lt_succ_self m⟩))| ≤ √C1 := by
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hC1 _))
    exact norm_toLp3_le hsq (hC2 _) (hC3 _)
  · simp [naiveAppl2, h, Real.sqrt_nonneg]

/-! #### Restricted 1-Year Window Unbiasedness (§9, Assumption `\ref{modelappl}`) -/

/-- No unmeasured confounding restricted to the window
`k ∈ Icc (max (m + 1) rMin) (min (m + rMax) (K + 1))` (`§9`). -/
def IsRestrictedWindowNoUnmeasuredConfounding [StandardBorelSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (rMin rMax : ℕ) : Prop :=
  ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
    CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
      (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P

private lemma estFnGWindow_eq_sum_indicator (rMin rMax : ℕ)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) :
    estFnGWindow sys rMin rMax γ pMod q ψ = fun ω ↦
      ∑ m ∈ Finset.range (K + 1),
        ∑ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
        ((sys.overlineAZero m).indicator fun ω' ↦
          (mimickingHParam sys γ ψ k ω' *
            (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω := by
  classical
  ext ω; rw [estFnGWindow_def]; simp [Set.indicator_apply]

/-- Section 9 restricted-window unbiasedness (Assumption `\ref{modelappl}`, e.g. `rMin = 12,
rMax = 12` in AIEDRP): `estFnGWindow` has expectation `0` at `ψ_*` assuming
`HasRestrictedWindow` and `IsRestrictedWindowNoUnmeasuredConfounding` strictly inside the window. -/
theorem integral_estFnGWindow_eq_zero [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {rMin rMax : ℕ}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys)
    (hnuc_win : IsRestrictedWindowNoUnmeasuredConfounding sys P rMin rMax)
    (hmod_win : HasRestrictedWindow sys P rMin rMax γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hp_meas : ∀ m ≤ K, Measurable (pMod m))
    (hq_meas : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGWindow sys rMin rMax γ pMod q ψStar ω ∂P = 0 := by
  have hterm_int : ∀ m ∈ Finset.range (K + 1),
      ∀ k ∈ Finset.Icc (max (m + 1) rMin) (min (m + rMax) (K + 1)),
      Integrable ((sys.overlineAZero m).indicator fun ω ↦
        (mimickingHParam sys γ ψStar k ω *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) •
          q m k (sys.histL m ω)) P := fun m hm k hk ↦ by
    have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hkK : k ≤ K + 1 := (Finset.mem_Icc.mp hk).2.trans (min_le_right _ _)
    have hHm : Measurable (mimickingHParam sys γ ψStar k) := measurable_mimickingH sys hγ_meas hkK
    exact integrable_overlineAZero_mul_A_sub_propensity_smul sys (hpMod m hmK)
      hHm.aestronglyMeasurable.restrict (hH_int k hkK)
      (hp_meas m hmK) (hq_meas m hmK k hk) (hq_bdd m hmK k hk)
  rw [estFnGWindow_eq_sum_indicator,
    integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun k hk ↦ hterm_int m hm k hk]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  rw [integral_finsetSum _ fun k hk ↦ hterm_int m hm k hk]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hmK : m ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hk_icc := Finset.mem_Icc.mp hk
  have hmk : m < k := (le_max_left (m + 1) rMin).trans hk_icc.1
  have hkK : k ≤ K + 1 := hk_icc.2.trans (min_le_right _ _)
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  have hmod_k : ∀ j, m ≤ j → j < k →
      (fun ω ↦ γ ψStar j k (sys.histL0 j ω)) =ᵐ[P.restrict (sys.initTimeEq j)]
        coarseSNMMCondExp sys P j k := by
    intro j hmj hjk
    have hk_j : k ∈ Finset.Icc (max (j + 1) rMin) (min (j + rMax) (K + 1)) := by
      rw [Finset.mem_Icc]
      refine ⟨max_le (Nat.succ_le_of_lt hjk) ((le_max_right (m + 1) rMin).trans hk_icc.1),
        le_min ((hk_icc.2.trans (min_le_left _ _)).trans (Nat.add_le_add_right hmj rMax)) hkK⟩
    exact hmod_win j (by omega) k hk_j
  rw [integral_indicator hm_set]
  exact integral_estFnG_term_eq_zero_of sys hcons hmK hmk hkK (hnuc_win m hmK k hk)
    hmod_k (hpMod m hmK) (fun j _ _ ↦ hγ_meas j (by omega) k) (hq_meas m hmK k hk)
    (hq_bdd m hmK k hk) (hY0_int k hkK) (fun j hj hjk ↦ hYm_int j k hjk hkK) (hH_int k hkK)

end UnbiasedEstimatingEquations

end Papers.arxiv_2106_12677

end
