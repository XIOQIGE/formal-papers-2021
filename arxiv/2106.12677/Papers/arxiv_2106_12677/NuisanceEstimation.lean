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

public import Papers.arxiv_2106_12677.DoublyRobust

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Double Robustness, Pooled Logistic Nuisance Estimation, and Projected Efficiency

Formalization of §6.2 (``, Theorem `\ref{DR}`, Theorem `\ref{thetahat}`, and
Theorem `\ref{3or1e}`) of Judith J. Lok, *Optimal estimation of coarse structural nested mean
models with application to initiating ART in HIV infected patients* (`arXiv:2106.12677`), under
standard Lean axioms.

## Main declarations

* §1 (`DoubleRobustness`, Theorem `\ref{DR}`): `IsCorrectOutcomeModel`,
  `integrable_weighted_DR_summand`, `weighted_DR_summand_eq_zero_of`, `theorem_DR_unbiased`,
  `theorem_DR_consistent_and_asymptotic_normal`.
* §2 (`PooledLogisticNuisance`, Theorem `\ref{thetahat}`): `stackVec`, `fstCLM`,
  `secondMomentMatrix_stackVec`, `estFnCovMatrix_stackVec_eq_fromBlocks`,
  `sandwichVar_fromBlocks_zero₂₁_toBlocks₁₁`,
  `sandwichVar_fromBlocks_zero₂₁_zero₁₂_cov_toBlocks₁₁`,
  `sandwichVar_fromBlocks_zero₂₁_zero₁₂_toBlocks₁₁`,
  `joint_upperTri_orthogonal_stackVec_asymptotic_normal`,
  `joint_orthogonal_stackVec_asymptotic_normal`, `logisticProb`, `logisticPropensity`,
  `pooledLogisticLogLik`, `pooledLogisticScore`, `hasFDerivAt_pooledLogisticLogLik`,
  `pooledLogisticScore_mem_nuisanceScoreSpace`,
  `crossSecondMomentMatrix_estFnGStar_pooledLogisticScore_eq_zero`,
  `integral_pooledLogisticScore_eq_zero`, `hasFDerivAt_integral_estFnGStar_theta_zero`,
  `theorem_thetahat_asymptotic_normal`.
* §3 (`ProjectedEstimatingEquation`, Theorem `\ref{3or1e}`): `projMatrixG`, `estFnGZero`,
  `crossSecondMomentMatrix_estFnGZero_lDot_eq_zero`, `stackVec_estFnGZero_eq_zero_iff`,
  `stackVec_finsetSum_estFnGZero_eq_zero_iff`, `sandwichVar_neg_secondMomentMatrix`,
  `estFnGZero_sub_estFnGStar_mem_nuisanceScoreSpace`, `theorem_3or1e_sandwich_posSemidef`,
  `theorem_3or1e_asymptotic_normal`, `theorem_3or1e_joint_estFnG_asymptotic_normal`.

## Formalization Notes

See `Webapp_opt_arxiv.tex` L157–158 (strict positive definiteness vs. `.PosSemidef` in the proof
of Theorem `\ref{m-3or1e}`) recorded in `README.md#formalization-notes` and demonstrated on
`sysW` in `WitnessErrata.lean` (`erratum_webapp_3or1e_posDef_counterexample`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. Double Robustness -/

section DoubleRobustness

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Correct parametric specification of the conditional outcome regression
`e_{m,k}(\overline{L}_m) = E[H_k(\psi_*) \mid \overline{L}_m, \overline{A}_{m-1} = 0]`. -/
def IsCorrectOutcomeModel (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψStar : EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
    (fun ω ↦ eMod m k (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      outcomeCondExp sys P γ ψStar m k

lemma isCorrectOutcomeModel_def (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ)
    (ψStar : EuclideanSpace ℝ (Fin p)) :
    IsCorrectOutcomeModel sys P γ eMod ψStar =
      (∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        (fun ω ↦ eMod m k (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
          outcomeCondExp sys P γ ψStar m k) := rfl

@[simp] lemma isCorrectOutcomeModel_iff {P : Measure Ω}
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} :
    IsCorrectOutcomeModel sys P γ eMod ψStar ↔
      ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
        (fun ω ↦ eMod m k (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
          outcomeCondExp sys P γ ψStar m k := Iff.rfl

section DRTheorems

variable {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
  {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
  {eMod : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
  {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
  {ψStar : EuclideanSpace ℝ (Fin p)}

/-- Integrability of a bounded `sigmaG m`-weighted doubly-robust `(m, k)` summand on the
untreated-prior-to-`m` event `sys.overlineAZero m`. -/
lemma integrable_weighted_DR_summand {P : Measure Ω} {m k : ℕ} {W : Ω → ℝ}
    (_hm : m ≤ K) (_hmk : m < k) (_hk : k ≤ K + 1)
    (hpMod_meas : Measurable (pMod m)) (hpMod_bdd : ∃ Cp : ℝ, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : Measurable (eMod m k))
    (he_int : Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hq_meas : Measurable (q m k)) (hq_bdd : ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P)
    (hWm : AEStronglyMeasurable[sys.sigmaG m] W P) (hW_bdd : ∃ CW : ℝ, ∀ ω, |W ω| ≤ CW) :
    Integrable (fun ω ↦ (W ω * (mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
      (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω))
      (P.restrict (sys.overlineAZero m)) := by
  obtain ⟨CW0, hCW0⟩ := hW_bdd; let CW := max CW0 0
  obtain ⟨Cp0, hCp0⟩ := hpMod_bdd; let Cp := max Cp0 0
  obtain ⟨Cq0, hCq0⟩ := hq_bdd; let Cq := max Cq0 0
  have hm_fun : AEStronglyMeasurable (fun ω ↦ (W ω *
      (mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
      (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω))
      (P.restrict (sys.overlineAZero m)) :=
    (((hWm.mono (sys.sigmaG_le m)).restrict.mul (hH_int.aestronglyMeasurable.restrict.sub
      (he_meas.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict)).mul
      ((measurable_boolInd (sys.measurable_A m)).aestronglyMeasurable.restrict.sub
        (hpMod_meas.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict)).smul
      (hq_meas.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict
  refine ((hH_int.integrableOn.sub he_int).norm.const_mul (CW * (1 + Cp) * Cq)).mono' hm_fun
    (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
  have hAp : |boolInd (sys.A m ω) - pMod m (sys.histL m ω)| ≤ 1 + Cp :=
    (abs_sub _ _).trans (add_le_add ((abs_of_nonneg (boolInd_nonneg _)).trans_le (boolInd_le_one _))
      ((hCp0 _).trans (le_max_left _ _)))
  calc |W ω| * |mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)| *
        |boolInd (sys.A m ω) - pMod m (sys.histL m ω)| * ‖q m k (sys.histL m ω)‖
      ≤ CW * |mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)| * (1 + Cp) * Cq :=
        mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right ((hCW0 ω).trans (le_max_left _ _))
          (abs_nonneg _)) hAp (abs_nonneg _) (by positivity))
          ((hCq0 _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    _ = CW * (1 + Cp) * Cq *
          |mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)| := by ring

/-- Vanishing expectation of a bounded `sigmaG m`-weighted doubly-robust `(m, k)` summand on
`sys.overlineAZero m` when either the propensity model `pMod` or the outcome regression model
`eMod` is correctly specified. -/
lemma weighted_DR_summand_eq_zero_of [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {m k : ℕ} {W : Ω → ℝ}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨ IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hpMod_meas : ∀ j ≤ K, Measurable (pMod j))
    (hpMod_bdd : ∀ j ≤ K, ∃ Cp : ℝ, ∀ x, |pMod j x| ≤ Cp)
    (he_meas : ∀ j ≤ K, ∀ k', j < k' → k' ≤ K + 1 → Measurable (eMod j k'))
    (he_int : ∀ j ≤ K, ∀ k', j < k' → k' ≤ K + 1 →
      Integrable (fun ω ↦ eMod j k' (sys.histL j ω)) (P.restrict (sys.overlineAZero j)))
    (hγ_meas : ∀ j ≤ K, ∀ k', Measurable (γ ψStar j k'))
    (hq_meas : Measurable (q m k)) (hq_bdd : ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P)
    (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    (hWm : AEStronglyMeasurable[sys.sigmaG m] W P) (hW_bdd : ∃ CW : ℝ, ∀ ω, |W ω| ≤ CW) :
    ∫ ω in sys.overlineAZero m, (W ω *
      (mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
      (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) ∂P = 0 := by
  obtain ⟨CW0, hCW0⟩ := hW_bdd; let CW := max CW0 0
  have hCW : ∀ ω, |W ω| ≤ CW := fun ω ↦ (hCW0 ω).trans (le_max_left _ _)
  have hCW_nn : 0 ≤ CW := le_max_right _ _
  obtain ⟨Cq0, hCq0⟩ := hq_bdd; let Cq := max Cq0 0
  have hCq : ∀ x, ‖q m k x‖ ≤ Cq := fun x ↦ (hCq0 x).trans (le_max_left _ _)
  have hm_set := measurableSet_overlineAZero sys m
  rcases hpMod_or_heMod with hpMod | heMod
  · have h1_int := integrable_overlineAZero_smul_A_sub_pMod sys (fun ω ↦ q m k (sys.histL m ω))
      (hpMod m hm) ((hWm.mono (sys.sigmaG_le m)).restrict.mul hH_int.aestronglyMeasurable.restrict)
      (hH_int.integrableOn.bdd_mul (c := CW) (hWm.mono (sys.sigmaG_le m)).restrict
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hCW ω))
      ((hq_meas.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict) ⟨Cq, fun _ ↦ hCq _⟩
    have h2_int := integrable_overlineAZero_smul_A_sub_pMod sys (fun ω ↦ q m k (sys.histL m ω))
      (hpMod m hm) ((hWm.mono (sys.sigmaG_le m)).restrict.mul
        ((he_meas m hm k hmk hk).comp (sys.measurable_histL m)).aestronglyMeasurable.restrict)
      ((he_int m hm k hmk hk).bdd_mul (c := CW) (hWm.mono (sys.sigmaG_le m)).restrict
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hCW ω))
      ((hq_meas.comp (sys.measurable_histL m)).aestronglyMeasurable.restrict) ⟨Cq, fun _ ↦ hCq _⟩
    have h1_int' : Integrable (fun ω ↦ (W ω * mimickingHParam sys γ ψStar k ω *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω))
        (P.restrict (sys.overlineAZero m)) := h1_int
    have h2_int' : Integrable (fun ω ↦ (W ω * eMod m k (sys.histL m ω) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω))
        (P.restrict (sys.overlineAZero m)) := h2_int
    rw [show (fun ω ↦ (W ω * (mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)) =
        fun ω ↦ (W ω * mimickingHParam sys γ ψStar k ω *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) -
        (W ω * eMod m k (sys.histL m ω) *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) from
        funext fun ω ↦ by rw [← sub_smul]; congr 1; ring,
      integral_sub h1_int' h2_int', sub_eq_zero]
    have hI1 : ∫ ω in sys.overlineAZero m, (W ω * mimickingHParam sys γ ψStar k ω *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) ∂P = 0 := by
      apply PiLp.ext fun i ↦ ?_
      change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω in sys.overlineAZero m,
        (W ω * mimickingHParam sys γ ψStar k ω *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) ∂P) = 0
      rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm h1_int']
      have hqi_G : Measurable[sys.sigmaG m] (fun ω ↦ q m k (sys.histL m ω) i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
          (hq_meas.comp (Measurable.of_comap_le le_rfl))).mono
          (by rw [sys.sigmaG_def]; exact le_sup_left) le_rfl
      rw [show (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) ((W ω * mimickingHParam sys γ ψStar k ω *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω))) =
          fun ω ↦ (W ω * q m k (sys.histL m ω) i) * mimickingHParam sys γ ψStar k ω *
            (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) from funext fun ω ↦ by
            simp only [EuclideanSpace.coe_proj, PiLp.smul_apply, smul_eq_mul]; ring]
      exact integral_crossterm_eq_zero sys hcons hnuc hmod hpMod hγ_meas hm hmk hk
        (hWm.mul hqi_G.aestronglyMeasurable) ⟨CW * Cq, fun ω ↦ by
          rw [abs_mul]; exact mul_le_mul (hCW ω)
            ((PiLp.norm_apply_le (q m k (sys.histL m ω)) i).trans (hCq _))
            (abs_nonneg _) hCW_nn⟩ hY0_int hYm_int hH_int
    let B : Ω → ℝ := (sys.overlineAZero m).indicator fun ω ↦ W ω * eMod m k (sys.histL m ω)
    have hBm_G : AEStronglyMeasurable[sys.sigmaG m] B P :=
      (hWm.mul (((((he_meas m hm k hmk hk).comp (Measurable.of_comap_le le_rfl)).mono
        (by rw [sys.sigmaG_def]; exact le_sup_left) le_rfl).indicator
        (sys.measurableSet_overlineAZero_sigmaG m)).aestronglyMeasurable (μ := P))).congr
        (Eventually.of_forall fun ω ↦ by by_cases h : ω ∈ sys.overlineAZero m <;> simp [B, h])
    have hI2 : ∫ ω in sys.overlineAZero m, (W ω * eMod m k (sys.histL m ω) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) ∂P = 0 := by
      rw [← integral_indicator hm_set,
        show (sys.overlineAZero m).indicator (fun ω ↦ (W ω * eMod m k (sys.histL m ω) *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)) =
          (sys.overlineAZero m).indicator fun ω ↦ (B ω * (boolInd (sys.A m ω) -
            pMod m (sys.histL m ω))) • q m k (sys.histL m ω) from funext fun ω ↦ by
            by_cases h : ω ∈ sys.overlineAZero m <;> simp [B, h], integral_indicator hm_set]
      exact integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero_local sys (hpMod m hm) hBm_G
        ((integrable_indicator_iff hm_set).mpr ((he_int m hm k hmk hk).bdd_mul (c := CW)
          (hWm.mono (sys.sigmaG_le m)).restrict
          (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hCW ω)))
        hq_meas ⟨Cq, hCq⟩
    rw [hI1, hI2]
  · obtain ⟨Cp0, hCp0⟩ := hpMod_bdd m hm; let Cp := max Cp0 0
    have hCp : ∀ x, |pMod m x| ≤ Cp := fun x ↦ (hCp0 x).trans (le_max_left _ _)
    have hLm_H : sys.sigmaL m ≤ sys.sigmaH m := by rw [sys.sigmaH_def]; exact le_sup_left
    have hce_H := outcomeCondExp_ae_eq_condExp_sigmaH_of sys hcons hm hmk hk (hnuc m hm k hmk hk)
      (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (fun j _ _ ↦ hγ_meas j (by omega) k)
      hY0_int hYm_int hH_int
    have hdiff_int := integrable_weighted_DR_summand sys hm hmk hk (hpMod_meas m hm)
      (hpMod_bdd m hm) (he_meas m hm k hmk hk) (he_int m hm k hmk hk) hq_meas ⟨Cq0, hCq0⟩
      hH_int hWm ⟨CW0, hCW0⟩
    apply PiLp.ext fun i ↦ ?_
    change (EuclideanSpace.proj (𝕜 := ℝ) i) (∫ ω in sys.overlineAZero m, (W ω *
      (mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
      (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω) ∂P) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hdiff_int]
    let F : Ω → ℝ := (sys.overlineAZero m).indicator fun ω ↦
      W ω * (boolInd (sys.A m ω) - pMod m (sys.histL m ω)) * q m k (sys.histL m ω) i
    have hFm_H : AEStronglyMeasurable[sys.sigmaH m] F P :=
      ((hWm.mono (sys.sigmaG_le_sigmaH m)).mul (((((sys.measurable_boolInd_A_sigmaH m).sub
        (((hpMod_meas m hm).comp (Measurable.of_comap_le le_rfl)).mono hLm_H le_rfl)).mul
        (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
          (hq_meas.comp (Measurable.of_comap_le le_rfl))).mono hLm_H le_rfl)).indicator
          (sys.measurableSet_overlineAZero_sigmaH m)).aestronglyMeasurable (μ := P))).congr
        (Eventually.of_forall fun ω ↦ by
          by_cases h : ω ∈ sys.overlineAZero m <;> simp [F, h, mul_assoc])
    have hF_bd : ∀ ω, |F ω| ≤ CW * (1 + Cp) * Cq := fun ω ↦ by
      by_cases hmem : ω ∈ sys.overlineAZero m
      · simp only [F, Set.indicator_of_mem hmem, abs_mul]
        have hAp : |boolInd (sys.A m ω) - pMod m (sys.histL m ω)| ≤ 1 + Cp :=
          (abs_sub _ _).trans (add_le_add
            ((abs_of_nonneg (boolInd_nonneg _)).trans_le (boolInd_le_one _)) (hCp _))
        exact mul_le_mul (mul_le_mul (hCW ω) hAp (abs_nonneg _) hCW_nn)
          ((PiLp.norm_apply_le (q m k (sys.histL m ω)) i).trans (hCq _)) (abs_nonneg _)
          (by positivity)
      · simp [F, hmem, show 0 ≤ CW * (1 + Cp) * Cq by positivity]
    have hcongr : (fun ω ↦ (EuclideanSpace.proj (𝕜 := ℝ) i) ((W ω *
        (mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
        (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)))
        =ᵐ[P.restrict (sys.overlineAZero m)]
        fun ω ↦ F ω * (mimickingHParam sys γ ψStar k ω -
          P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω) := by
      filter_upwards [ae_restrict_mem hm_set, heMod m hm k hmk hk, hce_H] with ω hmem he hce
      simp only [F, Set.indicator_of_mem hmem, EuclideanSpace.coe_proj, PiLp.smul_apply,
        smul_eq_mul, he, hce]; ring
    rw [setIntegral_congr_ae hm_set ((ae_restrict_iff' hm_set).mp hcongr),
      ← integral_indicator hm_set,
      show (sys.overlineAZero m).indicator (fun ω ↦ F ω * (mimickingHParam sys γ ψStar k ω -
        P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω)) =
        fun ω ↦ F ω * (mimickingHParam sys γ ψStar k ω -
          P[mimickingHParam sys γ ψStar k | sys.sigmaH m] ω) from funext fun ω ↦ by
          by_cases h : ω ∈ sys.overlineAZero m <;> simp [F, h]]
    exact integral_mul_sub_condExp_eq_zero (sys.sigmaH_le m) hFm_H hH_int
      ((hH_int.sub integrable_condExp).bdd_mul (c := CW * (1 + Cp) * Cq)
        (hFm_H.mono (sys.sigmaH_le m))
        (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hF_bd ω))

/-- Double robustness unbiasedness: `E[estFnGStarModel(ψ_*, pMod, eMod, q)] = 0` whenever either
`pMod` is a correct propensity model or `eMod` is a correct outcome regression model. -/
theorem theorem_DR_unbiased [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨ IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m))
    (hpMod_bdd : ∀ m ≤ K, ∃ Cp : ℝ, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    ∫ ω, estFnGStarModel sys γ pMod eMod q ψStar ω ∂P = 0 := by
  have hterm_int : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      Integrable ((sys.overlineAZero m).indicator fun ω ↦
        ((mimickingHParam sys γ ψStar k ω - eMod m k (sys.histL m ω)) *
          (boolInd (sys.A m ω) - pMod m (sys.histL m ω))) • q m k (sys.histL m ω)) P :=
    fun m hm k hk ↦ by
      have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_icc := Finset.mem_Icc.mp hk
      rw [integrable_indicator_iff (measurableSet_overlineAZero sys m), IntegrableOn]
      have h0 := integrable_weighted_DR_summand sys hmK hk_icc.1 hk_icc.2
        (hpMod_meas m hmK) (hpMod_bdd m hmK) (he_meas m hmK k hk_icc.1 hk_icc.2)
        (he_int m hmK k hk_icc.1 hk_icc.2) (hq_meas m hmK k hk_icc.1 hk_icc.2)
        (hq_bdd m hmK k hk_icc.1 hk_icc.2) (hH_int k hk_icc.2)
        (measurable_const : Measurable[sys.sigmaG m] (fun _ : Ω ↦ (1 : ℝ))).aestronglyMeasurable
        ⟨1, fun _ ↦ by norm_num⟩
      simpa only [one_mul] using h0
  have hsum : estFnGStarModel sys γ pMod eMod q ψStar = fun ω ↦ ∑ m ∈ Finset.range (K + 1),
      ∑ k ∈ Finset.Icc (m + 1) (K + 1), ((sys.overlineAZero m).indicator fun ω' ↦
        ((mimickingHParam sys γ ψStar k ω' - eMod m k (sys.histL m ω')) *
          (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω := by
    classical refine funext fun ω ↦ ?_; rw [estFnGStarModel_def]
    exact Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      by_cases h : ω ∈ sys.overlineAZero m <;> simp [h]
  rw [hsum, integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ (hterm_int m hm)]
  refine Finset.sum_eq_zero fun m hm ↦ ?_; rw [integral_finsetSum _ (hterm_int m hm)]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm); have hk_icc := Finset.mem_Icc.mp hk
  rw [integral_indicator (measurableSet_overlineAZero sys m)]
  have h0 := weighted_DR_summand_eq_zero_of sys hcons hnuc hmod hpMod_or_heMod
    hpMod_meas hpMod_bdd he_meas he_int hγ_meas (hq_meas m hmK k hk_icc.1 hk_icc.2)
    (hq_bdd m hmK k hk_icc.1 hk_icc.2) (hY0_int k hk_icc.2) (fun j _ hjk ↦ hYm_int j k hjk
      hk_icc.2) (hH_int k hk_icc.2) hmK hk_icc.1 hk_icc.2
    (measurable_const : Measurable[sys.sigmaG m] (fun _ : Ω ↦ (1 : ℝ))).aestronglyMeasurable
    ⟨1, fun _ ↦ by norm_num⟩
  simpa only [one_mul] using h0

/-- Double robustness consistency and asymptotic Gaussian normality of Z-estimators solving
`estFnGStarModel`. -/
theorem theorem_DR_consistent_and_asymptotic_normal [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (V : Matrix (Fin p) (Fin p) ℝ) (hV : IsUnit V.det)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨ IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m))
    (hpMod_bdd : ∀ m ≤ K, ∃ Cp : ℝ, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖q m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P)
    (hDR_lp : MemLp (estFnGStarModel sys γ pMod eMod q ψStar) 2 P)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {U : (i : ι) → Ωn i → ℝ} {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    {W : ΩG → EuclideanSpace ℝ (Fin p)}
    (hr : Tendsto r l atTop)
    (hΨ_at : Ψ ψStar = ∫ ω, estFnGStarModel sys γ pMod eMod q ψStar ω ∂P)
    (hΨ_sep : ∀ ε > 0, ∃ δ > 0, ∀ ψ : EuclideanSpace ℝ (Fin p), ε ≤ dist ψ ψStar → δ ≤ ‖Ψ ψ‖)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) ψStar)
    (hψ_meas : ∀ i, AEMeasurable (ψ_hat i) (Pn i))
    (happrox : IsApproxZEstimator l Pn Ψ_est ψ_hat)
    (hZ_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est i ω (ψ_hat i ω)‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + ‖ψ_hat i ω - ψStar‖) ≤
      ‖(Ψ_est i ω (ψ_hat i ω) - Ψ (ψ_hat i ω)) - (Ψ_est i ω ψStar - Ψ ψStar)‖}) l (𝓝 0))
    (hU_bound : ∀ i ω ψ, ‖Ψ_est i ω ψ - Ψ ψ‖ ≤ U i ω)
    (hU_tend : ∀ c > 0, Tendsto (fun i ↦ (Pn i).real {ω | c ≤ U i ω}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω ψStar) l Z Pn P')
    (hZ : HasLaw Z
      (multivariateGaussian 0 (estFnCovMatrix P (estFnGStarModel sys γ pMod eMod q ψStar))) P')
    (hW : HasLaw W (multivariateGaussian 0
      (sandwichVar V (estFnCovMatrix P (estFnGStarModel sys γ pMod eMod q ψStar)))) PG) :
    (∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ dist (ψ_hat i ω) ψStar}) l (𝓝 0)) ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W Pn PG := by
  have hΨ0 : Ψ ψStar = 0 := hΨ_at.trans (theorem_DR_unbiased sys hcons hnuc hmod hpMod_or_heMod
    hpMod_meas hpMod_bdd he_meas he_int hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int)
  have hid : HasIdentifiableZero Ψ ψStar := ⟨hΨ0, hΨ_sep⟩
  have hcons_hat : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ dist (ψ_hat i ω) ψStar}) l (𝓝 0) :=
    fun ε hε ↦ tendsto_measureReal_dist_ge_of_isApproxZEstimator hid happrox hU_bound hU_tend hε
  have hcons_norm : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖ψ_hat i ω - ψStar‖}) l (𝓝 0) :=
    fun ε hε ↦ by simpa only [dist_eq_norm] using hcons_hat ε hε
  have hS_psd : (estFnCovMatrix P (estFnGStarModel sys γ pMod eMod q ψStar)).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hDR_lp
      (hΨ_at ▸ hΨ0 : ∫ ω, estFnGStarModel sys γ pMod eMod q ψStar ω ∂P = 0)]
    exact posSemidef_secondMomentMatrix hDR_lp
  exact ⟨hcons_hat, tendstoInDistribution_huber_sandwich_multivariateGaussian hV hS_psd hr hΨ0
    hΨ_deriv hψ_meas hcons_norm hZ_approx heq hCLT hZ hW⟩

end DRTheorems

end DoubleRobustness

/-! ### 2. Pooled Logistic Nuisance Estimation -/

section PooledLogisticNuisance

/-- Direct-sum concatenation of two Euclidean vectors. -/
def stackVec {I₁ I₂ : Type*} (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂) :
    EuclideanSpace ℝ (I₁ ⊕ I₂) := WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

lemma stackVec_def {I₁ I₂ : Type*} (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂) :
    stackVec x y = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := rfl

@[simp] lemma stackVec_apply_inl {I₁ I₂ : Type*} (x : EuclideanSpace ℝ I₁)
    (y : EuclideanSpace ℝ I₂) (i : I₁) : stackVec x y (Sum.inl i) = x i := rfl

@[simp] lemma stackVec_apply_inr {I₁ I₂ : Type*} (x : EuclideanSpace ℝ I₁)
    (y : EuclideanSpace ℝ I₂) (j : I₂) : stackVec x y (Sum.inr j) = y j := rfl

/-- Continuous linear projection onto the first factor of `EuclideanSpace ℝ (I₁ ⊕ I₂)`. -/
def fstCLM (I₁ I₂ : Type*) [Fintype I₁] [Fintype I₂] :
    EuclideanSpace ℝ (I₁ ⊕ I₂) →L[ℝ] EuclideanSpace ℝ I₁ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ z (Sum.inl i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]
      simp only [Real.norm_eq_abs, sq_abs]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

@[simp] lemma fstCLM_apply (I₁ I₂ : Type*) [Fintype I₁] [Fintype I₂]
    (z : EuclideanSpace ℝ (I₁ ⊕ I₂)) (i : I₁) : fstCLM I₁ I₂ z i = z (Sum.inl i) := rfl

private lemma memLp_stackVec {Ω I₁ I₂ : Type*} [MeasurableSpace Ω] [Fintype I₁] [Fintype I₂]
    {P : Measure Ω} {X : Ω → EuclideanSpace ℝ I₁} {Y : Ω → EuclideanSpace ℝ I₂}
    (hX : MemLp X 2 P) (hY : MemLp Y 2 P) : MemLp (fun ω ↦ stackVec (X ω) (Y ω)) 2 P := by
  rw [memLp_piLp_iff]; rintro (i | j)
  · simpa using memLp_coord hX i
  · simpa using memLp_coord hY j

private lemma integral_stackVec_eq_zero {Ω I₁ I₂ : Type*} [MeasurableSpace Ω] [Fintype I₁]
    [Fintype I₂] {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → EuclideanSpace ℝ I₁}
    {Y : Ω → EuclideanSpace ℝ I₂} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    ∫ ω, stackVec (X ω) (Y ω) ∂P = 0 := by
  have hXY := memLp_stackVec hX hY
  apply PiLp.ext; rintro (i | j)
  · have hi := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hX.integrable one_le_two)
    have hij := (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i : I₁ ⊕ I₂)).integral_comp_comm
      (hXY.integrable one_le_two)
    change ∫ ω, X ω i ∂P = (∫ ω, X ω ∂P) i at hi
    change ∫ ω, stackVec (X ω) (Y ω) (Sum.inl i) ∂P = (∫ ω, stackVec (X ω) (Y ω) ∂P) (Sum.inl i)
      at hij
    rw [← hij]; simp only [stackVec_apply_inl]; rw [hi, hX0]; rfl
  · have hj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hY.integrable one_le_two)
    have hij := (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : I₁ ⊕ I₂)).integral_comp_comm
      (hXY.integrable one_le_two)
    change ∫ ω, Y ω j ∂P = (∫ ω, Y ω ∂P) j at hj
    change ∫ ω, stackVec (X ω) (Y ω) (Sum.inr j) ∂P = (∫ ω, stackVec (X ω) (Y ω) ∂P) (Sum.inr j)
      at hij
    rw [← hij]; simp only [stackVec_apply_inr]; rw [hj, hY0]; rfl

lemma secondMomentMatrix_stackVec {Ω I₁ I₂ : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Ω → EuclideanSpace ℝ I₁) (Y : Ω → EuclideanSpace ℝ I₂) :
    secondMomentMatrix P (fun ω ↦ stackVec (X ω) (Y ω)) =
      Matrix.fromBlocks (secondMomentMatrix P X) (crossSecondMomentMatrix P X Y)
        (crossSecondMomentMatrix P Y X) (secondMomentMatrix P Y) := by
  ext (i | i) (j | j) <;> simp [stackVec]

lemma estFnCovMatrix_stackVec_eq_fromBlocks {Ω I₁ I₂ : Type*} [MeasurableSpace Ω] [Fintype I₁]
    [Fintype I₂] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ I₁}
    {Y : Ω → EuclideanSpace ℝ I₂} (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hX0 : ∫ ω, X ω ∂P = 0) (hY0 : ∫ ω, Y ω ∂P = 0) :
    estFnCovMatrix P (fun ω ↦ stackVec (X ω) (Y ω)) =
      Matrix.fromBlocks (estFnCovMatrix P X) (crossSecondMomentMatrix P X Y)
        (crossSecondMomentMatrix P Y X) (estFnCovMatrix P Y) := by
  rw [estFnCovMatrix_eq_secondMomentMatrix (memLp_stackVec hX hY)
      (integral_stackVec_eq_zero hX hY hX0 hY0),
    estFnCovMatrix_eq_secondMomentMatrix hX hX0,
    estFnCovMatrix_eq_secondMomentMatrix hY hY0, secondMomentMatrix_stackVec]

/-- Exact upper-triangular block-matrix sandwich variance formula. -/
lemma sandwichVar_fromBlocks_zero₂₁_toBlocks₁₁ {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (D₁₁ : Matrix I₁ I₁ ℝ) (D₁₂ : Matrix I₁ I₂ ℝ)
    (D₂₂ : Matrix I₂ I₂ ℝ) (S₁₁ : Matrix I₁ I₁ ℝ) (S₁₂ : Matrix I₁ I₂ ℝ)
    (S₂₁ : Matrix I₂ I₁ ℝ) (S₂₂ : Matrix I₂ I₂ ℝ) (hD : IsUnit D₁₁ ↔ IsUnit D₂₂) :
    (sandwichVar (Matrix.fromBlocks D₁₁ D₁₂ 0 D₂₂)
      (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).toBlocks₁₁ =
      D₁₁⁻¹ * (S₁₁ - D₁₂ * D₂₂⁻¹ * S₂₁ - S₁₂ * (D₁₂ * D₂₂⁻¹).transpose +
        D₁₂ * D₂₂⁻¹ * S₂₂ * (D₁₂ * D₂₂⁻¹).transpose) * D₁₁⁻¹.transpose := by
  rw [sandwichVar_def, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff D₁₁ D₁₂ D₂₂ hD,
    Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_multiply]
  ext i j
  simp only [Matrix.toBlocks₁₁, Matrix.fromBlocks_apply₁₁, Matrix.of_apply, Matrix.neg_mul,
    Matrix.mul_neg, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul,
    sub_eq_add_neg, Matrix.mul_assoc, Matrix.add_apply, Matrix.neg_apply]
  abel

/-- Upper-triangular block sandwich variance with orthogonal middle covariance (`S₁₂ = 0`,
`S₂₁ = 0`): reduces to `sandwichVar D₁₁ S₁₁ + D₁₁⁻¹ (D₁₂ sandwichVar D₂₂ S₂₂ D₁₂ᵀ) D₁₁⁻¹ᵀ`,
matching Eq. `(\ref{esttheta1})` (`Webapp_opt_arxiv.tex` L152–154). -/
lemma sandwichVar_fromBlocks_zero₂₁_zero₁₂_cov_toBlocks₁₁ {I₁ I₂ : Type*} [Fintype I₁]
    [DecidableEq I₁] [Fintype I₂] [DecidableEq I₂] (D₁₁ : Matrix I₁ I₁ ℝ)
    (D₁₂ : Matrix I₁ I₂ ℝ) (D₂₂ : Matrix I₂ I₂ ℝ) (S₁₁ : Matrix I₁ I₁ ℝ)
    (S₂₂ : Matrix I₂ I₂ ℝ) (hD : IsUnit D₁₁ ↔ IsUnit D₂₂) :
    (sandwichVar (Matrix.fromBlocks D₁₁ D₁₂ 0 D₂₂)
      (Matrix.fromBlocks S₁₁ 0 0 S₂₂)).toBlocks₁₁ =
      sandwichVar D₁₁ S₁₁ +
        D₁₁⁻¹ * (D₁₂ * sandwichVar D₂₂ S₂₂ * D₁₂.transpose) * D₁₁⁻¹.transpose := by
  rw [sandwichVar_fromBlocks_zero₂₁_toBlocks₁₁ D₁₁ D₁₂ D₂₂ S₁₁ 0 0 S₂₂ hD]
  simp only [sandwichVar_def, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.transpose_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]

/-- Block-diagonal sandwich variance projection onto the `(1, 1)` block. -/
lemma sandwichVar_fromBlocks_zero₂₁_zero₁₂_toBlocks₁₁ {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] (D₁₁ : Matrix I₁ I₁ ℝ) (D₂₂ : Matrix I₂ I₂ ℝ)
    (S₁₁ : Matrix I₁ I₁ ℝ) (S₂₂ : Matrix I₂ I₂ ℝ) (hD : IsUnit D₁₁ ↔ IsUnit D₂₂) :
    (sandwichVar (Matrix.fromBlocks D₁₁ 0 0 D₂₂) (Matrix.fromBlocks S₁₁ 0 0 S₂₂)).toBlocks₁₁ =
      sandwichVar D₁₁ S₁₁ := by
  rw [sandwichVar_fromBlocks_zero₂₁_zero₁₂_cov_toBlocks₁₁ D₁₁ 0 D₂₂ S₁₁ S₂₂ hD]
  simp

/-- Block-stacked asymptotic Gaussian normality for joint Z-estimators whose population Jacobian
is block upper-triangular `(D_ψψ, D_ψθ; 0, D_θθ)` and whose estimating functions `G` and `S`
have zero cross-second-moment matrix. -/
theorem joint_upperTri_orthogonal_stackVec_asymptotic_normal {p qDim : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → EuclideanSpace ℝ (Fin p)} {S : Ω → EuclideanSpace ℝ (Fin qDim)}
    {ψStar : EuclideanSpace ℝ (Fin p)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    {Dψψ : Matrix (Fin p) (Fin p) ℝ} (Dψθ : Matrix (Fin p) (Fin qDim) ℝ)
    {Dθθ : Matrix (Fin qDim) (Fin qDim) ℝ}
    (hDψψ : IsUnit Dψψ.det) (hDθθ : IsUnit Dθθ.det)
    (hG_lp : MemLp G 2 P) (hS_lp : MemLp S 2 P)
    (hG0 : ∫ ω, G ω ∂P = 0) (hS0 : ∫ ω, S ω ∂P = 0)
    (hcross0 : crossSecondMomentMatrix P G S = 0)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p ⊕ Fin qDim) →
      EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {θ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin qDim)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {W : ΩG → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    (hr : Tendsto r l atTop) (hΨ0 : Ψ (stackVec ψStar θStar) = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ))
      (stackVec ψStar θStar))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (θ_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω)) - Ψ (stackVec (ψ_hat i ω) (θ_hat i ω))) -
          (Ψ_est i ω (stackVec ψStar θStar) - Ψ (stackVec ψStar θStar))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω (stackVec ψStar θStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω))))) PG) :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω))
      (multivariateGaussian 0 (sandwichVar Dψψ (estFnCovMatrix P G) +
        Dψψ⁻¹ * (Dψθ * sandwichVar Dθθ (estFnCovMatrix P S) * Dψθ.transpose) *
          Dψψ⁻¹.transpose)) PG := by
  have hcross0_sym : crossSecondMomentMatrix P S G = 0 := by
    ext i j; simp_rw [crossSecondMomentMatrix_apply, mul_comm]
    exact congrFun (congrFun hcross0 j) i
  have hCov_block : estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)) =
      Matrix.fromBlocks (estFnCovMatrix P G) 0 0 (estFnCovMatrix P S) := by
    rw [estFnCovMatrix_stackVec_eq_fromBlocks hG_lp hS_lp hG0 hS0, hcross0, hcross0_sym]
  have hjoint_lp := memLp_stackVec hG_lp hS_lp
  have hS_psd : (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω))).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hjoint_lp
      (integral_stackVec_eq_zero hG_lp hS_lp hG0 hS0)]
    exact posSemidef_secondMomentMatrix hjoint_lp
  have hD_unit : IsUnit (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ).det := by
    rw [Matrix.det_fromBlocks_zero₂₁]; exact hDψψ.mul hDθθ
  have hjoint_clt := tendstoInDistribution_huber_sandwich_multivariateGaussian hD_unit hS_psd hr
    hΨ0 hΨ_deriv hjoint_meas hjoint_cons hZ_approx heq hCLT hZ hW
  have hproj_eq : (fun i ω ↦ fstCLM (Fin p) (Fin qDim)
      (r i • (stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar))) =
      fun i ω ↦ r i • (ψ_hat i ω - ψStar) := by ext i ω j; simp [stackVec]
  have hSand_psd : (sandwichVar (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)))).PosSemidef := by
    rw [show sandwichVar (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ) _ =
      (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ)⁻¹ * _ * (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ)⁻¹ᴴ from by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, sandwichVar_def]]
    exact hS_psd.mul_mul_conjTranspose_same _
  have hmap := TauCeti.Probability.map_comp_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin p ⊕ Fin qDim)) hSand_psd (Sum.inl : Fin p → Fin p ⊕ Fin qDim)
  have hD_iff : IsUnit Dψψ ↔ IsUnit Dθθ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    exact ⟨fun _ ↦ hDθθ, fun _ ↦ hDψψ⟩
  have hsub : (sandwichVar (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)))).submatrix Sum.inl Sum.inl =
      sandwichVar Dψψ (estFnCovMatrix P G) +
        Dψψ⁻¹ * (Dψθ * sandwichVar Dθθ (estFnCovMatrix P S) * Dψθ.transpose) *
          Dψψ⁻¹.transpose := by
    rw [hCov_block]
    exact sandwichVar_fromBlocks_zero₂₁_zero₁₂_cov_toBlocks₁₁ Dψψ Dψθ Dθθ _ _ hD_iff
  refine ⟨hproj_eq ▸ hjoint_clt.continuous_comp (fstCLM (Fin p) (Fin qDim)).continuous,
    ⟨(fstCLM (Fin p) (Fin qDim)).continuous.aemeasurable.comp_aemeasurable hW.1, ?_⟩⟩
  have hmapW : Measure.map (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω)) PG =
      Measure.map (fstCLM (Fin p) (Fin qDim)) (Measure.map W PG) :=
    ((fstCLM (Fin p) (Fin qDim)).continuous.aemeasurable.map_map_of_aemeasurable hW.1).symm
  have hfst_fn : ⇑(fstCLM (Fin p) (Fin qDim)) =
      fun x : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k) := by
    ext x k; simp
  have hzero_proj : (WithLp.toLp 2 fun k : Fin p ↦
      (0 : EuclideanSpace ℝ (Fin p ⊕ Fin qDim)) (Sum.inl k)) = 0 := by ext k; simp
  rw [hmapW, hW.2, hfst_fn, hmap, hzero_proj, hsub]

/-- Block-stacked asymptotic Gaussian normality for joint Z-estimators whose population Jacobian
is block-diagonal and whose estimating functions `G` and `S` have zero cross-second-moment matrix,
showing that estimating the nuisance component `θ` leaves the marginal asymptotic sandwich
variance of `ψ_hat` unchanged. -/
theorem joint_orthogonal_stackVec_asymptotic_normal {p qDim : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → EuclideanSpace ℝ (Fin p)} {S : Ω → EuclideanSpace ℝ (Fin qDim)}
    {ψStar : EuclideanSpace ℝ (Fin p)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    {Dψψ : Matrix (Fin p) (Fin p) ℝ} {Dθθ : Matrix (Fin qDim) (Fin qDim) ℝ}
    (hDψψ : IsUnit Dψψ.det) (hDθθ : IsUnit Dθθ.det)
    (hG_lp : MemLp G 2 P) (hS_lp : MemLp S 2 P)
    (hG0 : ∫ ω, G ω ∂P = 0) (hS0 : ∫ ω, S ω ∂P = 0)
    (hcross0 : crossSecondMomentMatrix P G S = 0)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p ⊕ Fin qDim) →
      EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {θ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin qDim)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {W : ΩG → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    (hr : Tendsto r l atTop) (hΨ0 : Ψ (stackVec ψStar θStar) = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψψ 0 0 Dθθ))
      (stackVec ψStar θStar))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (θ_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω)) - Ψ (stackVec (ψ_hat i ω) (θ_hat i ω))) -
          (Ψ_est i ω (stackVec ψStar θStar) - Ψ (stackVec ψStar θStar))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω (stackVec ψStar θStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar (Matrix.fromBlocks Dψψ 0 0 Dθθ)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω))))) PG) :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω))
      (multivariateGaussian 0 (sandwichVar Dψψ (estFnCovMatrix P G))) PG := by
  simpa using joint_upperTri_orthogonal_stackVec_asymptotic_normal 0 hDψψ hDθθ hG_lp hS_lp hG0 hS0
    hcross0 hr hΨ0 hΨ_deriv hjoint_meas hjoint_cons hZ_approx heq hCLT hZ hW

/-- Standard logistic sigmoid `σ(z) = (1 + exp(-z))⁻¹`. -/
def logisticProb (z : ℝ) : ℝ := (1 + Real.exp (-z))⁻¹

lemma logisticProb_def (z : ℝ) : logisticProb z = (1 + Real.exp (-z))⁻¹ := rfl

lemma logisticProb_pos (z : ℝ) : 0 < logisticProb z :=
  inv_pos.mpr (add_pos zero_lt_one (Real.exp_pos (-z)))

lemma logisticProb_lt_one (z : ℝ) : logisticProb z < 1 :=
  inv_lt_one_of_one_lt₀ (lt_add_of_pos_right 1 (Real.exp_pos (-z)))

lemma hasDerivAt_logisticProb (z : ℝ) :
    HasDerivAt logisticProb (logisticProb z * (1 - logisticProb z)) z := by
  have hden : 1 + Real.exp (-z) ≠ 0 := ne_of_gt (add_pos zero_lt_one (Real.exp_pos (-z)))
  have hd : HasDerivAt (fun t ↦ 1 + Real.exp (-t)) (-Real.exp (-z)) z := by
    simpa using (((hasDerivAt_id z).neg).exp).const_add 1
  refine (hd.inv hden).congr_deriv ?_; simp only [logisticProb]; field_simp [hden]; ring

lemma hasDerivAt_log_logisticProb (z : ℝ) :
    HasDerivAt (fun t ↦ Real.log (logisticProb t)) (1 - logisticProb z) z := by
  have hp := ne_of_gt (logisticProb_pos z)
  exact ((hasDerivAt_logisticProb z).log hp).congr_deriv (mul_div_cancel_left₀ _ hp)

lemma hasDerivAt_log_one_sub_logisticProb (z : ℝ) :
    HasDerivAt (fun t ↦ Real.log (1 - logisticProb t)) (-logisticProb z) z := by
  have h1p : 1 - logisticProb z ≠ 0 := ne_of_gt (sub_pos.mpr (logisticProb_lt_one z))
  refine (((hasDerivAt_logisticProb z).const_sub 1).log h1p).congr_deriv ?_
  rw [neg_div]; exact congrArg Neg.neg (mul_div_cancel_right₀ _ h1p)

/-- Pooled logistic propensity model `p_m(\overline{l}_m; θ) = σ(⟨θ, x_m(\overline{l}_m)⟩)`. -/
def logisticPropensity {Cov : Type*} {qDim : ℕ}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    (θ : EuclideanSpace ℝ (Fin qDim)) (m : ℕ) (hl : Fin (m + 1) → Cov) : ℝ :=
  logisticProb ⟪θ, x m hl⟫_ℝ

lemma logisticPropensity_def {Cov : Type*} {qDim : ℕ}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    (θ : EuclideanSpace ℝ (Fin qDim)) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    logisticPropensity x θ m hl = logisticProb ⟪θ, x m hl⟫_ℝ := rfl

section LogisticScore

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Individual pooled-logistic log-likelihood contribution over `m = 0, ..., K`. -/
def pooledLogisticLogLik {qDim : ℕ}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    (θ : EuclideanSpace ℝ (Fin qDim)) (ω : Ω) : ℝ := by
  classical
  exact ∑ m ∈ Finset.range (K + 1), if ω ∈ sys.overlineAZero m then
    boolInd (sys.A m ω) * Real.log (logisticPropensity x θ m (sys.histL m ω)) +
      (1 - boolInd (sys.A m ω)) * Real.log (1 - logisticPropensity x θ m (sys.histL m ω))
  else 0

/-- Pooled-logistic score function
`S_θ(θ) = ∑_{m=0}^K 1_{\overline{A}_{m-1}=0} (A_m - p_m(θ)) x_m`. -/
def pooledLogisticScore {qDim : ℕ}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    (θ : EuclideanSpace ℝ (Fin qDim)) (ω : Ω) : EuclideanSpace ℝ (Fin qDim) :=
  nuisanceScoreSum sys (logisticPropensity x θ) x ω

lemma pooledLogisticScore_def {qDim : ℕ}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    (θ : EuclideanSpace ℝ (Fin qDim)) (ω : Ω) :
    pooledLogisticScore sys x θ ω = nuisanceScoreSum sys (logisticPropensity x θ) x ω := rfl

/-- Exact Fréchet differentiability of the pooled logistic log-likelihood with score
`pooledLogisticScore`. -/
theorem hasFDerivAt_pooledLogisticLogLik {qDim : ℕ}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    (θ : EuclideanSpace ℝ (Fin qDim)) (ω : Ω) :
    HasFDerivAt (fun θ' ↦ pooledLogisticLogLik sys x θ' ω)
      (innerSL ℝ (pooledLogisticScore sys x θ ω)) θ := by
  classical
  have hterm : ∀ m ∈ Finset.range (K + 1), HasFDerivAt (fun θ' ↦ if ω ∈ sys.overlineAZero m then
      boolInd (sys.A m ω) * Real.log (logisticPropensity x θ' m (sys.histL m ω)) +
        (1 - boolInd (sys.A m ω)) * Real.log (1 - logisticPropensity x θ' m (sys.histL m ω))
      else 0) (innerSL ℝ (nuisanceTerm sys (logisticPropensity x θ) x m ω)) θ := fun m _ ↦ by
    rw [nuisanceTerm_def]
    by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [hmem, ↓reduceIte, Set.indicator_of_mem hmem, logisticPropensity]
      have hlin : HasFDerivAt (fun θ' : EuclideanSpace ℝ (Fin qDim) ↦
          ⟪θ', x m (sys.histL m ω)⟫_ℝ) (innerSL ℝ (x m (sys.histL m ω))) θ := by
        rw [show (fun θ' : EuclideanSpace ℝ (Fin qDim) ↦ ⟪θ', x m (sys.histL m ω)⟫_ℝ) =
          innerSL ℝ (x m (sys.histL m ω)) from funext fun _ ↦ real_inner_comm _ _]
        exact (innerSL ℝ (x m (sys.histL m ω))).hasFDerivAt
      refine (((hasDerivAt_log_logisticProb ⟪θ, x m (sys.histL m ω)⟫_ℝ).comp_hasFDerivAt
        θ hlin).const_mul (boolInd (sys.A m ω)) |>.add
        (((hasDerivAt_log_one_sub_logisticProb ⟪θ, x m (sys.histL m ω)⟫_ℝ).comp_hasFDerivAt
          θ hlin).const_mul (1 - boolInd (sys.A m ω)))).congr_fderiv ?_
      ext v
      simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, real_inner_smul_left]
      ring
    · simp only [hmem, ↓reduceIte, Set.indicator_of_notMem hmem, map_zero]
      exact hasFDerivAt_const _ θ
  rw [show (fun θ' ↦ pooledLogisticLogLik sys x θ' ω) =
      ∑ m ∈ Finset.range (K + 1), fun θ' ↦ if ω ∈ sys.overlineAZero m then
        boolInd (sys.A m ω) * Real.log (logisticPropensity x θ' m (sys.histL m ω)) +
          (1 - boolInd (sys.A m ω)) * Real.log (1 - logisticPropensity x θ' m (sys.histL m ω))
        else 0 from funext fun θ' ↦ by simp [pooledLogisticLogLik]]
  refine (HasFDerivAt.sum hterm).congr_fderiv ?_
  ext v; simp only [pooledLogisticScore_def, nuisanceScoreSum_def, sum_apply,
    innerSL_apply_apply, sum_inner]

lemma pooledLogisticScore_mem_nuisanceScoreSpace {qDim : ℕ} {P : Measure Ω}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    (θ : EuclideanSpace ℝ (Fin qDim)) (hx_meas : ∀ m ≤ K, Measurable (x m))
    (hx_lp : ∀ m ≤ K, MemLp (fun ω ↦ x m (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m))) :
    pooledLogisticScore sys x θ ∈ nuisanceScoreSpace sys P (logisticPropensity x θ) :=
  ⟨x, hx_meas, hx_lp, rfl⟩

/-- Orthogonality `E[G^*(ψ_*, θ_*) S_θ(θ_*)^T] = 0` to the pooled logistic score. -/
theorem crossSecondMomentMatrix_estFnGStar_pooledLogisticScore_eq_zero [StandardBorelSpace Ω]
    {qDim : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    {ψStar : EuclideanSpace ℝ (Fin p)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P (logisticPropensity x θStar))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖q m k u‖ ≤ C)
    (hx_meas : ∀ m ≤ K, Measurable (x m))
    (hx_lp : ∀ m ≤ K, MemLp (fun ω ↦ x m (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m)))
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P) :
    crossSecondMomentMatrix P (estFnGStar sys P γ (logisticPropensity x θStar) q ψStar)
      (pooledLogisticScore sys x θStar) = 0 := by
  ext i j
  exact integral_estFnGStar_mul_nuisance_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd
    hY0_lp hYm_int hH_lp (pooledLogisticScore_mem_nuisanceScoreSpace sys x θStar hx_meas hx_lp) i j

/-- Zero-mean unbiasedness `E[S_θ(θ_*)] = 0` of the pooled logistic score at a correctly
specified propensity parameter `θ_*`. -/
theorem integral_pooledLogisticScore_eq_zero {qDim : ℕ} {P : Measure Ω} [IsFiniteMeasure P]
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    {θStar : EuclideanSpace ℝ (Fin qDim)}
    (hpMod : IsCorrectPropensityModel sys P (logisticPropensity x θStar))
    (hx_meas : ∀ m ≤ K, Measurable (x m))
    (hx_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ u, ‖x m u‖ ≤ C) :
    ∫ ω, pooledLogisticScore sys x θStar ω ∂P = 0 := by
  have hx_lp : ∀ m ≤ K,
      MemLp (fun ω ↦ x m (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m)) :=
    fun m hm ↦ MemLp.of_bound ((hx_meas m hm).comp (sys.measurable_histL m)).aestronglyMeasurable
      (hx_bdd m hm).choose (Eventually.of_forall fun ω ↦ (hx_bdd m hm).choose_spec _)
  have hterm_int : ∀ m ∈ Finset.range (K + 1),
      Integrable (nuisanceTerm sys (logisticPropensity x θStar) x m) P := fun m hm ↦ by
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact (memLp_nuisanceTerm sys hpMod hmK (hx_meas m hmK) (hx_lp m hmK)).integrable one_le_two
  simp_rw [pooledLogisticScore_def, nuisanceScoreSum_def]
  rw [integral_finsetSum _ hterm_int]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [show nuisanceTerm sys (logisticPropensity x θStar) x m = (sys.overlineAZero m).indicator
    fun ω ↦ ((1 : ℝ) * (boolInd (sys.A m ω) - logisticPropensity x θStar m (sys.histL m ω))) •
      x m (sys.histL m ω) from funext fun ω ↦ by rw [nuisanceTerm_def]; simp,
    integral_indicator (measurableSet_overlineAZero sys m)]
  exact integral_overlineAZero_mul_A_sub_propensity_smul_eq_zero_local sys (hpMod m hmK)
    aestronglyMeasurable_const (integrable_const 1) (hx_meas m hmK) (hx_bdd m hmK)

/-- Under `IsCorrectSNMMModel`, `θ ↦ E[G^*(ψ_*, θ, q)]` is identically zero and thus has
Fréchet derivative `0` at `θ_*`. -/
theorem hasFDerivAt_integral_estFnGStar_theta_zero [StandardBorelSpace Ω] {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    (pModFamily : Θ → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)} (θStar : Θ)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hp_meas : ∀ θ, ∀ m ≤ K, Measurable (pModFamily θ m))
    (hp_bdd : ∀ θ, ∀ m ≤ K, ∃ Cp : ℝ, ∀ u, |pModFamily θ m u| ≤ Cp)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖q m k u‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    HasFDerivAt (fun θ ↦ ∫ ω, estFnGStar sys P γ (pModFamily θ) q ψStar ω ∂P)
      (0 : Θ →L[ℝ] EuclideanSpace ℝ (Fin p)) θStar := by
  have hzero : (fun θ ↦ ∫ ω, estFnGStar sys P γ (pModFamily θ) q ψStar ω ∂P) = fun _ ↦ 0 :=
    funext fun θ ↦ theorem_DR_unbiased sys hcons hnuc hmod (Or.inr fun _ _ _ _ _ ↦ by
      simp_rw [outcomeCondExpFn_apply]; exact EventuallyEq.rfl)
      (hp_meas θ) (hp_bdd θ) (fun m _ k _ _ ↦ measurable_outcomeCondExpFn sys P γ ψStar m k)
      (fun m _ k _ _ ↦ by simp_rw [outcomeCondExpFn_apply]; exact integrable_condExp)
      hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int
  rw [hzero]; exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin p)) θStar

/-- Estimating the propensity parameter `θ` via `pooledLogisticScore` does not inflate the
asymptotic variance of `\hat{\psi}` solving `estFnGStar`. -/
theorem theorem_thetahat_asymptotic_normal [StandardBorelSpace Ω] {qDim : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (x : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin qDim))
    {ψStar : EuclideanSpace ℝ (Fin p)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    (Dψψ : Matrix (Fin p) (Fin p) ℝ) (Dθθ : Matrix (Fin qDim) (Fin qDim) ℝ)
    (hDψψ : IsUnit Dψψ.det) (hDθθ : IsUnit Dθθ.det)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P (logisticPropensity x θStar))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖q m k u‖ ≤ C)
    (hx_meas : ∀ m ≤ K, Measurable (x m))
    (hx_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ u, ‖x m u‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p ⊕ Fin qDim) →
      EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {θ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin qDim)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {W : ΩG → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    (hr : Tendsto r l atTop) (hΨ0 : Ψ (stackVec ψStar θStar) = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψψ 0 0 Dθθ))
      (stackVec ψStar θStar))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (θ_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω)) - Ψ (stackVec (ψ_hat i ω) (θ_hat i ω))) -
          (Ψ_est i ω (stackVec ψStar θStar) - Ψ (stackVec ψStar θStar))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω (stackVec ψStar θStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0 (estFnCovMatrix P (fun ω ↦ stackVec
      (estFnGStar sys P γ (logisticPropensity x θStar) q ψStar ω)
      (pooledLogisticScore sys x θStar ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar (Matrix.fromBlocks Dψψ 0 0 Dθθ)
      (estFnCovMatrix P (fun ω ↦ stackVec
        (estFnGStar sys P γ (logisticPropensity x θStar) q ψStar ω)
        (pooledLogisticScore sys x θStar ω))))) PG) :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω)) (multivariateGaussian 0
      (sandwichVar Dψψ
        (estFnCovMatrix P (estFnGStar sys P γ (logisticPropensity x θStar) q ψStar)))) PG := by
  have hx_lp : ∀ m ≤ K,
      MemLp (fun ω ↦ x m (sys.histL m ω)) 2 (P.restrict (sys.overlineAZero m)) :=
    fun m hm ↦ MemLp.of_bound ((hx_meas m hm).comp (sys.measurable_histL m)).aestronglyMeasurable
      (hx_bdd m hm).choose (Eventually.of_forall fun ω ↦ (hx_bdd m hm).choose_spec _)
  exact joint_orthogonal_stackVec_asymptotic_normal hDψψ hDθθ
    (memLp_estFnGStar sys hpMod hγ_meas hq_meas hq_bdd hH_lp)
    (memLp_nuisanceScoreSpace sys hpMod
      (pooledLogisticScore_mem_nuisanceScoreSpace sys x θStar hx_meas hx_lp))
    (integral_estFnGStar_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd
      (fun k hk ↦ (hY0_lp k hk).integrable one_le_two) hYm_int
      (fun k hk ↦ (hH_lp k hk).integrable one_le_two))
    (integral_pooledLogisticScore_eq_zero sys x hpMod hx_meas hx_bdd)
    (crossSecondMomentMatrix_estFnGStar_pooledLogisticScore_eq_zero sys x hcons hnuc hmod hpMod
      hγ_meas hq_meas hq_bdd hx_meas hx_lp hY0_lp hYm_int hH_lp)
    hr hΨ0 hΨ_deriv hjoint_meas hjoint_cons hZ_approx heq hCLT hZ hW

end LogisticScore

end PooledLogisticNuisance

/-! ### 3. Projected Estimating Equations and Efficiency Ordering -/

section ProjectedEstimatingEquation

/-- Projection matrix `A = E[G \dot{l}^T] I_θ⁻¹`. -/
def projMatrixG {p qDim : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → EuclideanSpace ℝ (Fin p)) (lDot : Ω → EuclideanSpace ℝ (Fin qDim))
    (Iθ : Matrix (Fin qDim) (Fin qDim) ℝ) : Matrix (Fin p) (Fin qDim) ℝ :=
  crossSecondMomentMatrix P G lDot * Iθ⁻¹

lemma projMatrixG_def {p qDim : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (G : Ω → EuclideanSpace ℝ (Fin p)) (lDot : Ω → EuclideanSpace ℝ (Fin qDim))
    (Iθ : Matrix (Fin qDim) (Fin qDim) ℝ) :
    projMatrixG P G lDot Iθ = crossSecondMomentMatrix P G lDot * Iθ⁻¹ := rfl

/-- Residual estimating function `G_0 = G - A \dot{l}` orthogonalized against `\dot{l}`. -/
def estFnGZero {p qDim : ℕ} {Ω : Type*} (A : Matrix (Fin p) (Fin qDim) ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin p)) (lDot : Ω → EuclideanSpace ℝ (Fin qDim)) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  G ω - A.toEuclideanLin.toContinuousLinearMap (lDot ω)

lemma estFnGZero_def {p qDim : ℕ} {Ω : Type*} (A : Matrix (Fin p) (Fin qDim) ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin p)) (lDot : Ω → EuclideanSpace ℝ (Fin qDim)) (ω : Ω) :
    estFnGZero A G lDot ω = G ω - A.toEuclideanLin.toContinuousLinearMap (lDot ω) := rfl

lemma crossSecondMomentMatrix_estFnGZero_lDot_eq_zero {p qDim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {G : Ω → EuclideanSpace ℝ (Fin p)} {lDot : Ω → EuclideanSpace ℝ (Fin qDim)}
    (hG : MemLp G 2 P) (hlDot : MemLp lDot 2 P) (hIθ : IsUnit (secondMomentMatrix P lDot)) :
    crossSecondMomentMatrix P
      (estFnGZero (projMatrixG P G lDot (secondMomentMatrix P lDot)) G lDot) lDot = 0 := by
  ext i j
  simp only [crossSecondMomentMatrix_apply, estFnGZero_def, PiLp.sub_apply, sub_mul,
    Matrix.zero_apply]
  let A := projMatrixG P G lDot (secondMomentMatrix P lDot)
  have h1 := (memLp_coord hG i).integrable_mul (memLp_coord hlDot j)
  have h2 := (memLp_coord (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hlDot)
    i).integrable_mul (memLp_coord hlDot j)
  change ∫ ω, ((fun ω' ↦ G ω' i) * fun ω' ↦ lDot ω' j) ω -
    ((fun ω' ↦ (A.toEuclideanLin.toContinuousLinearMap ∘ lDot) ω' i) *
      fun ω' ↦ lDot ω' j) ω ∂P = 0
  rw [integral_sub h1 h2, sub_eq_zero]
  have hlin := congrFun (congrFun (crossSecondMomentMatrix_toEuclideanLin_left
    A lDot lDot hlDot hlDot) i) j
  change ∫ ω, A.toEuclideanLin (lDot ω) i * lDot ω j ∂P =
    (A * crossSecondMomentMatrix P lDot lDot) i j at hlin
  change ∫ ω, G ω i * lDot ω j ∂P = ∫ ω, A.toEuclideanLin (lDot ω) i * lDot ω j ∂P
  rw [hlin, ← secondMomentMatrix_def]; dsimp only [A, projMatrixG]
  rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hIθ),
    Matrix.mul_one]; rfl

/-- Replacing `(g, s)` by `(g - A s, s)` preserves joint zero solutions identically
(`Webapp_opt_arxiv.tex` L131–132). -/
lemma stackVec_estFnGZero_eq_zero_iff {p qDim : ℕ} (A : Matrix (Fin p) (Fin qDim) ℝ)
    (g : EuclideanSpace ℝ (Fin p)) (s : EuclideanSpace ℝ (Fin qDim)) :
    stackVec (g - A.toEuclideanLin s) s = 0 ↔ stackVec g s = 0 := by
  have hs_eq : ∀ v, stackVec v s = 0 → s = 0 := fun _ h ↦ PiLp.ext fun k ↦ by
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) ↦ x (Sum.inr k)) h
  constructor <;> intro h <;> have hs := hs_eq _ h <;> apply PiLp.ext <;> rintro (i | j)
  · simpa [hs] using congrArg (fun x : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) ↦ x (Sum.inl i)) h
  · simp [hs]
  · simpa [hs] using congrArg (fun x : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) ↦ x (Sum.inl i)) h
  · simp [hs]

/-- Empirical average equivalence `P_n(G - A \dot{l}, \dot{l}) = 0 ↔ P_n(G, \dot{l}) = 0`
(`Webapp_opt_arxiv.tex` L130–132). -/
lemma stackVec_finsetSum_estFnGZero_eq_zero_iff {ι : Type*} {p qDim : ℕ} (s : Finset ι) (c : ℝ)
    (A : Matrix (Fin p) (Fin qDim) ℝ) (g : ι → EuclideanSpace ℝ (Fin p))
    (lDot : ι → EuclideanSpace ℝ (Fin qDim)) :
    stackVec (c • ∑ k ∈ s, (g k - A.toEuclideanLin.toContinuousLinearMap (lDot k)))
      (c • ∑ k ∈ s, lDot k) = 0 ↔
      stackVec (c • ∑ k ∈ s, g k) (c • ∑ k ∈ s, lDot k) = 0 := by
  rw [Finset.sum_sub_distrib, smul_sub, ← map_sum A.toEuclideanLin.toContinuousLinearMap,
    ← map_smul A.toEuclideanLin.toContinuousLinearMap]
  exact stackVec_estFnGZero_eq_zero_iff A _ _

/-- In pooled logistic regression, `D_{θθ} = -E[\dot{l}\dot{l}^T] = -I_{θ_*}`, so the
nuisance sandwich simplifies to `I_{θ_*}^{-1}` (`Webapp_opt_arxiv.tex` L152–154). -/
lemma sandwichVar_neg_secondMomentMatrix {qDim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {lDot : Ω → EuclideanSpace ℝ (Fin qDim)}
    (hlDot_lp : MemLp lDot 2 P) (hlDot0_mean : ∫ ω, lDot ω ∂P = 0)
    (hIθ : IsUnit (secondMomentMatrix P lDot)) :
    sandwichVar (-secondMomentMatrix P lDot) (estFnCovMatrix P lDot) =
      (secondMomentMatrix P lDot)⁻¹ := by
  have hdet : IsUnit (secondMomentMatrix P lDot).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hIθ
  have hsym : (secondMomentMatrix P lDot).transpose = secondMomentMatrix P lDot := by
    ext i j; simp [secondMomentMatrix_apply, mul_comm]
  have hinv_neg : (-secondMomentMatrix P lDot)⁻¹ = -(secondMomentMatrix P lDot)⁻¹ := by
    simpa [Units.smul_def] using
      Matrix.inv_smul' (A := secondMomentMatrix P lDot) (-1 : ℝˣ) hdet
  rw [estFnCovMatrix_eq_secondMomentMatrix hlDot_lp hlDot0_mean, sandwichVar_def, hinv_neg,
    Matrix.transpose_neg, Matrix.neg_mul, neg_mul_neg,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul, Matrix.transpose_nonsing_inv, hsym]

private lemma memLp_estFnGZero {p qDim : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A : Matrix (Fin p) (Fin qDim) ℝ) {G : Ω → EuclideanSpace ℝ (Fin p)}
    {lDot : Ω → EuclideanSpace ℝ (Fin qDim)} (hG : MemLp G 2 P) (hlDot : MemLp lDot 2 P) :
    MemLp (estFnGZero A G lDot) 2 P :=
  hG.sub (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' hlDot)

private lemma integral_estFnGZero_eq_zero {p qDim : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (A : Matrix (Fin p) (Fin qDim) ℝ)
    {G : Ω → EuclideanSpace ℝ (Fin p)} {lDot : Ω → EuclideanSpace ℝ (Fin qDim)}
    (hG : MemLp G 2 P) (hlDot : MemLp lDot 2 P)
    (hG0 : ∫ ω, G ω ∂P = 0) (hlDot0 : ∫ ω, lDot ω ∂P = 0) :
    ∫ ω, estFnGZero A G lDot ω ∂P = 0 := by
  let T := A.toEuclideanLin.toContinuousLinearMap
  have hlin : ∫ ω, T (lDot ω) ∂P = 0 := by
    rw [T.integral_comp_comm (hlDot.integrable one_le_two), hlDot0, map_zero]
  change ∫ ω, (G ω - T (lDot ω)) ∂P = 0
  rw [integral_sub (hG.integrable one_le_two) (T.integrable_comp (hlDot.integrable one_le_two)),
    hG0, hlin, sub_zero]

section Theorem3or1e

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

lemma estFnGZero_sub_estFnGStar_mem_nuisanceScoreSpace {qDim : ℕ} {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} (A : Matrix (Fin p) (Fin qDim) ℝ)
    {G GStar : Ω → EuclideanSpace ℝ (Fin p)} {lDot : Ω → EuclideanSpace ℝ (Fin qDim)}
    (hG : (fun ω ↦ G ω - GStar ω) ∈ nuisanceScoreSpace sys P pMod)
    (hlDot : lDot ∈ nuisanceScoreSpace sys P pMod) :
    (fun ω ↦ estFnGZero A G lDot ω - GStar ω) ∈ nuisanceScoreSpace sys P pMod := by
  have hsub : (fun ω ↦ estFnGZero A G lDot ω - GStar ω) =
      (fun ω ↦ G ω - GStar ω) - (fun ω ↦ A.toEuclideanLin.toContinuousLinearMap (lDot ω)) :=
    funext fun ω ↦ by simp only [estFnGZero_def, Pi.sub_apply]; abel
  rw [hsub]
  exact sub_mem_nuisanceScoreSpace sys hG
    (continuousLinearMap_comp_mem_nuisanceScoreSpace sys
      A.toEuclideanLin.toContinuousLinearMap hlDot)

/-- Covariance and sandwich efficiency of projected estimating equations: `G_0 = G - A \dot{l}`
improves on `G` while `G^*` remains at least as efficient as `G_0`. -/
theorem theorem_3or1e_sandwich_posSemidef [StandardBorelSpace Ω] {qDim : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)} (Dψψ : Matrix (Fin p) (Fin p) ℝ)
    {G : Ω → EuclideanSpace ℝ (Fin p)} {lDot : Ω → EuclideanSpace ℝ (Fin qDim)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖q m k u‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    (hG_lp : MemLp G 2 P) (hG0_mean : ∫ ω, G ω ∂P = 0)
    (hlDot_lp : MemLp lDot 2 P) (hlDot0_mean : ∫ ω, lDot ω ∂P = 0)
    (hIθ : IsUnit (secondMomentMatrix P lDot))
    (hG_nuis : (fun ω ↦ G ω - estFnGStar sys P γ pMod q ψStar ω) ∈ nuisanceScoreSpace sys P pMod)
    (hlDot_nuis : lDot ∈ nuisanceScoreSpace sys P pMod) :
    let A := projMatrixG P G lDot (secondMomentMatrix P lDot)
    let G₀ := estFnGZero A G lDot
    crossSecondMomentMatrix P G₀ lDot = 0 ∧
    (estFnCovMatrix P G - estFnCovMatrix P G₀).PosSemidef ∧
    (estFnCovMatrix P G₀ - estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar)).PosSemidef ∧
    (sandwichVar Dψψ (estFnCovMatrix P G₀) -
      sandwichVar Dψψ (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef := by
  intro A G₀
  have hY0_int := fun k hk ↦ (hY0_lp k hk).integrable one_le_two
  have hH_int := fun k hk ↦ (hH_lp k hk).integrable one_le_two
  have hStar0 := integral_estFnGStar_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas hq_bdd
    hY0_int hYm_int hH_int
  have hStar_lp := memLp_estFnGStar sys hpMod hγ_meas hq_meas hq_bdd hH_lp
  have hG₀_lp := memLp_estFnGZero A hG_lp hlDot_lp
  have hG₀0 := integral_estFnGZero_eq_zero A hG_lp hlDot_lp hG0_mean hlDot0_mean
  have horth0 : crossSecondMomentMatrix P G₀ lDot = 0 :=
    crossSecondMomentMatrix_estFnGZero_lDot_eq_zero hG_lp hlDot_lp hIθ
  have horth_G_G₀ : ∀ i j : Fin p, ∫ ω, G₀ ω i * (G ω j - G₀ ω j) ∂P = 0 := fun i j ↦ by
    have hdiff : ∀ ω, G ω j - G₀ ω j = A.toEuclideanLin (lDot ω) j := fun ω ↦ by
      simp only [G₀, estFnGZero, PiLp.sub_apply, sub_sub_cancel]; rfl
    simp_rw [hdiff]
    have hlin := congrFun (congrFun (crossSecondMomentMatrix_toEuclideanLin_left
      A lDot G₀ hlDot_lp hG₀_lp) j) i
    simp only [crossSecondMomentMatrix_apply] at hlin
    have hcomm : ∫ ω, G₀ ω i * A.toEuclideanLin (lDot ω) j ∂P =
        ∫ ω, A.toEuclideanLin (lDot ω) j * G₀ ω i ∂P :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ mul_comm _ _)
    rw [hcomm, hlin, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk0 : crossSecondMomentMatrix P lDot G₀ k i = 0 := by
      have := congrFun (congrFun horth0 i) k
      simp only [crossSecondMomentMatrix_apply, Matrix.zero_apply] at this ⊢
      rw [← this]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ mul_comm _ _)
    rw [hk0, mul_zero]
  have hG₀_nuis := estFnGZero_sub_estFnGStar_mem_nuisanceScoreSpace sys A hG_nuis hlDot_nuis
  have hdiff1 : (estFnCovMatrix P G - estFnCovMatrix P G₀).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hG_lp hG0_mean,
      estFnCovMatrix_eq_secondMomentMatrix hG₀_lp hG₀0,
      secondMomentMatrix_sub_eq_of_orthogonal hG_lp hG₀_lp horth_G_G₀]
    exact posSemidef_secondMomentMatrix (hG_lp.sub hG₀_lp)
  have hdiff2 : (estFnCovMatrix P G₀ -
      estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar)).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hG₀_lp hG₀0,
      estFnCovMatrix_eq_secondMomentMatrix hStar_lp hStar0,
      secondMomentMatrix_sub_eq_of_orthogonal hG₀_lp hStar_lp fun i j ↦
        integral_estFnGStar_mul_nuisance_eq_zero sys hcons hnuc hmod hpMod hγ_meas hq_meas
          hq_bdd hY0_lp hYm_int hH_lp hG₀_nuis i j]
    exact posSemidef_secondMomentMatrix (hG₀_lp.sub hStar_lp)
  exact ⟨horth0, hdiff1, hdiff2, sandwichVar_sub_posSemidef Dψψ hdiff2⟩

/-- Asymptotic normality and efficiency ordering for joint Z-estimation with `(G_0, \dot{l})`
under an upper-triangular Jacobian `(D_ψψ, D_ψθ; 0, D_θθ)`: yields Eq. `(\ref{esttheta1})`
marginal variance `sandwichVar D_ψψ (Cov G_0) + D_ψψ⁻¹ (D_ψθ sandwichVar D_θθ (Cov \dot{l})
D_ψθᵀ) D_ψψ⁻¹ᵀ`, positive semidefiniteness of the nuisance-derivative term, and Loewner dominance
over `sandwichVar D_ψψ (Cov G^*)` (`Webapp_opt_arxiv.tex` L140–159). -/
theorem theorem_3or1e_asymptotic_normal [StandardBorelSpace Ω] {qDim : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    (Dψψ : Matrix (Fin p) (Fin p) ℝ) (Dψθ : Matrix (Fin p) (Fin qDim) ℝ)
    (Dθθ : Matrix (Fin qDim) (Fin qDim) ℝ)
    (hDψψ : IsUnit Dψψ.det) (hDθθ : IsUnit Dθθ.det)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖q m k u‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {G : Ω → EuclideanSpace ℝ (Fin p)} {lDot : Ω → EuclideanSpace ℝ (Fin qDim)}
    (hG_lp : MemLp G 2 P) (hG0_mean : ∫ ω, G ω ∂P = 0)
    (hlDot_lp : MemLp lDot 2 P) (hlDot0_mean : ∫ ω, lDot ω ∂P = 0)
    (hIθ : IsUnit (secondMomentMatrix P lDot))
    (hG_nuis : (fun ω ↦ G ω - estFnGStar sys P γ pMod q ψStar ω) ∈ nuisanceScoreSpace sys P pMod)
    (hlDot_nuis : lDot ∈ nuisanceScoreSpace sys P pMod)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p ⊕ Fin qDim) →
      EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {θ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin qDim)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {W : ΩG → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    (hr : Tendsto r l atTop) (hΨ0 : Ψ (stackVec ψStar θStar) = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ))
      (stackVec ψStar θStar))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (θ_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω)) - Ψ (stackVec (ψ_hat i ω) (θ_hat i ω))) -
          (Ψ_est i ω (stackVec ψStar θStar) - Ψ (stackVec ψStar θStar))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω (stackVec ψStar θStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0 (estFnCovMatrix P (fun ω ↦ stackVec
      (estFnGZero (projMatrixG P G lDot (secondMomentMatrix P lDot)) G lDot ω)
      (lDot ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ)
      (estFnCovMatrix P (fun ω ↦ stackVec
        (estFnGZero (projMatrixG P G lDot (secondMomentMatrix P lDot)) G lDot ω)
        (lDot ω))))) PG) :
    let G₀ := estFnGZero (projMatrixG P G lDot (secondMomentMatrix P lDot)) G lDot
    let V_nuis := Dψψ⁻¹ * (Dψθ * sandwichVar Dθθ (estFnCovMatrix P lDot) * Dψθ.transpose) *
      Dψψ⁻¹.transpose
    let V_joint := sandwichVar Dψψ (estFnCovMatrix P G₀) + V_nuis
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω))
      (multivariateGaussian 0 V_joint) PG ∧
    V_nuis.PosSemidef ∧
    (sandwichVar Dψψ (estFnCovMatrix P G₀) -
      sandwichVar Dψψ (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef ∧
    (V_joint -
      sandwichVar Dψψ (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef := by
  intro G₀ V_nuis V_joint
  have h3 := theorem_3or1e_sandwich_posSemidef sys Dψψ hcons hnuc hmod hpMod hγ_meas hq_meas
    hq_bdd hY0_lp hYm_int hH_lp hG_lp hG0_mean hlDot_lp hlDot0_mean hIθ hG_nuis hlDot_nuis
  let A := projMatrixG P G lDot (secondMomentMatrix P lDot)
  have hG₀_lp := memLp_estFnGZero A hG_lp hlDot_lp
  have hG₀0 := integral_estFnGZero_eq_zero A hG_lp hlDot_lp hG0_mean hlDot0_mean
  have h := joint_upperTri_orthogonal_stackVec_asymptotic_normal Dψθ hDψψ hDθθ hG₀_lp hlDot_lp
    hG₀0 hlDot0_mean h3.1 hr hΨ0 hΨ_deriv hjoint_meas hjoint_cons hZ_approx heq hCLT hZ hW
  have hlDot_psd : (estFnCovMatrix P lDot).PosSemidef := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hlDot_lp hlDot0_mean]
    exact posSemidef_secondMomentMatrix hlDot_lp
  have hVnuis_psd : V_nuis.PosSemidef := by
    rw [show V_nuis = (Dψψ⁻¹ * Dψθ * Dθθ⁻¹) * estFnCovMatrix P lDot *
        (Dψψ⁻¹ * Dψθ * Dθθ⁻¹)ᴴ from by
      simp only [V_nuis, sandwichVar_def, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_mul, Matrix.mul_assoc]]
    exact hlDot_psd.mul_mul_conjTranspose_same _
  have hJoint_dom : (V_joint -
      sandwichVar Dψψ (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef := by
    dsimp only [V_joint]; rw [add_sub_right_comm]; exact h3.2.2.2.add hVnuis_psd
  exact ⟨h.1, h.2, hVnuis_psd, h3.2.2.2, hJoint_dom⟩

private lemma secondMomentMatrix_toEuclideanCLM {I₁ : Type*} [Fintype I₁] [DecidableEq I₁]
    {P : Measure Ω} (B : Matrix I₁ I₁ ℝ) (X : Ω → EuclideanSpace ℝ I₁) (hX : MemLp X 2 P) :
    secondMomentMatrix P (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) B (X ω)) =
      B * secondMomentMatrix P X * B.transpose := by
  let Y : Ω → EuclideanSpace ℝ I₁ := fun ω ↦ B.toEuclideanLin (X ω)
  have hY : MemLp Y 2 P := B.toEuclideanLin.toContinuousLinearMap.comp_memLp' hX
  have hleft : crossSecondMomentMatrix P Y X = B * secondMomentMatrix P X :=
    crossSecondMomentMatrix_toEuclideanLin_left B X X hX hX
  have hright : crossSecondMomentMatrix P X Y = secondMomentMatrix P X * B.transpose := by
    have htr : crossSecondMomentMatrix P X Y = (crossSecondMomentMatrix P Y X).transpose := by
      ext i j; simp [crossSecondMomentMatrix_apply, mul_comm]
    have hsym : (secondMomentMatrix P X).transpose = secondMomentMatrix P X := by
      ext i j; simp [secondMomentMatrix_apply, mul_comm]
    rw [htr, hleft, Matrix.transpose_mul, hsym]
  have hmain := crossSecondMomentMatrix_toEuclideanLin_left B X Y hX hY
  change crossSecondMomentMatrix P Y Y = _; rw [hmain, hright, Matrix.mul_assoc]

private lemma tendsto_measureReal_clm_norm {ι E : Type*} {Ωn : ι → Type*}
    [∀ i, MeasurableSpace (Ωn i)] {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsFiniteMeasure (Pn i)]
    {l : Filter ι} [NormedAddCommGroup E] [NormedSpace ℝ E] (L : E →L[ℝ] E)
    {f : (i : ι) → Ωn i → E}
    (hf : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖f i ω‖}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖L (f i ω)‖}) l (𝓝 0) := by
  intro ε hε
  by_cases hL0 : ‖L‖ = 0
  · have hLz : L = 0 := norm_eq_zero.mp hL0
    have h0 : ∀ i, {ω | ε ≤ ‖L (f i ω)‖} = ∅ := fun i ↦ Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      change ε ≤ ‖L (f i ω)‖ at hω; rw [hLz, zero_apply, norm_zero] at hω; linarith
    simp only [h0, measureReal_empty]; exact tendsto_const_nhds
  · have hL_pos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL0)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
      (hf (ε / ‖L‖) (div_pos hε hL_pos))
    exact (div_le_iff₀' hL_pos).mpr (hω.trans (L.le_opNorm _))

private lemma tendsto_measureReal_clm_equicont {ι E : Type*} {Ωn : ι → Type*}
    [∀ i, MeasurableSpace (Ωn i)] {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsFiniteMeasure (Pn i)]
    {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (L : E →L[ℝ] E) {g : (i : ι) → Ωn i → E} {d : (i : ι) → Ωn i → ℝ}
    (hd : ∀ i ω, 0 ≤ d i ω)
    (hg : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + d i ω) ≤ ‖g i ω‖}) l
      (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + d i ω) ≤ ‖L (g i ω)‖}) l
      (𝓝 0) := by
  intro ε hε
  by_cases hL0 : ‖L‖ = 0
  · have hLz : L = 0 := norm_eq_zero.mp hL0
    have hemt : ∀ i, {ω | ε * ((r i)⁻¹ + d i ω) ≤ ‖L (g i ω)‖} ⊆ {ω | (r i)⁻¹ ≤ 0} :=
      fun i ω hω ↦ by
        change ε * ((r i)⁻¹ + d i ω) ≤ ‖L (g i ω)‖ at hω; change (r i)⁻¹ ≤ 0
        rw [hLz, zero_apply, norm_zero] at hω
        have hsum : (r i)⁻¹ + d i ω ≤ 0 := nonpos_of_mul_nonpos_right hω hε
        linarith [hd i ω]
    have hr_neg : Tendsto (fun i ↦ (Pn i).real {ω | (r i)⁻¹ ≤ 0}) l (𝓝 0) := by
      refine tendsto_nhds_of_eventually_eq
        ((hr.eventually (eventually_gt_atTop 0)).mono fun i hi ↦ ?_)
      have h0 : {ω : Ωn i | (r i)⁻¹ ≤ 0} = ∅ :=
        Set.eq_empty_of_forall_notMem fun _ h ↦ not_lt_of_ge h (inv_pos.mpr hi)
      rw [h0, measureReal_empty]
    exact squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono (hemt i)) hr_neg
  · have hL_pos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL0)
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun i ↦ measureReal_mono fun ω hω ↦ ?_)
      (hg (ε / ‖L‖) (div_pos hε hL_pos))
    change ε * ((r i)⁻¹ + d i ω) ≤ ‖L (g i ω)‖ at hω
    change ε / ‖L‖ * ((r i)⁻¹ + d i ω) ≤ ‖g i ω‖
    rw [div_mul_eq_mul_div, div_le_iff₀' hL_pos]
    exact hω.trans (L.le_opNorm _)

/-- End-to-end asymptotic normality and efficiency ordering starting directly from the
untransformed joint Z-estimating equations `(G, \dot{l})` (`Webapp_opt_arxiv.tex` L130–159):
applying the invertible block elimination `L = fromBlocks 1 (-A) 0 1` leaves `(ψ_hat, θ_hat)`
and the marginal variance unchanged while transforming the population Jacobian block `D_ψθ` to
`D_ψθ - A D_θθ` and diagonalizing the covariance into `diag(Cov G_0, Cov \dot{l})`. -/
theorem theorem_3or1e_joint_estFnG_asymptotic_normal [StandardBorelSpace Ω] {qDim : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    (Dψψ : Matrix (Fin p) (Fin p) ℝ) (Dψθ : Matrix (Fin p) (Fin qDim) ℝ)
    (Dθθ : Matrix (Fin qDim) (Fin qDim) ℝ)
    (hDψψ : IsUnit Dψψ.det) (hDθθ : IsUnit Dθθ.det)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖q m k u‖ ≤ C)
    (hY0_lp : ∀ k ≤ K + 1, MemLp (sys.Y0 k) 2 P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    {G : Ω → EuclideanSpace ℝ (Fin p)} {lDot : Ω → EuclideanSpace ℝ (Fin qDim)}
    (hG_lp : MemLp G 2 P) (hG0_mean : ∫ ω, G ω ∂P = 0)
    (hlDot_lp : MemLp lDot 2 P) (hlDot0_mean : ∫ ω, lDot ω ∂P = 0)
    (hIθ : IsUnit (secondMomentMatrix P lDot))
    (hG_nuis : (fun ω ↦ G ω - estFnGStar sys P γ pMod q ψStar ω) ∈ nuisanceScoreSpace sys P pMod)
    (hlDot_nuis : lDot ∈ nuisanceScoreSpace sys P pMod)
    {ι Ω' ΩG : Type*} {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)]
    {Pn : (i : ι) → Measure (Ωn i)} [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG}
    [IsProbabilityMeasure PG] {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p ⊕ Fin qDim) →
      EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {θ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin qDim)}
    {Z : Ω' → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    {W : ΩG → EuclideanSpace ℝ (Fin p ⊕ Fin qDim)}
    (hr : Tendsto r l atTop) (hΨ0 : Ψ (stackVec ψStar θStar) = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ))
      (stackVec ψStar θStar))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (θ_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω)) - Ψ (stackVec (ψ_hat i ω) (θ_hat i ω))) -
          (Ψ_est i ω (stackVec ψStar θStar) - Ψ (stackVec ψStar θStar))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω (stackVec ψStar θStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar (Matrix.fromBlocks Dψψ Dψθ 0 Dθθ)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω))))) PG) :
    let A := projMatrixG P G lDot (secondMomentMatrix P lDot)
    let G₀ := estFnGZero A G lDot
    let Dψθ₀ := Dψθ - A * Dθθ
    let V_nuis := Dψψ⁻¹ * (Dψθ₀ * sandwichVar Dθθ (estFnCovMatrix P lDot) * Dψθ₀.transpose) *
      Dψψ⁻¹.transpose
    let V_joint := sandwichVar Dψψ (estFnCovMatrix P G₀) + V_nuis
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM (Fin p) (Fin qDim) (W ω))
      (multivariateGaussian 0 V_joint) PG ∧
    V_nuis.PosSemidef ∧
    (sandwichVar Dψψ (estFnCovMatrix P G₀) -
      sandwichVar Dψψ (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef ∧
    (V_joint -
      sandwichVar Dψψ (estFnCovMatrix P (estFnGStar sys P γ pMod q ψStar))).PosSemidef := by
  intro A G₀ Dψθ₀ V_nuis V_joint
  let Lmat : Matrix (Fin p ⊕ Fin qDim) (Fin p ⊕ Fin qDim) ℝ := Matrix.fromBlocks 1 (-A) 0 1
  let Rmat : Matrix (Fin p ⊕ Fin qDim) (Fin p ⊕ Fin qDim) ℝ := Matrix.fromBlocks 1 A 0 1
  let L : EuclideanSpace ℝ (Fin p ⊕ Fin qDim) →L[ℝ] EuclideanSpace ℝ (Fin p ⊕ Fin qDim) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat
  have hLR : Lmat * Rmat = 1 := by
    rw [Matrix.fromBlocks_multiply]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hRL : Rmat * Lmat = 1 := by
    rw [Matrix.fromBlocks_multiply]; ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  let D_raw : Matrix (Fin p ⊕ Fin qDim) (Fin p ⊕ Fin qDim) ℝ := Matrix.fromBlocks Dψψ Dψθ 0 Dθθ
  let D₀ : Matrix (Fin p ⊕ Fin qDim) (Fin p ⊕ Fin qDim) ℝ := Matrix.fromBlocks Dψψ Dψθ₀ 0 Dθθ
  have hLD : Lmat * D_raw = D₀ := by
    rw [Matrix.fromBlocks_multiply]; ext (i | i) (j | j) <;> simp [D₀, Dψθ₀, sub_eq_add_neg]
  have hL_comp : L.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) D_raw) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) D₀ := by
    rw [← ContinuousLinearMap.mul_def, ← map_mul, hLD]
  have hL_stack : ∀ ω, L (stackVec (G ω) (lDot ω)) = stackVec (G₀ ω) (lDot ω) := fun ω ↦ by
    apply PiLp.ext; intro idx
    change (L (stackVec (G ω) (lDot ω))).ofLp idx = stackVec (G₀ ω) (lDot ω) idx
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.fromBlocks_mulVec,
      show (stackVec (G ω) (lDot ω)).ofLp ∘ Sum.inl = (G ω).ofLp from rfl,
      show (stackVec (G ω) (lDot ω)).ofLp ∘ Sum.inr = (lDot ω).ofLp from rfl]
    rcases idx with i | j
    · simp only [Sum.elim_inl, Pi.add_apply, Matrix.one_mulVec, Matrix.neg_mulVec, Pi.neg_apply,
        stackVec_apply_inl, G₀, estFnGZero_def, sub_eq_add_neg]; rfl
    · simp only [Sum.elim_inr, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, stackVec_apply_inr]
  have hG₀_lp := memLp_estFnGZero A hG_lp hlDot_lp
  have hG₀0 := integral_estFnGZero_eq_zero A hG_lp hlDot_lp hG0_mean hlDot0_mean
  have hjoint_raw := memLp_stackVec hG_lp hlDot_lp
  have hCov_eq : Lmat * estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω)) * Lmat.transpose =
      estFnCovMatrix P (fun ω ↦ stackVec (G₀ ω) (lDot ω)) := by
    rw [estFnCovMatrix_eq_secondMomentMatrix hjoint_raw
        (integral_stackVec_eq_zero hG_lp hlDot_lp hG0_mean hlDot0_mean),
      estFnCovMatrix_eq_secondMomentMatrix (memLp_stackVec hG₀_lp hlDot_lp)
        (integral_stackVec_eq_zero hG₀_lp hlDot_lp hG₀0 hlDot0_mean),
      ← secondMomentMatrix_toEuclideanCLM Lmat _ hjoint_raw]
    simp_rw [show (fun ω ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) Lmat (stackVec (G ω) (lDot ω))) =
      fun ω ↦ stackVec (G₀ ω) (lDot ω) from funext hL_stack]; rfl
  have hZ' : HasLaw (fun ω ↦ L (Z ω)) (multivariateGaussian 0
      (estFnCovMatrix P (fun ω ↦ stackVec (G₀ ω) (lDot ω)))) P' := by
    have hS_psd : (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω))).PosSemidef := by
      rw [estFnCovMatrix_eq_secondMomentMatrix hjoint_raw
        (integral_stackVec_eq_zero hG_lp hlDot_lp hG0_mean hlDot0_mean)]
      exact posSemidef_secondMomentMatrix hjoint_raw
    refine ⟨L.continuous.aemeasurable.comp_aemeasurable hZ.1, ?_⟩
    have hLfn : (fun x ↦ Lmat.toEuclideanLin x + 0) = ⇑L := funext fun x ↦ add_zero _
    change Measure.map (⇑L ∘ Z) P' = _
    rw [(L.continuous.aemeasurable.map_map_of_aemeasurable hZ.1).symm, hZ.2, ← hLfn,
      TauCeti.Probability.map_affine_multivariateGaussian 0 hS_psd Lmat 0, map_zero, zero_add,
      hCov_eq]
  have hDraw_det : IsUnit D_raw.det := by rw [Matrix.det_fromBlocks_zero₂₁]; exact hDψψ.mul hDθθ
  have hD₀_inv : D₀⁻¹ = D_raw⁻¹ * Rmat := Matrix.inv_eq_right_inv <| by
    calc D₀ * (D_raw⁻¹ * Rmat) = Lmat * (D_raw * D_raw⁻¹) * Rmat := by
          rw [← hLD]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.mul_nonsing_inv _ hDraw_det, Matrix.mul_one, hLR]
  have hSand_eq : sandwichVar D₀ (estFnCovMatrix P (fun ω ↦ stackVec (G₀ ω) (lDot ω))) =
      sandwichVar D_raw (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω))) := by
    rw [sandwichVar_def, ← hCov_eq, hD₀_inv, Matrix.transpose_mul, sandwichVar_def]
    calc (D_raw⁻¹ * Rmat) * (Lmat * estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω)) *
          Lmat.transpose) * (Rmat.transpose * D_raw⁻¹.transpose)
        = D_raw⁻¹ * ((Rmat * Lmat) * estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω)) *
            (Rmat * Lmat).transpose) * D_raw⁻¹.transpose := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = D_raw⁻¹ * estFnCovMatrix P (fun ω ↦ stackVec (G ω) (lDot ω)) * D_raw⁻¹.transpose := by
          rw [hRL, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  have hΨ0' : L (Ψ (stackVec ψStar θStar)) = 0 := by simp [hΨ0]
  have hΨ' : HasFDerivAt (fun x ↦ L (Ψ x)) (Matrix.toEuclideanCLM (𝕜 := ℝ) D₀)
      (stackVec ψStar θStar) := by
    rw [← hL_comp]; exact L.hasFDerivAt.comp (stackVec ψStar θStar) hΨ_deriv
  have hZ_approx' : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • L (Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω)))‖}) l (𝓝 0) := by
    simpa only [map_smul] using tendsto_measureReal_clm_norm L hZ_approx
  have heq' : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (θ_hat i ω) - stackVec ψStar θStar‖) ≤
        ‖(L (Ψ_est i ω (stackVec (ψ_hat i ω) (θ_hat i ω))) -
            L (Ψ (stackVec (ψ_hat i ω) (θ_hat i ω)))) -
          (L (Ψ_est i ω (stackVec ψStar θStar)) - L (Ψ (stackVec ψStar θStar)))‖}) l (𝓝 0) := by
    simpa only [map_sub] using tendsto_measureReal_clm_equicont hr L (fun _ _ ↦ norm_nonneg _) heq
  have hCLT' : TendstoInDistribution (fun i ω ↦ r i • L (Ψ_est i ω (stackVec ψStar θStar)))
      l (fun ω ↦ L (Z ω)) Pn P' := by
    simpa only [Function.comp_def, map_smul] using hCLT.continuous_comp L.continuous
  have hW' : HasLaw W (multivariateGaussian 0
      (sandwichVar D₀ (estFnCovMatrix P (fun ω ↦ stackVec (G₀ ω) (lDot ω))))) PG := by
    rw [hSand_eq]; exact hW
  exact theorem_3or1e_asymptotic_normal sys Dψψ Dψθ₀ Dθθ hDψψ hDθθ hcons hnuc hmod hpMod
    hγ_meas hq_meas hq_bdd hY0_lp hYm_int hH_lp hG_lp hG0_mean hlDot_lp hlDot0_mean hIθ
    hG_nuis hlDot_nuis (Ψ := fun x ↦ L (Ψ x)) (Ψ_est := fun i ω z ↦ L (Ψ_est i ω z))
    hr hΨ0' hΨ' hjoint_meas hjoint_cons hZ_approx' heq' hCLT' hZ' hW'

end Theorem3or1e

end ProjectedEstimatingEquation

end Papers.arxiv_2106_12677

end
