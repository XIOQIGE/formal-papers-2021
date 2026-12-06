module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya Ramchandran, Rajarshi Mukherjee, "On
   Ensembling vs Merging: Least Squares and Random Forests under Covariate Shift",
   arXiv:2106.02589, https://arxiv.org/abs/2106.02589. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02589.LeastSquaresFixedWLLN
public import Mathlib.Probability.ProductMeasure

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Fixed-Dimension OLS Analysis: Lemma 1, Lemma 4, and Lemma 5 (`arXiv:2106.02589`)

Formalization of Lemma 1 (IVW optimality), Lemma 4 (fixed-dimension asymptotic variance ratios),
and Lemma 5 (two-cluster closed forms) from Section 2.2 and Appendices A.1 and A.4 of
`arXiv:2106.02589`:

1. **Lemma 1 (`main.tex:203--211`)**: exact quadratic excess identity
   `∑ t, w t ^ 2 * σSq t - (∑ t, (σSq t)⁻¹)⁻¹ = ∑ t, σSq t * (w t - wOpt t) ^ 2`
   and unique optimality of `ivwWeight` for `olsEnsemblePrediction`.
2. **Lemma 4 (`main.tex:600--620`)**: convergence in probability of `ensembleAvgCondVar / lemma4D1`
   and `mergedAvgCondVar / lemma4D2` to `1`, together with
   `lemma4_conditional_xStar_counterexample` showing failure without averaging over `x_*`.
3. **Lemma 5 (`main.tex:672--688`)**: closed-form `K = 2` expressions `twoClusterS1` and
   `twoClusterS2Repaired` (via two applications of Sherman--Morrison `Matrix.inv_add_vecMulVec`),
   convergence in probability of `ensembleAvgCondVar / twoClusterS1` and
   `mergedAvgCondVar / twoClusterS2Repaired`, and `lemma5_paper_s2_counterexample` exhibiting the
   rank-one outer-product trace discrepancy (`4/3 ≠ 41/27`) in `twoClusterS2Paper`.

## Source correspondence

* `main.tex` (`arXiv:2106.02589`):
  - Section 2.2 & Appendix A.1 (Lemma 1, lines 203--211, 440--463)
  - Section 2.2 & Appendix A.4 (Lemma 4, lines 600--667; Lemma 5, lines 672--782)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2106_02589

/-! ### 1. Lemma 1: Optimality of Inverse-Variance Weighting -/

section Lemma1IVW

/-- The general inverse-variance weights `(∑ s, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹` sum to `1`. -/
theorem invVarWeight_sum_eq_one {K : ℕ} (hK : 0 < K) {σSq : Fin K → ℝ}
    (hσ : ∀ t, 0 < σSq t) :
    ∑ t : Fin K, (∑ s : Fin K, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹ = 1 := by
  have hsum_pos : 0 < ∑ s : Fin K, (σSq s)⁻¹ :=
    Finset.sum_pos (fun s _ ↦ inv_pos.mpr (hσ s)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rw [← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']

/-- The cluster-prediction inverse-variance weights `ivwWeight X x_*` sum to `1` whenever
`0 < K`, every cluster Gram matrix is positive definite, and `x_* ≠ 0`. -/
theorem ivwWeight_sum_eq_one {K p : ℕ} {m : Fin K → ℕ} (hK : 0 < K)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef)
    {xStar : Fin p → ℝ} (hx : xStar ≠ 0) :
    ∑ t : Fin K, ivwWeight X xStar t = 1 := by
  simp only [ivwWeight_def]
  exact invVarWeight_sum_eq_one hK fun t ↦ clusterCondVar_pos (hX t) hx

/-- **Exact quadratic excess identity for inverse-variance weighting**: for any positive
variances `σSq` (`0 < K`) and affine weights `∑ t, w t = 1`,
`∑ t, w t ^ 2 * σSq t - (∑ t, (σSq t)⁻¹)⁻¹ = ∑ t, σSq t * (w t - wOpt t) ^ 2`. -/
theorem ivwWeight_quadratic_eq {K : ℕ} (hK : 0 < K) {σSq w : Fin K → ℝ}
    (hσ : ∀ t, 0 < σSq t) (hw : ∑ t : Fin K, w t = 1) :
    ∑ t : Fin K, w t ^ 2 * σSq t - (∑ t : Fin K, (σSq t)⁻¹)⁻¹ =
      ∑ t : Fin K, σSq t * (w t - (∑ s : Fin K, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹) ^ 2 := by
  set S : ℝ := ∑ s : Fin K, (σSq s)⁻¹
  have hS : 0 < S := Finset.sum_pos (fun s _ ↦ inv_pos.mpr (hσ s)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hexp : ∀ t : Fin K,
      σSq t * (w t - S⁻¹ * (σSq t)⁻¹) ^ 2 =
        w t ^ 2 * σSq t - 2 * S⁻¹ * w t + S⁻¹ ^ 2 * (σSq t)⁻¹ := fun t ↦ by
    have hne : σSq t ≠ 0 := (hσ t).ne'
    field_simp [hne]
    ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw]
  have hS_eq : ∑ t : Fin K, (σSq t)⁻¹ = S := rfl
  rw [hS_eq]
  field_simp [hS.ne']
  ring

/-- **Lemma 1 (`main.tex:203--211`)**: inverse-variance weighting uniquely minimizes
`∑ t, w t ^ 2 * σSq t` subject to `∑ t, w t = 1`. -/
theorem ivwWeight_optimal {K : ℕ} (hK : 0 < K) {σSq w : Fin K → ℝ}
    (hσ : ∀ t, 0 < σSq t) (hw : ∑ t : Fin K, w t = 1) :
    (∑ t : Fin K, (σSq t)⁻¹)⁻¹ ≤ ∑ t : Fin K, w t ^ 2 * σSq t ∧
      (∑ t : Fin K, w t ^ 2 * σSq t = (∑ t : Fin K, (σSq t)⁻¹)⁻¹ ↔
        w = fun t ↦ (∑ s : Fin K, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹) := by
  have hid := ivwWeight_quadratic_eq hK hσ hw
  have hnn : 0 ≤ ∑ t : Fin K, σSq t * (w t - (∑ s : Fin K, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hσ t).le (sq_nonneg _)
  constructor
  · linarith
  · constructor
    · intro heq
      have hzero :
          ∑ t : Fin K, σSq t * (w t - (∑ s : Fin K, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹) ^ 2 = 0 := by
        linarith
      rw [Finset.sum_eq_zero_iff_of_nonneg fun t _ ↦ mul_nonneg (hσ t).le (sq_nonneg _)] at hzero
      ext t
      have ht := hzero t (Finset.mem_univ t)
      rcases mul_eq_zero.mp ht with hσt | hsq
      · exact absurd hσt (hσ t).ne'
      · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · intro hweq
      subst hweq
      have hsub :
          ∑ t : Fin K, σSq t * ((∑ s : Fin K, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹ -
            (∑ s : Fin K, (σSq s)⁻¹)⁻¹ * (σSq t)⁻¹) ^ 2 = 0 := by
        simp
      linarith

/-- Variance of `olsEnsemblePrediction` under `ivwWeight` equals `σSq * ensembleOptCondVar`. -/
theorem olsEnsemblePrediction_ivw_variance_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} {m : Fin K → ℕ} {σSq : ℝ} (hK : 0 < K)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) (β : Fin p → ℝ)
    {ε : ∀ t : Fin K, Fin (m t) → Ω → ℝ}
    (hmem : ∀ t i, MemLp (ε t i) 2 P) (hmean : ∀ t i, ∫ ω, ε t i ω ∂P = 0)
    (hvar : ∀ t i, ∫ ω, ε t i ω ^ 2 ∂P = σSq)
    (hindep : Pairwise fun a b : Σ t : Fin K, Fin (m t) ↦ IndepFun (ε a.1 a.2) (ε b.1 b.2) P)
    {xStar : Fin p → ℝ} (hx : xStar ≠ 0) :
    Var[fun ω ↦ olsEnsemblePrediction (ivwWeight X xStar) X
        (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar; P] =
      σSq * ensembleOptCondVar X xStar := by
  rw [olsEnsemblePrediction_variance_eq (ivwWeight X xStar) hX β hmem hmean hvar hindep xStar]
  set S : ℝ := ∑ t : Fin K, (clusterCondVar (X t) xStar)⁻¹
  have hS : 0 < S := Finset.sum_pos
    (fun t _ ↦ inv_pos.mpr (clusterCondVar_pos (hX t) hx)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hterm : ∀ t : Fin K,
      ivwWeight X xStar t ^ 2 * (σSq * clusterCondVar (X t) xStar) =
        σSq * S⁻¹ ^ 2 * (clusterCondVar (X t) xStar)⁻¹ := fun t ↦ by
    have hne : clusterCondVar (X t) xStar ≠ 0 := (clusterCondVar_pos (hX t) hx).ne'
    rw [ivwWeight_def]
    change (S⁻¹ * (clusterCondVar (X t) xStar)⁻¹) ^ 2 * (σSq * clusterCondVar (X t) xStar) = _
    field_simp [hne]
  simp_rw [← clusterCondVar_def, hterm, ← Finset.mul_sum]
  rw [ensembleOptCondVar_def]
  change σSq * S⁻¹ ^ 2 * S = σSq * S⁻¹
  rw [sq, mul_assoc, mul_assoc, inv_mul_cancel₀ hS.ne', mul_one]

/-- Optimality of `ivwWeight` among all affine weights `∑ t, w t = 1` for
`olsEnsemblePrediction`. -/
theorem olsEnsemblePrediction_ivw_optimal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} {m : Fin K → ℕ} {σSq : ℝ} (hK : 0 < K) (hσ : 0 < σSq)
    {X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, (ProbabilityTheory.gramMatrix (X t)).PosDef) (β : Fin p → ℝ)
    {ε : ∀ t : Fin K, Fin (m t) → Ω → ℝ}
    (hmem : ∀ t i, MemLp (ε t i) 2 P) (hmean : ∀ t i, ∫ ω, ε t i ω ∂P = 0)
    (hvar : ∀ t i, ∫ ω, ε t i ω ^ 2 ∂P = σSq)
    (hindep : Pairwise fun a b : Σ t : Fin K, Fin (m t) ↦ IndepFun (ε a.1 a.2) (ε b.1 b.2) P)
    {xStar : Fin p → ℝ} (hx : xStar ≠ 0) {w : Fin K → ℝ} (hw : ∑ t : Fin K, w t = 1) :
    Var[fun ω ↦ olsEnsemblePrediction (ivwWeight X xStar) X
        (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar; P] ≤
      Var[fun ω ↦ olsEnsemblePrediction w X (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar; P] ∧
      (Var[fun ω ↦ olsEnsemblePrediction w X (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar; P] =
          Var[fun ω ↦ olsEnsemblePrediction (ivwWeight X xStar) X
            (fun t i ↦ (X t *ᵥ β) i + ε t i ω) xStar; P] ↔
        w = ivwWeight X xStar) := by
  rw [olsEnsemblePrediction_ivw_variance_eq hK hX β hmem hmean hvar hindep hx,
    olsEnsemblePrediction_variance_eq w hX β hmem hmean hvar hindep xStar]
  simp_rw [← clusterCondVar_def, ensembleOptCondVar_def]
  have hσ_pos : ∀ t : Fin K, 0 < σSq * clusterCondVar (X t) xStar :=
    fun t ↦ mul_pos hσ (clusterCondVar_pos (hX t) hx)
  have hopt := ivwWeight_optimal hK hσ_pos hw
  have hsum_eq : (∑ t : Fin K, (σSq * clusterCondVar (X t) xStar)⁻¹)⁻¹ =
      σSq * (∑ t : Fin K, (clusterCondVar (X t) xStar)⁻¹)⁻¹ := by
    simp_rw [mul_inv, ← Finset.mul_sum, mul_inv, inv_inv]
  have hfun_eq : (fun t : Fin K ↦ (∑ s : Fin K, (σSq * clusterCondVar (X s) xStar)⁻¹)⁻¹ *
      (σSq * clusterCondVar (X t) xStar)⁻¹) = ivwWeight X xStar := by
    ext t
    rw [hsum_eq, mul_inv, ivwWeight_def]
    field_simp [hσ.ne']
  rw [hfun_eq, hsum_eq] at hopt
  exact hopt

end Lemma1IVW

/-! ### 2. Shared Algebraic, Measurability, and Gaussian Triangular-Array Helpers -/

section Helpers

lemma aemeasurable_rows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {X : Ω → Matrix (Fin m) (Fin p) ℝ}
    (hrows : ∀ i : Fin m, AEMeasurable (fun ω ↦ X ω i) P) :
    AEMeasurable X P :=
  (Matrix.ofMeasurableEquiv (Fin m) (Fin p) ℝ).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr hrows)

lemma measurable_rows {Ω : Type*} [MeasurableSpace Ω]
    {m p : ℕ} {X : Ω → Matrix (Fin m) (Fin p) ℝ}
    (hrows : ∀ i : Fin m, Measurable (fun ω ↦ X ω i)) :
    Measurable X :=
  (Matrix.ofMeasurableEquiv (Fin m) (Fin p) ℝ).measurable.comp (measurable_pi_iff.mpr hrows)

lemma measurable_gram {m p : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin p) ℝ ↦ ProbabilityTheory.gramMatrix A) := by
  rw [Matrix.measurable_iff]
  intro j k
  simp only [ProbabilityTheory.gramMatrix_apply]
  exact Finset.measurable_sum _ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).mul
      (Matrix.measurable_apply (i := i) (j := k))

lemma measurable_inv_trace {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹.trace) := by
  have htr : Measurable (fun B : Matrix (Fin p) (Fin p) ℝ ↦ B.trace) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ Matrix.measurable_apply (i := j) (j := j)
  exact htr.comp TauCeti.measurable_matrix_inv

lemma aemeasurable_ensembleAvgCondVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K p : ℕ} {m : Fin K → ℕ} {X : ∀ t : Fin K, Ω → Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, AEMeasurable (X t) P) :
    AEMeasurable (fun ω ↦ ensembleAvgCondVar (fun t ↦ X t ω)) P := by
  simp_rw [ensembleAvgCondVar_def, clusterAvgVar_def]
  exact (Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦
    ((measurable_inv_trace.comp measurable_gram).comp_aemeasurable (hX t)).inv).inv

lemma aemeasurable_mergedAvgCondVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {K p : ℕ} {m : Fin K → ℕ} {X : ∀ t : Fin K, Ω → Matrix (Fin (m t)) (Fin p) ℝ}
    (hX : ∀ t, AEMeasurable (X t) P) :
    AEMeasurable (fun ω ↦ mergedAvgCondVar (fun t ↦ X t ω)) P := by
  simp_rw [mergedAvgCondVar_def]
  have hsum : Measurable (fun A : Fin K → Matrix (Fin p) (Fin p) ℝ ↦ ∑ t : Fin K, A t) := by
    rw [Matrix.measurable_iff]
    intro j k
    simp only [Matrix.sum_apply]
    exact Finset.measurable_sum _ fun t _ ↦
      (Matrix.measurable_apply (i := j) (j := k)).comp (measurable_pi_apply t)
  have hgram : AEMeasurable (fun ω (t : Fin K) ↦ ProbabilityTheory.gramMatrix (X t ω)) P :=
    aemeasurable_pi_iff.mpr fun t ↦ measurable_gram.comp_aemeasurable (hX t)
  exact measurable_inv_trace.comp_aemeasurable (hsum.comp_aemeasurable hgram)

lemma tendstoInMeasure_div_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {num den : ℕ → Ω → ℝ} {L₁ L₂ : ℝ} (hL₂ : L₂ ≠ 0)
    (hnum : TendstoInMeasure P num atTop (fun _ ↦ L₁))
    (hden : TendstoInMeasure P den atTop (fun _ ↦ L₂))
    (hnum_meas : ∀ N, AEMeasurable (num N) P)
    (hden_meas : ∀ N, AEMeasurable (den N) P) :
    TendstoInMeasure P (fun N ω ↦ num N ω / den N ω) atTop (fun _ ↦ L₁ / L₂) := by
  let Y : ℕ → Ω → Fin 2 → ℝ := fun N ω i ↦ ![num N ω, den N ω] i
  let y₀ : Fin 2 → ℝ := ![L₁, L₂]
  have hY : ∀ i : Fin 2, TendstoInMeasure P (fun N ω ↦ Y N ω i) atTop (fun _ ↦ y₀ i) := by
    intro i
    fin_cases i
    · simpa [Y, y₀] using hnum
    · simpa [Y, y₀] using hden
  have hf_cont : ContinuousAt (fun y : Fin 2 → ℝ ↦ y 0 / y 1) y₀ :=
    (continuous_apply 0).continuousAt.div (continuous_apply 1).continuousAt
      (by simpa [y₀] using hL₂)
  have hf_meas : ∀ N, AEMeasurable (fun ω ↦ Y N ω 0 / Y N ω 1) P := fun N ↦
    (hnum_meas N).div (hden_meas N)
  simpa [Y, y₀] using tendstoInMeasure_of_continuousAt_pi hY hf_cont hf_meas

lemma tendsto_cluster_sizes {K : ℕ} {m : ℕ → Fin K → ℕ} {l : Fin K → ℝ}
    (hl : ∀ t, 0 < l t) (hn : Tendsto (fun N ↦ ∑ t : Fin K, m N t) atTop atTop)
    (hprop : ∀ t, Tendsto (fun N ↦ (m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) atTop (𝓝 (l t))) :
    (∀ t, Tendsto (fun N ↦ m N t) atTop atTop) ∧ (∑ t : Fin K, l t = 1) := by
  have hm : ∀ t, Tendsto (fun N ↦ m N t) atTop atTop := fun t ↦ by
    have hn_cast : Tendsto (fun N ↦ ∑ s : Fin K, (m N s : ℝ)) atTop atTop := by
      simpa only [Function.comp_def, Nat.cast_sum] using tendsto_natCast_atTop_atTop.comp hn
    have hmul : Tendsto (fun N ↦ ((m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) *
        (∑ s : Fin K, (m N s : ℝ))) atTop atTop :=
      Tendsto.pos_mul_atTop (hl t) (hprop t) hn_cast
    have hev : (fun N ↦ ((m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) *
        (∑ s : Fin K, (m N s : ℝ))) =ᶠ[atTop] fun N ↦ (m N t : ℝ) := by
      refine (hn.eventually_ge_atTop 1).mono fun N hN ↦ ?_
      have hpos : (0 : ℝ) < ∑ s : Fin K, (m N s : ℝ) := by exact_mod_cast hN
      dsimp only
      rw [div_mul_cancel₀ _ hpos.ne']
    exact tendsto_natCast_atTop_iff.mp (hmul.congr' hev)
  have hl_sum : ∑ t : Fin K, l t = 1 := by
    have hsum_tend : Tendsto (fun N ↦ ∑ t : Fin K,
        (m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) atTop (𝓝 (∑ t : Fin K, l t)) :=
      tendsto_finsetSum Finset.univ fun t _ ↦ hprop t
    have hev_one : (fun N ↦ ∑ t : Fin K, (m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) =ᶠ[atTop]
        fun _ ↦ (1 : ℝ) := by
      refine (hn.eventually_ge_atTop 1).mono fun N hN ↦ ?_
      have hpos : (0 : ℝ) < ∑ s : Fin K, (m N s : ℝ) := by exact_mod_cast hN
      dsimp only
      rw [← Finset.sum_div, div_self hpos.ne']
    exact tendsto_nhds_unique (hsum_tend.congr' hev_one) tendsto_const_nhds
  exact ⟨hm, hl_sum⟩

/-- Sherman--Morrison trace formula for a rank-one perturbation of the identity:
`tr((1 + vecMulVec u u)⁻¹) = (p - 1) + (1 + u ⬝ᵥ u)⁻¹`. -/
theorem trace_inv_one_add_vecMulVec {p : ℕ} (u : Fin p → ℝ) :
    (1 + Matrix.vecMulVec u u)⁻¹.trace = ((p : ℝ) - 1) + (1 + u ⬝ᵥ u)⁻¹ := by
  have hd : (1 : ℝ) + u ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ u) = 1 + u ⬝ᵥ u := by simp
  have hpos : 0 < 1 + u ⬝ᵥ u := by
    have hnn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
    linarith
  have hd_unit : IsUnit (1 + u ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ u)) := by
    rw [hd]
    exact isUnit_iff_ne_zero.mpr hpos.ne'
  have hinv := Matrix.inv_add_vecMulVec (1 : Matrix (Fin p) (Fin p) ℝ) isUnit_one u u hd_unit
  rw [hd] at hinv
  have hvec : Matrix.vecMulVec ((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ u)
      (u ᵥ* (1 : Matrix (Fin p) (Fin p) ℝ)⁻¹) = Matrix.vecMulVec u u := by simp
  rw [hvec, Ring.inverse_eq_inv', inv_one] at hinv
  rw [hinv, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
  have htr : (Matrix.vecMulVec u u).trace = u ⬝ᵥ u := rfl
  rw [htr, Fintype.card_fin]
  field_simp [hpos.ne']
  ring

/-- Product measure of `p` independent unit-variance real Gaussians centered at `μ`. -/
@[nolint defsWithUnderscore]
def gaussianProd (p : ℕ) (μ : Fin p → ℝ) : Measure (Fin p → ℝ) :=
  Measure.pi fun j ↦ gaussianReal (μ j) 1

lemma gaussianProd_def (p : ℕ) (μ : Fin p → ℝ) :
    gaussianProd p μ = Measure.pi fun j ↦ gaussianReal (μ j) 1 := by rfl

scoped instance instIsProbGaussianProd (p : ℕ) (μ : Fin p → ℝ) :
    IsProbabilityMeasure (gaussianProd p μ) := by
  dsimp only [gaussianProd]
  infer_instance

/-- Sample space for an infinite triangular array of `K`-cluster rows and a test vector in `ℝ^p`. -/
@[nolint defsWithUnderscore]
abbrev GaussianSampleSpace (K p : ℕ) := (ℕ → Fin K → Fin p → ℝ) × (Fin p → ℝ)

/-- Canonical product probability measure on `GaussianSampleSpace K p` with cluster means `μ`
and standard Gaussian test point. -/
@[nolint defsWithUnderscore]
def gaussianSampleMeasure {K p : ℕ} (μ : Fin K → Fin p → ℝ) :
    Measure (GaussianSampleSpace K p) :=
  (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun t : Fin K ↦ gaussianProd p (μ t)).prod
    (gaussianProd p 0)

lemma gaussianSampleMeasure_def {K p : ℕ} (μ : Fin K → Fin p → ℝ) :
    gaussianSampleMeasure μ =
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun t : Fin K ↦ gaussianProd p (μ t)).prod
        (gaussianProd p 0) := by rfl

scoped instance instIsProbGaussianSampleMeasure {K p : ℕ} (μ : Fin K → Fin p → ℝ) :
    IsProbabilityMeasure (gaussianSampleMeasure μ) := by
  dsimp only [gaussianSampleMeasure]
  infer_instance

open scoped Papers.arxiv_2106_02589

lemma gaussianSample_row_hasLaw {K p : ℕ} (μ : Fin K → Fin p → ℝ) (i : ℕ) (t : Fin K) :
    HasLaw (fun ω : GaussianSampleSpace K p ↦ ω.1 i t) (gaussianProd p (μ t))
      (gaussianSampleMeasure μ) := by
  have hm_eval : Measurable (fun f : ℕ → Fin K → Fin p → ℝ ↦ f i t) :=
    (measurable_pi_apply t).comp (measurable_pi_apply i)
  refine ⟨(hm_eval.comp measurable_fst).aemeasurable, ?_⟩
  change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦ f i t) ∘ Prod.fst)
      (gaussianSampleMeasure μ) = gaussianProd p (μ t)
  rw [gaussianSampleMeasure, ← Measure.map_map hm_eval measurable_fst, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  change Measure.map ((fun x : Fin K → Fin p → ℝ ↦ x t) ∘ (fun f : ℕ → Fin K → Fin p → ℝ ↦ f i))
      (Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun t : Fin K ↦ gaussianProd p (μ t)) =
    gaussianProd p (μ t)
  rw [← Measure.map_map (measurable_pi_apply t) (measurable_pi_apply i),
    Measure.infinitePi_map_eval]
  exact (measurePreserving_eval (fun t ↦ gaussianProd p (μ t)) t).map_eq

lemma gaussianSample_row_pairwise_indep {K p : ℕ} (μ : Fin K → Fin p → ℝ)
    (m : ℕ → Fin K → ℕ) (N : ℕ) (t : Fin K) :
    Pairwise fun i₁ i₂ : Fin (m N t) ↦
      IndepFun (fun ω : GaussianSampleSpace K p ↦ ω.1 i₁ t)
        (fun ω : GaussianSampleSpace K p ↦ ω.1 i₂ t) (gaussianSampleMeasure μ) := by
  intro i₁ i₂ hi
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun s : Fin K ↦ gaussianProd p (μ s)
  have hind_nat : iIndepFun (fun (n : ℕ) (f : ℕ → Fin K → Fin p → ℝ) ↦ f n) P₁ :=
    iIndepFun_infinitePi fun _ ↦ measurable_id
  have hpair₁ : IndepFun (fun f : ℕ → Fin K → Fin p → ℝ ↦ f (i₁ : ℕ) t)
      (fun f : ℕ → Fin K → Fin p → ℝ ↦ f (i₂ : ℕ) t) P₁ :=
    (hind_nat.indepFun (Fin.val_ne_of_ne hi)).comp (measurable_pi_apply t) (measurable_pi_apply t)
  have hf : ∀ i : ℕ, Measurable (fun f : ℕ → Fin K → Fin p → ℝ ↦ f i t) :=
    fun i ↦ (measurable_pi_apply t).comp (measurable_pi_apply i)
  have hω : ∀ i : ℕ, Measurable (fun ω : GaussianSampleSpace K p ↦ ω.1 i t) :=
    fun i ↦ (hf i).comp measurable_fst
  have hfst : (gaussianSampleMeasure μ).map Prod.fst = P₁ := by
    simp [gaussianSampleMeasure, P₁, Measure.map_fst_prod]
  rw [indepFun_iff_map_prod_eq_prod_map_map (hω (i₁ : ℕ)).aemeasurable
    (hω (i₂ : ℕ)).aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map (hf (i₁ : ℕ)).aemeasurable
    (hf (i₂ : ℕ)).aemeasurable] at hpair₁
  have hmap_prod : (gaussianSampleMeasure μ).map (fun ω ↦ (ω.1 (i₁ : ℕ) t, ω.1 (i₂ : ℕ) t)) =
      P₁.map (fun f ↦ (f (i₁ : ℕ) t, f (i₂ : ℕ) t)) := by
    change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦ (f (i₁ : ℕ) t, f (i₂ : ℕ) t)) ∘
        Prod.fst) (gaussianSampleMeasure μ) = _
    rw [← Measure.map_map ((hf (i₁ : ℕ)).prodMk (hf (i₂ : ℕ))) measurable_fst, hfst]
  have hmap1 : (gaussianSampleMeasure μ).map (fun ω ↦ ω.1 (i₁ : ℕ) t) =
      P₁.map (fun f ↦ f (i₁ : ℕ) t) := by
    change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦ f (i₁ : ℕ) t) ∘ Prod.fst)
        (gaussianSampleMeasure μ) = _
    rw [← Measure.map_map (hf (i₁ : ℕ)) measurable_fst, hfst]
  have hmap2 : (gaussianSampleMeasure μ).map (fun ω ↦ ω.1 (i₂ : ℕ) t) =
      P₁.map (fun f ↦ f (i₂ : ℕ) t) := by
    change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦ f (i₂ : ℕ) t) ∘ Prod.fst)
        (gaussianSampleMeasure μ) = _
    rw [← Measure.map_map (hf (i₂ : ℕ)) measurable_fst, hfst]
  rw [hmap_prod, hmap1, hmap2, hpair₁]

lemma gaussianSample_xStar_hasLaw {K p : ℕ} (μ : Fin K → Fin p → ℝ) :
    HasLaw (fun ω : GaussianSampleSpace K p ↦ ω.2) (gaussianProd p 0)
      (gaussianSampleMeasure μ) :=
  ⟨measurable_snd.aemeasurable, by simp [gaussianSampleMeasure, Measure.map_snd_prod]⟩

lemma gaussianSample_xStar_indep {K p : ℕ} (μ : Fin K → Fin p → ℝ) :
    IndepFun (fun ω : GaussianSampleSpace K p ↦ ω.2) (fun ω ↦ ω.1)
      (gaussianSampleMeasure μ) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_snd.aemeasurable
    measurable_fst.aemeasurable]
  rw [gaussianSampleMeasure, Measure.map_snd_prod, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  exact Measure.prod_swap

lemma gaussianSample_row_pairwise_indep_joint {K p : ℕ} (μ : Fin K → Fin p → ℝ) (N : ℕ) :
    Pairwise fun a b : Fin K × Fin (N + 1) ↦
      IndepFun (fun ω : GaussianSampleSpace K p ↦ ω.1 (a.2 : ℕ) a.1)
        (fun ω : GaussianSampleSpace K p ↦ ω.1 (b.2 : ℕ) b.1) (gaussianSampleMeasure μ) := by
  intro a b hab
  let P₁ := Measure.infinitePi fun _ : ℕ ↦ Measure.pi fun s : Fin K ↦ gaussianProd p (μ s)
  let Q := Measure.pi fun s : Fin K ↦ gaussianProd p (μ s)
  have hfst : (gaussianSampleMeasure μ).map Prod.fst = P₁ := by
    simp [gaussianSampleMeasure, P₁, Measure.map_fst_prod]
  have hf : ∀ (n : ℕ) (t : Fin K), Measurable (fun f : ℕ → Fin K → Fin p → ℝ ↦ f n t) :=
    fun n t ↦ (measurable_pi_apply t).comp (measurable_pi_apply n)
  have hω : ∀ (n : ℕ) (t : Fin K), Measurable (fun ω : GaussianSampleSpace K p ↦ ω.1 n t) :=
    fun n t ↦ (hf n t).comp measurable_fst
  by_cases hrow : (a.2 : ℕ) = (b.2 : ℕ)
  · have hcol : a.1 ≠ b.1 := fun heq ↦ hab (Prod.ext heq (Fin.ext hrow))
    let n : ℕ := (a.2 : ℕ)
    have hq_ind : iIndepFun (fun (t : Fin K) (x : Fin K → Fin p → ℝ) ↦ x t) Q :=
      iIndepFun_pi (X := fun _ (x : Fin p → ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable
    have hpair_q : IndepFun (fun x : Fin K → Fin p → ℝ ↦ x a.1)
        (fun x : Fin K → Fin p → ℝ ↦ x b.1) Q :=
      hq_ind.indepFun hcol
    have heval : (gaussianSampleMeasure μ).map (fun ω ↦ ω.1 n) = Q := by
      change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦ f n) ∘ Prod.fst)
          (gaussianSampleMeasure μ) = Q
      rw [← Measure.map_map (measurable_pi_apply n) measurable_fst, hfst]
      dsimp only [P₁, Q]
      exact Measure.infinitePi_map_eval _ n
    rw [← hrow]
    rw [indepFun_iff_map_prod_eq_prod_map_map (hω n a.1).aemeasurable (hω n b.1).aemeasurable]
    rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply a.1).aemeasurable
      (measurable_pi_apply b.1).aemeasurable] at hpair_q
    have hmap_prod : (gaussianSampleMeasure μ).map (fun ω ↦ (ω.1 n a.1, ω.1 n b.1)) =
        Q.map (fun x ↦ (x a.1, x b.1)) := by
      change Measure.map ((fun x : Fin K → Fin p → ℝ ↦ (x a.1, x b.1)) ∘
          (fun ω : GaussianSampleSpace K p ↦ ω.1 n)) (gaussianSampleMeasure μ) = _
      rw [← Measure.map_map ((measurable_pi_apply a.1).prodMk (measurable_pi_apply b.1))
        ((measurable_pi_apply n).comp measurable_fst), heval]
    have hmap1 : (gaussianSampleMeasure μ).map (fun ω ↦ ω.1 n a.1) = Q.map (fun x ↦ x a.1) := by
      change Measure.map ((fun x : Fin K → Fin p → ℝ ↦ x a.1) ∘
          (fun ω : GaussianSampleSpace K p ↦ ω.1 n)) (gaussianSampleMeasure μ) = _
      rw [← Measure.map_map (measurable_pi_apply a.1)
        ((measurable_pi_apply n).comp measurable_fst), heval]
    have hmap2 : (gaussianSampleMeasure μ).map (fun ω ↦ ω.1 n b.1) = Q.map (fun x ↦ x b.1) := by
      change Measure.map ((fun x : Fin K → Fin p → ℝ ↦ x b.1) ∘
          (fun ω : GaussianSampleSpace K p ↦ ω.1 n)) (gaussianSampleMeasure μ) = _
      rw [← Measure.map_map (measurable_pi_apply b.1)
        ((measurable_pi_apply n).comp measurable_fst), heval]
    rw [hmap_prod, hmap1, hmap2, hpair_q]
  · have hind_nat : iIndepFun (fun (n : ℕ) (f : ℕ → Fin K → Fin p → ℝ) ↦ f n) P₁ :=
      iIndepFun_infinitePi fun _ ↦ measurable_id
    have hpair₁ : IndepFun (fun f : ℕ → Fin K → Fin p → ℝ ↦ f (a.2 : ℕ) a.1)
        (fun f : ℕ → Fin K → Fin p → ℝ ↦ f (b.2 : ℕ) b.1) P₁ :=
      (hind_nat.indepFun hrow).comp (measurable_pi_apply a.1) (measurable_pi_apply b.1)
    rw [indepFun_iff_map_prod_eq_prod_map_map (hω (a.2 : ℕ) a.1).aemeasurable
      (hω (b.2 : ℕ) b.1).aemeasurable]
    rw [indepFun_iff_map_prod_eq_prod_map_map (hf (a.2 : ℕ) a.1).aemeasurable
      (hf (b.2 : ℕ) b.1).aemeasurable] at hpair₁
    have hmap_prod :
        (gaussianSampleMeasure μ).map (fun ω ↦ (ω.1 (a.2 : ℕ) a.1, ω.1 (b.2 : ℕ) b.1)) =
          P₁.map (fun f ↦ (f (a.2 : ℕ) a.1, f (b.2 : ℕ) b.1)) := by
      change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦
          (f (a.2 : ℕ) a.1, f (b.2 : ℕ) b.1)) ∘ Prod.fst) (gaussianSampleMeasure μ) = _
      rw [← Measure.map_map ((hf (a.2 : ℕ) a.1).prodMk (hf (b.2 : ℕ) b.1)) measurable_fst, hfst]
    have hmap1 : (gaussianSampleMeasure μ).map (fun ω ↦ ω.1 (a.2 : ℕ) a.1) =
        P₁.map (fun f ↦ f (a.2 : ℕ) a.1) := by
      change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦ f (a.2 : ℕ) a.1) ∘ Prod.fst)
          (gaussianSampleMeasure μ) = _
      rw [← Measure.map_map (hf (a.2 : ℕ) a.1) measurable_fst, hfst]
    have hmap2 : (gaussianSampleMeasure μ).map (fun ω ↦ ω.1 (b.2 : ℕ) b.1) =
        P₁.map (fun f ↦ f (b.2 : ℕ) b.1) := by
      change Measure.map ((fun f : ℕ → Fin K → Fin p → ℝ ↦ f (b.2 : ℕ) b.1) ∘ Prod.fst)
          (gaussianSampleMeasure μ) = _
      rw [← Measure.map_map (hf (b.2 : ℕ) b.1) measurable_fst, hfst]
    rw [hmap_prod, hmap1, hmap2, hpair₁]

lemma gaussianProd_open_pos_measure {K p : ℕ} (μ : Fin K → Fin p → ℝ)
    {U : Set (Fin p → ℝ)} (hU_open : IsOpen U) (hU_ne : U.Nonempty) :
    0 < (gaussianSampleMeasure μ).real {ω | ω.2 ∈ U} := by
  have hlaw := gaussianSample_xStar_hasLaw μ
  have heq := hlaw.measureReal_eq (p := (· ∈ U)) hU_open.measurableSet
  change (gaussianSampleMeasure μ).real {ω | ω.2 ∈ U} = (gaussianProd p 0).real U at heq
  rw [heq]
  have _ : Measure.IsOpenPosMeasure (gaussianProd p 0) := isOpenPosMeasure_pi_gaussianReal p
  have hpos : 0 < gaussianProd p 0 U := hU_open.measure_pos (gaussianProd p 0) hU_ne
  exact ENNReal.toReal_pos hpos.ne' (measure_ne_top _ U)

lemma continuous_quadForm {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    Continuous (fun x : Fin p → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

lemma integrable_quadForm_gaussianProd {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    Integrable (fun x : Fin p → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) (gaussianProd p 0) := by
  have hmem := (pi_gaussianReal_mean_cov (0 : Fin p → ℝ)).1
  have hpt : (fun x : Fin p → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) =
      fun x ↦ ∑ j : Fin p, ∑ k : Fin p, x j * (A j k * x k) := by
    ext x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [hpt]
  exact integrable_finsetSum Finset.univ fun j _ ↦
    integrable_finsetSum Finset.univ fun k _ ↦
      (hmem j).integrable_mul ((hmem k).const_mul (A j k))

end Helpers

open scoped Papers.arxiv_2106_02589

/-! ### 3. Lemma 4: Fixed-Dimension Asymptotic Variance Ratios and Counterexample -/

section Lemma4

/-- Closed-form asymptotic ensemble variance `d_1` from Lemma 4 (`main.tex:600--620`). -/
@[nolint defsWithUnderscore]
def lemma4D1 {K p : ℕ} (m : Fin K → ℕ) (μ : Fin K → Fin p → ℝ) : ℝ :=
  (∑ t : Fin K, ((m t : ℝ)⁻¹ * (((p : ℝ) - 1) + (1 + μ t ⬝ᵥ μ t)⁻¹))⁻¹)⁻¹

lemma lemma4D1_def {K p : ℕ} (m : Fin K → ℕ) (μ : Fin K → Fin p → ℝ) :
    lemma4D1 m μ =
      (∑ t : Fin K, ((m t : ℝ)⁻¹ * (((p : ℝ) - 1) + (1 + μ t ⬝ᵥ μ t)⁻¹))⁻¹)⁻¹ := by rfl

lemma lemma4D1_pos {K p : ℕ} (hK : 0 < K) (hp : 0 < p) {m : Fin K → ℕ} (hm : ∀ t, 0 < m t)
    (μ : Fin K → Fin p → ℝ) :
    0 < lemma4D1 m μ := by
  rw [lemma4D1_def, inv_pos]
  refine Finset.sum_pos
    (fun t _ ↦ inv_pos.mpr (mul_pos (inv_pos.mpr (Nat.cast_pos.mpr (hm t))) ?_))
    ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  rw [← trace_inv_one_add_vecMulVec (μ t)]
  exact posDef_trace_pos hp (posDef_one_add_vecMulVec (μ t)).inv

/-- Closed-form asymptotic merged variance `d_2` from Lemma 4 (`main.tex:600--620`). -/
@[nolint defsWithUnderscore]
def lemma4D2 {K p : ℕ} (m : Fin K → ℕ) (μ : Fin K → Fin p → ℝ) : ℝ :=
  (∑ t : Fin K, (m t : ℝ))⁻¹ *
    (1 + ∑ t : Fin K, ((m t : ℝ) / ∑ s : Fin K, (m s : ℝ)) •
      Matrix.vecMulVec (μ t) (μ t))⁻¹.trace

lemma lemma4D2_def {K p : ℕ} (m : Fin K → ℕ) (μ : Fin K → Fin p → ℝ) :
    lemma4D2 m μ =
      (∑ t : Fin K, (m t : ℝ))⁻¹ *
        (1 + ∑ t : Fin K, ((m t : ℝ) / ∑ s : Fin K, (m s : ℝ)) •
          Matrix.vecMulVec (μ t) (μ t))⁻¹.trace := by rfl

lemma lemma4D2_pos {K p : ℕ} (hK : 0 < K) (hp : 0 < p) {m : Fin K → ℕ} (hm : ∀ t, 0 < m t)
    (μ : Fin K → Fin p → ℝ) :
    0 < lemma4D2 m μ := by
  rw [lemma4D2_def]
  have hn : (0 : ℝ) < ∑ t : Fin K, (m t : ℝ) :=
    Finset.sum_pos (fun t _ ↦ Nat.cast_pos.mpr (hm t)) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hpd := posDef_one_add_sum_smul_vecMulVec
    (c := fun t ↦ (m t : ℝ) / ∑ s : Fin K, (m s : ℝ))
    (fun t ↦ div_nonneg (Nat.cast_nonneg _) hn.le) μ
  exact mul_pos (inv_pos.mpr hn) (posDef_trace_pos hp hpd.inv)

/-- **Lemma 4(i) (`main.tex:600--620`)**: under fixed dimension `0 < p`,
`ensembleAvgCondVar / lemma4D1 →_P 1`. -/
theorem fixedDim_ensembleAvgCondVar_ratio_tendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K p : ℕ} (hK : 0 < K) (hp : 0 < p)
    {m : ℕ → Fin K → ℕ} {l : Fin K → ℝ} (hl : ∀ t, 0 < l t)
    (hn : Tendsto (fun N ↦ ∑ t : Fin K, m N t) atTop atTop)
    (hprop : ∀ t, Tendsto (fun N ↦ (m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) atTop (𝓝 (l t)))
    {ν : Fin K → Measure (Fin p → ℝ)} {μ : Fin K → Fin p → ℝ}
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = μ t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin K, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) :
    TendstoInMeasure P
      (fun N ω ↦ ensembleAvgCondVar (X N · ω) / lemma4D1 (m N) μ) atTop (fun _ ↦ 1) := by
  have hnum := tendstoInMeasure_mul_ensembleAvgCondVar hK hp hl hn hprop hmem hmean hcov hlaw hindep
  set L : ℝ := (∑ t : Fin K, l t * ((1 + Matrix.vecMulVec (μ t) (μ t))⁻¹.trace)⁻¹)⁻¹
  have htr_pos : ∀ t : Fin K, 0 < (1 + Matrix.vecMulVec (μ t) (μ t))⁻¹.trace := fun t ↦
    posDef_trace_pos hp (posDef_one_add_vecMulVec (μ t)).inv
  have hL_pos : 0 < L := inv_pos.mpr (Finset.sum_pos
    (fun t _ ↦ mul_pos (hl t) (inv_pos.mpr (htr_pos t))) ⟨⟨0, hK⟩, Finset.mem_univ _⟩)
  obtain ⟨hm, _⟩ := tendsto_cluster_sizes hl hn hprop
  have hev_m : ∀ᶠ N in atTop, (∀ t, 1 ≤ m N t) ∧ 1 ≤ ∑ t : Fin K, m N t :=
    (Filter.eventually_all.mpr fun t ↦ (hm t).eventually_ge_atTop 1).and (hn.eventually_ge_atTop 1)
  have hden_tend : Tendsto (fun N ↦ (∑ t : Fin K, (m N t : ℝ)) * lemma4D1 (m N) μ) atTop (𝓝 L) := by
    have hlim : Tendsto (fun N ↦
        (∑ t : Fin K, ((m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) *
          ((1 + Matrix.vecMulVec (μ t) (μ t))⁻¹.trace)⁻¹)⁻¹) atTop (𝓝 L) := by
      refine (tendsto_finsetSum Finset.univ fun t _ ↦ ?_).inv₀ ?_
      · exact (hprop t).mul tendsto_const_nhds
      · exact (Finset.sum_pos (fun t _ ↦ mul_pos (hl t) (inv_pos.mpr (htr_pos t)))
          ⟨⟨0, hK⟩, Finset.mem_univ _⟩).ne'
    refine hlim.congr' (hev_m.mono fun N ⟨_, _⟩ ↦ ?_)
    dsimp only
    rw [lemma4D1_def, ← inv_inv (∑ t : Fin K, (m N t : ℝ)), ← mul_inv, inv_inv]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [trace_inv_one_add_vecMulVec, div_eq_mul_inv, mul_inv, inv_inv]
    ring
  have hden_prob : TendstoInMeasure P
      (fun N _ ↦ (∑ t : Fin K, (m N t : ℝ)) * lemma4D1 (m N) μ) atTop (fun _ ↦ L) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (.of_forall fun _ ↦ hden_tend)
  have hX_meas : ∀ N t, AEMeasurable (X N t) P := fun N t ↦
    aemeasurable_rows fun i ↦ (hlaw N t i).aemeasurable
  have hq := tendstoInMeasure_div_const hL_pos.ne' hnum hden_prob
    (fun N ↦ (aemeasurable_ensembleAvgCondVar (hX_meas N)).const_mul _)
    (fun _ ↦ measurable_const.aemeasurable)
  rw [div_self hL_pos.ne'] at hq
  refine hq.congr' (hev_m.mono fun N ⟨_, hnN⟩ ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  have hn_pos : (0 : ℝ) < ∑ t : Fin K, (m N t : ℝ) := by exact_mod_cast hnN
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- **Lemma 4(ii) (`main.tex:600--620`)**: under fixed dimension `0 < p`,
`mergedAvgCondVar / lemma4D2 →_P 1`. -/
theorem fixedDim_mergedAvgCondVar_ratio_tendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {K p : ℕ} (hp : 0 < p)
    {m : ℕ → Fin K → ℕ} {l : Fin K → ℝ} (hl : ∀ t, 0 < l t)
    (hn : Tendsto (fun N ↦ ∑ t : Fin K, m N t) atTop atTop)
    (hprop : ∀ t, Tendsto (fun N ↦ (m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))) atTop (𝓝 (l t)))
    {ν : Fin K → Measure (Fin p → ℝ)} {μ : Fin K → Fin p → ℝ}
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = μ t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin K, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) :
    TendstoInMeasure P
      (fun N ω ↦ mergedAvgCondVar (X N · ω) / lemma4D2 (m N) μ) atTop (fun _ ↦ 1) := by
  have hnum := tendstoInMeasure_mul_mergedAvgCondVar hl hn hprop hmem hmean hcov hlaw hindep
  set M₀ : Matrix (Fin p) (Fin p) ℝ := 1 + ∑ t : Fin K, l t • Matrix.vecMulVec (μ t) (μ t)
  have hM₀_pd : M₀.PosDef := posDef_one_add_sum_smul_vecMulVec (fun t ↦ (hl t).le) μ
  have hL_pos : 0 < M₀⁻¹.trace := posDef_trace_pos hp hM₀_pd.inv
  have hmat_tend : Tendsto (fun N ↦
      1 + ∑ t : Fin K, ((m N t : ℝ) / ∑ s : Fin K, (m N s : ℝ)) • Matrix.vecMulVec (μ t) (μ t))
      atTop (𝓝 M₀) := by
    refine tendsto_const_nhds.add (tendsto_finsetSum Finset.univ fun t _ ↦ ?_)
    exact (hprop t).smul tendsto_const_nhds
  have htr_cont : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.trace) :=
    continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply_apply j j
  have htr_tend : Tendsto (fun N ↦
      (1 + ∑ t : Fin K, ((m N t : ℝ) / ∑ s : Fin K, (m N s : ℝ)) •
        Matrix.vecMulVec (μ t) (μ t))⁻¹.trace) atTop (𝓝 M₀⁻¹.trace) :=
    (htr_cont.continuousAt.tendsto).comp (hM₀_pd.tendsto_inv hmat_tend)
  have hev_n : ∀ᶠ N in atTop, 1 ≤ ∑ t : Fin K, m N t := hn.eventually_ge_atTop 1
  have hden_tend : Tendsto (fun N ↦ (∑ t : Fin K, (m N t : ℝ)) * lemma4D2 (m N) μ)
      atTop (𝓝 M₀⁻¹.trace) := by
    refine htr_tend.congr' (hev_n.mono fun N hnN ↦ ?_)
    have hn_pos : (0 : ℝ) < ∑ t : Fin K, (m N t : ℝ) := by exact_mod_cast hnN
    dsimp only
    rw [lemma4D2_def, ← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  have hden_prob : TendstoInMeasure P
      (fun N _ ↦ (∑ t : Fin K, (m N t : ℝ)) * lemma4D2 (m N) μ) atTop (fun _ ↦ M₀⁻¹.trace) :=
    tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
      (.of_forall fun _ ↦ hden_tend)
  have hX_meas : ∀ N t, AEMeasurable (X N t) P := fun N t ↦
    aemeasurable_rows fun i ↦ (hlaw N t i).aemeasurable
  have hq := tendstoInMeasure_div_const hL_pos.ne' hnum hden_prob
    (fun N ↦ (aemeasurable_mergedAvgCondVar (hX_meas N)).const_mul _)
    (fun _ ↦ measurable_const.aemeasurable)
  rw [div_self hL_pos.ne'] at hq
  refine hq.congr' (hev_n.mono fun N hnN ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  have hn_pos : (0 : ℝ) < ∑ t : Fin K, (m N t : ℝ) := by exact_mod_cast hnN
  exact mul_div_mul_left _ _ hn_pos.ne'

/-- **Counterexample to un-averaged Lemma 4 (`main.tex:600--620`)**: for `K = 2, p = 2,
μ = 0` with i.i.d. `N(0, I_2)` design rows across both clusters and independent `x_* ~ N(0, I_2)`,
conditional on `x_*` both `ensembleOptCondVar / lemma4D1` and `mergedCondVar / lemma4D2` converge
in probability to `(x_* ⬝ᵥ x_*) / 2` rather than `1`, and fail to converge in probability to `1`
since `P(|(x_* ⬝ᵥ x_*) / 2 - 1| ≥ 1/2) > 0`. -/
theorem lemma4_conditional_xStar_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 2) ℝ)
      (xStar : Ω → Fin 2 → ℝ),
      (∀ N t i, HasLaw (fun ω ↦ X N t ω i)
        (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) P) ∧
      (∀ N, Pairwise fun a b : Fin 2 × Fin (N + 1) ↦
        IndepFun (fun ω ↦ X N a.1 ω a.2) (fun ω ↦ X N b.1 ω b.2) P) ∧
      (∀ N t, Pairwise fun i₁ i₂ ↦
        IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) ∧
      HasLaw xStar (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) P ∧
      IndepFun xStar (fun ω N t ↦ X N t ω) P ∧
      TendstoInMeasure P
        (fun N ω ↦ ensembleOptCondVar (X N · ω) (xStar ω) /
          lemma4D1 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ))
        atTop (fun ω ↦ (xStar ω ⬝ᵥ xStar ω) / 2) ∧
      TendstoInMeasure P
        (fun N ω ↦ mergedCondVar (X N · ω) (xStar ω) /
          lemma4D2 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ))
        atTop (fun ω ↦ (xStar ω ⬝ᵥ xStar ω) / 2) ∧
      0 < P.real {ω | (1 / 2 : ℝ) ≤ |(xStar ω ⬝ᵥ xStar ω) / 2 - 1|} ∧
      ¬ TendstoInMeasure P
        (fun N ω ↦ ensembleOptCondVar (X N · ω) (xStar ω) /
          lemma4D1 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ))
        atTop (fun _ ↦ 1) ∧
      ¬ TendstoInMeasure P
        (fun N ω ↦ mergedCondVar (X N · ω) (xStar ω) /
          lemma4D2 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ))
        atTop (fun _ ↦ 1) := by
  let μ : Fin 2 → Fin 2 → ℝ := 0
  let Ω := GaussianSampleSpace 2 2
  let P : Measure Ω := gaussianSampleMeasure μ
  let X : ∀ N : ℕ, Fin 2 → Ω → Matrix (Fin (N + 1)) (Fin 2) ℝ :=
    fun N t ω ↦ Matrix.of fun i j ↦ ω.1 (i : ℕ) t j
  let xStar : Ω → Fin 2 → ℝ := fun ω ↦ ω.2
  have hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (gaussianProd 2 0) P :=
    fun N t i ↦ gaussianSample_row_hasLaw μ (i : ℕ) t
  have hindep_joint : ∀ N, Pairwise fun a b : Fin 2 × Fin (N + 1) ↦
      IndepFun (fun ω ↦ X N a.1 ω a.2) (fun ω ↦ X N b.1 ω b.2) P :=
    fun N ↦ gaussianSample_row_pairwise_indep_joint μ N
  have hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P :=
    fun N t ↦ gaussianSample_row_pairwise_indep μ (fun _ _ ↦ N + 1) N t
  have hx_law : HasLaw xStar (gaussianProd 2 0) P := gaussianSample_xStar_hasLaw μ
  have hx_indep : IndepFun xStar (fun ω N t ↦ X N t ω) P := by
    have hF : Measurable (fun (f : ℕ → Fin 2 → Fin 2 → ℝ) (N : ℕ) (t : Fin 2) ↦
        Matrix.of fun (i : Fin (N + 1)) (j : Fin 2) ↦ f (i : ℕ) t j) := by
      refine measurable_pi_iff.mpr fun N ↦ measurable_pi_iff.mpr fun t ↦
        Matrix.measurable_iff.mpr fun i j ↦ ?_
      have h1 : Measurable (fun f : ℕ → Fin 2 → Fin 2 → ℝ ↦ f (i : ℕ)) :=
        measurable_pi_apply (i : ℕ)
      have h2 : Measurable (fun g : Fin 2 → Fin 2 → ℝ ↦ g t) := measurable_pi_apply t
      have h3 : Measurable (fun v : Fin 2 → ℝ ↦ v j) := measurable_pi_apply j
      exact (h3.comp h2).comp h1
    exact (gaussianSample_xStar_indep μ).comp measurable_id hF
  have hD1_eq : ∀ N : ℕ,
      lemma4D1 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ) = ((N : ℝ) + 1)⁻¹ := fun N ↦ by
    rw [lemma4D1_def, Fin.sum_univ_two]
    simp only [Nat.cast_add, Nat.cast_one, Pi.zero_apply, dotProduct_zero, add_zero, inv_one]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
    ring
  have hD2_eq : ∀ N : ℕ,
      lemma4D2 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ) = ((N : ℝ) + 1)⁻¹ := fun N ↦ by
    rw [lemma4D2_def]
    simp only [Fin.sum_univ_two, Nat.cast_add, Nat.cast_one, Pi.zero_apply, Matrix.vecMulVec_zero,
      smul_zero, add_zero, inv_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat]
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    field_simp [hpos.ne']
    ring
  have hm_tend : ∀ t : Fin 2, Tendsto (fun N : ℕ ↦ (fun N' (_ : Fin 2) ↦ N' + 1) N t) atTop atTop :=
    fun _ ↦ tendsto_add_atTop_nat 1
  have hmc := pi_gaussianReal_mean_cov (0 : Fin 2 → ℝ)
  have hgram_prob : ∀ q : Fin 2 × Fin 2 × Fin 2,
      TendstoInMeasure P
        (fun (N : ℕ) ω ↦ (((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N q.1 ω)) q.2.1 q.2.2)
        atTop (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) q.2.1 q.2.2) := fun q ↦ by
    have h := tendstoInMeasure_inv_smul_gramMatrix_entry (m := fun N _ ↦ N + 1) hm_tend
      (fun _ j ↦ hmc.1 j) (fun _ j ↦ hmc.2.1 j) (fun _ j k ↦ hmc.2.2 j k) hlaw hindep
      q.1 q.2.1 q.2.2
    simpa [μ] using h
  have hx_ne0_ae : ∀ᵐ ω ∂P, xStar ω ≠ 0 := by
    have hzero : P {ω | xStar ω = 0} = 0 := by
      rw [show {ω | xStar ω = 0} = xStar ⁻¹' {(0 : Fin 2 → ℝ)} from rfl,
        ← Measure.map_apply measurable_snd (measurableSet_singleton 0), hx_law.map_eq]
      have hset : {(0 : Fin 2 → ℝ)} = Set.univ.pi fun _ : Fin 2 ↦ ({0} : Set ℝ) := by
        ext x
        simp [funext_iff]
      rw [gaussianProd_def, hset, Measure.pi_pi]
      have hg0 : gaussianReal (0 : ℝ) 1 {0} = 0 := by
        rw [ProbabilityTheory.gaussianReal_apply 0 one_ne_zero {0},
          Measure.restrict_eq_zero.mpr Real.volume_singleton, lintegral_zero_measure]
      simp only [Pi.zero_apply, hg0, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      norm_num
    exact ae_iff.mpr (by simpa using hzero)
  have hI_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
    simpa using posDef_one_add_sum_smul_vecMulVec (K := 1) (p := 2)
      (c := fun _ ↦ (0 : ℝ)) (fun _ ↦ le_rfl) (fun _ ↦ 0)
  let mat : (Fin 2 × Fin 2 × Fin 2 → ℝ) → Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
    fun y t ↦ Matrix.of fun j k ↦ y (t, j, k)
  let y₀ : Fin 2 × Fin 2 × Fin 2 → ℝ := fun q ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) q.2.1 q.2.2
  have hmat_t : ∀ t : Fin 2, mat y₀ t = 1 := fun _ ↦ by ext j k; rfl
  have hmatM : (1 / 2 : ℝ) • mat y₀ 0 + (1 / 2 : ℝ) • mat y₀ 1 = 1 := by
    rw [hmat_t 0]
    ext j k
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> ring
  have hmat_cont : ∀ t : Fin 2, Continuous (fun y : Fin 2 × Fin 2 × Fin 2 → ℝ ↦ mat y t) :=
    fun t ↦ continuous_matrix fun j k ↦ continuous_apply (t, j, k)
  have hquad_tend : ∀ (x : Fin 2 → ℝ) {F : (Fin 2 × Fin 2 × Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ},
      Tendsto F (𝓝 y₀) (𝓝 1) →
      Tendsto (fun y ↦ x ⬝ᵥ (F y *ᵥ x)) (𝓝 y₀) (𝓝 (x ⬝ᵥ x)) := fun x F hF ↦ by
    have hq : Continuous (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ x ⬝ᵥ (M *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    have hlim : Tendsto (fun y ↦ x ⬝ᵥ (F y *ᵥ x)) (𝓝 y₀)
        (𝓝 (x ⬝ᵥ ((1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x))) :=
      (hq.continuousAt.tendsto).comp hF
    simpa only [Matrix.one_mulVec] using hlim
  let Y : ℕ → Ω → Fin 2 × Fin 2 × Fin 2 → ℝ := fun (N : ℕ) ω q ↦
    (((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N q.1 ω)) q.2.1 q.2.2
  have hX_meas : ∀ N t, Measurable (fun ω ↦ X N t ω) := fun N t ↦
    Matrix.measurable_iff.mpr fun i j ↦ by
      dsimp only [X, Matrix.of_apply]
      exact (measurable_pi_apply j).comp ((measurable_pi_apply t).comp
        ((measurable_pi_apply (i : ℕ)).comp measurable_fst))
  have hcond_meas : ∀ (M : Ω → Matrix (Fin 2) (Fin 2) ℝ),
      Measurable M → Measurable (fun ω ↦ xStar ω ⬝ᵥ ((M ω)⁻¹ *ᵥ xStar ω)) := by
    intro M hM
    have hinv_m : Measurable (fun ω ↦ (M ω)⁻¹) := TauCeti.measurable_matrix_inv.comp hM
    simp only [dotProduct, Matrix.mulVec]
    refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
    refine ((measurable_pi_apply j).comp measurable_snd).mul ?_
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    exact ((Matrix.measurable_apply (i := j) (j := k)).comp hinv_m).mul
      ((measurable_pi_apply k).comp measurable_snd)
  have hG_meas : ∀ N (t : Fin 2), Measurable (fun ω ↦ mat (Y N ω) t) := fun N t ↦ by
    have hgm : Measurable (fun ω ↦ ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω)) :=
      (measurable_gram.comp (hX_meas N t)).const_smul ((N : ℝ) + 1)⁻¹
    have heq : (fun ω ↦ mat (Y N ω) t) =
        fun ω ↦ ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω) := by
      ext ω j k
      rfl
    rwa [heq]
  have hG0 : ∀ N ω, mat (Y N ω) 0 = ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N 0 ω) :=
    fun _ _ ↦ by ext j k; rfl
  have hG1 : ∀ N ω, mat (Y N ω) 1 = ((N : ℝ) + 1)⁻¹ • ProbabilityTheory.gramMatrix (X N 1 ω) :=
    fun _ _ ↦ by ext j k; rfl
  let g₁ : (Fin 2 × Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun y x ↦
    ((x ⬝ᵥ ((mat y 0)⁻¹ *ᵥ x))⁻¹ + (x ⬝ᵥ ((mat y 1)⁻¹ *ᵥ x))⁻¹)⁻¹
  have hg₁_cont : ∀ᵐ ω ∂P, ContinuousAt (fun y ↦ g₁ y (xStar ω)) y₀ := by
    refine hx_ne0_ae.mono fun ω hx ↦ ?_
    have hxx : 0 < xStar ω ⬝ᵥ xStar ω := by
      simpa using hI_pd.dotProduct_mulVec_pos hx
    have hinv0 : Tendsto (fun y ↦ (mat y 0)⁻¹) (𝓝 y₀) (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      simpa only [inv_one] using hI_pd.tendsto_inv
        (by rw [← hmat_t 0]; exact (hmat_cont 0).continuousAt)
    have hinv1 : Tendsto (fun y ↦ (mat y 1)⁻¹) (𝓝 y₀) (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      simpa only [inv_one] using hI_pd.tendsto_inv
        (by rw [← hmat_t 1]; exact (hmat_cont 1).continuousAt)
    have hden_pos : 0 < (xStar ω ⬝ᵥ xStar ω)⁻¹ + (xStar ω ⬝ᵥ xStar ω)⁻¹ := by positivity
    have ht_inv := (((hquad_tend (xStar ω) hinv0).inv₀ hxx.ne').add
      ((hquad_tend (xStar ω) hinv1).inv₀ hxx.ne')).inv₀ hden_pos.ne'
    have hval0 : ((xStar ω ⬝ᵥ ((mat y₀ 0)⁻¹ *ᵥ xStar ω))⁻¹ +
        (xStar ω ⬝ᵥ ((mat y₀ 1)⁻¹ *ᵥ xStar ω))⁻¹)⁻¹ =
        ((xStar ω ⬝ᵥ xStar ω)⁻¹ + (xStar ω ⬝ᵥ xStar ω)⁻¹)⁻¹ := by
      rw [hmat_t 0, inv_one, Matrix.one_mulVec]
    rw [ContinuousAt]
    dsimp only [g₁]
    rw [hval0]
    exact ht_inv
  have hg₁_meas : ∀ N, AEMeasurable (fun ω ↦ g₁ (Y N ω) (xStar ω)) P := fun N ↦
    (((hcond_meas _ (hG_meas N 0)).inv).add ((hcond_meas _ (hG_meas N 1)).inv)).inv.aemeasurable
  have hlim_ens : TendstoInMeasure P
      (fun N ω ↦ ensembleOptCondVar (X N · ω) (xStar ω) /
        lemma4D1 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ))
      atTop (fun ω ↦ (xStar ω ⬝ᵥ xStar ω) / 2) := by
    have hlim := tendstoInMeasure_of_continuousAt_pi_with_rv hgram_prob hg₁_cont hg₁_meas
    refine hlim.congr (fun N ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · have hm_inv : (((N : ℝ) + 1)⁻¹)⁻¹ = (N : ℝ) + 1 := inv_inv _
      dsimp only [g₁]
      rw [hD1_eq, div_inv_eq_mul, hG0, hG1, inv_real_smul_eq, inv_real_smul_eq, hm_inv,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        ensembleOptCondVar_def, Fin.sum_univ_two]
      simp_rw [clusterCondVar_def]
      set u₀ : ℝ := xStar ω ⬝ᵥ ((ProbabilityTheory.gramMatrix (X N 0 ω))⁻¹ *ᵥ xStar ω)
      set u₁ : ℝ := xStar ω ⬝ᵥ ((ProbabilityTheory.gramMatrix (X N 1 ω))⁻¹ *ᵥ xStar ω)
      have hfac : (((N : ℝ) + 1) * u₀)⁻¹ + (((N : ℝ) + 1) * u₁)⁻¹ =
          ((N : ℝ) + 1)⁻¹ * (u₀⁻¹ + u₁⁻¹) := by
        rw [mul_inv, mul_inv]
        ring
      rw [hfac, mul_inv, inv_inv, mul_comm _ ((N : ℝ) + 1)]
    · dsimp only [g₁]
      rw [hmat_t 0, inv_one, Matrix.one_mulVec]
      by_cases hd : xStar ω ⬝ᵥ xStar ω = 0
      · simp [hd]
      · field_simp [hd]
        ring
  let g₂ : (Fin 2 × Fin 2 × Fin 2 → ℝ) → (Fin 2 → ℝ) → ℝ := fun y x ↦
    (1 / 2 : ℝ) * (x ⬝ᵥ (((1 / 2 : ℝ) • mat y 0 + (1 / 2 : ℝ) • mat y 1)⁻¹ *ᵥ x))
  have hg₂_cont : ∀ᵐ ω ∂P, ContinuousAt (fun y ↦ g₂ y (xStar ω)) y₀ := by
    refine .of_forall fun ω ↦ ?_
    have hinvM : Tendsto (fun y ↦ ((1 / 2 : ℝ) • mat y 0 + (1 / 2 : ℝ) • mat y 1)⁻¹)
        (𝓝 y₀) (𝓝 (1 : Matrix (Fin 2) (Fin 2) ℝ)) := by
      have hM : Tendsto (fun y ↦ (1 / 2 : ℝ) • mat y 0 + (1 / 2 : ℝ) • mat y 1) (𝓝 y₀) (𝓝 1) := by
        rw [← hmatM]
        exact (((hmat_cont 0).const_smul (1 / 2 : ℝ)).add
          ((hmat_cont 1).const_smul (1 / 2 : ℝ))).continuousAt
      simpa only [inv_one] using hI_pd.tendsto_inv hM
    have ht := (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (hquad_tend (xStar ω) hinvM)
    have hval0 : (1 / 2 : ℝ) *
        (xStar ω ⬝ᵥ (((1 / 2 : ℝ) • mat y₀ 0 + (1 / 2 : ℝ) • mat y₀ 1)⁻¹ *ᵥ xStar ω)) =
        (1 / 2 : ℝ) * (xStar ω ⬝ᵥ xStar ω) := by
      rw [hmatM, inv_one, Matrix.one_mulVec]
    rw [ContinuousAt]
    dsimp only [g₂]
    rw [hval0]
    exact ht
  have hg₂_meas : ∀ N, AEMeasurable (fun ω ↦ g₂ (Y N ω) (xStar ω)) P := fun N ↦ by
    have hGM : Measurable (fun ω ↦ (1 / 2 : ℝ) • mat (Y N ω) 0 + (1 / 2 : ℝ) • mat (Y N ω) 1) := by
      rw [Matrix.measurable_iff]
      intro j k
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      exact (((Matrix.measurable_apply (i := j) (j := k)).comp (hG_meas N 0)).const_mul _).add
        (((Matrix.measurable_apply (i := j) (j := k)).comp (hG_meas N 1)).const_mul _)
    exact ((hcond_meas _ hGM).const_mul (1 / 2 : ℝ)).aemeasurable
  have hlim_mer : TendstoInMeasure P
      (fun N ω ↦ mergedCondVar (X N · ω) (xStar ω) /
        lemma4D2 (fun _ : Fin 2 ↦ N + 1) (0 : Fin 2 → Fin 2 → ℝ))
      atTop (fun ω ↦ (xStar ω ⬝ᵥ xStar ω) / 2) := by
    have hlim := tendstoInMeasure_of_continuousAt_pi_with_rv hgram_prob hg₂_cont hg₂_meas
    refine hlim.congr (fun N ↦ .of_forall fun ω ↦ ?_) (.of_forall fun ω ↦ ?_)
    · have h2m_inv : ((2 * ((N : ℝ) + 1))⁻¹)⁻¹ = 2 * ((N : ℝ) + 1) := inv_inv _
      have hGM : (1 / 2 : ℝ) • mat (Y N ω) 0 + (1 / 2 : ℝ) • mat (Y N ω) 1 =
          (2 * ((N : ℝ) + 1))⁻¹ • ∑ t : Fin 2, ProbabilityTheory.gramMatrix (X N t ω) := by
        rw [hG0, hG1, Fin.sum_univ_two, smul_add, smul_smul, smul_smul]
        have hsc : (1 / 2 : ℝ) * ((N : ℝ) + 1)⁻¹ = (2 * ((N : ℝ) + 1))⁻¹ := by
          rw [mul_inv, one_div]
        rw [hsc]
      dsimp only [g₂]
      rw [hD2_eq, div_inv_eq_mul, hGM, inv_real_smul_eq, h2m_inv,
        Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mergedCondVar_def]
      ring
    · dsimp only [g₂]
      rw [hmatM, inv_one, Matrix.one_mulVec]
      ring
  have hpos_prob : 0 < P.real {ω | (1 / 2 : ℝ) ≤ |(xStar ω ⬝ᵥ xStar ω) / 2 - 1|} := by
    let U : Set (Fin 2 → ℝ) := {x | (1 / 2 : ℝ) < |(x ⬝ᵥ x) / 2 - 1|}
    have hdot_cont : Continuous (fun x : Fin 2 → ℝ ↦ x ⬝ᵥ x) := by
      simp only [dotProduct]
      fun_prop
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const (((hdot_cont.div_const 2).sub continuous_const).abs)
    have h0 : (0 : Fin 2 → ℝ) ∈ U := by
      dsimp only [U, Set.mem_ofPred_eq]
      norm_num
    have hU_pos : 0 < P.real {ω | xStar ω ∈ U} :=
      gaussianProd_open_pos_measure μ hU_open ⟨0, h0⟩
    refine hU_pos.trans_le
      (measureReal_mono fun ω (hω : (1 / 2 : ℝ) < |(xStar ω ⬝ᵥ xStar ω) / 2 - 1|) ↦ ?_)
    exact le_of_lt hω
  have hnot_one : ∀ {f : ℕ → Ω → ℝ},
      TendstoInMeasure P f atTop (fun ω ↦ (xStar ω ⬝ᵥ xStar ω) / 2) →
      ¬ TendstoInMeasure P f atTop (fun _ ↦ 1) := fun hlim h1 ↦ by
    have hae := tendstoInMeasure_ae_unique hlim h1
    have hnull : P {ω | (1 / 2 : ℝ) ≤ |(xStar ω ⬝ᵥ xStar ω) / 2 - 1|} = 0 := by
      refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp hae)
      intro heq
      dsimp only [Set.mem_ofPred_eq] at hω heq
      rw [heq, sub_self, abs_zero] at hω
      linarith
    have h0 : P.real {ω | (1 / 2 : ℝ) ≤ |(xStar ω ⬝ᵥ xStar ω) / 2 - 1|} = 0 := by
      rw [Measure.real, hnull, ENNReal.toReal_zero]
    linarith
  exact ⟨Ω, inferInstance, P, inferInstance, X, xStar, hlaw, hindep_joint, hindep,
    hx_law, hx_indep, hlim_ens, hlim_mer, hpos_prob, hnot_one hlim_ens, hnot_one hlim_mer⟩

end Lemma4

/-! ### 4. Lemma 5: Two-Cluster Closed Forms and Paper `s₂` Discrepancy -/

section Lemma5

/-- Closed-form asymptotic ensemble variance `s_1` for `K = 2` from Lemma 5
(`main.tex:672--688`). -/
@[nolint defsWithUnderscore]
def twoClusterS1 (p : ℕ) (l₁ l₂ : ℝ) (μ₁ μ₂ : Fin p → ℝ) (n : ℝ) : ℝ :=
  n⁻¹ * (((p : ℝ) - 1) +
    (((p : ℝ) - 1) * (1 + l₂ * (μ₁ ⬝ᵥ μ₁) + l₁ * (μ₂ ⬝ᵥ μ₂)) + 1) /
      (((p : ℝ) - 1) * (1 + μ₁ ⬝ᵥ μ₁) * (1 + μ₂ ⬝ᵥ μ₂) +
        1 + l₁ * (μ₁ ⬝ᵥ μ₁) + l₂ * (μ₂ ⬝ᵥ μ₂)))

lemma twoClusterS1_def (p : ℕ) (l₁ l₂ : ℝ) (μ₁ μ₂ : Fin p → ℝ) (n : ℝ) :
    twoClusterS1 p l₁ l₂ μ₁ μ₂ n =
      n⁻¹ * (((p : ℝ) - 1) +
        (((p : ℝ) - 1) * (1 + l₂ * (μ₁ ⬝ᵥ μ₁) + l₁ * (μ₂ ⬝ᵥ μ₂)) + 1) /
          (((p : ℝ) - 1) * (1 + μ₁ ⬝ᵥ μ₁) * (1 + μ₂ ⬝ᵥ μ₂) +
            1 + l₁ * (μ₁ ⬝ᵥ μ₁) + l₂ * (μ₂ ⬝ᵥ μ₂))) := by rfl

/-- Repaired closed-form asymptotic merged variance `s_2` for `K = 2` from Lemma 5
(`main.tex:672--688`), replacing the rank-one trace errors `(μ₂ᵀ μ₂)(μ₁ᵀ μ₁)` and
`(μ₁ᵀ μ₁)²` in `twoClusterS2Paper` with `(μ₁ᵀ μ₂)²` and `(μ₁ᵀ μ₁)(μ₁ᵀ μ₂)²`. -/
@[nolint defsWithUnderscore]
def twoClusterS2Repaired (p : ℕ) (l₁ l₂ : ℝ) (μ₁ μ₂ : Fin p → ℝ) (n : ℝ) : ℝ :=
  let a₁ := μ₁ ⬝ᵥ μ₁
  let a₂ := μ₂ ⬝ᵥ μ₂
  let c := μ₁ ⬝ᵥ μ₂
  let d₁ := 1 + l₁ * a₁
  let num := l₂ * a₂ - (2 * l₁ * l₂ / d₁) * c ^ 2 + (l₂ * l₁ ^ 2 / d₁ ^ 2) * a₁ * c ^ 2
  let den := 1 + l₂ * a₂ - (l₁ * l₂ / d₁) * c ^ 2
  n⁻¹ * ((p : ℝ) - l₁ * a₁ / d₁ - num / den)

lemma twoClusterS2Repaired_def (p : ℕ) (l₁ l₂ : ℝ) (μ₁ μ₂ : Fin p → ℝ) (n : ℝ) :
    twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ n =
      n⁻¹ * ((p : ℝ) - l₁ * (μ₁ ⬝ᵥ μ₁) / (1 + l₁ * (μ₁ ⬝ᵥ μ₁)) -
        (l₂ * (μ₂ ⬝ᵥ μ₂) -
            (2 * l₁ * l₂ / (1 + l₁ * (μ₁ ⬝ᵥ μ₁))) * (μ₁ ⬝ᵥ μ₂) ^ 2 +
            (l₂ * l₁ ^ 2 / (1 + l₁ * (μ₁ ⬝ᵥ μ₁)) ^ 2) * (μ₁ ⬝ᵥ μ₁) * (μ₁ ⬝ᵥ μ₂) ^ 2) /
          (1 + l₂ * (μ₂ ⬝ᵥ μ₂) -
            (l₁ * l₂ / (1 + l₁ * (μ₁ ⬝ᵥ μ₁))) * (μ₁ ⬝ᵥ μ₂) ^ 2)) := by rfl

/-- Literal `s_2` formula printed in Lemma 5 (`main.tex:672--688`) of the source paper
(containing the two rank-one trace typos `(μ₂ᵀ μ₂)(μ₁ᵀ μ₁)` and `(μ₁ᵀ μ₁)²`). -/
@[nolint defsWithUnderscore]
def twoClusterS2Paper (p : ℕ) (l₁ l₂ : ℝ) (μ₁ μ₂ : Fin p → ℝ) (n : ℝ) : ℝ :=
  let a₁ := μ₁ ⬝ᵥ μ₁
  let a₂ := μ₂ ⬝ᵥ μ₂
  let c := μ₁ ⬝ᵥ μ₂
  let d₁ := 1 + l₁ * a₁
  let num := l₂ * a₂ - (2 * l₁ * l₂ / d₁) * a₂ * a₁ + (l₂ * l₁ ^ 2 / d₁ ^ 2) * a₁ ^ 2
  let den := 1 + l₂ * a₂ - (l₁ * l₂ / d₁) * c ^ 2
  n⁻¹ * ((p : ℝ) - l₁ * a₁ / d₁ - num / den)

lemma twoClusterS2Paper_def (p : ℕ) (l₁ l₂ : ℝ) (μ₁ μ₂ : Fin p → ℝ) (n : ℝ) :
    twoClusterS2Paper p l₁ l₂ μ₁ μ₂ n =
      n⁻¹ * ((p : ℝ) - l₁ * (μ₁ ⬝ᵥ μ₁) / (1 + l₁ * (μ₁ ⬝ᵥ μ₁)) -
        (l₂ * (μ₂ ⬝ᵥ μ₂) -
            (2 * l₁ * l₂ / (1 + l₁ * (μ₁ ⬝ᵥ μ₁))) * (μ₂ ⬝ᵥ μ₂) * (μ₁ ⬝ᵥ μ₁) +
            (l₂ * l₁ ^ 2 / (1 + l₁ * (μ₁ ⬝ᵥ μ₁)) ^ 2) * (μ₁ ⬝ᵥ μ₁) ^ 2) /
          (1 + l₂ * (μ₂ ⬝ᵥ μ₂) -
            (l₁ * l₂ / (1 + l₁ * (μ₁ ⬝ᵥ μ₁))) * (μ₁ ⬝ᵥ μ₂) ^ 2)) := by rfl

/-- Exact algebraic equivalence between the `K = 2` ensemble limit and `twoClusterS1`. -/
theorem twoCluster_ensemble_limit_eq_s1 {p : ℕ} (hp : 0 < p) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁)
    (hl₂ : 0 < l₂) (hl_sum : l₁ + l₂ = 1) (μ₁ μ₂ : Fin p → ℝ) :
    (l₁ * ((1 + Matrix.vecMulVec μ₁ μ₁)⁻¹.trace)⁻¹ +
        l₂ * ((1 + Matrix.vecMulVec μ₂ μ₂)⁻¹.trace)⁻¹)⁻¹ =
      twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 := by
  rw [trace_inv_one_add_vecMulVec, trace_inv_one_add_vecMulVec, twoClusterS1_def]
  set a₁ : ℝ := μ₁ ⬝ᵥ μ₁
  set a₂ : ℝ := μ₂ ⬝ᵥ μ₂
  have ha₁ : 0 ≤ a₁ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (μ₁ i)
  have ha₂ : 0 ≤ a₂ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (μ₂ i)
  have hp1 : (0 : ℝ) ≤ (p : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have h1a₁ : 0 < 1 + a₁ := by linarith
  have h1a₂ : 0 < 1 + a₂ := by linarith
  have ht₁ : 0 < ((p : ℝ) - 1) + (1 + a₁)⁻¹ := by positivity
  have ht₂ : 0 < ((p : ℝ) - 1) + (1 + a₂)⁻¹ := by positivity
  have hsum_pos : 0 < l₁ * (((p : ℝ) - 1) + (1 + a₁)⁻¹)⁻¹ +
      l₂ * (((p : ℝ) - 1) + (1 + a₂)⁻¹)⁻¹ :=
    add_pos (mul_pos hl₁ (inv_pos.mpr ht₁)) (mul_pos hl₂ (inv_pos.mpr ht₂))
  have hden_pos : 0 < ((p : ℝ) - 1) * (1 + a₁) * (1 + a₂) + 1 + l₁ * a₁ + l₂ * a₂ := by
    positivity
  have hsub : l₂ = 1 - l₁ := by linarith
  subst hsub
  field_simp [h1a₁.ne', h1a₂.ne', ht₁.ne', ht₂.ne', hsum_pos.ne', hden_pos.ne']
  ring

/-- Exact closed-form evaluation of `tr((I + l₁ μ₁ μ₁ᵀ + l₂ μ₂ μ₂ᵀ)⁻¹)` via two applications
of the Sherman--Morrison formula (`Matrix.inv_add_vecMulVec`). -/
theorem twoCluster_merged_limit_eq_s2Repaired {p : ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (μ₁ μ₂ : Fin p → ℝ) :
    (1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂)⁻¹.trace =
      twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 := by
  set a₁ : ℝ := μ₁ ⬝ᵥ μ₁
  set a₂ : ℝ := μ₂ ⬝ᵥ μ₂
  set c : ℝ := μ₁ ⬝ᵥ μ₂
  set d₁ : ℝ := 1 + l₁ * a₁
  have ha₁ : 0 ≤ a₁ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (μ₁ i)
  have hd₁ : 0 < d₁ := by dsimp [d₁]; nlinarith
  have hsmul1 : l₁ • Matrix.vecMulVec μ₁ μ₁ = Matrix.vecMulVec (l₁ • μ₁) μ₁ := by
    ext j k
    simp [Matrix.vecMulVec_apply, mul_assoc]
  have hsmul2 : l₂ • Matrix.vecMulVec μ₂ μ₂ = Matrix.vecMulVec (l₂ • μ₂) μ₂ := by
    ext j k
    simp [Matrix.vecMulVec_apply, mul_assoc]
  set B₁ : Matrix (Fin p) (Fin p) ℝ := 1 + l₁ • Matrix.vecMulVec μ₁ μ₁
  set B₂ : Matrix (Fin p) (Fin p) ℝ := B₁ + l₂ • Matrix.vecMulVec μ₂ μ₂
  have hB₁_eq : B₁ = 1 + ∑ _t : Fin 1, l₁ • Matrix.vecMulVec μ₁ μ₁ := by simp [B₁]
  have hB₁_pd : B₁.PosDef := by
    rw [hB₁_eq]
    exact posDef_one_add_sum_smul_vecMulVec (K := 1) (c := fun _ ↦ l₁) (fun _ ↦ hl₁) (fun _ ↦ μ₁)
  have hB₂_eq : B₂ = 1 + ∑ t : Fin 2, ![l₁, l₂] t •
      Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t) := by
    simp only [B₂, B₁, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  have hB₂_pd : B₂.PosDef := by
    rw [hB₂_eq]
    refine posDef_one_add_sum_smul_vecMulVec (K := 2) (c := ![l₁, l₂]) (fun t ↦ ?_) ![μ₁, μ₂]
    fin_cases t <;> assumption
  have hB₁_unit : IsUnit B₁ :=
    (Matrix.isUnit_iff_isUnit_det B₁).mpr (isUnit_iff_ne_zero.mpr hB₁_pd.det_pos.ne')
  have hB₂_unit : IsUnit B₂ :=
    (Matrix.isUnit_iff_isUnit_det B₂).mpr (isUnit_iff_ne_zero.mpr hB₂_pd.det_pos.ne')
  have hd₁_eq : (1 : ℝ) + μ₁ ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ (l₁ • μ₁)) = d₁ := by
    simp [d₁, dotProduct_smul, smul_eq_mul, a₁]
  have hd₁_unit : IsUnit (1 + μ₁ ⬝ᵥ ((1 : Matrix (Fin p) (Fin p) ℝ)⁻¹ *ᵥ (l₁ • μ₁))) := by
    rw [hd₁_eq]
    exact isUnit_iff_ne_zero.mpr hd₁.ne'
  have hB₁_inv : B₁⁻¹ = 1 - (l₁ / d₁) • Matrix.vecMulVec μ₁ μ₁ := by
    have hsm := Matrix.inv_add_vecMulVec (1 : Matrix (Fin p) (Fin p) ℝ) isUnit_one (l₁ • μ₁) μ₁
      hd₁_unit
    rw [← hsmul1] at hsm
    change B₁⁻¹ = _ at hsm
    rw [hd₁_eq, Ring.inverse_eq_inv', inv_one] at hsm
    rw [hsm]
    ext j k
    simp [Matrix.vecMulVec_apply, div_eq_mul_inv]
    ring
  have hd₂_unit : IsUnit (1 + μ₂ ⬝ᵥ (B₁⁻¹ *ᵥ (l₂ • μ₂))) := by
    refine (Matrix.isUnit_add_vecMulVec_iff B₁ hB₁_unit (l₂ • μ₂) μ₂).mp ?_
    rwa [← hsmul2]
  have hB₂_inv := Matrix.inv_add_vecMulVec B₁ hB₁_unit (l₂ • μ₂) μ₂ hd₂_unit
  rw [← hsmul2] at hB₂_inv
  change B₂⁻¹ = _ at hB₂_inv
  have hv_symm : (Matrix.vecMulVec μ₁ μ₁)ᵀ = Matrix.vecMulVec μ₁ μ₁ := by
    ext j k
    simp [Matrix.vecMulVec_apply, mul_comm]
  have hB₁_symm : B₁⁻¹ᵀ = B₁⁻¹ := by
    rw [hB₁_inv, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul, hv_symm]
  have hB₁_mul_μ₂ : B₁⁻¹ *ᵥ μ₂ = μ₂ - (l₁ * c / d₁) • μ₁ := by
    rw [hB₁_inv, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.vecMulVec_apply,
      dotProduct]
    have hsum : (∑ i : Fin p, μ₁ j * μ₁ i * μ₂ i) = μ₁ j * c := by
      simp_rw [mul_assoc, ← Finset.mul_sum, c, dotProduct]
    rw [hsum]
    ring
  have hrow_μ₂ : μ₂ ᵥ* B₁⁻¹ = B₁⁻¹ *ᵥ μ₂ := by
    rw [← Matrix.mulVec_transpose, hB₁_symm]
  have hd₂_eq : 1 + μ₂ ⬝ᵥ (B₁⁻¹ *ᵥ (l₂ • μ₂)) = 1 + l₂ * a₂ - (l₁ * l₂ / d₁) * c ^ 2 := by
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, hB₁_mul_μ₂, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
    simp only [a₂, c, dotProduct_comm μ₂ μ₁]
    ring
  have htr_B₁ : B₁⁻¹.trace = (p : ℝ) - l₁ * a₁ / d₁ := by
    rw [hB₁_inv, Matrix.trace_sub, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul,
      Fintype.card_fin]
    have htr_v : (Matrix.vecMulVec μ₁ μ₁).trace = a₁ := rfl
    rw [htr_v]
    ring
  have htr_v₂ : (Matrix.vecMulVec (B₁⁻¹ *ᵥ (l₂ • μ₂)) (μ₂ ᵥ* B₁⁻¹)).trace =
      l₂ * a₂ - (2 * l₁ * l₂ / d₁) * c ^ 2 + (l₂ * l₁ ^ 2 / d₁ ^ 2) * a₁ * c ^ 2 := by
    have htr0 : (Matrix.vecMulVec (B₁⁻¹ *ᵥ (l₂ • μ₂)) (μ₂ ᵥ* B₁⁻¹)).trace =
        (B₁⁻¹ *ᵥ (l₂ • μ₂)) ⬝ᵥ (μ₂ ᵥ* B₁⁻¹) := rfl
    rw [htr0, Matrix.mulVec_smul, hrow_μ₂, hB₁_mul_μ₂]
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      a₁, a₂, c, dotProduct_comm μ₂ μ₁]
    field_simp [hd₁.ne']
    ring
  change B₂⁻¹.trace = twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1
  rw [hB₂_inv, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Ring.inverse_eq_inv',
    htr_B₁, hd₂_eq, htr_v₂, twoClusterS2Repaired_def]
  simp [a₁, a₂, c, d₁, div_eq_mul_inv, mul_comm]

lemma twoClusterS1_pos {p : ℕ} (hp : 0 < p) {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hl_sum : l₁ + l₂ = 1) (μ₁ μ₂ : Fin p → ℝ) :
    0 < twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 := by
  rw [← twoCluster_ensemble_limit_eq_s1 hp hl₁ hl₂ hl_sum μ₁ μ₂, inv_pos]
  exact add_pos
    (mul_pos hl₁ (inv_pos.mpr (posDef_trace_pos hp (posDef_one_add_vecMulVec μ₁).inv)))
    (mul_pos hl₂ (inv_pos.mpr (posDef_trace_pos hp (posDef_one_add_vecMulVec μ₂).inv)))

lemma twoClusterS2Repaired_pos {p : ℕ} (hp : 0 < p) {l₁ l₂ : ℝ} (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂)
    (μ₁ μ₂ : Fin p → ℝ) :
    0 < twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 := by
  rw [← twoCluster_merged_limit_eq_s2Repaired hl₁ hl₂ μ₁ μ₂]
  have hB_eq : 1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂ =
      1 + ∑ t : Fin 2, ![l₁, l₂] t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t) := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    abel
  rw [hB_eq]
  refine posDef_trace_pos hp (posDef_one_add_sum_smul_vecMulVec (c := ![l₁, l₂]) (fun t ↦ ?_)
    ![μ₁, μ₂]).inv
  fin_cases t <;> assumption

/-- **Lemma 5(i) (`main.tex:672--688`)**: for `K = 2` and `0 < p`,
`ensembleAvgCondVar / twoClusterS1 →_P 1`. -/
theorem fixedDim_twoCluster_ensembleAvgCondVar_ratio_tendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} (hp : 0 < p)
    {m : ℕ → Fin 2 → ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hn : Tendsto (fun N ↦ m N 0 + m N 1) atTop atTop)
    (hprop₀ : Tendsto (fun N ↦ (m N 0 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₁))
    (hprop₁ : Tendsto (fun N ↦ (m N 1 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₂))
    {ν : Fin 2 → Measure (Fin p → ℝ)} {μ₁ μ₂ : Fin p → ℝ}
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = ![μ₁, μ₂] t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin 2, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) :
    TendstoInMeasure P
      (fun N ω ↦ ensembleAvgCondVar (X N · ω) /
        twoClusterS1 p l₁ l₂ μ₁ μ₂ ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (fun _ ↦ 1) := by
  let l : Fin 2 → ℝ := ![l₁, l₂]
  have hl : ∀ t : Fin 2, 0 < l t := fun t ↦ by fin_cases t <;> assumption
  have hn' : Tendsto (fun N ↦ ∑ t : Fin 2, m N t) atTop atTop := by
    simpa only [Fin.sum_univ_two] using hn
  have hprop : ∀ t : Fin 2,
      Tendsto (fun N ↦ (m N t : ℝ) / (∑ s : Fin 2, (m N s : ℝ))) atTop (𝓝 (l t)) := fun t ↦ by
    fin_cases t
    · simpa [l, Fin.sum_univ_two] using hprop₀
    · simpa [l, Fin.sum_univ_two] using hprop₁
  obtain ⟨_, hl_sum⟩ := tendsto_cluster_sizes hl hn' hprop
  have hl_sum' : l₁ + l₂ = 1 := by simpa [l, Fin.sum_univ_two] using hl_sum
  have hs₁_pos : 0 < twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 := twoClusterS1_pos hp hl₁ hl₂ hl_sum' μ₁ μ₂
  have hnum := tendstoInMeasure_mul_ensembleAvgCondVar (by decide : 0 < 2) hp hl hn' hprop
    hmem hmean hcov hlaw hindep
  have hlim_eq :
      (∑ t : Fin 2, l t * ((1 + Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t))⁻¹.trace)⁻¹)⁻¹ =
      twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 := by
    simpa only [Fin.sum_univ_two, l, Matrix.cons_val_zero, Matrix.cons_val_one] using
      twoCluster_ensemble_limit_eq_s1 hp hl₁ hl₂ hl_sum' μ₁ μ₂
  rw [hlim_eq] at hnum
  have hX_meas : ∀ N t, AEMeasurable (X N t) P := fun N t ↦
    aemeasurable_rows fun i ↦ (hlaw N t i).aemeasurable
  have hnum_s1 : TendstoInMeasure P
      (fun N ω ↦ ((m N 0 : ℝ) + (m N 1 : ℝ)) * ensembleAvgCondVar (X N · ω) /
        twoClusterS1 p l₁ l₂ μ₁ μ₂ 1) atTop (fun _ ↦ 1) := by
    have hden : TendstoInMeasure P (fun _ _ ↦ twoClusterS1 p l₁ l₂ μ₁ μ₂ 1) atTop
        (fun _ ↦ twoClusterS1 p l₁ l₂ μ₁ μ₂ 1) :=
      tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (.of_forall fun _ ↦ tendsto_const_nhds)
    have hq := tendstoInMeasure_div_const hs₁_pos.ne' hnum hden
      (fun N ↦ by
        simpa only [Fin.sum_univ_two, Nat.cast_add] using
          (aemeasurable_ensembleAvgCondVar (hX_meas N)).const_mul _)
      (fun _ ↦ aestronglyMeasurable_const.aemeasurable)
    simpa [div_self hs₁_pos.ne'] using hq
  refine hnum_s1.congr' ((hn.eventually_ge_atTop 1).mono fun N hN ↦ .of_forall fun ω ↦ ?_)
    EventuallyEq.rfl
  have hs_scale : twoClusterS1 p l₁ l₂ μ₁ μ₂ ((m N 0 : ℝ) + (m N 1 : ℝ)) =
      ((m N 0 : ℝ) + (m N 1 : ℝ))⁻¹ * twoClusterS1 p l₁ l₂ μ₁ μ₂ 1 := by
    simp [twoClusterS1_def]
  have hn_pos : (0 : ℝ) < (m N 0 : ℝ) + (m N 1 : ℝ) := by exact_mod_cast hN
  dsimp only
  rw [hs_scale]
  field_simp [hn_pos.ne', hs₁_pos.ne']

/-- **Lemma 5(ii) (`main.tex:672--688`)**: for `K = 2` and `0 < p`,
`mergedAvgCondVar / twoClusterS2Repaired →_P 1`. -/
theorem fixedDim_twoCluster_mergedAvgCondVar_ratio_tendstoInProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ} (hp : 0 < p)
    {m : ℕ → Fin 2 → ℕ} {l₁ l₂ : ℝ} (hl₁ : 0 < l₁) (hl₂ : 0 < l₂)
    (hn : Tendsto (fun N ↦ m N 0 + m N 1) atTop atTop)
    (hprop₀ : Tendsto (fun N ↦ (m N 0 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₁))
    (hprop₁ : Tendsto (fun N ↦ (m N 1 : ℝ) / ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (𝓝 l₂))
    {ν : Fin 2 → Measure (Fin p → ℝ)} {μ₁ μ₂ : Fin p → ℝ}
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = ![μ₁, μ₂] t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin 2, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P) :
    TendstoInMeasure P
      (fun N ω ↦ mergedAvgCondVar (X N · ω) /
        twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ ((m N 0 : ℝ) + (m N 1 : ℝ))) atTop (fun _ ↦ 1) := by
  let l : Fin 2 → ℝ := ![l₁, l₂]
  have hl : ∀ t : Fin 2, 0 < l t := fun t ↦ by fin_cases t <;> assumption
  have hn' : Tendsto (fun N ↦ ∑ t : Fin 2, m N t) atTop atTop := by
    simpa only [Fin.sum_univ_two] using hn
  have hprop : ∀ t : Fin 2,
      Tendsto (fun N ↦ (m N t : ℝ) / (∑ s : Fin 2, (m N s : ℝ))) atTop (𝓝 (l t)) := fun t ↦ by
    fin_cases t
    · simpa [l, Fin.sum_univ_two] using hprop₀
    · simpa [l, Fin.sum_univ_two] using hprop₁
  have hs₂_pos : 0 < twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 :=
    twoClusterS2Repaired_pos hp hl₁.le hl₂.le μ₁ μ₂
  have hnum := tendstoInMeasure_mul_mergedAvgCondVar hl hn' hprop hmem hmean hcov hlaw hindep
  have hlim_eq : (1 + ∑ t : Fin 2, l t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t))⁻¹.trace =
      twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 := by
    have hsum : 1 + ∑ t : Fin 2, l t • Matrix.vecMulVec (![μ₁, μ₂] t) (![μ₁, μ₂] t) =
        1 + l₁ • Matrix.vecMulVec μ₁ μ₁ + l₂ • Matrix.vecMulVec μ₂ μ₂ := by
      simp only [Fin.sum_univ_two, l, Matrix.cons_val_zero, Matrix.cons_val_one]
      abel
    rw [hsum]
    exact twoCluster_merged_limit_eq_s2Repaired hl₁.le hl₂.le μ₁ μ₂
  rw [hlim_eq] at hnum
  have hX_meas : ∀ N t, AEMeasurable (X N t) P := fun N t ↦
    aemeasurable_rows fun i ↦ (hlaw N t i).aemeasurable
  have hnum_s2 : TendstoInMeasure P
      (fun N ω ↦ ((m N 0 : ℝ) + (m N 1 : ℝ)) * mergedAvgCondVar (X N · ω) /
        twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1) atTop (fun _ ↦ 1) := by
    have hden : TendstoInMeasure P (fun _ _ ↦ twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1) atTop
        (fun _ ↦ twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1) :=
      tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (.of_forall fun _ ↦ tendsto_const_nhds)
    have hq := tendstoInMeasure_div_const hs₂_pos.ne' hnum hden
      (fun N ↦ by
        simpa only [Fin.sum_univ_two, Nat.cast_add] using
          (aemeasurable_mergedAvgCondVar (hX_meas N)).const_mul _)
      (fun _ ↦ aestronglyMeasurable_const.aemeasurable)
    simpa [div_self hs₂_pos.ne'] using hq
  refine hnum_s2.congr' ((hn.eventually_ge_atTop 1).mono fun N hN ↦ .of_forall fun ω ↦ ?_)
    EventuallyEq.rfl
  have hs_scale : twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ ((m N 0 : ℝ) + (m N 1 : ℝ)) =
      ((m N 0 : ℝ) + (m N 1 : ℝ))⁻¹ * twoClusterS2Repaired p l₁ l₂ μ₁ μ₂ 1 := by
    simp [twoClusterS2Repaired_def]
  have hn_pos : (0 : ℝ) < (m N 0 : ℝ) + (m N 1 : ℝ) := by exact_mod_cast hN
  dsimp only
  rw [hs_scale]
  field_simp [hn_pos.ne', hs₂_pos.ne']

/-- **Counterexample to Lemma 5 (`main.tex:672--688`) paper formula `s₂`**: for `p = 2`,
`μ₁ = ![1, 0]`, `μ₂ = ![0, 1]`, `l₁ = l₂ = 1/2`, `n = 1`, the true asymptotic trace is `4/3`
(matching `twoClusterS2Repaired`), whereas `twoClusterS2Paper` evaluates to `41/27 ≠ 4/3`. -/
theorem lemma5_paper_s2_counterexample :
    let μ₁ : Fin 2 → ℝ := ![1, 0]
    let μ₂ : Fin 2 → ℝ := ![0, 1]
    (1 + (1 / 2 : ℝ) • Matrix.vecMulVec μ₁ μ₁ +
        (1 / 2 : ℝ) • Matrix.vecMulVec μ₂ μ₂)⁻¹.trace = (4 / 3 : ℝ) ∧
      twoClusterS2Repaired 2 (1 / 2) (1 / 2) μ₁ μ₂ 1 = (4 / 3 : ℝ) ∧
      twoClusterS2Paper 2 (1 / 2) (1 / 2) μ₁ μ₂ 1 = (41 / 27 : ℝ) ∧
      twoClusterS2Paper 2 (1 / 2) (1 / 2) μ₁ μ₂ 1 ≠
        (1 + (1 / 2 : ℝ) • Matrix.vecMulVec μ₁ μ₁ +
          (1 / 2 : ℝ) • Matrix.vecMulVec μ₂ μ₂)⁻¹.trace := by
  dsimp only
  let μ₁ : Fin 2 → ℝ := ![1, 0]
  let μ₂ : Fin 2 → ℝ := ![0, 1]
  have ha₁ : μ₁ ⬝ᵥ μ₁ = 1 := by simp [μ₁, dotProduct]
  have ha₂ : μ₂ ⬝ᵥ μ₂ = 1 := by simp [μ₂, dotProduct]
  have hc : μ₁ ⬝ᵥ μ₂ = 0 := by simp [μ₁, μ₂, dotProduct]
  have hrep : twoClusterS2Repaired 2 (1 / 2) (1 / 2) μ₁ μ₂ 1 = (4 / 3 : ℝ) := by
    rw [twoClusterS2Repaired_def, ha₁, ha₂, hc]
    norm_num
  have htr : (1 + (1 / 2 : ℝ) • Matrix.vecMulVec μ₁ μ₁ +
      (1 / 2 : ℝ) • Matrix.vecMulVec μ₂ μ₂)⁻¹.trace = (4 / 3 : ℝ) := by
    rw [twoCluster_merged_limit_eq_s2Repaired (by norm_num) (by norm_num) μ₁ μ₂, hrep]
  have hpap : twoClusterS2Paper 2 (1 / 2) (1 / 2) μ₁ μ₂ 1 = (41 / 27 : ℝ) := by
    rw [twoClusterS2Paper_def, ha₁, ha₂, hc]
    norm_num
  refine ⟨htr, hrep, hpap, ?_⟩
  rw [htr, hpap]
  norm_num

end Lemma5

end Papers.arxiv_2106_02589
