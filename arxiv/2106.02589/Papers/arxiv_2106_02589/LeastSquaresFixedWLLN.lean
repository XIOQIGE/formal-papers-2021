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

public import Papers.arxiv_2106_02589.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Covariance

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.Moments.Covariance

/-!
# Triangular $L^1$ Khinchin WLLN, Matrix Inversion Transfer, and Test-Vector Expectations

Supporting asymptotic and probabilistic machinery for the fixed-dimension OLS analysis in
`Papers.arxiv_2106_02589`:

1. **Triangular $L^1$ Khinchin Weak Law of Large Numbers**
   (`tendstoInMeasure_sampleMean_of_pairwiseIndep_hasLaw`): proved by truncation at `R`, Chebyshev's
   inequality on the bounded part, and dominated convergence on the tail (requiring only
   `Integrable id ν`, with no fourth-moment assumption).
2. **Convergence-in-probability continuous mapping & positive-definite inversion transfer**
   (`tendstoInMeasure_of_continuousAt_pi`, `tendstoInMeasure_of_continuousAt_pi_param`,
   `tendstoInMeasure_of_continuousAt_pi_with_rv`): via finite joint subsequence extraction and
   `Matrix.PosDef.tendsto_inv`.
3. **Gram matrix WLLN and variance-functional limits**
   (`tendstoInMeasure_inv_smul_gramMatrix_entry`, `tendstoInMeasure_mul_clusterAvgVar`,
   `tendstoInMeasure_mul_ensembleAvgCondVar`, `tendstoInMeasure_mul_mergedAvgCondVar`).
4. **Test-vector quadratic form expectation** (`integral_quadForm_eq_trace` and specializations on
   `Measure.pi (fun _ ↦ gaussianReal 0 1)` and `multivariateGaussian 0 1`).

## Source correspondence

* `main.tex` (`arXiv:2106.02589`):
  - Section 2.2 & Appendix A.4 (Lemma 4, lines 600--667)
  - Section 2.2 & Appendix A.5 (Theorem 2, lines 249--258, 785--814)
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Set Topology
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2106_02589

/-! ### 1. Triangular $L^1$ Khinchin Weak Law of Large Numbers -/

section TriangularWLLN

private lemma measurable_trunc (R : ℝ) :
    Measurable (fun x : ℝ ↦ if |x| ≤ R then x else 0) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

private lemma measurable_tail (R : ℝ) :
    Measurable (fun x : ℝ ↦ if |x| ≤ R then 0 else x) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_const measurable_id

private lemma aemeasurable_matrix_of_rows {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m p : ℕ} {X : Ω → Matrix (Fin m) (Fin p) ℝ}
    (hrows : ∀ i : Fin m, AEMeasurable (fun ω ↦ X ω i) P) :
    AEMeasurable X P :=
  (Matrix.ofMeasurableEquiv (Fin m) (Fin p) ℝ).measurable.comp_aemeasurable
    (aemeasurable_pi_iff.mpr hrows)

private lemma measurable_gramMatrix {m p : ℕ} :
    Measurable (fun A : Matrix (Fin m) (Fin p) ℝ ↦ ProbabilityTheory.gramMatrix A) := by
  rw [Matrix.measurable_iff]
  intro j k
  simp only [ProbabilityTheory.gramMatrix_apply]
  exact Finset.measurable_sum _ fun i _ ↦
    (Matrix.measurable_apply (i := i) (j := j)).mul
      (Matrix.measurable_apply (i := i) (j := k))

private lemma measurable_matrix_inv_trace {p : ℕ} :
    Measurable (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A⁻¹.trace) := by
  have htr : Measurable (fun B : Matrix (Fin p) (Fin p) ℝ ↦ B.trace) :=
    Finset.measurable_sum Finset.univ fun j _ ↦ Matrix.measurable_apply (i := j) (j := j)
  exact htr.comp TauCeti.measurable_matrix_inv

/-- **Triangular $L^1$ Khinchin Weak Law of Large Numbers**: if row-wise pairwise independent
real random variables `Z N i` (`i : Fin (m N)`) all share law `ν` with finite first moment
(`Integrable id ν`) and `m N → ∞`, then the sample means `(m N)⁻¹ ∑ i, Z N i` converge in
`P`-probability to `∫ x, x ∂ν`. -/
theorem tendstoInMeasure_sampleMean_of_pairwiseIndep_hasLaw
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {ν : Measure ℝ} (hν : Integrable id ν)
    {Z : ∀ N : ℕ, Fin (m N) → Ω → ℝ}
    (hlaw : ∀ N i, HasLaw (Z N i) ν P)
    (hindep : ∀ N, Pairwise fun i j ↦ IndepFun (Z N i) (Z N j) P) :
    TendstoInMeasure P (fun N ω ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), Z N i ω) atTop
      (fun _ ↦ ∫ x, x ∂ν) := by
  obtain ⟨N₁, hN₁⟩ := (hm.eventually_ge_atTop 1).exists
  have hprobν : IsProbabilityMeasure ν := by
    rw [← (hlaw N₁ ⟨0, hN₁⟩).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hlaw N₁ ⟨0, hN₁⟩).aemeasurable).mpr inferInstance
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  rw [Metric.tendsto_atTop]
  intro δ hδ
  let μ₀ : ℝ := ∫ x, x ∂ν
  let tr : ℕ → ℝ → ℝ := fun R x ↦ if |x| ≤ (R : ℝ) then x else 0
  let tl : ℕ → ℝ → ℝ := fun R x ↦ if |x| ≤ (R : ℝ) then 0 else x
  have htr_meas : ∀ R, Measurable (tr R) := fun R ↦ measurable_trunc (R : ℝ)
  have htl_meas : ∀ R, Measurable (tl R) := fun R ↦ measurable_tail (R : ℝ)
  have htr_lim : Tendsto (fun R : ℕ ↦ ∫ x, tr R x ∂ν) atTop (𝓝 μ₀) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖)
      (fun R ↦ (htr_meas R).aestronglyMeasurable) hν.norm ?_ ?_
    · intro R
      refine .of_forall fun x ↦ ?_
      dsimp only [tr]
      split_ifs <;> simp
    · refine .of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      refine (eventually_ge_atTop (Nat.ceil |x|)).mono fun R hR ↦ ?_
      have hle : |x| ≤ (R : ℝ) := (Nat.le_ceil |x|).trans (Nat.cast_le.mpr hR)
      simp [tr, hle]
  have htl_lim : Tendsto (fun R : ℕ ↦ ∫ x, |tl R x| ∂ν) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖x‖)
      (fun R ↦ (continuous_abs.measurable.comp (htl_meas R)).aestronglyMeasurable) hν.norm ?_ ?_
    · intro R
      refine .of_forall fun x ↦ ?_
      dsimp only [tl]
      split_ifs <;> simp
    · refine .of_forall fun x ↦ ?_
      refine tendsto_const_nhds.congr' ?_
      refine (eventually_ge_atTop (Nat.ceil |x|)).mono fun R hR ↦ ?_
      have hle : |x| ≤ (R : ℝ) := (Nat.le_ceil |x|).trans (Nat.cast_le.mpr hR)
      simp [tl, hle]
  have hev_tr : ∀ᶠ R : ℕ in atTop, |∫ x, tr R x ∂ν - μ₀| < ε / 3 := by
    have hlt := htr_lim.eventually (Metric.ball_mem_nhds μ₀ (by positivity : 0 < ε / 3))
    exact hlt.mono fun R hR ↦ by simpa [Real.dist_eq] using hR
  have hev_tl : ∀ᶠ R : ℕ in atTop, ∫ x, |tl R x| ∂ν < (ε / 3) * (δ / 3) := by
    have hlt := htl_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (ε / 3) * (δ / 3)))
    exact hlt.mono fun R hR ↦ hR
  obtain ⟨R, _, hR_tr, hR_tl⟩ :=
    ((eventually_ge_atTop 1).and (hev_tr.and hev_tl)).exists
  have hm_real : Tendsto (fun N ↦ (m N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hm
  have hev_m_pos : ∀ᶠ N in atTop, 1 ≤ m N := hm.eventually_ge_atTop 1
  have hev_cheb : ∀ᶠ N in atTop, (R : ℝ) ^ 2 / ((m N : ℝ) * (ε / 3) ^ 2) ≤ δ / 3 := by
    have hlim : Tendsto (fun N ↦ (R : ℝ) ^ 2 / ((m N : ℝ) * (ε / 3) ^ 2)) atTop (𝓝 0) := by
      have hden : Tendsto (fun N ↦ (m N : ℝ) * (ε / 3) ^ 2) atTop atTop :=
        hm_real.atTop_mul_const (by positivity)
      exact tendsto_const_nhds.div_atTop hden
    exact hlim.eventually (Iic_mem_nhds (by positivity : 0 < δ / 3))
  obtain ⟨N₀, hN₀⟩ := (hev_m_pos.and hev_cheb).exists_forall_of_atTop
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨hm_ge, hm_cheb⟩ := hN₀ N hN
  have hm_pos : (0 : ℝ) < (m N : ℝ) := by exact_mod_cast hm_ge
  let μR : ℝ := ∫ x, tr R x ∂ν
  let Y : Fin (m N) → Ω → ℝ := fun i ω ↦ tr R (Z N i ω)
  let A : Ω → ℝ := fun ω ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), Y i ω
  let B : Ω → ℝ := fun ω ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), tl R (Z N i ω)
  have hsplit : ∀ ω, (m N : ℝ)⁻¹ * ∑ i : Fin (m N), Z N i ω = A ω + B ω := fun ω ↦ by
    dsimp only [A, B, Y]
    rw [← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [tr, tl]
    split_ifs <;> ring
  have hsub : {ω | ε ≤ ‖(m N : ℝ)⁻¹ * ∑ i : Fin (m N), Z N i ω - μ₀‖} ⊆
      {ω | ε / 3 ≤ |A ω - μR|} ∪ {ω | ε / 3 ≤ |B ω|} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Real.norm_eq_abs] at hω ⊢
    by_contra! hboth
    have h1 : (m N : ℝ)⁻¹ * ∑ i : Fin (m N), Z N i ω - μ₀ =
        (A ω - μR) + B ω + (μR - μ₀) := by
      rw [hsplit ω]; ring
    have htri : |(m N : ℝ)⁻¹ * ∑ i : Fin (m N), Z N i ω - μ₀| ≤
        |A ω - μR| + |B ω| + |μR - μ₀| := by
      rw [h1]
      linarith [abs_add_le (A ω - μR) (B ω), abs_add_le ((A ω - μR) + B ω) (μR - μ₀)]
    linarith
  have hmeas_sum : P.real {ω | ε ≤ ‖(m N : ℝ)⁻¹ * ∑ i : Fin (m N), Z N i ω - μ₀‖} ≤
      P.real {ω | ε / 3 ≤ |A ω - μR|} + P.real {ω | ε / 3 ≤ |B ω|} :=
    (measureReal_mono hsub).trans (measureReal_union_le _ _)
  have hY_meas : ∀ i : Fin (m N), AEMeasurable (Y i) P :=
    fun i ↦ (htr_meas R).comp_aemeasurable (hlaw N i).aemeasurable
  have hY_bound : ∀ i : Fin (m N), ∀ ω, ‖Y i ω‖ ≤ (R : ℝ) := fun i ω ↦ by
    dsimp only [Y, tr]
    split_ifs with h
    · simpa [Real.norm_eq_abs] using h
    · simp
  have hY_memLp : ∀ i : Fin (m N), MemLp (Y i) 2 P := fun i ↦
    MemLp.of_bound (hY_meas i).aestronglyMeasurable (R : ℝ) (.of_forall (hY_bound i))
  have hY_int : ∀ i : Fin (m N), ∫ ω, Y i ω ∂P = μR := fun i ↦ by
    have hmap := integral_map (hlaw N i).aemeasurable (htr_meas R).aestronglyMeasurable
    rw [(hlaw N i).map_eq] at hmap
    exact hmap.symm
  have hA_memLp : MemLp A 2 P := by
    have hsum : MemLp (fun ω ↦ ∑ i : Fin (m N), Y i ω) 2 P :=
      (memLp_finsetSum' Finset.univ fun i _ ↦ hY_memLp i).ae_eq
        (.of_forall fun ω ↦ by simp [Finset.sum_apply])
    exact hsum.const_mul (m N : ℝ)⁻¹
  have hA_mean : ∫ ω, A ω ∂P = μR := by
    dsimp only [A]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦
      (hY_memLp i).integrable one_le_two]
    simp_rw [hY_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
  have hY_indep : Pairwise fun i j : Fin (m N) ↦ IndepFun (Y i) (Y j) P :=
    fun _ _ hij ↦ (hindep N hij).comp (htr_meas R) (htr_meas R)
  have hY_var_le : ∀ i : Fin (m N), Var[Y i; P] ≤ (R : ℝ) ^ 2 := fun i ↦ by
    have hle1 : Var[Y i; P] ≤ ∫ ω, Y i ω ^ 2 ∂P :=
      variance_le_expectation_sq (hY_memLp i).aestronglyMeasurable
    have hle2 : ∫ ω, Y i ω ^ 2 ∂P ≤ ∫ _ : Ω, (R : ℝ) ^ 2 ∂P := by
      refine integral_mono_of_nonneg (.of_forall fun ω ↦ sq_nonneg _)
        (integrable_const _) (.of_forall fun ω ↦ ?_)
      have hb : |Y i ω| ≤ (R : ℝ) := by simpa [Real.norm_eq_abs] using hY_bound i ω
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hb 2
    simpa using hle1.trans hle2
  have hA_var_le : Var[A; P] ≤ (R : ℝ) ^ 2 / (m N : ℝ) := by
    have hsum_var : Var[fun ω ↦ ∑ i : Fin (m N), Y i ω; P] = ∑ i : Fin (m N), Var[Y i; P] := by
      rw [ProbabilityTheory.variance_fun_sum hY_memLp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i
        (fun j _ hne ↦ (hY_indep hne.symm).covariance_eq_zero (hY_memLp i) (hY_memLp j))
        (fun h ↦ absurd (Finset.mem_univ i) h),
        ProbabilityTheory.covariance_self (hY_memLp i).aemeasurable]
    have hA_eq : Var[A; P] = (m N : ℝ)⁻¹ ^ 2 * ∑ i : Fin (m N), Var[Y i; P] := by
      dsimp only [A]
      rw [variance_const_mul, hsum_var]
    rw [hA_eq]
    have hsum_le : ∑ i : Fin (m N), Var[Y i; P] ≤ (m N : ℝ) * (R : ℝ) ^ 2 := by
      calc
        ∑ i : Fin (m N), Var[Y i; P]
            ≤ ∑ _ : Fin (m N), (R : ℝ) ^ 2 := Finset.sum_le_sum fun i _ ↦ hY_var_le i
        _ = (m N : ℝ) * (R : ℝ) ^ 2 := by simp [nsmul_eq_mul]
    calc
      (m N : ℝ)⁻¹ ^ 2 * ∑ i : Fin (m N), Var[Y i; P]
          ≤ (m N : ℝ)⁻¹ ^ 2 * ((m N : ℝ) * (R : ℝ) ^ 2) := by gcongr
      _ = (R : ℝ) ^ 2 / (m N : ℝ) := by field_simp [hm_pos.ne']
  have hA_prob : P.real {ω | ε / 3 ≤ |A ω - μR|} ≤ δ / 3 := by
    have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hA_memLp (by positivity : 0 < ε / 3)
    rw [hA_mean] at hcheb
    have hnn : 0 ≤ Var[A; P] / (ε / 3) ^ 2 := div_nonneg (variance_nonneg _ _) (sq_nonneg _)
    have hcheb_real : P.real {ω | ε / 3 ≤ |A ω - μR|} ≤ Var[A; P] / (ε / 3) ^ 2 := by
      rw [Measure.real, ← ENNReal.toReal_ofReal hnn]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    calc
      P.real {ω | ε / 3 ≤ |A ω - μR|} ≤ Var[A; P] / (ε / 3) ^ 2 := hcheb_real
      _ ≤ ((R : ℝ) ^ 2 / (m N : ℝ)) / (ε / 3) ^ 2 := by gcongr
      _ = (R : ℝ) ^ 2 / ((m N : ℝ) * (ε / 3) ^ 2) := by ring
      _ ≤ δ / 3 := hm_cheb
  have htl_abs_meas : Measurable (fun x ↦ |tl R x|) := continuous_abs.measurable.comp (htl_meas R)
  have htl_int_nu : Integrable (fun x ↦ |tl R x|) ν := by
    refine hν.norm.mono htl_abs_meas.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    dsimp only [tl]
    split_ifs <;> simp
  have htl_int : ∀ i : Fin (m N), Integrable (fun ω ↦ |tl R (Z N i ω)|) P := fun i ↦ by
    have hiff := integrable_map_measure htl_abs_meas.aestronglyMeasurable (hlaw N i).aemeasurable
    rw [(hlaw N i).map_eq] at hiff
    exact hiff.mp htl_int_nu
  have htl_eq : ∀ i : Fin (m N), ∫ ω, |tl R (Z N i ω)| ∂P = ∫ x, |tl R x| ∂ν := fun i ↦ by
    have hmap := integral_map (hlaw N i).aemeasurable htl_abs_meas.aestronglyMeasurable
    rw [(hlaw N i).map_eq] at hmap
    exact hmap.symm
  have hB_abs_int : Integrable (fun ω ↦ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), |tl R (Z N i ω)|) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ htl_int i).const_mul _
  have hB_meas : AEStronglyMeasurable (fun ω ↦ |B ω|) P :=
    (continuous_abs.measurable.comp_aemeasurable
      ((Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
        (htl_meas R).comp_aemeasurable (hlaw N i).aemeasurable).const_mul _)).aestronglyMeasurable
  have hB_le : ∀ ω, |B ω| ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), |tl R (Z N i ω)| := fun ω ↦ by
    dsimp only [B]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hm_pos.le)]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hm_pos.le)
  have hB_int : Integrable (fun ω ↦ |B ω|) P := by
    refine hB_abs_int.mono hB_meas (.of_forall fun ω ↦ ?_)
    have hsum_nn : 0 ≤ (m N : ℝ)⁻¹ * ∑ i : Fin (m N), |tl R (Z N i ω)| :=
      mul_nonneg (inv_nonneg.mpr hm_pos.le) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg (abs_nonneg _), Real.norm_eq_abs, abs_of_nonneg hsum_nn]
    exact hB_le ω
  have hB_int_le : ∫ ω, |B ω| ∂P ≤ ∫ x, |tl R x| ∂ν := by
    have h1 : ∫ ω, |B ω| ∂P ≤ ∫ ω, (m N : ℝ)⁻¹ * ∑ i : Fin (m N), |tl R (Z N i ω)| ∂P :=
      integral_mono hB_int hB_abs_int hB_le
    have h2 : ∫ ω, (m N : ℝ)⁻¹ * ∑ i : Fin (m N), |tl R (Z N i ω)| ∂P = ∫ x, |tl R x| ∂ν := by
      rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ htl_int i]
      simp_rw [htl_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul]
    exact h1.trans_eq h2
  have hB_prob : P.real {ω | ε / 3 ≤ |B ω|} ≤ δ / 3 := by
    have hmark := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      hB_int (ε / 3)
    have hmark' : (ε / 3) * P.real {ω | ε / 3 ≤ |B ω|} ≤ (ε / 3) * (δ / 3) :=
      hmark.trans (hB_int_le.trans hR_tl.le)
    exact le_of_mul_le_mul_left hmark' (by positivity)
  have hres : P.real {ω | ε ≤ ‖(m N : ℝ)⁻¹ * ∑ i : Fin (m N), Z N i ω - μ₀‖} < δ := by
    linarith [hmeas_sum, hA_prob, hB_prob]
  simpa [Real.dist_eq, abs_of_nonneg (MeasureTheory.measureReal_nonneg)] using hres

end TriangularWLLN

/-! ### 2. Subsequence Extraction and Continuous Mapping in Probability -/

section ConvergenceInProbabilityTransfer

/-- Any finite family of sequences converging in measure admits, from any strictly monotone
subsequence, a common strictly monotone sub-subsequence converging `P`-almost everywhere. -/
theorem exists_seq_tendsto_ae_finset {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → ℕ → Ω → ℝ} {g : ι → Ω → ℝ}
    (hf : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (g i))
    {ns : ℕ → ℕ} (hns : StrictMono ns) :
    ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
      ∀ i ∈ s, ∀ᵐ ω ∂P, Tendsto (fun k ↦ f i (ns (ns' k)) ω) atTop (𝓝 (g i ω)) := by
  classical
  induction s using Finset.induction_on generalizing ns with
  | empty => exact ⟨id, strictMono_id, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    have hf_s : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (g i) :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨ns₁, hns₁_mono, hns₁_ae⟩ := ih hf_s hns
    have ha_sub : TendstoInMeasure P (fun k ω ↦ f a (ns (ns₁ k)) ω) atTop (g a) :=
      (hf a (Finset.mem_insert_self a s)).comp (hns.comp hns₁_mono).tendsto_atTop
    obtain ⟨ns₂, hns₂_mono, hns₂_ae⟩ := ha_sub.exists_seq_tendsto_ae
    refine ⟨ns₁ ∘ ns₂, hns₁_mono.comp hns₂_mono, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi_s
    · exact hns₂_ae
    · exact (hns₁_ae i hi_s).mono fun ω hω ↦ hω.comp hns₂_mono.tendsto_atTop

/-- Continuous mapping theorem in probability for a finite family of real random variables
converging to a deterministic vector `x₀`, evaluated at `g x₀ (Z ω)` with an arbitrary background
variable `Z`. -/
theorem tendstoInMeasure_of_continuousAt_pi_with_rv {Ω ι γ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Finite ι]
    {X : ℕ → Ω → ι → ℝ} {x₀ : ι → ℝ}
    (hX : ∀ i, TendstoInMeasure P (fun N ω ↦ X N ω i) atTop (fun _ ↦ x₀ i))
    {Z : Ω → γ} {g : (ι → ℝ) → γ → ℝ}
    (hg_cont : ∀ᵐ ω ∂P, ContinuousAt (fun x ↦ g x (Z ω)) x₀)
    (hg_meas : ∀ N, AEMeasurable (fun ω ↦ g (X N ω) (Z ω)) P) :
    TendstoInMeasure P (fun N ω ↦ g (X N ω) (Z ω)) atTop (fun ω ↦ g x₀ (Z ω)) := by
  classical
  cases nonempty_fintype ι
  refine (exists_seq_tendstoInMeasure_atTop_iff fun N ↦ (hg_meas N).aestronglyMeasurable).mpr ?_
  intro ns hns
  obtain ⟨ns', hns'_mono, hae⟩ := exists_seq_tendsto_ae_finset (Finset.univ : Finset ι)
    (fun i _ ↦ hX i) hns
  refine ⟨ns', hns'_mono, ?_⟩
  have hae_all : ∀ᵐ ω ∂P, ∀ i : ι,
      Tendsto (fun k ↦ X (ns (ns' k)) ω i) atTop (𝓝 (x₀ i)) :=
    ae_all_iff.mpr fun i ↦ hae i (Finset.mem_univ i)
  filter_upwards [hae_all, hg_cont] with ω hω_pi hω_cont
  have hω_vec : Tendsto (fun k ↦ X (ns (ns' k)) ω) atTop (𝓝 x₀) :=
    tendsto_pi_nhds.mpr hω_pi
  exact hω_cont.tendsto.comp hω_vec

/-- Continuous mapping theorem in probability for a finite family of real random variables
converging to deterministic limits `x₀`, combined with deterministic parameters `c N → c₀`. -/
theorem tendstoInMeasure_of_continuousAt_pi_param {Ω ι κ : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Finite ι] [Finite κ]
    {X : ℕ → Ω → ι → ℝ} {x₀ : ι → ℝ}
    (hX : ∀ i, TendstoInMeasure P (fun N ω ↦ X N ω i) atTop (fun _ ↦ x₀ i))
    {c : ℕ → κ → ℝ} {c₀ : κ → ℝ} (hc : ∀ k, Tendsto (fun N ↦ c N k) atTop (𝓝 (c₀ k)))
    {f : (ι → ℝ) → (κ → ℝ) → ℝ} (hf_cont : ContinuousAt f.uncurry (x₀, c₀))
    (hf_meas : ∀ N, AEMeasurable (fun ω ↦ f (X N ω) (c N)) P) :
    TendstoInMeasure P (fun N ω ↦ f (X N ω) (c N)) atTop (fun _ ↦ f x₀ c₀) := by
  classical
  cases nonempty_fintype ι
  cases nonempty_fintype κ
  let Y : ℕ → Ω → ι ⊕ κ → ℝ := fun N ω s ↦ Sum.elim (X N ω) (c N) s
  let y₀ : ι ⊕ κ → ℝ := Sum.elim x₀ c₀
  have hY : ∀ s : ι ⊕ κ, TendstoInMeasure P (fun N ω ↦ Y N ω s) atTop (fun _ ↦ y₀ s) := by
    rintro (i | k)
    · exact hX i
    · exact tendstoInMeasure_of_tendsto_ae (fun _ ↦ aestronglyMeasurable_const)
        (.of_forall fun _ ↦ hc k)
  let e : (ι ⊕ κ → ℝ) → (ι → ℝ) × (κ → ℝ) := fun y ↦ (fun i ↦ y (Sum.inl i), fun k ↦ y (Sum.inr k))
  have he_cont : Continuous e :=
    (continuous_pi fun i ↦ continuous_apply (Sum.inl i)).prodMk
      (continuous_pi fun k ↦ continuous_apply (Sum.inr k))
  have hcont : ContinuousAt (fun y : ι ⊕ κ → ℝ ↦ f.uncurry (e y)) y₀ := by
    have he0 : e y₀ = (x₀, c₀) := rfl
    rw [← he0] at hf_cont
    exact hf_cont.comp he_cont.continuousAt
  exact tendstoInMeasure_of_continuousAt_pi_with_rv hY (Z := fun _ : Ω ↦ ())
    (g := fun y _ ↦ f.uncurry (e y)) (.of_forall fun _ ↦ hcont) hf_meas

/-- Continuous mapping theorem in probability for a finite family of real random variables
converging to deterministic limits `x₀`. -/
theorem tendstoInMeasure_of_continuousAt_pi {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Finite ι]
    {X : ℕ → Ω → ι → ℝ} {x₀ : ι → ℝ}
    (hX : ∀ i, TendstoInMeasure P (fun N ω ↦ X N ω i) atTop (fun _ ↦ x₀ i))
    {f : (ι → ℝ) → ℝ} (hf_cont : ContinuousAt f x₀)
    (hf_meas : ∀ N, AEMeasurable (fun ω ↦ f (X N ω)) P) :
    TendstoInMeasure P (fun N ω ↦ f (X N ω)) atTop (fun _ ↦ f x₀) :=
  tendstoInMeasure_of_continuousAt_pi_with_rv hX (Z := fun _ : Ω ↦ ()) (g := fun x _ ↦ f x)
    (.of_forall fun _ ↦ hf_cont) hf_meas

/-- The matrix `1 + ∑ t, c t • vecMulVec (μ t) (μ t)` is positive definite whenever `∀ t, 0 ≤ c t`.
-/
theorem posDef_one_add_sum_smul_vecMulVec {K p : ℕ} {c : Fin K → ℝ} (hc : ∀ t, 0 ≤ c t)
    (μ : Fin K → Fin p → ℝ) :
    (1 + ∑ t : Fin K, c t • Matrix.vecMulVec (μ t) (μ t)).PosDef := by
  have hsymm : (1 + ∑ t : Fin K, c t • Matrix.vecMulVec (μ t) (μ t)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext j k
    simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, eq_comm, mul_comm]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
  have hv_pos : 0 < v ⬝ᵥ v := by
    rcases Function.ne_iff.mp hv with ⟨j, hj⟩
    exact Finset.sum_pos' (fun k _ ↦ mul_self_nonneg (v k))
      ⟨j, Finset.mem_univ j, mul_self_pos.mpr hj⟩
  have hquad : v ⬝ᵥ ((1 + ∑ t : Fin K, c t • Matrix.vecMulVec (μ t) (μ t)) *ᵥ v) =
      v ⬝ᵥ v + ∑ t : Fin K, c t * (v ⬝ᵥ μ t) ^ 2 := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, Matrix.sum_mulVec,
      dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hvec : Matrix.vecMulVec (μ t) (μ t) *ᵥ v = (μ t ⬝ᵥ v) • μ t := by
      ext j
      simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hvec, dotProduct_smul, smul_eq_mul, dotProduct_comm v (μ t), sq]
  rw [show star v = v from rfl, hquad]
  have hsum_nn : 0 ≤ ∑ t : Fin K, c t * (v ⬝ᵥ μ t) ^ 2 :=
    Finset.sum_nonneg fun t _ ↦ mul_nonneg (hc t) (sq_nonneg _)
  linarith

/-- The matrix `1 + vecMulVec u u` is positive definite for any `u : Fin p → ℝ`. -/
theorem posDef_one_add_vecMulVec {p : ℕ} (u : Fin p → ℝ) :
    (1 + Matrix.vecMulVec u u).PosDef := by
  have h := posDef_one_add_sum_smul_vecMulVec (K := 1) (c := fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) (fun _ ↦ u)
  simpa using h

/-- A positive definite `p × p` real matrix with `0 < p` has strictly positive trace. -/
theorem posDef_trace_pos {p : ℕ} (hp : 0 < p) {M : Matrix (Fin p) (Fin p) ℝ} (hM : M.PosDef) :
    0 < M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  exact Finset.sum_pos (fun _ _ ↦ hM.diag_pos) ⟨⟨0, hp⟩, Finset.mem_univ _⟩

/-- Scaling identity for Mathlib's totalized matrix inverse over `ℝ`: `(c • M)⁻¹ = c⁻¹ • M⁻¹`. -/
theorem inv_real_smul_eq {p : ℕ} (c : ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :
    (c • M)⁻¹ = c⁻¹ • M⁻¹ := by
  by_cases hc : c = 0
  · simp [hc]
  · have : Invertible c := invertibleOfNonzero hc
    by_cases hdet : IsUnit M.det
    · rw [Matrix.inv_smul M c hdet, invOf_eq_inv]
    · have hcdet : ¬ IsUnit (c • M).det := by
        rw [Matrix.det_smul, IsUnit.mul_iff]
        exact fun h ↦ hdet h.2
      rw [Matrix.nonsing_inv_apply_not_isUnit _ hdet,
        Matrix.nonsing_inv_apply_not_isUnit _ hcdet, smul_zero]

end ConvergenceInProbabilityTransfer

/-! ### 3. Gram Matrix Entrywise WLLN and Variance-Functional Convergence -/

section GramMatrixWLLN

/-- **Entrywise convergence in probability of cluster sample second moment matrices**:
when rows `X N t ω i` of cluster `t` are row-wise pairwise independent with law `ν t` having mean
`μ t` and covariance `I_p`, and `m N t → ∞`, each `(j, k)` entry of `(m N t)⁻¹ • gramMatrix (X N t)`
converges in `P`-probability to `(1 + vecMulVec (μ t) (μ t)) j k`. -/
theorem tendstoInMeasure_inv_smul_gramMatrix_entry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} {m : ℕ → Fin K → ℕ}
    (hm : ∀ t, Tendsto (fun N ↦ m N t) atTop atTop)
    {ν : Fin K → Measure (Fin p → ℝ)} {μ : Fin K → Fin p → ℝ}
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = μ t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin K, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P)
    (t : Fin K) (j k : Fin p) :
    TendstoInMeasure P
      (fun N ω ↦ ((m N t : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω)) j k) atTop
      (fun _ ↦ (1 + Matrix.vecMulVec (μ t) (μ t)) j k) := by
  obtain ⟨N₁, hN₁⟩ := ((hm t).eventually_ge_atTop 1).exists
  have hprobν : IsProbabilityMeasure (ν t) := by
    rw [← (hlaw N₁ t ⟨0, hN₁⟩).map_eq]
    exact (Measure.isProbabilityMeasure_map_iff (hlaw N₁ t ⟨0, hN₁⟩).aemeasurable).mpr inferInstance
  let f : (Fin p → ℝ) → ℝ := fun x ↦ x j * x k
  have hf_meas : Measurable f := (measurable_pi_apply j).mul (measurable_pi_apply k)
  have hf_int : Integrable f (ν t) := (hmem t j).integrable_mul (hmem t k)
  have hnu_int : Integrable id ((ν t).map f) :=
    (integrable_map_measure aestronglyMeasurable_id hf_meas.aemeasurable).mpr hf_int
  have hlaw_f : ∀ N i, HasLaw (fun ω ↦ f (X N t ω i)) ((ν t).map f) P := fun N i ↦
    ⟨hf_meas.comp_aemeasurable (hlaw N t i).aemeasurable, by
      rw [← (hlaw N t i).map_eq,
        AEMeasurable.map_map_of_aemeasurable hf_meas.aemeasurable (hlaw N t i).aemeasurable]
      rfl⟩
  have hindep_f : ∀ N, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ f (X N t ω i₁)) (fun ω ↦ f (X N t ω i₂)) P :=
    fun N _ _ hi ↦ (hindep N t hi).comp hf_meas hf_meas
  have h_wlln := tendstoInMeasure_sampleMean_of_pairwiseIndep_hasLaw (hm t) hnu_int hlaw_f hindep_f
  have hmean_f : ∫ y, y ∂((ν t).map f) = (1 + Matrix.vecMulVec (μ t) (μ t)) j k := by
    have hmap := integral_map (μ := ν t) hf_meas.aemeasurable aestronglyMeasurable_id
    have hcov_eq := covariance_eq_sub (hmem t j) (hmem t k)
    rw [hcov t j k, hmean t j, hmean t k] at hcov_eq
    have hmul : (∫ x : Fin p → ℝ, x j * x k ∂(ν t)) =
        (1 : Matrix (Fin p) (Fin p) ℝ) j k + μ t j * μ t k := by
      have h1 : (∫ x : Fin p → ℝ, x j * x k ∂(ν t)) =
          μ t j * μ t k + (1 : Matrix (Fin p) (Fin p) ℝ) j k := by
        simpa only [Pi.mul_apply] using eq_add_of_sub_eq' hcov_eq.symm
      exact h1.trans (add_comm _ _)
    change ∫ y, id y ∂((ν t).map f) = _
    rw [hmap, Matrix.add_apply, Matrix.vecMulVec_apply]
    exact hmul
  rw [hmean_f] at h_wlln
  refine h_wlln.congr (fun N ↦ .of_forall fun ω ↦ ?_) EventuallyEq.rfl
  simp only [Matrix.smul_apply, smul_eq_mul, ProbabilityTheory.gramMatrix_apply, f]

/-- **Convergence in probability of scaled `clusterAvgVar`**:
`(m N t) * clusterAvgVar (X N t) →_P tr((1 + μ_t μ_tᵀ)⁻¹)`. -/
theorem tendstoInMeasure_mul_clusterAvgVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} {m : ℕ → Fin K → ℕ}
    (hm : ∀ t, Tendsto (fun N ↦ m N t) atTop atTop)
    {ν : Fin K → Measure (Fin p → ℝ)} {μ : Fin K → Fin p → ℝ}
    (hmem : ∀ t j, MemLp (fun x : Fin p → ℝ ↦ x j) 2 (ν t))
    (hmean : ∀ t j, ∫ x : Fin p → ℝ, x j ∂(ν t) = μ t j)
    (hcov : ∀ t j k, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν t] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    {X : ∀ N : ℕ, ∀ t : Fin K, Ω → Matrix (Fin (m N t)) (Fin p) ℝ}
    (hlaw : ∀ N t i, HasLaw (fun ω ↦ X N t ω i) (ν t) P)
    (hindep : ∀ N t, Pairwise fun i₁ i₂ ↦
      IndepFun (fun ω ↦ X N t ω i₁) (fun ω ↦ X N t ω i₂) P)
    (t : Fin K) :
    TendstoInMeasure P (fun N ω ↦ (m N t : ℝ) * clusterAvgVar (X N t ω)) atTop
      (fun _ ↦ (1 + Matrix.vecMulVec (μ t) (μ t))⁻¹.trace) := by
  let A₀ : Matrix (Fin p) (Fin p) ℝ := 1 + Matrix.vecMulVec (μ t) (μ t)
  have hA₀ : A₀.PosDef := posDef_one_add_vecMulVec (μ t)
  let M : ℕ → Ω → Fin p × Fin p → ℝ :=
    fun N ω q ↦ ((m N t : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω)) q.1 q.2
  let M₀ : Fin p × Fin p → ℝ := fun q ↦ A₀ q.1 q.2
  have hM_prob : ∀ q : Fin p × Fin p,
      TendstoInMeasure P (fun N ω ↦ M N ω q) atTop (fun _ ↦ M₀ q) := fun q ↦
    tendstoInMeasure_inv_smul_gramMatrix_entry hm hmem hmean hcov hlaw hindep t q.1 q.2
  let mat : (Fin p × Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ :=
    fun x ↦ Matrix.of fun j k ↦ x (j, k)
  have hmat_cont : Continuous mat :=
    continuous_matrix fun j k ↦ continuous_apply (j, k)
  let φ : (Fin p × Fin p → ℝ) → ℝ := fun x ↦ (mat x)⁻¹.trace
  have hφ_cont : ContinuousAt φ M₀ := by
    have hinv_cont : ContinuousAt Inv.inv A₀ := hA₀.tendsto_inv tendsto_id
    have htr_cont : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.trace) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply_apply j j
    have hmat0 : mat M₀ = A₀ := by ext j k; rfl
    rw [← hmat0] at hinv_cont
    exact (htr_cont.continuousAt.comp hinv_cont).comp hmat_cont.continuousAt
  have hX_meas : ∀ N, AEMeasurable (fun ω ↦ X N t ω) P := fun N ↦
    aemeasurable_matrix_of_rows fun i ↦ (hlaw N t i).aemeasurable
  have hφ_meas : ∀ N, AEMeasurable (fun ω ↦ φ (M N ω)) P := fun N ↦ by
    have hg_meas : Measurable (fun A : Matrix (Fin (m N t)) (Fin p) ℝ ↦
        (m N t : ℝ)⁻¹ • ProbabilityTheory.gramMatrix A) :=
      measurable_gramMatrix.const_smul (m N t : ℝ)⁻¹
    exact (measurable_matrix_inv_trace.comp hg_meas).comp_aemeasurable (hX_meas N)
  have hlim := tendstoInMeasure_of_continuousAt_pi hM_prob hφ_cont hφ_meas
  have hev : ∀ᶠ N in atTop,
      (fun ω ↦ φ (M N ω)) =ᵐ[P] fun ω ↦ (m N t : ℝ) * clusterAvgVar (X N t ω) := by
    refine (hm t).eventually_ge_atTop 1 |>.mono fun N hN ↦ .of_forall fun ω ↦ ?_
    have hm_ne : (m N t : ℝ) ≠ 0 := by positivity
    have hmat_eq : mat (M N ω) = (m N t : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω) := by
      ext j k; rfl
    dsimp only [φ]
    rw [hmat_eq, inv_real_smul_eq, inv_inv, clusterAvgVar_def, Matrix.trace_smul, smul_eq_mul]
  exact hlim.congr' hev EventuallyEq.rfl

/-- **Convergence in probability of scaled `ensembleAvgCondVar`**:
when `n N = ∑ t, m N t → ∞` and `m N t / n N → l t` with `0 < l t`, and `0 < p`,
`n N * ensembleAvgCondVar (X N) →_P (∑ t, l t * ((1 + vecMulVec (μ t) (μ t))⁻¹.trace)⁻¹)⁻¹`. -/
theorem tendstoInMeasure_mul_ensembleAvgCondVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ} (hK : 0 < K) (hp : 0 < p)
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
      (fun N ω ↦ (∑ t : Fin K, (m N t : ℝ)) * ensembleAvgCondVar (X N · ω)) atTop
      (fun _ ↦ (∑ t : Fin K, l t * ((1 + Matrix.vecMulVec (μ t) (μ t))⁻¹.trace)⁻¹)⁻¹) := by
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
  let c : ℕ → Fin K → ℝ := fun N t ↦ (m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))
  let Y : ℕ → Ω → Fin K → ℝ := fun N ω t ↦ (m N t : ℝ) * clusterAvgVar (X N t ω)
  let y₀ : Fin K → ℝ := fun t ↦ (1 + Matrix.vecMulVec (μ t) (μ t))⁻¹.trace
  have hy₀_pos : ∀ t, 0 < y₀ t := fun t ↦
    posDef_trace_pos hp (posDef_one_add_vecMulVec (μ t)).inv
  have hY : ∀ t, TendstoInMeasure P (fun N ω ↦ Y N ω t) atTop (fun _ ↦ y₀ t) :=
    fun t ↦ tendstoInMeasure_mul_clusterAvgVar hm hmem hmean hcov hlaw hindep t
  let F : (Fin K → ℝ) → (Fin K → ℝ) → ℝ := fun y p' ↦ (∑ t : Fin K, p' t * (y t)⁻¹)⁻¹
  have hF_den_pos : 0 < ∑ t : Fin K, l t * (y₀ t)⁻¹ :=
    Finset.sum_pos (fun t _ ↦ mul_pos (hl t) (inv_pos.mpr (hy₀_pos t)))
      ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  have hF_cont : ContinuousAt F.uncurry (y₀, l) := by
    have hnum : ContinuousAt (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦
        ∑ t : Fin K, q.2 t * (q.1 t)⁻¹) (y₀, l) := by
      refine tendsto_finsetSum Finset.univ fun t _ ↦ ?_
      have hp_c : ContinuousAt (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ q.2 t) (y₀, l) :=
        (continuous_apply t).continuousAt.comp continuousAt_snd
      have hy_c : ContinuousAt (fun q : (Fin K → ℝ) × (Fin K → ℝ) ↦ (q.1 t)⁻¹) (y₀, l) :=
        ((continuous_apply t).continuousAt.comp continuousAt_fst).inv₀ (hy₀_pos t).ne'
      exact hp_c.mul hy_c
    exact hnum.inv₀ hF_den_pos.ne'
  have hX_meas : ∀ N t, AEMeasurable (fun ω ↦ X N t ω) P := fun N t ↦
    aemeasurable_matrix_of_rows fun i ↦ (hlaw N t i).aemeasurable
  have hY_meas : ∀ N t, AEMeasurable (fun ω ↦ Y N ω t) P := fun N t ↦ by
    simp_rw [Y, clusterAvgVar_def]
    exact ((measurable_matrix_inv_trace.comp measurable_gramMatrix).const_mul _).comp_aemeasurable
      (hX_meas N t)
  have hF_meas : ∀ N, AEMeasurable (fun ω ↦ F (Y N ω) (c N)) P := fun N ↦
    (Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦
      ((hY_meas N t).inv).const_mul (c N t)).inv
  have hlim := tendstoInMeasure_of_continuousAt_pi_param hY hprop hF_cont hF_meas
  have hev_m : ∀ᶠ N in atTop, (∀ t, 1 ≤ m N t) ∧ 1 ≤ ∑ t : Fin K, m N t :=
    (Filter.eventually_all.mpr fun t ↦ (hm t).eventually_ge_atTop 1).and (hn.eventually_ge_atTop 1)
  have hev : ∀ᶠ N in atTop,
      (fun ω ↦ F (Y N ω) (c N)) =ᵐ[P]
        fun ω ↦ (∑ t : Fin K, (m N t : ℝ)) * ensembleAvgCondVar (X N · ω) := by
    refine hev_m.mono fun N ⟨hmN, hnN⟩ ↦ .of_forall fun ω ↦ ?_
    have hn_pos : (0 : ℝ) < ∑ t : Fin K, (m N t : ℝ) := by exact_mod_cast hnN
    dsimp only [F, Y, c]
    have hmul_inv : (∑ t : Fin K, (m N t : ℝ)) * (∑ t : Fin K, (clusterAvgVar (X N t ω))⁻¹)⁻¹ =
        ((∑ t : Fin K, (m N t : ℝ))⁻¹ * ∑ t : Fin K, (clusterAvgVar (X N t ω))⁻¹)⁻¹ := by
      rw [mul_inv, inv_inv]
    rw [ensembleAvgCondVar_def, hmul_inv]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hm_pos : (0 : ℝ) < (m N t : ℝ) := by exact_mod_cast hmN t
    rw [mul_inv, div_eq_mul_inv]
    calc
      (m N t : ℝ) * (∑ s : Fin K, (m N s : ℝ))⁻¹ *
          ((m N t : ℝ)⁻¹ * (clusterAvgVar (X N t ω))⁻¹)
          = ((m N t : ℝ) * (m N t : ℝ)⁻¹) *
              ((∑ s : Fin K, (m N s : ℝ))⁻¹ * (clusterAvgVar (X N t ω))⁻¹) := by ring
      _ = (∑ s : Fin K, (m N s : ℝ))⁻¹ * (clusterAvgVar (X N t ω))⁻¹ := by
          rw [mul_inv_cancel₀ hm_pos.ne', one_mul]
  exact hlim.congr' hev EventuallyEq.rfl

/-- **Convergence in probability of scaled `mergedAvgCondVar`**:
when `n N = ∑ t, m N t → ∞` and `m N t / n N → l t` with `0 < l t`,
`n N * mergedAvgCondVar (X N) →_P tr((1 + ∑ t, l t • vecMulVec (μ t) (μ t))⁻¹)`. -/
theorem tendstoInMeasure_mul_mergedAvgCondVar {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {K p : ℕ}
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
      (fun N ω ↦ (∑ t : Fin K, (m N t : ℝ)) * mergedAvgCondVar (X N · ω)) atTop
      (fun _ ↦ (1 + ∑ t : Fin K, l t • Matrix.vecMulVec (μ t) (μ t))⁻¹.trace) := by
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
  let c : ℕ → Fin K → ℝ := fun N t ↦ (m N t : ℝ) / (∑ s : Fin K, (m N s : ℝ))
  let Y : ℕ → Ω → Fin K × Fin p × Fin p → ℝ := fun N ω q ↦
    ((m N q.1 : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X N q.1 ω)) q.2.1 q.2.2
  let y₀ : Fin K × Fin p × Fin p → ℝ := fun q ↦
    (1 + Matrix.vecMulVec (μ q.1) (μ q.1)) q.2.1 q.2.2
  have hY : ∀ q, TendstoInMeasure P (fun N ω ↦ Y N ω q) atTop (fun _ ↦ y₀ q) := fun q ↦
    tendstoInMeasure_inv_smul_gramMatrix_entry hm hmem hmean hcov hlaw hindep q.1 q.2.1 q.2.2
  let matSum : (Fin K × Fin p × Fin p → ℝ) → (Fin K → ℝ) → Matrix (Fin p) (Fin p) ℝ :=
    fun y p' ↦ ∑ t : Fin K, p' t • Matrix.of fun j k ↦ y (t, j, k)
  let M₀ : Matrix (Fin p) (Fin p) ℝ := 1 + ∑ t : Fin K, l t • Matrix.vecMulVec (μ t) (μ t)
  have hM₀_eq : matSum y₀ l = M₀ := by
    ext j k
    simp only [matSum, M₀, y₀, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    congr 1
    rw [← Finset.sum_mul Finset.univ l (if j = k then 1 else 0), hl_sum, one_mul]
  have hM₀_pd : M₀.PosDef := posDef_one_add_sum_smul_vecMulVec (fun t ↦ (hl t).le) μ
  let F : (Fin K × Fin p × Fin p → ℝ) → (Fin K → ℝ) → ℝ := fun y p' ↦ (matSum y p')⁻¹.trace
  have hF_cont : ContinuousAt F.uncurry (y₀, l) := by
    have hmat_cont : Continuous (fun q : (Fin K × Fin p × Fin p → ℝ) × (Fin K → ℝ) ↦
        matSum q.1 q.2) := by
      refine continuous_finsetSum Finset.univ fun t _ ↦ ?_
      have hp_c : Continuous (fun q : (Fin K × Fin p × Fin p → ℝ) × (Fin K → ℝ) ↦ q.2 t) :=
        (continuous_apply t).comp continuous_snd
      have hy_c : Continuous (fun q : (Fin K × Fin p × Fin p → ℝ) × (Fin K → ℝ) ↦
          Matrix.of fun j k ↦ q.1 (t, j, k)) :=
        continuous_matrix fun j k ↦ (continuous_apply (t, j, k)).comp continuous_fst
      exact hp_c.smul hy_c
    have hmat_tend : Tendsto (fun q : (Fin K × Fin p × Fin p → ℝ) × (Fin K → ℝ) ↦
        matSum q.1 q.2) (𝓝 (y₀, l)) (𝓝 M₀) := by
      rw [← hM₀_eq]
      exact hmat_cont.continuousAt
    have hinv_tend := hM₀_pd.tendsto_inv hmat_tend
    have htr_cont : Continuous (fun A : Matrix (Fin p) (Fin p) ℝ ↦ A.trace) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_apply_apply j j
    have htr_tend : Tendsto (fun q : (Fin K × Fin p × Fin p → ℝ) × (Fin K → ℝ) ↦
        (matSum q.1 q.2)⁻¹.trace) (𝓝 (y₀, l)) (𝓝 M₀⁻¹.trace) :=
      (htr_cont.continuousAt.tendsto).comp hinv_tend
    rw [ContinuousAt]
    change Tendsto (fun q : (Fin K × Fin p × Fin p → ℝ) × (Fin K → ℝ) ↦ (matSum q.1 q.2)⁻¹.trace)
      (𝓝 (y₀, l)) (𝓝 (matSum y₀ l)⁻¹.trace)
    rw [hM₀_eq]
    exact htr_tend
  have hX_meas : ∀ N t, AEMeasurable (fun ω ↦ X N t ω) P := fun N t ↦
    aemeasurable_matrix_of_rows fun i ↦ (hlaw N t i).aemeasurable
  have hF_meas : ∀ N, AEMeasurable (fun ω ↦ F (Y N ω) (c N)) P := fun N ↦ by
    have hsum_meas :
        Measurable (fun A : Fin K → Matrix (Fin p) (Fin p) ℝ ↦ ∑ t : Fin K, c N t • A t) := by
      rw [Matrix.measurable_iff]
      intro j k
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      exact Finset.measurable_sum _ fun t _ ↦
        ((Matrix.measurable_apply (i := j) (j := k)).comp (measurable_pi_apply t)).const_mul _
    have hA_meas : AEMeasurable (fun ω (t : Fin K) ↦
        (m N t : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω)) P :=
      aemeasurable_pi_iff.mpr fun t ↦
        (measurable_gramMatrix.const_smul (m N t : ℝ)⁻¹).comp_aemeasurable (hX_meas N t)
    have hmat_eq : (fun ω ↦ matSum (Y N ω) (c N)) =
        fun ω ↦ ∑ t : Fin K, c N t • ((m N t : ℝ)⁻¹ • ProbabilityTheory.gramMatrix (X N t ω)) := by
      ext ω j k
      simp only [matSum, Y, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    have hmat_meas : AEMeasurable (fun ω ↦ matSum (Y N ω) (c N)) P := by
      rw [hmat_eq]
      exact hsum_meas.comp_aemeasurable hA_meas
    exact measurable_matrix_inv_trace.comp_aemeasurable hmat_meas
  have hlim : TendstoInMeasure P (fun N ω ↦ F (Y N ω) (c N)) atTop (fun _ ↦ M₀⁻¹.trace) := by
    simpa only [F, hM₀_eq] using
      tendstoInMeasure_of_continuousAt_pi_param hY hprop hF_cont hF_meas
  have hev_m : ∀ᶠ N in atTop, (∀ t, 1 ≤ m N t) ∧ 1 ≤ ∑ t : Fin K, m N t :=
    (Filter.eventually_all.mpr fun t ↦ (hm t).eventually_ge_atTop 1).and (hn.eventually_ge_atTop 1)
  have hev : ∀ᶠ N in atTop,
      (fun ω ↦ F (Y N ω) (c N)) =ᵐ[P]
        fun ω ↦ (∑ t : Fin K, (m N t : ℝ)) * mergedAvgCondVar (X N · ω) := by
    refine hev_m.mono fun N ⟨hmN, hnN⟩ ↦ .of_forall fun ω ↦ ?_
    have hn_pos : (0 : ℝ) < ∑ t : Fin K, (m N t : ℝ) := by exact_mod_cast hnN
    have hmat_eq : matSum (Y N ω) (c N) =
        (∑ t : Fin K, (m N t : ℝ))⁻¹ • ∑ t : Fin K, ProbabilityTheory.gramMatrix (X N t ω) := by
      ext j k
      simp only [matSum, Y, c, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      have hm_pos : (0 : ℝ) < (m N t : ℝ) := by exact_mod_cast hmN t
      field_simp [hm_pos.ne', hn_pos.ne']
    dsimp only [F]
    rw [hmat_eq, inv_real_smul_eq, inv_inv, mergedAvgCondVar_def, Matrix.trace_smul, smul_eq_mul]
  exact hlim.congr' hev EventuallyEq.rfl

end GramMatrixWLLN

/-! ### 4. Test-Vector Quadratic Form Expectation and Gaussian Marginals -/

section TestVectorExpectation

/-- **Test-vector quadratic form expectation**: for any probability measure `ν` on `Fin p → ℝ`
with finite second moments, zero mean, and identity covariance `cov(x_j, x_k) = δ_{jk}`,
`∫ x, xᵀ A x dν = tr(A)` for every `A : Matrix (Fin p) (Fin p) ℝ`. -/
theorem integral_quadForm_eq_trace {p : ℕ} {ν : Measure (Fin p → ℝ)} [IsProbabilityMeasure ν]
    (hmem : ∀ j : Fin p, MemLp (fun x : Fin p → ℝ ↦ x j) 2 ν)
    (hmean : ∀ j : Fin p, ∫ x : Fin p → ℝ, x j ∂ν = 0)
    (hcov : ∀ j k : Fin p, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    (A : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x : Fin p → ℝ, x ⬝ᵥ (A *ᵥ x) ∂ν = A.trace := by
  have hint : ∀ j k : Fin p, Integrable (fun x : Fin p → ℝ ↦ x j * (A j k * x k)) ν :=
    fun j k ↦ ((hmem j).integrable_mul ((hmem k).const_mul (A j k)))
  have hpt : ∀ x : Fin p → ℝ, x ⬝ᵥ (A *ᵥ x) = ∑ j : Fin p, ∑ k : Fin p, x j * (A j k * x k) := by
    intro x
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦ hint j k]
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hint j k]
  have hjk : ∀ k : Fin p, ∫ x : Fin p → ℝ, x j * (A j k * x k) ∂ν =
      if j = k then A j j else 0 := fun k ↦ by
    have hmul_eq : (fun x : Fin p → ℝ ↦ x j * (A j k * x k)) =
        fun x ↦ A j k * (x j * x k) := funext fun x ↦ by ring
    rw [hmul_eq, integral_const_mul]
    have hc := covariance_eq_sub (hmem j) (hmem k)
    rw [hcov j k, hmean j, hmean k, mul_zero, sub_zero] at hc
    have hexp : (∫ x : Fin p → ℝ, x j * x k ∂ν) = (1 : Matrix (Fin p) (Fin p) ℝ) j k := by
      simpa only [Pi.mul_apply] using hc.symm
    rw [hexp, Matrix.one_apply]
    split_ifs with h
    · subst h; ring
    · simp
  simp only [hjk, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Coordinate moments and covariance of the product Gaussian measure
`Measure.pi (fun j ↦ gaussianReal (μ j) 1)`. -/
theorem pi_gaussianReal_mean_cov {p : ℕ} (μ : Fin p → ℝ) :
    (∀ j : Fin p, MemLp (fun x : Fin p → ℝ ↦ x j) 2
      (Measure.pi fun i : Fin p ↦ gaussianReal (μ i) 1)) ∧
    (∀ j : Fin p, ∫ x : Fin p → ℝ, x j ∂(Measure.pi fun i : Fin p ↦ gaussianReal (μ i) 1) =
      μ j) ∧
    (∀ j k : Fin p,
      cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k;
        Measure.pi fun i : Fin p ↦ gaussianReal (μ i) 1] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k) := by
  let ν : Measure (Fin p → ℝ) := Measure.pi fun i : Fin p ↦ gaussianReal (μ i) 1
  have hlaw : ∀ j : Fin p, HasLaw (fun x : Fin p → ℝ ↦ x j) (gaussianReal (μ j) 1) ν :=
    fun j ↦ ⟨(measurable_pi_apply j).aemeasurable, (measurePreserving_eval _ j).map_eq⟩
  have hmem : ∀ j : Fin p, MemLp (fun x : Fin p → ℝ ↦ x j) 2 ν := fun j ↦
    (hlaw j).memLp (memLp_id_gaussianReal' 2 ENNReal.ofNat_ne_top)
  have hmean : ∀ j : Fin p, ∫ x : Fin p → ℝ, x j ∂ν = μ j := fun j ↦ by
    rw [(hlaw j).integral_eq, integral_id_gaussianReal]
  have hindep : iIndepFun (fun (j : Fin p) (x : Fin p → ℝ) ↦ x j) ν :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id.aemeasurable
  have hcov : ∀ j k : Fin p, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k := fun j k ↦ by
    by_cases h : j = k
    · subst h
      rw [covariance_self (hmem j).aemeasurable, (hlaw j).variance_eq,
        variance_id_gaussianReal]
      simp
    · rw [(hindep.indepFun h).covariance_eq_zero (hmem j) (hmem k), Matrix.one_apply_ne h]
  exact ⟨hmem, hmean, hcov⟩

/-- Specialization of `integral_quadForm_eq_trace` to `Measure.pi (fun _ ↦ gaussianReal 0 1)`. -/
theorem integral_quadForm_pi_gaussianReal_eq_trace {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x : Fin p → ℝ, x ⬝ᵥ (A *ᵥ x) ∂(Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) = A.trace :=
  let ⟨hmem, hmean, hcov⟩ := pi_gaussianReal_mean_cov (0 : Fin p → ℝ)
  integral_quadForm_eq_trace hmem hmean hcov A

/-- The pushforward of `multivariateGaussian (WithLp.toLp 2 μ) 1` along `WithLp.ofLp` equals
`Measure.pi (fun j ↦ gaussianReal (μ j) 1)`. -/
theorem multivariateGaussian_one_map_ofLp {p : ℕ} (μ : Fin p → ℝ) :
    (multivariateGaussian (WithLp.toLp 2 μ) (1 : Matrix (Fin p) (Fin p) ℝ)).map WithLp.ofLp =
      Measure.pi fun j : Fin p ↦ gaussianReal (μ j) 1 := by
  rw [TauCeti.Probability.multivariateGaussian_one_eq_map_pi,
    Measure.map_map (PiLp.continuous_ofLp 2 _).measurable (PiLp.continuous_toLp 2 _).measurable]
  have hid : WithLp.ofLp ∘ (WithLp.toLp 2 : (Fin p → ℝ) → EuclideanSpace ℝ (Fin p)) = id := rfl
  rw [hid, Measure.map_id]

/-- Specialization of `integral_quadForm_eq_trace` to `multivariateGaussian 0 1`. -/
theorem integral_quadForm_multivariateGaussian_zero_one_eq_trace {p : ℕ}
    (A : Matrix (Fin p) (Fin p) ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin p), x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)
      ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin p)) 1) = A.trace := by
  have h0 : (0 : EuclideanSpace ℝ (Fin p)) = WithLp.toLp 2 (0 : Fin p → ℝ) := rfl
  have hlaw : (multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
      (1 : Matrix (Fin p) (Fin p) ℝ)).map WithLp.ofLp =
      Measure.pi fun _ : Fin p ↦ gaussianReal 0 1 := by
    rw [h0]
    simpa only [Pi.zero_apply] using multivariateGaussian_one_map_ofLp (0 : Fin p → ℝ)
  have hquad_meas : AEStronglyMeasurable (fun x : Fin p → ℝ ↦ x ⬝ᵥ (A *ᵥ x))
      ((multivariateGaussian (0 : EuclideanSpace ℝ (Fin p))
        (1 : Matrix (Fin p) (Fin p) ℝ)).map WithLp.ofLp) := by
    have hcont : Continuous (fun x : Fin p → ℝ ↦ x ⬝ᵥ (A *ᵥ x)) := by
      simp only [dotProduct, Matrix.mulVec]
      fun_prop
    exact hcont.aestronglyMeasurable
  rw [← integral_quadForm_pi_gaussianReal_eq_trace A, ← hlaw,
    integral_map (PiLp.continuous_ofLp 2 _).measurable.aemeasurable hquad_meas]

/-- `E_{x_*}[clusterCondVar X x_*] = clusterAvgVar X` for any centered covariance-`I_p`
distribution `ν`. -/
theorem integral_clusterCondVar_eq_clusterAvgVar {ι : Type*} [Fintype ι] {p : ℕ}
    {ν : Measure (Fin p → ℝ)} [IsProbabilityMeasure ν]
    (hmem : ∀ j : Fin p, MemLp (fun x : Fin p → ℝ ↦ x j) 2 ν)
    (hmean : ∀ j : Fin p, ∫ x : Fin p → ℝ, x j ∂ν = 0)
    (hcov : ∀ j k : Fin p, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    (X : Matrix ι (Fin p) ℝ) :
    ∫ xStar : Fin p → ℝ, clusterCondVar X xStar ∂ν = clusterAvgVar X := by
  simp_rw [clusterCondVar_def, clusterAvgVar_def]
  exact integral_quadForm_eq_trace hmem hmean hcov (ProbabilityTheory.gramMatrix X)⁻¹

/-- `E_{x_*}[mergedCondVar X x_*] = mergedAvgCondVar X` for any centered covariance-`I_p`
distribution `ν`. -/
theorem integral_mergedCondVar_eq_mergedAvgCondVar {K p : ℕ} {m : Fin K → ℕ}
    {ν : Measure (Fin p → ℝ)} [IsProbabilityMeasure ν]
    (hmem : ∀ j : Fin p, MemLp (fun x : Fin p → ℝ ↦ x j) 2 ν)
    (hmean : ∀ j : Fin p, ∫ x : Fin p → ℝ, x j ∂ν = 0)
    (hcov : ∀ j k : Fin p, cov[fun x : Fin p → ℝ ↦ x j, fun x : Fin p → ℝ ↦ x k; ν] =
      (1 : Matrix (Fin p) (Fin p) ℝ) j k)
    (X : ∀ t : Fin K, Matrix (Fin (m t)) (Fin p) ℝ) :
    ∫ xStar : Fin p → ℝ, mergedCondVar X xStar ∂ν = mergedAvgCondVar X := by
  simp_rw [mergedCondVar_def, mergedAvgCondVar_def]
  exact integral_quadForm_eq_trace hmem hmean hcov
    (∑ t : Fin K, ProbabilityTheory.gramMatrix (X t))⁻¹

/-- Every nonempty open set in `Fin p → ℝ` has strictly positive
`Measure.pi (fun _ ↦ gaussianReal 0 1)` measure. -/
theorem isOpenPosMeasure_pi_gaussianReal (p : ℕ) :
    Measure.IsOpenPosMeasure (Measure.pi fun _ : Fin p ↦ gaussianReal 0 1) :=
  (TauCeti.Probability.pi_volume_absolutelyContinuous_pi_gaussianReal (Fin p)).isOpenPosMeasure

end TestVectorExpectation

end Papers.arxiv_2106_02589
