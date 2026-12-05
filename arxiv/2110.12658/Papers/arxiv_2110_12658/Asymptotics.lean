module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Lexing Ying, Yuhua Zhu, "Operator
   Shifting for Model-based Policy Evaluation", arXiv:2110.12658 (v3),
   https://arxiv.org/abs/2110.12658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12658.SecondOrder
public import Papers.arxiv_2110_12658.MomentsAndRemainders
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Error Asymptotics and Error Reduction (`arXiv:2110.12658v3`)

Formalization of Lemma 2.2 (`lemma: structure of objective function`) and Corollary 2.1
(`corollary: structure of error reduction`) from Xun Tang, Lexing Ying, and Yuhua Zhu,
*"Operator Shifting for Model-based Policy Evaluation"* (`arXiv:2110.12658v3`, Sections 2 and
4.3), using standard Lean axioms and built on `SecondOrder` and `MomentsAndRemainders`.

## Main declarations

* Scaling identities: `multinomialRowCov_eq_inv_smul_one`, `GMat_eq_inv_smul_one`,
  `HMat_eq_inv_smul_one`.
* Non-asymptotic bounds and second-order approximation: `abs_num_sub_secondOrder_le`,
  `abs_den_sub_secondOrder_le`, `empMSEApprox`, `empMSEApprox_def`, `abs_empMSE_sub_approx_le`.
* Lemma 2.2 (`lemma: structure of objective function`): `empMSE_sub_approx_isBigO`,
  `epsOpt_sub_epsApprox_isBigO`.
* Corollary 2.1 (`corollary: structure of error reduction`): `etaFactor`, `etaFactor_def`,
  `one_sub_epsApprox_eq`, `mse_approx_one_sub_mse_approx_epsApprox_eq`,
  `empMSE_one_sub_epsApprox_isBigO`, `eventually_inv_le_empMSE_one`,
  `eventually_inv_le_empMSE_one_of_cov`, `etaFactor_isBigO`, `etaFactor_isBigO_of_GMat_pos`,
  `etaFactor_isBigO_of_cov`, `etaFactor_eventually_pos`, `etaFactor_eventually_pos_of_cov`,
  `exists_nontrivial_etaFactor_pos_witness`.

## Source correspondence

* `doc_cms.tex` (`arXiv:2110.12658v3`):
  * Lemma 2.2 (`lemma: structure of objective function`, Sections 2 and 4.3):
    `empMSE_sub_approx_isBigO`, `epsOpt_sub_epsApprox_isBigO`.
  * Corollary 2.1 (`corollary: structure of error reduction`, Sections 2 and 4.3):
    `etaFactor`, `empMSE_one_sub_epsApprox_isBigO`, `eventually_inv_le_empMSE_one_of_cov`,
    `etaFactor_isBigO`, `etaFactor_isBigO_of_cov`, `etaFactor_eventually_pos`,
    `etaFactor_eventually_pos_of_cov`, `exists_nontrivial_etaFactor_pos_witness`.
-/

public section

noncomputable section

namespace Papers.arxiv_2110_12658

open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise Topology
open Asymptotics Filter MeasureTheory ProbabilityTheory TauCeti.Probability

private local instance instESeminormedAddMonoidMatrixAsymptotics {S : Type*} [Fintype S] :
    ESeminormedAddMonoid (Matrix S S ℝ) := SeminormedAddGroup.toESeminormedAddMonoid

private local instance instContinuousENormMatrixAsymptotics {S : Type*} [Fintype S] :
    ContinuousENorm (Matrix S S ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm _ _ instESeminormedAddMonoidMatrixAsymptotics

/-! ### 1. Sample-Size Scaling Identities -/

section Scaling

/-- Scaling law `multinomialRowCov p n = (n : ℝ)⁻¹ • multinomialRowCov p 1`. -/
theorem multinomialRowCov_eq_inv_smul_one {S : Type*} [DecidableEq S] (p : S → ℝ) (n : ℕ) :
    multinomialRowCov p n = (n : ℝ)⁻¹ • multinomialRowCov p 1 := by simp [multinomialRowCov_def]

/-- Scaling law `GMat P γ M n = (n : ℝ)⁻¹ • GMat P γ M 1`. -/
theorem GMat_eq_inv_smul_one {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (γ : ℝ) (M : Matrix S S ℝ) (n : ℕ) : GMat P γ M n = (n : ℝ)⁻¹ • GMat P γ M 1 := by
  rw [GMat_def, GMatOfCov_def, GMat_def, GMatOfCov_def]
  have hC : (∑ i : S, M i i • multinomialRowCov (P i) n) =
      (n : ℝ)⁻¹ • ∑ i : S, M i i • multinomialRowCov (P i) 1 := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [multinomialRowCov_eq_inv_smul_one, smul_comm]
  rw [hC, Matrix.mul_smul, Matrix.smul_mul, smul_comm]

/-- Scaling law `HMat P γ M n = (n : ℝ)⁻¹ • HMat P γ M 1`. -/
theorem HMat_eq_inv_smul_one {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (γ : ℝ) (M : Matrix S S ℝ) (n : ℕ) : HMat P γ M n = (n : ℝ)⁻¹ • HMat P γ M 1 := by
  rw [HMat_def, HMatOfCov_def, HMat_def, HMatOfCov_def]
  have hL : (∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
      (bellmanOp P γ)⁻¹ * stateDiag i) = (n : ℝ)⁻¹ • ∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ *
        multinomialRowCov (P i) 1 * (bellmanOp P γ)⁻¹ * stateDiag i := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [multinomialRowCov_eq_inv_smul_one, Matrix.mul_smul, Matrix.smul_mul, smul_mul_assoc]
  have hR : (∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
      (bellmanOp P γ)⁻¹) = (n : ℝ)⁻¹ • ∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ *
        multinomialRowCov (P i) 1 * (bellmanOp P γ)⁻¹ := by
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [multinomialRowCov_eq_inv_smul_one, Matrix.mul_smul, Matrix.smul_mul]
  rw [hL, hR, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm]

end Scaling

/-! ### 2. Measurability, Integrability, and Matrix Integral Helpers -/

section IntegrabilityHelpers
section MatrixCLMs
variable {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}

private lemma integrable_matrix_of_bound [IsFiniteMeasure μ] {A : Ω → Matrix S S ℝ}
    (hm : Measurable A) (C : ℝ) (hC : ∀ ω i j, |A ω i j| ≤ C) : Integrable A μ := by
  classical
  have hE (i j : S) := Integrable.of_bound (μ := μ)
    ((@Matrix.measurable_apply S S ℝ _ i j).comp hm).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun ω ↦ hC ω i j)
  have heq : A = fun ω ↦ ∑ i : S, ∑ j : S, (A ω i j) • Matrix.single i j (1 : ℝ) := by
    ext ω a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single b (fun _ _ hj ↦ by simp [hj]) (by simp)]; simp
  exact heq ▸ integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hE i j).smul_const _

private def transposeCLM (S : Type*) : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
  ⟨⟨⟨Matrix.transpose, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩, Continuous.matrix_transpose continuous_id⟩
private def mulLeftCLM (M : Matrix S S ℝ) : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
  ⟨⟨⟨(M * ·), fun _ _ ↦ Matrix.mul_add _ _ _⟩, fun _ _ ↦ Matrix.mul_smul _ _ _⟩,
    continuous_const.matrix_mul continuous_id⟩
private def mulRightCLM (M : Matrix S S ℝ) : Matrix S S ℝ →L[ℝ] Matrix S S ℝ :=
  ⟨⟨⟨(· * M), fun _ _ ↦ Matrix.add_mul _ _ _⟩, fun _ _ ↦ Matrix.smul_mul _ _ _⟩,
    continuous_id.matrix_mul continuous_const⟩
private def quadFormCLM (b : S → ℝ) : Matrix S S ℝ →L[ℝ] ℝ :=
  { toFun := fun A ↦ b ⬝ᵥ (A *ᵥ b),
    map_add' := fun _ _ ↦ by simp [Matrix.add_mulVec, dotProduct_add],
    map_smul' := fun _ _ ↦ by simp [Matrix.smul_mulVec, dotProduct_smul],
    cont := (show Continuous fun A : Matrix S S ℝ ↦ ∑ i : S, ∑ j : S, b i * (A i j * b j) by
      fun_prop).congr fun A ↦ by simp [dotProduct, Matrix.mulVec, Finset.mul_sum] }
private lemma integrable_transpose_asymp {A : Ω → Matrix S S ℝ} (hA : Integrable A μ) :
    Integrable (fun ω ↦ (A ω)ᵀ) μ := (transposeCLM S).integrable_comp hA
private lemma integral_transpose_asymp {A : Ω → Matrix S S ℝ} (hA : Integrable A μ) :
    ∫ ω, (A ω)ᵀ ∂μ = (∫ ω, A ω ∂μ)ᵀ := (transposeCLM S).integral_comp_comm hA
private lemma integrable_mul_left (M : Matrix S S ℝ) {A : Ω → Matrix S S ℝ}
    (hA : Integrable A μ) : Integrable (fun ω ↦ M * A ω) μ := (mulLeftCLM M).integrable_comp hA
private lemma integral_mul_left (M : Matrix S S ℝ) {A : Ω → Matrix S S ℝ} (hA : Integrable A μ) :
    ∫ ω, M * A ω ∂μ = M * ∫ ω, A ω ∂μ := (mulLeftCLM M).integral_comp_comm hA
private lemma integrable_mul_right (M : Matrix S S ℝ) {A : Ω → Matrix S S ℝ}
    (hA : Integrable A μ) : Integrable (fun ω ↦ A ω * M) μ := (mulRightCLM M).integrable_comp hA
private lemma integral_mul_right (M : Matrix S S ℝ) {A : Ω → Matrix S S ℝ}
    (hA : Integrable A μ) : ∫ ω, A ω * M ∂μ = (∫ ω, A ω ∂μ) * M :=
  (mulRightCLM M).integral_comp_comm hA
private lemma integrable_quadForm (b : S → ℝ) {A : Ω → Matrix S S ℝ} (hA : Integrable A μ) :
    Integrable (fun ω ↦ b ⬝ᵥ (A ω *ᵥ b)) μ := (quadFormCLM b).integrable_comp hA
private lemma integral_quadForm (b : S → ℝ) {A : Ω → Matrix S S ℝ} (hA : Integrable A μ) :
    ∫ ω, b ⬝ᵥ (A ω *ᵥ b) ∂μ = b ⬝ᵥ ((∫ ω, A ω ∂μ) *ᵥ b) := (quadFormCLM b).integral_comp_comm hA
private lemma matrix_integral_apply_asymp {A : Ω → Matrix S S ℝ} (hA : Integrable A μ) (j k : S) :
    (∫ ω, A ω ∂μ) j k = ∫ ω, A ω j k ∂μ :=
  (({ toFun := fun B ↦ B j k, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply k).comp (continuous_apply j) } :
    Matrix S S ℝ →L[ℝ] ℝ).integral_comp_comm hA).symm
private lemma integral_traceMul (covB : Matrix S S ℝ) {A : Ω → Matrix S S ℝ}
    (hA : Integrable A μ) : ∫ ω, (covB * A ω).trace ∂μ = (covB * ∫ ω, A ω ∂μ).trace :=
  ({ toFun := fun B ↦ (covB * B).trace,
     map_add' := fun _ _ ↦ by rw [Matrix.mul_add, Matrix.trace_add],
     map_smul' := fun _ _ ↦ by rw [Matrix.mul_smul, Matrix.trace_smul]; rfl,
     cont := (show Continuous fun B : Matrix S S ℝ ↦ ∑ i : S, ∑ j : S, covB i j * B j i by
       fun_prop).congr fun B ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply] } :
    Matrix S S ℝ →L[ℝ] ℝ).integral_comp_comm hA
private lemma measurable_matMul {A B : Ω → Matrix S S ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) := Matrix.measurable_iff.mpr fun _ _ ↦
  Finset.measurable_sum Finset.univ fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix
private lemma measurable_Yhat_asymp [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ)
    {Phat : Ω → Matrix S S ℝ} (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Measurable (fun ω ↦ Yhat P (Phat ω) γ) := by
  simp only [Yhat_def, Zhat_def]
  exact measurable_matMul (Matrix.measurable_iff.mpr fun i j ↦ measurable_const.mul
    (((measurable_pi_apply j).comp (hPhat_meas i)).sub measurable_const)) measurable_const
private lemma measurable_one_sub_Yhat_inv_asymp [DecidableEq S] (P : Matrix S S ℝ) (γ : ℝ)
    {Phat : Ω → Matrix S S ℝ} (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Measurable (fun ω ↦ ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) := by
  have heq : (Inv.inv : Matrix S S ℝ → Matrix S S ℝ) = fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j; rw [Matrix.inv_def]; by_cases h : A.det = 0 <;> simp [h, Ring.inverse]
  exact (heq ▸ Matrix.measurable_iff.mpr fun _ _ ↦ continuous_id.matrix_det.measurable.inv.mul
    continuous_id.matrix_adjugate.measurable.eval_matrix).comp (Matrix.measurable_iff.mpr
      fun _ _ ↦ measurable_const.sub (measurable_Yhat_asymp P γ hPhat_meas).eval_matrix)
end MatrixCLMs

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma abs_Yhat_entry_le_asymp {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (j k : S) :
    |Yhat P Phat γ j k| ≤ 2 * γ / (1 - γ) :=
  let _ : Nonempty S := ⟨j⟩
  (abs_entry_le_matrixLinftyNorm _ j k).trans (matrixLinftyNorm_Yhat_le_two hP hPhat hγ₀ hγ₁)

private lemma abs_one_sub_Yhat_inv_entry_le_asymp {P Phat : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (j k : S) :
    |((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ j k| ≤ (1 + γ) / (1 - γ) :=
  let _ : Nonempty S := ⟨j⟩
  (abs_entry_le_matrixLinftyNorm _ j k).trans
    (matrixLinftyNorm_one_sub_Yhat_inv_le hP hPhat hγ₀ hγ₁)

omit [DecidableEq S] in
private lemma abs_matMul_entry_le {A B : Matrix S S ℝ} {CA CB : ℝ} (hCA0 : 0 ≤ CA)
    (hCA : ∀ i k, |A i k| ≤ CA) (hCB : ∀ k j, |B k j| ≤ CB) (i j : S) :
    |(A * B) i j| ≤ (Fintype.card S : ℝ) * (CA * CB) := by
  rw [Matrix.mul_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (g := fun _ ↦ CA * CB) fun k _ ↦ by
      rw [abs_mul]; exact mul_le_mul (hCA i k) (hCB k j) (abs_nonneg _) hCA0).trans_eq
      (by simp [nsmul_eq_mul]))

omit [DecidableEq S] in
private lemma abs_triple_matMul_entry_le {A M B : Matrix S S ℝ} {CA CB : ℝ} (hCA0 : 0 ≤ CA)
    (hCA : ∀ r s, |A r s| ≤ CA) (hCB : ∀ r s, |B r s| ≤ CB) (i j : S) :
    |(A * M * B) i j| ≤ CA * (∑ r : S, ∑ s : S, |M r s|) * CB := by
  have heq : (A * M * B) i j = ∑ r : S, ∑ s : S, A i r * M r s * B s j := by
    simp only [Matrix.mul_apply, Finset.sum_mul]; exact Finset.sum_comm
  rw [heq]; exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun r _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ ↦ by
      simp only [abs_mul]; exact mul_le_mul (mul_le_mul (hCA i r) le_rfl (abs_nonneg _) hCA0)
        (hCB s j) (abs_nonneg _) (by positivity))).trans_eq
    (by simp_rw [← Finset.sum_mul, ← Finset.mul_sum]))

omit [DecidableEq S] in
private lemma integrable_conj_asymp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {A : Ω → Matrix S S ℝ} (hA : Measurable A) (M : Matrix S S ℝ)
    {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ ω r s, |A ω r s| ≤ C) :
    Integrable (fun ω ↦ (A ω)ᵀ * M * A ω) μ :=
  integrable_matrix_of_bound (measurable_matMul (measurable_matMul
    (Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix) measurable_const) hA) _
    fun ω i j ↦ abs_triple_matMul_entry_le hC0 (fun r s ↦ hC ω s r) (hC ω) i j

private lemma integrable_Yhat_powers {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Integrable (fun ω ↦ Yhat P (Phat ω) γ) μ ∧ Integrable (fun ω ↦ (Yhat P (Phat ω) γ) ^ 2) μ ∧
    Integrable (fun ω ↦ ((Yhat P (Phat ω) γ)ᵀ) ^ 2) μ ∧
    Integrable (fun ω ↦
      Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) μ := by
  have hY := measurable_Yhat_asymp P γ hPhat_meas
  let B := 2 * γ / (1 - γ); let N := (Fintype.card S : ℝ); let R := (1 + γ) / (1 - γ)
  have hB : 0 ≤ B := div_nonneg (by positivity) (sub_nonneg.mpr hγ₁.le)
  have hYbd (ω : Ω) := abs_Yhat_entry_le_asymp hP (hPhat ω) hγ₀ hγ₁
  have hY2_bd (ω : Ω) (r s : S) : |(Yhat P (Phat ω) γ ^ 2) r s| ≤ N * (B * B) := by
    simpa only [sq] using abs_matMul_entry_le hB (hYbd ω) (hYbd ω) r s
  have hY2 : Integrable (fun ω ↦ (Yhat P (Phat ω) γ) ^ 2) μ := integrable_matrix_of_bound
    (by simpa only [sq] using measurable_matMul hY hY) (N * (B * B)) hY2_bd
  refine ⟨integrable_matrix_of_bound hY B hYbd, hY2, (integrable_transpose_asymp hY2).congr
    (Filter.Eventually.of_forall fun ω ↦ by
      change ((Yhat P (Phat ω) γ) ^ 2)ᵀ = ((Yhat P (Phat ω) γ)ᵀ) ^ 2
      rw [sq, sq, Matrix.transpose_mul]),
    integrable_matrix_of_bound (measurable_matMul
      (by simpa only [pow_three] using measurable_matMul hY (measurable_matMul hY hY))
      (measurable_one_sub_Yhat_inv_asymp P γ hPhat_meas)) (N * (N * (N * (B * B) * B) * R))
      fun ω i j ↦ abs_matMul_entry_le (CA := N * (N * (B * B) * B)) (CB := R) (by positivity)
        (fun r s ↦ by
          rw [pow_succ]; exact abs_matMul_entry_le (by positivity) (hY2_bd ω) (hYbd ω) r s)
        (fun a b ↦ abs_one_sub_Yhat_inv_entry_le_asymp hP (hPhat ω) hγ₀ hγ₁ a b) i j⟩

private lemma integrable_empMSE_h1_h2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ) :
    Integrable (fun ω ↦
      b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)))) μ ∧
    Integrable (fun ω ↦
      weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) μ := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, hbhat_memLp, _, _, _, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hR := measurable_one_sub_Yhat_inv_asymp P γ hPhat_meas
  let R (ω : Ω) := ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹
  have heq1 : (fun ω ↦ b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)))) =
      fun ω ↦ ∑ i : S, ∑ j : S, ∑ k : S, (b i * M i j) * (R ω j k * bhat ω k) := by
    funext ω; rw [bellmanOp_mulVec_naiveSol_eq hP (hPhat ω) hγ₀ hγ₁ (bhat ω)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hQ_meas : Measurable (fun ω ↦ (R ω)ᵀ * M * R ω) := measurable_matMul
    (measurable_matMul (Matrix.measurable_iff.mpr fun _ _ ↦ hR.eval_matrix) measurable_const) hR
  have hB : 0 ≤ (1 + γ) / (1 - γ) := div_nonneg (by linarith) (sub_nonneg.mpr hγ₁.le)
  have heq2 : (fun ω ↦
      weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω)) =
      fun ω ↦ ∑ j : S, ∑ k : S, ((R ω)ᵀ * M * R ω) j k * (bhat ω j * bhat ω k) := by
    funext ω; rw [weightedResidualSq_def, bellmanOp_mulVec_naiveSol_eq hP (hPhat ω) hγ₀ hγ₁ _,
      show (R ω *ᵥ bhat ω) ⬝ᵥ (M *ᵥ (R ω *ᵥ bhat ω)) = bhat ω ⬝ᵥ (((R ω)ᵀ * M * R ω) *ᵥ bhat ω)
        from by symm; rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          Matrix.vecMul_transpose]]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  refine ⟨heq1 ▸ integrable_finsetSum Finset.univ fun _ _ ↦ integrable_finsetSum Finset.univ
    fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      (((hbhat_memLp k).integrable one_le_two).bdd_mul
        ((@Matrix.measurable_apply S S ℝ _ j k).comp hR).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]
          exact abs_one_sub_Yhat_inv_entry_le_asymp hP (hPhat ω) hγ₀ hγ₁ j k)).const_mul _,
    heq2 ▸ integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun k _ ↦
      ((hbhat_memLp j).integrable_mul (hbhat_memLp k)).bdd_mul
        ((@Matrix.measurable_apply S S ℝ _ j k).comp hQ_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs]; exact abs_triple_matMul_entry_le hB
            (fun r s ↦ abs_one_sub_Yhat_inv_entry_le_asymp hP (hPhat ω) hγ₀ hγ₁ s r)
            (fun r s ↦ abs_one_sub_Yhat_inv_entry_le_asymp hP (hPhat ω) hγ₀ hγ₁ r s) j k)⟩

omit [DecidableEq S] in
private lemma abs_sum_mul_integral_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (w : S → S → ℝ) (F : Ω → S → S → ℝ) :
    |∑ a : S, ∑ d : S, w a d * ∫ ω, F ω a d ∂μ| ≤
      ∑ a : S, ∑ d : S, |w a d| * ∫ ω, |F ω a d| ∂μ :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (abs_nonneg _)))

omit [DecidableEq S] in
private def numRemConst (b : S → ℝ) (γ : ℝ) (M : Matrix S S ℝ) : ℝ :=
  (∑ a : S, ∑ d : S, |b a * b d|) * (∑ i : S, ∑ j : S, |M i j|) *
    ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
      ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2))
omit [DecidableEq S] in
private lemma numRemConst_nonneg (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : Matrix S S ℝ) : 0 ≤ numRemConst b γ M := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  dsimp only [numRemConst]; positivity
omit [DecidableEq S] in
private def denRemConst (b : S → ℝ) (γ : ℝ) (M : Matrix S S ℝ) (C_cov : ℝ) : ℝ :=
  (∑ a : S, ∑ d : S, (|b a * b d| + C_cov)) *
    secondOrderRemEntryConst (Fintype.card S) γ (∑ i : S, ∑ j : S, |M i j|)
omit [DecidableEq S] in
private lemma denRemConst_nonneg (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1)
    (M : Matrix S S ℝ) {C_cov : ℝ} (hC : 0 ≤ C_cov) : 0 ≤ denRemConst b γ M C_cov :=
  mul_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    add_nonneg (abs_nonneg _) hC) (secondOrderRemEntryConst_nonneg _ hγ₀ hγ₁
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

end IntegrabilityHelpers

/-! ### 3. Finite-`n` Numerator, Denominator, and `empMSE` Remainder Bounds -/

section FiniteNBounds
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Non-asymptotic `O(n^{-3/2})` bound on the numerator second-order truncation error. -/
theorem abs_num_sub_secondOrder_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (hM : M.IsSymm)
    {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ) :
    |∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) ∂μ -
        (b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n₀ *ᵥ b))| ≤
      ((∑ a : S, ∑ d : S, |b a * b d|) * (∑ i : S, ∑ j : S, |M i j|) *
        ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
          ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2))) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hunb := isUnbiasedRowIndepModel_of_isMultinomialModel hmodel
  obtain ⟨hprob, hn, hPhat, hPhat_meas, _, _, _, _, hmult⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  obtain ⟨hY, hY2, hYt2, hR3⟩ := integrable_Yhat_powers (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  let R₃ (ω : Ω) := Yhat P (Phat ω) γ ^ 3 * ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹
  have hMY := integrable_mul_left M hY; have hMR3 := integrable_mul_left M hR3
  have hP₂_01 : Integrable (fun ω ↦ M + M * Yhat P (Phat ω) γ) μ := (integrable_const M).add hMY
  have hP₂_half : Integrable (fun ω ↦
      (1 / 2 : ℝ) • (((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M + M * (Yhat P (Phat ω) γ) ^ 2)) μ :=
    ((integrable_mul_right M hYt2).add (integrable_mul_left M hY2)).smul (1 / 2 : ℝ)
  let P₂ (ω : Ω) := M + M * Yhat P (Phat ω) γ +
    (1 / 2 : ℝ) • (((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M + M * (Yhat P (Phat ω) γ) ^ 2)
  have hP₂ : Integrable P₂ μ := hP₂_01.add hP₂_half
  have hC_cov : (fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ) = fun i ↦ multinomialRowCov (P i) n₀ :=
    funext fun i ↦ let ⟨_, hL, hE⟩ := hmult i; covMatrixRV_multinomial_row hP (hn i) i hL hE
  have hP₂_exp : ∫ ω, P₂ ω ∂μ = M + (1 / 2 : ℝ) • HMat P γ M n₀ := by
    dsimp only [P₂]; rw [integral_add hP₂_01 hP₂_half, integral_add (integrable_const M) hMY,
      integral_const, probReal_univ, one_smul, integral_mul_left M hY,
      integral_Yhat_eq_zero hP hγ₀ hγ₁ hunb, Matrix.mul_zero, add_zero, integral_smul,
      integral_Yhat_secondOrder_symm hP hγ₀ hγ₁ M hunb, hC_cov, HMat_def]
  have hpt (ω : Ω) : b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) =
      b ⬝ᵥ (P₂ ω *ᵥ b) + b ⬝ᵥ ((M * R₃ ω) *ᵥ b) := by
    have hsym : b ⬝ᵥ ((((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) *ᵥ b) =
        b ⬝ᵥ ((M * (Yhat P (Phat ω) γ) ^ 2) *ᵥ b) := by
      rw [show ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M = (M * (Yhat P (Phat ω) γ) ^ 2)ᵀ by
        rw [Matrix.transpose_mul, hM.eq, sq, sq, Matrix.transpose_mul], Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, dotProduct_comm]
    dsimp only [P₂]; rw [Matrix.mulVec_mulVec, inv_one_sub_eq_quadratic_add_rem
      (isUnit_one_sub_Yhat hP (hPhat ω) hγ₀ hγ₁), Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_one]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
      dotProduct_smul, smul_eq_mul, hsym]; ring
  have hdiff : ∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) ∂μ -
        (b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n₀ *ᵥ b)) =
      ∑ a : S, ∑ d : S, (b a * b d) * ∫ ω, (M * R₃ ω) a d ∂μ := by
    simp_rw [hpt]; rw [integral_add (integrable_quadForm b hP₂) (integrable_quadForm b hMR3),
      integral_quadForm b hP₂, integral_quadForm b hMR3, hP₂_exp, Matrix.add_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_sub_cancel_left]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun d _ ↦ by rw [matrix_integral_apply_asymp hMR3 a d]; ring
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ₁
  rw [hdiff]; exact (abs_sum_mul_integral_le (fun a d ↦ b a * b d) _).trans
    ((Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left
      ((integral_abs_numRem_entry_le hP hmodel hγ₀ hγ₁ M a d).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg
          fun j _ ↦ abs_nonneg (M i j)) (Finset.mem_univ a)) (by positivity)) (by positivity)))
      (abs_nonneg _)).trans_eq (by simp_rw [← Finset.sum_mul, mul_assoc]))

omit [DecidableEq S] in
private lemma quad_add_trace_eq (b : S → ℝ) {covB : Matrix S S ℝ} (hcov : covB.IsSymm)
    (E : Matrix S S ℝ) :
    b ⬝ᵥ (E *ᵥ b) + (covB * E).trace = ∑ a : S, ∑ d : S, (b a * b d + covB a d) * E a d := by
  have hq : b ⬝ᵥ (E *ᵥ b) = ∑ a : S, ∑ d : S, (b a * b d) * E a d := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have ht : (covB * E).trace = ∑ a : S, ∑ d : S, covB a d * E a d := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ by rw [hcov.apply d a]
  simp_rw [hq, ht, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
    Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Non-asymptotic `O(n^{-3/2})` bound on the denominator second-order truncation error. -/
theorem abs_den_sub_secondOrder_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ)
    {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ) :
    |((∫ ω, b ⬝ᵥ (((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) *ᵥ b) ∂μ) +
        (∫ ω, (covMatrixRV bhat μ * ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ)) -
        (b ⬝ᵥ ((M + GMat P γ M n₀ + HMat P γ M n₀) *ᵥ b) +
          (covMatrixRV bhat μ * (M + GMat P γ M n₀ + HMat P γ M n₀)).trace)| ≤
      (∑ a : S, ∑ d : S, (|b a * b d| + |covMatrixRV bhat μ a d|)) *
        secondOrderRemEntryConst (Fintype.card S) γ (∑ i : S, ∑ j : S, |M i j|) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hunb := isUnbiasedRowIndepModel_of_isMultinomialModel hmodel
  obtain ⟨hprob, hn, hPhat, hPhat_meas, _, _, _, _, hmult⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  obtain ⟨hY, hY2, hYt2, _⟩ := integrable_Yhat_powers (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  let Q (ω : Ω) := (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
    ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹
  let g01 (ω : Ω) := M + M * Yhat P (Phat ω) γ; let g2 (ω : Ω) := (Yhat P (Phat ω) γ)ᵀ * M
  let g3 (ω : Ω) := (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ
  let g4 (ω : Ω) := ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M + M * (Yhat P (Phat ω) γ) ^ 2
  let Q₂ (ω : Ω) := g01 ω + g2 ω + g3 ω + g4 ω
  have hMY := integrable_mul_left M hY
  have hg01 : Integrable g01 μ := (integrable_const M).add hMY
  have hg2 : Integrable g2 μ := integrable_mul_right M (integrable_transpose_asymp hY)
  have hg3 : Integrable g3 μ := integrable_conj_asymp (measurable_Yhat_asymp P γ hPhat_meas) M
    (div_nonneg (by positivity) (sub_nonneg.mpr hγ₁.le))
    fun ω ↦ abs_Yhat_entry_le_asymp hP (hPhat ω) hγ₀ hγ₁
  have hg4 : Integrable g4 μ := (integrable_mul_right M hYt2).add (integrable_mul_left M hY2)
  have hg012 : Integrable (fun ω ↦ g01 ω + g2 ω) μ := hg01.add hg2
  have hg0123 : Integrable (fun ω ↦ g01 ω + g2 ω + g3 ω) μ := hg012.add hg3
  have hQ : Integrable Q μ := integrable_conj_asymp
    (measurable_one_sub_Yhat_inv_asymp P γ hPhat_meas) M
    (div_nonneg (by linarith) (sub_nonneg.mpr hγ₁.le))
    fun ω ↦ abs_one_sub_Yhat_inv_entry_le_asymp hP (hPhat ω) hγ₀ hγ₁
  have hQ₂ : Integrable Q₂ μ := hg0123.add hg4
  have hE : Integrable (fun ω ↦ Q ω - Q₂ ω) μ := hQ.sub hQ₂
  have hQ₂_exp : ∫ ω, Q₂ ω ∂μ = M + GMat P γ M n₀ + HMat P γ M n₀ := by
    have hC : (fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ) = fun i ↦ multinomialRowCov (P i) n₀ :=
      funext fun i ↦ let ⟨_, hL, hE⟩ := hmult i; covMatrixRV_multinomial_row hP (hn i) i hL hE
    dsimp only [Q₂]; rw [integral_add hg0123 hg4, integral_add hg012 hg3, integral_add hg01 hg2,
      show ∫ ω, g01 ω ∂μ = M from by
        dsimp only [g01]; rw [integral_add (integrable_const M) hMY, integral_const,
          probReal_univ, one_smul, integral_mul_left M hY, integral_Yhat_eq_zero hP hγ₀ hγ₁ hunb,
          Matrix.mul_zero, add_zero],
      show ∫ ω, g2 ω ∂μ = 0 from by
        dsimp only [g2]; rw [integral_mul_right M (integrable_transpose_asymp hY),
          integral_transpose_asymp hY, integral_Yhat_eq_zero hP hγ₀ hγ₁ hunb,
          Matrix.transpose_zero, Matrix.zero_mul],
      show ∫ ω, g3 ω ∂μ = GMat P γ M n₀ from by
        dsimp only [g3]; rw [integral_Yhat_transpose_mul_M_mul_Yhat hP hγ₀ hγ₁ M hunb, hC,
          GMat_def],
      show ∫ ω, g4 ω ∂μ = HMat P γ M n₀ from by
        dsimp only [g4]; rw [integral_Yhat_secondOrder_symm hP hγ₀ hγ₁ M hunb, hC, HMat_def],
      add_zero, add_assoc]
  have hdiff : ((∫ ω, b ⬝ᵥ (Q ω *ᵥ b) ∂μ) + (∫ ω, (covMatrixRV bhat μ * Q ω).trace ∂μ)) -
        (b ⬝ᵥ ((M + GMat P γ M n₀ + HMat P γ M n₀) *ᵥ b) +
          (covMatrixRV bhat μ * (M + GMat P γ M n₀ + HMat P γ M n₀)).trace) =
      ∑ a : S, ∑ d : S, (b a * b d + covMatrixRV bhat μ a d) * ∫ ω, (Q ω - Q₂ ω) a d ∂μ := by
    rw [integral_quadForm b hQ, integral_traceMul (covMatrixRV bhat μ) hQ,
      show (b ⬝ᵥ ((∫ ω, Q ω ∂μ) *ᵥ b) + (covMatrixRV bhat μ * ∫ ω, Q ω ∂μ).trace) -
          (b ⬝ᵥ ((M + GMat P γ M n₀ + HMat P γ M n₀) *ᵥ b) +
            (covMatrixRV bhat μ * (M + GMat P γ M n₀ + HMat P γ M n₀)).trace) =
          b ⬝ᵥ ((∫ ω, (Q ω - Q₂ ω) ∂μ) *ᵥ b) + (covMatrixRV bhat μ * ∫ ω, (Q ω - Q₂ ω) ∂μ).trace
        from by rw [integral_sub hQ hQ₂, hQ₂_exp, Matrix.sub_mulVec, dotProduct_sub,
          Matrix.mul_sub, Matrix.trace_sub]; ring, quad_add_trace_eq b (isSymm_covMatrixRV bhat μ)]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun d _ ↦ by
      rw [matrix_integral_apply_asymp hE a d]
  have hQ₂_pt (ω : Ω) : Q₂ ω = M + M * Yhat P (Phat ω) γ + M * Yhat P (Phat ω) γ ^ 2 +
      (Yhat P (Phat ω) γ)ᵀ * M + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M +
      (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ := by dsimp only [Q₂, g01, g2, g3, g4]; abel
  rw [hdiff]; exact (abs_sum_mul_integral_le _ _).trans ((Finset.sum_le_sum fun a _ ↦
    Finset.sum_le_sum fun d _ ↦ mul_le_mul (abs_add_le _ _)
      (by simp_rw [hQ₂_pt]; exact integral_abs_denRem_entry_le hP hmodel hγ₀ hγ₁ M a d)
      (integral_nonneg fun _ ↦ abs_nonneg _) (by positivity)).trans_eq
    (by simp_rw [← Finset.sum_mul, mul_assoc]))

/-- Second-order Taylor approximation `MSE_approx(ε)` to `empMSE`. -/
def empMSEApprox (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ) (n : ℕ)
    (ε : ℝ) : ℝ :=
  (1 - ε) ^ 2 * (b ⬝ᵥ (M *ᵥ b)) + (b ⬝ᵥ (GMat P γ M n *ᵥ b) + b ⬝ᵥ (HMat P γ M n *ᵥ b) +
    (covB * (M + GMat P γ M n + HMat P γ M n)).trace) * ε ^ 2 - (b ⬝ᵥ (HMat P γ M n *ᵥ b)) * ε

/-- Definitional formula for `empMSEApprox`. -/
lemma empMSEApprox_def (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ) (n : ℕ)
    (ε : ℝ) :
    empMSEApprox P b γ M covB n ε = (1 - ε) ^ 2 * (b ⬝ᵥ (M *ᵥ b)) +
      (b ⬝ᵥ (GMat P γ M n *ᵥ b) + b ⬝ᵥ (HMat P γ M n *ᵥ b) +
        (covB * (M + GMat P γ M n + HMat P γ M n)).trace) * ε ^ 2 -
      (b ⬝ᵥ (HMat P γ M n *ᵥ b)) * ε := (rfl)

private lemma empMSE_sub_approx_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) (hM : M.IsSymm) {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ) (ε : ℝ) :
    empMSE P b γ M Phat bhat μ ε - empMSEApprox P b γ M (covMatrixRV bhat μ) n₀ ε =
      ε ^ 2 * (((∫ ω, b ⬝ᵥ (((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) *ᵥ b) ∂μ) +
          (∫ ω, (covMatrixRV bhat μ * ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ)) -
          (b ⬝ᵥ ((M + GMat P γ M n₀ + HMat P γ M n₀) *ᵥ b) +
            (covMatrixRV bhat μ * (M + GMat P γ M n₀ + HMat P γ M n₀)).trace)) -
      2 * ε * (∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) ∂μ -
          (b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n₀ *ᵥ b))) := by
  obtain ⟨hprob, _, hPhat, hPhat_meas, hbhat_memLp, hbhat_mean, _, hind, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n₀) Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  obtain ⟨h1, h2⟩ := integrable_empMSE_h1_h2 hP b hγ₀ hγ₁ M hmodel
  rw [empMSE_eq_quadratic hP b hγ₀ hγ₁ hM h1 h2 ε,
    num_eq_integral_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind,
    den_eq_integral_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind,
    empMSEApprox_def]; simp only [Matrix.add_mulVec, dotProduct_add]; ring

/-- Explicit finite-`n` `O(n^{-3/2})` error bound between `empMSE` and `empMSEApprox`. -/
theorem abs_empMSE_sub_approx_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) (hM : M.IsSymm) {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ) (ε : ℝ) :
    |empMSE P b γ M Phat bhat μ ε - empMSEApprox P b γ M (covMatrixRV bhat μ) n₀ ε| ≤
      (ε ^ 2 * ((∑ a : S, ∑ d : S, (|b a * b d| + |covMatrixRV bhat μ a d|)) *
          secondOrderRemEntryConst (Fintype.card S) γ (∑ i : S, ∑ j : S, |M i j|)) +
        2 * |ε| * ((∑ a : S, ∑ d : S, |b a * b d|) * (∑ i : S, ∑ j : S, |M i j|) *
          ((Fintype.card S : ℝ) ^ 3 * ((1 + γ) / (1 - γ)) *
            ((1 - γ)⁻¹ ^ 3 * (Fintype.card S : ℝ) ^ 3 * γ ^ 3 * 2)))) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) := by
  rw [empMSE_sub_approx_eq hP b hγ₀ hγ₁ M hM hmodel ε]
  exact ((abs_sub _ _).trans_eq (by
    rw [abs_mul, abs_mul, abs_mul, abs_sq, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])).trans
    ((add_le_add (mul_le_mul_of_nonneg_left (abs_den_sub_secondOrder_le hP b hγ₀ hγ₁ M hmodel)
      (sq_nonneg ε)) (mul_le_mul_of_nonneg_left
        (abs_num_sub_secondOrder_le hP b hγ₀ hγ₁ M hM hmodel) (by positivity))).trans_eq (by ring))

private lemma abs_den_sub_secondOrder_le_of_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {C_cov : ℝ} (hC : ∀ i j, |covMatrixRV bhat μ i j| ≤ C_cov) :
    |((∫ ω, b ⬝ᵥ (((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) *ᵥ b) ∂μ) +
        (∫ ω, (covMatrixRV bhat μ * ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ)) -
        (b ⬝ᵥ ((M + GMat P γ M n₀ + HMat P γ M n₀) *ᵥ b) +
          (covMatrixRV bhat μ * (M + GMat P γ M n₀ + HMat P γ M n₀)).trace)| ≤
      denRemConst b γ M C_cov * (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) :=
  (abs_den_sub_secondOrder_le hP b hγ₀ hγ₁ M hmodel).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun d _ ↦
      add_le_add le_rfl (hC a d)) (secondOrderRemEntryConst_nonneg _ hγ₀ hγ₁
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) (by positivity))

private lemma abs_empMSE_sub_approx_le_of_cov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) (hM : M.IsSymm) {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ)
    {C_cov : ℝ} (hC : ∀ i j, |covMatrixRV bhat μ i j| ≤ C_cov) (ε : ℝ) :
    |empMSE P b γ M Phat bhat μ ε - empMSEApprox P b γ M (covMatrixRV bhat μ) n₀ ε| ≤
      (ε ^ 2 * denRemConst b γ M C_cov + 2 * |ε| * numRemConst b γ M) *
        (n₀ : ℝ) ^ (-(3 / 2 : ℝ)) :=
  (abs_empMSE_sub_approx_le hP b hγ₀ hγ₁ M hM hmodel ε).trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun d _ ↦ add_le_add le_rfl (hC a d))
      (secondOrderRemEntryConst_nonneg _ hγ₀ hγ₁ (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))) (sq_nonneg ε))
      (by dsimp only [numRemConst]; rfl)) (by positivity))

end FiniteNBounds

/-! ### 4. Positive-Definiteness Perturbation and Asymptotics of Objective and Optimizer -/

section Lemma2_2
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma isSymm_GMat_of_mat (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (n : ℕ) :
    (GMat P γ M n).IsSymm := by
  rw [GMat_def, GMatOfCov_def]; refine Matrix.IsSymm.smul ?_ _
  have hsum : (∑ i : S, M i i • multinomialRowCov (P i) n).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Matrix.transpose_smul, (isSymm_multinomialRowCov (P i) n).eq]
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hsum.eq, Matrix.mul_assoc]

private lemma isSymm_HMat_of_isSymm (P : Matrix S S ℝ) (γ : ℝ) {M : Matrix S S ℝ}
    (hM : M.IsSymm) (n : ℕ) : (HMat P γ M n).IsSymm := by
  rw [HMat_def, HMatOfCov_def]; refine Matrix.IsSymm.smul ?_ _
  have hsd (i : S) : (stateDiag i : Matrix S S ℝ)ᵀ = stateDiag i := by
    rw [stateDiag_def]; exact Matrix.diagonal_transpose _
  have htr : (∑ i : S, ((bellmanOp P γ)⁻¹)ᵀ * multinomialRowCov (P i) n *
      (bellmanOp P γ)⁻¹ * stateDiag i)ᵀ = ∑ i : S, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ *
        multinomialRowCov (P i) n * (bellmanOp P γ)⁻¹ := by
    rw [Matrix.transpose_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hsd i,
        (isSymm_multinomialRowCov (P i) n).eq, Matrix.mul_assoc]
  have htr2 := congr_arg Matrix.transpose htr; rw [Matrix.transpose_transpose] at htr2
  rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul, hM.eq,
    htr, ← htr2, add_comm]

omit [DecidableEq S] in
private lemma exists_pos_eigenvalue_lower_bound [Nonempty S] {M : Matrix S S ℝ}
    (hM_pd : M.PosDef) : ∃ lam > 0, ∀ x : S → ℝ, lam * (x ⬝ᵥ x) ≤ x ⬝ᵥ (M *ᵥ x) := by
  classical
  have hM := hM_pd.isHermitian; let lam := Finset.univ.inf' Finset.univ_nonempty hM.eigenvalues
  refine ⟨lam, (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM_pd.eigenvalues_pos i,
    fun x ↦ ?_⟩
  let U : Matrix S S ℝ := (hM.eigenvectorUnitary : Matrix S S ℝ); let y : S → ℝ := Uᵀ *ᵥ x
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa only [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
      id_eq, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hM.spectral_theorem
  have hUUt : U * Uᵀ = 1 := by
    simp [U, ← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
  have hy_norm : y ⬝ᵥ y = x ⬝ᵥ x := by
    dsimp only [y]; rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec,
      hUUt, Matrix.one_mulVec]
  have hquad : x ⬝ᵥ (M *ᵥ x) = ∑ i : S, hM.eigenvalues i * y i ^ 2 := by
    conv_lhs => rw [hspec]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose]
    change y ⬝ᵥ (Matrix.diagonal hM.eigenvalues *ᵥ y) = _
    simp only [dotProduct, Matrix.mulVec_diagonal]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hy_norm, hquad, show lam * (y ⬝ᵥ y) = ∑ i : S, lam * y i ^ 2 by
    simp only [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  exact Finset.sum_le_sum fun i _ ↦
    mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg (y i))

omit [DecidableEq S] in
private lemma abs_dotProduct_mulVec_le_sum_abs_mul_dotProduct (E : Matrix S S ℝ) (x : S → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (∑ i : S, ∑ j : S, |E i j|) * (x ⬝ᵥ x) := by
  have hdp : x ⬝ᵥ (E *ᵥ x) = ∑ i : S, ∑ j : S, E i j * (x i * x j) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsq (k : S) : x k ^ 2 ≤ x ⬝ᵥ x := by
    simpa only [dotProduct, ← sq] using
      Finset.single_le_sum (f := fun m ↦ x m ^ 2) (fun m _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hle (i j : S) : |x i * x j| ≤ x ⬝ᵥ x := by
    rw [abs_mul]; nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|), hsq i, hsq j]
  rw [hdp]; calc |∑ i : S, ∑ j : S, E i j * (x i * x j)|
      ≤ ∑ i : S, |∑ j : S, E i j * (x i * x j)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : S, ∑ j : S, |E i j * (x i * x j)| :=
        Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : S, ∑ j : S, |E i j| * (x ⬝ᵥ x) := Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum fun _ _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hle _ _) (abs_nonneg _)
    _ = (∑ i : S, ∑ j : S, |E i j|) * (x ⬝ᵥ x) := by simp_rw [← Finset.sum_mul]

private lemma eventually_posDef_add_GMat_add_HMat [Nonempty S] (P : Matrix S S ℝ) (γ : ℝ)
    {M : Matrix S S ℝ} (hM_pd : M.PosDef) :
    ∀ᶠ n : ℕ in atTop, (M + GMat P γ M n + HMat P γ M n).PosDef := by
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  obtain ⟨lam, hlam_pos, hlam⟩ := exists_pos_eigenvalue_lower_bound hM_pd
  let E₁ := GMat P γ M 1 + HMat P γ M 1; let C₁ := ∑ i : S, ∑ j : S, |E₁ i j|
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * C₁ / lam)
  filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right N₀ 1) hn)
  have hN₀_lt : 2 * C₁ / lam < (n : ℝ) :=
    lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr
    ((hM_symm.add (isSymm_GMat_of_mat P γ M n)).add (isSymm_HMat_of_isSymm P γ hM_symm n)))
    fun x hx ↦ ?_
  have hxx_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨i₀, hi₀⟩ : ∃ i : S, x i ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
    simpa only [dotProduct, ← sq] using lt_of_lt_of_le (sq_pos_iff.mpr hi₀)
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i₀))
  rw [star_trivial, show M + GMat P γ M n + HMat P γ M n = M + (n : ℝ)⁻¹ • E₁ from by
    rw [add_assoc, GMat_eq_inv_smul_one, HMat_eq_inv_smul_one, ← smul_add],
    Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hE : |(n : ℝ)⁻¹ * (x ⬝ᵥ (E₁ *ᵥ x))| ≤ (lam / 2) * (x ⬝ᵥ x) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    refine (mul_le_mul_of_nonneg_left (abs_dotProduct_mulVec_le_sum_abs_mul_dotProduct E₁ x)
      (inv_nonneg.mpr hn_pos.le)).trans ?_
    rw [← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ hxx_pos.le
    rw [inv_mul_le_iff₀ hn_pos]; have hmul := mul_lt_mul_of_pos_left hN₀_lt hlam_pos
    nlinarith [mul_div_cancel₀ (2 * C₁) hlam_pos.ne']
  have h1 := hlam x; have h2 := neg_le_of_abs_le hE; nlinarith

private lemma eventually_denApprox_and_epsApprox_bounds
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {μ : ∀ n, Measure (Ω n)}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} (hb : b ≠ 0) (γ : ℝ)
    {M : Matrix S S ℝ} (hM_pd : M.PosDef) {Phat : ∀ n, Ω n → Matrix S S ℝ}
    {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)) :
    0 < b ⬝ᵥ (M *ᵥ b) ∧
    (∀ᶠ n : ℕ in atTop, (b ⬝ᵥ (M *ᵥ b)) / 2 ≤ b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
      (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace) ∧
    (∀ᶠ n : ℕ in atTop, |epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n| ≤ 3) := by
  have hne : Nonempty S := by
    by_contra h; rw [not_nonempty_iff] at h; exact hb (Subsingleton.elim b 0)
  let m0 := b ⬝ᵥ (M *ᵥ b)
  have hm0 : 0 < m0 := by simpa only [m0, star_trivial] using hM_pd.dotProduct_mulVec_pos hb
  let g1 := b ⬝ᵥ (GMat P γ M 1 *ᵥ b); let h1 := b ⬝ᵥ (HMat P γ M 1 *ᵥ b)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * (|g1| + |h1|) / m0)
  have hmain : ∀ᶠ n : ℕ in atTop,
      m0 / 2 ≤ b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace ∧
      |epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n| ≤ 3 := by
    filter_upwards [eventually_posDef_add_GMat_add_HMat P γ hM_pd,
      eventually_ge_atTop (max N₁ 1)] with n hpd_n hn
    have hn_ge1 : 1 ≤ n := le_trans (le_max_right N₁ 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
    have hN₁_lt : 2 * (|g1| + |h1|) / m0 < (n : ℝ) :=
      lt_of_lt_of_le hN₁ (by exact_mod_cast le_trans (le_max_left N₁ 1) hn)
    obtain ⟨hprob, _, _, _, hbhat_memLp, _, _, _, _⟩ :=
      (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)).mp (hmodel n hn_ge1)
    have : IsProbabilityMeasure (μ n) := hprob
    have ht_nn : 0 ≤ (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace :=
      (posSemidef_covMatrixRV hbhat_memLp).trace_mul_nonneg hpd_n.posSemidef
    have hg_eq : b ⬝ᵥ (GMat P γ M n *ᵥ b) = (n : ℝ)⁻¹ * g1 := by
      rw [GMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hh_eq : b ⬝ᵥ (HMat P γ M n *ᵥ b) = (n : ℝ)⁻¹ * h1 := by
      rw [HMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hgh_bd : |(n : ℝ)⁻¹ * g1| + |(n : ℝ)⁻¹ * h1| ≤ m0 / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos), ← mul_add, inv_mul_le_iff₀ hn_pos]
      have hmul := mul_lt_mul_of_pos_left hN₁_lt hm0
      nlinarith [mul_div_cancel₀ (2 * (|g1| + |h1|)) hm0.ne']
    have hden_ge : m0 / 2 ≤ b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace := by
      simp only [Matrix.add_mulVec, dotProduct_add, hg_eq, hh_eq]
      linarith [neg_le_of_abs_le (abs_add_le ((n : ℝ)⁻¹ * g1) ((n : ℝ)⁻¹ * h1))]
    have hnum_le : |b ⬝ᵥ ((M + (1 / 2 : ℝ) • HMat P γ M n) *ᵥ b)| ≤ 3 / 2 * m0 := by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, hh_eq]
      have h3 : |(1 / 2 : ℝ) * ((n : ℝ)⁻¹ * h1)| ≤ m0 / 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith [abs_nonneg ((n : ℝ)⁻¹ * g1)]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos hm0]; linarith)
    have hden_pos : 0 < b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace := by linarith
    refine ⟨hden_ge, ?_⟩
    rw [epsApprox_def, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]; nlinarith
  exact ⟨hm0, hmain.mono fun _ h ↦ h.1, hmain.mono fun _ h ↦ h.2⟩

/-- Second-order asymptotic error `empMSE(ε) - empMSEApprox(ε) = O(n^{-3/2})`. -/
theorem empMSE_sub_approx_isBigO {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (hM : M.IsSymm)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hcov : ∃ C_cov : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov)
    (ε : ℝ) :
    (fun n : ℕ ↦ empMSE P b γ M (Phat n) (bhat n) (μ n) ε -
        empMSEApprox P b γ M (covMatrixRV (bhat n) (μ n)) n ε) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C_cov, hC_cov⟩ := hcov
  refine IsBigO.of_bound (ε ^ 2 * denRemConst b γ M C_cov + 2 * |ε| * numRemConst b γ M)
    (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  exact abs_empMSE_sub_approx_le_of_cov hP b hγ₀ hγ₁ M hM (hmodel n hn) (hC_cov n hn) ε

/-- Second-order asymptotic error `epsOpt - epsApprox = O(n^{-3/2})`. -/
theorem epsOpt_sub_epsApprox_isBigO {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    (hb : b ≠ 0) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hcov : ∃ C_cov : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov) :
    (fun n : ℕ ↦ epsOpt P b γ M (Phat n) (bhat n) (μ n) -
        epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  obtain ⟨C_cov, hC_cov⟩ := hcov; let C_cov' := max C_cov 0
  have hC_cov' {n : ℕ} (hn : 1 ≤ n) (i j : S) : |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov' :=
    (hC_cov n hn i j).trans (le_max_left _ _)
  obtain ⟨hm0, hden_ge, heps_le⟩ := eventually_denApprox_and_epsApprox_bounds hP hb γ hM_pd hmodel
  let m0 := b ⬝ᵥ (M *ᵥ b); let C_den := denRemConst b γ M C_cov'
  have hC_num := numRemConst_nonneg b hγ₀ hγ₁ M
  have hC_den := denRemConst_nonneg b hγ₀ hγ₁ M (le_max_right C_cov 0)
  have htend : Tendsto (fun n : ℕ ↦ C_den * (n : ℝ) ^ (-(3 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C_den)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 2)).comp tendsto_natCast_atTop_atTop)
  refine IsBigO.of_bound ((numRemConst b γ M + 3 * C_den) / (m0 / 4)) ?_
  filter_upwards [hden_ge, heps_le,
    htend.eventually (Iic_mem_nhds (by linarith : (0 : ℝ) < m0 / 4)), eventually_ge_atTop 1]
    with n hden_n heps_n herr_n hn_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  obtain ⟨hprob, _, hPhat, hPhat_meas, hbhat_memLp, hbhat_mean, _, hind, _⟩ :=
    (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)).mp (hmodel n hn_ge1)
  have : IsProbabilityMeasure (μ n) := hprob
  set N_ex := ∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat n ω) γ)⁻¹ *ᵥ b)) ∂(μ n)
  set D_ex := (∫ ω, b ⬝ᵥ (((((1 : Matrix S S ℝ) - Yhat P (Phat n ω) γ)⁻¹)ᵀ * M *
      ((1 : Matrix S S ℝ) - Yhat P (Phat n ω) γ)⁻¹) *ᵥ b) ∂(μ n)) +
    ∫ ω, (covMatrixRV (bhat n) (μ n) * ((((1 : Matrix S S ℝ) - Yhat P (Phat n ω) γ)⁻¹)ᵀ * M *
      ((1 : Matrix S S ℝ) - Yhat P (Phat n ω) γ)⁻¹)).trace ∂(μ n)
  set N_ap := b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b)
  set D_ap := b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
    (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace
  have hnum_err : |N_ex - N_ap| ≤ numRemConst b γ M * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    abs_num_sub_secondOrder_le hP b hγ₀ hγ₁ M hM_symm (hmodel n hn_ge1)
  have hden_err : |D_ex - D_ap| ≤ C_den * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    abs_den_sub_secondOrder_le_of_cov hP b hγ₀ hγ₁ M (hmodel n hn_ge1) (hC_cov' hn_ge1)
  have hD_ap_pos : 0 < D_ap := by linarith
  have hD_ex_ge : m0 / 4 ≤ D_ex := by have := neg_le_of_abs_le hden_err; linarith
  have hD_ex_pos : 0 < D_ex := by linarith
  have hepsApprox_eq : epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n = N_ap / D_ap := by
    rw [epsApprox_def]; dsimp only [N_ap, D_ap]
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have halg : epsOpt P b γ M (Phat n) (bhat n) (μ n) -
        epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n =
      ((N_ex - N_ap) - epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n * (D_ex - D_ap)) /
        D_ex := by
    rw [epsOpt_eq_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind,
      hepsApprox_eq]; change N_ex / D_ex - N_ap / D_ap = _
    field_simp [hD_ex_pos.ne', hD_ap_pos.ne']; ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), halg,
    abs_div, abs_of_pos hD_ex_pos]
  exact ((div_le_div_of_nonneg_right (by rw [← abs_mul]; exact abs_sub _ _) hD_ex_pos.le).trans
    (div_le_div₀ (add_nonneg (mul_nonneg hC_num (Real.rpow_nonneg hn_pos.le _))
      (mul_nonneg (by norm_num) (mul_nonneg hC_den (Real.rpow_nonneg hn_pos.le _))))
      (add_le_add hnum_err (mul_le_mul heps_n hden_err (abs_nonneg _) (by norm_num)))
      (by linarith) hD_ex_ge)).trans_eq (by ring)

end Lemma2_2

/-! ### 5. Relative Error Reduction Rate -/

section Corollary2_1
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Relative error reduction factor `η = (MSE(1) - MSE(ε^⋆)) / MSE(1)`. -/
def etaFactor {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ)
    (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω)
    (n : ℕ) : ℝ :=
  (empMSE P b γ M Phat bhat μ 1 -
      empMSE P b γ M Phat bhat μ (epsApprox P b γ M (covMatrixRV bhat μ) n)) /
    empMSE P b γ M Phat bhat μ 1

/-- Definitional formula for `etaFactor`. -/
lemma etaFactor_def {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ)
    (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ) (μ : Measure Ω)
    (n : ℕ) :
    etaFactor P b γ M Phat bhat μ n =
      (empMSE P b γ M Phat bhat μ 1 -
          empMSE P b γ M Phat bhat μ (epsApprox P b γ M (covMatrixRV bhat μ) n)) /
        empMSE P b γ M Phat bhat μ 1 := (rfl)

/-- Algebraic identity `1 - ε^⋆ = (g + h/2 + t) / (m0 + g + h + t)`. -/
theorem one_sub_epsApprox_eq (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ)
    (n : ℕ) (hden : b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
      (covB * (M + GMat P γ M n + HMat P γ M n)).trace ≠ 0) :
    1 - epsApprox P b γ M covB n =
      (b ⬝ᵥ (GMat P γ M n *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b) +
          (covB * (M + GMat P γ M n + HMat P γ M n)).trace) /
        (b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
          (covB * (M + GMat P γ M n + HMat P γ M n)).trace) := by
  rw [epsApprox_def]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul] at hden ⊢; field_simp [hden]; ring

/-- Algebraic identity `MSE_approx(1) - MSE_approx(ε^⋆) = (g + h/2 + t)^2 / (m0 + g + h + t)`. -/
theorem mse_approx_one_sub_mse_approx_epsApprox_eq (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ)
    (M covB : Matrix S S ℝ) (n : ℕ)
    (hden : b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
      (covB * (M + GMat P γ M n + HMat P γ M n)).trace ≠ 0) :
    empMSEApprox P b γ M covB n 1 -
        empMSEApprox P b γ M covB n (epsApprox P b γ M covB n) =
      (b ⬝ᵥ (GMat P γ M n *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b) +
          (covB * (M + GMat P γ M n + HMat P γ M n)).trace) ^ 2 /
        (b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
          (covB * (M + GMat P γ M n + HMat P γ M n)).trace) := by
  rw [empMSEApprox_def, empMSEApprox_def, epsApprox_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
    at hden ⊢; field_simp [hden]; ring

private def traceRemConst (P : Matrix S S ℝ) (γ : ℝ) (M : Matrix S S ℝ) (C_cov' : ℝ) : ℝ :=
  ∑ i : S, ∑ j : S, C_cov' * (|M j i| + |(GMat P γ M 1 + HMat P γ M 1) j i|)

private def ghtBoundConst (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M : Matrix S S ℝ)
    (C_cov' : ℝ) : ℝ :=
  |b ⬝ᵥ (GMat P γ M 1 *ᵥ b)| + (1 / 2 : ℝ) * |b ⬝ᵥ (HMat P γ M 1 *ᵥ b)| +
    traceRemConst P γ M C_cov'

private lemma ghtBoundConst_nonneg (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M : Matrix S S ℝ)
    {C_cov' : ℝ} (hC0 : 0 ≤ C_cov') : 0 ≤ ghtBoundConst P b γ M C_cov' := by
  have ht : 0 ≤ traceRemConst P γ M C_cov' := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg hC0 (add_nonneg (abs_nonneg _) (abs_nonneg _))
  dsimp only [ghtBoundConst]; positivity

private lemma abs_trace_cov_mul_add_GMat_HMat_le (P : Matrix S S ℝ) (γ : ℝ) (M covB : Matrix S S ℝ)
    {n : ℕ} (hn_ge1 : 1 ≤ n) {C_cov' : ℝ} (hC0 : 0 ≤ C_cov')
    (hC : ∀ i j, |covB i j| ≤ C_cov' * (n : ℝ)⁻¹) :
    |(covB * (M + GMat P γ M n + HMat P γ M n)).trace| ≤
      traceRemConst P γ M C_cov' * (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  let E₁ := GMat P γ M 1 + HMat P γ M 1
  have htr : (covB * (M + GMat P γ M n + HMat P γ M n)).trace =
      ∑ i : S, ∑ j : S, covB i j * (M + (n : ℝ)⁻¹ • E₁) j i := by
    dsimp only [E₁]; rw [add_assoc, GMat_eq_inv_smul_one, HMat_eq_inv_smul_one, ← smul_add]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hentry (i j : S) :
      |covB i j * (M + (n : ℝ)⁻¹ • E₁) j i| ≤ C_cov' * (|M j i| + |E₁ j i|) * (n : ℝ)⁻¹ := by
    rw [abs_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h2 : |M j i + (n : ℝ)⁻¹ * E₁ j i| ≤ |M j i| + |E₁ j i| := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
      exact mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ hn_ge1_r)
    exact (mul_le_mul (hC i j) h2 (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [htr]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hentry i j)).trans_eq
    (by simp only [traceRemConst, E₁, Finset.sum_mul]))

private lemma abs_ght_le (P : Matrix S S ℝ) (b : S → ℝ) (γ : ℝ) (M covB : Matrix S S ℝ)
    {n : ℕ} (hn_ge1 : 1 ≤ n) {C_cov' : ℝ} (hC0 : 0 ≤ C_cov')
    (hC : ∀ i j, |covB i j| ≤ C_cov' * (n : ℝ)⁻¹) :
    |b ⬝ᵥ (GMat P γ M n *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b) +
        (covB * (M + GMat P γ M n + HMat P γ M n)).trace| ≤
      ghtBoundConst P b γ M C_cov' * (n : ℝ)⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  have hg_abs : |b ⬝ᵥ (GMat P γ M n *ᵥ b)| = |b ⬝ᵥ (GMat P γ M 1 *ᵥ b)| * (n : ℝ)⁻¹ := by
    rw [GMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
      abs_of_pos (inv_pos.mpr hn_pos), mul_comm]
  have hh_abs : |(1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b)| =
      (1 / 2 : ℝ) * |b ⬝ᵥ (HMat P γ M 1 *ᵥ b)| * (n : ℝ)⁻¹ := by
    rw [HMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_of_pos (inv_pos.mpr hn_pos)]; ring
  have ht_le := abs_trace_cov_mul_add_GMat_HMat_le P γ M covB hn_ge1 hC0 hC
  have hadd := (abs_add_le (b ⬝ᵥ (GMat P γ M n *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b))
    (covB * (M + GMat P γ M n + HMat P γ M n)).trace).trans
    (add_le_add (abs_add_le _ _) le_rfl)
  rw [ghtBoundConst, add_mul, add_mul]; linarith

private lemma abs_empMSE_sub_approx_diff_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) (hM : M.IsSymm)
    {n : ℕ} (hn_ge1 : 1 ≤ n) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n) Phat bhat μ)
    {C_cov' : ℝ} (hC0 : 0 ≤ C_cov') (hC : ∀ i j, |covMatrixRV bhat μ i j| ≤ C_cov' * (n : ℝ)⁻¹)
    {m0 : ℝ} (hm0_pos : 0 < m0)
    (hden_ge : m0 / 2 ≤ b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
      (covMatrixRV bhat μ * (M + GMat P γ M n + HMat P γ M n)).trace)
    (heps_le : |epsApprox P b γ M (covMatrixRV bhat μ) n| ≤ 3) :
    |(empMSE P b γ M Phat bhat μ 1 - empMSEApprox P b γ M (covMatrixRV bhat μ) n 1) -
      (empMSE P b γ M Phat bhat μ (epsApprox P b γ M (covMatrixRV bhat μ) n) -
        empMSEApprox P b γ M (covMatrixRV bhat μ) n
          (epsApprox P b γ M (covMatrixRV bhat μ) n))| ≤
      ((ghtBoundConst P b γ M C_cov' / (m0 / 2)) *
        (4 * denRemConst b γ M C_cov' + 2 * numRemConst b γ M)) *
        (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  let covB := covMatrixRV bhat μ; let eps := epsApprox P b γ M covB n
  let f := empMSE P b γ M Phat bhat μ; let ga := empMSEApprox P b γ M covB n
  let D_ap := b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
    (covB * (M + GMat P γ M n + HMat P γ M n)).trace
  have hD_ap_pos : 0 < D_ap := by linarith
  have hght_nn := ghtBoundConst_nonneg P b γ M hC0
  have hcov_bd (i j : S) : |covB i j| ≤ C_cov' :=
    (hC i j).trans (mul_le_of_le_one_right hC0 (inv_le_one_of_one_le₀ hn_ge1_r))
  have hght_le := abs_ght_le P b γ M covB hn_ge1 hC0 hC
  have h1_sub_eps : |1 - eps| ≤ (ghtBoundConst P b γ M C_cov' / (m0 / 2)) * (n : ℝ)⁻¹ := by
    rw [show eps = epsApprox P b γ M covB n from rfl,
      one_sub_epsApprox_eq P b γ M covB n hD_ap_pos.ne', abs_div, abs_of_pos hD_ap_pos]
    exact (div_le_div₀ (by positivity) hght_le (by linarith) hden_ge).trans_eq (by ring)
  set Δ_num := ∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) ∂μ -
    (b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b))
  set Δ_den := ((∫ ω, b ⬝ᵥ (((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
      ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) *ᵥ b) ∂μ) +
      (∫ ω, (covB * ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ)) - D_ap
  have hΔ_num : |Δ_num| ≤ numRemConst b γ M * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    abs_num_sub_secondOrder_le hP b hγ₀ hγ₁ M hM hmodel
  have hΔ_den : |Δ_den| ≤ denRemConst b γ M C_cov' * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    abs_den_sub_secondOrder_le_of_cov hP b hγ₀ hγ₁ M hmodel hcov_bd
  have hR_split : (f 1 - ga 1) - (f eps - ga eps) =
      (1 - eps) * ((1 + eps) * Δ_den - 2 * Δ_num) := by
    dsimp only [f, ga]; rw [empMSE_sub_approx_eq hP b hγ₀ hγ₁ M hM hmodel 1,
      empMSE_sub_approx_eq hP b hγ₀ hγ₁ M hM hmodel eps]
    change (1 ^ 2 * Δ_den - 2 * 1 * Δ_num) - (eps ^ 2 * Δ_den - 2 * eps * Δ_num) = _; ring
  have h1_add_eps : |1 + eps| ≤ 4 := (abs_add_le 1 eps).trans (by norm_num; linarith [heps_le])
  have ht1 : |(1 + eps) * Δ_den| ≤ 4 * denRemConst b γ M C_cov' * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul]
    exact (mul_le_mul h1_add_eps hΔ_den (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have ht2 : |2 * Δ_num| ≤ 2 * numRemConst b γ M * (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (mul_le_mul_of_nonneg_left hΔ_num (by norm_num)).trans_eq (by ring)
  have hsum : |(1 + eps) * Δ_den - 2 * Δ_num| ≤
      (4 * denRemConst b γ M C_cov' + 2 * numRemConst b γ M) * (n : ℝ) ^ (-(3 / 2 : ℝ)) :=
    (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  have hrpow : (n : ℝ)⁻¹ * (n : ℝ) ^ (-(3 / 2 : ℝ)) = (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (n : ℝ), ← Real.rpow_add hn_pos]; norm_num
  rw [hR_split, abs_mul]
  exact (mul_le_mul h1_sub_eps hsum (abs_nonneg _) (by positivity)).trans_eq
    (by rw [← hrpow]; ring)

/-- Numerator of `etaFactor`: `MSE(1) - MSE(ε^⋆) = O(n^{-2})`. -/
theorem empMSE_one_sub_epsApprox_isBigO {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    (hb : b ≠ 0) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hcov : ∃ C_cov : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov * (n : ℝ)⁻¹) :
    (fun n : ℕ ↦ empMSE P b γ M (Phat n) (bhat n) (μ n) 1 -
        empMSE P b γ M (Phat n) (bhat n) (μ n)
          (epsApprox P b γ M (covMatrixRV (bhat n) (μ n)) n)) =O[atTop]
      fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹ := by
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  obtain ⟨C_cov, hC_cov⟩ := hcov
  obtain ⟨hm0, hden_ge, heps_le⟩ := eventually_denApprox_and_epsApprox_bounds hP hb γ hM_pd hmodel
  let m0 := b ⬝ᵥ (M *ᵥ b); let C_cov' := max C_cov 0
  let C_ght := ghtBoundConst P b γ M C_cov'; let C_den := denRemConst b γ M C_cov'
  have hC0 : 0 ≤ C_cov' := le_max_right C_cov 0
  have hC_num := numRemConst_nonneg b hγ₀ hγ₁ M
  have hC_den := denRemConst_nonneg b hγ₀ hγ₁ M hC0
  have hght_nn := ghtBoundConst_nonneg P b γ M hC0
  refine IsBigO.of_bound
    (C_ght ^ 2 / (m0 / 2) + (C_ght / (m0 / 2)) * (4 * C_den + 2 * numRemConst b γ M)) ?_
  filter_upwards [hden_ge, heps_le, eventually_ge_atTop 1] with n hden_n heps_n hn_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  let covB := covMatrixRV (bhat n) (μ n); let eps := epsApprox P b γ M covB n
  let f := empMSE P b γ M (Phat n) (bhat n) (μ n); let ga := empMSEApprox P b γ M covB n
  let D_ap := b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
    (covB * (M + GMat P γ M n + HMat P γ M n)).trace
  have hD_ap_pos : 0 < D_ap := by linarith
  have hC_n (i j : S) : |covB i j| ≤ C_cov' * (n : ℝ)⁻¹ :=
    (hC_cov n hn_ge1 i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hght_le := abs_ght_le P b γ M covB hn_ge1 hC0 hC_n
  have hmain_term : |ga 1 - ga eps| ≤ (C_ght ^ 2 / (m0 / 2)) * ((n : ℝ) ^ 2)⁻¹ := by
    dsimp only [ga]; rw [mse_approx_one_sub_mse_approx_epsApprox_eq P b γ M covB n hD_ap_pos.ne',
      abs_div, abs_of_pos hD_ap_pos, abs_sq]
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hght_le 2; rw [sq_abs, mul_pow, inv_pow] at hsq
    exact (div_le_div₀ (by positivity) hsq (by linarith) hden_n).trans_eq (by ring)
  have hrpow5_le : (n : ℝ) ^ (-(5 / 2 : ℝ)) ≤ ((n : ℝ) ^ 2)⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hn_ge1_r (by norm_num : -(5 / 2 : ℝ) ≤ -(2 : ℝ))).trans_eq
      (by rw [Real.rpow_neg hn_pos.le, Real.rpow_two])
  have hrem_term : |(f 1 - ga 1) - (f eps - ga eps)| ≤
      ((C_ght / (m0 / 2)) * (4 * C_den + 2 * numRemConst b γ M)) * ((n : ℝ) ^ 2)⁻¹ :=
    (abs_empMSE_sub_approx_diff_le hP b hγ₀ hγ₁ M hM_symm hn_ge1 (hmodel n hn_ge1) hC0 hC_n
      hm0 hden_n heps_n).trans (mul_le_mul_of_nonneg_left hrpow5_le (by positivity))
  have hsplit : f 1 - f eps = (ga 1 - ga eps) + ((f 1 - ga 1) - (f eps - ga eps)) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (n : ℝ)))]
  change |f 1 - f eps| ≤ _
  rw [hsplit]; exact (abs_add_le _ _).trans ((add_le_add hmain_term hrem_term).trans_eq (by ring))

omit [Fintype S] [DecidableEq S] in
private lemma cov_bdd_of_inv_bound {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {bhat : ∀ n, Ω n → S → ℝ}
    (hcov : ∃ C_cov : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov * (n : ℝ)⁻¹) :
    ∃ C_cov : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov := by
  obtain ⟨C_cov, hC⟩ := hcov
  refine ⟨max C_cov 0, fun n hn i j ↦ (hC n hn i j).trans ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  calc
    C_cov * (n : ℝ)⁻¹ ≤ max C_cov 0 * (n : ℝ)⁻¹ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    _ ≤ max C_cov 0 * 1 :=
      mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hn1) (le_max_right _ _)
    _ = max C_cov 0 := mul_one _

/-- Explicit `c * n⁻¹` asymptotic lower bound on `empMSE 1` whenever the second-order
approximation `empMSEApprox ... n 1` satisfies an eventual `c₀ * n⁻¹` lower bound. -/
theorem eventually_inv_le_empMSE_one_of_cov {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hden_low : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ)⁻¹ ≤ b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace)
    (hcov : ∃ C_cov : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ)⁻¹ ≤ empMSE P b γ M (Phat n) (bhat n) (μ n) 1 := by
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hden_low
  obtain ⟨C_cov, hC_cov⟩ := hcov; let C_cov' := max C_cov 0
  have hC_cov' {n : ℕ} (hn : 1 ≤ n) (i j : S) : |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov' :=
    (hC_cov n hn i j).trans (le_max_left _ _)
  let C_R := 1 ^ 2 * denRemConst b γ M C_cov' + 2 * |(1 : ℝ)| * numRemConst b γ M
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((2 * C_R / c₀) ^ 2)
  refine ⟨c₀ / 2, half_pos hc₀_pos, ?_⟩
  filter_upwards [hc₀, eventually_ge_atTop (max N₀ 1)] with n hc₀_n hn
  have hn_ge1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  have hap_eq : empMSEApprox P b γ M (covMatrixRV (bhat n) (μ n)) n 1 =
      b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace := by
    rw [empMSEApprox_def]; ring
  have herr := abs_empMSE_sub_approx_le_of_cov hP b hγ₀ hγ₁ M hM_symm (hmodel n hn_ge1)
    (hC_cov' hn_ge1) 1
  have hsqrt : 2 * C_R / c₀ < Real.sqrt (n : ℝ) := Real.lt_sqrt_of_sq_lt
    (lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hn))
  have hcr_le : C_R * (n : ℝ) ^ (-(3 / 2 : ℝ)) ≤ (c₀ / 2) * (n : ℝ)⁻¹ := by
    have hrpow : (n : ℝ) ^ (-(3 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ * (n : ℝ)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_neg_one (n : ℝ),
        ← Real.rpow_add hn_pos]; norm_num
    rw [hrpow, ← mul_assoc]; refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hn_pos.le)
    rw [mul_inv_le_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    have hmul := mul_lt_mul_of_pos_left hsqrt (half_pos hc₀_pos)
    have hdiv : (c₀ / 2) * (2 * C_R / c₀) = C_R := by
      rw [show (c₀ / 2) * (2 * C_R / c₀) = (c₀ / c₀) * C_R from by ring, div_self hc₀_pos.ne',
        one_mul]
    linarith
  have h1 := neg_le_of_abs_le herr; rw [hap_eq] at h1; dsimp only [C_R] at hcr_le; linarith

/-- Explicit `c * n⁻¹` asymptotic lower bound on `empMSE 1` whenever `bᵀ G₁ b > 0`. -/
theorem eventually_inv_le_empMSE_one {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hG : 0 < b ⬝ᵥ (GMat P γ M 1 *ᵥ b))
    (hcov : ∃ C_cov : ℝ, ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ)⁻¹ ≤ empMSE P b γ M (Phat n) (bhat n) (μ n) 1 := by
  have hne : Nonempty S := by
    by_contra h; rw [not_nonempty_iff] at h
    have hz : b ⬝ᵥ (GMat P γ M 1 *ᵥ b) = 0 := by simp [dotProduct]
    linarith
  have hden_low : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ)⁻¹ ≤ b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace := by
    refine ⟨b ⬝ᵥ (GMat P γ M 1 *ᵥ b), hG, ?_⟩
    filter_upwards [eventually_posDef_add_GMat_add_HMat P γ hM_pd, eventually_ge_atTop 1]
      with n hpd_n hn_ge1
    obtain ⟨hprob, _, _, _, hbhat_memLp, _, _, _, _⟩ :=
      (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)).mp (hmodel n hn_ge1)
    have : IsProbabilityMeasure (μ n) := hprob
    have ht_nn : 0 ≤ (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace :=
      (posSemidef_covMatrixRV hbhat_memLp).trace_mul_nonneg hpd_n.posSemidef
    have hG_eq : b ⬝ᵥ (GMat P γ M n *ᵥ b) = b ⬝ᵥ (GMat P γ M 1 *ᵥ b) * (n : ℝ)⁻¹ := by
      conv_lhs => rw [GMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
        mul_comm]
    linarith
  exact eventually_inv_le_empMSE_one_of_cov hP hγ₀ hγ₁ hM_pd hmodel hden_low hcov

/-- Relative error reduction rate `etaFactor = O(n⁻¹)`. -/
theorem etaFactor_isBigO {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    (hb : b ≠ 0) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hcov : ∃ C_cov : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov * (n : ℝ)⁻¹)
    (hnd : ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * (n : ℝ)⁻¹ ≤ empMSE P b γ M (Phat n) (bhat n) (μ n) 1) :
    (fun n : ℕ ↦ etaFactor P b γ M (Phat n) (bhat n) (μ n) n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  obtain ⟨C, _, hC⟩ :=
    (empMSE_one_sub_epsApprox_isBigO hP hb hγ₀ hγ₁ hM_pd hmodel hcov).exists_pos
  obtain ⟨c, hc_pos, hc⟩ := hnd
  refine IsBigO.of_bound (C / c) ?_
  filter_upwards [hC.bound, hc, eventually_ge_atTop 1] with n hn_num hn_den hn_ge1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hmse_pos : 0 < empMSE P b γ M (Phat n) (bhat n) (μ n) 1 :=
    lt_of_lt_of_le (mul_pos hc_pos hinv_pos) hn_den
  rw [etaFactor_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hmse_pos,
    abs_of_pos hinv_pos]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg (n : ℝ)))]
    at hn_num
  exact (div_le_div₀ (by positivity) hn_num (mul_pos hc_pos hinv_pos) hn_den).trans_eq
    (by field_simp [hn_pos.ne', hc_pos.ne'])

/-- Relative error reduction rate `etaFactor = O(n⁻¹)` directly under `bᵀ G₁ b > 0`
(Corollary 2.1, `corollary: structure of error reduction`). -/
theorem etaFactor_isBigO_of_GMat_pos {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    (hb : b ≠ 0) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hG : 0 < b ⬝ᵥ (GMat P γ M 1 *ᵥ b))
    (hcov : ∃ C_cov : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov * (n : ℝ)⁻¹) :
    (fun n : ℕ ↦ etaFactor P b γ M (Phat n) (bhat n) (μ n) n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  etaFactor_isBigO hP hb hγ₀ hγ₁ hM_pd hmodel hcov
    (eventually_inv_le_empMSE_one hP hγ₀ hγ₁ hM_pd hmodel hG (cov_bdd_of_inv_bound hcov))

/-- Relative error reduction rate `etaFactor = O(n⁻¹)` under an eventual `c₀ * n⁻¹` lower
bound on `empMSEApprox ... n 1` and `O(n⁻¹)` reward-covariance decay (Corollary 2.1,
`corollary: structure of error reduction`). -/
theorem etaFactor_isBigO_of_cov {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    (hb : b ≠ 0) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hden_low : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ)⁻¹ ≤ b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace)
    (hcov : ∃ C_cov : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov * (n : ℝ)⁻¹) :
    (fun n : ℕ ↦ etaFactor P b γ M (Phat n) (bhat n) (μ n) n) =O[atTop]
      fun n : ℕ ↦ (n : ℝ)⁻¹ :=
  etaFactor_isBigO hP hb hγ₀ hγ₁ hM_pd hmodel hcov
    (eventually_inv_le_empMSE_one_of_cov hP hγ₀ hγ₁ hM_pd hmodel hden_low
      (cov_bdd_of_inv_bound hcov))

/-- Relative error reduction positivity `0 < etaFactor` for sufficiently large `n` under
`O(n⁻¹)` reward-covariance decay, an `n⁻¹` nondegeneracy lower bound on `empMSE 1`, and the
`n⁻¹` non-cancellation condition on `g + h/2 + t` (Corollary 2.1,
`corollary: structure of error reduction`). -/
theorem etaFactor_eventually_pos {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    (hb : b ≠ 0) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    (hcov : ∃ C_cov : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C_cov * (n : ℝ)⁻¹)
    (hnd : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ)⁻¹ ≤ empMSE P b γ M (Phat n) (bhat n) (μ n) 1)
    (hshift : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ)⁻¹ ≤ |b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace|) :
    ∀ᶠ n : ℕ in atTop, 0 < etaFactor P b γ M (Phat n) (bhat n) (μ n) n := by
  have hM_symm : M.IsSymm := Matrix.isHermitian_iff_isSymm.mp hM_pd.isHermitian
  obtain ⟨C_cov, hC_cov⟩ := hcov
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hnd
  obtain ⟨c₁, hc₁_pos, hc₁⟩ := hshift
  obtain ⟨hm0, hden_ge, heps_le⟩ := eventually_denApprox_and_epsApprox_bounds hP hb γ hM_pd hmodel
  let m0 := b ⬝ᵥ (M *ᵥ b); let C_cov' := max C_cov 0
  let C_ght := ghtBoundConst P b γ M C_cov'; let C_den := denRemConst b γ M C_cov'
  let C_rem := (C_ght / (m0 / 2)) * (4 * C_den + 2 * numRemConst b γ M)
  let C_step := |b ⬝ᵥ (GMat P γ M 1 *ᵥ b)| + |b ⬝ᵥ (HMat P γ M 1 *ᵥ b)| +
    traceRemConst P γ M C_cov'
  have hC0 : 0 ≤ C_cov' := le_max_right C_cov 0
  let c_main := c₁ ^ 2 / (2 * m0)
  have hc_main_pos : 0 < c_main := by positivity
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (C_step / m0)
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt ((C_rem / c_main) ^ 2)
  filter_upwards [hden_ge, heps_le, hc₀, hc₁, eventually_ge_atTop (max (max N₁ N₂) 1)]
    with n hden_n heps_n hc₀_n hc₁_n hn
  have hn_ge1 : 1 ≤ n := le_trans (le_max_right _ 1) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
  have hinv_pos : 0 < (n : ℝ)⁻¹ := inv_pos.mpr hn_pos
  have hN₁_lt : C_step / m0 < (n : ℝ) := lt_of_lt_of_le hN₁
    (by exact_mod_cast le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ 1)) hn)
  have hN₂_lt : (C_rem / c_main) ^ 2 < (n : ℝ) := lt_of_lt_of_le hN₂
    (by exact_mod_cast le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ 1)) hn)
  let covB := covMatrixRV (bhat n) (μ n); let eps := epsApprox P b γ M covB n
  let f := empMSE P b γ M (Phat n) (bhat n) (μ n); let ga := empMSEApprox P b γ M covB n
  let D_ap := b ⬝ᵥ ((M + GMat P γ M n + HMat P γ M n) *ᵥ b) +
    (covB * (M + GMat P γ M n + HMat P γ M n)).trace
  have hD_ap_pos : 0 < D_ap := by linarith
  have hC_n (i j : S) : |covB i j| ≤ C_cov' * (n : ℝ)⁻¹ :=
    (hC_cov n hn_ge1 i j).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  have hD_ap_le : D_ap ≤ 2 * m0 := by
    have hg_abs : |b ⬝ᵥ (GMat P γ M n *ᵥ b)| = |b ⬝ᵥ (GMat P γ M 1 *ᵥ b)| * (n : ℝ)⁻¹ := by
      rw [GMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
        abs_of_pos hinv_pos, mul_comm]
    have hh_abs : |b ⬝ᵥ (HMat P γ M n *ᵥ b)| = |b ⬝ᵥ (HMat P γ M 1 *ᵥ b)| * (n : ℝ)⁻¹ := by
      rw [HMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul,
        abs_of_pos hinv_pos, mul_comm]
    have ht_le := abs_trace_cov_mul_add_GMat_HMat_le P γ M covB hn_ge1 hC0 hC_n
    have hstep_le : C_step * (n : ℝ)⁻¹ ≤ m0 := by
      rw [mul_inv_le_iff₀ hn_pos]; have := (div_lt_iff₀ hm0).mp hN₁_lt
      rw [mul_comm (n : ℝ) m0] at this; linarith
    have h1 := le_abs_self (b ⬝ᵥ (GMat P γ M n *ᵥ b))
    have h2 := le_abs_self (b ⬝ᵥ (HMat P γ M n *ᵥ b))
    have h3 := le_abs_self (covB * (M + GMat P γ M n + HMat P γ M n)).trace
    have hD_eq : D_ap = m0 + b ⬝ᵥ (GMat P γ M n *ᵥ b) + b ⬝ᵥ (HMat P γ M n *ᵥ b) +
        (covB * (M + GMat P γ M n + HMat P γ M n)).trace := by
      dsimp only [D_ap, m0]; simp only [Matrix.add_mulVec, dotProduct_add]
    dsimp only [C_step] at hstep_le; rw [add_mul, add_mul] at hstep_le; linarith
  have hmain_ge : c_main * ((n : ℝ) ^ 2)⁻¹ ≤ ga 1 - ga eps := by
    dsimp only [ga]
    rw [mse_approx_one_sub_mse_approx_epsApprox_eq P b γ M covB n hD_ap_pos.ne']
    have hsq : c₁ ^ 2 * ((n : ℝ) ^ 2)⁻¹ ≤ (b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b) +
        (covB * (M + GMat P γ M n + HMat P γ M n)).trace) ^ 2 := by
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ c₁ * (n : ℝ)⁻¹) hc₁_n 2
      rw [sq_abs, mul_pow, inv_pow] at hpow; exact hpow
    calc
      c_main * ((n : ℝ) ^ 2)⁻¹ = (c₁ ^ 2 * ((n : ℝ) ^ 2)⁻¹) / (2 * m0) := by
        dsimp only [c_main]; ring
      _ ≤ _ := div_le_div₀ (by positivity) hsq hD_ap_pos hD_ap_le
  have hrem_le : |(f 1 - ga 1) - (f eps - ga eps)| ≤ C_rem * (n : ℝ) ^ (-(5 / 2 : ℝ)) :=
    abs_empMSE_sub_approx_diff_le hP b hγ₀ hγ₁ M hM_symm hn_ge1 (hmodel n hn_ge1) hC0 hC_n
      hm0 hden_n heps_n
  have hsqrt : C_rem / c_main < Real.sqrt (n : ℝ) := Real.lt_sqrt_of_sq_lt hN₂_lt
  have hrem_lt : C_rem * (n : ℝ) ^ (-(5 / 2 : ℝ)) < c_main * ((n : ℝ) ^ 2)⁻¹ := by
    have hrpow5 : (n : ℝ) ^ (-(5 / 2 : ℝ)) = (Real.sqrt (n : ℝ))⁻¹ * ((n : ℝ) ^ 2)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hn_pos.le, ← Real.rpow_two (n : ℝ),
        ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; norm_num
    rw [hrpow5, ← mul_assoc]
    refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr (sq_pos_of_pos hn_pos))
    rw [mul_inv_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]
    have hmul := mul_lt_mul_of_pos_left hsqrt hc_main_pos
    rwa [mul_div_cancel₀ _ hc_main_pos.ne'] at hmul
  have hnum_pos : 0 < f 1 - f eps := by have h1 := neg_le_of_abs_le hrem_le; linarith
  have hden_f_pos : 0 < f 1 := lt_of_lt_of_le (mul_pos hc₀_pos hinv_pos) hc₀_n
  rw [etaFactor_def]; exact div_pos hnum_pos hden_f_pos

/-- Relative error reduction positivity and `O(n⁻¹)` decay when `cov[bhat n] = n⁻¹ • Σ_b`
(Corollary 2.1, `corollary: structure of error reduction`). -/
theorem etaFactor_eventually_pos_of_cov {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ}
    (hb : b ≠ 0) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {M : Matrix S S ℝ} (hM_pd : M.PosDef)
    {Phat : ∀ n, Ω n → Matrix S S ℝ} {bhat : ∀ n, Ω n → S → ℝ}
    (hmodel : ∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n))
    {SigmaB : Matrix S S ℝ}
    (hcov_eq : ∀ n : ℕ, 1 ≤ n → covMatrixRV (bhat n) (μ n) = (n : ℝ)⁻¹ • SigmaB)
    (hden_pos : 0 < b ⬝ᵥ (GMat P γ M 1 *ᵥ b) + (SigmaB * M).trace)
    (hshift_ne : b ⬝ᵥ (GMat P γ M 1 *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M 1 *ᵥ b) +
      (SigmaB * M).trace ≠ 0) :
    (∀ᶠ n : ℕ in atTop, 0 < etaFactor P b γ M (Phat n) (bhat n) (μ n) n) ∧
      (fun n : ℕ ↦ etaFactor P b γ M (Phat n) (bhat n) (μ n) n) =O[atTop]
        fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  let E₁ := GMat P γ M 1 + HMat P γ M 1
  let d₀ := b ⬝ᵥ (GMat P γ M 1 *ᵥ b) + (SigmaB * M).trace
  let s₀ := b ⬝ᵥ (GMat P γ M 1 *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M 1 *ᵥ b) +
    (SigmaB * M).trace
  let r₁ := (SigmaB * E₁).trace
  have hs₀_pos : 0 < |s₀| := abs_pos.mpr hshift_ne
  let C_cov : ℝ := ∑ i : S, ∑ j : S, |SigmaB i j|
  have hcov' : ∃ C : ℝ,
      ∀ n : ℕ, 1 ≤ n → ∀ i j, |covMatrixRV (bhat n) (μ n) i j| ≤ C * (n : ℝ)⁻¹ := by
    refine ⟨C_cov, fun n hn i j ↦ ?_⟩
    rw [hcov_eq n hn, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by positivity),
      mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    dsimp only [C_cov]
    exact (Finset.single_le_sum (f := fun j' : S ↦ |SigmaB i j'|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i' : S ↦ ∑ j' : S, |SigmaB i' j'|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
  have htrace_eq (n : ℕ) (hn : 1 ≤ n) :
      (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace =
        (n : ℝ)⁻¹ * (SigmaB * M).trace + ((n : ℝ) ^ 2)⁻¹ * r₁ := by
    rw [hcov_eq n hn, add_assoc, GMat_eq_inv_smul_one, HMat_eq_inv_smul_one, ← smul_add,
      Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_add,
      Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    change (n : ℝ)⁻¹ * ((SigmaB * M).trace + (n : ℝ)⁻¹ * r₁) = _
    rw [sq, mul_inv]; ring
  let c_lim := min d₀ |s₀| / 2
  have hc_lim_pos : 0 < c_lim := half_pos (lt_min hden_pos hs₀_pos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|r₁| / c_lim)
  have hr_ev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ |r₁| * (n : ℝ)⁻¹ ≤ c_lim := by
    filter_upwards [eventually_ge_atTop (max N₀ 1)] with n hn
    have hn_ge1 : 1 ≤ n := le_trans (le_max_right N₀ 1) hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
    have hN₀_lt : |r₁| / c_lim < (n : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left N₀ 1) hn)
    refine ⟨hn_ge1, ?_⟩
    rw [mul_inv_le_iff₀ hn_pos]; have := (div_lt_iff₀ hc_lim_pos).mp hN₀_lt
    rw [mul_comm (n : ℝ) c_lim] at this; linarith
  have hden_low : ∃ c₀ > 0, ∀ᶠ n : ℕ in atTop,
      c₀ * (n : ℝ)⁻¹ ≤ b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace := by
    refine ⟨d₀ / 2, half_pos hden_pos, hr_ev.mono fun n ⟨hn_ge1, hr_le⟩ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
    have h_eq : b ⬝ᵥ (GMat P γ M n *ᵥ b) +
          (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace =
        (n : ℝ)⁻¹ * d₀ + ((n : ℝ) ^ 2)⁻¹ * r₁ := by
      rw [htrace_eq n hn_ge1, GMat_eq_inv_smul_one, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul]
      dsimp only [d₀]; ring
    rw [h_eq, show ((n : ℝ) ^ 2)⁻¹ * r₁ = (n : ℝ)⁻¹ * (r₁ * (n : ℝ)⁻¹) by rw [sq, mul_inv]; ring,
      ← mul_add, mul_comm (d₀ / 2) (n : ℝ)⁻¹]
    have h_le : -(d₀ / 2) ≤ r₁ * (n : ℝ)⁻¹ := by
      have := mul_le_mul_of_nonneg_right (neg_le_abs r₁) (inv_nonneg.mpr hn_pos.le)
      have hc_le : c_lim ≤ d₀ / 2 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
      linarith
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hn_pos.le)
  have hshift : ∃ c₁ > 0, ∀ᶠ n : ℕ in atTop,
      c₁ * (n : ℝ)⁻¹ ≤ |b ⬝ᵥ (GMat P γ M n *ᵥ b) +
        (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b) +
        (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace| := by
    refine ⟨|s₀| / 2, half_pos hs₀_pos, hr_ev.mono fun n ⟨hn_ge1, hr_le⟩ ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_ge1
    have h_eq : b ⬝ᵥ (GMat P γ M n *ᵥ b) + (1 / 2 : ℝ) * b ⬝ᵥ (HMat P γ M n *ᵥ b) +
          (covMatrixRV (bhat n) (μ n) * (M + GMat P γ M n + HMat P γ M n)).trace =
        (n : ℝ)⁻¹ * s₀ + ((n : ℝ) ^ 2)⁻¹ * r₁ := by
      rw [htrace_eq n hn_ge1, GMat_eq_inv_smul_one, HMat_eq_inv_smul_one, Matrix.smul_mulVec,
        Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      dsimp only [s₀]; ring
    rw [h_eq]
    have htri := abs_add_le ((n : ℝ)⁻¹ * s₀ + ((n : ℝ) ^ 2)⁻¹ * r₁) (-(((n : ℝ) ^ 2)⁻¹ * r₁))
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hn_pos),
      abs_of_pos (inv_pos.mpr (sq_pos_of_pos hn_pos)), mul_comm (n : ℝ)⁻¹ |s₀|] at htri
    have hc_le : c_lim ≤ |s₀| / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hrem_bd : ((n : ℝ) ^ 2)⁻¹ * |r₁| ≤ (|s₀| / 2) * (n : ℝ)⁻¹ :=
      calc ((n : ℝ) ^ 2)⁻¹ * |r₁| = (|r₁| * (n : ℝ)⁻¹) * (n : ℝ)⁻¹ := by rw [sq, mul_inv]; ring
        _ ≤ (|s₀| / 2) * (n : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right (hr_le.trans hc_le) (by positivity)
    have hsub : (|s₀| / 2) * (n : ℝ)⁻¹ = |s₀| * (n : ℝ)⁻¹ - (|s₀| / 2) * (n : ℝ)⁻¹ := by ring
    linarith
  have hnd := eventually_inv_le_empMSE_one_of_cov hP hγ₀ hγ₁ hM_pd hmodel hden_low
    (cov_bdd_of_inv_bound hcov')
  exact ⟨etaFactor_eventually_pos hP hb hγ₀ hγ₁ hM_pd hmodel hcov' hnd hshift,
    etaFactor_isBigO_of_cov hP hb hγ₀ hγ₁ hM_pd hmodel hden_low hcov'⟩

/-- Concrete nontrivial witness for Corollary 2.1 (`corollary: structure of error reduction`) on
`Fin 2` with `P = !![1/2, 1/2; 1/2, 1/2]`, `b = ![1, -1]`, `γ = 1/2`, `M = 1`, and `Σ_b = 0`. -/
theorem exists_nontrivial_etaFactor_pos_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]
    let b : Fin 2 → ℝ := ![1, -1]
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (μ : ∀ n, Measure (Ω n))
      (Phat : ∀ n, Ω n → Matrix (Fin 2) (Fin 2) ℝ) (bhat : ∀ n, Ω n → Fin 2 → ℝ)
      (hP : IsStochasticMatrix P),
      b ≠ 0 ∧
      (∀ n : ℕ, 1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)) ∧
      (∀ n : ℕ, 1 ≤ n → covMatrixRV (bhat n) (μ n) = 0) ∧
      (∀ᶠ n : ℕ in atTop, 0 < etaFactor P b (1 / 2) 1 (Phat n) (bhat n) (μ n) n) ∧
      (fun n : ℕ ↦ etaFactor P b (1 / 2) 1 (Phat n) (bhat n) (μ n) n) =O[atTop]
        fun n : ℕ ↦ (n : ℝ)⁻¹ := by
  intro P b
  have hP : IsStochasticMatrix P :=
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [P],
      fun i ↦ by fin_cases i <;> simp [P, Fin.sum_univ_two] <;> norm_num⟩
  have hb : b ≠ 0 := by intro h0; exact absurd (congr_fun h0 0) (by simp [b])
  have hM_pd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    Matrix.PosDef.of_dotProduct_mulVec_pos
      (Matrix.isHermitian_iff_isSymm.mpr Matrix.isSymm_one) fun x hx ↦ by
        rw [star_trivial, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two]
        by_cases hx0 : x 0 = 0
        · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (funext fun i ↦ by fin_cases i <;> simp [*])
          linarith [mul_self_pos.mpr hx1, mul_self_nonneg (x 0)]
        · linarith [mul_self_pos.mpr hx0, mul_self_nonneg (x 1)]
  have hAinv : (bellmanOp P (1 / 2))⁻¹ = !![(3 / 2 : ℝ), 1 / 2; 1 / 2, 3 / 2] :=
    Matrix.inv_eq_right_inv (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Matrix.mul_apply, bellmanOp_apply, Fin.sum_univ_two] <;> norm_num)
  have hG : b ⬝ᵥ (GMat P (1 / 2) 1 1 *ᵥ b) = 1 / 2 := by
    rw [GMat_def, GMatOfCov_def, hAinv]
    simp [P, b, dotProduct, Matrix.mulVec, Matrix.mul_apply, multinomialRowCov_apply,
      Fin.sum_univ_two]; norm_num
  have hH : b ⬝ᵥ (HMat P (1 / 2) 1 1 *ᵥ b) = 1 / 2 := by
    rw [HMat_def, HMatOfCov_def, hAinv]
    simp [P, b, dotProduct, Matrix.mulVec, Matrix.mul_apply, multinomialRowCov_apply,
      stateDiag_apply, Fin.sum_univ_two]; norm_num
  have hex (n : ℕ) : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Phat : Ω → Matrix (Fin 2) (Fin 2) ℝ) (bhat : Ω → Fin 2 → ℝ),
      1 ≤ n → IsMultinomialModel hP b (fun _ ↦ n) Phat bhat μ := by
    by_cases hn : 1 ≤ n
    · obtain ⟨Ω, instΩ, μ, Phat, bhat, hm⟩ :=
        exists_isMultinomialModel_pi (S := Fin 2) hP b (n := fun _ ↦ n) (fun _ ↦ hn)
      exact ⟨Ω, instΩ, μ, Phat, bhat, fun _ ↦ hm⟩
    · exact ⟨PUnit, inferInstance, 0, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ absurd h hn⟩
  let Ω : ℕ → Type := fun n ↦ (hex n).choose
  let instΩ : ∀ n, MeasurableSpace (Ω n) := fun n ↦ (hex n).choose_spec.choose
  let _ : ∀ n, MeasurableSpace (Ω n) := instΩ
  let μ : ∀ n, Measure (Ω n) := fun n ↦ (hex n).choose_spec.choose_spec.choose
  let Phat : ∀ n, Ω n → Matrix (Fin 2) (Fin 2) ℝ :=
    fun n ↦ (hex n).choose_spec.choose_spec.choose_spec.choose
  let bhat : ∀ n, Ω n → Fin 2 → ℝ := fun _ _ ↦ b
  have hmodel : ∀ n : ℕ, 1 ≤ n →
      IsMultinomialModel hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n) := fun n hn ↦ by
    obtain ⟨bhat₀, hm₀⟩ := (hex n).choose_spec.choose_spec.choose_spec.choose_spec
    obtain ⟨hprob, hn_pos, hPhat, hPhat_meas, _, _, hrow_ind, _, hmult⟩ :=
      (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) bhat₀ (μ n)).mp (hm₀ hn)
    have : IsProbabilityMeasure (μ n) := hprob
    exact (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)).mpr
      ⟨hprob, hn_pos, hPhat, hPhat_meas, fun _ ↦ memLp_const _,
        fun s ↦ by rw [integral_const, probReal_univ, smul_eq_mul, one_mul],
        hrow_ind, indepFun_const_right _ b, hmult⟩
  have hcov_0 : ∀ n : ℕ, 1 ≤ n → covMatrixRV (bhat n) (μ n) = 0 := fun n hn ↦ by
    obtain ⟨hprob, _, _, _, _, _, _, _, _⟩ :=
      (isMultinomialModel_iff hP b (fun _ ↦ n) (Phat n) (bhat n) (μ n)).mp (hmodel n hn)
    have : IsProbabilityMeasure (μ n) := hprob
    ext i j; simp only [covMatrixRV_apply, bhat, Matrix.zero_apply]
    exact covariance_const_left (b i)
  obtain ⟨hpos, hbigO⟩ := etaFactor_eventually_pos_of_cov hP hb (γ := 1 / 2)
    (by norm_num) (by norm_num) hM_pd hmodel (fun n hn ↦ by rw [hcov_0 n hn, smul_zero])
    (by rw [hG, Matrix.zero_mul, Matrix.trace_zero]; norm_num)
    (by rw [hG, hH, Matrix.zero_mul, Matrix.trace_zero]; norm_num)
  exact ⟨Ω, instΩ, μ, Phat, bhat, hP, hb, hmodel, hcov_0, hpos, hbigO⟩

end Corollary2_1

end Papers.arxiv_2110_12658
