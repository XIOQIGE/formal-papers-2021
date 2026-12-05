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

public import Papers.arxiv_2110_12658.Defs
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling

/-!
# Second-Order Approximation and Operator Identities (`arXiv:2110.12658v3`)

Formalization of Lemma 2.1, Theorem 2.1, Remark 2.1, Lemma 4.1, and a canonical `Measure.pi`
multinomial model witness for Xun Tang, Lexing Ying, and Yuhua Zhu, *"Operator Shifting for
Model-based Policy Evaluation"* (`arXiv:2110.12658v3`, Sections 2 and 4).

## Main declarations

* Lemma 2.1 (`lemma: vstar in Y`): `trace_vecMulVec_mul`, `trace_mul_vecMulVec`,
  `num_eq_integral_Yhat_inv`, `den_eq_integral_Yhat_inv`, `den_eq_trace_Yhat_inv`,
  `epsOpt_eq_Yhat_inv`, `epsOpt_eq_trace_Yhat_inv`, `covMatrixRV_eq_diagonal_of_uncorrelated`,
  `covMatrixRV_eq_diagonal_of_iIndepFun`.
* Lemma 4.1 (`lemma: auxiliary lemma for YMY and Y^2`): `integral_Yhat_apply_eq_zero`,
  `integral_Yhat_eq_zero`, `integral_Zhat_mul_Zhat_of_ne`,
  `integral_Yhat_transpose_mul_M_mul_Yhat`, `integral_Yhat_sq`, `integral_Yhat_transpose_sq`,
  `integral_Yhat_secondOrder_symm`.
* Second-order approximation (`eq: vstar`), Remark 2.1 (`rmk: diff_ns`), and Theorem 2.1
  (`thm: structure of Y'Y and Y^2`): `epsSecondOrder`, `epsSecondOrder_def`,
  `epsSecondOrder_eq_trace`, `epsSecondOrder_eq_epsApproxWithCov_of_rowIndep`,
  `covMatrixRV_multinomial_row`, `isUnbiasedRowIndepModel_of_isMultinomialModel`,
  `epsSecondOrder_eq_epsApproxWithCov_multinomial_diff_ns`, `epsSecondOrder_eq_epsApprox`.
* Canonical probability-space witness: `exists_isMultinomialModel_pi`.

## Source correspondence

* `doc_cms.tex` (`arXiv:2110.12658v3`):
  * Lemma 2.1 (`lemma: vstar in Y`): `trace_vecMulVec_mul`, `epsOpt_eq_Yhat_inv`,
    `epsOpt_eq_trace_Yhat_inv`, `covMatrixRV_eq_diagonal_of_uncorrelated`.
  * Lemma 4.1 (`lemma: auxiliary lemma for YMY and Y^2`):
    `integral_Yhat_transpose_mul_M_mul_Yhat`, `integral_Yhat_sq`, `integral_Yhat_transpose_sq`.
  * Eq. `(eq: vstar)`: `epsSecondOrder`, `epsSecondOrder_eq_trace`.
  * Theorem 2.1 (`thm: structure of Y'Y and Y^2`): `epsSecondOrder_eq_epsApprox`.
  * Remark 2.1 (`rmk: diff_ns`): `epsSecondOrder_eq_epsApproxWithCov_of_rowIndep`,
    `epsSecondOrder_eq_epsApproxWithCov_multinomial_diff_ns`.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Elementwise
open MeasureTheory ProbabilityTheory TauCeti.Probability

namespace Papers.arxiv_2110_12658

private local instance instContinuousENormMatrixSecondOrder {S : Type*} [Fintype S] :
    ContinuousENorm (Matrix S S ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm _ _ SeminormedAddGroup.toESeminormedAddMonoid

private local instance instESeminormedAddMonoidMatrixSecondOrder {S : Type*} [Fintype S] :
    ESeminormedAddMonoid (Matrix S S ℝ) :=
  SeminormedAddGroup.toESeminormedAddMonoid

/-! ### 1. Measurability, Uniform Bounds, and Matrix Integral Helpers -/

section MeasurabilityHelpers

private lemma measurable_Phat_of_rows {S Ω : Type*} [MeasurableSpace Ω] {Phat : Ω → Matrix S S ℝ}
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Measurable Phat :=
  Matrix.measurable_iff.mpr fun i j ↦ (measurable_pi_apply j).comp (hPhat_meas i)

private lemma indepFun_Phat_of_entries {S Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hind : IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ) :
    IndepFun Phat bhat μ := by
  let toMat : (S × S → ℝ) → Matrix S S ℝ := fun f i j ↦ f (i, j)
  have htoMat : Measurable toMat :=
    Matrix.measurable_iff.mpr fun i j ↦ measurable_pi_apply (i, j)
  exact hind.comp htoMat measurable_id

private lemma measurable_matrix_sub {S Ω : Type*} [MeasurableSpace Ω]
    {A B : Ω → Matrix S S ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω - B ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix.sub hB.eval_matrix

private lemma measurable_matrix_smul {S Ω : Type*} [MeasurableSpace Ω] (c : ℝ)
    {A : Ω → Matrix S S ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ c • A ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ measurable_const.mul hA.eval_matrix

private lemma measurable_matrix_transpose {S Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix S S ℝ} (hA : Measurable A) :
    Measurable (fun ω ↦ (A ω)ᵀ) :=
  Matrix.measurable_iff.mpr fun _ _ ↦ hA.eval_matrix

private lemma measurable_matrix_mul {S Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    {A B : Ω → Matrix S S ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun ω ↦ A ω * B ω) :=
  Matrix.measurable_iff.mpr fun _ _ ↦
    Finset.measurable_sum Finset.univ fun _ _ ↦ hA.eval_matrix.mul hB.eval_matrix

private lemma measurable_matrix_inv {S : Type*} [Fintype S] [DecidableEq S] :
    Measurable (Inv.inv : Matrix S S ℝ → Matrix S S ℝ) := by
  have hring : (Ring.inverse : ℝ → ℝ) = Inv.inv :=
    funext fun x ↦ by by_cases hx : x = 0 <;> simp [hx, Ring.inverse]
  have heq : (Inv.inv : Matrix S S ℝ → Matrix S S ℝ) =
      fun A ↦ (A.det)⁻¹ • A.adjugate := by
    ext A i j
    rw [Matrix.inv_def, hring]
  rw [heq]
  exact Matrix.measurable_iff.mpr fun i j ↦
    (continuous_id.matrix_det.measurable.inv).mul
      (continuous_id.matrix_adjugate.measurable.eval_matrix)

private lemma measurable_Zhat {S Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (γ : ℝ)
    {Phat : Ω → Matrix S S ℝ} (hPhat : Measurable Phat) :
    Measurable (fun ω ↦ Zhat P (Phat ω) γ) := by
  simp only [Zhat_def]
  exact measurable_matrix_smul γ (measurable_matrix_sub hPhat measurable_const)

private lemma measurable_Yhat {S Ω : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace Ω]
    (P : Matrix S S ℝ) (γ : ℝ) {Phat : Ω → Matrix S S ℝ} (hPhat : Measurable Phat) :
    Measurable (fun ω ↦ Yhat P (Phat ω) γ) := by
  simp only [Yhat_def]
  exact measurable_matrix_mul (measurable_Zhat P γ hPhat) measurable_const

private lemma measurable_one_sub_Yhat_inv {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace Ω] (P : Matrix S S ℝ) (γ : ℝ) {Phat : Ω → Matrix S S ℝ}
    (hPhat : Measurable Phat) :
    Measurable (fun ω ↦ ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) :=
  measurable_matrix_inv.comp (measurable_matrix_sub measurable_const (measurable_Yhat P γ hPhat))

end MeasurabilityHelpers

section IntegrabilityHelpers

private lemma integrable_of_bounded_measurable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ ω, |f ω| ≤ C) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hC)

private lemma integrable_matrix_of_entrywise {S Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} {A : Ω → Matrix S S ℝ} (hA : ∀ i j : S, Integrable (fun ω ↦ A ω i j) μ) :
    Integrable A μ := by
  classical
  have heq : A = fun ω ↦ ∑ i : S, ∑ j : S, (A ω i j) • Matrix.single i j (1 : ℝ) := by
    ext ω a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero]
    rw [Finset.sum_eq_single a (fun i _ hi ↦ Finset.sum_eq_zero fun j _ ↦ by simp [hi]) (by simp),
      Finset.sum_eq_single b (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ (hA i j).smul_const _

private def entryCLM {S : Type*} (j k : S) : Matrix S S ℝ →L[ℝ] ℝ where
  toFun A := A j k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply k).comp (continuous_apply j)

private def transposeCLM {S : Type*} : Matrix S S ℝ →L[ℝ] Matrix S S ℝ where
  toFun := Matrix.transpose
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := Continuous.matrix_transpose continuous_id

private lemma transposeCLM_apply {S : Type*} (A : Matrix S S ℝ) :
    transposeCLM A = Aᵀ := rfl

private def mulLeftCLM {S : Type*} [Fintype S] (M : Matrix S S ℝ) :
    Matrix S S ℝ →L[ℝ] Matrix S S ℝ where
  toFun A := M * A
  map_add' _ _ := Matrix.mul_add _ _ _
  map_smul' _ _ := Matrix.mul_smul _ _ _
  cont := continuous_const.matrix_mul continuous_id

private lemma mulLeftCLM_apply {S : Type*} [Fintype S] (M A : Matrix S S ℝ) :
    mulLeftCLM M A = M * A := rfl

private def mulRightCLM {S : Type*} [Fintype S] (M : Matrix S S ℝ) :
    Matrix S S ℝ →L[ℝ] Matrix S S ℝ where
  toFun A := A * M
  map_add' _ _ := Matrix.add_mul _ _ _
  map_smul' _ _ := Matrix.smul_mul _ _ _
  cont := continuous_id.matrix_mul continuous_const

private lemma mulRightCLM_apply {S : Type*} [Fintype S] (M A : Matrix S S ℝ) :
    mulRightCLM M A = A * M := rfl

private def quadFormCLM {S : Type*} [Fintype S] (b : S → ℝ) : Matrix S S ℝ →L[ℝ] ℝ where
  toFun A := b ⬝ᵥ (A *ᵥ b)
  map_add' A B := by simp [Matrix.add_mulVec, dotProduct_add]
  map_smul' c A := by simp [Matrix.smul_mulVec, dotProduct_smul]
  cont := by
    have heq : (fun A : Matrix S S ℝ ↦ b ⬝ᵥ (A *ᵥ b)) =
        fun A ↦ ∑ i : S, ∑ j : S, b i * A i j * b j := by
      ext A
      simp [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    rw [heq]
    fun_prop

private lemma quadFormCLM_apply {S : Type*} [Fintype S] (b : S → ℝ) (A : Matrix S S ℝ) :
    quadFormCLM b A = b ⬝ᵥ (A *ᵥ b) := rfl

private def mulLeftTraceCLM {S : Type*} [Fintype S] (A : Matrix S S ℝ) :
    Matrix S S ℝ →L[ℝ] ℝ where
  toFun B := (A * B).trace
  map_add' B₁ B₂ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' c B := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  cont := by
    have heq : (fun B : Matrix S S ℝ ↦ (A * B).trace) =
        fun B ↦ ∑ i : S, ∑ j : S, A i j * B j i := by
      ext B
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [heq]
    fun_prop

private lemma mulLeftTraceCLM_apply {S : Type*} [Fintype S] (A B : Matrix S S ℝ) :
    mulLeftTraceCLM A B = (A * B).trace := rfl

private lemma matrix_integral_apply {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    {A : Ω → Matrix S S ℝ} (hA : Integrable A μ) (j k : S) :
    (∫ ω, A ω ∂μ) j k = ∫ ω, A ω j k ∂μ :=
  ((entryCLM j k).integral_comp_comm hA).symm

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma abs_Yhat_entry_le {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (j k : S) :
    |Yhat P Phat γ j k| ≤ 2 * γ / (1 - γ) := by
  let _ : Nonempty S := ⟨j⟩
  exact (abs_entry_le_matrixLinftyNorm (Yhat P Phat γ) j k).trans
    (matrixLinftyNorm_Yhat_le_two hP hPhat hγ₀ hγ₁)

private lemma abs_one_sub_Yhat_inv_entry_le {P Phat : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    (hPhat : IsStochasticMatrix Phat) {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (j k : S) :
    |((1 : Matrix S S ℝ) - Yhat P Phat γ)⁻¹ j k| ≤ (1 + γ) / (1 - γ) := by
  let _ : Nonempty S := ⟨j⟩
  exact (abs_entry_le_matrixLinftyNorm _ j k).trans
    (matrixLinftyNorm_one_sub_Yhat_inv_le hP hPhat hγ₀ hγ₁)

private lemma integrable_Yhat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Integrable (fun ω ↦ Yhat P (Phat ω) γ) μ := by
  have hm := measurable_Yhat P γ (measurable_Phat_of_rows hPhat_meas)
  refine integrable_matrix_of_entrywise fun i j ↦
    integrable_of_bounded_measurable μ ((@Matrix.measurable_apply S S ℝ _ i j).comp hm)
      (2 * γ / (1 - γ)) fun ω ↦ abs_Yhat_entry_le hP (hPhat ω) hγ₀ hγ₁ i j

private lemma integrable_Yhat_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Integrable (fun ω ↦ (Yhat P (Phat ω) γ) ^ 2) μ := by
  have hY := measurable_Yhat P γ (measurable_Phat_of_rows hPhat_meas)
  have hm : Measurable (fun ω ↦ (Yhat P (Phat ω) γ) ^ 2) := by
    simpa only [sq] using measurable_matrix_mul hY hY
  let B := 2 * γ / (1 - γ)
  have hB : 0 ≤ B := div_nonneg (by positivity) (sub_nonneg.mpr hγ₁.le)
  refine integrable_matrix_of_entrywise fun i j ↦
    integrable_of_bounded_measurable μ ((@Matrix.measurable_apply S S ℝ _ i j).comp hm)
      ((Fintype.card S : ℝ) * (B * B)) fun ω ↦ ?_
  calc
    |((Yhat P (Phat ω) γ) ^ 2) i j|
        = |∑ k : S, Yhat P (Phat ω) γ i k * Yhat P (Phat ω) γ k j| := by
          simp [sq, Matrix.mul_apply]
    _ ≤ ∑ k : S, |Yhat P (Phat ω) γ i k * Yhat P (Phat ω) γ k j| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : S, B * B := Finset.sum_le_sum fun k _ ↦ by
          rw [abs_mul]
          exact mul_le_mul (abs_Yhat_entry_le hP (hPhat ω) hγ₀ hγ₁ i k)
            (abs_Yhat_entry_le hP (hPhat ω) hγ₀ hγ₁ k j) (abs_nonneg _) hB
    _ = (Fintype.card S : ℝ) * (B * B) := by simp [nsmul_eq_mul]

private lemma integrable_Yhat_transpose_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Integrable (fun ω ↦ ((Yhat P (Phat ω) γ)ᵀ) ^ 2) μ := by
  have hsq := (transposeCLM (S := S)).integrable_comp
    (integrable_Yhat_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas)
  refine hsq.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ((Yhat P (Phat ω) γ) ^ 2)ᵀ = ((Yhat P (Phat ω) γ)ᵀ) ^ 2
  rw [sq, sq, Matrix.transpose_mul]

private lemma integrable_Yhat_transpose_mul_M_mul_Yhat {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Integrable (fun ω ↦ (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ) μ := by
  have hY := measurable_Yhat P γ (measurable_Phat_of_rows hPhat_meas)
  have hm := measurable_matrix_mul
    (measurable_matrix_mul (measurable_matrix_transpose hY)
      (measurable_const : Measurable (fun _ : Ω ↦ M))) hY
  let B := 2 * γ / (1 - γ)
  have hB : 0 ≤ B := div_nonneg (by positivity) (sub_nonneg.mpr hγ₁.le)
  let C : ℝ := ∑ i : S, ∑ j : S, |M i j|
  refine integrable_matrix_of_entrywise fun a d ↦
    integrable_of_bounded_measurable μ ((@Matrix.measurable_apply S S ℝ _ a d).comp hm)
      (B * C * B) fun ω ↦ ?_
  have hmul_entry : ((Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ) a d =
      ∑ i : S, ∑ j : S, Yhat P (Phat ω) γ i a * M i j * Yhat P (Phat ω) γ j d := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [hmul_entry]
  calc
    |∑ i : S, ∑ j : S, Yhat P (Phat ω) γ i a * M i j * Yhat P (Phat ω) γ j d|
        ≤ ∑ i : S, |∑ j : S, Yhat P (Phat ω) γ i a * M i j * Yhat P (Phat ω) γ j d| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : S, ∑ j : S, |Yhat P (Phat ω) γ i a * M i j * Yhat P (Phat ω) γ j d| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : S, ∑ j : S, (B * |M i j| * B) := Finset.sum_le_sum fun i _ ↦
          Finset.sum_le_sum fun j _ ↦ by
            simp only [abs_mul]
            refine mul_le_mul (mul_le_mul (abs_Yhat_entry_le hP (hPhat ω) hγ₀ hγ₁ i a)
              le_rfl (abs_nonneg _) hB) (abs_Yhat_entry_le hP (hPhat ω) hγ₀ hγ₁ j d)
              (abs_nonneg _) (by positivity)
    _ = B * C * B := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, C]

end IntegrabilityHelpers

/-! ### 2. Lemma 2.1: Optimal Shifting Factor via `Yhat` and Covariance of `bhat` -/

section Lemma2_1

/-- Outer-product trace identity `tr((b bᵀ) * Q) = b ⬝ᵥ (Q *ᵥ b)` (using `Matrix.vecMulVec b b`
for the outer product `b bᵀ`, correcting the `bᵀ b` scalar notation in Lemma 2.1 and eq.
`(eq: vstar)` of `arXiv:2110.12658v3`). -/
theorem trace_vecMulVec_mul {S : Type*} [Fintype S] (b : S → ℝ) (Q : Matrix S S ℝ) :
    (Matrix.vecMulVec b b * Q).trace = b ⬝ᵥ (Q *ᵥ b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Outer-product trace identity `tr(Q * (b bᵀ)) = b ⬝ᵥ (Q *ᵥ b)`. -/
theorem trace_mul_vecMulVec {S : Type*} [Fintype S] (Q : Matrix S S ℝ) (b : S → ℝ) :
    (Q * Matrix.vecMulVec b b).trace = b ⬝ᵥ (Q *ᵥ b) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma integrable_one_sub_Yhat_inv_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) (j k : S) :
    Integrable (fun ω ↦ ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k) μ := by
  have hm := (@Matrix.measurable_apply S S ℝ _ j k).comp
    (measurable_one_sub_Yhat_inv P γ (measurable_Phat_of_rows hPhat_meas))
  exact integrable_of_bounded_measurable μ hm ((1 + γ) / (1 - γ)) fun ω ↦
    abs_one_sub_Yhat_inv_entry_le hP (hPhat ω) hγ₀ hγ₁ j k

private lemma integrable_Q_entry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) (j k : S) :
    Integrable (fun ω ↦
      ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) j k) μ := by
  have hR := measurable_one_sub_Yhat_inv P γ (measurable_Phat_of_rows hPhat_meas)
  have hm := (@Matrix.measurable_apply S S ℝ _ j k).comp
    (measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_transpose hR)
        (measurable_const : Measurable (fun _ : Ω ↦ M))) hR)
  let B := (1 + γ) / (1 - γ)
  have hB : 0 ≤ B := div_nonneg (by linarith) (sub_nonneg.mpr hγ₁.le)
  let C : ℝ := ∑ a : S, ∑ d : S, |M a d|
  refine integrable_of_bounded_measurable μ hm (B * C * B) fun ω ↦ ?_
  have heq : ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
      ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) j k =
      ∑ a : S, ∑ d : S, ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ a j * M a d *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ d k := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [heq]
  calc
    |∑ a : S, ∑ d : S, ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ a j * M a d *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ d k|
        ≤ ∑ a : S, |∑ d : S, ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ a j * M a d *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ d k| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : S, ∑ d : S, |((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ a j * M a d *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ d k| :=
          Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : S, ∑ d : S, (B * |M a d| * B) := Finset.sum_le_sum fun a _ ↦
          Finset.sum_le_sum fun d _ ↦ by
            simp only [abs_mul]
            exact mul_le_mul (mul_le_mul (abs_one_sub_Yhat_inv_entry_le hP (hPhat ω) hγ₀ hγ₁ a j)
              le_rfl (abs_nonneg _) hB) (abs_one_sub_Yhat_inv_entry_le hP (hPhat ω) hγ₀ hγ₁ d k)
              (abs_nonneg _) (by positivity)
    _ = B * C * B := by
          simp_rw [← Finset.sum_mul, ← Finset.mul_sum, C]

private lemma integrable_mul_Q_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M A : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    Integrable (fun ω ↦
      (A * ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace) μ := by
  have heq : (fun ω ↦
      (A * ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace) =
      fun ω ↦ ∑ i : S, ∑ j : S, A i j *
        ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) j i := by
    funext ω
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [heq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (integrable_Q_entry hP hγ₀ hγ₁ M hPhat hPhat_meas j i).const_mul (A i j)

/-- Numerator identity of Lemma 2.1 (`lemma: vstar in Y`): factoring out `bhat` by
independence and unbiasedness. -/
theorem num_eq_integral_Yhat_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i))
    (hbhat_memLp : ∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ)
    (hbhat_mean : ∀ s : S, ∫ ω, bhat ω s ∂μ = b s)
    (hind : IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ) :
    ∫ ω, b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω))) ∂μ =
      ∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) ∂μ := by
  have hPhat_ind : IndepFun Phat bhat μ := indepFun_Phat_of_entries hind
  have hR_int (j k : S) :
      Integrable (fun ω ↦ ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k) μ :=
    integrable_one_sub_Yhat_inv_entry hP hγ₀ hγ₁ hPhat hPhat_meas j k
  have hb_int (k : S) : Integrable (fun ω ↦ bhat ω k) μ :=
    (hbhat_memLp k).integrable one_le_two
  have hterm_ind (j k : S) :
      IndepFun (fun ω ↦ ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k)
        (fun ω ↦ bhat ω k) μ :=
    hPhat_ind.comp
      ((@Matrix.measurable_apply S S ℝ _ j k).comp
        (measurable_matrix_inv.comp
          (measurable_matrix_sub measurable_const (measurable_Yhat P γ measurable_id))))
      (measurable_pi_apply k)
  have hterm_int (i j k : S) :
      Integrable (fun ω ↦
        b i * M i j * (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k) * bhat ω k) μ := by
    have hmul := (hterm_ind j k).integrable_mul (hR_int j k) (hb_int k)
    simpa [mul_assoc] using hmul.const_mul (b i * M i j)
  have hterm_exp (i j k : S) :
      ∫ ω, b i * M i j * (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k) * bhat ω k ∂μ =
        ∫ ω, b i * M i j * (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k) * b k ∂μ := by
    have hfac := (hterm_ind j k).integral_fun_mul_eq_mul_integral
      (hR_int j k).aestronglyMeasurable (hb_int k).aestronglyMeasurable
    simp only [mul_assoc, integral_const_mul]
    rw [hfac, hbhat_mean k, integral_mul_const]
  have hlhs_exp (ω : Ω) :
      b ⬝ᵥ (M *ᵥ (bellmanOp P γ *ᵥ ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω))) =
        ∑ i : S, ∑ j : S, ∑ k : S,
          b i * M i j * (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k) * bhat ω k := by
    rw [bellmanOp_mulVec_naiveSol_eq hP (hPhat ω) hγ₀ hγ₁ (bhat ω)]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs_exp (ω : Ω) :
      b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) =
        ∑ i : S, ∑ j : S, ∑ k : S,
          b i * M i j * (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ j k) * b k := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun k _ ↦ by ring
  simp_rw [hlhs_exp, hrhs_exp]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i j k]
  rw [integral_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        integrable_finsetSum Finset.univ fun k _ ↦
          ((hR_int j k).const_mul (b i * M i j)).mul_const (b k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int i j k]
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦
        ((hR_int j k).const_mul (b i * M i j)).mul_const (b k)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int i j k,
    integral_finsetSum Finset.univ fun k _ ↦
      ((hR_int j k).const_mul (b i * M i j)).mul_const (b k)]
  exact Finset.sum_congr rfl fun k _ ↦ hterm_exp i j k

/-- Denominator identity of Lemma 2.1 (`lemma: vstar in Y`): bias-variance decomposition in
terms of `b` and `covMatrixRV bhat μ`. -/
theorem den_eq_integral_Yhat_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i))
    (hbhat_memLp : ∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ)
    (hbhat_mean : ∀ s : S, ∫ ω, bhat ω s ∂μ = b s)
    (hind : IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ) :
    ∫ ω, weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ =
      ∫ ω, b ⬝ᵥ
        (((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) *ᵥ b) ∂μ +
      ∫ ω, (covMatrixRV bhat μ *
        ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ := by
  have hPhat_ind : IndepFun Phat bhat μ := indepFun_Phat_of_entries hind
  let Q (ω : Ω) : Matrix S S ℝ :=
    (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
      ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹
  let Qmap : Matrix S S ℝ → Matrix S S ℝ := fun A ↦
    (((1 : Matrix S S ℝ) - Yhat P A γ)⁻¹)ᵀ * M * ((1 : Matrix S S ℝ) - Yhat P A γ)⁻¹
  have hQmap : Measurable Qmap := by
    have hRmap : Measurable (fun A : Matrix S S ℝ ↦ ((1 : Matrix S S ℝ) - Yhat P A γ)⁻¹) :=
      measurable_matrix_inv.comp
        (measurable_matrix_sub measurable_const (measurable_Yhat P γ measurable_id))
    exact measurable_matrix_mul
      (measurable_matrix_mul (measurable_matrix_transpose hRmap)
        (measurable_const : Measurable (fun _ : Matrix S S ℝ ↦ M))) hRmap
  have hQ_int (j k : S) : Integrable (fun ω ↦ Q ω j k) μ :=
    integrable_Q_entry hP hγ₀ hγ₁ M hPhat hPhat_meas j k
  have hQ_ind (j k : S) : IndepFun (fun ω ↦ Q ω j k) bhat μ :=
    hPhat_ind.comp ((@Matrix.measurable_apply S S ℝ _ j k).comp hQmap) measurable_id
  have hbb_memLp (j k : S) : Integrable (fun ω ↦ bhat ω j * bhat ω k) μ :=
    (hbhat_memLp j).integrable_mul (hbhat_memLp k)
  have hcov_eq (j k : S) :
      ∫ ω, bhat ω j * bhat ω k ∂μ = b j * b k + covMatrixRV bhat μ j k := by
    have hc := covariance_eq_sub (hbhat_memLp j) (hbhat_memLp k)
    simp only [Pi.mul_apply, ← covMatrixRV_apply (X := bhat) (μ := μ)] at hc
    rw [hbhat_mean j, hbhat_mean k] at hc
    linarith
  have hterm_int (j k : S) : Integrable (fun ω ↦ Q ω j k * (bhat ω j * bhat ω k)) μ :=
    ((hQ_ind j k).comp measurable_id
      ((measurable_pi_apply j).mul (measurable_pi_apply k))).integrable_mul
      (hQ_int j k) (hbb_memLp j k)
  have hterm_exp (j k : S) :
      ∫ ω, Q ω j k * (bhat ω j * bhat ω k) ∂μ =
        (∫ ω, Q ω j k ∂μ) * (b j * b k) + (∫ ω, Q ω j k ∂μ) * covMatrixRV bhat μ j k := by
    have hind_jk :
        IndepFun (fun ω ↦ Q ω j k) (fun ω ↦ bhat ω j * bhat ω k) μ :=
      (hQ_ind j k).comp measurable_id ((measurable_pi_apply j).mul (measurable_pi_apply k))
    rw [hind_jk.integral_fun_mul_eq_mul_integral
      (hQ_int j k).aestronglyMeasurable (hbb_memLp j k).aestronglyMeasurable]
    change (∫ ω, Q ω j k ∂μ) * (∫ ω, bhat ω j * bhat ω k ∂μ) = _
    rw [hcov_eq j k]
    ring
  have hpt (ω : Ω) :
      weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) =
        ∑ j : S, ∑ k : S, Q ω j k * (bhat ω j * bhat ω k) := by
    rw [weightedResidualSq_def, bellmanOp_mulVec_naiveSol_eq hP (hPhat ω) hγ₀ hγ₁ (bhat ω)]
    have hmat : (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ bhat ω) ⬝ᵥ
        (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ bhat ω)) =
        bhat ω ⬝ᵥ (Q ω *ᵥ bhat ω) := by
      symm
      dsimp only [Q]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    rw [hmat]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs1 (ω : Ω) :
      b ⬝ᵥ (Q ω *ᵥ b) = ∑ j : S, ∑ k : S, Q ω j k * (b j * b k) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have hrhs2 (ω : Ω) :
      (covMatrixRV bhat μ * Q ω).trace =
        ∑ j : S, ∑ k : S, Q ω j k * covMatrixRV bhat μ j k := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
      rw [(isSymm_covMatrixRV bhat μ).apply k j]
      ring
  change ∫ ω, weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ =
    ∫ ω, b ⬝ᵥ (Q ω *ᵥ b) ∂μ + ∫ ω, (covMatrixRV bhat μ * Q ω).trace ∂μ
  simp_rw [hpt, hrhs1, hrhs2]
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ hterm_int j k]
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hQ_int j k).mul_const (b j * b k)]
  rw [integral_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hQ_int j k).mul_const (covMatrixRV bhat μ j k)]
  have hsum1 :
      (∑ j : S, ∫ ω, ∑ k : S, Q ω j k * (bhat ω j * bhat ω k) ∂μ) =
        ∑ j : S, ∑ k : S,
          ((∫ ω, Q ω j k ∂μ) * (b j * b k) + (∫ ω, Q ω j k ∂μ) * covMatrixRV bhat μ j k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ hterm_int j k]
    exact Finset.sum_congr rfl fun k _ ↦ hterm_exp j k
  have hsum2 :
      (∑ j : S, ∫ ω, ∑ k : S, Q ω j k * (b j * b k) ∂μ) =
        ∑ j : S, ∑ k : S, (∫ ω, Q ω j k ∂μ) * (b j * b k) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hQ_int j k).mul_const (b j * b k)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
  have hsum3 :
      (∑ j : S, ∫ ω, ∑ k : S, Q ω j k * covMatrixRV bhat μ j k ∂μ) =
        ∑ j : S, ∑ k : S, (∫ ω, Q ω j k ∂μ) * covMatrixRV bhat μ j k := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun k _ ↦ (hQ_int j k).mul_const (covMatrixRV bhat μ j k)]
    exact Finset.sum_congr rfl fun k _ ↦ integral_mul_const _ _
  rw [hsum1, hsum2, hsum3]
  simp only [Finset.sum_add_distrib]

/-- Lemma 2.1 (`lemma: vstar in Y`): closed expression for `epsOpt` in terms of `Yhat`, `b`, and
`covMatrixRV bhat μ`. -/
theorem epsOpt_eq_Yhat_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i))
    (hbhat_memLp : ∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ)
    (hbhat_mean : ∀ s : S, ∫ ω, bhat ω s ∂μ = b s)
    (hind : IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ) :
    epsOpt P b γ M Phat bhat μ =
      (∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) ∂μ) /
        (∫ ω, b ⬝ᵥ
          (((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) *ᵥ b) ∂μ +
        ∫ ω, (covMatrixRV bhat μ *
          ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ) := by
  rw [epsOpt_def,
    num_eq_integral_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind,
    den_eq_integral_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind]

/-- Denominator identity of Lemma 2.1 (`lemma: vstar in Y`, `doc_cms.tex` lines 570, 1185):
combines the bias quadratic form and reward covariance trace into
`tr((covMatrixRV bhat μ + Matrix.vecMulVec b b) * Q)`. -/
theorem den_eq_trace_Yhat_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i))
    (hbhat_memLp : ∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ)
    (hbhat_mean : ∀ s : S, ∫ ω, bhat ω s ∂μ = b s)
    (hind : IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ) :
    ∫ ω, weightedResidualSq (bellmanOp P γ) M ((bellmanOp (Phat ω) γ)⁻¹ *ᵥ bhat ω) ∂μ =
      ∫ ω, ((covMatrixRV bhat μ + Matrix.vecMulVec b b) *
        ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ := by
  rw [den_eq_integral_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind]
  have h1 : Integrable (fun ω ↦
      b ⬝ᵥ (((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
        ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹) *ᵥ b)) μ := by
    simpa only [trace_vecMulVec_mul] using
      integrable_mul_Q_trace hP hγ₀ hγ₁ M (Matrix.vecMulVec b b) hPhat hPhat_meas
  have h2 : Integrable (fun ω ↦
      (covMatrixRV bhat μ *
        ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
          ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace) μ :=
    integrable_mul_Q_trace hP hγ₀ hγ₁ M (covMatrixRV bhat μ) hPhat hPhat_meas
  rw [← integral_add h1 h2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only
  rw [Matrix.add_mul, Matrix.trace_add, trace_vecMulVec_mul, add_comm]

/-- Lemma 2.1 (`lemma: vstar in Y`, `doc_cms.tex` eq. `(eq: vstar in Y)`): closed-form trace
representation for `epsOpt` using `covMatrixRV bhat μ + Matrix.vecMulVec b b` (fixing the paper's
`bᵀ b` scalar notation to the outer product `b bᵀ`). -/
theorem epsOpt_eq_trace_Yhat_inv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i))
    (hbhat_memLp : ∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ)
    (hbhat_mean : ∀ s : S, ∫ ω, bhat ω s ∂μ = b s)
    (hind : IndepFun (fun ω (ij : S × S) ↦ Phat ω ij.1 ij.2) bhat μ) :
    epsOpt P b γ M Phat bhat μ =
      (∫ ω, b ⬝ᵥ (M *ᵥ (((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹ *ᵥ b)) ∂μ) /
        ∫ ω, ((covMatrixRV bhat μ + Matrix.vecMulVec b b) *
          ((((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)ᵀ * M *
            ((1 : Matrix S S ℝ) - Yhat P (Phat ω) γ)⁻¹)).trace ∂μ := by
  rw [epsOpt_def,
    num_eq_integral_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind,
    den_eq_trace_Yhat_inv hP b hγ₀ hγ₁ M hPhat hPhat_meas hbhat_memLp hbhat_mean hind]

end Lemma2_1

section Lemma2_1Diag

/-- Second part of Lemma 2.1 (`lemma: vstar in Y`): if entries of `bhat` are pairwise
uncorrelated, then `covMatrixRV bhat μ` is diagonal with entries `Var[bhat · s; μ]`. -/
theorem covMatrixRV_eq_diagonal_of_uncorrelated {S Ω : Type*} [DecidableEq S] [MeasurableSpace Ω]
    {μ : Measure Ω} {bhat : Ω → S → ℝ}
    (hbhat : ∀ s : S, AEMeasurable (fun ω ↦ bhat ω s) μ)
    (huncorr : ∀ s₁ s₂ : S, s₁ ≠ s₂ → cov[fun ω ↦ bhat ω s₁, fun ω ↦ bhat ω s₂; μ] = 0) :
    covMatrixRV bhat μ = Matrix.diagonal (fun s ↦ Var[fun ω ↦ bhat ω s; μ]) := by
  ext s₁ s₂
  by_cases h : s₁ = s₂
  · subst h
    simp [covMatrixRV_apply, covariance_self (hbhat s₁)]
  · simp [covMatrixRV_apply, h, huncorr s₁ s₂ h]

/-- If the coordinates of `bhat` are mutually independent and in `L²(μ)`, then `covMatrixRV bhat μ`
is diagonal with entries `Var[bhat · s; μ]`. -/
theorem covMatrixRV_eq_diagonal_of_iIndepFun {S Ω : Type*} [DecidableEq S] [MeasurableSpace Ω]
    {μ : Measure Ω} {bhat : Ω → S → ℝ} (hbhat : ∀ s : S, MemLp (fun ω ↦ bhat ω s) 2 μ)
    (hind : iIndepFun (fun s ω ↦ bhat ω s) μ) :
    covMatrixRV bhat μ = Matrix.diagonal (fun s ↦ Var[fun ω ↦ bhat ω s; μ]) :=
  covMatrixRV_eq_diagonal_of_uncorrelated (fun s ↦ (hbhat s).aemeasurable)
    fun s₁ s₂ hne ↦ (hind.indepFun hne).covariance_eq_zero (hbhat s₁) (hbhat s₂)

end Lemma2_1Diag

/-! ### 3. Lemma 4.1: Expectations of `Yhat`, `Yhatᵀ * M * Yhat`, `Yhat ^ 2`, and `(Yhatᵀ) ^ 2` -/

section Lemma4_1

private lemma stochastic_entry_le_one {S : Type*} [Fintype S] {P : Matrix S S ℝ}
    (hP : IsStochasticMatrix P) (i j : S) : P i j ≤ 1 := by
  rw [← hP.row_sum i]
  exact Finset.single_le_sum (fun k _ ↦ hP.nonneg i k) (Finset.mem_univ j)

private lemma integrable_Zhat_entry {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {γ : ℝ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) (i j : S) :
    Integrable (fun ω ↦ Zhat P (Phat ω) γ i j) μ := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hm : Measurable (fun ω ↦ Zhat P (Phat ω) γ i j) :=
    (@Matrix.measurable_apply S S ℝ _ i j).comp
      (measurable_Zhat P γ (measurable_Phat_of_rows hPhat_meas))
  refine integrable_of_bounded_measurable μ hm (|γ| * 2) fun ω ↦ ?_
  rw [Zhat_apply, abs_mul]
  have hdiff : |Phat ω i j - P i j| ≤ 2 := by
    calc
      |Phat ω i j - P i j| ≤ |Phat ω i j| + |P i j| := abs_sub _ _
      _ = Phat ω i j + P i j := by
            rw [abs_of_nonneg ((hPhat ω).nonneg i j), abs_of_nonneg (hP.nonneg i j)]
      _ ≤ 1 + 1 := add_le_add (stochastic_entry_le_one (hPhat ω) i j)
        (stochastic_entry_le_one hP i j)
      _ = 2 := by norm_num
  exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg γ)

private lemma integral_Zhat_apply_eq_zero {S Ω : Type*} [Fintype S] [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Matrix S S ℝ} {b : S → ℝ} (γ : ℝ) {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) (i j : S) :
    ∫ ω, Zhat P (Phat ω) γ i j ∂μ = 0 := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, hPhat_mean, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hPhat_ij : Integrable (fun ω ↦ Phat ω i j) μ :=
    integrable_of_bounded_measurable μ ((measurable_pi_apply j).comp (hPhat_meas i)) 1
      fun ω ↦ by
        rw [abs_of_nonneg ((hPhat ω).nonneg i j)]
        exact stochastic_entry_le_one (hPhat ω) i j
  simp only [Zhat_apply, integral_const_mul]
  rw [integral_sub hPhat_ij (integrable_const (P i j)), integral_const, probReal_univ, one_smul,
    hPhat_mean i j, sub_self, mul_zero]

/-- Cross-row independence cancellation: for `i₁ ≠ i₂`,
`𝔼[Zhat i₁ j₁ * Zhat i₂ j₂] = 0`. -/
theorem integral_Zhat_mul_Zhat_of_ne {S Ω : Type*} [Fintype S] [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} (γ : ℝ)
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) {i₁ i₂ : S} (hne : i₁ ≠ i₂) (j₁ j₂ : S) :
    ∫ ω, Zhat P (Phat ω) γ i₁ j₁ * Zhat P (Phat ω) γ i₂ j₂ ∂μ = 0 := by
  obtain ⟨_, _, hPhat_meas, _, _, _, hrow_ind, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  let φ₁ : (S → ℝ) → ℝ := fun r ↦ γ * (r j₁ - P i₁ j₁)
  let φ₂ : (S → ℝ) → ℝ := fun r ↦ γ * (r j₂ - P i₂ j₂)
  have hφ₁ : Measurable φ₁ :=
    measurable_const.mul ((measurable_pi_apply j₁).sub measurable_const)
  have hφ₂ : Measurable φ₂ :=
    measurable_const.mul ((measurable_pi_apply j₂).sub measurable_const)
  have hind : IndepFun (fun ω ↦ Zhat P (Phat ω) γ i₁ j₁) (fun ω ↦ Zhat P (Phat ω) γ i₂ j₂) μ := by
    have heq₁ : (fun ω ↦ Zhat P (Phat ω) γ i₁ j₁) = φ₁ ∘ fun ω ↦ Phat ω i₁ :=
      funext fun ω ↦ Zhat_apply P (Phat ω) γ i₁ j₁
    have heq₂ : (fun ω ↦ Zhat P (Phat ω) γ i₂ j₂) = φ₂ ∘ fun ω ↦ Phat ω i₂ :=
      funext fun ω ↦ Zhat_apply P (Phat ω) γ i₂ j₂
    rw [heq₁, heq₂]
    exact (hrow_ind.indepFun hne).comp hφ₁ hφ₂
  have h1 := integrable_Zhat_entry (γ := γ) hP hmodel i₁ j₁
  have h2 := integrable_Zhat_entry (γ := γ) hP hmodel i₂ j₂
  rw [hind.integral_fun_mul_eq_mul_integral h1.aestronglyMeasurable h2.aestronglyMeasurable]
  change (∫ ω, Zhat P (Phat ω) γ i₁ j₁ ∂μ) * (∫ ω, Zhat P (Phat ω) γ i₂ j₂ ∂μ) = 0
  rw [integral_Zhat_apply_eq_zero γ hmodel i₁ j₁, zero_mul]

private lemma integral_Zhat_mul_Zhat {S Ω : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace Ω] {μ : Measure Ω} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {b : S → ℝ} (γ : ℝ) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) (i₁ j₁ i₂ j₂ : S) :
    ∫ ω, Zhat P (Phat ω) γ i₁ j₁ * Zhat P (Phat ω) γ i₂ j₂ ∂μ =
      if i₁ = i₂ then γ ^ 2 * covMatrixRV (fun ω ↦ Phat ω i₁) μ j₁ j₂ else 0 := by
  by_cases h : i₁ = i₂
  · subst h
    obtain ⟨_, _, _, _, hPhat_mean, _, _, _⟩ :=
      (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
    simp only [↓reduceIte, Zhat_apply, covMatrixRV_apply, covariance]
    have heq : (fun ω ↦ γ * (Phat ω i₁ j₁ - P i₁ j₁) * (γ * (Phat ω i₁ j₂ - P i₁ j₂))) =
        fun ω ↦ γ ^ 2 * ((Phat ω i₁ j₁ - ∫ ω', Phat ω' i₁ j₁ ∂μ) *
          (Phat ω i₁ j₂ - ∫ ω', Phat ω' i₁ j₂ ∂μ)) := by
      funext ω
      rw [hPhat_mean i₁ j₁, hPhat_mean i₁ j₂]
      ring
    rw [heq, integral_const_mul]
  · simp only [h, ↓reduceIte]
    exact integral_Zhat_mul_Zhat_of_ne hP γ hmodel h j₁ j₂

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Entrywise unbiasedness `𝔼[Yhat j k] = 0` under `IsUnbiasedRowIndepModel`. -/
theorem integral_Yhat_apply_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} (γ : ℝ)
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) (j k : S) :
    ∫ ω, Yhat P (Phat ω) γ j k ∂μ = 0 := by
  simp only [Yhat_apply]
  rw [integral_finsetSum Finset.univ fun l _ ↦
    (integrable_Zhat_entry hP hmodel j l).mul_const ((bellmanOp P γ)⁻¹ l k)]
  simp only [integral_mul_const, integral_Zhat_apply_eq_zero γ hmodel, zero_mul,
    Finset.sum_const_zero]

/-- Matrix unbiasedness `𝔼[Yhat] = 0` under `IsUnbiasedRowIndepModel`. -/
theorem integral_Yhat_eq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) :
    ∫ ω, Yhat P (Phat ω) γ ∂μ = 0 := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  ext j k
  rw [matrix_integral_apply (integrable_Yhat (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas) j k,
    integral_Yhat_apply_eq_zero hP γ hmodel j k, Matrix.zero_apply]

/-- Lemma 4.1(1) (`lemma: auxiliary lemma for YMY and Y^2`):
`𝔼[Yhatᵀ * M * Yhat] = GMatOfCov P γ M (fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ)`. -/
theorem integral_Yhat_transpose_mul_M_mul_Yhat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) :
    ∫ ω, (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ ∂μ =
      GMatOfCov P γ M (fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ) := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hInt := integrable_Yhat_transpose_mul_M_mul_Yhat (μ := μ) hP hγ₀ hγ₁ M hPhat hPhat_meas
  have hZ_mul_int (i₁ j₁ i₂ j₂ : S) :
      Integrable (fun ω ↦ Zhat P (Phat ω) γ i₁ j₁ * Zhat P (Phat ω) γ i₂ j₂) μ :=
    (integrable_Zhat_entry hP hmodel i₁ j₁).mul_bdd
      (integrable_Zhat_entry hP hmodel i₂ j₂).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Zhat_apply, Real.norm_eq_abs, abs_mul]
        have hdiff : |Phat ω i₂ j₂ - P i₂ j₂| ≤ 2 := by
          calc
            |Phat ω i₂ j₂ - P i₂ j₂| ≤ |Phat ω i₂ j₂| + |P i₂ j₂| := abs_sub _ _
            _ = Phat ω i₂ j₂ + P i₂ j₂ := by
                  rw [abs_of_nonneg ((hPhat ω).nonneg i₂ j₂), abs_of_nonneg (hP.nonneg i₂ j₂)]
            _ ≤ 1 + 1 :=
                add_le_add (stochastic_entry_le_one (hPhat ω) i₂ j₂)
                  (stochastic_entry_le_one hP i₂ j₂)
            _ = 2 := by norm_num
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg γ))
  ext a d
  rw [matrix_integral_apply hInt a d]
  have hpt (ω : Ω) :
      ((Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ) a d =
        ∑ i₁ : S, ∑ j₁ : S, ∑ i₂ : S, ∑ j₂ : S,
          ((bellmanOp P γ)⁻¹ j₁ a * M i₁ i₂ * (bellmanOp P γ)⁻¹ j₂ d) *
            (Zhat P (Phat ω) γ i₁ j₁ * Zhat P (Phat ω) γ i₂ j₂) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Yhat_apply, Finset.sum_mul,
      Finset.mul_sum]
    conv_lhs =>
      enter [2, x]
      rw [Finset.sum_comm]
      enter [2, x₂]
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦
      Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun i₁ _ ↦
      integrable_finsetSum Finset.univ fun j₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦
          integrable_finsetSum Finset.univ fun j₂ _ ↦ (hZ_mul_int i₁ j₁ i₂ j₂).const_mul _]
  have hsum :
      (∑ i₁ : S, ∫ ω, ∑ j₁ : S, ∑ i₂ : S, ∑ j₂ : S,
        ((bellmanOp P γ)⁻¹ j₁ a * M i₁ i₂ * (bellmanOp P γ)⁻¹ j₂ d) *
          (Zhat P (Phat ω) γ i₁ j₁ * Zhat P (Phat ω) γ i₂ j₂) ∂μ) =
        ∑ i : S, ∑ j₁ : S, ∑ j₂ : S,
          ((bellmanOp P γ)⁻¹ j₁ a * M i i * (bellmanOp P γ)⁻¹ j₂ d) *
            (γ ^ 2 * covMatrixRV (fun ω ↦ Phat ω i) μ j₁ j₂) := by
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun j₁ _ ↦
        integrable_finsetSum Finset.univ fun i₂ _ ↦
          integrable_finsetSum Finset.univ fun j₂ _ ↦ (hZ_mul_int i₁ j₁ i₂ j₂).const_mul _]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun i₂ _ ↦
        integrable_finsetSum Finset.univ fun j₂ _ ↦ (hZ_mul_int i₁ j₁ i₂ j₂).const_mul _]
    simp_rw [integral_finsetSum Finset.univ fun j₂ _ ↦ (hZ_mul_int i₁ j₁ _ j₂).const_mul _,
      integral_const_mul, integral_Zhat_mul_Zhat hP γ hmodel]
    simp
  rw [hsum, GMatOfCov_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

private lemma stateDiag_mul_apply (i a d : S) (B : Matrix S S ℝ) :
    (stateDiag i * B) a d = if a = i then B a d else 0 := by
  rw [Matrix.mul_apply]
  by_cases hai : a = i
  · subst hai
    rw [Finset.sum_eq_single a (fun k _ hka ↦ by simp [stateDiag_apply, hka.symm]) (by simp)]
    simp [stateDiag_apply]
  · simp [stateDiag_apply, hai]

/-- Lemma 4.1(2) (`lemma: auxiliary lemma for YMY and Y^2`):
`𝔼[Yhat ^ 2] = γ ^ 2 • ∑ i, stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * C i * (bellmanOp P γ)⁻¹`. -/
theorem integral_Yhat_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) :
    ∫ ω, (Yhat P (Phat ω) γ) ^ 2 ∂μ =
      γ ^ 2 • ∑ i : S,
        stateDiag i * ((bellmanOp P γ)⁻¹)ᵀ * covMatrixRV (fun ω ↦ Phat ω i) μ *
          (bellmanOp P γ)⁻¹ := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hInt := integrable_Yhat_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  have hZ_mul_int (i₁ j₁ i₂ j₂ : S) :
      Integrable (fun ω ↦ Zhat P (Phat ω) γ i₁ j₁ * Zhat P (Phat ω) γ i₂ j₂) μ :=
    (integrable_Zhat_entry hP hmodel i₁ j₁).mul_bdd
      (integrable_Zhat_entry hP hmodel i₂ j₂).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Zhat_apply, Real.norm_eq_abs, abs_mul]
        have hdiff : |Phat ω i₂ j₂ - P i₂ j₂| ≤ 2 := by
          calc
            |Phat ω i₂ j₂ - P i₂ j₂| ≤ |Phat ω i₂ j₂| + |P i₂ j₂| := abs_sub _ _
            _ = Phat ω i₂ j₂ + P i₂ j₂ := by
                  rw [abs_of_nonneg ((hPhat ω).nonneg i₂ j₂), abs_of_nonneg (hP.nonneg i₂ j₂)]
            _ ≤ 1 + 1 :=
                add_le_add (stochastic_entry_le_one (hPhat ω) i₂ j₂)
                  (stochastic_entry_le_one hP i₂ j₂)
            _ = 2 := by norm_num
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg γ))
  ext a d
  rw [matrix_integral_apply hInt a d]
  have hpt (ω : Ω) :
      ((Yhat P (Phat ω) γ) ^ 2) a d =
        ∑ l : S, ∑ j₁ : S, ∑ j₂ : S,
          ((bellmanOp P γ)⁻¹ j₁ l * (bellmanOp P γ)⁻¹ j₂ d) *
            (Zhat P (Phat ω) γ a j₁ * Zhat P (Phat ω) γ l j₂) := by
    simp only [sq, Matrix.mul_apply, Yhat_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring
  simp_rw [hpt]
  rw [integral_finsetSum Finset.univ fun l _ ↦
      integrable_finsetSum Finset.univ fun j₁ _ ↦
        integrable_finsetSum Finset.univ fun j₂ _ ↦ (hZ_mul_int a j₁ l j₂).const_mul _]
  have hsum :
      (∑ l : S, ∫ ω, ∑ j₁ : S, ∑ j₂ : S,
        ((bellmanOp P γ)⁻¹ j₁ l * (bellmanOp P γ)⁻¹ j₂ d) *
          (Zhat P (Phat ω) γ a j₁ * Zhat P (Phat ω) γ l j₂) ∂μ) =
        ∑ j₁ : S, ∑ j₂ : S,
          ((bellmanOp P γ)⁻¹ j₁ a * (bellmanOp P γ)⁻¹ j₂ d) *
            (γ ^ 2 * covMatrixRV (fun ω ↦ Phat ω a) μ j₁ j₂) := by
    have hstep :
        (∑ l : S, ∫ ω, ∑ j₁ : S, ∑ j₂ : S,
          ((bellmanOp P γ)⁻¹ j₁ l * (bellmanOp P γ)⁻¹ j₂ d) *
            (Zhat P (Phat ω) γ a j₁ * Zhat P (Phat ω) γ l j₂) ∂μ) =
          ∑ l : S, if a = l then
            ∑ j₁ : S, ∑ j₂ : S,
              ((bellmanOp P γ)⁻¹ j₁ l * (bellmanOp P γ)⁻¹ j₂ d) *
                (γ ^ 2 * covMatrixRV (fun ω ↦ Phat ω a) μ j₁ j₂) else 0 := by
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_finsetSum Finset.univ fun j₁ _ ↦
          integrable_finsetSum Finset.univ fun j₂ _ ↦ (hZ_mul_int a j₁ l j₂).const_mul _]
      simp_rw [integral_finsetSum Finset.univ fun j₂ _ ↦ (hZ_mul_int a _ l j₂).const_mul _,
        integral_const_mul, integral_Zhat_mul_Zhat hP γ hmodel]
      by_cases hal : a = l <;> simp [hal]
    rw [hstep]
    simp
  rw [hsum]
  symm
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.mul_assoc,
    stateDiag_mul_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₁ _ ↦ Finset.sum_congr rfl fun j₂ _ ↦ by ring

/-- Lemma 4.1(3) (`lemma: auxiliary lemma for YMY and Y^2`):
`𝔼[(Yhatᵀ) ^ 2] = γ ^ 2 • ∑ i, ((bellmanOp P γ)⁻¹)ᵀ * C i * (bellmanOp P γ)⁻¹ * stateDiag i`. -/
theorem integral_Yhat_transpose_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) :
    ∫ ω, ((Yhat P (Phat ω) γ)ᵀ) ^ 2 ∂μ =
      γ ^ 2 • ∑ i : S,
        ((bellmanOp P γ)⁻¹)ᵀ * covMatrixRV (fun ω ↦ Phat ω i) μ * (bellmanOp P γ)⁻¹ *
          stateDiag i := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have hsq_int := integrable_Yhat_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  have hcomm := (transposeCLM (S := S)).integral_comp_comm hsq_int
  have hlhs : ∫ ω, ((Yhat P (Phat ω) γ)ᵀ) ^ 2 ∂μ = (∫ ω, (Yhat P (Phat ω) γ) ^ 2 ∂μ)ᵀ := by
    rw [← transposeCLM_apply,
      show transposeCLM (∫ ω, (Yhat P (Phat ω) γ) ^ 2 ∂μ) =
          ∫ ω, transposeCLM ((Yhat P (Phat ω) γ) ^ 2) ∂μ from hcomm.symm]
    congr 1
    funext ω
    change ((Yhat P (Phat ω) γ)ᵀ) ^ 2 = (Yhat P (Phat ω) γ ^ 2)ᵀ
    rw [sq, sq, Matrix.transpose_mul]
  rw [hlhs, integral_Yhat_sq hP hγ₀ hγ₁ hmodel, Matrix.transpose_smul, Matrix.transpose_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsd : (stateDiag i)ᵀ = stateDiag i := by
    ext j k
    simp only [Matrix.transpose_apply, stateDiag_apply]
    by_cases hjk : k = j <;> by_cases hji : j = i <;> simp [hjk, hji, eq_comm]
  have hsymm : (covMatrixRV (fun ω ↦ Phat ω i) μ)ᵀ = covMatrixRV (fun ω ↦ Phat ω i) μ :=
    (isSymm_covMatrixRV _ _).eq
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.transpose_mul, hsd,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hsymm]

/-- Combined symmetric second-order matrix expectation:
`𝔼[(Yhatᵀ) ^ 2 * M + M * Yhat ^ 2] = HMatOfCov P γ M C`. -/
theorem integral_Yhat_secondOrder_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {b : S → ℝ} {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) :
    ∫ ω, ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M + M * (Yhat P (Phat ω) γ) ^ 2 ∂μ =
      HMatOfCov P γ M (fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ) := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  have h1 := integrable_Yhat_transpose_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  have h2 := integrable_Yhat_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  have hl : Integrable (fun ω ↦ ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) μ := by
    change Integrable (fun ω ↦ mulRightCLM M (((Yhat P (Phat ω) γ)ᵀ) ^ 2)) μ
    exact (mulRightCLM M).integrable_comp h1
  have hr : Integrable (fun ω ↦ M * (Yhat P (Phat ω) γ) ^ 2) μ := by
    change Integrable (fun ω ↦ mulLeftCLM M ((Yhat P (Phat ω) γ) ^ 2)) μ
    exact (mulLeftCLM M).integrable_comp h2
  have hL : ∫ ω, ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M ∂μ =
      (∫ ω, ((Yhat P (Phat ω) γ)ᵀ) ^ 2 ∂μ) * M :=
    (mulRightCLM M).integral_comp_comm h1
  have hR : ∫ ω, M * (Yhat P (Phat ω) γ) ^ 2 ∂μ =
      M * ∫ ω, (Yhat P (Phat ω) γ) ^ 2 ∂μ :=
    (mulLeftCLM M).integral_comp_comm h2
  rw [integral_add hl hr, hL, hR,
    integral_Yhat_transpose_sq hP hγ₀ hγ₁ hmodel, integral_Yhat_sq hP hγ₀ hγ₁ hmodel,
    HMatOfCov_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_add, Matrix.mul_assoc]

end Lemma4_1

/-! ### 4. Second-Order Approximation `epsSecondOrder`, Remark 2.1, and Theorem 2.1 -/

section Theorem2_1

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Second-order Taylor approximation `ε^⋆` of the optimal shifting factor `epsOpt` from eq.
`(eq: vstar)`. -/
noncomputable def epsSecondOrder {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ)
    (γ : ℝ) (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (covB : Matrix S S ℝ)
    (μ : Measure Ω) : ℝ :=
  (b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * (∫ ω, b ⬝ᵥ
      ((M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) *ᵥ b) ∂μ)) /
    (b ⬝ᵥ (M *ᵥ b) + (∫ ω, b ⬝ᵥ (((Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
        M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) *ᵥ b) ∂μ) +
      (covB * (M + ∫ ω, ((Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
        M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) ∂μ)).trace)

/-- Definitional formula for `epsSecondOrder`. -/
lemma epsSecondOrder_def {Ω : Type*} [MeasurableSpace Ω] (P : Matrix S S ℝ) (b : S → ℝ)
    (γ : ℝ) (M : Matrix S S ℝ) (Phat : Ω → Matrix S S ℝ) (covB : Matrix S S ℝ)
    (μ : Measure Ω) :
    epsSecondOrder P b γ M Phat covB μ =
      (b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * (∫ ω, b ⬝ᵥ
          ((M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) *ᵥ b) ∂μ)) /
        (b ⬝ᵥ (M *ᵥ b) + (∫ ω, b ⬝ᵥ (((Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
            M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) *ᵥ b) ∂μ) +
          (covB * (M + ∫ ω, ((Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
            M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) ∂μ)).trace) :=
  (rfl)

/-- Eq. `(eq: vstar)` (`doc_cms.tex` lines 596–605, 1238): trace-based representation of
`epsSecondOrder` using `covB + Matrix.vecMulVec b b` (fixing the `bᵀ b` scalar notation to
the outer product `b bᵀ`). -/
theorem epsSecondOrder_eq_trace {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ)
    {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M covB : Matrix S S ℝ)
    {Phat : Ω → Matrix S S ℝ} (hPhat : ∀ ω, IsStochasticMatrix (Phat ω))
    (hPhat_meas : ∀ i : S, Measurable (fun ω ↦ Phat ω i)) :
    epsSecondOrder P b γ M Phat covB μ =
      (∫ ω, b ⬝ᵥ ((M + (1 / 2 : ℝ) •
          (M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M)) *ᵥ b) ∂μ) /
        ∫ ω, ((covB + Matrix.vecMulVec b b) *
          (M + (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
            M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M)).trace ∂μ := by
  have hG_int := integrable_Yhat_transpose_mul_M_mul_Yhat (μ := μ) hP hγ₀ hγ₁ M hPhat hPhat_meas
  have h1_int := integrable_Yhat_transpose_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  have h2_int := integrable_Yhat_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  let symTerm (ω : Ω) : Matrix S S ℝ :=
    M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M
  let fullTerm (ω : Ω) : Matrix S S ℝ :=
    (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
      M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M
  have hsym_int : Integrable symTerm μ :=
    ((mulLeftCLM M).integrable_comp h2_int).add ((mulRightCLM M).integrable_comp h1_int)
  have hfull_int : Integrable fullTerm μ :=
    (hG_int.add ((mulLeftCLM M).integrable_comp h2_int)).add
      ((mulRightCLM M).integrable_comp h1_int)
  have hq_sym_int : Integrable (fun ω ↦ b ⬝ᵥ (symTerm ω *ᵥ b)) μ :=
    (quadFormCLM b).integrable_comp hsym_int
  have hq_full_int : Integrable (fun ω ↦ b ⬝ᵥ (fullTerm ω *ᵥ b)) μ :=
    (quadFormCLM b).integrable_comp hfull_int
  have hnum :
      (∫ ω, b ⬝ᵥ ((M + (1 / 2 : ℝ) • symTerm ω) *ᵥ b) ∂μ) =
        b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * ∫ ω, b ⬝ᵥ (symTerm ω *ᵥ b) ∂μ := by
    have hpt : (fun ω ↦ b ⬝ᵥ ((M + (1 / 2 : ℝ) • symTerm ω) *ᵥ b)) =
        fun ω ↦ b ⬝ᵥ (M *ᵥ b) + (1 / 2 : ℝ) * (b ⬝ᵥ (symTerm ω *ᵥ b)) := by
      funext ω
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    have hc : b ⬝ᵥ (M *ᵥ b) = ∫ _ : Ω, b ⬝ᵥ (M *ᵥ b) ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hpt, integral_add (integrable_const _) (hq_sym_int.const_mul (1 / 2 : ℝ)),
      ← hc, integral_const_mul]
  have hcov_int : Integrable (fun ω ↦ (covB * fullTerm ω).trace) μ :=
    (mulLeftTraceCLM covB).integrable_comp hfull_int
  have hcov_comm : (covB * (M + ∫ ω, fullTerm ω ∂μ)).trace =
      ∫ ω, (covB * (M + fullTerm ω)).trace ∂μ := by
    have hcomm := (mulLeftTraceCLM covB).integral_comp_comm hfull_int
    change ∫ ω, (covB * fullTerm ω).trace ∂μ = (covB * ∫ ω, fullTerm ω ∂μ).trace at hcomm
    have hc : (covB * M).trace = ∫ _ : Ω, (covB * M).trace ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [Matrix.mul_add, Matrix.trace_add, ← hcomm, hc,
      ← integral_add (integrable_const _) hcov_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Matrix.mul_add covB M (fullTerm ω), Matrix.trace_add]
  have hb_comm :
      b ⬝ᵥ (M *ᵥ b) + ∫ ω, b ⬝ᵥ (fullTerm ω *ᵥ b) ∂μ =
        ∫ ω, (Matrix.vecMulVec b b * (M + fullTerm ω)).trace ∂μ := by
    have hc : b ⬝ᵥ (M *ᵥ b) = ∫ _ : Ω, b ⬝ᵥ (M *ᵥ b) ∂μ := by
      rw [integral_const, probReal_univ, one_smul]
    rw [hc, ← integral_add (integrable_const _) hq_full_int]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [Matrix.mul_add, Matrix.trace_add, trace_vecMulVec_mul, trace_vecMulVec_mul]
  have hden :
      b ⬝ᵥ (M *ᵥ b) + ∫ ω, b ⬝ᵥ (fullTerm ω *ᵥ b) ∂μ +
          (covB * (M + ∫ ω, fullTerm ω ∂μ)).trace =
        ∫ ω, ((covB + Matrix.vecMulVec b b) *
          (M + (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
            M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M)).trace ∂μ := by
    rw [hb_comm, hcov_comm]
    have h1 : Integrable (fun ω ↦ (Matrix.vecMulVec b b * (M + fullTerm ω)).trace) μ :=
      (mulLeftTraceCLM (Matrix.vecMulVec b b)).integrable_comp
        ((integrable_const M).add hfull_int)
    have h2 : Integrable (fun ω ↦ (covB * (M + fullTerm ω)).trace) μ :=
      (mulLeftTraceCLM covB).integrable_comp ((integrable_const M).add hfull_int)
    rw [← integral_add h1 h2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    have hadd :
        M + fullTerm ω =
          M + (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
            M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M := by
      simp only [fullTerm]
      abel
    rw [Matrix.add_mul, Matrix.trace_add, add_comm, hadd]
  rw [epsSecondOrder_def, hnum, hden]

/-- Remark 2.1 (`rmk: diff_ns`, general row-independent unbiased estimator): `epsSecondOrder`
equals `epsApproxWithCov` with row covariance matrices `C i = covMatrixRV (fun ω ↦ Phat ω i) μ`.
-/
theorem epsSecondOrder_eq_epsApproxWithCov_of_rowIndep {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M covB : Matrix S S ℝ) {Phat : Ω → Matrix S S ℝ}
    {bhat : Ω → S → ℝ} (hmodel : IsUnbiasedRowIndepModel P b Phat bhat μ) :
    epsSecondOrder P b γ M Phat covB μ =
      epsApproxWithCov P b γ M covB (fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ) := by
  obtain ⟨hprob, hPhat, hPhat_meas, _, _, _, _, _⟩ :=
    (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mp hmodel
  have : IsProbabilityMeasure μ := hprob
  let C : S → Matrix S S ℝ := fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ
  have hG_int := integrable_Yhat_transpose_mul_M_mul_Yhat (μ := μ) hP hγ₀ hγ₁ M hPhat hPhat_meas
  have h1_int := integrable_Yhat_transpose_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  have h2_int := integrable_Yhat_sq (μ := μ) hP hγ₀ hγ₁ hPhat hPhat_meas
  have hsym_int : Integrable (fun ω ↦
      M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) μ :=
    ((mulLeftCLM M).integrable_comp h2_int).add ((mulRightCLM M).integrable_comp h1_int)
  have hfull_int : Integrable (fun ω ↦
      (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
        M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) μ :=
    (hG_int.add ((mulLeftCLM M).integrable_comp h2_int)).add
      ((mulRightCLM M).integrable_comp h1_int)
  have hsym_exp :
      ∫ ω, M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M ∂μ =
        HMatOfCov P γ M C := by
    have heq : (fun ω ↦ M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) =
        fun ω ↦ ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M + M * (Yhat P (Phat ω) γ) ^ 2 := by
      funext ω; rw [add_comm]
    rw [heq, integral_Yhat_secondOrder_symm hP hγ₀ hγ₁ M hmodel]
  have hfull_exp :
      ∫ ω, (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
          M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M ∂μ =
        GMatOfCov P γ M C + HMatOfCov P γ M C := by
    have heq : (fun ω ↦ (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
          M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) =
        fun ω ↦ (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
          (((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M + M * (Yhat P (Phat ω) γ) ^ 2) := by
      funext ω; abel
    have hsum_int : Integrable (fun ω ↦
        ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M + M * (Yhat P (Phat ω) γ) ^ 2) μ := by
      change Integrable (fun ω ↦ mulRightCLM M (((Yhat P (Phat ω) γ)ᵀ) ^ 2) +
        mulLeftCLM M ((Yhat P (Phat ω) γ) ^ 2)) μ
      exact ((mulRightCLM M).integrable_comp h1_int).add ((mulLeftCLM M).integrable_comp h2_int)
    rw [heq, integral_add hG_int hsum_int,
      integral_Yhat_transpose_mul_M_mul_Yhat hP hγ₀ hγ₁ M hmodel,
      integral_Yhat_secondOrder_symm hP hγ₀ hγ₁ M hmodel]
  have hq_sym := (quadFormCLM b).integral_comp_comm hsym_int
  have hq_full := (quadFormCLM b).integral_comp_comm hfull_int
  change ∫ ω, b ⬝ᵥ ((M * (Yhat P (Phat ω) γ) ^ 2 +
      ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) *ᵥ b) ∂μ =
      b ⬝ᵥ ((∫ ω, M * (Yhat P (Phat ω) γ) ^ 2 +
        ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M ∂μ) *ᵥ b) at hq_sym
  change ∫ ω, b ⬝ᵥ (((Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
      M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M) *ᵥ b) ∂μ =
      b ⬝ᵥ ((∫ ω, (Yhat P (Phat ω) γ)ᵀ * M * Yhat P (Phat ω) γ +
        M * (Yhat P (Phat ω) γ) ^ 2 + ((Yhat P (Phat ω) γ)ᵀ) ^ 2 * M ∂μ) *ᵥ b) at hq_full
  rw [epsSecondOrder_def, epsApproxWithCov_def, hq_sym, hq_full, hsym_exp, hfull_exp]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
    add_assoc]
  dsimp only [C]

/-- Row covariance of a normalized multinomial transition row equals `multinomialRowCov (P i) n`. -/
theorem covMatrixRV_multinomial_row {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {n : ℕ} (hn : 0 < n) (i : S)
    {X : Ω → S → ℕ} (hX : HasLaw X (multinomialMeasure n (rowSimplex P hP i)) μ)
    {Phat : Ω → Matrix S S ℝ} (hPhat : ∀ ω j, Phat ω i j = (X ω j : ℝ) / (n : ℝ)) :
    covMatrixRV (fun ω ↦ Phat ω i) μ = multinomialRowCov (P i) n := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  ext j k
  simp only [covMatrixRV_apply, multinomialRowCov_apply]
  have h1 : (fun ω ↦ Phat ω i j) = fun ω ↦ (X ω j : ℝ) / (n : ℝ) := funext fun ω ↦ hPhat ω j
  have h2 : (fun ω ↦ Phat ω i k) = fun ω ↦ (X ω k : ℝ) / (n : ℝ) := funext fun ω ↦ hPhat ω k
  rw [h1, h2, covariance_fun_div_left, covariance_fun_div_right]
  have hm1 : AEMeasurable (fun x : S → ℕ ↦ (x j : ℝ))
      (multinomialMeasure n (rowSimplex P hP i)) :=
    ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pi_apply j)).aemeasurable
  have hm2 : AEMeasurable (fun x : S → ℕ ↦ (x k : ℝ))
      (multinomialMeasure n (rowSimplex P hP i)) :=
    ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pi_apply k)).aemeasurable
  rw [hX.covariance_fun_comp hm1 hm2, covariance_cast_apply_multinomialMeasure]
  simp only [coe_rowSimplex_weights]
  field_simp [hn_ne]

omit [DecidableEq S] in
/-- Every `IsMultinomialModel` is an `IsUnbiasedRowIndepModel`. -/
theorem isUnbiasedRowIndepModel_of_isMultinomialModel {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} {P : Matrix S S ℝ} {hP : IsStochasticMatrix P}
    {b : S → ℝ} {n : S → ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b n Phat bhat μ) :
    IsUnbiasedRowIndepModel P b Phat bhat μ := by
  obtain ⟨hprob, hn, hPhat, hPhat_meas, hbhat_memLp, hbhat_mean, hrow_ind, hind, hmult⟩ :=
    (isMultinomialModel_iff hP b n Phat bhat μ).mp hmodel
  refine (isUnbiasedRowIndepModel_iff P b Phat bhat μ).mpr
    ⟨hprob, hPhat, hPhat_meas, hbhat_memLp, ?_, hbhat_mean, hrow_ind, hind⟩
  intro i j
  obtain ⟨X, hX_law, hX_eq⟩ := hmult i
  have hn_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
  have hfun : (fun ω ↦ Phat ω i j) = fun ω ↦ (X ω j : ℝ) / (n i : ℝ) :=
    funext fun ω ↦ hX_eq ω j
  rw [hfun, integral_div]
  have hf : AEStronglyMeasurable (fun x : S → ℕ ↦ (x j : ℝ))
      (multinomialMeasure (n i) (rowSimplex P hP i)) :=
    ((Measurable.of_discrete : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_pi_apply j)).aestronglyMeasurable
  have hcomp : ∫ ω, (X ω j : ℝ) ∂μ =
      ∫ x : S → ℕ, (x j : ℝ) ∂multinomialMeasure (n i) (rowSimplex P hP i) :=
    hX_law.integral_comp hf
  rw [hcomp, integral_cast_apply_multinomialMeasure, coe_rowSimplex_weights]
  field_simp [hn_ne]

/-- Remark 2.1 (`rmk: diff_ns`, per-state sample sizes `n : S → ℕ`): `epsSecondOrder` equals
`epsApproxWithCov` with `B_i = multinomialRowCov (P i) (n i)`. -/
theorem epsSecondOrder_eq_epsApproxWithCov_multinomial_diff_ns {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (M : Matrix S S ℝ) {n : S → ℕ}
    {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b n Phat bhat μ) :
    epsSecondOrder P b γ M Phat (covMatrixRV bhat μ) μ =
      epsApproxWithCov P b γ M (covMatrixRV bhat μ)
        (fun i ↦ multinomialRowCov (P i) (n i)) := by
  have hunb := isUnbiasedRowIndepModel_of_isMultinomialModel hmodel
  rw [epsSecondOrder_eq_epsApproxWithCov_of_rowIndep hP b hγ₀ hγ₁ M (covMatrixRV bhat μ) hunb]
  obtain ⟨_, hn, _, _, _, _, _, _, hmult⟩ :=
    (isMultinomialModel_iff hP b n Phat bhat μ).mp hmodel
  have hC : (fun i ↦ covMatrixRV (fun ω ↦ Phat ω i) μ) =
      fun i ↦ multinomialRowCov (P i) (n i) := by
    funext i
    obtain ⟨X, hX_law, hX_eq⟩ := hmult i
    exact covMatrixRV_multinomial_row hP (hn i) i hX_law hX_eq
  rw [hC]

/-- Theorem 2.1 (`thm: structure of Y'Y and Y^2`): for uniform sample size `n₀ > 0`, the
second-order approximation `epsSecondOrder` equals the expectation-free closed form `epsApprox`. -/
theorem epsSecondOrder_eq_epsApprox {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1) (M : Matrix S S ℝ) {n₀ : ℕ} {Phat : Ω → Matrix S S ℝ} {bhat : Ω → S → ℝ}
    (hmodel : IsMultinomialModel hP b (fun _ ↦ n₀) Phat bhat μ) :
    epsSecondOrder P b γ M Phat (covMatrixRV bhat μ) μ =
      epsApprox P b γ M (covMatrixRV bhat μ) n₀ := by
  rw [epsSecondOrder_eq_epsApproxWithCov_multinomial_diff_ns hP b hγ₀ hγ₁ M hmodel,
    epsApprox_def, epsApproxWithCov_def, GMat_def, HMat_def]

end Theorem2_1

/-! ### 5. Canonical Product-Measure Witness for `IsMultinomialModel` -/

section CanonicalWitness

/-- Existence of a canonical product probability space `(Ω, μ)` and estimators `(Phat, bhat)`
realizing `IsMultinomialModel` for any finite state space `S`, stochastic matrix `P`, reward vector
`b`, and positive per-state sample counts `n`. -/
theorem exists_isMultinomialModel_pi.{u} {S : Type u} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (b : S → ℝ) {n : S → ℕ}
    (hn : ∀ i : S, 0 < n i) :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (Phat : Ω → Matrix S S ℝ) (bhat : Ω → S → ℝ),
      IsMultinomialModel hP b n Phat bhat μ := by
  classical
  let _ : MeasurableSpace S := ⊤
  have _ : MeasurableSingletonClass S := ⟨fun _ ↦ trivial⟩
  let Ω := (i : S) → Fin (n i) → S
  let ν : (i : S) → Measure (Fin (n i) → S) :=
    fun i ↦ Measure.pi fun _ : Fin (n i) ↦ categoricalMeasure (rowSimplex P hP i)
  let μ : Measure Ω := Measure.pi ν
  let Xrow (i : S) (x : Fin (n i) → S) (j : S) : ℕ :=
    (Finset.univ.filter fun k : Fin (n i) ↦ x k = j).card
  let Phat (ω : Ω) (i j : S) : ℝ := (Xrow i (ω i) j : ℝ) / (n i : ℝ)
  let bhat : Ω → S → ℝ := fun _ ↦ b
  refine ⟨Ω, inferInstance, μ, Phat, bhat, ?_⟩
  refine (isMultinomialModel_iff hP b n Phat bhat μ).mpr
    ⟨inferInstance, hn, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    refine ⟨fun i j ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), fun i ↦ ?_⟩
    have hn_ne : (n i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hn i).ne'
    have hsum_nat : ∑ j : S, Xrow i (ω i) j = n i := by
      have hfib := Finset.card_eq_sum_card_fiberwise (f := fun k : Fin (n i) ↦ ω i k)
        (s := Finset.univ) (t := Finset.univ) fun k _ ↦ Finset.mem_univ (ω i k)
      simpa [Xrow] using hfib.symm
    have hsum_real : ∑ j : S, (Xrow i (ω i) j : ℝ) = (n i : ℝ) := by
      exact_mod_cast hsum_nat
    simp only [Phat, ← Finset.sum_div, hsum_real, div_self hn_ne]
  · intro i
    have hrow : Measurable (fun x : Fin (n i) → S ↦ fun j : S ↦ (Xrow i x j : ℝ) / (n i : ℝ)) :=
      Measurable.of_discrete
    exact hrow.comp (measurable_pi_apply i)
  · intro s
    exact memLp_const (b s)
  · intro s
    simp [bhat]
  · refine iIndepFun_pi (μ := ν)
      (X := fun i (x : Fin (n i) → S) (j : S) ↦ (Xrow i x j : ℝ) / (n i : ℝ)) fun i ↦ ?_
    exact (Measurable.of_discrete (f := fun x : Fin (n i) → S ↦
      fun j : S ↦ (Xrow i x j : ℝ) / (n i : ℝ))).aemeasurable
  · exact indepFun_const_right _ b
  · intro i
    refine ⟨fun ω j ↦ Xrow i (ω i) j, ?_, fun _ _ ↦ rfl⟩
    have heval : HasLaw (fun ω : Ω ↦ ω i) (ν i) μ :=
      (measurePreserving_eval ν i).hasLaw
    have hcount : HasLaw (Xrow i) (multinomialMeasure (n i) (rowSimplex P hP i)) (ν i) := by
      refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
      simpa [ν, Xrow] using
        map_card_filter_pi_categoricalMeasure (J := Fin (n i)) (rowSimplex P hP i)
    exact hcount.comp heval

end CanonicalWitness

end Papers.arxiv_2110_12658
