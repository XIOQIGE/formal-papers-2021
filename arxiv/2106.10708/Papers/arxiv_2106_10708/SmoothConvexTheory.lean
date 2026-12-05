module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul-Aymeric McRae, Prasanna Parthasarathi,
   Mahmoud Assran, Sarath Chandar, "Memory Augmented Optimizers for Deep Learning",
   arXiv:2106.10708 (v1), https://arxiv.org/abs/2106.10708. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Independence.Integration

/-!
# Smooth Strongly Convex Theory and System Matrices

Formalizes the smooth strongly convex optimization machinery, integral Taylor representation,
system matrix spectral-norm rate suprema, suboptimality recursion, and repaired `K = 1`
expectation SGD convergence bound from Section 3 (`Sections/Theory.tex`) and Appendix B
(`Appendix-Sections/Theory.tex`) of McRae, Parthasarathi, Assran, and Chandar (2021).

## Main declarations

* `lambdaMatrix`, `lambdaCompanion`: literal block-identity system matrix `Λ` of Theorem 1
  (`Sections/Theory.tex`) and the subdiagonal shift companion matrix
  (`Appendix-Sections/Theory.tex`).
* `qRate`, `qCompanionRate`, `qCompanionSpectralRate`: suprema of `Matrix.spectralNorm` and
  complexified `spectralRadius` over `w k ∈ [0, 1]` and `η k ∈ [μ, L]`, with `qRate_one_eq` and
  `qRate_one_lt_one_of_pos_lt`.
* `existsUnique_isMinOn_of_strongConvexOn_hasLipschitzGrad`, `gradient_eq_zero_of_isMin`:
  unique global minimizer and Fermat stationarity on finite-dimensional real inner product spaces.
* `averagedHessian`, `gradient_sub_eq_averagedHessian`, `isSymmetric_hessianOperator_of_contDiff`,
  `hessianOperator_inner_ge`, `hessianOperator_inner_le`, `isSymmetric_averagedHessian`,
  `averagedHessian_inner_ge`, `averagedHessian_inner_le`, `norm_sub_smul_le_qRate_one`:
  integral Taylor identity (`eq:taylor`), `[μ, L]` quadratic bounds, and spectral contraction.
* `sgdc_suboptimality_step_eq`: exact one-step error recursion (`Appendix-Sections/Theory.tex`).
* `integral_inner_sub_smul_gradient_eq_zero_of_indepFun`, `expected_sq_norm_sub_le_of_k_eq_one`,
  `expected_sq_norm_sub_le_of_k_eq_one_of_indep`: independence orthogonality and the repaired
  `K = 1` expectation SGD convergence bound.

## Source correspondence

* `Sections/Theory.tex:27-41`: `lambdaMatrix`, `qRate`, `qRate_one_eq`,
  `qRate_one_lt_one_of_pos_lt`.
* `Sections/Theory.tex:17-18`: `existsUnique_isMinOn_of_strongConvexOn_hasLipschitzGrad`,
  `gradient_eq_zero_of_isMin`, `hessianOperator_inner_ge`, `hessianOperator_inner_le`.
* `Appendix-Sections/Theory.tex:6`: `averagedHessian`, `gradient_sub_eq_averagedHessian`.
* `Appendix-Sections/Theory.tex:24`: `sgdc_suboptimality_step_eq`.
* `Sections/Theory.tex:44,49`: `expected_sq_norm_sub_le_of_k_eq_one`.

## Formalization notes

* `Sections/Theory.tex:9,10,13` and `Appendix-Sections/Theory.tex:11` write `f` for `F`.
* `Sections/Theory.tex:49` writes `max_{η ∈ [μ, L]} |1 - α η L|` with a stray `L` instead of
  `max_{η ∈ [μ, L]} |1 - α η| = max |1 - α * μ| |1 - α * L|` (`qRate_one_eq`).
* `Sections/Theory.tex:44` omits expectation `𝔼[·]` and assumes `q_{(α, K)} < 1` (impossible for
  `K ≥ 2`); `expected_sq_norm_sub_le_of_k_eq_one` formalizes the sound `K = 1` expectation bound.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2106_10708

/-! ### 1. System Matrices and Rate Definitions -/

section SystemMatrices

/-- The `K × K` system matrix `Λ` from Theorem 1 (`Sections/Theory.tex:33-41`). -/
def lambdaMatrix (K : ℕ) (α : ℝ) (w η : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun (i j : Fin K) ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then 1 - α * η j else -(α * w j * η j)
    else
      if i = j then 1 else 0

/-- Definitional formula for `lambdaMatrix`. -/
theorem lambdaMatrix_def (K : ℕ) (α : ℝ) (w η : Fin K → ℝ) :
    lambdaMatrix K α w η = Matrix.of fun (i j : Fin K) ↦
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 - α * η j else -(α * w j * η j)
      else
        if i = j then 1 else 0 := by rfl

/-- Entrywise evaluation of `lambdaMatrix`. -/
@[simp]
theorem lambdaMatrix_apply (K : ℕ) (α : ℝ) (w η : Fin K → ℝ) (i j : Fin K) :
    lambdaMatrix K α w η i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 - α * η j else -(α * w j * η j)
      else
        if i = j then 1 else 0 := by rfl

/-- Top-left entry of `lambdaMatrix` for `K > 0`. -/
theorem lambdaMatrix_zero_zero (K : ℕ) [NeZero K] (α : ℝ) (w η : Fin K → ℝ) :
    lambdaMatrix K α w η 0 0 = 1 - α * η 0 := by
  simp only [lambdaMatrix_apply, Fin.val_zero, ↓reduceIte]

/-- Off-diagonal entries in row `0` of `lambdaMatrix`. -/
theorem lambdaMatrix_zero_of_ne_zero {K : ℕ} [NeZero K] (α : ℝ) (w η : Fin K → ℝ)
    {j : Fin K} (hj : j ≠ 0) : lambdaMatrix K α w η 0 j = -(α * w j * η j) := by
  have hj0 : (j : ℕ) ≠ 0 := fun h ↦ hj (Fin.ext h)
  simp [hj0]

/-- Subdiagonal-block entries (`i > 0`) of `lambdaMatrix`. -/
theorem lambdaMatrix_of_ne_zero {K : ℕ} [NeZero K] (α : ℝ) (w η : Fin K → ℝ)
    {i : Fin K} (hi : i ≠ 0) (j : Fin K) :
    lambdaMatrix K α w η i j = if i = j then 1 else 0 := by
  have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
  simp [hi0]

/-- The `K × K` subdiagonal shift companion matrix for the unrolled system. -/
def lambdaCompanion (K : ℕ) (α : ℝ) (w η : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun (i j : Fin K) ↦
    if (i : ℕ) = 0 then
      if (j : ℕ) = 0 then 1 - α * η j else -(α * w j * η j)
    else
      if (i : ℕ) = (j : ℕ) + 1 then 1 else 0

/-- Definitional formula for `lambdaCompanion`. -/
theorem lambdaCompanion_def (K : ℕ) (α : ℝ) (w η : Fin K → ℝ) :
    lambdaCompanion K α w η = Matrix.of fun (i j : Fin K) ↦
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 - α * η j else -(α * w j * η j)
      else
        if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- Entrywise evaluation of `lambdaCompanion`. -/
@[simp]
theorem lambdaCompanion_apply (K : ℕ) (α : ℝ) (w η : Fin K → ℝ) (i j : Fin K) :
    lambdaCompanion K α w η i j =
      if (i : ℕ) = 0 then
        if (j : ℕ) = 0 then 1 - α * η j else -(α * w j * η j)
      else
        if (i : ℕ) = (j : ℕ) + 1 then 1 else 0 := by rfl

/-- At `K = 1`, `lambdaCompanion` coincides with `lambdaMatrix`. -/
theorem lambdaCompanion_one_eq_lambdaMatrix (α : ℝ) (w η : Fin 1 → ℝ) :
    lambdaCompanion 1 α w η = lambdaMatrix 1 α w η := by
  ext i j; fin_cases i; fin_cases j; simp

/-- Worst-case spectral-norm convergence rate `q_{(α, K)}` over `w k ∈ [0, 1]` and
`η k ∈ [μ, L]` for `lambdaMatrix` (`Sections/Theory.tex:29`). -/
def qRate (K : ℕ) (α μ L : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
    (∀ k, η k ∈ Set.Icc μ L) ∧ r = Matrix.spectralNorm (lambdaMatrix K α w η)}

/-- Definitional formula for `qRate`. -/
theorem qRate_def (K : ℕ) (α μ L : ℝ) :
    qRate K α μ L = sSup {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧ r = Matrix.spectralNorm (lambdaMatrix K α w η)} := by rfl

/-- Worst-case spectral-norm convergence rate over `w k ∈ [0, 1]` and `η k ∈ [μ, L]` for
`lambdaCompanion`. -/
def qCompanionRate (K : ℕ) (α μ L : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
    (∀ k, η k ∈ Set.Icc μ L) ∧ r = Matrix.spectralNorm (lambdaCompanion K α w η)}

/-- Definitional formula for `qCompanionRate`. -/
theorem qCompanionRate_def (K : ℕ) (α μ L : ℝ) :
    qCompanionRate K α μ L = sSup {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧ r = Matrix.spectralNorm (lambdaCompanion K α w η)} := by rfl

/-- Worst-case complexified spectral radius over `w k ∈ [0, 1]` and `η k ∈ [μ, L]` for
`lambdaCompanion`. -/
def qCompanionSpectralRate (K : ℕ) (α μ L : ℝ) : ℝ :=
  sSup {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
    (∀ k, η k ∈ Set.Icc μ L) ∧
    r = (spectralRadius ℂ ((lambdaCompanion K α w η).map Complex.ofReal)).toReal}

/-- Definitional formula for `qCompanionSpectralRate`. -/
theorem qCompanionSpectralRate_def (K : ℕ) (α μ L : ℝ) :
    qCompanionSpectralRate K α μ L = sSup {r : ℝ | ∃ w η : Fin K → ℝ,
      (∀ k, w k ∈ Set.Icc 0 1) ∧ (∀ k, η k ∈ Set.Icc μ L) ∧
      r = (spectralRadius ℂ ((lambdaCompanion K α w η).map Complex.ofReal)).toReal} := by rfl

private lemma abs_le_max_abs_of_mem_Icc {x μ L : ℝ} (hx : x ∈ Set.Icc μ L) :
    |x| ≤ max |μ| |L| :=
  abs_le.2 ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le μ).trans hx.1),
    hx.2.trans ((le_abs_self L).trans (le_max_right _ _))⟩

private lemma row_entry_abs_le {K : ℕ} {α μ L : ℝ} {w η : Fin K → ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 1) (hη : ∀ k, η k ∈ Set.Icc μ L)
    (A : Matrix (Fin K) (Fin K) ℝ)
    (h0 : ∀ j : Fin K, A ⟨0, j.pos⟩ j = if (j : ℕ) = 0 then 1 - α * η j else -(α * w j * η j))
    (h1 : ∀ i j : Fin K, (i : ℕ) ≠ 0 → |A i j| ≤ 1) (i j : Fin K) :
    |A i j| ≤ 1 + |α| * max |μ| |L| := by
  have hnonneg : 0 ≤ |α| * max |μ| |L| :=
    mul_nonneg (abs_nonneg α) ((abs_nonneg μ).trans (le_max_left |μ| |L|))
  by_cases hi : (i : ℕ) = 0
  · rw [show i = ⟨0, j.pos⟩ from Fin.ext hi, h0 j]
    have hηj := abs_le_max_abs_of_mem_Icc (hη j)
    split_ifs
    · calc |1 - α * η j| ≤ 1 + |α * η j| := by simpa only [abs_one] using abs_sub 1 (α * η j)
        _ ≤ 1 + |α| * max |μ| |L| := by rw [abs_mul]; gcongr
    · have hwj : |w j| ≤ 1 := abs_le.2 ⟨by linarith [(hw j).1], (hw j).2⟩
      calc |-(α * w j * η j)| = |α| * |w j| * |η j| := by rw [abs_neg, abs_mul, abs_mul]
        _ ≤ |α| * 1 * max |μ| |L| := by gcongr
        _ ≤ 1 + |α| * max |μ| |L| := by linarith
  · exact (h1 i j hi).trans (by linarith)

private lemma lambdaMatrix_entry_abs_le {K : ℕ} {α μ L : ℝ} {w η : Fin K → ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 1) (hη : ∀ k, η k ∈ Set.Icc μ L) (i j : Fin K) :
    |lambdaMatrix K α w η i j| ≤ 1 + |α| * max |μ| |L| :=
  row_entry_abs_le hw hη (lambdaMatrix K α w η) (fun _ ↦ by simp)
    (fun i j hi ↦ by
      rw [lambdaMatrix_apply, ite_eq_right_iff.2 fun h ↦ absurd h hi]
      split_ifs <;> norm_num) i j

private lemma lambdaCompanion_entry_abs_le {K : ℕ} {α μ L : ℝ} {w η : Fin K → ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 1) (hη : ∀ k, η k ∈ Set.Icc μ L) (i j : Fin K) :
    |lambdaCompanion K α w η i j| ≤ 1 + |α| * max |μ| |L| :=
  row_entry_abs_le hw hη (lambdaCompanion K α w η) (fun _ ↦ by simp)
    (fun i j hi ↦ by
      rw [lambdaCompanion_apply, ite_eq_right_iff.2 fun h ↦ absurd h hi]
      split_ifs <;> norm_num) i j

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_le_of_entry_norm_le {K : ℕ} {𝕜 : Type*} [SeminormedAddCommGroup 𝕜]
    {A : Matrix (Fin K) (Fin K) 𝕜} {M : ℝ} (hA : ∀ i j : Fin K, ‖A i j‖ ≤ M) :
    ‖A‖ ≤ (∑ _i : Fin K, ∑ _j : Fin K, M ^ 2) ^ ((1 : ℝ) / 2) := by
  rw [Matrix.frobenius_norm_def]
  refine Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) (by norm_num)
  rw [Real.rpow_two]; exact pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2

/-- `qRate K α μ L` is nonnegative. -/
theorem qRate_nonneg (K : ℕ) (α μ L : ℝ) : 0 ≤ qRate K α μ L := by
  rw [qRate_def]; exact Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ Matrix.spectralNorm_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- The defining set of `qRate K α μ L` is bounded above. -/
theorem qRate_bddAbove (K : ℕ) (α μ L : ℝ) :
    BddAbove {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧ r = Matrix.spectralNorm (lambdaMatrix K α w η)} :=
  ⟨(∑ _i : Fin K, ∑ _j : Fin K, (1 + |α| * max |μ| |L|) ^ 2) ^ ((1 : ℝ) / 2),
    fun _ ⟨_, _, hw, hη, h⟩ ↦ h ▸ (Matrix.spectralNorm_le_frobenius_norm _).trans
      (frobenius_norm_le_of_entry_norm_le fun i j ↦ by
        simpa [Real.norm_eq_abs] using lambdaMatrix_entry_abs_le hw hη i j)⟩

/-- The defining set of `qRate K α μ L` is nonempty whenever `μ ≤ L`. -/
theorem qRate_nonempty {K : ℕ} {α μ L : ℝ} (hμL : μ ≤ L) :
    {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧ r = Matrix.spectralNorm (lambdaMatrix K α w η)}.Nonempty :=
  ⟨_, fun _ ↦ 0, fun _ ↦ μ, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, hμL⟩, rfl⟩

/-- Any admissible parameters satisfy
`Matrix.spectralNorm (lambdaMatrix K α w η) ≤ qRate K α μ L`. -/
theorem spectralNorm_lambdaMatrix_le_qRate {K : ℕ} {α μ L : ℝ} {w η : Fin K → ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 1) (hη : ∀ k, η k ∈ Set.Icc μ L) :
    Matrix.spectralNorm (lambdaMatrix K α w η) ≤ qRate K α μ L :=
  le_csSup (qRate_bddAbove K α μ L) ⟨w, η, hw, hη, rfl⟩

/-- `qCompanionRate K α μ L` is nonnegative. -/
theorem qCompanionRate_nonneg (K : ℕ) (α μ L : ℝ) : 0 ≤ qCompanionRate K α μ L := by
  rw [qCompanionRate_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ Matrix.spectralNorm_nonneg _

open scoped Matrix.Norms.Frobenius in
/-- The defining set of `qCompanionRate K α μ L` is bounded above. -/
theorem qCompanionRate_bddAbove (K : ℕ) (α μ L : ℝ) :
    BddAbove {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧ r = Matrix.spectralNorm (lambdaCompanion K α w η)} :=
  ⟨(∑ _i : Fin K, ∑ _j : Fin K, (1 + |α| * max |μ| |L|) ^ 2) ^ ((1 : ℝ) / 2),
    fun _ ⟨_, _, hw, hη, h⟩ ↦ h ▸ (Matrix.spectralNorm_le_frobenius_norm _).trans
      (frobenius_norm_le_of_entry_norm_le fun i j ↦ by
        simpa [Real.norm_eq_abs] using lambdaCompanion_entry_abs_le hw hη i j)⟩

/-- The defining set of `qCompanionRate K α μ L` is nonempty whenever `μ ≤ L`. -/
theorem qCompanionRate_nonempty {K : ℕ} {α μ L : ℝ} (hμL : μ ≤ L) :
    {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧
      r = Matrix.spectralNorm (lambdaCompanion K α w η)}.Nonempty :=
  ⟨_, fun _ ↦ 0, fun _ ↦ μ, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, hμL⟩, rfl⟩

/-- Any admissible parameters satisfy
`Matrix.spectralNorm (lambdaCompanion K α w η) ≤ qCompanionRate K α μ L`. -/
theorem spectralNorm_lambdaCompanion_le_qCompanionRate {K : ℕ} {α μ L : ℝ} {w η : Fin K → ℝ}
    (hw : ∀ k, w k ∈ Set.Icc 0 1) (hη : ∀ k, η k ∈ Set.Icc μ L) :
    Matrix.spectralNorm (lambdaCompanion K α w η) ≤ qCompanionRate K α μ L :=
  le_csSup (qCompanionRate_bddAbove K α μ L) ⟨w, η, hw, hη, rfl⟩

/-- `qCompanionSpectralRate K α μ L` is nonnegative. -/
theorem qCompanionSpectralRate_nonneg (K : ℕ) (α μ L : ℝ) :
    0 ≤ qCompanionSpectralRate K α μ L := by
  rw [qCompanionSpectralRate_def]
  exact Real.sSup_nonneg fun _ ⟨_, _, _, _, h⟩ ↦ h ▸ ENNReal.toReal_nonneg

open scoped Matrix.Norms.Frobenius in
/-- The defining set of `qCompanionSpectralRate K α μ L` is bounded above. -/
theorem qCompanionSpectralRate_bddAbove (K : ℕ) (α μ L : ℝ) :
    BddAbove {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧
      r = (spectralRadius ℂ ((lambdaCompanion K α w η).map Complex.ofReal)).toReal} := by
  refine ⟨(∑ _i : Fin K, ∑ _j : Fin K, (1 + |α| * max |μ| |L|) ^ 2) ^ ((1 : ℝ) / 2), ?_⟩
  rintro _ ⟨w, η, hw, hη, rfl⟩
  have hle : spectralRadius ℂ ((lambdaCompanion K α w η).map Complex.ofReal) ≤
      ‖(lambdaCompanion K α w η).map Complex.ofReal‖₊ := spectralRadius_le_nnNorm _
  have hreal : (spectralRadius ℂ ((lambdaCompanion K α w η).map Complex.ofReal)).toReal ≤
      ‖(lambdaCompanion K α w η).map Complex.ofReal‖ := by
    simpa [coe_nnNorm] using ENNReal.toReal_mono ENNReal.coe_ne_top hle
  exact hreal.trans (frobenius_norm_le_of_entry_norm_le fun i j ↦ by
    simpa [Real.norm_eq_abs] using lambdaCompanion_entry_abs_le hw hη i j)

/-- The defining set of `qCompanionSpectralRate K α μ L` is nonempty whenever `μ ≤ L`. -/
theorem qCompanionSpectralRate_nonempty {K : ℕ} {α μ L : ℝ} (hμL : μ ≤ L) :
    {r : ℝ | ∃ w η : Fin K → ℝ, (∀ k, w k ∈ Set.Icc 0 1) ∧
      (∀ k, η k ∈ Set.Icc μ L) ∧
      r = (spectralRadius ℂ ((lambdaCompanion K α w η).map Complex.ofReal)).toReal}.Nonempty :=
  ⟨_, fun _ ↦ 0, fun _ ↦ μ, fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ ⟨le_rfl, hμL⟩, rfl⟩

/-- Any admissible parameters have complexified companion spectral radius at most
`qCompanionSpectralRate K α μ L`. -/
theorem toReal_spectralRadius_lambdaCompanion_le_qCompanionSpectralRate {K : ℕ} {α μ L : ℝ}
    {w η : Fin K → ℝ} (hw : ∀ k, w k ∈ Set.Icc 0 1) (hη : ∀ k, η k ∈ Set.Icc μ L) :
    (spectralRadius ℂ ((lambdaCompanion K α w η).map Complex.ofReal)).toReal ≤
      qCompanionSpectralRate K α μ L :=
  le_csSup (qCompanionSpectralRate_bddAbove K α μ L) ⟨w, η, hw, hη, rfl⟩

/-- For `K = 1`, the spectral norm of `lambdaMatrix 1 α w η` equals `|1 - α * η 0|`. -/
theorem spectralNorm_lambdaMatrix_one_eq (α : ℝ) (w η : Fin 1 → ℝ) :
    Matrix.spectralNorm (lambdaMatrix 1 α w η) = |1 - α * η 0| := by
  refine le_antisymm ((Matrix.spectralNorm_le_iff (abs_nonneg _)).2 fun x ↦ ?_) ?_
  · have hx : ‖x‖ = |x 0| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 <| by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hAx : ‖(lambdaMatrix 1 α w η).toEuclideanLin x‖ = |1 - α * η 0| * |x 0| :=
      (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _))).1 <| by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
          Real.norm_eq_abs, mul_pow]
    rw [hAx, hx]
  · have hb := Matrix.norm_toEuclideanLin_le_spectralNorm (lambdaMatrix 1 α w η)
      (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    have hs : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    have hm : ‖(lambdaMatrix 1 α w η).toEuclideanLin (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ =
        |1 - α * η 0| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).1 <| by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Real.norm_eq_abs]
    rwa [hs, mul_one, hm] at hb

/-- Explicit formula for `qRate 1 α μ L` when `μ ≤ L`: `max |1 - α * μ| |1 - α * L|`. -/
theorem qRate_one_eq {α μ L : ℝ} (hμL : μ ≤ L) :
    qRate 1 α μ L = max |1 - α * μ| |1 - α * L| := by
  refine le_antisymm ?_ (max_le ?_ ?_)
  · rw [qRate_def]
    refine csSup_le (qRate_nonempty hμL) fun _ ⟨_, η, _, hη, h⟩ ↦ h ▸ ?_
    rw [spectralNorm_lambdaMatrix_one_eq]
    have h0 := hη 0
    rcases le_total 0 α with hα | hα
    · have h1 : 1 - α * L ≤ 1 - α * η 0 := by nlinarith [h0.2]
      have h2 : 1 - α * η 0 ≤ 1 - α * μ := by nlinarith [h0.1]
      exact abs_le.2 ⟨by linarith [neg_abs_le (1 - α * L), le_max_right |1 - α * μ| |1 - α * L|],
        by linarith [le_abs_self (1 - α * μ), le_max_left |1 - α * μ| |1 - α * L|]⟩
    · have h1 : 1 - α * μ ≤ 1 - α * η 0 := by nlinarith [h0.1]
      have h2 : 1 - α * η 0 ≤ 1 - α * L := by nlinarith [h0.2]
      exact abs_le.2 ⟨by linarith [neg_abs_le (1 - α * μ), le_max_left |1 - α * μ| |1 - α * L|],
        by linarith [le_abs_self (1 - α * L), le_max_right |1 - α * μ| |1 - α * L|]⟩
  · simpa [spectralNorm_lambdaMatrix_one_eq] using
      spectralNorm_lambdaMatrix_le_qRate (K := 1) (α := α) (μ := μ) (L := L)
        (w := fun _ ↦ 0) (η := fun _ ↦ μ) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) fun _ ↦ ⟨le_rfl, hμL⟩
  · simpa [spectralNorm_lambdaMatrix_one_eq] using
      spectralNorm_lambdaMatrix_le_qRate (K := 1) (α := α) (μ := μ) (L := L)
        (w := fun _ ↦ 0) (η := fun _ ↦ L) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) fun _ ↦ ⟨hμL, le_rfl⟩

/-- At `K = 1`, `qCompanionRate` equals `qRate`. -/
theorem qCompanionRate_one_eq (α μ L : ℝ) : qCompanionRate 1 α μ L = qRate 1 α μ L := by
  rw [qCompanionRate_def, qRate_def]; congr 1; ext r; simp [lambdaCompanion_one_eq_lambdaMatrix]

/-- Strict contraction `qRate 1 α μ L < 1` for `0 < μ ≤ L` and `0 < α < 2 / L`. -/
theorem qRate_one_lt_one_of_pos_lt {α μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hα_pos : 0 < α) (hα_lt : α < 2 / L) : qRate 1 α μ L < 1 := by
  rw [qRate_one_eq hμL]
  have hL : 0 < L := hμ.trans_le hμL
  have hαL : α * L < 2 := (lt_div_iff₀ hL).1 hα_lt
  have hαμ : α * μ < 2 := (mul_le_mul_of_nonneg_left hμL hα_pos.le).trans_lt hαL
  exact max_lt (abs_lt.2 ⟨by linarith, by nlinarith⟩) (abs_lt.2 ⟨by linarith, by nlinarith⟩)

end SystemMatrices

/-! ### 2. Unique Minimizer and Fermat Stationarity -/

section Minimizer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strongly convex `L`-smooth function (`0 < μ`) on a finite-dimensional real inner product
space has a unique global minimizer. -/
theorem existsUnique_isMinOn_of_strongConvexOn_hasLipschitzGrad [FiniteDimensional ℝ E]
    {μ L : ℝ} {F : E → ℝ} (hμ : 0 < μ) (hconv : StrongConvexOn Set.univ μ F)
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) :
    ∃! θStar : E, IsMinOn F Set.univ θStar := by
  let c : ℝ := ‖gradient F 0‖
  let R : ℝ := 2 * c / μ + 1
  have hR_pos : 0 < R := by positivity
  have hcoerc : ∀ x : E, R < ‖x‖ → F 0 < F x := fun x hxR ↦ by
    have hlow := hconv.add_inner_add_half_le_of_hasFDerivAt (hsmooth.hasFDerivAt 0) x
    rw [sub_zero] at hlow
    have hcs : -c * ‖x‖ ≤ ⟪gradient F 0, x⟫_ℝ := by
      linarith [(abs_le.1 (abs_real_inner_le_norm (gradient F 0) x)).1]
    have hμx : c < μ / 2 * ‖x‖ := by
      have h1 : 2 * c / μ < ‖x‖ := by dsimp [R] at hxR; linarith
      linarith [(div_lt_iff₀ hμ).1 h1]
    nlinarith [mul_pos (sub_pos.2 hμx) (hR_pos.trans hxR)]
  obtain ⟨θStar, _, hθStar_min⟩ := (isCompact_closedBall (0 : E) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hsmooth.continuous.continuousOn
  have hmin : IsMinOn F Set.univ θStar := fun x _ ↦ by
    by_cases hx : x ∈ Metric.closedBall (0 : E) R
    · exact hθStar_min hx
    · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
      exact (hθStar_min (Metric.mem_closedBall_self hR_pos.le)).trans (hcoerc x hx).le
  refine ⟨θStar, hmin, fun y hymin ↦ ?_⟩
  have hsq := hconv.half_mul_norm_sub_sq_le_of_isMin hmin y
  have hle0 : F y - F θStar ≤ 0 := sub_nonpos.2 (hymin (Set.mem_univ θStar))
  have hnorm0 : ‖y - θStar‖ ^ 2 ≤ 0 := by nlinarith
  have hnorm : ‖y - θStar‖ = 0 := by nlinarith [norm_nonneg (y - θStar), sq_nonneg ‖y - θStar‖]
  exact sub_eq_zero.1 (norm_eq_zero.1 hnorm)

/-- Fermat's first-order stationarity condition: at any global minimizer `θStar` of an
`L`-smooth function, `gradient F θStar = 0`. -/
theorem gradient_eq_zero_of_isMin [CompleteSpace E] {L : ℝ} {F : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F))
    {θStar : E} (hmin : IsMinOn F Set.univ θStar) : gradient F θStar = 0 :=
  hsmooth.grad_eq_zero_of_isMin hmin

end Minimizer

/-! ### 3. Integral Taylor Formula and Hessian `[μ, L]` Bounds -/

section AveragedHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Path-averaged Hessian operator between `x` and `y`:
`∫ t in (0 : ℝ)..1, TauCeti.hessianOperator F (x + t • (y - x))`. -/
def averagedHessian [CompleteSpace E] (F : E → ℝ) (x y : E) : E →L[ℝ] E :=
  ∫ t in (0 : ℝ)..1, TauCeti.hessianOperator F (x + t • (y - x))

/-- Definitional formula for `averagedHessian`. -/
theorem averagedHessian_def [CompleteSpace E] (F : E → ℝ) (x y : E) :
    averagedHessian F x y =
      ∫ t in (0 : ℝ)..1, TauCeti.hessianOperator F (x + t • (y - x)) := by rfl

private lemma continuous_hessianOperator_seg [CompleteSpace E] {F : E → ℝ}
    (hf : ContDiff ℝ 2 F) (x y : E) :
    Continuous fun t : ℝ ↦ TauCeti.hessianOperator F (x + t • (y - x)) :=
  (contDiff_zero.mp (hf.contDiff_hessianOperator (m := 0) (by norm_num))).comp
    (continuous_const.add (continuous_id.smul continuous_const))

/-- Integral Taylor identity (`eq:taylor`, `Appendix-Sections/Theory.tex:6`):
`gradient F y - gradient F x = averagedHessian F x y (y - x)` for any `C²` function `F`. -/
theorem gradient_sub_eq_averagedHessian [CompleteSpace E] {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (x y : E) : gradient F y - gradient F x = averagedHessian F x y (y - x) := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ gradient F (γ s)) (TauCeti.hessianOperator F (γ t) (y - x)) t := fun t _ ↦
    (hf.contDiffAt (x := γ t)).hasDerivAt_gradient_comp <| by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have hcont := continuous_hessianOperator_seg hf x y
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((hcont.clm_apply (continuous_const (y := y - x))).intervalIntegrable (μ := volume) 0 1)
  rw [averagedHessian_def, ContinuousLinearMap.intervalIntegral_apply
    (hcont.intervalIntegrable (μ := volume) 0 1) (y - x), hftc]
  simp [γ]

/-- Symmetry of `TauCeti.hessianOperator F x` for `C²` functions. -/
theorem isSymmetric_hessianOperator_of_contDiff [CompleteSpace E] {F : E → ℝ}
    (hf : ContDiff ℝ 2 F) (x : E) :
    (TauCeti.hessianOperator F x : E →ₗ[ℝ] E).IsSymmetric :=
  PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt
    (Eventually.of_forall fun y ↦ hf.differentiable (by norm_num) y)
    (hf.contDiffAt (x := x)).hasFDerivAt_gradient.differentiableAt

/-- Strong convexity lower bound on the Hessian quadratic form:
`μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator F x v, v⟫_ℝ`. -/
theorem hessianOperator_inner_ge [CompleteSpace E] {μ : ℝ} {F : E → ℝ}
    (hf : ContDiff ℝ 2 F) (hconv : StrongConvexOn Set.univ μ F) (x v : E) :
    μ * ‖v‖ ^ 2 ≤ ⟪TauCeti.hessianOperator F x v, v⟫_ℝ := by
  let γ : ℝ → E := fun t ↦ x + t • v
  have hderiv : HasDerivAt (fun t ↦ gradient F (γ t)) (TauCeti.hessianOperator F x v) 0 := by
    simpa [γ] using (hf.contDiffAt (x := γ 0)).hasDerivAt_gradient_comp
      (by simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x)
  have hinner : Tendsto (fun t ↦ ⟪v, slope (fun s ↦ gradient F (γ s)) 0 t⟫_ℝ) (𝓝[>] 0)
      (𝓝 ⟪v, TauCeti.hessianOperator F x v⟫_ℝ) :=
    (innerSL ℝ v).continuous.continuousAt.tendsto.comp
      ((hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx))
  have hbound : ∀ t ∈ Set.Ioi (0 : ℝ),
      μ * ‖v‖ ^ 2 ≤ ⟪v, slope (fun s ↦ gradient F (γ s)) 0 t⟫_ℝ := fun t ht0 ↦ by
    have hdiff : ∀ z : E, HasFDerivAt F (innerSL ℝ (gradient F z)) z := fun z ↦
      hasGradientAt_iff_hasFDerivAt.1 (hf.differentiable (by norm_num) z).hasGradientAt
    have h1 := hconv.add_inner_add_half_le_of_hasFDerivAt (hdiff x) (x + t • v)
    have h2 := hconv.add_inner_add_half_le_of_hasFDerivAt (hdiff (x + t • v)) x
    rw [add_sub_cancel_left] at h1
    rw [show x - (x + t • v) = -(t • v) by abel, inner_neg_right, norm_neg] at h2
    have hmono : μ * ‖t • v‖ ^ 2 ≤ ⟪gradient F (x + t • v) - gradient F x, t • v⟫_ℝ := by
      rw [inner_sub_left]; linarith
    rw [norm_smul, Real.norm_of_nonneg ht0.le, mul_pow, real_inner_smul_right] at hmono
    rw [show slope (fun s ↦ gradient F (γ s)) 0 t = t⁻¹ • (gradient F (x + t • v) - gradient F x)
      by simp [slope, vsub_eq_sub, γ], real_inner_smul_right, real_inner_comm, mul_comm t⁻¹,
      ← div_eq_mul_inv, le_div_iff₀ ht0]
    nlinarith [mul_le_mul_of_nonneg_right
      (show μ * ‖v‖ ^ 2 * t ^ 2 ≤ t * ⟪gradient F (x + t • v) - gradient F x, v⟫_ℝ by nlinarith)
      (inv_nonneg.2 ht0.le), mul_inv_cancel₀ (ne_of_gt ht0)]
  rw [real_inner_comm]
  exact ge_of_tendsto hinner (mem_of_superset self_mem_nhdsWithin hbound)

/-- `L`-smoothness upper bound on the Hessian quadratic form:
`⟪TauCeti.hessianOperator F x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2`. -/
theorem hessianOperator_inner_le [CompleteSpace E] {L : ℝ} {F : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) (x v : E) :
    ⟪TauCeti.hessianOperator F x v, v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
  have hop : ‖TauCeti.hessianOperator F x‖ ≤ L :=
    PaperLib.Optimization.HasLipschitzGrad.norm_hessianOperator_le hsmooth x
  calc ⟪TauCeti.hessianOperator F x v, v⟫_ℝ ≤ ‖TauCeti.hessianOperator F x v‖ * ‖v‖ :=
        real_inner_le_norm _ _
    _ ≤ (‖TauCeti.hessianOperator F x‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ L * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖, norm_nonneg v]

private lemma averagedHessian_inner_left_eq [CompleteSpace E] {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (x y u v : E) :
    ⟪averagedHessian F x y u, v⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪TauCeti.hessianOperator F (x + t • (y - x)) u, v⟫_ℝ := by
  have hcont := continuous_hessianOperator_seg hf x y
  have hint := hcont.intervalIntegrable (μ := volume) 0 1
  have hint_u := (hcont.clm_apply (continuous_const (y := u))).intervalIntegrable (μ := volume) 0 1
  rw [real_inner_comm, averagedHessian_def, ContinuousLinearMap.intervalIntegral_apply hint u]
  change (innerSL ℝ v) (∫ t in (0 : ℝ)..1, TauCeti.hessianOperator F (x + t • (y - x)) u) = _
  rw [← (innerSL ℝ v).intervalIntegral_comp_comm hint_u]
  exact intervalIntegral.integral_congr fun t _ ↦ real_inner_comm _ _

/-- Symmetry of the path-averaged Hessian operator `averagedHessian F x y`. -/
theorem isSymmetric_averagedHessian [CompleteSpace E] {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (x y : E) : (averagedHessian F x y : E →ₗ[ℝ] E).IsSymmetric := fun u v ↦ by
  change ⟪averagedHessian F x y u, v⟫_ℝ = ⟪u, averagedHessian F x y v⟫_ℝ
  rw [averagedHessian_inner_left_eq hf x y u v, real_inner_comm,
    averagedHessian_inner_left_eq hf x y v u]
  exact intervalIntegral.integral_congr fun t _ ↦
    (isSymmetric_hessianOperator_of_contDiff hf (x + t • (y - x)) u v).trans (real_inner_comm _ _)

private lemma intervalIntegrable_hessianOperator_inner_seg [CompleteSpace E] {F : E → ℝ}
    (hf : ContDiff ℝ 2 F) (x y v : E) :
    IntervalIntegrable (fun t : ℝ ↦ ⟪TauCeti.hessianOperator F (x + t • (y - x)) v, v⟫_ℝ)
      volume 0 1 :=
  (((continuous_hessianOperator_seg hf x y).clm_apply (continuous_const (y := v))).inner
    (continuous_const (y := v))).intervalIntegrable (μ := volume) 0 1

/-- Strong convexity lower bound on `averagedHessian F x y`. -/
theorem averagedHessian_inner_ge [CompleteSpace E] {μ : ℝ} {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (hconv : StrongConvexOn Set.univ μ F) (x y v : E) :
    μ * ‖v‖ ^ 2 ≤ ⟪averagedHessian F x y v, v⟫_ℝ := by
  rw [averagedHessian_inner_left_eq hf x y v v]
  calc μ * ‖v‖ ^ 2 = ∫ _t in (0 : ℝ)..1, μ * ‖v‖ ^ 2 := by simp
    _ ≤ ∫ t in (0 : ℝ)..1, ⟪TauCeti.hessianOperator F (x + t • (y - x)) v, v⟫_ℝ :=
      intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
        (intervalIntegrable_hessianOperator_inner_seg hf x y v)
        fun t _ ↦ hessianOperator_inner_ge hf hconv (x + t • (y - x)) v

/-- `L`-smoothness upper bound on `averagedHessian F x y`. -/
theorem averagedHessian_inner_le [CompleteSpace E] {L : ℝ} {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) (x y v : E) :
    ⟪averagedHessian F x y v, v⟫_ℝ ≤ L * ‖v‖ ^ 2 := by
  rw [averagedHessian_inner_left_eq hf x y v v]
  calc ∫ t in (0 : ℝ)..1, ⟪TauCeti.hessianOperator F (x + t • (y - x)) v, v⟫_ℝ
      ≤ ∫ _t in (0 : ℝ)..1, L * ‖v‖ ^ 2 :=
      intervalIntegral.integral_mono_on zero_le_one
        (intervalIntegrable_hessianOperator_inner_seg hf x y v) intervalIntegrable_const
        fun t _ ↦ hessianOperator_inner_le hsmooth (x + t • (y - x)) v
    _ = L * ‖v‖ ^ 2 := by simp

/-- Spectral contraction bound: any symmetric endomorphism `H` on a finite-dimensional real inner
product space with quadratic form in `[μ, L]` satisfies `‖v - α • H v‖ ≤ qRate 1 α μ L * ‖v‖`. -/
theorem norm_sub_smul_le_qRate_one [FiniteDimensional ℝ E] {μ L : ℝ} (H : E →L[ℝ] E)
    (hHsymm : (H : E →ₗ[ℝ] E).IsSymmetric) (hHlow : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ)
    (hHupp : ∀ v : E, ⟪H v, v⟫_ℝ ≤ L * ‖v‖ ^ 2) (α : ℝ) (v : E) :
    ‖v - α • H v‖ ≤ qRate 1 α μ L * ‖v‖ := by
  let n := Module.finrank ℝ E
  let b := hHsymm.eigenvectorBasis (n := n) rfl
  let lam := hHsymm.eigenvalues (n := n) rfl
  let q := qRate 1 α μ L
  have hlam : ∀ i : Fin n, lam i ∈ Set.Icc μ L := fun i ↦ by
    have happ : H (b i) = lam i • b i := hHsymm.apply_eigenvectorBasis rfl i
    have hlow_i := hHlow (b i)
    have hupp_i := hHupp (b i)
    simp only [happ, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one] at hlow_i hupp_i
    exact ⟨hlow_i, hupp_i⟩
  have heig : ∀ i : Fin n, |1 - α * lam i| ≤ q := fun i ↦ by
    simpa [spectralNorm_lambdaMatrix_one_eq, q] using
      spectralNorm_lambdaMatrix_le_qRate (K := 1) (α := α) (μ := μ) (L := L)
        (w := fun _ ↦ 0) (η := fun _ ↦ lam i) (fun _ ↦ ⟨le_rfl, zero_le_one⟩) fun _ ↦ hlam i
  have hrepr : ∀ i : Fin n, b.repr (v - α • H v) i = (1 - α * lam i) * b.repr v i := fun i ↦ by
    have heigv : b.repr (H v) i = lam i * b.repr v i :=
      hHsymm.eigenvectorBasis_apply_self_apply rfl v i
    simp only [map_sub, map_smul, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, heigv]; ring
  have hsq : ‖v - α • H v‖ ^ 2 ≤ (q * ‖v‖) ^ 2 := by
    calc ‖v - α • H v‖ ^ 2 = ‖b.repr (v - α • H v)‖ ^ 2 := by rw [b.repr.norm_map]
      _ = ∑ i : Fin n, ‖b.repr (v - α • H v) i‖ ^ 2 := EuclideanSpace.norm_sq_eq _
      _ = ∑ i : Fin n, |1 - α * lam i| ^ 2 * ‖b.repr v i‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hrepr i, norm_mul, Real.norm_eq_abs, mul_pow]
      _ ≤ ∑ i : Fin n, q ^ 2 * ‖b.repr v i‖ ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ by gcongr; exact heig i
      _ = q ^ 2 * ∑ i : Fin n, ‖b.repr v i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
      _ = (q * ‖v‖) ^ 2 := by rw [← EuclideanSpace.norm_sq_eq, b.repr.norm_map]; ring
  nlinarith [norm_nonneg (v - α • H v), mul_nonneg (qRate_nonneg 1 α μ L) (norm_nonneg v)]

end AveragedHessian

/-! ### 4. Suboptimality Error Recursion -/

section SuboptimalityRecursion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact one-step suboptimality error recursion (`Appendix-Sections/Theory.tex:24`) for `SGD_C`. -/
theorem sgdc_suboptimality_step_eq {F : E → ℝ} (hf : ContDiff ℝ 2 F) {θStar : E}
    (hgrad : gradient F θStar = 0) {K : ℕ} (α : ℝ) (w : Fin K → ℝ) (θ g : ℕ → E) (t : ℕ)
    (hstep : θ (t + 1) = θ t - α • ∑ k : Fin K, w k • g (t - k.1)) :
    θ (t + 1) - θStar = (θ t - θStar) - α • ∑ k : Fin K, w k •
      (averagedHessian F θStar (θ (t - k.1)) (θ (t - k.1) - θStar) +
        (g (t - k.1) - gradient F (θ (t - k.1)))) := by
  have hsum : (∑ k : Fin K, w k • g (t - k.1)) = ∑ k : Fin K, w k •
      (averagedHessian F θStar (θ (t - k.1)) (θ (t - k.1) - θStar) +
        (g (t - k.1) - gradient F (θ (t - k.1)))) := Finset.sum_congr rfl fun k _ ↦ by
    have htay := gradient_sub_eq_averagedHessian hf θStar (θ (t - k.1))
    rw [hgrad, sub_zero] at htay; rw [← htay, add_sub_cancel]
  rw [hstep, hsum]; abel

end SuboptimalityRecursion

/-! ### 5. Sound `K = 1` Expectation SGD Convergence Theorem -/

section ConvergenceK1

private lemma integrable_of_norm_sq_integrable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] [NormedAddCommGroup E] {f : Ω → E}
    (hf_meas : AEStronglyMeasurable f P) (hf_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) P) :
    Integrable f P := by
  refine ((integrable_const (1 : ℝ)).add hf_sq).mono' hf_meas
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  change ‖f ω‖ ≤ 1 + ‖f ω‖ ^ 2
  nlinarith [sq_nonneg (‖f ω‖ - 1 / 2)]

/-- Orthogonality of the deterministic gradient step remainder `θ - θStar - α • ∇F θ` and the
noise vector `ζ` whenever `θ` and `ζ` are independent and `ζ` has zero mean. -/
theorem integral_inner_sub_smul_gradient_eq_zero_of_indepFun {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] {L : ℝ} {F : E → ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F)) {θStar : E}
    (hgrad : gradient F θStar = 0) (α : ℝ) {θ ζ : Ω → E}
    (hθ_meas : AEStronglyMeasurable θ P) (hζ_meas : AEStronglyMeasurable ζ P)
    (hθ_sq : Integrable (fun ω ↦ ‖θ ω - θStar‖ ^ 2) P)
    (hζ_sq : Integrable (fun ω ↦ ‖ζ ω‖ ^ 2) P)
    (hindep : IndepFun θ ζ P) (hmean : ∫ ω, ζ ω ∂P = 0) :
    ∫ ω, ⟪θ ω - θStar - α • gradient F (θ ω), ζ ω⟫_ℝ ∂P = 0 := by
  let φ : E → E := fun x ↦ x - θStar - α • gradient F x
  have hφ_cont : Continuous φ :=
    (continuous_id.sub continuous_const).sub (continuous_const.smul hsmooth.continuous_grad)
  have hu_meas : AEStronglyMeasurable (fun ω ↦ φ (θ ω)) P :=
    hφ_cont.comp_aestronglyMeasurable hθ_meas
  have hlip : ∀ ω : Ω, ‖φ (θ ω)‖ ≤ (1 + |α| * L) * ‖θ ω - θStar‖ := fun ω ↦ by
    have hgr : ‖gradient F (θ ω)‖ ≤ L * ‖θ ω - θStar‖ := by
      simpa [hgrad] using hsmooth.lipschitz (θ ω) θStar
    have htri := norm_sub_le (θ ω - θStar) (α • gradient F (θ ω))
    rw [norm_smul, Real.norm_eq_abs] at htri; nlinarith [abs_nonneg α]
  have hu_sq_int : Integrable (fun ω ↦ ‖φ (θ ω)‖ ^ 2) P :=
    (hθ_sq.const_mul ((1 + |α| * L) ^ 2)).mono' (hu_meas.norm.pow 2) <|
      Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hlip ω) 2
  have hindep' : IndepFun (fun ω ↦ φ (θ ω)) ζ P := hindep.comp hφ_cont.measurable measurable_id
  have hbilin : ∫ ω, ⟪φ (θ ω), ζ ω⟫_ℝ ∂P = ⟪∫ ω, φ (θ ω) ∂P, ∫ ω, ζ ω ∂P⟫_ℝ :=
    hindep'.integral_bilin (integrable_of_norm_sq_integrable hu_meas hu_sq_int)
      (integrable_of_norm_sq_integrable hζ_meas hζ_sq) (innerSL ℝ)
  simpa [φ, hmean] using hbilin

/-- Sound `K = 1` expectation SGD convergence theorem (`Sections/Theory.tex:44,49`), repaired by
taking expectations `𝔼[‖θ_{t+1} - θ*‖²]` in place of pointwise deterministic norms. -/
theorem expected_sq_norm_sub_le_of_k_eq_one {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F))
    {θStar : E} (hmin : IsMinOn F Set.univ θStar) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2 / L)
    (θ g ζ : ℕ → Ω → E) (hθ_step : ∀ k ω, θ (k + 1) ω = θ k ω - α • g k ω)
    (hg_eq : ∀ k ω, g k ω = gradient F (θ k ω) + ζ k ω) (σ : ℝ)
    (hθ_meas : ∀ k, AEStronglyMeasurable (θ k) P) (hζ_meas : ∀ k, AEStronglyMeasurable (ζ k) P)
    (hθ_int : ∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P)
    (hζ_int : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (h_orth : ∀ k, ∫ ω, ⟪θ k ω - θStar - α • gradient F (θ k ω), ζ k ω⟫_ℝ ∂P = 0)
    (h_var : ∀ k, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∀ t : ℕ, ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
      qRate 1 α μ L ^ (2 * t) * ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P +
        (α ^ 2 / (1 - qRate 1 α μ L ^ 2)) * σ ^ 2 := by
  let q := qRate 1 α μ L
  have h1q_pos : 0 < 1 - q ^ 2 := by
    have := qRate_nonneg 1 α μ L; have := qRate_one_lt_one_of_pos_lt hμ hμL hα_pos hα_lt; nlinarith
  have hgrad : gradient F θStar = 0 := gradient_eq_zero_of_isMin hsmooth hmin
  have hstep_exp : ∀ k : ℕ, ∫ ω, ‖θ (k + 1) ω - θStar‖ ^ 2 ∂P ≤
      q ^ 2 * ∫ ω, ‖θ k ω - θStar‖ ^ 2 ∂P + α ^ 2 * σ ^ 2 := fun k ↦ by
    let u : Ω → E := fun ω ↦ θ k ω - θStar - α • gradient F (θ k ω)
    have hu_meas : AEStronglyMeasurable u P := ((hθ_meas k).sub aestronglyMeasurable_const).sub
      ((hsmooth.continuous_grad.comp_aestronglyMeasurable (hθ_meas k)).const_smul α)
    have hu_sq_bound : ∀ ω : Ω, ‖u ω‖ ^ 2 ≤ q ^ 2 * ‖θ k ω - θStar‖ ^ 2 := fun ω ↦ by
      have htay := gradient_sub_eq_averagedHessian hf θStar (θ k ω)
      rw [hgrad, sub_zero] at htay
      have hu_bd : ‖u ω‖ ≤ q * ‖θ k ω - θStar‖ := by
        rw [show u ω = (θ k ω - θStar) - α • averagedHessian F θStar (θ k ω) (θ k ω - θStar) by
          dsimp [u]; rw [← htay]]
        exact norm_sub_smul_le_qRate_one (averagedHessian F θStar (θ k ω))
          (isSymmetric_averagedHessian hf θStar (θ k ω))
          (fun v ↦ averagedHessian_inner_ge hf hconv θStar (θ k ω) v)
          (fun v ↦ averagedHessian_inner_le hf hsmooth θStar (θ k ω) v) α (θ k ω - θStar)
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hu_bd 2
    have hu_sq_int : Integrable (fun ω ↦ ‖u ω‖ ^ 2) P :=
      ((hθ_int k).const_mul (q ^ 2)).mono' (hu_meas.norm.pow 2) <|
        Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hu_sq_bound ω
    have hinn_int : Integrable (fun ω ↦ ⟪u ω, ζ k ω⟫_ℝ) P :=
      ((hu_sq_int.add (hζ_int k)).const_mul (1 / 2 : ℝ)).mono' (hu_meas.inner (hζ_meas k)) <|
        Filter.Eventually.of_forall fun ω ↦ by
          have hsq : ‖u ω‖ * ‖ζ k ω‖ ≤ (1 / 2 : ℝ) * (‖u ω‖ ^ 2 + ‖ζ k ω‖ ^ 2) := by
            nlinarith [sq_nonneg (‖u ω‖ - ‖ζ k ω‖)]
          rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm (u ω) (ζ k ω)).trans hsq
    have hnorm_eq : ∀ ω : Ω, ‖θ (k + 1) ω - θStar‖ ^ 2 =
        ‖u ω‖ ^ 2 - 2 * α * ⟪u ω, ζ k ω⟫_ℝ + α ^ 2 * ‖ζ k ω‖ ^ 2 := fun ω ↦ by
      rw [show θ (k + 1) ω - θStar = u ω - α • ζ k ω by
          rw [hθ_step k ω, hg_eq k ω]; dsimp [u]; rw [smul_add]; abel,
        norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    have hsplit : ∫ ω, ‖θ (k + 1) ω - θStar‖ ^ 2 ∂P = ∫ ω, ‖u ω‖ ^ 2 ∂P -
        (2 * α) * ∫ ω, ⟪u ω, ζ k ω⟫_ℝ ∂P + α ^ 2 * ∫ ω, ‖ζ k ω‖ ^ 2 ∂P := by
      simp_rw [hnorm_eq]
      have hadd := integral_add (hu_sq_int.sub (hinn_int.const_mul (2 * α)))
        ((hζ_int k).const_mul (α ^ 2))
      have hsub := integral_sub hu_sq_int (hinn_int.const_mul (2 * α))
      simp only [Pi.sub_apply, integral_const_mul] at hadd hsub; rw [hadd, hsub]
    rw [hsplit, h_orth k, mul_zero, sub_zero]
    have h1 : ∫ ω, ‖u ω‖ ^ 2 ∂P ≤ q ^ 2 * ∫ ω, ‖θ k ω - θStar‖ ^ 2 ∂P := by
      rw [← integral_const_mul]; exact integral_mono hu_sq_int ((hθ_int k).const_mul _) hu_sq_bound
    linarith [mul_le_mul_of_nonneg_left (h_var k) (sq_nonneg α)]
  intro t
  induction t with
  | zero => simpa [q] using mul_nonneg (div_nonneg (sq_nonneg α) h1q_pos.le) (sq_nonneg σ)
  | succ t ih =>
    have hpow : q ^ 2 * q ^ (2 * t) = q ^ (2 * (t + 1)) := by rw [← pow_add]; congr 1; ring
    have hgeom : q ^ 2 * (α ^ 2 / (1 - q ^ 2)) + α ^ 2 = α ^ 2 / (1 - q ^ 2) := by
      field_simp [h1q_pos.ne']; ring
    calc ∫ ω, ‖θ (t + 1 + 1) ω - θStar‖ ^ 2 ∂P ≤
          q ^ 2 * ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P + α ^ 2 * σ ^ 2 := hstep_exp (t + 1)
      _ ≤ (q ^ 2 * q ^ (2 * t)) * ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P + (q ^ 2 * (α ^ 2 / (1 - q ^ 2)) +
            α ^ 2) * σ ^ 2 := by linarith [mul_le_mul_of_nonneg_left ih (sq_nonneg q)]
      _ = qRate 1 α μ L ^ (2 * (t + 1)) * ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P +
            (α ^ 2 / (1 - qRate 1 α μ L ^ 2)) * σ ^ 2 := by rw [hpow, hgeom]

/-- Specialization of `expected_sq_norm_sub_le_of_k_eq_one` deriving noise orthogonality from
step-wise independence `IndepFun (θ k) (ζ k) P` and zero mean `∫ ω, ζ k ω ∂P = 0`. -/
theorem expected_sq_norm_sub_le_of_k_eq_one_of_indep {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) {F : E → ℝ} (hf : ContDiff ℝ 2 F)
    (hconv : StrongConvexOn Set.univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L F (gradient F))
    {θStar : E} (hmin : IsMinOn F Set.univ θStar) {α : ℝ} (hα_pos : 0 < α) (hα_lt : α < 2 / L)
    (θ g ζ : ℕ → Ω → E) (hθ_step : ∀ k ω, θ (k + 1) ω = θ k ω - α • g k ω)
    (hg_eq : ∀ k ω, g k ω = gradient F (θ k ω) + ζ k ω) (σ : ℝ)
    (hθ_meas : ∀ k, AEStronglyMeasurable (θ k) P) (hζ_meas : ∀ k, AEStronglyMeasurable (ζ k) P)
    (hθ_int : ∀ k, Integrable (fun ω ↦ ‖θ k ω - θStar‖ ^ 2) P)
    (hζ_int : ∀ k, Integrable (fun ω ↦ ‖ζ k ω‖ ^ 2) P)
    (h_indep : ∀ k, IndepFun (θ k) (ζ k) P) (h_mean : ∀ k, ∫ ω, ζ k ω ∂P = 0)
    (h_var : ∀ k, ∫ ω, ‖ζ k ω‖ ^ 2 ∂P ≤ σ ^ 2) :
    ∀ t : ℕ, ∫ ω, ‖θ (t + 1) ω - θStar‖ ^ 2 ∂P ≤
      qRate 1 α μ L ^ (2 * t) * ∫ ω, ‖θ 1 ω - θStar‖ ^ 2 ∂P +
        (α ^ 2 / (1 - qRate 1 α μ L ^ 2)) * σ ^ 2 :=
  expected_sq_norm_sub_le_of_k_eq_one hμ hμL hf hconv hsmooth hmin hα_pos hα_lt θ g ζ hθ_step
    hg_eq σ hθ_meas hζ_meas hθ_int hζ_int (fun k ↦
      integral_inner_sub_smul_gradient_eq_zero_of_indepFun hsmooth
        (gradient_eq_zero_of_isMin hsmooth hmin) α (hθ_meas k) (hζ_meas k) (hθ_int k) (hζ_int k)
        (h_indep k) (h_mean k)) h_var

end ConvergenceK1

end Papers.arxiv_2106_10708

end
