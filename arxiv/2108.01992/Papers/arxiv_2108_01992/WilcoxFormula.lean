module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajime Tanaka, Mohamed Sabri, Renato
   Portugal, "Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk",
   arXiv:2108.01992, https://arxiv.org/abs/2108.01992, DOI:
   https://doi.org/10.1007/s11128-022-03417-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Normed.Algebra.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Wilcox's Formula and Unitary Hamiltonian Perturbation Bounds

This module formalizes Section 3.1 (lines 332–362) of Hajime Tanaka, Mohamed Sabri, and
Renato Portugal, *Spatial Search on Johnson Graphs by Continuous-Time Quantum Walk*
(`arXiv:2108.01992v1`), under standard Lean axioms.

Working in `namespace Papers.arxiv_2108_01992` under the Euclidean operator norm
(`Matrix.Norms.L2Operator`), we prove entrywise matrix calculus bridges, Wilcox's
parameter-differentiation formula over `ℂ` and `ℝ`, the linear inhomogeneous ODE characterization
and uniqueness of the Wilcox convolution integral, real-orthogonal diagonalization and unitarity of
quantum-walk propagators, and the mean-value perturbation bounds for matrix entries and Euclidean
state vectors.

## Main declarations

- `Papers.arxiv_2108_01992.hasDerivAt_matrix_iff`,
  `Papers.arxiv_2108_01992.hasDerivAt_real_matrix_iff`,
  `Papers.arxiv_2108_01992.contDiffAt_matrix_iff`,
  `Papers.arxiv_2108_01992.contDiff_matrix_iff`: entrywise characterizations of
  differentiability and smoothness for matrix curves.
- `Papers.arxiv_2108_01992.hasDerivAt_exp_smul_of_hasDerivAt`,
  `Papers.arxiv_2108_01992.hasDerivAt_exp_real_smul_of_hasDerivAt`,
  `Papers.arxiv_2108_01992.deriv_exp_smul_eq_intervalIntegral`,
  `Papers.arxiv_2108_01992.deriv_exp_real_smul_eq_intervalIntegral`,
  `Papers.arxiv_2108_01992.hasDerivAt_exp_smul_of_contDiffAt`,
  `Papers.arxiv_2108_01992.hasDerivAt_exp_smul_of_contDiff`,
  `Papers.arxiv_2108_01992.deriv_exp_smul_of_contDiff`,
  `Papers.arxiv_2108_01992.hasDerivAt_exp_real_smul_of_contDiff`: Wilcox's formula over `ℂ` and
  `ℝ`.
- `Papers.arxiv_2108_01992.wilcoxIntegral`, `Papers.arxiv_2108_01992.wilcoxIntegral_def`,
  `Papers.arxiv_2108_01992.wilcoxIntegral_zero`,
  `Papers.arxiv_2108_01992.wilcoxIntegral_zero_middle`,
  `Papers.arxiv_2108_01992.hasDerivAt_wilcoxIntegral`,
  `Papers.arxiv_2108_01992.eq_of_hasDerivAt_mul_add_of_zero`,
  `Papers.arxiv_2108_01992.eq_wilcoxIntegral_of_hasDerivAt`,
  `Papers.arxiv_2108_01992.hasDerivAt_deriv_exp_smul_time`: linear inhomogeneous ODE and
  uniqueness.
- `Papers.arxiv_2108_01992.hasDerivAt_exp_neg_I_smul`,
  `Papers.arxiv_2108_01992.deriv_exp_neg_I_smul`,
  `Papers.arxiv_2108_01992.exp_neg_I_smul_mul_conjTranspose`,
  `Papers.arxiv_2108_01992.conjTranspose_mul_exp_neg_I_smul`,
  `Papers.arxiv_2108_01992.exp_neg_I_smul_mem_unitaryGroup`,
  `Papers.arxiv_2108_01992.norm_exp_neg_I_smul_apply_le_one`,
  `Papers.arxiv_2108_01992.norm_exp_neg_I_smul_apply_le_card`,
  `Papers.arxiv_2108_01992.norm_eq_one_of_mem_spectrum_exp_neg_I_smul`,
  `Papers.arxiv_2108_01992.isHermitian_map_ofReal`,
  `Papers.arxiv_2108_01992.exp_neg_I_smul_map_ofReal_eq_orthogonal_conj`,
  `Papers.arxiv_2108_01992.exp_neg_I_smul_map_ofReal_mem_unitaryGroup`,
  `Papers.arxiv_2108_01992.norm_eq_one_of_mem_spectrum_exp_neg_I_smul_map_ofReal`,
  `Papers.arxiv_2108_01992.norm_toLp_exp_neg_I_smul_mulVec`: Hamiltonian Wilcox formula,
  unitarity, orthogonal diagonalization, entry bounds, and Euclidean isometry.
- `Papers.arxiv_2108_01992.norm_deriv_exp_neg_I_smul_apply_le`,
  `Papers.arxiv_2108_01992.norm_exp_neg_I_smul_sub_apply_le`,
  `Papers.arxiv_2108_01992.norm_toLp_mulVec_le_of_norm_apply_le`,
  `Papers.arxiv_2108_01992.norm_toLp_exp_neg_I_smul_sub_mulVec_le`,
  `Papers.arxiv_2108_01992.deriv_exp_neg_I_smul_diagonal_two_zero_zero`,
  `Papers.arxiv_2108_01992.norm_exp_neg_I_smul_diagonal_two_sub_apply_le`: derivative and
  mean-value perturbation bounds with concrete `Fin 2` witnesses.

## Source correspondence

- `main.tex`, Section 3.1:
  - Wilcox's formula (``, lines 334–338):
    `Papers.arxiv_2108_01992.hasDerivAt_exp_smul_of_hasDerivAt`,
    `Papers.arxiv_2108_01992.hasDerivAt_exp_real_smul_of_hasDerivAt`,
    `Papers.arxiv_2108_01992.deriv_exp_smul_eq_intervalIntegral`,
    `Papers.arxiv_2108_01992.deriv_exp_real_smul_eq_intervalIntegral`,
    `Papers.arxiv_2108_01992.hasDerivAt_exp_smul_of_contDiffAt`,
    `Papers.arxiv_2108_01992.hasDerivAt_exp_smul_of_contDiff`,
    `Papers.arxiv_2108_01992.deriv_exp_smul_of_contDiff`,
    `Papers.arxiv_2108_01992.hasDerivAt_exp_real_smul_of_contDiff`.
  - Linear inhomogeneous ODE (lines 339–343): `Papers.arxiv_2108_01992.wilcoxIntegral`,
    `Papers.arxiv_2108_01992.hasDerivAt_wilcoxIntegral`,
    `Papers.arxiv_2108_01992.eq_of_hasDerivAt_mul_add_of_zero`,
    `Papers.arxiv_2108_01992.eq_wilcoxIntegral_of_hasDerivAt`,
    `Papers.arxiv_2108_01992.hasDerivAt_deriv_exp_smul_time`.
  - Hamiltonian specialization `M = -i H` (lines 344–347):
    `Papers.arxiv_2108_01992.hasDerivAt_exp_neg_I_smul`,
    `Papers.arxiv_2108_01992.deriv_exp_neg_I_smul`.
  - Orthogonal diagonalization, unit-modulus spectrum, and entry bounds (lines 357–358):
    `Papers.arxiv_2108_01992.exp_neg_I_smul_map_ofReal_eq_orthogonal_conj`,
    `Papers.arxiv_2108_01992.norm_eq_one_of_mem_spectrum_exp_neg_I_smul`,
    `Papers.arxiv_2108_01992.norm_exp_neg_I_smul_apply_le_one`,
    `Papers.arxiv_2108_01992.norm_exp_neg_I_smul_apply_le_card`,
    `Papers.arxiv_2108_01992.norm_toLp_exp_neg_I_smul_mulVec`.
  - Derivative and mean-value perturbation bounds (lines 359–362):
    `Papers.arxiv_2108_01992.norm_deriv_exp_neg_I_smul_apply_le`,
    `Papers.arxiv_2108_01992.norm_exp_neg_I_smul_sub_apply_le`,
    `Papers.arxiv_2108_01992.norm_toLp_exp_neg_I_smul_sub_mulVec_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory NormedSpace Matrix
open scoped ContDiff Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2108_01992

/-! ### Entrywise Matrix Calculus Bridges -/

section EntrywiseDeriv

private def singleCLM {ι : Type*} [DecidableEq ι] (𝕜 : Type*) [RCLike 𝕜]
    (i j : ι) : 𝕜 →L[ℝ] Matrix ι ι 𝕜 :=
  ((ContinuousLinearMap.id 𝕜 𝕜).smulRight (Matrix.single i j (1 : 𝕜))).restrictScalars ℝ

private lemma sum_singleCLM {ι : Type*} [Fintype ι] [DecidableEq ι] (𝕜 : Type*) [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) :
    (∑ i : ι, ∑ j : ι, singleCLM 𝕜 i j (A i j)) = A := by
  ext a b; simp [singleCLM, Matrix.sum_apply, Matrix.single_apply, ite_and]

/-- A complex square-matrix curve on a finite index set has derivative `M'` at `η` if and only if
each `(i, j)` entry curve has derivative `M' i j` at `η`. -/
theorem hasDerivAt_matrix_iff {ι : Type*} [Finite ι] {M : ℝ → Matrix ι ι ℂ}
    {M' : Matrix ι ι ℂ} {η : ℝ} :
    HasDerivAt M M' η ↔ ∀ i j : ι, HasDerivAt (fun x ↦ M x i j) (M' i j) η := by
  have := Fintype.ofFinite ι; classical
  refine ⟨fun h i j ↦ ?_, ?_⟩
  · simpa only [Function.comp_def, entryLinearMap_apply] using!
      (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt η h
  · intro h
    have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i : ι, ∑ j : ι, singleCLM ℂ i j (M x i j))
        (∑ i : ι, ∑ j : ι, singleCLM ℂ i j (M' i j)) η :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (singleCLM ℂ i j).hasFDerivAt.comp_hasDerivAt η (h i j)
    simpa only [sum_singleCLM] using! hsum

/-- A real square-matrix curve on a finite index set has derivative `M'` at `η` if and only if
each `(i, j)` entry curve has derivative `M' i j` at `η`. -/
theorem hasDerivAt_real_matrix_iff {ι : Type*} [Finite ι] {M : ℝ → Matrix ι ι ℝ}
    {M' : Matrix ι ι ℝ} {η : ℝ} :
    HasDerivAt M M' η ↔ ∀ i j : ι, HasDerivAt (fun x ↦ M x i j) (M' i j) η := by
  have := Fintype.ofFinite ι; classical
  refine ⟨fun h i j ↦ ?_, ?_⟩
  · simpa only [Function.comp_def, entryLinearMap_apply] using!
      (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt η h
  · intro h
    have hsum : HasDerivAt (fun x : ℝ ↦ ∑ i : ι, ∑ j : ι, singleCLM ℝ i j (M x i j))
        (∑ i : ι, ∑ j : ι, singleCLM ℝ i j (M' i j)) η :=
      HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
        (singleCLM ℝ i j).hasFDerivAt.comp_hasDerivAt η (h i j)
    simpa only [sum_singleCLM] using! hsum

/-- Local `C^k` regularity at `η` of a complex square-matrix curve is equivalent to local `C^k`
regularity of all its entries. -/
theorem contDiffAt_matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ∞ω}
    {M : ℝ → Matrix ι ι ℂ} {η : ℝ} :
    ContDiffAt ℝ k M η ↔ ∀ i j : ι, ContDiffAt ℝ k (fun x ↦ M x i j) η := by
  refine ⟨fun h i j ↦ (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.contDiffAt.comp η h,
    fun h ↦ ?_⟩
  have hsum : ContDiffAt ℝ k (fun x : ℝ ↦ ∑ i : ι, ∑ j : ι, singleCLM ℂ i j (M x i j)) η :=
    ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      (singleCLM ℂ i j).contDiff.contDiffAt.comp η (h i j)
  simpa only [sum_singleCLM] using! hsum

/-- Global `C^k` regularity of a complex square-matrix curve is equivalent to global `C^k`
regularity of all its entries. -/
theorem contDiff_matrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ∞ω}
    {M : ℝ → Matrix ι ι ℂ} :
    ContDiff ℝ k M ↔ ∀ i j : ι, ContDiff ℝ k (fun x ↦ M x i j) := by
  simp_rw [contDiff_iff_contDiffAt, contDiffAt_matrix_iff]
  exact ⟨fun h i j η ↦ h η i j, fun h η i j ↦ h i j η⟩

end EntrywiseDeriv

/-! ### Wilcox's Formula for the Derivative of a Matrix Exponential -/

section Wilcox

private theorem hasDerivAt_exp_smul_banach {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] {M : ℝ → A} {M' : A} {η : ℝ} (t : ℝ) (hM : HasDerivAt M M' η) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (t • M x))
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • M η) * M' * NormedSpace.exp (s • M η)) η := by
  let : NormedAlgebra ℚ A := TauCeti.normedAlgebraRatOfReal
  refine ((TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (t • M η)).comp_hasDerivAt η
    (hM.const_smul t)).congr_deriv ?_
  rw [TauCeti.expFDeriv_apply_eq_integral (𝕂 := ℝ) (t • M η) (t • M')]
  let g : ℝ → A := fun s ↦ NormedSpace.exp ((t - s) • M η) * M' * NormedSpace.exp (s • M η)
  have hcongr :
      (∫ u in (0 : ℝ)..1,
          NormedSpace.exp ((1 - u) • (t • M η)) * (t • M') *
            NormedSpace.exp (u • (t • M η))) = t • ∫ u in (0 : ℝ)..1, g (u * t) := by
    rw [← intervalIntegral.integral_smul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    have h1 : (1 - u) • (t • M η) = (t - u * t) • M η := by rw [smul_smul, sub_mul, one_mul]
    rw [h1, smul_smul u t (M η), Algebra.mul_smul_comm, Algebra.smul_mul_assoc]
  rw [hcongr, intervalIntegral.smul_integral_comp_mul_right g t, zero_mul, one_mul]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Wilcox's formula** (`HasDerivAt` form over `ℂ`): if `M : ℝ → Matrix ι ι ℂ` has derivative
`M'` at `η`, then `x ↦ exp (t M(x))` has derivative
`∫ s in 0..t, exp ((t - s) M(η)) * M' * exp (s M(η))` at `η`. -/
theorem hasDerivAt_exp_smul_of_hasDerivAt {M : ℝ → Matrix ι ι ℂ} {M' : Matrix ι ι ℂ} {η : ℝ}
    (t : ℝ) (hM : HasDerivAt M M' η) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((t : ℂ) • M x))
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp (((t - s : ℝ) : ℂ) • M η) * M' *
          NormedSpace.exp ((s : ℂ) • M η)) η := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using! hasDerivAt_exp_smul_banach t hM

/-- **Wilcox's formula** (`HasDerivAt` form over `ℝ`): if `M : ℝ → Matrix ι ι ℝ` has derivative
`M'` at `η`, then `x ↦ exp (t • M x)` has derivative
`∫ s in 0..t, exp ((t - s) • M η) * M' * exp (s • M η)` at `η`. -/
theorem hasDerivAt_exp_real_smul_of_hasDerivAt {M : ℝ → Matrix ι ι ℝ} {M' : Matrix ι ι ℝ} {η : ℝ}
    (t : ℝ) (hM : HasDerivAt M M' η) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (t • M x))
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • M η) * M' * NormedSpace.exp (s • M η)) η :=
  hasDerivAt_exp_smul_banach t hM

/-- `deriv` form of Wilcox's formula over `ℂ` at a point where `M` is differentiable. -/
theorem deriv_exp_smul_eq_intervalIntegral {M : ℝ → Matrix ι ι ℂ} {η : ℝ} (t : ℝ)
    (hM : DifferentiableAt ℝ M η) :
    deriv (fun x : ℝ ↦ NormedSpace.exp ((t : ℂ) • M x)) η =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp (((t - s : ℝ) : ℂ) • M η) * deriv M η *
          NormedSpace.exp ((s : ℂ) • M η) :=
  (hasDerivAt_exp_smul_of_hasDerivAt t hM.hasDerivAt).deriv

/-- `deriv` form of Wilcox's formula over `ℝ` at a point where `M` is differentiable. -/
theorem deriv_exp_real_smul_eq_intervalIntegral {M : ℝ → Matrix ι ι ℝ} {η : ℝ} (t : ℝ)
    (hM : DifferentiableAt ℝ M η) :
    deriv (fun x : ℝ ↦ NormedSpace.exp (t • M x)) η =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • M η) * deriv M η * NormedSpace.exp (s • M η) :=
  (hasDerivAt_exp_real_smul_of_hasDerivAt t hM.hasDerivAt).deriv

/-- **Wilcox's formula** for a complex square-matrix function `M` locally of class `C^1` at `η`. -/
theorem hasDerivAt_exp_smul_of_contDiffAt {M : ℝ → Matrix ι ι ℂ} {η : ℝ} (t : ℝ)
    (hM : ContDiffAt ℝ 1 M η) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((t : ℂ) • M x))
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp (((t - s : ℝ) : ℂ) • M η) * deriv M η *
          NormedSpace.exp ((s : ℂ) • M η)) η :=
  hasDerivAt_exp_smul_of_hasDerivAt t (hM.differentiableAt one_ne_zero).hasDerivAt

/-- **Wilcox's formula** for a complex square-matrix function `M` of class `C^1`. -/
theorem hasDerivAt_exp_smul_of_contDiff {M : ℝ → Matrix ι ι ℂ} (hM : ContDiff ℝ 1 M)
    (η t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((t : ℂ) • M x))
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp (((t - s : ℝ) : ℂ) • M η) * deriv M η *
          NormedSpace.exp ((s : ℂ) • M η)) η :=
  hasDerivAt_exp_smul_of_contDiffAt t hM.contDiffAt

/-- `deriv` form of Wilcox's formula for a complex square-matrix function `M` of class `C^1`. -/
theorem deriv_exp_smul_of_contDiff {M : ℝ → Matrix ι ι ℂ} (hM : ContDiff ℝ 1 M) (η t : ℝ) :
    deriv (fun x : ℝ ↦ NormedSpace.exp ((t : ℂ) • M x)) η =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp (((t - s : ℝ) : ℂ) • M η) * deriv M η *
          NormedSpace.exp ((s : ℂ) • M η) :=
  (hasDerivAt_exp_smul_of_contDiff hM η t).deriv

/-- **Wilcox's formula** for a real square-matrix function `M` of class `C^1`. -/
theorem hasDerivAt_exp_real_smul_of_contDiff {M : ℝ → Matrix ι ι ℝ} (hM : ContDiff ℝ 1 M)
    (η t : ℝ) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp (t • M x))
      (∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((t - s) • M η) * deriv M η * NormedSpace.exp (s • M η)) η :=
  hasDerivAt_exp_real_smul_of_hasDerivAt t
    ((hM.differentiable one_ne_zero).differentiableAt).hasDerivAt

end Wilcox

/-! ### Linear Inhomogeneous ODE Characterization of the Wilcox Integral -/

section WilcoxODE

/-- Uniqueness of solutions to the linear inhomogeneous matrix initial-value problem
`dΦ/dt = A * Φ(t) + F(t)` with initial condition `Φ(0) = 0`. -/
theorem eq_of_hasDerivAt_mul_add_of_zero {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ}
    {F Φ₁ Φ₂ : ℝ → Matrix ι ι ℂ} (hΦ₁0 : Φ₁ 0 = 0) (hΦ₂0 : Φ₂ 0 = 0)
    (hΦ₁ : ∀ t : ℝ, HasDerivAt Φ₁ (A * Φ₁ t + F t) t)
    (hΦ₂ : ∀ t : ℝ, HasDerivAt Φ₂ (A * Φ₂ t + F t) t) : Φ₁ = Φ₂ := by
  classical
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let Ψ : ℝ → Matrix ι ι ℂ := fun t ↦ NormedSpace.exp (t • (-A)) * (Φ₁ t - Φ₂ t)
  have hΨ_deriv (t : ℝ) : HasDerivAt Ψ 0 t := by
    have hexp := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) t
    have hdiff : HasDerivAt (fun s : ℝ ↦ Φ₁ s - Φ₂ s) (A * (Φ₁ t - Φ₂ t)) t :=
      ((hΦ₁ t).sub (hΦ₂ t)).congr_deriv (by rw [add_sub_add_right_eq_sub, mul_sub])
    exact (hexp.fun_mul hdiff).congr_deriv (by rw [mul_neg, neg_mul, mul_assoc, neg_add_cancel])
  have hΨ_const (t : ℝ) : Ψ t = Ψ 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hΨ_deriv s).differentiableAt)
      (fun s ↦ (hΨ_deriv s).deriv) t 0
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ, hΦ₁0, hΦ₂0]
  funext t
  have ht0 : NormedSpace.exp (t • (-A)) * (Φ₁ t - Φ₂ t) = 0 := by
    simpa only [Ψ, hΨ0] using hΨ_const t
  have hcancel := congrArg (fun X ↦ NormedSpace.exp (t • A) * X) ht0
  have hmul_one : NormedSpace.exp (t • A) * NormedSpace.exp (t • (-A)) = 1 := by
    rw [smul_neg, ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • A)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  rw [← mul_assoc, hmul_one, one_mul, mul_zero] at hcancel
  exact sub_eq_zero.mp hcancel

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The Wilcox convolution integral `∫ s in 0..t, exp ((t - s) A) * B * exp (s A)` solving the
matrix initial-value problem `Φ'(t) = A * Φ(t) + B * exp (t A)` with `Φ(0) = 0`. -/
def wilcoxIntegral (A B : Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∫ s in (0 : ℝ)..t,
    NormedSpace.exp (((t - s : ℝ) : ℂ) • A) * B * NormedSpace.exp ((s : ℂ) • A)

/-- Defining formula for `Matrix.wilcoxIntegral`. -/
theorem wilcoxIntegral_def (A B : Matrix ι ι ℂ) (t : ℝ) :
    wilcoxIntegral A B t =
      ∫ s in (0 : ℝ)..t,
        NormedSpace.exp (((t - s : ℝ) : ℂ) • A) * B * NormedSpace.exp ((s : ℂ) • A) := by
  rfl

@[simp, grind =]
theorem wilcoxIntegral_zero (A B : Matrix ι ι ℂ) : wilcoxIntegral A B 0 = 0 := by
  simp [wilcoxIntegral]

@[simp, grind =]
theorem wilcoxIntegral_zero_middle (A : Matrix ι ι ℂ) (t : ℝ) : wilcoxIntegral A 0 t = 0 := by
  simp [wilcoxIntegral]

private lemma exp_ofReal_sub_smul (A : Matrix ι ι ℂ) (t s : ℝ) :
    NormedSpace.exp (((t - s : ℝ) : ℂ) • A) =
      NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp (((-s : ℝ) : ℂ) • A) := by
  have hsplit : (((t - s : ℝ) : ℂ) • A) = (t : ℂ) • A + ((-s : ℝ) : ℂ) • A := by
    rw [← add_smul]; congr 1; push_cast; ring
  rw [hsplit]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl A).smul_left _).smul_right _)

private lemma exp_ofReal_mul_exp_neg_ofReal (A : Matrix ι ι ℂ) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp (((-t : ℝ) : ℂ) • A) = 1 := by
  simpa [sub_self] using (exp_ofReal_sub_smul A t t).symm

/-- The Wilcox integral `t ↦ wilcoxIntegral A B t` satisfies the linear inhomogeneous matrix
differential equation `dΦ/dt = A * Φ(t) + B * exp (t A)`. -/
theorem hasDerivAt_wilcoxIntegral (A B : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (wilcoxIntegral A B)
      (A * wilcoxIntegral A B t + B * NormedSpace.exp ((t : ℂ) • A)) t := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  let g : ℝ → Matrix ι ι ℂ := fun s ↦
    NormedSpace.exp (((-s : ℝ) : ℂ) • A) * B * NormedSpace.exp ((s : ℂ) • A)
  have hexp_cont : Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
    (NormedSpace.contDiff_exp ℝ (A := Matrix ι ι ℂ) (k := 1)).continuous
  have hg_cont : Continuous g :=
    ((hexp_cont.comp ((Complex.continuous_ofReal.comp continuous_neg).smul continuous_const)).mul
      continuous_const).mul (hexp_cont.comp (Complex.continuous_ofReal.smul continuous_const))
  have hfactor (τ : ℝ) :
      wilcoxIntegral A B τ = NormedSpace.exp ((τ : ℂ) • A) * ∫ s in (0 : ℝ)..τ, g s := by
    rw [wilcoxIntegral_def]
    have hint : IntervalIntegrable g volume 0 τ := hg_cont.intervalIntegrable 0 τ
    have hpull := (ContinuousLinearMap.mul ℝ (Matrix ι ι ℂ)
      (NormedSpace.exp ((τ : ℂ) • A))).intervalIntegral_comp_comm hint
    rw [ContinuousLinearMap.mul_apply'] at hpull
    rw [← hpull]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    dsimp only [g, ContinuousLinearMap.mul_apply']
    simp only [exp_ofReal_sub_smul, mul_assoc]
  have hd_left : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp ((τ : ℂ) • A))
      (A * NormedSpace.exp ((t : ℂ) • A)) t := by
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using!
      hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
  have hd_right : HasDerivAt (fun τ : ℝ ↦ ∫ s in (0 : ℝ)..τ, g s) (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
  refine ((hd_left.fun_mul hd_right).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hfactor)).congr_deriv ?_
  rw [hfactor t]; dsimp only [g]
  rw [mul_assoc A, ← mul_assoc (NormedSpace.exp ((t : ℂ) • A)),
    ← mul_assoc (NormedSpace.exp ((t : ℂ) • A)), exp_ofReal_mul_exp_neg_ofReal, one_mul]

/-- Any matrix curve `Φ` satisfying `Φ(0) = 0` and `Φ'(t) = A * Φ(t) + B * exp (t A)` for all
`t : ℝ` coincides with `Matrix.wilcoxIntegral A B`. -/
theorem eq_wilcoxIntegral_of_hasDerivAt {A B : Matrix ι ι ℂ} {Φ : ℝ → Matrix ι ι ℂ}
    (hΦ0 : Φ 0 = 0)
    (hΦ : ∀ t : ℝ, HasDerivAt Φ (A * Φ t + B * NormedSpace.exp ((t : ℂ) • A)) t) :
    Φ = wilcoxIntegral A B :=
  eq_of_hasDerivAt_mul_add_of_zero hΦ0 (wilcoxIntegral_zero A B) hΦ (hasDerivAt_wilcoxIntegral A B)

/-- For fixed `η` where `M` is differentiable, the left-hand side `t ↦ ∂_η exp (t M(η))` of
Wilcox's formula satisfies the same linear differential equation in `t` as `wilcoxIntegral`. -/
theorem hasDerivAt_deriv_exp_smul_time {M : ℝ → Matrix ι ι ℂ} {η : ℝ}
    (hM : DifferentiableAt ℝ M η) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ deriv (fun x : ℝ ↦ NormedSpace.exp ((τ : ℂ) • M x)) η)
      (M η * deriv (fun x : ℝ ↦ NormedSpace.exp ((t : ℂ) • M x)) η +
        deriv M η * NormedSpace.exp ((t : ℂ) • M η)) t := by
  have heq : (fun τ : ℝ ↦ deriv (fun x : ℝ ↦ NormedSpace.exp ((τ : ℂ) • M x)) η) =
      wilcoxIntegral (M η) (deriv M η) := funext fun τ ↦ deriv_exp_smul_eq_intervalIntegral τ hM
  rw [heq, deriv_exp_smul_eq_intervalIntegral t hM, ← wilcoxIntegral_def]
  exact hasDerivAt_wilcoxIntegral (M η) (deriv M η) t

end WilcoxODE

/-! ### Hermitian Hamiltonian Evolution, Unitarity, and Mean-Value Perturbation Bounds -/

section HamiltonianPerturbation

private lemma conjTranspose_neg_I_smul_of_isHermitian {ι : Type*} {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (s : ℝ) :
    ((-Complex.I * (s : ℂ)) • A)ᴴ = -((-Complex.I * (s : ℂ)) • A) := by
  rw [conjTranspose_smul, hA.eq]; simp [neg_smul]

/-- Complexification `A.map Complex.ofReal` of a real symmetric matrix `A` is Hermitian. -/
theorem isHermitian_map_ofReal {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    (A.map Complex.ofReal).IsHermitian := by
  ext i j; simpa [conjTranspose_apply] using congrArg Complex.ofReal (hA.apply i j)

/-- If every entry of `A : Matrix ι ι ℂ` has norm at most `M ≥ 0`, then its Euclidean `mulVec`
action satisfies `‖toLp 2 (A *ᵥ v)‖ ≤ card ι * M * ‖toLp 2 v‖`. -/
theorem norm_toLp_mulVec_le_of_norm_apply_le {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {M : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j : ι, ‖A i j‖ ≤ M) (v : ι → ℂ) :
    ‖WithLp.toLp 2 (A *ᵥ v)‖ ≤ (Fintype.card ι : ℝ) * M * ‖WithLp.toLp 2 v‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [EuclideanSpace.norm_sq_eq]
  calc
    ∑ i : ι, ‖(WithLp.toLp 2 (A *ᵥ v)).ofLp i‖ ^ 2
      = ∑ i : ι, ‖∑ j : ι, A i j * v j‖ ^ 2 := by simp [Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : ι, (∑ j : ι, ‖A i j‖ * ‖v j‖) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (by simp)) 2
    _ ≤ ∑ i : ι, (∑ j : ι, ‖A i j‖ ^ 2) * (∑ j : ι, ‖v j‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    _ ≤ ∑ i ∈ (Finset.univ : Finset ι), ((Fintype.card ι : ℝ) * M ^ 2) * ‖WithLp.toLp 2 v‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
      exact (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hA i j) 2).trans_eq
        (by simp [Finset.sum_const, nsmul_eq_mul])
    _ = ((Fintype.card ι : ℝ) * M * ‖WithLp.toLp 2 v‖) ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]; ring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuous_wilcox_hamiltonian_integrand (A B : Matrix ι ι ℂ) (t : ℝ) :
    Continuous fun s : ℝ ↦
      NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • A) * B *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) := by
  let : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.l2OpNormedAlgebraReal
  let : NormedAlgebra ℚ (Matrix ι ι ℂ) := TauCeti.normedAlgebraRatOfReal
  have hexp : Continuous (NormedSpace.exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
    (NormedSpace.contDiff_exp ℝ (A := Matrix ι ι ℂ) (k := 1)).continuous
  have hsub : Continuous fun s : ℝ ↦ -Complex.I * ((t - s : ℝ) : ℂ) :=
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))
  exact ((hexp.comp (hsub.smul continuous_const)).mul continuous_const).mul
    (hexp.comp ((continuous_const.mul Complex.continuous_ofReal).smul continuous_const))

/-- Specialization of Wilcox's formula to quantum-walk Hamiltonian evolution `M(x) = -i H(x)`. -/
theorem hasDerivAt_exp_neg_I_smul {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ} {η : ℝ} (t : ℝ)
    (hH : HasDerivAt H H' η) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H x))
      (-Complex.I • ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H η) * H' *
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • H η)) η := by
  let L : Matrix ι ι ℂ →L[ℝ] Matrix ι ι ℂ :=
    ((-Complex.I) • ContinuousLinearMap.id ℂ (Matrix ι ι ℂ)).restrictScalars ℝ
  have hM : HasDerivAt (fun x : ℝ ↦ (-Complex.I) • H x) ((-Complex.I) • H') η := by
    simpa only [L, Function.comp_def, ContinuousLinearMap.coe_restrictScalars',
      _root_.smul_apply, ContinuousLinearMap.id_apply] using! L.hasFDerivAt.comp_hasDerivAt η hH
  have hW := hasDerivAt_exp_smul_of_hasDerivAt t hM
  have hsmul_eq (r : ℝ) (X : Matrix ι ι ℂ) :
      (r : ℂ) • ((-Complex.I) • X) = (-Complex.I * (r : ℂ)) • X := by rw [smul_smul, mul_comm]
  simp_rw [hsmul_eq] at hW
  refine hW.congr_deriv ?_
  let f : ℝ → Matrix ι ι ℂ := fun s ↦
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H η) * H' *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H η)
  have hf_int : IntervalIntegrable f volume 0 t :=
    (continuous_wilcox_hamiltonian_integrand (H η) H' t).intervalIntegrable 0 t
  refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans (L.intervalIntegral_comp_comm hf_int)
  dsimp only [L, f]
  simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc]

/-- `deriv` form of Wilcox's formula for Hamiltonian evolution `x ↦ exp (-i t H(x))`. -/
theorem deriv_exp_neg_I_smul {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ} {η : ℝ} (t : ℝ)
    (hH : HasDerivAt H H' η) :
    deriv (fun x : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H x)) η =
      -Complex.I • ∫ s in (0 : ℝ)..t,
        NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H η) * H' *
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • H η) :=
  (hasDerivAt_exp_neg_I_smul t hH).deriv

/-- For a Hermitian matrix `A` and real time `s`, `U = exp (-i s A)` satisfies `U * Uᴴ = 1`. -/
theorem exp_neg_I_smul_mul_conjTranspose {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) *
      (NormedSpace.exp ((-Complex.I * (s : ℂ)) • A))ᴴ = 1 := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_neg_I_smul_of_isHermitian hA s,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl ((-Complex.I * (s : ℂ)) • A)).neg_right,
    add_neg_cancel, NormedSpace.exp_zero]

/-- For a Hermitian matrix `A` and real time `s`, `U = exp (-i s A)` satisfies `Uᴴ * U = 1`. -/
theorem conjTranspose_mul_exp_neg_I_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) :
    (NormedSpace.exp ((-Complex.I * (s : ℂ)) • A))ᴴ *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) = 1 := by
  rw [← Matrix.exp_conjTranspose, conjTranspose_neg_I_smul_of_isHermitian hA s,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl ((-Complex.I * (s : ℂ)) • A)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

/-- For a Hermitian matrix `A` and real time `s`, `exp (-i s A)` belongs to `unitaryGroup ι ℂ`. -/
theorem exp_neg_I_smul_mem_unitaryGroup {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) ∈ Matrix.unitaryGroup ι ℂ :=
  Matrix.mem_unitaryGroup_iff.mpr (exp_neg_I_smul_mul_conjTranspose hA s)

/-- Every entry of `exp (-i s A)` for Hermitian `A` has modulus at most `1`. -/
theorem norm_exp_neg_I_smul_apply_le_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ)
    (i j : ι) : ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) i j‖ ≤ 1 :=
  entry_norm_bound_of_unitary (exp_neg_I_smul_mem_unitaryGroup hA s) i j

/-- On a nonempty finite index set `ι`, every entry of `exp (-i s A)` for Hermitian `A` has
modulus at most `Fintype.card ι` (matching `k + 1` on `Fin (k + 1)`). -/
theorem norm_exp_neg_I_smul_apply_le_card [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (s : ℝ) (i j : ι) :
    ‖NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) i j‖ ≤ (Fintype.card ι : ℝ) :=
  (norm_exp_neg_I_smul_apply_le_one hA s i j).trans
    (by exact_mod_cast Nat.succ_le_of_lt Fintype.card_pos)

/-- Every spectral value of `exp (-i s A)` for a Hermitian matrix `A` has modulus `1`. -/
theorem norm_eq_one_of_mem_spectrum_exp_neg_I_smul {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (s : ℝ) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (NormedSpace.exp ((-Complex.I * (s : ℂ)) • A))) :
    ‖μ‖ = 1 :=
  spectrum.norm_eq_one_of_unitary (exp_neg_I_smul_mem_unitaryGroup hA s) hμ

/-- For a real symmetric matrix `A` and real time `s`, `exp (-i s (A.map Complex.ofReal))` is
diagonalized by the real orthogonal eigenvector matrix of `A` with unit-modulus diagonal phases. -/
theorem exp_neg_I_smul_map_ofReal_eq_orthogonal_conj {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • A.map Complex.ofReal) =
      ((isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary : Matrix ι ι ℝ).map Complex.ofReal *
        Matrix.diagonal
          (fun j ↦ Complex.exp
            (-Complex.I * (s : ℂ) * ((isHermitian_iff_isSymm.mpr hA).eigenvalues j : ℂ))) *
        (((isHermitian_iff_isSymm.mpr hA).eigenvectorUnitary : Matrix ι ι ℝ)ᵀ).map
          Complex.ofReal := by
  set hAH : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  set O : Matrix ι ι ℝ := hAH.eigenvectorUnitary.1
  let φ : Matrix ι ι ℝ →+* Matrix ι ι ℂ := RingHom.mapMatrix (algebraMap ℝ ℂ)
  have hφ_apply (M : Matrix ι ι ℝ) : φ M = M.map Complex.ofReal := rfl
  have hO_mul : O * Oᵀ = 1 := Unitary.mul_star_self_of_mem hAH.eigenvectorUnitary.2
  have hOT_mul : Oᵀ * O = 1 := Unitary.star_mul_self_of_mem hAH.eigenvectorUnitary.2
  have hOC_mul : φ O * φ Oᵀ = 1 := by rw [← map_mul, hO_mul, map_one]
  have hOCT_mul : φ Oᵀ * φ O = 1 := by rw [← map_mul, hOT_mul, map_one]
  have hOC_unit : IsUnit (φ O) := ⟨⟨φ O, φ Oᵀ, hOC_mul, hOCT_mul⟩, rfl⟩
  have hOC_inv : (φ O)⁻¹ = φ Oᵀ := Matrix.inv_eq_right_inv hOC_mul
  have hspec : A = O * Matrix.diagonal hAH.eigenvalues * Oᵀ := by
    simpa [O, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hAH.spectral_theorem
  have hspecC : φ A = φ O * Matrix.diagonal (fun j ↦ (hAH.eigenvalues j : ℂ)) * φ Oᵀ := by
    have hm := congrArg φ hspec
    rw [map_mul, map_mul] at hm; rw [hm]; congr 2
    simpa only [hφ_apply] using Matrix.diagonal_map Complex.ofReal_zero
  have hsmul : (-Complex.I * (s : ℂ)) • A.map Complex.ofReal =
      φ O * Matrix.diagonal (fun j ↦ -Complex.I * (s : ℂ) * (hAH.eigenvalues j : ℂ)) * (φ O)⁻¹ := by
    rw [← hφ_apply, hspecC, hOC_inv, ← Algebra.smul_mul_assoc, ← Algebra.mul_smul_comm,
      ← Matrix.diagonal_smul]; rfl
  rw [hsmul, Matrix.exp_conj (φ O) _ hOC_unit, Matrix.exp_diagonal, hOC_inv, hφ_apply, hφ_apply]
  congr 2; ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.exp_eq_exp_ℂ]
  · simp [hij]

/-- For a real symmetric matrix `A` and real time `s`, `exp (-i s (A.map Complex.ofReal))` is
unitary. -/
theorem exp_neg_I_smul_map_ofReal_mem_unitaryGroup {A : Matrix ι ι ℝ} (hA : A.IsSymm)
    (s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • A.map Complex.ofReal) ∈ Matrix.unitaryGroup ι ℂ :=
  exp_neg_I_smul_mem_unitaryGroup (isHermitian_map_ofReal hA) s

/-- Every spectral value of `exp (-i s (A.map Complex.ofReal))` for real symmetric `A` has norm
`1`. -/
theorem norm_eq_one_of_mem_spectrum_exp_neg_I_smul_map_ofReal {A : Matrix ι ι ℝ}
    (hA : A.IsSymm) (s : ℝ) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (NormedSpace.exp ((-Complex.I * (s : ℂ)) • A.map Complex.ofReal))) :
    ‖μ‖ = 1 :=
  norm_eq_one_of_mem_spectrum_exp_neg_I_smul (isHermitian_map_ofReal hA) s hμ

/-- Unitary evolution `exp (-i s A)` under Hermitian `A` preserves the Euclidean `ℓ²` norm. -/
theorem norm_toLp_exp_neg_I_smul_mulVec {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (s : ℝ)
    (v : ι → ℂ) :
    ‖WithLp.toLp 2 (NormedSpace.exp ((-Complex.I * (s : ℂ)) • A) *ᵥ v)‖ =
      ‖WithLp.toLp 2 v‖ := by
  set U := NormedSpace.exp ((-Complex.I * (s : ℂ)) • A)
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hdot : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      conjTranspose_mul_exp_neg_I_smul hA s, Matrix.vecMul_one]
  simpa only [EuclideanSpace.norm_sq_eq, WithLp.ofLp_toLp, dotProduct, Pi.star_apply,
    Complex.star_def, Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re] using congrArg Complex.re hdot

private lemma norm_exp_neg_I_smul_sandwich_apply_le {A H' : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {C : ℝ} (hC : 0 ≤ C) (hBound : ∀ a b : ι, ‖H' a b‖ ≤ C) (t s : ℝ) (i j : ι) :
    ‖(NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • A) * H' *
        NormedSpace.exp ((-Complex.I * (s : ℂ)) • A)) i j‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * C := by
  set U₁ := NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • A)
  set U₂ := NormedSpace.exp ((-Complex.I * (s : ℂ)) • A)
  simp only [Matrix.mul_apply, Finset.sum_mul]
  calc
    ‖∑ b : ι, ∑ a : ι, U₁ i a * H' a b * U₂ b j‖
      ≤ ∑ b : ι, ∑ a : ι, ‖U₁ i a * H' a b * U₂ b j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ norm_sum_le _ _)
    _ ≤ ∑ b ∈ (Finset.univ : Finset ι), ∑ a ∈ (Finset.univ : Finset ι), C := by
      refine Finset.sum_le_sum fun b _ ↦ Finset.sum_le_sum fun a _ ↦ ?_
      rw [norm_mul, norm_mul]
      exact (mul_le_mul (mul_le_mul (norm_exp_neg_I_smul_apply_le_one hA (t - s) i a) (hBound a b)
        (norm_nonneg _) zero_le_one) (norm_exp_neg_I_smul_apply_le_one hA s b j)
        (norm_nonneg _) (by positivity)).trans_eq (by ring)
    _ = (Fintype.card ι : ℝ) ^ 2 * C := by simp [Finset.sum_const, nsmul_eq_mul]; ring

private lemma hasDerivAt_exp_neg_I_smul_apply {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ} {η : ℝ}
    (t : ℝ) (hH : HasDerivAt H H' η) (i j : ι) :
    HasDerivAt (fun x : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H x) i j)
      (-Complex.I * ∫ s in (0 : ℝ)..t,
        (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H η) * H' *
          NormedSpace.exp ((-Complex.I * (s : ℂ)) • H η)) i j) η := by
  refine ((hasDerivAt_matrix_iff.mp (hasDerivAt_exp_neg_I_smul t hH)) i j).congr_deriv ?_
  let f : ℝ → Matrix ι ι ℂ := fun s ↦
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H η) * H' *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H η)
  have hf_int : IntervalIntegrable f volume 0 t :=
    (continuous_wilcox_hamiltonian_integrand (H η) H' t).intervalIntegrable 0 t
  have heval := (entryLinearMap ℝ ℂ i j).toContinuousLinearMap.intervalIntegral_comp_comm hf_int
  rw [Matrix.smul_apply, smul_eq_mul]; congr 1; exact heval.symm

/-- Entrywise derivative bound for quantum-walk Hamiltonian evolution: if `H(η)` is Hermitian and
`H` has derivative `H'` at `η` with `‖H' a b‖ ≤ C`, then every entry of `∂_η exp (-i t H(η))` has
modulus at most `(card ι)^2 * C * |t|`. -/
theorem norm_deriv_exp_neg_I_smul_apply_le {H : ℝ → Matrix ι ι ℂ} {H' : Matrix ι ι ℂ} {η C : ℝ}
    (hHerm : (H η).IsHermitian) (hDeriv : HasDerivAt H H' η) (hC : 0 ≤ C)
    (hBound : ∀ a b : ι, ‖H' a b‖ ≤ C) (t : ℝ) (i j : ι) :
    ‖deriv (fun x : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H x)) η i j‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * C * |t| := by
  have hentry_eq :
      deriv (fun x : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H x)) η i j =
        -Complex.I * ∫ s in (0 : ℝ)..t,
          (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H η) * H' *
            NormedSpace.exp ((-Complex.I * (s : ℂ)) • H η)) i j := by
    rw [congrArg (fun M : Matrix ι ι ℂ ↦ M i j) (deriv_exp_neg_I_smul t hDeriv)]
    exact ((hasDerivAt_exp_neg_I_smul_apply t hDeriv i j).unique
      ((hasDerivAt_matrix_iff.mp (hasDerivAt_exp_neg_I_smul t hDeriv)) i j)).symm
  rw [hentry_eq, norm_mul, norm_neg, Complex.norm_I, one_mul]
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
    (b := t) (C := (Fintype.card ι : ℝ) ^ 2 * C) fun s _ ↦
      norm_exp_neg_I_smul_sandwich_apply_le hHerm hC hBound t s i j

/-- **Mean-value perturbation bound** for unitary Hamiltonian evolution: if along `Set.uIcc η₁ η₂`
each `H(x)` is Hermitian and `H` has derivative `H'(x)` with entries bounded in norm by `C ≥ 0`,
then every `(i, j)` entry of `exp (-i t H(η₁)) - exp (-i t H(η₂))` is bounded by
`(card ι)^2 * C * |t * (η₁ - η₂)|`. -/
theorem norm_exp_neg_I_smul_sub_apply_le {H H' : ℝ → Matrix ι ι ℂ} {η₁ η₂ C : ℝ}
    (hHerm : ∀ x ∈ Set.uIcc η₁ η₂, (H x).IsHermitian)
    (hDeriv : ∀ x ∈ Set.uIcc η₁ η₂, HasDerivAt H (H' x) x)
    (hC : 0 ≤ C) (hBound : ∀ x ∈ Set.uIcc η₁ η₂, ∀ a b : ι, ‖H' x a b‖ ≤ C)
    (t : ℝ) (i j : ι) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • H η₁) i j -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • H η₂) i j‖ ≤
      (Fintype.card ι : ℝ) ^ 2 * C * |t * (η₁ - η₂)| := by
  let f : ℝ → ℂ := fun x ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • H x) i j
  let f' : ℝ → ℂ := fun x ↦ -Complex.I * ∫ s in (0 : ℝ)..t,
    (NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • H x) * H' x *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • H x)) i j
  have hf_deriv : ∀ x ∈ Set.uIcc η₁ η₂, HasDerivAt f (f' x) x := fun x hx ↦
    hasDerivAt_exp_neg_I_smul_apply t (hDeriv x hx) i j
  have hf_within : ∀ x ∈ Set.uIcc η₁ η₂, HasDerivWithinAt f (f' x) (Set.uIcc η₁ η₂) x :=
    fun x hx ↦ (hf_deriv x hx).hasDerivWithinAt
  have hf_bound : ∀ x ∈ Set.uIcc η₁ η₂, ‖f' x‖ ≤ (Fintype.card ι : ℝ) ^ 2 * C * |t| := by
    intro x hx
    have hmat := hasDerivAt_matrix_iff.mp (hasDerivAt_exp_neg_I_smul t (hDeriv x hx)) i j
    rw [← (hasDerivAt_exp_neg_I_smul t (hDeriv x hx)).deriv] at hmat
    rw [(hf_deriv x hx).unique hmat]
    exact norm_deriv_exp_neg_I_smul_apply_le (hHerm x hx) (hDeriv x hx) hC (hBound x hx) t i j
  simpa only [f, Real.norm_eq_abs, mul_assoc, ← abs_mul] using
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.uIcc η₁ η₂) hf_within hf_bound
      (convex_uIcc η₁ η₂) Set.right_mem_uIcc Set.left_mem_uIcc

/-- Euclidean `mulVec` corollary of `Matrix.norm_exp_neg_I_smul_sub_apply_le`: for any `v : ι → ℂ`,
the Euclidean norm of `(exp (-i t H(η₁)) - exp (-i t H(η₂))) *ᵥ v` is at most
`(card ι)^3 * C * |t * (η₁ - η₂)| * ‖toLp 2 v‖`. -/
theorem norm_toLp_exp_neg_I_smul_sub_mulVec_le {H H' : ℝ → Matrix ι ι ℂ} {η₁ η₂ C : ℝ}
    (hHerm : ∀ x ∈ Set.uIcc η₁ η₂, (H x).IsHermitian)
    (hDeriv : ∀ x ∈ Set.uIcc η₁ η₂, HasDerivAt H (H' x) x)
    (hC : 0 ≤ C) (hBound : ∀ x ∈ Set.uIcc η₁ η₂, ∀ a b : ι, ‖H' x a b‖ ≤ C)
    (t : ℝ) (v : ι → ℂ) :
    ‖WithLp.toLp 2
        ((NormedSpace.exp ((-Complex.I * (t : ℂ)) • H η₁) -
            NormedSpace.exp ((-Complex.I * (t : ℂ)) • H η₂)) *ᵥ v)‖ ≤
      (Fintype.card ι : ℝ) ^ 3 * C * |t * (η₁ - η₂)| * ‖WithLp.toLp 2 v‖ := by
  refine (norm_toLp_mulVec_le_of_norm_apply_le (by positivity)
    (fun i j ↦ norm_exp_neg_I_smul_sub_apply_le hHerm hDeriv hC hBound t i j) v).trans_eq (by ring)

end HamiltonianPerturbation

/-! ### Concrete Non-Vacuity Witnesses on `Fin 2` -/

section FinTwoWitness

private lemma hasDerivAt_diagonal_two (η : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Matrix.diagonal ![(x : ℂ), 0])
      (Matrix.diagonal ![(1 : ℂ), 0]) η := by
  rw [hasDerivAt_matrix_iff]; intro i j
  fin_cases i <;> fin_cases j
  · simpa only [Matrix.diagonal_apply_eq, Matrix.cons_val_zero] using!
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt η (hasDerivAt_id η)
  · simp [Matrix.diagonal, hasDerivAt_const]
  · simp [Matrix.diagonal, hasDerivAt_const]
  · simp [Matrix.diagonal, hasDerivAt_const]

/-- Concrete `2 × 2` demonstration of Wilcox's formula on `H(η) = diag(η, 0)`: the `(0, 0)` entry
of `∂_η exp (-i t H(η))` evaluates via the Wilcox integral to `-i t exp (-i t η)`. -/
theorem deriv_exp_neg_I_smul_diagonal_two_zero_zero (η t : ℝ) :
    deriv (fun x : ℝ ↦ NormedSpace.exp ((-Complex.I * (t : ℂ)) • Matrix.diagonal ![(x : ℂ), 0]))
        η 0 0 =
      -Complex.I * (t : ℂ) * Complex.exp (-Complex.I * (t : ℂ) * (η : ℂ)) := by
  rw [congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ ↦ M 0 0)
    (deriv_exp_neg_I_smul t (hasDerivAt_diagonal_two η))]
  let f : ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun s ↦
    NormedSpace.exp ((-Complex.I * ((t - s : ℝ) : ℂ)) • Matrix.diagonal ![(η : ℂ), 0]) *
      Matrix.diagonal ![(1 : ℂ), 0] *
      NormedSpace.exp ((-Complex.I * (s : ℂ)) • Matrix.diagonal ![(η : ℂ), 0])
  have hf_int : IntervalIntegrable f volume 0 t :=
    (continuous_wilcox_hamiltonian_integrand _ _ t).intervalIntegrable 0 t
  have heval :=
    (entryLinearMap ℝ ℂ (0 : Fin 2) (0 : Fin 2)).toContinuousLinearMap.intervalIntegral_comp_comm
      hf_int
  rw [Matrix.smul_apply, smul_eq_mul,
    show (∫ s in (0 : ℝ)..t, f s) 0 0 = ∫ s in (0 : ℝ)..t, (f s) 0 0 from heval.symm]
  have hintegrand (s : ℝ) : (f s) 0 0 = Complex.exp (-Complex.I * (t : ℂ) * (η : ℂ)) := by
    dsimp only [f]
    simp only [← Matrix.diagonal_smul, Matrix.exp_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, Pi.coe_exp, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul,
      mul_one, ← Complex.exp_eq_exp_ℂ]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hintegrand]; rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul]; ring

/-- Concrete `2 × 2` demonstration of `Matrix.norm_exp_neg_I_smul_sub_apply_le` on the Hermitian
family `H(η) = diag(η, 0)`, yielding the explicit perturbation bound `4 * |t * (η₁ - η₂)|`. -/
theorem norm_exp_neg_I_smul_diagonal_two_sub_apply_le (η₁ η₂ t : ℝ) (i j : Fin 2) :
    ‖NormedSpace.exp ((-Complex.I * (t : ℂ)) • Matrix.diagonal ![(η₁ : ℂ), 0]) i j -
        NormedSpace.exp ((-Complex.I * (t : ℂ)) • Matrix.diagonal ![(η₂ : ℂ), 0]) i j‖ ≤
      4 * |t * (η₁ - η₂)| := by
  have hHerm : ∀ x ∈ Set.uIcc η₁ η₂, (Matrix.diagonal ![(x : ℂ), 0]).IsHermitian := by
    intro x _; ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
  have hDeriv : ∀ x ∈ Set.uIcc η₁ η₂,
      HasDerivAt (fun y : ℝ ↦ Matrix.diagonal ![(y : ℂ), 0])
        (Matrix.diagonal ![(1 : ℂ), 0]) x := fun x _ ↦ hasDerivAt_diagonal_two x
  have hBound : ∀ x ∈ Set.uIcc η₁ η₂, ∀ a b : Fin 2,
      ‖(Matrix.diagonal ![(1 : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) a b‖ ≤ (1 : ℝ) := by
    intro _ _ a b; fin_cases a <;> fin_cases b <;> simp [Matrix.diagonal]
  exact (norm_exp_neg_I_smul_sub_apply_le hHerm hDeriv zero_le_one hBound t i j).trans_eq
    (by norm_num [Fintype.card_fin])

end FinTwoWitness

end Papers.arxiv_2108_01992
