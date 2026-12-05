module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joydeep Majhi, Subir Ghosh, "Uncertainty
   Relations for the Relativistic Jackiw-Nair Anyon: A First Principles Derivation",
   arXiv:2107.09342 (v2), https://arxiv.org/abs/2107.09342, DOI:
   https://doi.org/10.1209/0295-5075/ad0670. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.RobertsonSchrodinger
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Quantum Uncertainty Formalism and Physics Fourier Dispersion Identities

This module formalizes the mathematical preliminaries in the "Outline of the formalism" section
of Majhi and Ghosh (`arXiv:2107.09342v2`, `EPL_clean.tex:38-97`):
1. The Robertson–Heisenberg uncertainty relation (`EPL_clean.tex:39-41`) in
   square-root variance form $\sqrt{\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)} \ge
   \frac{1}{2}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\|$, deduced from
   `QuantumInformation.robertson_schrodinger_uncertainty`.
2. An explicit witness on $\mathbb{C}^2$ (`EuclideanSpace ℂ (Fin 2)`) confirming the clarification
   in `EPL_clean.tex:49` that $\sqrt{\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)} > 0$ is not
   sufficient for $[A, B] \ne 0$: commuting diagonal symmetric operators $A = \mathrm{diag}(1, -1)$
   and $B = \mathrm{diag}(1, 2)$ in $\psi = \frac{1}{\sqrt{2}}(1, 1)$ satisfy $[A, B] = 0$ while
   $\sqrt{\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)} = \frac{1}{2} > 0$.
3. Position and momentum probability moments, total $L^2$ normalization $N^2$, centered and
   uncentered dispersions, the $2\pi$-unitary physics Fourier transform `physFourier` and its
   inverse `physFourierInv` on Schwartz space $\mathcal{S}(\mathbb{R}^d, H)$, Plancherel
   normalization (`EPL_clean.tex:81, 85`), spatial translation invariance of momentum densities
   justifying the zero-mean reduction (`EPL_clean.tex:83`), and the position-to-momentum-gradient
   identity (`EPL_clean.tex:95`) both for Mathlib's `𝓕` and for `physFourier`.

All results are proved under the standard Lean axioms.
-/

public section

namespace Papers.arxiv_2107_09342

section RobertsonUncertainty

open QuantumInformation
open scoped InnerProductSpace

variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The square root of the product of quantum variances equals the product of standard
deviations: $\sqrt{\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)} =
\sigma_\psi(A)\,\sigma_\psi(B)$. -/
lemma sqrt_variance_mul_variance_eq_stdDev_mul (A B : H →ₗ[ℂ] H) (ψ : H) :
    Real.sqrt (variance A ψ * variance B ψ) = stdDev A ψ * stdDev B ψ := by
  rw [← stdDev_sq A ψ, ← stdDev_sq B ψ, ← mul_pow,
    Real.sqrt_sq (mul_nonneg (stdDev_nonneg A ψ) (stdDev_nonneg B ψ))]

/-- **Robertson–Heisenberg Uncertainty Relation (`EPL_clean.tex:39-41`)**: for
symmetric operators $A, B : H \to_{\mathbb{C}} H$ and a normalized quantum state $\psi \in H$,
$\frac{1}{2}\|\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}\| \le
\sqrt{\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)}$. -/
theorem robertson_uncertainty_eq48 {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ≤
      Real.sqrt (variance A ψ * variance B ψ) := by
  have hrs := robertson_schrodinger_uncertainty hψ hA hB
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (covariance A B ψ)]

/-- Unnormalized companion to `robertson_uncertainty_eq48` directly matching
`QuantumInformation.heisenberg_stdDev_uncertainty`. -/
theorem robertson_uncertainty_eq48_unnormalized {A B : H →ₗ[ℂ] H} {ψ : H}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (1 / 2 : ℝ) * ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ ≤
      Real.sqrt (variance A ψ * variance B ψ) := by
  rw [sqrt_variance_mul_variance_eq_stdDev_mul]
  exact heisenberg_stdDev_uncertainty hA hB

/-- Imaginary-part form of `EPL_clean.tex:39-41`: since
$\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}$ is purely imaginary for symmetric $A, B$,
$\frac{1}{2}|\mathrm{Im}\langle \psi, [A, B]\psi \rangle_{\mathbb{C}}| \le
\sqrt{\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)}$. -/
theorem robertson_uncertainty_im_eq48 {A B : H →ₗ[ℂ] H} {ψ : H}
    (hψ : IsNormalizedState ψ) (hA : A.IsSymmetric) (hB : B.IsSymmetric) :
    (1 / 2 : ℝ) * |(⟪ψ, commutatorOp A B ψ⟫_ℂ).im| ≤
      Real.sqrt (variance A ψ * variance B ψ) := by
  have hnorm : ‖⟪ψ, commutatorOp A B ψ⟫_ℂ‖ = |(⟪ψ, commutatorOp A B ψ⟫_ℂ).im| := by
    have hsq := norm_sq_inner_commutatorOp_eq_im_sq hA hB ψ
    rw [← sq_abs (⟪ψ, commutatorOp A B ψ⟫_ℂ).im] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  simpa only [hnorm] using robertson_uncertainty_eq48 hψ hA hB

end RobertsonUncertainty

section ConverseCounterexample

open QuantumInformation
open scoped InnerProductSpace

/-- Diagonal linear operator on `EuclideanSpace ℂ (Fin 2)` multiplying coordinate $i$ by `d i`. -/
def diagFin2Op (d : Fin 2 → ℝ) :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun ψ := WithLp.toLp 2 (fun i ↦ (d i : ℂ) * ψ i)
  map_add' ψ φ := by ext i; simp [mul_add]
  map_smul' c ψ := by ext i; simp [mul_left_comm]

lemma diagFin2Op_def (d : Fin 2 → ℝ) (ψ : EuclideanSpace ℂ (Fin 2)) :
    diagFin2Op d ψ = WithLp.toLp 2 (fun i ↦ (d i : ℂ) * ψ i) := by rfl

@[simp]
lemma diagFin2Op_apply (d : Fin 2 → ℝ) (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    diagFin2Op d ψ i = (d i : ℂ) * ψ i := by rfl

/-- Every real-diagonal operator `diagFin2Op d` on `EuclideanSpace ℂ (Fin 2)` is symmetric. -/
lemma isSymmetric_diagFin2Op (d : Fin 2 → ℝ) : (diagFin2Op d).IsSymmetric := by
  intro x y
  simp only [PiLp.inner_apply, diagFin2Op_apply, RCLike.inner_apply, Complex.conj_ofReal,
    map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Any two diagonal operators `diagFin2Op d₁` and `diagFin2Op d₂` commute. -/
lemma commutatorOp_diagFin2Op (d₁ d₂ : Fin 2 → ℝ) :
    commutatorOp (diagFin2Op d₁) (diagFin2Op d₂) = 0 := by
  ext ψ i
  simp only [commutatorOp_apply, diagFin2Op_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, LinearMap.zero_apply]
  ring

/-- First counterexample observable $A = \mathrm{diag}(1, -1)$ on $\mathbb{C}^2$. -/
def counterexampleOpA : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagFin2Op ![1, -1]

lemma counterexampleOpA_def : counterexampleOpA = diagFin2Op ![1, -1] := by rfl

@[simp]
lemma counterexampleOpA_apply (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    counterexampleOpA ψ i = ((![1, -1] : Fin 2 → ℝ) i : ℂ) * ψ i := by rfl

/-- Second counterexample observable $B = \mathrm{diag}(1, 2)$ on $\mathbb{C}^2$. -/
def counterexampleOpB : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
  diagFin2Op ![1, 2]

lemma counterexampleOpB_def : counterexampleOpB = diagFin2Op ![1, 2] := by rfl

@[simp]
lemma counterexampleOpB_apply (ψ : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    counterexampleOpB ψ i = ((![1, 2] : Fin 2 → ℝ) i : ℂ) * ψ i := by rfl

/-- Superposition witness state $\psi = \frac{1}{\sqrt{2}}(1, 1) \in \mathbb{C}^2$. -/
noncomputable def counterexampleState : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)]

lemma counterexampleState_def :
    counterexampleState =
      WithLp.toLp 2 ![(((Real.sqrt 2)⁻¹ : ℝ) : ℂ), (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)] := by rfl

@[simp]
lemma counterexampleState_apply (i : Fin 2) :
    counterexampleState i = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  fin_cases i <;> rfl

lemma isSymmetric_counterexampleOpA : counterexampleOpA.IsSymmetric := by
  rw [counterexampleOpA_def]; exact isSymmetric_diagFin2Op ![1, -1]

lemma isSymmetric_counterexampleOpB : counterexampleOpB.IsSymmetric := by
  rw [counterexampleOpB_def]; exact isSymmetric_diagFin2Op ![1, 2]

lemma commutatorOp_counterexampleOpA_counterexampleOpB :
    commutatorOp counterexampleOpA counterexampleOpB = 0 := by
  rw [counterexampleOpA_def, counterexampleOpB_def]
  exact commutatorOp_diagFin2Op ![1, -1] ![1, 2]

lemma isNormalizedState_counterexampleState : IsNormalizedState counterexampleState := by
  rw [isNormalizedState_iff]
  have hsq : ‖counterexampleState‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [counterexampleState_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg counterexampleState]

lemma expectationValue_counterexampleOpA :
    expectationValue counterexampleOpA counterexampleState = 0 := by
  rw [expectationValue_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, counterexampleOpA_apply, counterexampleState_apply,
    Matrix.cons_val_zero, Complex.ofReal_one, one_mul, Matrix.cons_val_one, Complex.ofReal_neg,
    neg_mul, Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.neg_re]
  ring

lemma variance_counterexampleOpA :
    variance counterexampleOpA counterexampleState = 1 := by
  rw [variance_apply, deviationOp_apply, expectationValue_counterexampleOpA,
    Complex.ofReal_zero, zero_smul, sub_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, counterexampleOpA_apply, counterexampleState_apply,
    Matrix.cons_val_zero, Complex.ofReal_one, one_mul, Matrix.cons_val_one, Complex.ofReal_neg,
    neg_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma expectationValue_counterexampleOpB :
    expectationValue counterexampleOpB counterexampleState = 3 / 2 := by
  rw [expectationValue_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, RCLike.inner_apply, counterexampleOpB_apply, counterexampleState_apply,
    Matrix.cons_val_zero, Complex.ofReal_one, one_mul, Matrix.cons_val_one, Complex.ofReal_ofNat,
    Complex.conj_ofReal, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, Complex.re_ofNat]
  ring_nf
  rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

lemma variance_counterexampleOpB :
    variance counterexampleOpB counterexampleState = 1 / 4 := by
  rw [variance_apply, deviationOp_apply, expectationValue_counterexampleOpB,
    EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, counterexampleOpB_apply, counterexampleState_apply,
    Matrix.cons_val_zero, Complex.ofReal_one, one_mul, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_one, Complex.ofReal_ofNat]
  have h0 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) - ((3 / 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      ((-(1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have h1 : (2 : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) -
      ((3 / 2 : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      (((1 / 2 : ℝ) * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [h0, h1, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs, mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- **Non-sufficiency Witness (`EPL_clean.tex:49`)**: the uncertainty product
$\sqrt{\mathrm{Var}_\psi(A)\,\mathrm{Var}_\psi(B)} = \frac{1}{2} > 0$ is strictly positive even
though $A$ and $B$ commute ($[A, B] = 0$). -/
theorem exists_commuting_symmetric_positive_uncertainty :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
      (ψ : EuclideanSpace ℂ (Fin 2)),
      IsNormalizedState ψ ∧ A.IsSymmetric ∧ B.IsSymmetric ∧
        commutatorOp A B = 0 ∧
        0 < Real.sqrt (variance A ψ * variance B ψ) := by
  refine ⟨counterexampleOpA, counterexampleOpB, counterexampleState,
    isNormalizedState_counterexampleState, isSymmetric_counterexampleOpA,
    isSymmetric_counterexampleOpB, commutatorOp_counterexampleOpA_counterexampleOpB, ?_⟩
  rw [variance_counterexampleOpA, variance_counterexampleOpB]
  norm_num

end ConverseCounterexample

section PhysicsFourier

open MeasureTheory Real
open scoped FourierTransform LineDeriv InnerProductSpace SchwartzMap

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Continuous linear equivalence scaling $\mathbb{R}^d$ by $(2\pi)^{-1}$. -/
noncomputable def fourierScaleEquiv (d : ℕ) :
    EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.smulLeft
    (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity)))

lemma fourierScaleEquiv_def (d : ℕ) :
    fourierScaleEquiv d =
      ContinuousLinearEquiv.smulLeft
        (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity))) := by rfl

@[simp]
lemma fourierScaleEquiv_apply (p : EuclideanSpace ℝ (Fin d)) :
    fourierScaleEquiv d p = (2 * Real.pi)⁻¹ • p := by rfl

@[simp]
lemma fourierScaleEquiv_symm_apply (p : EuclideanSpace ℝ (Fin d)) :
    (fourierScaleEquiv d).symm p = (2 * Real.pi) • p := by
  rw [fourierScaleEquiv_def]
  change ((((Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero (by positivity)))⁻¹ : ℝˣ) : ℝ)) • p = _
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, inv_inv]

/-- The $2\pi$-unitary physics Fourier transform on Schwartz space
$\mathcal{S}(\mathbb{R}^d, H)$:
$(\mathcal{F}_{\mathrm{phys}}\psi)(p) = (2\pi)^{-d/2} \int_{\mathbb{R}^d}
e^{-i \langle x, p \rangle} \psi(x)\,dx = (2\pi)^{-d/2} (\mathcal{F}\psi)((2\pi)^{-1} p)$. -/
noncomputable def physFourier (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    𝓢(EuclideanSpace ℝ (Fin d), H) :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourierScaleEquiv d) (𝓕 ψ)

lemma physFourier_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourier ψ =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourierScaleEquiv d) (𝓕 ψ) := by rfl

@[simp]
lemma physFourier_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (p : EuclideanSpace ℝ (Fin d)) :
    physFourier ψ p =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) • (𝓕 ψ) ((2 * Real.pi)⁻¹ • p) := by rfl

@[simp]
lemma physFourier_add (ψ₁ ψ₂ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourier (ψ₁ + ψ₂) = physFourier ψ₁ + physFourier ψ₂ := by
  ext p
  simp only [add_apply, physFourier_apply, FourierAdd.fourier_add, smul_add]

@[simp]
lemma physFourier_smul (c : ℂ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourier (c • ψ) = c • physFourier ψ := by
  ext p
  simp only [smul_apply, physFourier_apply, FourierSMul.fourier_smul]
  rw [smul_comm]

@[simp]
lemma physFourier_real_smul (r : ℝ) (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourier (r • ψ) = r • physFourier ψ := by
  ext p
  simp only [smul_apply, physFourier_apply, FourierSMul.fourier_smul]
  rw [smul_comm]

/-- The inverse $2\pi$-unitary physics Fourier transform on Schwartz space
$\mathcal{S}(\mathbb{R}^d, H)$:
$(\mathcal{F}_{\mathrm{phys}}^{-1}\varphi)(x) = (2\pi)^{-d/2} \int_{\mathbb{R}^d}
e^{i \langle p, x \rangle} \varphi(p)\,dp$. -/
noncomputable def physFourierInv (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    𝓢(EuclideanSpace ℝ (Fin d), H) :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourierScaleEquiv d) (𝓕⁻ φ)

lemma physFourierInv_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourierInv φ =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (fourierScaleEquiv d) (𝓕⁻ φ) := by rfl

@[simp]
lemma physFourierInv_apply (φ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (x : EuclideanSpace ℝ (Fin d)) :
    physFourierInv φ x =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) • (𝓕⁻ φ) ((2 * Real.pi)⁻¹ • x) := by rfl

@[simp]
lemma physFourierInv_add (φ₁ φ₂ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourierInv (φ₁ + φ₂) = physFourierInv φ₁ + physFourierInv φ₂ := by
  ext x
  simp only [add_apply, physFourierInv_apply, FourierInvAdd.fourierInv_add, smul_add]

@[simp]
lemma physFourierInv_smul (c : ℂ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourierInv (c • φ) = c • physFourierInv φ := by
  ext x
  simp only [smul_apply, physFourierInv_apply, FourierInvSMul.fourierInv_smul]
  rw [smul_comm]

@[simp]
lemma physFourierInv_real_smul (r : ℝ) (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourierInv (r • φ) = r • physFourierInv φ := by
  ext x
  simp only [smul_apply, physFourierInv_apply, FourierInvSMul.fourierInv_smul]
  rw [smul_comm]

/-- Integral representation of `physFourier`:
$(\mathcal{F}_{\mathrm{phys}}\psi)(p) = (2\pi)^{-d/2} \int_{\mathbb{R}^d}
e^{-i \langle x, p \rangle} \psi(x)\,dx$. -/
theorem physFourier_eq_integral (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (p : EuclideanSpace ℝ (Fin d)) :
    physFourier ψ p =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        ∫ x : EuclideanSpace ℝ (Fin d),
          Complex.exp (-Complex.I * (⟪x, p⟫_ℝ : ℂ)) • ψ x := by
  rw [physFourier_apply, SchwartzMap.fourier_coe, Real.fourier_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  congr 1
  rw [real_inner_smul_right]
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Integral representation of `physFourierInv`:
$(\mathcal{F}_{\mathrm{phys}}^{-1}\varphi)(x) = (2\pi)^{-d/2} \int_{\mathbb{R}^d}
e^{i \langle p, x \rangle} \varphi(p)\,dp$. -/
theorem physFourierInv_eq_integral (φ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (x : EuclideanSpace ℝ (Fin d)) :
    physFourierInv φ x =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        ∫ p : EuclideanSpace ℝ (Fin d),
          Complex.exp (Complex.I * (⟪p, x⟫_ℝ : ℂ)) • φ p := by
  rw [physFourierInv_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  congr 1
  rw [real_inner_smul_right]
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma rpow_neg_half_sq_mul_inv_pow (d : ℕ) :
    ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) *
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) * ((2 * Real.pi)⁻¹ ^ d)⁻¹ = 1 := by
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [← Real.rpow_add hpos, show -(d : ℝ) / 2 + -(d : ℝ) / 2 = -(d : ℝ) by ring,
    Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow, inv_inv,
    inv_mul_cancel₀ (pow_ne_zero d hpos.ne')]

/-- Fourier inversion for `physFourier` on complete Hilbert spaces:
$\mathcal{F}_{\mathrm{phys}}^{-1}(\mathcal{F}_{\mathrm{phys}}\psi) = \psi$. -/
theorem physFourierInv_physFourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourierInv (physFourier ψ) = ψ := by
  ext x
  rw [physFourierInv_apply, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  have hcomp : ∫ v : EuclideanSpace ℝ (Fin d),
      Real.fourierChar (⟪v, (2 * Real.pi)⁻¹ • x⟫_ℝ) • physFourier ψ v =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        (((2 * Real.pi)⁻¹ ^ d)⁻¹ •
          ∫ u : EuclideanSpace ℝ (Fin d), Real.fourierChar (⟪u, x⟫_ℝ) • (𝓕 ψ) u) := by
    have h1 : (fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (⟪v, (2 * Real.pi)⁻¹ • x⟫_ℝ) • physFourier ψ v) =
        fun v ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
          (Real.fourierChar (⟪(2 * Real.pi)⁻¹ • v, x⟫_ℝ) • (𝓕 ψ) ((2 * Real.pi)⁻¹ • v)) := by
      ext v
      rw [physFourier_apply, smul_comm, inner_smul_right, inner_smul_left, starRingEnd_apply,
        star_trivial]
    rw [h1, integral_smul]
    congr 1
    have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    simpa only [finrank_euclideanSpace_fin] using
      MeasureTheory.Measure.integral_comp_smul_of_nonneg
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun u ↦ Real.fourierChar (⟪u, x⟫_ℝ) • (𝓕 ψ) u) (2 * Real.pi)⁻¹ (hR := hc)
  rw [hcomp, smul_smul, smul_smul, rpow_neg_half_sq_mul_inv_pow d, one_smul]
  rw [← Real.fourierInv_eq, ← SchwartzMap.fourierInv_coe]
  exact congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin d), H) ↦ f x)
    (FourierTransform.fourierInv_fourier_eq ψ)

/-- Fourier inversion in the reverse order:
$\mathcal{F}_{\mathrm{phys}}(\mathcal{F}_{\mathrm{phys}}^{-1}\varphi) = \varphi$. -/
theorem physFourier_physFourierInv [CompleteSpace H]
    (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    physFourier (physFourierInv φ) = φ := by
  ext p
  rw [physFourier_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
  have hcomp : ∫ v : EuclideanSpace ℝ (Fin d),
      Real.fourierChar (-⟪v, (2 * Real.pi)⁻¹ • p⟫_ℝ) • physFourierInv φ v =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
        (((2 * Real.pi)⁻¹ ^ d)⁻¹ •
          ∫ u : EuclideanSpace ℝ (Fin d), Real.fourierChar (-⟪u, p⟫_ℝ) • (𝓕⁻ φ) u) := by
    have h1 : (fun v : EuclideanSpace ℝ (Fin d) ↦
        Real.fourierChar (-⟪v, (2 * Real.pi)⁻¹ • p⟫_ℝ) • physFourierInv φ v) =
        fun v ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
          (Real.fourierChar (-⟪(2 * Real.pi)⁻¹ • v, p⟫_ℝ) • (𝓕⁻ φ) ((2 * Real.pi)⁻¹ • v)) := by
      ext v
      rw [physFourierInv_apply, smul_comm, inner_smul_right, inner_smul_left, starRingEnd_apply,
        star_trivial]
    rw [h1, integral_smul]
    congr 1
    have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
    simpa only [finrank_euclideanSpace_fin] using
      MeasureTheory.Measure.integral_comp_smul_of_nonneg
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
        (fun u ↦ Real.fourierChar (-⟪u, p⟫_ℝ) • (𝓕⁻ φ) u) (2 * Real.pi)⁻¹ (hR := hc)
  rw [hcomp, smul_smul, smul_smul, rpow_neg_half_sq_mul_inv_pow d, one_smul]
  rw [← Real.fourier_eq, ← SchwartzMap.fourier_coe]
  exact congrArg (fun f : 𝓢(EuclideanSpace ℝ (Fin d), H) ↦ f p)
    (FourierTransform.fourier_fourierInv_eq φ)

end PhysicsFourier

section DispersionsAndPlancherel

open MeasureTheory Real
open scoped FourierTransform LineDeriv InnerProductSpace SchwartzMap

variable {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Total $L^2$ normalization constant $N^2(\psi) = \int \|\psi(x)\|^2\,dx$
(`EPL_clean.tex:81, 85`). -/
noncomputable def normSqTotal (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), ‖ψ x‖ ^ 2

lemma normSqTotal_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normSqTotal ψ = ∫ x : EuclideanSpace ℝ (Fin d), ‖ψ x‖ ^ 2 := by rfl

/-- Unnormalized $j$-th coordinate second moment in position space:
$\int x_j^2 \|\psi(x)\|^2\,dx$. -/
noncomputable def posMomentSq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), x j ^ 2 * ‖ψ x‖ ^ 2

lemma posMomentSq_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    posMomentSq ψ j = ∫ x : EuclideanSpace ℝ (Fin d), x j ^ 2 * ‖ψ x‖ ^ 2 := by rfl

/-- Unnormalized radial second moment in position space: $\int \|x\|^2 \|\psi(x)\|^2\,dx$. -/
noncomputable def posDispersionSq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * ‖ψ x‖ ^ 2

lemma posDispersionSq_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    posDispersionSq ψ = ∫ x : EuclideanSpace ℝ (Fin d), ‖x‖ ^ 2 * ‖ψ x‖ ^ 2 := by rfl

/-- Unnormalized $j$-th coordinate second moment in momentum space:
$\int p_j^2 \|\varphi(p)\|^2\,dp$. -/
noncomputable def momMomentSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d), p j ^ 2 * ‖φ p‖ ^ 2

lemma momMomentSq_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    momMomentSq φ j = ∫ p : EuclideanSpace ℝ (Fin d), p j ^ 2 * ‖φ p‖ ^ 2 := by rfl

/-- Unnormalized radial second moment in momentum space:
$\int \|p\|^2 \|\varphi(p)\|^2\,dp$. -/
noncomputable def momDispersionSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d), ‖p‖ ^ 2 * ‖φ p‖ ^ 2

lemma momDispersionSq_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    momDispersionSq φ = ∫ p : EuclideanSpace ℝ (Fin d), ‖p‖ ^ 2 * ‖φ p‖ ^ 2 := by rfl

/-- Unnormalized $j$-th directional momentum-gradient dispersion:
$\int \|\partial_{e_j} \varphi(p)\|^2\,dp$. -/
noncomputable def momGradDispersionSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) : ℝ :=
  ∫ p : EuclideanSpace ℝ (Fin d), ‖∂_{EuclideanSpace.single j (1 : ℝ)} φ p‖ ^ 2

lemma momGradDispersionSq_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    momGradDispersionSq φ j =
      ∫ p : EuclideanSpace ℝ (Fin d), ‖∂_{EuclideanSpace.single j (1 : ℝ)} φ p‖ ^ 2 := by rfl

private lemma hasTemperateGrowth_coord (d : ℕ) (j : Fin d) :
    (fun x : EuclideanSpace ℝ (Fin d) ↦ x j).HasTemperateGrowth := by
  simpa only [EuclideanSpace.coe_proj] using
    (EuclideanSpace.proj j : StrongDual ℝ (EuclideanSpace ℝ (Fin d))).hasTemperateGrowth

private lemma norm_sq_smulLeftCLM_coord (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖(SchwartzMap.smulLeftCLM H (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ψ) x‖ ^ 2 =
      x j ^ 2 * ‖ψ x‖ ^ 2 := by
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord d j), norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs]

lemma integrable_norm_sq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2) :=
  (ψ.memLp 2).norm.integrable_sq

lemma integrable_coord_sq_mul_norm_sq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ x j ^ 2 * ‖ψ x‖ ^ 2) := by
  have h := integrable_norm_sq
    (SchwartzMap.smulLeftCLM H (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ψ)
  simpa only [norm_sq_smulLeftCLM_coord] using h

lemma integrable_norm_sq_mul_norm_sq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * ‖ψ x‖ ^ 2) := by
  have hsum : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * ‖ψ x‖ ^ 2) =
      fun x ↦ ∑ j : Fin d, x j ^ 2 * ‖ψ x‖ ^ 2 := by
    ext x
    rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  rw [hsum]
  exact MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦
    integrable_coord_sq_mul_norm_sq ψ j

private lemma posMomentSq_eq_normSqTotal_smulLeftCLM (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (j : Fin d) :
    posMomentSq ψ j =
      normSqTotal (SchwartzMap.smulLeftCLM H (fun y : EuclideanSpace ℝ (Fin d) ↦ y j) ψ) := by
  rw [posMomentSq_def, normSqTotal_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  exact (norm_sq_smulLeftCLM_coord ψ j x).symm

lemma normSqTotal_nonneg (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : 0 ≤ normSqTotal ψ :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma posMomentSq_nonneg (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    0 ≤ posMomentSq ψ j :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma posDispersionSq_nonneg (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : 0 ≤ posDispersionSq ψ :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma momMomentSq_nonneg (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    0 ≤ momMomentSq φ j :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma momDispersionSq_nonneg (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : 0 ≤ momDispersionSq φ :=
  integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

lemma momGradDispersionSq_nonneg (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    0 ≤ momGradDispersionSq φ j :=
  integral_nonneg fun _ ↦ sq_nonneg _

theorem normSqTotal_eq_zero_iff (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normSqTotal ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h0
    have h_ae : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) (integrable_norm_sq ψ)).mp h0
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2) := by fun_prop
    have hall := (Continuous.ae_eq_iff_eq volume hcont continuous_zero).mp h_ae
    ext x
    have hx := congrFun hall x
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx
    simpa only [zero_apply] using hx
  · rintro rfl
    simp [normSqTotal_def]

theorem normSqTotal_pos_iff (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    0 < normSqTotal ψ ↔ ψ ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm]
  simp only [ne_eq, normSqTotal_eq_zero_iff]
  exact and_iff_right (normSqTotal_nonneg ψ)

theorem posDispersionSq_eq_sum_posMomentSq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    posDispersionSq ψ = ∑ j : Fin d, posMomentSq ψ j := by
  simp only [posDispersionSq_def, posMomentSq_def, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul]
  exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    integrable_coord_sq_mul_norm_sq ψ j

theorem momDispersionSq_eq_sum_momMomentSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    momDispersionSq φ = ∑ j : Fin d, momMomentSq φ j := by
  simp only [momDispersionSq_def, momMomentSq_def, EuclideanSpace.real_norm_sq_eq,
    Finset.sum_mul]
  exact MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
    integrable_coord_sq_mul_norm_sq φ j

lemma posDispersionSq_fin2 (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), H)) :
    posDispersionSq ψ = posMomentSq ψ 0 + posMomentSq ψ 1 := by
  rw [posDispersionSq_eq_sum_posMomentSq, Fin.sum_univ_two]

lemma posDispersionSq_fin3 (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), H)) :
    posDispersionSq ψ = posMomentSq ψ 0 + posMomentSq ψ 1 + posMomentSq ψ 2 := by
  rw [posDispersionSq_eq_sum_posMomentSq, Fin.sum_univ_three]

/-- **Plancherel / Normalization Identity for Mathlib's `𝓕` (`EPL_clean.tex:81, 85`)**:
$\int \|(\mathcal{F}\psi)(\xi)\|^2\,d\xi = \int \|\psi(x)\|^2\,dx$. -/
theorem normSqTotal_fourier [CompleteSpace H] (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normSqTotal (𝓕 ψ) = normSqTotal ψ :=
  SchwartzMap.integral_norm_sq_fourier ψ

/-- **Plancherel / Normalization Identity for `physFourier` (`EPL_clean.tex:81, 85`)**:
$\int \|(\mathcal{F}_{\mathrm{phys}}\psi)(p)\|^2\,dp = \int \|\psi(x)\|^2\,dx$. -/
theorem normSqTotal_physFourier [CompleteSpace H] (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normSqTotal (physFourier ψ) = normSqTotal ψ := by
  rw [normSqTotal_def]
  have h1 : (fun p : EuclideanSpace ℝ (Fin d) ↦ ‖physFourier ψ p‖ ^ 2) =
      fun p ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 * ‖(𝓕 ψ) ((2 * Real.pi)⁻¹ • p)‖ ^ 2 := by
    ext p
    rw [physFourier_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [h1, integral_const_mul]
  have hc : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ := by positivity
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
    (fun u ↦ ‖(𝓕 ψ) u‖ ^ 2) (2 * Real.pi)⁻¹ (hR := hc)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul] at hcomp
  rw [hcomp]
  have hpow : ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 * ((2 * Real.pi)⁻¹ ^ d)⁻¹ = 1 := by
    have hpos : 0 < 2 * Real.pi := by positivity
    rw [← Real.rpow_natCast ((2 * Real.pi) ^ (-(d : ℝ) / 2)) 2, ← Real.rpow_mul hpos.le,
      show (-(d : ℝ) / 2) * (2 : ℕ) = -(d : ℝ) by norm_num,
      Real.rpow_neg hpos.le, Real.rpow_natCast, inv_pow, inv_inv,
      inv_mul_cancel₀ (pow_ne_zero d hpos.ne')]
  rw [← mul_assoc, hpow, one_mul]
  exact SchwartzMap.integral_norm_sq_fourier ψ

/-- **Plancherel Identity for `physFourierInv`**:
$\int \|(\mathcal{F}_{\mathrm{phys}}^{-1}\varphi)(x)\|^2\,dx = \int \|\varphi(p)\|^2\,dp$. -/
theorem normSqTotal_physFourierInv [CompleteSpace H] (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normSqTotal (physFourierInv φ) = normSqTotal φ := by
  conv_rhs => rw [← physFourier_physFourierInv φ]
  exact (normSqTotal_physFourier (physFourierInv φ)).symm

private lemma inner_single_one_eq_coord (x : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ = x j := by
  rw [EuclideanSpace.inner_single_right]
  simp

/-- Derivative of `physFourier ψ` in direction $e_j$:
$\partial_{e_j}(\mathcal{F}_{\mathrm{phys}}\psi) = -i\,\mathcal{F}_{\mathrm{phys}}(x_j \psi)$. -/
theorem lineDerivOp_physFourier (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    ∂_{EuclideanSpace.single j (1 : ℝ)} (physFourier ψ) =
      -Complex.I • physFourier (SchwartzMap.smulLeftCLM H (fun x ↦ x j) ψ) := by
  rw [physFourier_def, LineDeriv.lineDerivOp_smul,
    SchwartzMap.lineDerivOp_compCLMOfContinuousLinearEquiv ℂ
      (EuclideanSpace.single j (1 : ℝ)) (fourierScaleEquiv d) (𝓕 ψ),
    fourierScaleEquiv_apply, SchwartzMap.lineDerivOp_fourier_eq]
  ext p
  have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ⟪x, (2 * Real.pi)⁻¹ • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) =
      fun x ↦ (2 * Real.pi)⁻¹ * x j := by
    ext x
    rw [inner_smul_right, inner_single_one_eq_coord]
  have htemp : (fun x : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi)⁻¹ * x j).HasTemperateGrowth := by
    have : (fun x : EuclideanSpace ℝ (Fin d) ↦ x j).HasTemperateGrowth :=
      hasTemperateGrowth_coord d j
    fun_prop
  have heq : SchwartzMap.smulLeftCLM H
      (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪x, (2 * Real.pi)⁻¹ • EuclideanSpace.single j (1 : ℝ)⟫_ℝ) ψ =
      (2 * Real.pi)⁻¹ • SchwartzMap.smulLeftCLM H (fun x ↦ x j) ψ := by
    ext x
    rw [hinner, SchwartzMap.smulLeftCLM_apply_apply htemp, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord d j), mul_smul]
  rw [heq, FourierSMul.fourier_smul, FourierSMul.fourier_smul]
  simp only [smul_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_def, fourierScaleEquiv_apply, physFourier_apply]
  simp_rw [← Complex.coe_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2))]
  rw [← Complex.coe_smul ((2 * Real.pi)⁻¹), smul_smul, smul_smul, smul_smul]
  congr 1
  push_cast
  field_simp [Real.pi_ne_zero]

/-- Multiplication by position coordinate $x_j$ corresponds under `physFourier` to
$i\,\partial_{e_j}$:
$\mathcal{F}_{\mathrm{phys}}(x_j \psi) = i\,\partial_{e_j}(\mathcal{F}_{\mathrm{phys}}\psi)$. -/
theorem physFourier_coord_mul (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    physFourier (SchwartzMap.smulLeftCLM H (fun x ↦ x j) ψ) =
      Complex.I • ∂_{EuclideanSpace.single j (1 : ℝ)} (physFourier ψ) := by
  rw [lineDerivOp_physFourier, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]

/-- **Position-Space Multiplication via Momentum Gradient (`EPL_clean.tex:95`)**:
$x_j (\mathcal{F}_{\mathrm{phys}}^{-1}\varphi)(x) =
(\mathcal{F}_{\mathrm{phys}}^{-1}(i\,\partial_{e_j}\varphi))(x)$. -/
theorem physFourierInv_I_smul_lineDerivOp (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    physFourierInv (Complex.I • ∂_{EuclideanSpace.single j (1 : ℝ)} φ) =
      SchwartzMap.smulLeftCLM H (fun x ↦ x j) (physFourierInv φ) := by
  ext x
  rw [physFourierInv_smul, smul_apply, physFourierInv_apply, SchwartzMap.fourierInv_lineDerivOp_eq,
    smul_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord d j),
    physFourierInv_apply]
  have hinner : (fun p : EuclideanSpace ℝ (Fin d) ↦
      ⟪p, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) = fun p ↦ p j := by
    ext p
    exact inner_single_one_eq_coord p j
  have hinner_temp : (fun p : EuclideanSpace ℝ (Fin d) ↦
      ⟪p, EuclideanSpace.single j (1 : ℝ)⟫_ℝ).HasTemperateGrowth := by
    rw [hinner]
    exact hasTemperateGrowth_coord d j
  rw [SchwartzMap.smulLeftCLM_apply_apply hinner_temp, inner_smul_left, starRingEnd_apply,
    star_trivial, inner_single_one_eq_coord]
  simp_rw [← Complex.coe_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2))]
  rw [← Complex.coe_smul ((2 * Real.pi)⁻¹ * x j), ← Complex.coe_smul (x j),
    smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  calc Complex.I * (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        (-(2 * (Real.pi : ℂ) * Complex.I)) * (((2 * Real.pi)⁻¹ * x j : ℝ) : ℂ)
    _ = -(Complex.I * Complex.I) *
          ((2 * (Real.pi : ℂ)) * (((2 * Real.pi)⁻¹ * x j : ℝ) : ℂ)) *
          (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by ring
    _ = (x j : ℂ) * (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) := by
          rw [Complex.I_mul_I, neg_neg, one_mul]
          push_cast
          field_simp [Real.pi_ne_zero]

/-- **Position-to-Momentum-Gradient Identity for Mathlib's `𝓕` (`EPL_clean.tex:95`)**:
$\int x_j^2 \|\psi(x)\|^2\,dx = (2\pi)^{-2} \int \|\partial_{e_j}(\mathcal{F}\psi)(p)\|^2\,dp$. -/
theorem posMomentSq_eq_inv_two_pi_sq_mul_momGradDispersionSq_fourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    posMomentSq ψ j = (2 * Real.pi)⁻¹ ^ 2 * momGradDispersionSq (𝓕 ψ) j := by
  let g : 𝓢(EuclideanSpace ℝ (Fin d), H) :=
    SchwartzMap.smulLeftCLM H (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) ψ
  have hderiv : ∂_{EuclideanSpace.single j (1 : ℝ)} (𝓕 ψ) =
      -(2 * Real.pi * Complex.I) • 𝓕 g := by
    rw [SchwartzMap.lineDerivOp_fourier_eq]
    have hinner : (fun x : EuclideanSpace ℝ (Fin d) ↦
        ⟪x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) = fun x ↦ x j := by
      ext x
      exact inner_single_one_eq_coord x j
    rw [hinner, FourierSMul.fourier_smul]
  have hmom : momGradDispersionSq (𝓕 ψ) j = (2 * Real.pi) ^ 2 * normSqTotal (𝓕 g) := by
    rw [momGradDispersionSq_def, normSqTotal_def, hderiv]
    have hpt : (fun p : EuclideanSpace ℝ (Fin d) ↦
        ‖(-(2 * Real.pi * Complex.I) • 𝓕 g) p‖ ^ 2) =
        fun p ↦ (2 * Real.pi) ^ 2 * ‖(𝓕 g) p‖ ^ 2 := by
      ext p
      rw [smul_apply, norm_smul, norm_neg, norm_mul, Complex.norm_I, mul_one,
        Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg Real.pi_pos.le, mul_pow]
    rw [hpt, integral_const_mul]
  rw [hmom, normSqTotal_fourier, ← posMomentSq_eq_normSqTotal_smulLeftCLM]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp [hpi]

/-- Radial `EPL_clean.tex:95` identity for Mathlib's `𝓕`:
$\int \|x\|^2 \|\psi(x)\|^2\,dx =
(2\pi)^{-2} \sum_j \int \|\partial_{e_j}(\mathcal{F}\psi)(p)\|^2\,dp$. -/
theorem posDispersionSq_eq_inv_two_pi_sq_mul_sum_fourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    posDispersionSq ψ = (2 * Real.pi)⁻¹ ^ 2 * ∑ j : Fin d, momGradDispersionSq (𝓕 ψ) j := by
  rw [posDispersionSq_eq_sum_posMomentSq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact posMomentSq_eq_inv_two_pi_sq_mul_momGradDispersionSq_fourier ψ j

/-- **Position-to-Momentum-Gradient Identity for `physFourier` (`EPL_clean.tex:95`)**:
$\int x_j^2 \|\psi(x)\|^2\,dx =
\int \|\partial_{e_j}(\mathcal{F}_{\mathrm{phys}}\psi)(p)\|^2\,dp$. -/
theorem posMomentSq_eq_momGradDispersionSq_physFourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    posMomentSq ψ j = momGradDispersionSq (physFourier ψ) j := by
  rw [posMomentSq_eq_normSqTotal_smulLeftCLM,
    ← normSqTotal_physFourier (SchwartzMap.smulLeftCLM H (fun x ↦ x j) ψ),
    physFourier_coord_mul, normSqTotal_def, momGradDispersionSq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only
  rw [smul_apply, norm_smul, Complex.norm_I, one_mul]

/-- Radial `EPL_clean.tex:95` identity for `physFourier`:
$\int \|x\|^2 \|\psi(x)\|^2\,dx =
\sum_j \int \|\partial_{e_j}(\mathcal{F}_{\mathrm{phys}}\psi)(p)\|^2\,dp$. -/
theorem posDispersionSq_eq_sum_momGradDispersionSq_physFourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    posDispersionSq ψ = ∑ j : Fin d, momGradDispersionSq (physFourier ψ) j := by
  rw [posDispersionSq_eq_sum_posMomentSq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact posMomentSq_eq_momGradDispersionSq_physFourier ψ j

/-- Dual momentum-moment identity:
$\int p_j^2 \|(\mathcal{F}_{\mathrm{phys}}\psi)(p)\|^2\,dp =
\int \|\partial_{e_j} \psi(x)\|^2\,dx$. -/
theorem momMomentSq_physFourier_eq_posGradDispersionSq [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    momMomentSq (physFourier ψ) j =
      ∫ x : EuclideanSpace ℝ (Fin d), ‖∂_{EuclideanSpace.single j (1 : ℝ)} ψ x‖ ^ 2 := by
  have hderiv : physFourier (∂_{EuclideanSpace.single j (1 : ℝ)} ψ) =
      Complex.I • SchwartzMap.smulLeftCLM H (fun p ↦ p j) (physFourier ψ) := by
    ext p
    rw [physFourier_apply, SchwartzMap.fourier_lineDerivOp_eq, smul_apply, smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coord d j), physFourier_apply]
    have hinner : (fun u : EuclideanSpace ℝ (Fin d) ↦
        ⟪u, EuclideanSpace.single j (1 : ℝ)⟫_ℝ) = fun u ↦ u j := by
      ext u
      exact inner_single_one_eq_coord u j
    have hinner_temp : (fun u : EuclideanSpace ℝ (Fin d) ↦
        ⟪u, EuclideanSpace.single j (1 : ℝ)⟫_ℝ).HasTemperateGrowth := by
      rw [hinner]
      exact hasTemperateGrowth_coord d j
    rw [SchwartzMap.smulLeftCLM_apply_apply hinner_temp, inner_smul_left, starRingEnd_apply,
      star_trivial, inner_single_one_eq_coord]
    simp_rw [← Complex.coe_smul ((2 * Real.pi) ^ (-(d : ℝ) / 2))]
    rw [← Complex.coe_smul ((2 * Real.pi)⁻¹ * p j), ← Complex.coe_smul (p j),
      smul_smul, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    field_simp [Real.pi_ne_zero]
  have hnorm : normSqTotal (physFourier (∂_{EuclideanSpace.single j (1 : ℝ)} ψ)) =
      momMomentSq (physFourier ψ) j := by
    rw [hderiv, normSqTotal_def, momMomentSq_def]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    dsimp only
    rw [smul_apply, norm_smul, Complex.norm_I, one_mul, norm_sq_smulLeftCLM_coord]
  rw [← hnorm, normSqTotal_physFourier, normSqTotal_def]

/-- Normalized $j$-th position dispersion
$\Delta x_j^2 = \frac{1}{N^2}\int x_j^2 \|\psi(x)\|^2\,dx$. -/
noncomputable def normalizedPosMomentSq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) : ℝ :=
  posMomentSq ψ j / normSqTotal ψ

lemma normalizedPosMomentSq_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    normalizedPosMomentSq ψ j = posMomentSq ψ j / normSqTotal ψ := by rfl

/-- Normalized radial position dispersion
$\Delta r^2 = \frac{1}{N^2}\int \|r\|^2 \|\psi(r)\|^2\,dr$ (`EPL_clean.tex:73`). -/
noncomputable def normalizedPosDispersionSq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : ℝ :=
  posDispersionSq ψ / normSqTotal ψ

lemma normalizedPosDispersionSq_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normalizedPosDispersionSq ψ = posDispersionSq ψ / normSqTotal ψ := by rfl

lemma normalizedPosDispersionSq_fin2 (ψ : 𝓢(EuclideanSpace ℝ (Fin 2), H)) :
    normalizedPosDispersionSq ψ = normalizedPosMomentSq ψ 0 + normalizedPosMomentSq ψ 1 := by
  simp only [normalizedPosDispersionSq_def, normalizedPosMomentSq_def, posDispersionSq_fin2,
    add_div]

lemma normalizedPosDispersionSq_fin3 (ψ : 𝓢(EuclideanSpace ℝ (Fin 3), H)) :
    normalizedPosDispersionSq ψ =
      normalizedPosMomentSq ψ 0 + normalizedPosMomentSq ψ 1 + normalizedPosMomentSq ψ 2 := by
  simp only [normalizedPosDispersionSq_def, normalizedPosMomentSq_def, posDispersionSq_fin3,
    add_div]

/-- Normalized $j$-th momentum dispersion
$\Delta p_j^2 = \frac{1}{N^2}\int p_j^2 \|\varphi(p)\|^2\,dp$. -/
noncomputable def normalizedMomMomentSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) : ℝ :=
  momMomentSq φ j / normSqTotal φ

lemma normalizedMomMomentSq_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    normalizedMomMomentSq φ j = momMomentSq φ j / normSqTotal φ := by rfl

/-- Normalized radial momentum dispersion
$\Delta p^2 = \frac{1}{N^2}\int \|p\|^2 \|\varphi(p)\|^2\,dp$ (`EPL_clean.tex:76, 91`). -/
noncomputable def normalizedMomDispersionSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : ℝ :=
  momDispersionSq φ / normSqTotal φ

lemma normalizedMomDispersionSq_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normalizedMomDispersionSq φ = momDispersionSq φ / normSqTotal φ := by rfl

/-- Normalized $j$-th momentum-gradient dispersion
$\frac{1}{N^2}\int \|\partial_{e_j}\varphi(p)\|^2\,dp$. -/
noncomputable def normalizedMomGradDispersionSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (j : Fin d) : ℝ :=
  momGradDispersionSq φ j / normSqTotal φ

lemma normalizedMomGradDispersionSq_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) (j : Fin d) :
    normalizedMomGradDispersionSq φ j = momGradDispersionSq φ j / normSqTotal φ := by rfl

theorem normalizedPosDispersionSq_eq_sum_physFourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normalizedPosDispersionSq ψ =
      ∑ j : Fin d, normalizedMomGradDispersionSq (physFourier ψ) j := by
  simp only [normalizedPosDispersionSq_def, normalizedMomGradDispersionSq_def,
    normSqTotal_physFourier, posDispersionSq_eq_sum_momGradDispersionSq_physFourier,
    Finset.sum_div]

theorem normalizedPosDispersionSq_eq_inv_two_pi_sq_mul_sum_fourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normalizedPosDispersionSq ψ =
      (2 * Real.pi)⁻¹ ^ 2 * ∑ j : Fin d, normalizedMomGradDispersionSq (𝓕 ψ) j := by
  simp only [normalizedPosDispersionSq_def, normalizedMomGradDispersionSq_def, normSqTotal_fourier,
    posDispersionSq_eq_inv_two_pi_sq_mul_sum_fourier, Finset.sum_div, mul_div_assoc',
    Finset.mul_sum]

theorem normalizedMomDispersionSq_physFourier [CompleteSpace H]
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    normalizedMomDispersionSq (physFourier ψ) =
      momDispersionSq (physFourier ψ) / normSqTotal ψ := by
  rw [normalizedMomDispersionSq_def, normSqTotal_physFourier]

theorem normSqTotal_mul_normalizedPosDispersionSq
    {ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)} (hN : 0 < normSqTotal ψ) :
    normSqTotal ψ * normalizedPosDispersionSq ψ = posDispersionSq ψ := by
  rw [normalizedPosDispersionSq_def, mul_div_cancel₀ _ hN.ne']

theorem normSqTotal_mul_normalizedMomDispersionSq
    {φ : 𝓢(EuclideanSpace ℝ (Fin d), H)} (hN : 0 < normSqTotal φ) :
    normSqTotal φ * normalizedMomDispersionSq φ = momDispersionSq φ := by
  rw [normalizedMomDispersionSq_def, mul_div_cancel₀ _ hN.ne']

/-- Mean position $\langle \boldsymbol{r} \rangle =
\frac{1}{N^2}\int \boldsymbol{r}\,\|\psi(\boldsymbol{r})\|^2\,d^d r$ (`EPL_clean.tex:73`). -/
noncomputable def meanPos (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : EuclideanSpace ℝ (Fin d) :=
  (normSqTotal ψ)⁻¹ • ∫ x : EuclideanSpace ℝ (Fin d), ‖ψ x‖ ^ 2 • x

lemma meanPos_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    meanPos ψ = (normSqTotal ψ)⁻¹ • ∫ x : EuclideanSpace ℝ (Fin d), ‖ψ x‖ ^ 2 • x := by rfl

/-- Centered position dispersion
$\Delta r^2 = \frac{1}{N^2}\int \|\boldsymbol{r} - \langle \boldsymbol{r} \rangle\|^2
\|\psi(\boldsymbol{r})\|^2\,d^d r$ (`EPL_clean.tex:73`). -/
noncomputable def centeredPosDispersionSq (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin d), ‖x - meanPos ψ‖ ^ 2 * ‖ψ x‖ ^ 2) / normSqTotal ψ

lemma centeredPosDispersionSq_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    centeredPosDispersionSq ψ =
      (∫ x : EuclideanSpace ℝ (Fin d), ‖x - meanPos ψ‖ ^ 2 * ‖ψ x‖ ^ 2) /
        normSqTotal ψ := by rfl

/-- Mean momentum $\langle \boldsymbol{p} \rangle =
\frac{1}{N^2}\int \boldsymbol{p}\,\|\varphi(\boldsymbol{p})\|^2\,d^d p$ (`EPL_clean.tex:76`). -/
noncomputable def meanMom (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : EuclideanSpace ℝ (Fin d) :=
  (normSqTotal φ)⁻¹ • ∫ p : EuclideanSpace ℝ (Fin d), ‖φ p‖ ^ 2 • p

lemma meanMom_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    meanMom φ = (normSqTotal φ)⁻¹ • ∫ p : EuclideanSpace ℝ (Fin d), ‖φ p‖ ^ 2 • p := by rfl

/-- Centered momentum dispersion
$\Delta p^2 = \frac{1}{N^2}\int \|\boldsymbol{p} - \langle \boldsymbol{p} \rangle\|^2
\|\varphi(\boldsymbol{p})\|^2\,d^d p$ (`EPL_clean.tex:76`). -/
noncomputable def centeredMomDispersionSq (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) : ℝ :=
  (∫ p : EuclideanSpace ℝ (Fin d), ‖p - meanMom φ‖ ^ 2 * ‖φ p‖ ^ 2) / normSqTotal φ

lemma centeredMomDispersionSq_def (φ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    centeredMomDispersionSq φ =
      (∫ p : EuclideanSpace ℝ (Fin d), ‖p - meanMom φ‖ ^ 2 * ‖φ p‖ ^ 2) /
        normSqTotal φ := by rfl

/-- When $\langle \boldsymbol{r} \rangle = 0$, the centered position dispersion reduces to
`normalizedPosDispersionSq`. -/
lemma centeredPosDispersionSq_eq_normalized_of_meanPos_eq_zero
    {ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)} (hmean : meanPos ψ = 0) :
    centeredPosDispersionSq ψ = normalizedPosDispersionSq ψ := by
  simp only [centeredPosDispersionSq_def, hmean, sub_zero, posDispersionSq_def,
    normalizedPosDispersionSq_def]

/-- When $\langle \boldsymbol{p} \rangle = 0$, the centered momentum dispersion reduces to
`normalizedMomDispersionSq`. -/
lemma centeredMomDispersionSq_eq_normalized_of_meanMom_eq_zero
    {φ : 𝓢(EuclideanSpace ℝ (Fin d), H)} (hmean : meanMom φ = 0) :
    centeredMomDispersionSq φ = normalizedMomDispersionSq φ := by
  simp only [centeredMomDispersionSq_def, hmean, sub_zero, momDispersionSq_def,
    normalizedMomDispersionSq_def]

/-- Integrability of the first spatial moment integrand `x ↦ ‖ψ x‖ ^ 2 • x`. -/
lemma integrable_norm_sq_smul (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2 • x) := by
  have hle : ∀ x : EuclideanSpace ℝ (Fin d),
      ‖‖ψ x‖ ^ 2 • x‖ ≤ SchwartzMap.seminorm ℝ 0 0 ψ * (‖x‖ ^ 1 * ‖ψ x‖) := by
    intro x
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), pow_one, sq]
    calc ‖ψ x‖ * ‖ψ x‖ * ‖x‖
      _ = ‖ψ x‖ * (‖x‖ * ‖ψ x‖) := by ring
      _ ≤ SchwartzMap.seminorm ℝ 0 0 ψ * (‖x‖ * ‖ψ x‖) := by
        gcongr
        exact SchwartzMap.norm_le_seminorm ℝ ψ x
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ x‖ ^ 2 • x) := by fun_prop
  exact ((ψ.integrable_pow_mul volume 1).const_mul (SchwartzMap.seminorm ℝ 0 0 ψ)).mono
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
      exact hle x)

/-- Spatial translation $\psi_a(x) = \psi(x + a)$ preserves $N^2 = \int \|\psi(x)\|^2\,dx$. -/
theorem normSqTotal_compSubConstCLM (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (a : EuclideanSpace ℝ (Fin d)) :
    normSqTotal (SchwartzMap.compSubConstCLM ℝ (-a) ψ) = normSqTotal ψ := by
  simp only [normSqTotal_def, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
  exact MeasureTheory.integral_add_right_eq_self (fun x ↦ ‖ψ x‖ ^ 2) a

/-- Spatial translation $\psi_a(x) = \psi(x + a)$ leaves the momentum-space probability density
$\|\mathcal{F}_{\mathrm{phys}}\psi_a(p)\|^2$ invariant (`EPL_clean.tex:83`). -/
theorem norm_physFourier_compSubConstCLM (ψ : 𝓢(EuclideanSpace ℝ (Fin d), H))
    (a p : EuclideanSpace ℝ (Fin d)) :
    ‖physFourier (SchwartzMap.compSubConstCLM ℝ (-a) ψ) p‖ = ‖physFourier ψ p‖ := by
  have hshift : physFourier (SchwartzMap.compSubConstCLM ℝ (-a) ψ) p =
      Complex.exp (Complex.I * (⟪a, p⟫_ℝ : ℂ)) • physFourier ψ p := by
    rw [physFourier_eq_integral, physFourier_eq_integral]
    have hint : ∫ x : EuclideanSpace ℝ (Fin d),
        Complex.exp (-Complex.I * (⟪x, p⟫_ℝ : ℂ)) •
          (SchwartzMap.compSubConstCLM ℝ (-a) ψ) x =
        Complex.exp (Complex.I * (⟪a, p⟫_ℝ : ℂ)) •
          ∫ y : EuclideanSpace ℝ (Fin d),
            Complex.exp (-Complex.I * (⟪y, p⟫_ℝ : ℂ)) • ψ y := by
      have hsub : (fun x : EuclideanSpace ℝ (Fin d) ↦
          Complex.exp (-Complex.I * (⟪x, p⟫_ℝ : ℂ)) •
            (SchwartzMap.compSubConstCLM ℝ (-a) ψ) x) =
          fun x ↦ Complex.exp (Complex.I * (⟪a, p⟫_ℝ : ℂ)) •
            (Complex.exp (-Complex.I * (⟪x + a, p⟫_ℝ : ℂ)) • ψ (x + a)) := by
        ext x
        rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, smul_smul, ← Complex.exp_add,
          inner_add_left]
        congr 2
        push_cast
        ring
      rw [hsub, integral_smul]
      congr 1
      exact MeasureTheory.integral_add_right_eq_self
        (fun y ↦ Complex.exp (-Complex.I * (⟪y, p⟫_ℝ : ℂ)) • ψ y) a
    rw [hint, smul_comm]
  rw [hshift, norm_smul, show Complex.I * (⟪a, p⟫_ℝ : ℂ) = ((⟪a, p⟫_ℝ : ℝ) : ℂ) * Complex.I by
      ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Translating a nonzero Schwartz wavefunction by `meanPos ψ` centers its mean position at `0`
while setting its uncentered radial dispersion equal to `centeredPosDispersionSq ψ`
(`EPL_clean.tex:83`). -/
theorem meanPos_and_dispersion_compSubConstCLM_meanPos
    {ψ : 𝓢(EuclideanSpace ℝ (Fin d), H)} (hN : 0 < normSqTotal ψ) :
    meanPos (SchwartzMap.compSubConstCLM ℝ (-meanPos ψ) ψ) = 0 ∧
      normalizedPosDispersionSq (SchwartzMap.compSubConstCLM ℝ (-meanPos ψ) ψ) =
        centeredPosDispersionSq ψ := by
  set a := meanPos ψ
  set ψ' := SchwartzMap.compSubConstCLM ℝ (-a) ψ
  have hnorm : normSqTotal ψ' = normSqTotal ψ := normSqTotal_compSubConstCLM ψ a
  have hmean : meanPos ψ' = 0 := by
    rw [meanPos_def, hnorm]
    have hshift : ∫ x : EuclideanSpace ℝ (Fin d), ‖ψ' x‖ ^ 2 • x =
        (∫ y : EuclideanSpace ℝ (Fin d), ‖ψ y‖ ^ 2 • y) - normSqTotal ψ • a := by
      have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖ψ' x‖ ^ 2 • x) =
          fun x ↦ ‖ψ (x + a)‖ ^ 2 • ((x + a) - a) := by
        ext x
        simp only [ψ', SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_sub_cancel_right]
      rw [h1, MeasureTheory.integral_add_right_eq_self (fun y ↦ ‖ψ y‖ ^ 2 • (y - a)) a]
      have h2 : (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖ψ y‖ ^ 2 • (y - a)) =
          fun y ↦ ‖ψ y‖ ^ 2 • y - ‖ψ y‖ ^ 2 • a := by
        ext y
        simp [smul_sub]
      rw [h2, integral_sub (integrable_norm_sq_smul ψ)
        ((integrable_norm_sq ψ).smul_const a), integral_smul_const, ← normSqTotal_def]
    rw [hshift, smul_sub, smul_smul, inv_mul_cancel₀ hN.ne', one_smul]
    change meanPos ψ - a = 0
    exact sub_self a
  have hdisp : normalizedPosDispersionSq ψ' = centeredPosDispersionSq ψ := by
    rw [normalizedPosDispersionSq_def, hnorm, posDispersionSq_def, centeredPosDispersionSq_def]
    congr 1
    have h1 : (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2 * ‖ψ' x‖ ^ 2) =
        fun x ↦ ‖(x + a) - a‖ ^ 2 * ‖ψ (x + a)‖ ^ 2 := by
      ext x
      simp only [ψ', SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add, add_sub_cancel_right]
    rw [h1]
    exact MeasureTheory.integral_add_right_eq_self (fun y ↦ ‖y - a‖ ^ 2 * ‖ψ y‖ ^ 2) a
  exact ⟨hmean, hdisp⟩

end DispersionsAndPlancherel

end Papers.arxiv_2107_09342
