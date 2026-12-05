module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Petr N. Vabishchevich, "Some methods for solving equations
with an operator function and applications for problems with a fractional power
of an operator", arXiv:2105.10432 (2021-05-21), https://arxiv.org/abs/2105.10432.
Original paper copyright (c) 2021 Petr N. Vabishchevich, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2105_10432.GeneralEstimates

import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Exponential Products Approximation for Operator Functions

Formalization of the Exponential Products (EP) approximation method on finite-dimensional real
Hilbert spaces for `arXiv:2105.10432`, Section 3.3 (``–``, Theorem
``).

## Main declarations

- `Papers.arxiv_2105_10432.cfc_log_cfc`, `Papers.arxiv_2105_10432.cfc_inv_eq_exp_neg_log`:
  exponential-logarithmic identity $f^{-1}(A) = \exp(-\log(f(A)))$.
- `Papers.arxiv_2105_10432.epLogApproxFun`, `Papers.arxiv_2105_10432.epLogApproxOp`,
  `Papers.arxiv_2105_10432.epApproxFun`, `Papers.arxiv_2105_10432.epApproxOp`,
  `Papers.arxiv_2105_10432.epLogApproxOp_eq_cfc`,
  `Papers.arxiv_2105_10432.epApproxOp_eq_exp_neg_epLogApproxOp`,
  `Papers.arxiv_2105_10432.epApproxOp_eq_cfc`: scalar and operator EP logarithmic and exponential
  approximations $s(\lambda), s(A), r(\lambda), r(A)$.
- `Papers.arxiv_2105_10432.smul_one_add_smul_nonneg_of_bounds`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_smul_one_add_smul_of_bounds`,
  `Papers.arxiv_2105_10432.spectrum_add_mul_pos_of_bounds`,
  `Papers.arxiv_2105_10432.add_mul_nonneg_and_pos_of_sub_bounds`: sharp positivity conditions
  ensuring $a_i I + b_i A \ge 0$ and $c_i I + d_i A > 0$ under $A \ge \delta I$, together with
  reconciliation of the printed minus-sign condition when coefficients are nonnegative.
- `Papers.arxiv_2105_10432.eq_exp_neg_mul_ringInverse_of_ode`,
  `Papers.arxiv_2105_10432.eq_exp_neg_mul_ringInverse_of_deriv`,
  `Papers.arxiv_2105_10432.epSeqSolution`, `Papers.arxiv_2105_10432.epSeqSolution_ode`,
  `Papers.arxiv_2105_10432.epSeqSolution_succ_zero`,
  `Papers.arxiv_2105_10432.epSeqSolution_last_one`,
  `Papers.arxiv_2105_10432.epSeq_last_eq_epApproxOp`,
  `Papers.arxiv_2105_10432.epSeq_last_eq_epApproxOp_of_deriv`:
  single-step ODE uniqueness and sequential Cauchy problem realization of the EP approximation.
- `Papers.arxiv_2105_10432.piecewiseCoeff`, `Papers.arxiv_2105_10432.epPiecewiseSolution`,
  `Papers.arxiv_2105_10432.continuousOn_epPiecewiseSolution`,
  `Papers.arxiv_2105_10432.hasDerivAt_epPiecewiseSolution`,
  `Papers.arxiv_2105_10432.hasDerivWithinAt_epPiecewiseSolution_Iic`,
  `Papers.arxiv_2105_10432.hasDerivAt_epPiecewiseSolution_nonbreakpoint`,
  `Papers.arxiv_2105_10432.eq_epApproxOp_of_piecewise_ode`,
  `Papers.arxiv_2105_10432.eq_epApproxOp_of_piecewise_ode_nonbreakpoint`: single Cauchy problem
  with piecewise constant coefficients on $(0, m]$, existence, left-derivative regularity at
  breakpoints, and uniqueness.
- `Papers.arxiv_2105_10432.epApproxFun_sub_inv_eq`,
  `Papers.arxiv_2105_10432.abs_epApproxFun_sub_inv_le`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_epApproxOp_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_epApproxOp_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_ep_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_ep_sub_exact_le_of_positivity`,
  `Papers.arxiv_2105_10432.ep_positivity_and_norm_approx_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_ep_sub_sol_le`,
  `Papers.arxiv_2105_10432.ep_positivity_and_norm_approx_sub_sol_le`: logarithmic relative error
  estimates and total EP approximation error estimates.

## Source correspondence

`apprOper.tex` (Section 3.3, `arXiv:2105.10432`):
- ``: `Papers.arxiv_2105_10432.cfc_inv_eq_exp_neg_log`.
- ``: `Papers.arxiv_2105_10432.epLogApproxFun`,
  `Papers.arxiv_2105_10432.epLogApproxOp`, `Papers.arxiv_2105_10432.epLogApproxOp_eq_cfc`.
- ``: `Papers.arxiv_2105_10432.smul_one_add_smul_nonneg_of_bounds`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_smul_one_add_smul_of_bounds`,
  `Papers.arxiv_2105_10432.add_mul_nonneg_and_pos_of_sub_bounds`.
- ``: `Papers.arxiv_2105_10432.epApproxFun`, `Papers.arxiv_2105_10432.epApproxOp`,
  `Papers.arxiv_2105_10432.epApproxOp_eq_exp_neg_epLogApproxOp`,
  `Papers.arxiv_2105_10432.epApproxOp_eq_cfc`.
- ``–``: `Papers.arxiv_2105_10432.eq_exp_neg_mul_ringInverse_of_ode`,
  `Papers.arxiv_2105_10432.epSeqSolution`, `Papers.arxiv_2105_10432.epSeq_last_eq_epApproxOp`.
- ``–``: `Papers.arxiv_2105_10432.piecewiseCoeff`,
  `Papers.arxiv_2105_10432.epPiecewiseSolution`,
  `Papers.arxiv_2105_10432.eq_epApproxOp_of_piecewise_ode`.
- ``–``: `Papers.arxiv_2105_10432.epApproxFun_sub_inv_eq`,
  `Papers.arxiv_2105_10432.abs_epApproxFun_sub_inv_le`,
  `Papers.arxiv_2105_10432.weightedNorm_cfc_epApproxOp_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_epApproxOp_sub_exact_le`.
- ``–`` & Theorem ``:
  `Papers.arxiv_2105_10432.norm_approx_ep_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_ep_sub_exact_le_of_positivity`,
  `Papers.arxiv_2105_10432.ep_positivity_and_norm_approx_sub_exact_le`,
  `Papers.arxiv_2105_10432.norm_approx_ep_sub_sol_le`,
  `Papers.arxiv_2105_10432.ep_positivity_and_norm_approx_sub_sol_le`.

## Formalization Notes

`` prints $a_i - \delta b_i \ge 0, c_i - \delta d_i > 0$, which is violated by the
quadrature coefficients in Section 4.3 ($a_i = -\alpha w_i \delta < 0$,
$c_i - \delta d_i = \delta(1 - 2\theta_i) \le 0$ for $\theta_i \ge 1/2$); the sharp condition
ensuring $a_i I + b_i A \ge 0$ and $c_i I + d_i A > 0$ for $A \ge \delta I$ is
$b_i \ge 0, d_i \ge 0, a_i + \delta b_i \ge 0, c_i + \delta d_i > 0$. Note also that extreme
eigenvalues `minEigenvalue` and `maxEigenvalue` require the tacit assumption `[Nontrivial H]`,
and `norm_approx_ep_sub_exact_le_of_positivity` requires only the denominator bounds
$d_i \ge 0, c_i + \delta d_i > 0$ while `ep_positivity_and_norm_approx_sub_exact_le` bundles
all positivity hypotheses from `` and ``.
-/

@[expose] public section

open ContinuousLinearMap Filter InnerProductSpace Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_10432

section ExpLogRepresentation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Composition identity `CFC.log (cfc f A) = cfc (fun μ ↦ Real.log (f μ)) A` for a
self-adjoint operator `A` in finite dimension. -/
theorem cfc_log_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (f : ℝ → ℝ) :
    CFC.log (cfc f A) = cfc (fun μ ↦ Real.log (f μ)) A := by
  have hcont_f : ContinuousOn f (spectrum ℝ A) := (A.finite_spectrum ℝ).continuousOn f
  have hcont_log : ContinuousOn Real.log (f '' spectrum ℝ A) :=
    ((A.finite_spectrum ℝ).image f).continuousOn Real.log
  rw [CFC.log, ← cfc_comp' Real.log f A hcont_log hcont_f hA]

/-- Exponential-logarithmic inverse identity (``):
`cfc (fun μ ↦ (f μ)⁻¹) A = NormedSpace.exp (-(CFC.log (cfc f A)))` when `0 < f μ` on
`spectrum ℝ A`. -/
theorem cfc_inv_eq_exp_neg_log {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) {f : ℝ → ℝ}
    (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ) :
    cfc (fun μ ↦ (f μ)⁻¹) A = NormedSpace.exp (-(CFC.log (cfc f A))) := by
  rw [cfc_log_cfc hA f, ← cfc_neg (fun μ ↦ Real.log (f μ)) A,
    ← cfc_exp_eq_normedSpace_exp hA (fun μ ↦ -Real.log (f μ))]
  refine cfc_congr fun μ hμ ↦ ?_
  rw [Real.exp_neg, Real.exp_log (hf μ hμ)]

end ExpLogRepresentation

section EPDefinitionsAndCalculus

section ScalarDefs

/-- Scalar logarithmic EP approximant (``):
`s μ = a₀ + ∑ i, (a i + b i * μ) * (c i + d i * μ)⁻¹`. -/
noncomputable def epLogApproxFun {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) (μ : ℝ) : ℝ :=
  a₀ + ∑ i : Fin m, (a i + b i * μ) * (c i + d i * μ)⁻¹

/-- Definitional expansion of `Papers.arxiv_2105_10432.epLogApproxFun`. -/
theorem epLogApproxFun_def {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) (μ : ℝ) :
    epLogApproxFun a₀ a b c d μ =
      a₀ + ∑ i : Fin m, (a i + b i * μ) * (c i + d i * μ)⁻¹ :=
  rfl

/-- Scalar EP approximant (``):
`r μ = Real.exp (-(epLogApproxFun a₀ a b c d μ))`. -/
noncomputable def epApproxFun {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) (μ : ℝ) : ℝ :=
  Real.exp (-(epLogApproxFun a₀ a b c d μ))

/-- Definitional expansion of `Papers.arxiv_2105_10432.epApproxFun`. -/
theorem epApproxFun_def {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) (μ : ℝ) :
    epApproxFun a₀ a b c d μ = Real.exp (-(epLogApproxFun a₀ a b c d μ)) :=
  rfl

end ScalarDefs

section OperatorDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Operator logarithmic EP approximant (``):
`s(A) = a₀ • 1 + ∑ i, (a i • 1 + b i • A) * Ring.inverse (c i • 1 + d i • A)`. -/
noncomputable def epLogApproxOp {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) : H →L[ℝ] H :=
  a₀ • (1 : H →L[ℝ] H) +
    ∑ i : Fin m, (a i • (1 : H →L[ℝ] H) + b i • A) *
      Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A)

/-- Definitional expansion of `Papers.arxiv_2105_10432.epLogApproxOp`. -/
theorem epLogApproxOp_def {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) (A : H →L[ℝ] H) :
    epLogApproxOp a₀ a b c d A =
      a₀ • (1 : H →L[ℝ] H) +
        ∑ i : Fin m, (a i • (1 : H →L[ℝ] H) + b i • A) *
          Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A) :=
  rfl

/-- Operator EP approximant (``):
`r(A) = exp (-(∑ i, (a i • 1 + b i • A) * Ring.inverse (c i • 1 + d i • A))) * exp (-(a₀ • 1))`. -/
noncomputable def epApproxOp {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) : H →L[ℝ] H :=
  NormedSpace.exp (-(∑ i : Fin m, (a i • (1 : H →L[ℝ] H) + b i • A) *
    Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))) *
    NormedSpace.exp (-(a₀ • (1 : H →L[ℝ] H)))

/-- Definitional expansion of `Papers.arxiv_2105_10432.epApproxOp`. -/
theorem epApproxOp_def {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) (A : H →L[ℝ] H) :
    epApproxOp a₀ a b c d A =
      NormedSpace.exp (-(∑ i : Fin m, (a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))) *
        NormedSpace.exp (-(a₀ • (1 : H →L[ℝ] H))) :=
  rfl

private lemma commute_smul_one_left (c : ℝ) (T : H →L[ℝ] H) :
    Commute (c • (1 : H →L[ℝ] H)) T :=
  (Commute.one_left T).smul_left c

private lemma commute_smul_one_add_smul (A : H →L[ℝ] H) (p₁ q₁ p₂ q₂ : ℝ) :
    Commute (p₁ • (1 : H →L[ℝ] H) + q₁ • A) (p₂ • (1 : H →L[ℝ] H) + q₂ • A) := by
  refine Commute.add_left ?_ ?_
  · exact commute_smul_one_left p₁ _
  · refine Commute.add_right ?_ ?_
    · exact (commute_smul_one_left p₂ _).symm
    · exact ((Commute.refl A).smul_left q₁).smul_right q₂

private lemma commute_ringInverse_of_commute {T B : H →L[ℝ] H} (hT : IsUnit T)
    (hTB : Commute T B) :
    Commute (Ring.inverse T) B := by
  rw [Commute, SemiconjBy]
  calc
    Ring.inverse T * B = Ring.inverse T * B * (T * Ring.inverse T) := by
      rw [Ring.mul_inverse_cancel T hT, mul_one]
    _ = Ring.inverse T * (B * T) * Ring.inverse T := by simp only [mul_assoc]
    _ = Ring.inverse T * (T * B) * Ring.inverse T := by rw [hTB.symm.eq]
    _ = (Ring.inverse T * T) * B * Ring.inverse T := by simp only [mul_assoc]
    _ = B * Ring.inverse T := by rw [Ring.inverse_mul_cancel T hT, one_mul]

private lemma commute_epStepOp {A : H →L[ℝ] H} {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℝ}
    (hc₁ : IsUnit (c₁ • (1 : H →L[ℝ] H) + d₁ • A))
    (hc₂ : IsUnit (c₂ • (1 : H →L[ℝ] H) + d₂ • A)) :
    Commute
      ((a₁ • (1 : H →L[ℝ] H) + b₁ • A) * Ring.inverse (c₁ • (1 : H →L[ℝ] H) + d₁ • A))
      ((a₂ • (1 : H →L[ℝ] H) + b₂ • A) * Ring.inverse (c₂ • (1 : H →L[ℝ] H) + d₂ • A)) := by
  set S₁ : H →L[ℝ] H := a₁ • (1 : H →L[ℝ] H) + b₁ • A
  set T₁ : H →L[ℝ] H := c₁ • (1 : H →L[ℝ] H) + d₁ • A
  set S₂ : H →L[ℝ] H := a₂ • (1 : H →L[ℝ] H) + b₂ • A
  set T₂ : H →L[ℝ] H := c₂ • (1 : H →L[ℝ] H) + d₂ • A
  have hS₁S₂ : Commute S₁ S₂ := commute_smul_one_add_smul A a₁ b₁ a₂ b₂
  have hT₁S₂ : Commute T₁ S₂ := commute_smul_one_add_smul A c₁ d₁ a₂ b₂
  have hT₁T₂ : Commute T₁ T₂ := commute_smul_one_add_smul A c₁ d₁ c₂ d₂
  have hInv₁S₂ : Commute (Ring.inverse T₁) S₂ := commute_ringInverse_of_commute hc₁ hT₁S₂
  have hInv₁T₂ : Commute (Ring.inverse T₁) T₂ := commute_ringInverse_of_commute hc₁ hT₁T₂
  have hT₂S₁ : Commute T₂ S₁ := commute_smul_one_add_smul A c₂ d₂ a₁ b₁
  have hInv₂S₁ : Commute (Ring.inverse T₂) S₁ := commute_ringInverse_of_commute hc₂ hT₂S₁
  have hInv₁Inv₂ : Commute (Ring.inverse T₁) (Ring.inverse T₂) :=
    (commute_ringInverse_of_commute hc₂ hInv₁T₂.symm).symm
  exact (hS₁S₂.mul_right hInv₂S₁.symm).mul_left (hInv₁S₂.mul_right hInv₁Inv₂)

private lemma continuousOn_affine_spectrum (A : H →L[ℝ] H) (p q : ℝ) :
    ContinuousOn (fun μ ↦ p + q * μ) (spectrum ℝ A) :=
  continuousOn_const.add (continuousOn_const.mul continuousOn_id)

end OperatorDefs

section OperatorSpectralCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Grouping identity for `epApproxOp`:
`epApproxOp a₀ a b c d A = NormedSpace.exp (-(epLogApproxOp a₀ a b c d A))`. -/
theorem epApproxOp_eq_exp_neg_epLogApproxOp {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) :
    epApproxOp a₀ a b c d A = NormedSpace.exp (-(epLogApproxOp a₀ a b c d A)) := by
  let hrat : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  let S : H →L[ℝ] H :=
    ∑ i : Fin m, (a i • (1 : H →L[ℝ] H) + b i • A) *
      Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A)
  have hcomm : Commute (-S) (-(a₀ • (1 : H →L[ℝ] H))) :=
    (commute_smul_one_left a₀ S).symm.neg_left.neg_right
  rw [epApproxOp_def, epLogApproxOp_def]
  change NormedSpace.exp (-S) * NormedSpace.exp (-(a₀ • (1 : H →L[ℝ] H))) =
    NormedSpace.exp (-(a₀ • (1 : H →L[ℝ] H) + S))
  rw [neg_add, add_comm (-(a₀ • (1 : H →L[ℝ] H))) (-S), NormedSpace.exp_add_of_commute hcomm]

/-- Spectral representation of an affine operator pencil `p • 1 + q • A`. -/
private lemma cfc_smul_one_add_smul {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (p q : ℝ) :
    cfc (fun μ ↦ p + q * μ) A = p • (1 : H →L[ℝ] H) + q • A := by
  have h1 : ContinuousOn (fun _ : ℝ ↦ p) (spectrum ℝ A) := continuousOn_const
  have h2 : ContinuousOn (fun μ : ℝ ↦ q * μ) (spectrum ℝ A) :=
    continuousOn_const.mul continuousOn_id
  rw [cfc_add (R := ℝ) (f := fun _ : ℝ ↦ p) (g := fun μ : ℝ ↦ q * μ) (a := A) h1 h2,
    cfc_const p A, Algebra.algebraMap_eq_smul_one, cfc_const_mul_id q A hA]

private lemma isUnit_smul_one_add_smul_of_spectrum {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {p q : ℝ} (hpq : ∀ μ ∈ spectrum ℝ A, p + q * μ ≠ 0) :
    IsUnit (p • (1 : H →L[ℝ] H) + q • A) := by
  rw [← cfc_smul_one_add_smul hA p q]
  exact (isUnit_cfc_iff (fun μ ↦ p + q * μ) A (continuousOn_affine_spectrum A p q) hA).mpr hpq

private lemma ringInverse_smul_one_add_smul {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {p q : ℝ} (hpq : ∀ μ ∈ spectrum ℝ A, p + q * μ ≠ 0) :
    Ring.inverse (p • (1 : H →L[ℝ] H) + q • A) = cfc (fun μ ↦ (p + q * μ)⁻¹) A := by
  rw [← cfc_smul_one_add_smul hA p q]
  exact (cfc_inv (fun μ ↦ p + q * μ) A hpq (continuousOn_affine_spectrum A p q) hA).symm

/-- Spectral functional-calculus representation of the logarithmic EP approximant (``):
`epLogApproxOp a₀ a b c d A = cfc (epLogApproxFun a₀ a b c d) A` whenever `c i + d i * μ ≠ 0`
on `spectrum ℝ A`. -/
theorem epLogApproxOp_eq_cfc {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (a₀ : ℝ) (a b c d : Fin m → ℝ) (hc : ∀ i, ∀ μ ∈ spectrum ℝ A, c i + d i * μ ≠ 0) :
    epLogApproxOp a₀ a b c d A = cfc (epLogApproxFun a₀ a b c d) A := by
  have hterm : ∀ i : Fin m,
      (a i • (1 : H →L[ℝ] H) + b i • A) * Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A) =
        cfc (fun μ ↦ (a i + b i * μ) * (c i + d i * μ)⁻¹) A := fun i ↦ by
    rw [← cfc_smul_one_add_smul hA (a i) (b i), ringInverse_smul_one_add_smul hA (hc i),
      ← cfc_mul (fun μ ↦ a i + b i * μ) (fun μ ↦ (c i + d i * μ)⁻¹) A
        (continuousOn_affine_spectrum A (a i) (b i))
        ((continuousOn_affine_spectrum A (c i) (d i)).inv₀ (hc i))]
  have hcont_term : ∀ i : Fin m,
      ContinuousOn (fun μ ↦ (a i + b i * μ) * (c i + d i * μ)⁻¹) (spectrum ℝ A) := fun i ↦
    (continuousOn_affine_spectrum A (a i) (b i)).mul
      ((continuousOn_affine_spectrum A (c i) (d i)).inv₀ (hc i))
  have hsum :
      ∑ i : Fin m, (a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A) =
        cfc (fun μ ↦ ∑ i : Fin m, (a i + b i * μ) * (c i + d i * μ)⁻¹) A := by
    simp_rw [hterm]
    rw [← cfc_sum_univ (fun i μ ↦ (a i + b i * μ) * (c i + d i * μ)⁻¹) A hcont_term]
    exact cfc_congr fun μ _ ↦ Finset.sum_apply μ Finset.univ _
  have hcont_sum :
      ContinuousOn (fun μ ↦ ∑ i : Fin m, (a i + b i * μ) * (c i + d i * μ)⁻¹)
        (spectrum ℝ A) :=
    continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_term i
  rw [epLogApproxOp_def, hsum, ← Algebra.algebraMap_eq_smul_one,
    ← cfc_const_add a₀ _ A hcont_sum hA]
  rfl

/-- Spectral functional-calculus representation of the EP approximant (``):
`epApproxOp a₀ a b c d A = cfc (epApproxFun a₀ a b c d) A` whenever `c i + d i * μ ≠ 0`
on `spectrum ℝ A`. -/
theorem epApproxOp_eq_cfc {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    (a₀ : ℝ) (a b c d : Fin m → ℝ) (hc : ∀ i, ∀ μ ∈ spectrum ℝ A, c i + d i * μ ≠ 0) :
    epApproxOp a₀ a b c d A = cfc (epApproxFun a₀ a b c d) A := by
  have hcont_term : ∀ i : Fin m,
      ContinuousOn (fun μ ↦ (a i + b i * μ) * (c i + d i * μ)⁻¹) (spectrum ℝ A) := fun i ↦
    (continuousOn_affine_spectrum A (a i) (b i)).mul
      ((continuousOn_affine_spectrum A (c i) (d i)).inv₀ (hc i))
  have hcont_log : ContinuousOn (epLogApproxFun a₀ a b c d) (spectrum ℝ A) :=
    continuousOn_const.add (continuousOn_finsetSum Finset.univ fun i _ ↦ hcont_term i)
  have hcont_neg : ContinuousOn (fun μ ↦ -(epLogApproxFun a₀ a b c d μ)) (spectrum ℝ A) :=
    hcont_log.neg
  have hcont_exp : ContinuousOn Real.exp ((fun μ ↦ -(epLogApproxFun a₀ a b c d μ)) ''
      spectrum ℝ A) :=
    Real.continuous_exp.continuousOn
  rw [epApproxOp_eq_exp_neg_epLogApproxOp, epLogApproxOp_eq_cfc hA a₀ a b c d hc,
    ← cfc_neg (epLogApproxFun a₀ a b c d) A,
    ← CFC.real_exp_eq_normedSpace_exp (cfc_predicate _ A),
    ← cfc_comp' Real.exp (fun μ ↦ -(epLogApproxFun a₀ a b c d μ)) A hcont_exp hcont_neg hA]
  rfl

end OperatorSpectralCalculus

section SharpPositivityBounds

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Sharp `` nonnegativity bound: for self-adjoint `A`, if `δ • 1 ≤ A`, `0 ≤ b`, and
`0 ≤ a + δ * b`, then `0 ≤ a • 1 + b • A`. -/
theorem smul_one_add_smul_nonneg_of_bounds {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {δ a b : ℝ} (hδA : δ • (1 : H →L[ℝ] H) ≤ A) (hb : 0 ≤ b) (hab : 0 ≤ a + δ * b) :
    0 ≤ a • (1 : H →L[ℝ] H) + b • A := by
  rw [← cfc_smul_one_add_smul hA a b]
  refine cfc_nonneg fun μ hμ ↦ ?_
  have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
  nlinarith

/-- Sharp `` strict positivity bound: for self-adjoint `A`, if `δ • 1 ≤ A`, `0 ≤ d`,
and `0 < c + δ * d`, then `IsStrictlyPositive (c • 1 + d • A)`. -/
theorem isStrictlyPositive_smul_one_add_smul_of_bounds {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {δ c d : ℝ} (hδA : δ • (1 : H →L[ℝ] H) ≤ A) (hd : 0 ≤ d) (hcd : 0 < c + δ * d) :
    IsStrictlyPositive (c • (1 : H →L[ℝ] H) + d • A) := by
  have hsa : IsSelfAdjoint (c • (1 : H →L[ℝ] H) + d • A) := by
    rw [← cfc_smul_one_add_smul hA c d]
    exact cfc_predicate _ A
  have hle : (c + δ * d) • (1 : H →L[ℝ] H) ≤ c • (1 : H →L[ℝ] H) + d • A := by
    have hnonneg : 0 ≤ (c • (1 : H →L[ℝ] H) + d • A) - (c + δ * d) • (1 : H →L[ℝ] H) := by
      have hdiff : (c • (1 : H →L[ℝ] H) + d • A) - (c + δ * d) • (1 : H →L[ℝ] H) =
          (-(δ * d)) • (1 : H →L[ℝ] H) + d • A := by
        ext x
        simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self]
        module
      rw [hdiff]
      exact smul_one_add_smul_nonneg_of_bounds hA hδA hd (by linarith)
    exact sub_nonneg.mp hnonneg
  exact isStrictlyPositive_of_smul_one_le hsa hcd hle

/-- Spectral nonvanishing from the sharp `` positivity conditions: if `δ • 1 ≤ A`,
`0 ≤ d`, and `0 < c + δ * d`, then `0 < c + d * μ` (hence `c + d * μ ≠ 0`) for every
`μ ∈ spectrum ℝ A`. -/
theorem spectrum_add_mul_pos_of_bounds {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {δ c d : ℝ} (hδA : δ • (1 : H →L[ℝ] H) ≤ A) (hd : 0 ≤ d) (hcd : 0 < c + δ * d) :
    ∀ μ ∈ spectrum ℝ A, 0 < c + d * μ := by
  intro μ hμ
  have hδμ : δ ≤ μ := (smul_one_le_iff_spectrum_subset_Ici hA).mp hδA hμ
  nlinarith

/-- Reconciliation of the printed minus-sign condition `` when coefficients are
nonnegative: if `0 < δ`, `0 ≤ b`, `0 ≤ d`, `0 ≤ a - δ * b`, and `0 < c - δ * d`, then
`0 ≤ a + δ * b` and `0 < c + δ * d`. -/
theorem add_mul_nonneg_and_pos_of_sub_bounds {δ a b c d : ℝ}
    (hδ : 0 < δ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hab : 0 ≤ a - δ * b) (hcd : 0 < c - δ * d) :
    0 ≤ a + δ * b ∧ 0 < c + δ * d :=
  ⟨by nlinarith, by nlinarith⟩

end SharpPositivityBounds

end EPDefinitionsAndCalculus

section SequentialCauchyProblems

section SeqDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit solution sequence `epSeqSolution` for the chained Cauchy problems
``–``. -/
noncomputable def epSeqSolution {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) (i : Fin m) (t : ℝ) : H :=
  let M : Fin m → (H →L[ℝ] H) := fun j ↦
    (a j • (1 : H →L[ℝ] H) + b j • A) * Ring.inverse (c j • (1 : H →L[ℝ] H) + d j • A)
  let P : H →L[ℝ] H := ∑ j : Fin m, if j.1 < i.1 then M j else 0
  NormedSpace.exp (-(t • M i)) (NormedSpace.exp (-P) (Real.exp (-a₀) • φ))

/-- Definitional expansion of `Papers.arxiv_2105_10432.epSeqSolution`. -/
theorem epSeqSolution_def {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) (i : Fin m) (t : ℝ) :
    epSeqSolution a₀ a b c d A φ i t =
      NormedSpace.exp (-(t • ((a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))))
        (NormedSpace.exp (-(∑ j : Fin m, if j.1 < i.1 then
          (a j • (1 : H →L[ℝ] H) + b j • A) * Ring.inverse (c j • (1 : H →L[ℝ] H) + d j • A)
          else 0)) (Real.exp (-a₀) • φ)) :=
  rfl

private noncomputable def epStepPrefix {m : ℕ} (a b c d : Fin m → ℝ) (A : H →L[ℝ] H)
    (k : ℕ) : H →L[ℝ] H :=
  ∑ j : Fin m, if j.1 < k then
    (a j • (1 : H →L[ℝ] H) + b j • A) * Ring.inverse (c j • (1 : H →L[ℝ] H) + d j • A)
  else 0

private lemma epStepPrefix_zero {m : ℕ} (a b c d : Fin m → ℝ) (A : H →L[ℝ] H) :
    epStepPrefix a b c d A 0 = 0 := by
  simp [epStepPrefix]

private lemma epStepPrefix_succ {m : ℕ} (a b c d : Fin m → ℝ) (A : H →L[ℝ] H)
    {k : ℕ} (hk : k < m) :
    epStepPrefix a b c d A (k + 1) =
      epStepPrefix a b c d A k +
        (a ⟨k, hk⟩ • (1 : H →L[ℝ] H) + b ⟨k, hk⟩ • A) *
          Ring.inverse (c ⟨k, hk⟩ • (1 : H →L[ℝ] H) + d ⟨k, hk⟩ • A) := by
  classical
  rw [epStepPrefix, epStepPrefix]
  set f : Fin m → (H →L[ℝ] H) := fun j ↦
    (a j • (1 : H →L[ℝ] H) + b j • A) * Ring.inverse (c j • (1 : H →L[ℝ] H) + d j • A)
  calc
    (∑ j : Fin m, if j.1 < k + 1 then f j else 0)
        = ∑ j : Fin m, ((if j.1 < k then f j else 0) + if j = ⟨k, hk⟩ then f j else 0) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hjk : j.1 < k
      · have hne : j ≠ ⟨k, hk⟩ := fun h ↦ by subst h; exact Nat.lt_irrefl _ hjk
        simp [hjk, Nat.lt_succ_of_lt hjk, hne]
      · by_cases hjeq : j = ⟨k, hk⟩
        · subst hjeq
          simp
        · have hjgt : ¬ j.1 < k + 1 := by
            intro hlt
            have hj_eq : j.1 = k := by omega
            exact hjeq (Fin.ext hj_eq)
          simp [hjk, hjeq, hjgt]
    _ = (∑ j : Fin m, if j.1 < k then f j else 0) + f ⟨k, hk⟩ := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp

private lemma epStepPrefix_self {m : ℕ} (a b c d : Fin m → ℝ) (A : H →L[ℝ] H) :
    epStepPrefix a b c d A m =
      ∑ j : Fin m, (a j • (1 : H →L[ℝ] H) + b j • A) *
        Ring.inverse (c j • (1 : H →L[ℝ] H) + d j • A) := by
  rw [epStepPrefix]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [j.isLt]

private lemma commute_epStepPrefix_step {m : ℕ} {a b c d : Fin m → ℝ} {A : H →L[ℝ] H}
    (hc : ∀ i : Fin m, IsUnit (c i • (1 : H →L[ℝ] H) + d i • A)) (k : ℕ) (i : Fin m) :
    Commute
      ((a i • (1 : H →L[ℝ] H) + b i • A) * Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))
      (epStepPrefix a b c d A k) := by
  classical
  rw [epStepPrefix]
  refine Commute.sum_right _ _ _ fun j _ ↦ ?_
  split_ifs
  · exact commute_epStepOp (hc i) (hc j)
  · exact Commute.zero_right _

/-- Initial condition (``) of `epSeqSolution` at index `0` and `t = 0`. -/
@[simp]
theorem epSeqSolution_zero_zero {m : ℕ} (hm : 0 < m) (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) :
    epSeqSolution a₀ a b c d A φ ⟨0, hm⟩ 0 = Real.exp (-a₀) • φ := by
  simp [epSeqSolution_def]

private lemma constant_of_continuousOn_of_hasDerivAt_zero {a b : ℝ} (hab : a < b)
    {g : ℝ → H} (hcont : ContinuousOn g (Set.Icc a b))
    (hderiv : ∀ t ∈ Set.Ioo a b, HasDerivAt g 0 t) :
    g b = g a := by
  have hdiff : DifferentiableOn ℝ g (Set.Ioo a b) := fun t ht ↦
    (hderiv t ht).differentiableAt.differentiableWithinAt
  have hconst_oo : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, g x = g y := fun x hx y hy ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff
      (fun t ht ↦ (hderiv t ht).deriv) hx hy
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Set.Ioo a b := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
  have hlim_a : Tendsto g (𝓝[Set.Ioo a b] a) (𝓝 (g a)) :=
    (hcont.continuousWithinAt (Set.left_mem_Icc.mpr hab.le)).mono_left
      (nhdsWithin_mono a Set.Ioo_subset_Icc_self)
  have hlim_b : Tendsto g (𝓝[Set.Ioo a b] b) (𝓝 (g b)) :=
    (hcont.continuousWithinAt (Set.right_mem_Icc.mpr hab.le)).mono_left
      (nhdsWithin_mono b Set.Ioo_subset_Icc_self)
  have ha_ne : (𝓝[Set.Ioo a b] a).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hab.ne]; exact Set.left_mem_Icc.mpr hab.le)
  have hb_ne : (𝓝[Set.Ioo a b] b).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hab.ne]; exact Set.right_mem_Icc.mpr hab.le)
  have hga : g a = g m :=
    tendsto_nhds_unique hlim_a
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hconst_oo t ht m hm).symm))
  have hgb : g b = g m :=
    tendsto_nhds_unique hlim_b
      (tendsto_const_nhds.congr'
        (eventually_nhdsWithin_of_forall fun t ht ↦ (hconst_oo t ht m hm).symm))
  exact hgb.trans hga.symm

end SeqDefinitions

section SeqAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Single-step linear ODE uniqueness (``): if `c₀ • 1 + d₀ • A` is a unit,
`w` is continuous on `[0, 1]`, and `(c₀ • 1 + d₀ • A) w' + (a₀' • 1 + b₀' • A) (w t) = 0` on
`(0, 1)`, then
`w 1 = NormedSpace.exp (-((a₀' • 1 + b₀' • A) * Ring.inverse (c₀ • 1 + d₀ • A))) (w 0)`. -/
theorem eq_exp_neg_mul_ringInverse_of_ode {A : H →L[ℝ] H} {a₀' b₀' c₀ d₀ : ℝ}
    (hc : IsUnit (c₀ • (1 : H →L[ℝ] H) + d₀ • A))
    {w : ℝ → H} (hw_cont : ContinuousOn w (Set.Icc 0 1))
    (hw_ode : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ w', HasDerivAt w w' t ∧
      (c₀ • (1 : H →L[ℝ] H) + d₀ • A) w' +
        (a₀' • (1 : H →L[ℝ] H) + b₀' • A) (w t) = 0) :
    w 1 = NormedSpace.exp (-((a₀' • (1 : H →L[ℝ] H) + b₀' • A) *
      Ring.inverse (c₀ • (1 : H →L[ℝ] H) + d₀ • A))) (w 0) := by
  let hrat : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  set S : H →L[ℝ] H := a₀' • (1 : H →L[ℝ] H) + b₀' • A
  set T : H →L[ℝ] H := c₀ • (1 : H →L[ℝ] H) + d₀ • A
  set M : H →L[ℝ] H := S * Ring.inverse T
  let z : ℝ → H := fun t ↦ NormedSpace.exp (t • M) (w t)
  have hz_cont : ContinuousOn z (Set.Icc 0 1) := by
    have hexp_cont : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • M)) :=
      NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
    exact hexp_cont.continuousOn.clm_apply hw_cont
  have hz_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt z 0 t := by
    intro t ht
    obtain ⟨w', hw', hode⟩ := hw_ode t ht
    have hcomm : Commute (Ring.inverse T) S :=
      commute_ringInverse_of_commute hc (commute_smul_one_add_smul A c₀ d₀ a₀' b₀')
    have hM_eq : Ring.inverse T * S = M := hcomm.eq
    have hw'_eq : M (w t) + w' = 0 := by
      have h0 : Ring.inverse T (T w' + S (w t)) = 0 := by rw [hode, map_zero]
      rw [map_add, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
        Ring.inverse_mul_cancel T hc, one_apply_eq_self, hM_eq, add_comm] at h0
      exact h0
    have hexp_d : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
        (NormedSpace.exp (t • M) * M) t :=
      hasDerivAt_exp_smul_const M t
    have hclm := hexp_d.clm_apply hw'
    have hzero : (NormedSpace.exp (t • M) * M) (w t) + NormedSpace.exp (t • M) w' = 0 := by
      rw [mul_apply_eq_comp, ← map_add, hw'_eq, map_zero]
    exact hzero ▸ hclm
  have hz_eq : z 1 = z 0 := constant_of_continuousOn_of_hasDerivAt_zero zero_lt_one hz_cont hz_deriv
  dsimp only [z] at hz_eq
  rw [one_smul, zero_smul, NormedSpace.exp_zero, one_apply_eq_self] at hz_eq
  calc
    w 1 = (1 : H →L[ℝ] H) (w 1) := rfl
    _ = (NormedSpace.exp (-M) * NormedSpace.exp M) (w 1) := by
      rw [← NormedSpace.exp_add_of_commute (Commute.neg_left (Commute.refl M)),
        neg_add_cancel, NormedSpace.exp_zero]
    _ = NormedSpace.exp (-M) (NormedSpace.exp M (w 1)) := by rw [mul_apply_eq_comp]
    _ = NormedSpace.exp (-M) (w 0) := by rw [hz_eq]

/-- Single-step linear ODE uniqueness (``), `deriv` version on `(0, 1]`. -/
theorem eq_exp_neg_mul_ringInverse_of_deriv {A : H →L[ℝ] H} {a₀' b₀' c₀ d₀ : ℝ}
    (hc : IsUnit (c₀ • (1 : H →L[ℝ] H) + d₀ • A))
    {w : ℝ → H} (hw_cont : ContinuousOn w (Set.Icc 0 1))
    (hw_ode : ∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ w t ∧
      (c₀ • (1 : H →L[ℝ] H) + d₀ • A) (deriv w t) +
        (a₀' • (1 : H →L[ℝ] H) + b₀' • A) (w t) = 0) :
    w 1 = NormedSpace.exp (-((a₀' • (1 : H →L[ℝ] H) + b₀' • A) *
      Ring.inverse (c₀ • (1 : H →L[ℝ] H) + d₀ • A))) (w 0) :=
  eq_exp_neg_mul_ringInverse_of_ode hc hw_cont fun t ht ↦
    let h := hw_ode t (Set.Ioo_subset_Ioc_self ht)
    ⟨deriv w t, h.1.hasDerivAt, h.2⟩

/-- Continuity of each step solution `epSeqSolution ... i` on `ℝ`. -/
theorem continuous_epSeqSolution {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) (i : Fin m) :
    Continuous (epSeqSolution a₀ a b c d A φ i) := by
  let hrat : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  change Continuous fun t ↦ epSeqSolution a₀ a b c d A φ i t
  simp_rw [epSeqSolution_def]
  exact ((NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const).neg).clm_apply
    continuous_const)

/-- Exact derivative of `epSeqSolution ... i` at every `t : ℝ`. -/
theorem hasDerivAt_epSeqSolution {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) (i : Fin m) (t : ℝ) :
    HasDerivAt (epSeqSolution a₀ a b c d A φ i)
      (-(((a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))
        (epSeqSolution a₀ a b c d A φ i t))) t := by
  set M : H →L[ℝ] H :=
    (a i • (1 : H →L[ℝ] H) + b i • A) * Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A)
  set v₀ : H := NormedSpace.exp (-(epStepPrefix a b c d A i.1)) (Real.exp (-a₀) • φ)
  have hfun : epSeqSolution a₀ a b c d A φ i = fun s : ℝ ↦ NormedSpace.exp (s • (-M)) v₀ := by
    ext s
    simp only [epSeqSolution_def, smul_neg]
    rfl
  rw [hfun]
  have hexp := (hasDerivAt_exp_smul_const' (-M) t).clm_apply (hasDerivAt_const t v₀)
  simpa only [map_zero, add_zero, mul_apply_eq_comp, neg_mul, neg_apply,
    epSeqSolution_def, smul_neg] using hexp

/-- `epSeqSolution ... i` satisfies the step ODE (``) at every `t : ℝ`. -/
theorem epSeqSolution_ode {m : ℕ} {a₀ : ℝ} {a b c d : Fin m → ℝ} {A : H →L[ℝ] H}
    (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H) (i : Fin m) (t : ℝ) :
    (c i • (1 : H →L[ℝ] H) + d i • A) (deriv (epSeqSolution a₀ a b c d A φ i) t) +
      (a i • (1 : H →L[ℝ] H) + b i • A) (epSeqSolution a₀ a b c d A φ i t) = 0 := by
  set S : H →L[ℝ] H := a i • (1 : H →L[ℝ] H) + b i • A
  set T : H →L[ℝ] H := c i • (1 : H →L[ℝ] H) + d i • A
  rw [(hasDerivAt_epSeqSolution a₀ a b c d A φ i t).deriv, map_neg, ← mul_apply_eq_comp]
  have hTS : T * (S * Ring.inverse T) = S := by
    rw [← mul_assoc, (commute_smul_one_add_smul A (c i) (d i) (a i) (b i)).eq,
      mul_assoc, Ring.mul_inverse_cancel T (hc i), mul_one]
  rw [hTS, neg_add_cancel]

/-- Linking condition (``) for `epSeqSolution`:
`epSeqSolution ... ⟨i + 1, hi⟩ 0 = epSeqSolution ... ⟨i, _⟩ 1`. -/
theorem epSeqSolution_succ_zero {m : ℕ} (a₀ : ℝ) {a b c d : Fin m → ℝ} {A : H →L[ℝ] H}
    (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H)
    {i : ℕ} (hi : i + 1 < m) :
    epSeqSolution a₀ a b c d A φ ⟨i + 1, hi⟩ 0 =
      epSeqSolution a₀ a b c d A φ ⟨i, Nat.lt_of_succ_lt hi⟩ 1 := by
  let hrat : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hi' : i < m := Nat.lt_of_succ_lt hi
  set M_i1 : H →L[ℝ] H :=
    (a ⟨i + 1, hi⟩ • (1 : H →L[ℝ] H) + b ⟨i + 1, hi⟩ • A) *
      Ring.inverse (c ⟨i + 1, hi⟩ • (1 : H →L[ℝ] H) + d ⟨i + 1, hi⟩ • A)
  set M_i : H →L[ℝ] H :=
    (a ⟨i, hi'⟩ • (1 : H →L[ℝ] H) + b ⟨i, hi'⟩ • A) *
      Ring.inverse (c ⟨i, hi'⟩ • (1 : H →L[ℝ] H) + d ⟨i, hi'⟩ • A)
  have hcomm : Commute (-M_i) (-(epStepPrefix a b c d A i)) :=
    (commute_epStepPrefix_step hc i ⟨i, hi'⟩).neg_left.neg_right
  change NormedSpace.exp (-(0 • M_i1))
      (NormedSpace.exp (-(epStepPrefix a b c d A (i + 1))) (Real.exp (-a₀) • φ)) =
    NormedSpace.exp (-(1 • M_i))
      (NormedSpace.exp (-(epStepPrefix a b c d A i)) (Real.exp (-a₀) • φ))
  rw [zero_smul, neg_zero, NormedSpace.exp_zero, one_apply_eq_self, one_smul,
    epStepPrefix_succ a b c d A hi', neg_add, add_comm (-(epStepPrefix a b c d A i)) (-M_i),
    NormedSpace.exp_add_of_commute hcomm, mul_apply_eq_comp]

/-- Final value (``) of `epSeqSolution` at step `m - 1` and `t = 1`. -/
theorem epSeqSolution_last_one {m : ℕ} (hm : 0 < m) (a₀ : ℝ) {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H) :
    epSeqSolution a₀ a b c d A φ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1 =
      epApproxOp a₀ a b c d A φ := by
  let hrat : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hm1 : m - 1 < m := Nat.sub_lt hm zero_lt_one
  set M_last : H →L[ℝ] H :=
    (a ⟨m - 1, hm1⟩ • (1 : H →L[ℝ] H) + b ⟨m - 1, hm1⟩ • A) *
      Ring.inverse (c ⟨m - 1, hm1⟩ • (1 : H →L[ℝ] H) + d ⟨m - 1, hm1⟩ • A)
  have hcomm : Commute (-M_last) (-(epStepPrefix a b c d A (m - 1))) :=
    (commute_epStepPrefix_step hc (m - 1) ⟨m - 1, hm1⟩).neg_left.neg_right
  have hexp_a0 : Real.exp (-a₀) • φ = NormedSpace.exp (-(a₀ • (1 : H →L[ℝ] H))) φ := by
    rw [← neg_smul, NormedSpace.exp_real_smul_one, smul_apply, one_apply_eq_self]
  change NormedSpace.exp (-(1 • M_last))
      (NormedSpace.exp (-(epStepPrefix a b c d A (m - 1))) (Real.exp (-a₀) • φ)) =
    epApproxOp a₀ a b c d A φ
  rw [one_smul, ← mul_apply_eq_comp, ← NormedSpace.exp_add_of_commute hcomm,
    ← neg_add, add_comm M_last, ← epStepPrefix_succ a b c d A hm1,
    Nat.sub_add_cancel hm, epStepPrefix_self, hexp_a0, ← mul_apply_eq_comp, epApproxOp_def]

/-- Uniqueness for the chained sequential Cauchy problems (``–``):
any sequence `wSeq : Fin m → ℝ → H` solving the initial, linking, and ODE conditions satisfies
`wSeq ⟨m - 1, _⟩ 1 = epApproxOp a₀ a b c d A φ`. -/
theorem epSeq_last_eq_epApproxOp {m : ℕ} (hm : 0 < m) {a₀ : ℝ} {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ i : Fin m, IsUnit (c i • (1 : H →L[ℝ] H) + d i • A))
    {φ : H} {wSeq : Fin m → ℝ → H}
    (hw0 : wSeq ⟨0, hm⟩ 0 = Real.exp (-a₀) • φ)
    (hlink : ∀ (i : ℕ) (hi : i + 1 < m),
      wSeq ⟨i + 1, hi⟩ 0 = wSeq ⟨i, Nat.lt_of_succ_lt hi⟩ 1)
    (hcont : ∀ i : Fin m, ContinuousOn (wSeq i) (Set.Icc 0 1))
    (hode : ∀ i : Fin m, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ w', HasDerivAt (wSeq i) w' t ∧
      (c i • (1 : H →L[ℝ] H) + d i • A) w' + (a i • (1 : H →L[ℝ] H) + b i • A) (wSeq i t) = 0) :
    wSeq ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1 = epApproxOp a₀ a b c d A φ := by
  have hstep : ∀ (k : ℕ) (hk : k < m),
      wSeq ⟨k, hk⟩ 1 = epSeqSolution a₀ a b c d A φ ⟨k, hk⟩ 1 := by
    intro k
    induction k with
    | zero =>
      intro hk
      set M₀ : H →L[ℝ] H :=
        (a ⟨0, hk⟩ • (1 : H →L[ℝ] H) + b ⟨0, hk⟩ • A) *
          Ring.inverse (c ⟨0, hk⟩ • (1 : H →L[ℝ] H) + d ⟨0, hk⟩ • A)
      rw [eq_exp_neg_mul_ringInverse_of_ode (hc ⟨0, hk⟩) (hcont ⟨0, hk⟩) (hode ⟨0, hk⟩), hw0]
      change NormedSpace.exp (-M₀) (Real.exp (-a₀) • φ) =
        NormedSpace.exp (-(1 • M₀)) (NormedSpace.exp (-(epStepPrefix a b c d A 0))
          (Real.exp (-a₀) • φ))
      rw [epStepPrefix_zero, neg_zero, NormedSpace.exp_zero, one_apply_eq_self, one_smul]
    | succ k ih =>
      intro hk
      have hk' : k < m := Nat.lt_of_succ_lt hk
      set Mk1 : H →L[ℝ] H :=
        (a ⟨k + 1, hk⟩ • (1 : H →L[ℝ] H) + b ⟨k + 1, hk⟩ • A) *
          Ring.inverse (c ⟨k + 1, hk⟩ • (1 : H →L[ℝ] H) + d ⟨k + 1, hk⟩ • A)
      rw [eq_exp_neg_mul_ringInverse_of_ode (hc ⟨k + 1, hk⟩) (hcont ⟨k + 1, hk⟩)
          (hode ⟨k + 1, hk⟩), hlink k hk, ih hk',
        ← epSeqSolution_succ_zero a₀ hc φ hk]
      change NormedSpace.exp (-Mk1) (epSeqSolution a₀ a b c d A φ ⟨k + 1, hk⟩ 0) =
        NormedSpace.exp (-(1 • Mk1))
          (NormedSpace.exp (-(epStepPrefix a b c d A (k + 1))) (Real.exp (-a₀) • φ))
      simp only [epSeqSolution_def, zero_smul, neg_zero, NormedSpace.exp_zero,
        one_apply_eq_self, one_smul]
      rfl
  rw [hstep (m - 1) (Nat.sub_lt hm zero_lt_one)]
  exact epSeqSolution_last_one hm a₀ hc φ

/-- Uniqueness for the chained sequential Cauchy problems (``–``), `deriv`
version on `(0, 1]`. -/
theorem epSeq_last_eq_epApproxOp_of_deriv {m : ℕ} (hm : 0 < m) {a₀ : ℝ} {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ i : Fin m, IsUnit (c i • (1 : H →L[ℝ] H) + d i • A))
    {φ : H} {wSeq : Fin m → ℝ → H}
    (hw0 : wSeq ⟨0, hm⟩ 0 = Real.exp (-a₀) • φ)
    (hlink : ∀ (i : ℕ) (hi : i + 1 < m),
      wSeq ⟨i + 1, hi⟩ 0 = wSeq ⟨i, Nat.lt_of_succ_lt hi⟩ 1)
    (hcont : ∀ i : Fin m, ContinuousOn (wSeq i) (Set.Icc 0 1))
    (hode : ∀ i : Fin m, ∀ t ∈ Set.Ioc (0 : ℝ) 1, DifferentiableAt ℝ (wSeq i) t ∧
      (c i • (1 : H →L[ℝ] H) + d i • A) (deriv (wSeq i) t) +
        (a i • (1 : H →L[ℝ] H) + b i • A) (wSeq i t) = 0) :
    wSeq ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ 1 = epApproxOp a₀ a b c d A φ :=
  epSeq_last_eq_epApproxOp hm hc hw0 hlink hcont fun i t ht ↦
    let h := hode i t (Set.Ioo_subset_Ioc_self ht)
    ⟨deriv (wSeq i) t, h.1.hasDerivAt, h.2⟩

end SeqAnalysis

end SequentialCauchyProblems

section PiecewiseCauchyProblem

section PiecewiseDefinitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Piecewise-constant coefficient function on `(0, m]`, taking the value `v i` on
`(i, i + 1]` for `i : Fin m` and `0` outside `(0, m]`. -/
noncomputable def piecewiseCoeff (m : ℕ) (v : Fin m → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin m, if (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1 then v i else 0

/-- Definitional expansion of `Papers.arxiv_2105_10432.piecewiseCoeff`. -/
theorem piecewiseCoeff_def (m : ℕ) (v : Fin m → ℝ) (t : ℝ) :
    piecewiseCoeff m v t =
      ∑ i : Fin m, if (i : ℝ) < t ∧ t ≤ (i : ℝ) + 1 then v i else 0 :=
  rfl

/-- Evaluation of `piecewiseCoeff m v t` on the half-open interval `(i, i + 1]`. -/
theorem piecewiseCoeff_apply_of_mem_Ioc {m : ℕ} (v : Fin m → ℝ) (i : Fin m) {t : ℝ}
    (ht : t ∈ Set.Ioc (i : ℝ) (i + 1)) :
    piecewiseCoeff m v t = v i := by
  classical
  rw [piecewiseCoeff_def, Finset.sum_eq_single i]
  · simp [ht.1, ht.2]
  · intro j _ hji
    rw [ite_eq_right_iff]
    rintro ⟨hj1, hj2⟩
    exfalso
    apply hji
    have hij1 : (i : ℕ) < (j : ℕ) + 1 := by exact_mod_cast ht.1.trans_le hj2
    have hji1 : (j : ℕ) < (i : ℕ) + 1 := by exact_mod_cast hj1.trans_le ht.2
    ext
    omega
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluation of `piecewiseCoeff m v` at shifted times `(i : ℝ) + s` for `s ∈ (0, 1]`. -/
@[simp]
theorem piecewiseCoeff_add_of_mem_Ioc {m : ℕ} (v : Fin m → ℝ) (i : Fin m) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    piecewiseCoeff m v ((i : ℝ) + s) = v i :=
  piecewiseCoeff_apply_of_mem_Ioc v i ⟨by linarith, by linarith⟩

/-- Evaluation of `piecewiseCoeff m v` at the right endpoint `(i : ℝ) + 1`. -/
theorem piecewiseCoeff_nat_add_one {m : ℕ} (v : Fin m → ℝ) (i : Fin m) :
    piecewiseCoeff m v ((i : ℝ) + 1) = v i :=
  piecewiseCoeff_apply_of_mem_Ioc v i ⟨by linarith, le_rfl⟩

/-- `piecewiseCoeff m v t = 0` for `t ≤ 0`. -/
@[simp]
theorem piecewiseCoeff_of_nonpos {m : ℕ} (v : Fin m → ℝ) {t : ℝ} (ht : t ≤ 0) :
    piecewiseCoeff m v t = 0 := by
  classical
  rw [piecewiseCoeff_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨hi1, _⟩
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg _
  linarith

/-- `piecewiseCoeff m v t = 0` for `(m : ℝ) < t`. -/
@[simp]
theorem piecewiseCoeff_of_gt {m : ℕ} (v : Fin m → ℝ) {t : ℝ} (ht : (m : ℝ) < t) :
    piecewiseCoeff m v t = 0 := by
  classical
  rw [piecewiseCoeff_def]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ite_eq_right_iff]
  rintro ⟨_, hi2⟩
  have him : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
  linarith

/-- Concrete solution `epPiecewiseSolution` to the piecewise-constant Cauchy problem
``–`` on `[0, m]`. -/
noncomputable def epPiecewiseSolution {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) (t : ℝ) : H :=
  if h0 : t ≤ 0 then Real.exp (-a₀) • φ
  else if hm : t < m then
    epSeqSolution a₀ a b c d A φ
      ⟨Nat.floor t, (Nat.floor_lt (not_le.mp h0).le).mpr hm⟩ (t - Nat.floor t)
  else epApproxOp a₀ a b c d A φ

/-- Definitional expansion of `Papers.arxiv_2105_10432.epPiecewiseSolution`. -/
theorem epPiecewiseSolution_def {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) (t : ℝ) :
    epPiecewiseSolution a₀ a b c d A φ t =
      if h0 : t ≤ 0 then Real.exp (-a₀) • φ
      else if hm : t < m then
        epSeqSolution a₀ a b c d A φ
          ⟨Nat.floor t, (Nat.floor_lt (not_le.mp h0).le).mpr hm⟩ (t - Nat.floor t)
      else epApproxOp a₀ a b c d A φ :=
  rfl

/-- Initial condition (``) of `epPiecewiseSolution` at `t = 0`. -/
@[simp]
theorem epPiecewiseSolution_zero {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) :
    epPiecewiseSolution a₀ a b c d A φ 0 = Real.exp (-a₀) • φ := by
  simp [epPiecewiseSolution_def]

private lemma epApproxOp_zero_eq {a₀ : ℝ} {a b c d : Fin 0 → ℝ} {A : H →L[ℝ] H} (φ : H) :
    epApproxOp a₀ a b c d A φ = Real.exp (-a₀) • φ := by
  rw [epApproxOp_def]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, NormedSpace.exp_zero, one_mul,
    ← neg_smul, NormedSpace.exp_real_smul_one, smul_apply, one_apply_eq_self]

/-- Final value (``) of `epPiecewiseSolution` at `t = m`. -/
@[simp]
theorem epPiecewiseSolution_nat {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) :
    epPiecewiseSolution a₀ a b c d A φ (m : ℝ) = epApproxOp a₀ a b c d A φ := by
  rw [epPiecewiseSolution_def]
  by_cases hm : m = 0
  · subst hm
    simp [epApproxOp_zero_eq]
  · have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
    simp [not_le.mpr hm_pos]

/-- On each half-open subinterval `[i, i + 1)`, `epPiecewiseSolution` agrees unconditionally with
`epSeqSolution ... i (t - i)`. -/
theorem epPiecewiseSolution_eq_epSeqSolution_of_mem_Ico {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ)
    (A : H →L[ℝ] H) (φ : H) (i : Fin m) {t : ℝ} (ht : t ∈ Set.Ico (i : ℝ) (i + 1)) :
    epPiecewiseSolution a₀ a b c d A φ t = epSeqSolution a₀ a b c d A φ i (t - i) := by
  rw [epPiecewiseSolution_def]
  rcases eq_or_lt_of_le ((Nat.cast_nonneg i.1).trans ht.1) with ht0 | ht0
  · have hi0 : i = ⟨0, i.pos⟩ := by
      ext
      by_contra hne
      have hi1 : (1 : ℝ) ≤ (i : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
      linarith [ht.1]
    rw [hi0, ← ht0]
    simp only [le_refl, ↓reduceDIte, Nat.cast_zero, sub_zero]
    exact (epSeqSolution_zero_zero i.pos a₀ a b c d A φ).symm
  · have htm : t < (m : ℝ) := ht.2.trans_le (by exact_mod_cast i.isLt)
    simp only [not_le.mpr ht0, htm, ↓reduceDIte]
    have hfl : Nat.floor t = i.1 := (Nat.floor_eq_iff ht0.le).mpr ⟨ht.1, ht.2⟩
    have hidx : (⟨Nat.floor t, (Nat.floor_lt ht0.le).mpr htm⟩ : Fin m) = i :=
      Fin.ext hfl
    rw [hidx, hfl]

end PiecewiseDefinitions

section PiecewiseAnalysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under invertibility of `c j • 1 + d j • A`, `epPiecewiseSolution` agrees with
`epSeqSolution ... i (t - i)` on the full closed interval `[i, i + 1]`. -/
theorem epPiecewiseSolution_eq_epSeqSolution_of_mem_Icc {m : ℕ} (a₀ : ℝ) {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H)
    (i : Fin m) {t : ℝ} (ht : t ∈ Set.Icc (i : ℝ) (i + 1)) :
    epPiecewiseSolution a₀ a b c d A φ t = epSeqSolution a₀ a b c d A φ i (t - i) := by
  rcases lt_or_eq_of_le ht.2 with hlt | heq
  · exact epPiecewiseSolution_eq_epSeqSolution_of_mem_Ico a₀ a b c d A φ i ⟨ht.1, hlt⟩
  · rw [heq, add_sub_cancel_left]
    by_cases him : i.1 + 1 < m
    · have ht' : (i : ℝ) + 1 ∈ Set.Ico ((⟨i.1 + 1, him⟩ : Fin m) : ℝ)
          (((⟨i.1 + 1, him⟩ : Fin m) : ℝ) + 1) := by
        simp [Nat.cast_add]
      rw [epPiecewiseSolution_eq_epSeqSolution_of_mem_Ico a₀ a b c d A φ ⟨i.1 + 1, him⟩ ht']
      simp only [Nat.cast_add, Nat.cast_one, sub_self]
      exact epSeqSolution_succ_zero a₀ hc φ him
    · have hi_lt : i.1 < m := i.isLt
      have hi_val : i.1 = m - 1 := by omega
      have hm1 : i = ⟨m - 1, Nat.sub_lt i.pos zero_lt_one⟩ := Fin.ext hi_val
      have him_eq : (i : ℝ) + 1 = (m : ℝ) := by
        have hi_eq : i.1 + 1 = m := by omega
        exact_mod_cast hi_eq
      rw [him_eq, epPiecewiseSolution_nat, hm1]
      exact (epSeqSolution_last_one i.pos a₀ hc φ).symm

/-- Continuity of `epPiecewiseSolution` on `[0, m]`. -/
theorem continuousOn_epPiecewiseSolution {m : ℕ} (a₀ : ℝ) {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H) :
    ContinuousOn (epPiecewiseSolution a₀ a b c d A φ) (Set.Icc 0 (m : ℝ)) := by
  have hpiece : ∀ i : Fin m,
      ContinuousOn (epPiecewiseSolution a₀ a b c d A φ) (Set.Icc (i : ℝ) ((i : ℝ) + 1)) := by
    intro i
    have hcont : Continuous (fun t : ℝ ↦ epSeqSolution a₀ a b c d A φ i (t - i)) :=
      (continuous_epSeqSolution a₀ a b c d A φ i).comp
        ((continuous_id (X := ℝ)).sub continuous_const)
    exact hcont.continuousOn.congr fun t ht ↦
      epPiecewiseSolution_eq_epSeqSolution_of_mem_Icc a₀ hc φ i ht
  have hprefix : ∀ k : ℕ, k ≤ m →
      ContinuousOn (epPiecewiseSolution a₀ a b c d A φ) (Set.Icc 0 (k : ℝ)) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, Set.Icc_self]
      exact continuousOn_singleton _ _
    | succ k ih =>
      have hk0 : k ≤ m := Nat.le_of_succ_le hk
      have h1 : ContinuousOn (epPiecewiseSolution a₀ a b c d A φ) (Set.Icc 0 (k : ℝ)) := ih hk0
      have h2 : ContinuousOn (epPiecewiseSolution a₀ a b c d A φ)
          (Set.Icc (k : ℝ) ((k : ℝ) + 1)) := hpiece ⟨k, hk⟩
      have hunion : Set.Icc (0 : ℝ) (k : ℝ) ∪ Set.Icc (k : ℝ) ((k : ℝ) + 1) =
          Set.Icc (0 : ℝ) ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        exact Set.Icc_union_Icc_eq_Icc (Nat.cast_nonneg k) (by linarith)
      rw [← hunion]
      exact h1.union_of_isClosed h2 isClosed_Icc isClosed_Icc
  exact hprefix m le_rfl

/-- `epPiecewiseSolution` satisfies the piecewise ODE (``) on every open subinterval
`(i, i + 1)`. -/
theorem hasDerivAt_epPiecewiseSolution {m : ℕ} (a₀ : ℝ) {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H)
    (i : Fin m) {t : ℝ} (ht : t ∈ Set.Ioo (i : ℝ) (i + 1)) :
    ∃ w', HasDerivAt (epPiecewiseSolution a₀ a b c d A φ) w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A)
          (epPiecewiseSolution a₀ a b c d A φ t) = 0 := by
  have heq : epPiecewiseSolution a₀ a b c d A φ =ᶠ[𝓝 t]
      fun s ↦ epSeqSolution a₀ a b c d A φ i (s - i) := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact epPiecewiseSolution_eq_epSeqSolution_of_mem_Ico a₀ a b c d A φ i (Ioo_subset_Ico_self hs)
  have hbase : HasDerivAt (fun s : ℝ ↦ epSeqSolution a₀ a b c d A φ i (s - i))
      (-(((a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))
        (epSeqSolution a₀ a b c d A φ i (t - i)))) t :=
    (hasDerivAt_epSeqSolution a₀ a b c d A φ i (t - i)).comp_sub_const t i
  have hd : HasDerivAt (epPiecewiseSolution a₀ a b c d A φ)
      (-(((a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))
        (epPiecewiseSolution a₀ a b c d A φ t))) t := by
    rw [epPiecewiseSolution_eq_epSeqSolution_of_mem_Ico a₀ a b c d A φ i (Ioo_subset_Ico_self ht)]
    exact hbase.congr_of_eventuallyEq heq
  refine ⟨_, hd, ?_⟩
  have ht_ioc : t ∈ Set.Ioc (i : ℝ) (i + 1) := Ioo_subset_Ioc_self ht
  rw [piecewiseCoeff_apply_of_mem_Ioc c i ht_ioc, piecewiseCoeff_apply_of_mem_Ioc d i ht_ioc,
    piecewiseCoeff_apply_of_mem_Ioc a i ht_ioc, piecewiseCoeff_apply_of_mem_Ioc b i ht_ioc,
    epPiecewiseSolution_eq_epSeqSolution_of_mem_Ico a₀ a b c d A φ i (Ioo_subset_Ico_self ht),
    ← (hasDerivAt_epSeqSolution a₀ a b c d A φ i (t - i)).deriv]
  exact epSeqSolution_ode hc φ i (t - i)

/-- At every integer breakpoint `t = i + 1` (including `t = m`), `epPiecewiseSolution` admits a
left derivative solving the piecewise ODE (``). -/
theorem hasDerivWithinAt_epPiecewiseSolution_Iic {m : ℕ} (a₀ : ℝ) {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H)
    (i : Fin m) :
    ∃ w', HasDerivWithinAt (epPiecewiseSolution a₀ a b c d A φ) w'
        (Set.Iic ((i : ℝ) + 1)) ((i : ℝ) + 1) ∧
      (piecewiseCoeff m c ((i : ℝ) + 1) • (1 : H →L[ℝ] H) +
          piecewiseCoeff m d ((i : ℝ) + 1) • A) w' +
        (piecewiseCoeff m a ((i : ℝ) + 1) • (1 : H →L[ℝ] H) +
          piecewiseCoeff m b ((i : ℝ) + 1) • A)
          (epPiecewiseSolution a₀ a b c d A φ ((i : ℝ) + 1)) = 0 := by
  have heq : Set.EqOn (epPiecewiseSolution a₀ a b c d A φ)
      (fun s ↦ epSeqSolution a₀ a b c d A φ i (s - i)) (Set.Icc (i : ℝ) ((i : ℝ) + 1)) :=
    fun s hs ↦ epPiecewiseSolution_eq_epSeqSolution_of_mem_Icc a₀ hc φ i hs
  have hmem : Set.Icc (i : ℝ) ((i : ℝ) + 1) ∈ 𝓝[≤] ((i : ℝ) + 1) :=
    Icc_mem_nhdsLE (by linarith)
  have hbase : HasDerivWithinAt (fun s : ℝ ↦ epSeqSolution a₀ a b c d A φ i (s - i))
      (-(((a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))
        (epSeqSolution a₀ a b c d A φ i (((i : ℝ) + 1) - i))))
      (Set.Iic ((i : ℝ) + 1)) ((i : ℝ) + 1) :=
    ((hasDerivAt_epSeqSolution a₀ a b c d A φ i (((i : ℝ) + 1) - i)).comp_sub_const
      ((i : ℝ) + 1) i).hasDerivWithinAt
  have hd : HasDerivWithinAt (epPiecewiseSolution a₀ a b c d A φ)
      (-(((a i • (1 : H →L[ℝ] H) + b i • A) *
        Ring.inverse (c i • (1 : H →L[ℝ] H) + d i • A))
        (epPiecewiseSolution a₀ a b c d A φ ((i : ℝ) + 1))))
      (Set.Iic ((i : ℝ) + 1)) ((i : ℝ) + 1) := by
    have heq_nhds : epPiecewiseSolution a₀ a b c d A φ =ᶠ[𝓝[≤] ((i : ℝ) + 1)]
        fun s ↦ epSeqSolution a₀ a b c d A φ i (s - i) :=
      Filter.eventually_of_mem hmem fun s hs ↦ heq hs
    rw [heq ⟨by linarith, le_rfl⟩]
    exact hbase.congr_of_eventuallyEq heq_nhds (heq ⟨by linarith, le_rfl⟩)
  refine ⟨_, hd, ?_⟩
  rw [piecewiseCoeff_nat_add_one, piecewiseCoeff_nat_add_one,
    piecewiseCoeff_nat_add_one, piecewiseCoeff_nat_add_one,
    heq ⟨by linarith, le_rfl⟩,
    ← (hasDerivAt_epSeqSolution a₀ a b c d A φ i (((i : ℝ) + 1) - i)).deriv]
  exact epSeqSolution_ode hc φ i (((i : ℝ) + 1) - i)

/-- Uniqueness for the piecewise-constant Cauchy problem (``–``):
any `w` continuous on `[0, m]` satisfying `w 0 = Real.exp (-a₀) • φ` and the piecewise ODE on
every `(i, i + 1)` satisfies `w (m : ℝ) = epApproxOp a₀ a b c d A φ`. -/
theorem eq_epApproxOp_of_piecewise_ode {m : ℕ} {a₀ : ℝ} {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ i : Fin m, IsUnit (c i • (1 : H →L[ℝ] H) + d i • A))
    {φ : H} {w : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (m : ℝ)))
    (hw_init : w 0 = Real.exp (-a₀) • φ)
    (hw_ode : ∀ (i : Fin m), ∀ t ∈ Set.Ioo (i : ℝ) (i + 1), ∃ w', HasDerivAt w w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A) (w t) = 0) :
    w (m : ℝ) = epApproxOp a₀ a b c d A φ := by
  by_cases hm : m = 0
  · subst hm
    simp only [Nat.cast_zero, hw_init, epApproxOp_zero_eq]
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    let wSeq : Fin m → ℝ → H := fun i s ↦ w ((i : ℝ) + s)
    have h0 : wSeq ⟨0, hm_pos⟩ 0 = Real.exp (-a₀) • φ := by
      simp [wSeq, hw_init]
    have hlink : ∀ (i : ℕ) (hi : i + 1 < m),
        wSeq ⟨i + 1, hi⟩ 0 = wSeq ⟨i, Nat.lt_of_succ_lt hi⟩ 1 := by
      intro i hi
      simp [wSeq, Nat.cast_add]
    have hcont_seq : ∀ i : Fin m, ContinuousOn (wSeq i) (Set.Icc 0 1) := by
      intro i
      refine hw_cont.comp
        ((continuousOn_const (c := (i : ℝ))).add continuousOn_id)
        fun s hs ↦ ?_
      have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i.1
      have him : (i : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast i.isLt
      exact ⟨by linarith [hs.1, hi0], by linarith [hs.2, him]⟩
    have hode_seq : ∀ i : Fin m, ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∃ w', HasDerivAt (wSeq i) w' s ∧
        (c i • (1 : H →L[ℝ] H) + d i • A) w' +
          (a i • (1 : H →L[ℝ] H) + b i • A) (wSeq i s) = 0 := by
      intro i s hs
      have hmem_oo : (i : ℝ) + s ∈ Set.Ioo (i : ℝ) (i + 1) :=
        ⟨by linarith [hs.1], by linarith [hs.2]⟩
      obtain ⟨w', hw', hode_t⟩ := hw_ode i ((i : ℝ) + s) hmem_oo
      have hmem_oc : (i : ℝ) + s ∈ Set.Ioc (i : ℝ) (i + 1) := Ioo_subset_Ioc_self hmem_oo
      rw [piecewiseCoeff_apply_of_mem_Ioc c i hmem_oc,
        piecewiseCoeff_apply_of_mem_Ioc d i hmem_oc,
        piecewiseCoeff_apply_of_mem_Ioc a i hmem_oc,
        piecewiseCoeff_apply_of_mem_Ioc b i hmem_oc] at hode_t
      exact ⟨w', hw'.comp_const_add (i : ℝ) s, hode_t⟩
    have hlast := epSeq_last_eq_epApproxOp hm_pos hc h0 hlink hcont_seq hode_seq
    have hm_eq : ((⟨m - 1, Nat.sub_lt hm_pos zero_lt_one⟩ : Fin m) : ℝ) + 1 = (m : ℝ) := by
      have : (m - 1) + 1 = m := Nat.sub_add_cancel hm_pos
      exact_mod_cast this
    simpa only [wSeq, hm_eq] using hlast

/-- Uniqueness for the piecewise-constant Cauchy problem (``–``) stated at all
non-breakpoint points `t ∈ (0, m] \ {1, ..., m}`. -/
theorem eq_epApproxOp_of_piecewise_ode_nonbreakpoint {m : ℕ} {a₀ : ℝ} {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ i : Fin m, IsUnit (c i • (1 : H →L[ℝ] H) + d i • A))
    {φ : H} {w : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (m : ℝ)))
    (hw_init : w 0 = Real.exp (-a₀) • φ)
    (hw_ode : ∀ t ∈ Set.Ioc 0 (m : ℝ) \ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 m),
      ∃ w', HasDerivAt w w' t ∧
        (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
          (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A) (w t) = 0) :
    w (m : ℝ) = epApproxOp a₀ a b c d A φ := by
  refine eq_epApproxOp_of_piecewise_ode hc hw_cont hw_init fun i t ht ↦ ?_
  refine hw_ode t ⟨⟨(Nat.cast_nonneg i.1).trans_lt ht.1,
      ht.2.le.trans (by exact_mod_cast i.isLt)⟩, ?_⟩
  rintro ⟨k, hk, rfl⟩
  have h1 : i.1 < k := by exact_mod_cast ht.1
  have h2 : k < i.1 + 1 := by exact_mod_cast ht.2
  omega

/-- Existence of a piecewise solution satisfying `` at all non-breakpoint points
`t ∈ (0, m] \ {1, ..., m}`. -/
theorem hasDerivAt_epPiecewiseSolution_nonbreakpoint {m : ℕ} (a₀ : ℝ) {a b c d : Fin m → ℝ}
    {A : H →L[ℝ] H} (hc : ∀ j : Fin m, IsUnit (c j • (1 : H →L[ℝ] H) + d j • A)) (φ : H)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 (m : ℝ) \ ((Nat.cast : ℕ → ℝ) '' Set.Icc 1 m)) :
    ∃ w', HasDerivAt (epPiecewiseSolution a₀ a b c d A φ) w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A)
          (epPiecewiseSolution a₀ a b c d A φ t) = 0 := by
  have ht0 : 0 < t := ht.1.1
  have htm : t ≤ (m : ℝ) := ht.1.2
  have hnot : t ∉ (Nat.cast : ℕ → ℝ) '' Set.Icc 1 m := ht.2
  have hfl_lt : Nat.floor t < m := by
    by_contra hge
    have hle : m ≤ Nat.floor t := Nat.le_of_not_lt hge
    have hm_le : (m : ℝ) ≤ t := (Nat.le_floor_iff ht0.le).mp hle
    have htm_eq : t = (m : ℝ) := le_antisymm htm hm_le
    have hm_pos : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      rw [hm_eq, Nat.cast_zero] at htm_eq
      linarith
    exact hnot ⟨m, ⟨hm_pos, le_rfl⟩, htm_eq.symm⟩
  have hmem_oo : t ∈ Set.Ioo ((⟨Nat.floor t, hfl_lt⟩ : Fin m) : ℝ)
      (((⟨Nat.floor t, hfl_lt⟩ : Fin m) : ℝ) + 1) := by
    refine ⟨?_, Nat.lt_floor_add_one t⟩
    have hle_t : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0.le
    refine lt_of_le_of_ne hle_t ?_
    intro heq
    by_cases hfl0 : Nat.floor t = 0
    · rw [Fin.val_mk, hfl0, Nat.cast_zero] at heq
      linarith
    · exact hnot ⟨Nat.floor t, ⟨Nat.pos_of_ne_zero hfl0, hfl_lt.le⟩, heq⟩
  exact hasDerivAt_epPiecewiseSolution a₀ hc φ ⟨Nat.floor t, hfl_lt⟩ hmem_oo

end PiecewiseAnalysis

end PiecewiseCauchyProblem

section ErrorEstimates

section ScalarLogError

/-- Exact difference identity between `epApproxFun` and `(f μ)⁻¹` (line 456):
`epApproxFun a₀ a b c d μ - (f μ)⁻¹ = (Real.exp (-(epLogApproxFun a₀ a b c d μ - Real.log (f μ)))
- 1) * (f μ)⁻¹` when `0 < f μ`. -/
theorem epApproxFun_sub_inv_eq {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) {f : ℝ → ℝ} {μ : ℝ}
    (hf : 0 < f μ) :
    epApproxFun a₀ a b c d μ - (f μ)⁻¹ =
      (Real.exp (-(epLogApproxFun a₀ a b c d μ - Real.log (f μ))) - 1) * (f μ)⁻¹ := by
  have hinv : (f μ)⁻¹ = Real.exp (-Real.log (f μ)) := by rw [Real.exp_neg, Real.exp_log hf]
  rw [epApproxFun_def, sub_mul, one_mul]
  nth_rw 2 [hinv]
  rw [← Real.exp_add]
  congr 2
  ring

private lemma abs_exp_neg_sub_one_le {x ε₁ : ℝ} (hx : |x| ≤ ε₁) :
    |Real.exp (-x) - 1| ≤ Real.exp ε₁ - 1 := by
  have hx' := abs_le.mp hx
  have hε₁ : 0 ≤ ε₁ := (abs_nonneg x).trans hx
  have hexp_pos : 0 < Real.exp ε₁ := Real.exp_pos ε₁
  have h2 : 2 ≤ Real.exp ε₁ + Real.exp (-ε₁) := by
    have hsq : 0 ≤ (Real.exp ε₁ - 1) ^ 2 / Real.exp ε₁ := div_nonneg (sq_nonneg _) hexp_pos.le
    have hid : (Real.exp ε₁ - 1) ^ 2 / Real.exp ε₁ =
        Real.exp ε₁ + Real.exp (-ε₁) - 2 := by
      rw [Real.exp_neg]
      field_simp [hexp_pos.ne']
      ring
    linarith
  rw [abs_le]
  constructor
  · have hlo : Real.exp (-ε₁) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · have hhi : Real.exp (-x) ≤ Real.exp ε₁ := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- Scalar relative error estimate (``–``):
if `0 < f μ` and `|epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁`, then
`|epApproxFun a₀ a b c d μ - (f μ)⁻¹| ≤ (Real.exp ε₁ - 1) * (f μ)⁻¹`. -/
theorem abs_epApproxFun_sub_inv_le {m : ℕ} (a₀ : ℝ) (a b c d : Fin m → ℝ) {f : ℝ → ℝ}
    {μ ε₁ : ℝ} (hf : 0 < f μ)
    (hε₁ : |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁) :
    |epApproxFun a₀ a b c d μ - (f μ)⁻¹| ≤ (Real.exp ε₁ - 1) * (f μ)⁻¹ := by
  rw [epApproxFun_sub_inv_eq a₀ a b c d hf, abs_mul, abs_of_pos (inv_pos.mpr hf)]
  exact mul_le_mul_of_nonneg_right (abs_exp_neg_sub_one_le hε₁) (inv_pos.mpr hf).le

end ScalarLogError

section OperatorErrorEstimates

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Nontrivial H]

private lemma ep_log_nonneg_of_Icc {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {a₀ : ℝ} {a b c d : Fin m → ℝ} {f : ℝ → ℝ} {ε₁ : ℝ}
    (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁) :
    0 ≤ ε₁ :=
  (abs_nonneg _).trans (hε₁ _ (Set.left_mem_Icc.mpr (minEigenvalue_le_maxEigenvalue A hA)))

private lemma ep_rel_bound_setup {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ} (hc : ∀ i, ∀ μ ∈ spectrum ℝ A, c i + d i * μ ≠ 0)
    {ε₁ : ℝ} (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁) :
    ∃ f' r' : ℝ → ℝ,
      (∀ μ ∈ spectrum ℝ A, 0 < f' μ) ∧
      (∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
        |r' μ - (f' μ)⁻¹| ≤ (Real.exp ε₁ - 1) * (f' μ)⁻¹) ∧
      cfc f' A = cfc f A ∧
      cfc (fun μ ↦ (f' μ)⁻¹) A = cfc (fun μ ↦ (f μ)⁻¹) A ∧
      cfc (fun μ ↦ (f' μ)⁻¹ ^ 2) A = cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A ∧
      cfc r' A = epApproxOp a₀ a b c d A := by
  classical
  have hε₁_nonneg : 0 ≤ ε₁ := ep_log_nonneg_of_Icc hA hε₁
  have hexp_nonneg : 0 ≤ Real.exp ε₁ - 1 := sub_nonneg.mpr (Real.one_le_exp hε₁_nonneg)
  let f' : ℝ → ℝ := fun μ ↦ if μ ∈ spectrum ℝ A then f μ else 1
  let r' : ℝ → ℝ := fun μ ↦ if μ ∈ spectrum ℝ A then epApproxFun a₀ a b c d μ else 1
  refine ⟨f', r', fun μ hμ ↦ by simpa [f', hμ] using hf μ hμ, fun μ hμ_icc ↦ ?_,
    cfc_congr fun μ hμ ↦ by simp [f', hμ], cfc_congr fun μ hμ ↦ by simp [f', hμ],
    cfc_congr fun μ hμ ↦ by simp [f', hμ], ?_⟩
  · by_cases hμ : μ ∈ spectrum ℝ A
    · simp only [r', f', hμ, ↓reduceIte]
      exact abs_epApproxFun_sub_inv_le a₀ a b c d (hf μ hμ) (hε₁ μ hμ_icc)
    · simp only [r', f', hμ, ↓reduceIte, inv_one, sub_self, abs_zero, mul_one]
      exact hexp_nonneg
  · rw [epApproxOp_eq_cfc hA a₀ a b c d hc]
    exact cfc_congr fun μ hμ ↦ by simp [r', hμ]

/-- `f(A)`-weighted relative error bound (`` applied to ``–``):
`weightedNorm (cfc f A) (epApproxOp ... φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
(Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ`. -/
theorem weightedNorm_cfc_epApproxOp_sub_exact_le {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ} (hc : ∀ i, ∀ μ ∈ spectrum ℝ A, c i + d i * μ ≠ 0)
    {ε₁ : ℝ} (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁) (φ : H) :
    weightedNorm (cfc f A) (epApproxOp a₀ a b c d A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ) ≤
      (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹) A) φ := by
  obtain ⟨f', r', hf'_pos, hrel, hf_eq, hfinv_eq, _, hr_eq⟩ :=
    ep_rel_bound_setup hA hf hc hε₁
  have hbound := weightedNorm_cfc_error_le_of_rel_bound hA hf'_pos hrel φ
  rwa [hf_eq, hfinv_eq, hr_eq] at hbound

/-- Hilbert-norm relative error bound (`` applied to ``–``):
`‖epApproxOp ... φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
(Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ`. -/
theorem norm_epApproxOp_sub_exact_le {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ} (hc : ∀ i, ∀ μ ∈ spectrum ℝ A, c i + d i * μ ≠ 0)
    {ε₁ : ℝ} (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁) (φ : H) :
    ‖epApproxOp a₀ a b c d A φ - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by
  obtain ⟨f', r', hf'_pos, hrel, _, hfinv_eq, hfinv2_eq, hr_eq⟩ :=
    ep_rel_bound_setup hA hf hc hε₁
  have hbound := norm_error_le_of_rel_bound hA hf'_pos hrel φ
  rwa [hfinv_eq, hfinv2_eq, hr_eq] at hbound

/-- Total error estimate for the EP approximation method (``, Theorem ``):
combining the logarithmic approximation error `` with the Cauchy-problem solver error
`` for any solution `w` to ``–`` gives
`‖wTilde m - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
ε₀ * ‖φ‖ + (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ`. -/
theorem norm_approx_ep_sub_exact_le {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ} (hc : ∀ i, ∀ μ ∈ spectrum ℝ A, c i + d i * μ ≠ 0)
    {ε₀ ε₁ : ℝ}
    (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁)
    {φ : H} {w wTilde : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (m : ℝ)))
    (hw_init : w 0 = Real.exp (-a₀) • φ)
    (hw_ode : ∀ (i : Fin m), ∀ t ∈ Set.Ioo (i : ℝ) (i + 1), ∃ w', HasDerivAt w w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A) (w t) = 0)
    (hε₀ : ‖wTilde (m : ℝ) - w (m : ℝ)‖ ≤ ε₀ * ‖φ‖) :
    ‖wTilde (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      ε₀ * ‖φ‖ + (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by
  have hc_unit : ∀ i : Fin m, IsUnit (c i • (1 : H →L[ℝ] H) + d i • A) := fun i ↦
    isUnit_smul_one_add_smul_of_spectrum hA (hc i)
  have hwm : w (m : ℝ) = epApproxOp a₀ a b c d A φ :=
    eq_epApproxOp_of_piecewise_ode hc_unit hw_cont hw_init hw_ode
  have htri : ‖wTilde (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      ‖wTilde (m : ℝ) - w (m : ℝ)‖ + ‖w (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ := by
    calc
      ‖wTilde (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖
          = ‖(wTilde (m : ℝ) - w (m : ℝ)) + (w (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ)‖ := by
        abel_nf
      _ ≤ ‖wTilde (m : ℝ) - w (m : ℝ)‖ + ‖w (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ :=
        norm_add_le _ _
  have h_ep := norm_epApproxOp_sub_exact_le hA hf hc hε₁ φ
  rw [← hwm] at h_ep
  exact htri.trans (add_le_add hε₀ h_ep)

/-- Convenience corollary of Theorem `` under the denominator positivity bounds
`δ • 1 ≤ A`, `0 ≤ d i`, and `0 < c i + δ * d i`. -/
theorem norm_approx_ep_sub_exact_le_of_positivity {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδA : δ • (1 : H →L[ℝ] H) ≤ A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hcd : ∀ i, 0 < c i + δ * d i)
    {ε₀ ε₁ : ℝ}
    (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁)
    {φ : H} {w wTilde : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (m : ℝ)))
    (hw_init : w 0 = Real.exp (-a₀) • φ)
    (hw_ode : ∀ (i : Fin m), ∀ t ∈ Set.Ioo (i : ℝ) (i + 1), ∃ w', HasDerivAt w w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A) (w t) = 0)
    (hε₀ : ‖wTilde (m : ℝ) - w (m : ℝ)‖ ≤ ε₀ * ‖φ‖) :
    ‖wTilde (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
      ε₀ * ‖φ‖ + (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ :=
  norm_approx_ep_sub_exact_le hA hf
    (fun i μ hμ ↦ (spectrum_add_mul_pos_of_bounds hA hδA (hd i) (hcd i) μ hμ).ne')
    hε₁ hw_cont hw_init hw_ode hε₀

/-- Combined positivity and error bound under `` and the sharp `` hypotheses
`0 < δ`, `δ • 1 ≤ A`, `0 ≤ b i`, `0 ≤ d i`, `0 ≤ a i + δ * b i`, `0 < c i + δ * d i`:
`A` is strictly positive, each `a i • 1 + b i • A` is nonnegative, each `c i • 1 + d i • A` is
strictly positive, and the total EP error estimate `` holds. -/
theorem ep_positivity_and_norm_approx_sub_exact_le {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hδA : δ • (1 : H →L[ℝ] H) ≤ A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i)
    (hab : ∀ i, 0 ≤ a i + δ * b i) (hcd : ∀ i, 0 < c i + δ * d i)
    {ε₀ ε₁ : ℝ}
    (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁)
    {φ : H} {w wTilde : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (m : ℝ)))
    (hw_init : w 0 = Real.exp (-a₀) • φ)
    (hw_ode : ∀ (i : Fin m), ∀ t ∈ Set.Ioo (i : ℝ) (i + 1), ∃ w', HasDerivAt w w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A) (w t) = 0)
    (hε₀ : ‖wTilde (m : ℝ) - w (m : ℝ)‖ ≤ ε₀ * ‖φ‖) :
    IsStrictlyPositive A ∧
      (∀ i : Fin m, 0 ≤ a i • (1 : H →L[ℝ] H) + b i • A ∧
        IsStrictlyPositive (c i • (1 : H →L[ℝ] H) + d i • A)) ∧
      ‖wTilde (m : ℝ) - cfc (fun μ ↦ (f μ)⁻¹) A φ‖ ≤
        ε₀ * ‖φ‖ + (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ :=
  ⟨isStrictlyPositive_of_smul_one_le hA hδ hδA,
    fun i ↦ ⟨smul_one_add_smul_nonneg_of_bounds hA hδA (hb i) (hab i),
      isStrictlyPositive_smul_one_add_smul_of_bounds hA hδA (hd i) (hcd i)⟩,
    norm_approx_ep_sub_exact_le_of_positivity hA hδA hf hd hcd hε₁ hw_cont hw_init hw_ode hε₀⟩

/-- Total error estimate for the EP approximation method (``, Theorem ``)
expressed directly against the exact solution `u` of `cfc f A u = φ`. -/
theorem norm_approx_ep_sub_sol_le {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ} (hc : ∀ i, ∀ μ ∈ spectrum ℝ A, c i + d i * μ ≠ 0)
    {ε₀ ε₁ : ℝ}
    (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁)
    {u φ : H} (hu : cfc f A u = φ) {w wTilde : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (m : ℝ)))
    (hw_init : w 0 = Real.exp (-a₀) • φ)
    (hw_ode : ∀ (i : Fin m), ∀ t ∈ Set.Ioo (i : ℝ) (i + 1), ∃ w', HasDerivAt w w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A) (w t) = 0)
    (hε₀ : ‖wTilde (m : ℝ) - w (m : ℝ)‖ ≤ ε₀ * ‖φ‖) :
    ‖wTilde (m : ℝ) - u‖ ≤
      ε₀ * ‖φ‖ + (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by
  rw [(cfc_apply_eq_iff hA (fun μ hμ ↦ (hf μ hμ).ne') u φ).mp hu]
  exact norm_approx_ep_sub_exact_le hA hf hc hε₁ hw_cont hw_init hw_ode hε₀

/-- Combined positivity and error bound under `` and the sharp `` hypotheses
expressed directly against the exact solution `u` of `cfc f A u = φ`. -/
theorem ep_positivity_and_norm_approx_sub_sol_le {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {δ : ℝ} (hδ : 0 < δ) (hδA : δ • (1 : H →L[ℝ] H) ≤ A)
    {f : ℝ → ℝ} (hf : ∀ μ ∈ spectrum ℝ A, 0 < f μ)
    {a₀ : ℝ} {a b c d : Fin m → ℝ}
    (hb : ∀ i, 0 ≤ b i) (hd : ∀ i, 0 ≤ d i)
    (hab : ∀ i, 0 ≤ a i + δ * b i) (hcd : ∀ i, 0 < c i + δ * d i)
    {ε₀ ε₁ : ℝ}
    (hε₁ : ∀ μ ∈ Set.Icc (minEigenvalue A hA) (maxEigenvalue A hA),
      |epLogApproxFun a₀ a b c d μ - Real.log (f μ)| ≤ ε₁)
    {u φ : H} (hu : cfc f A u = φ) {w wTilde : ℝ → H}
    (hw_cont : ContinuousOn w (Set.Icc 0 (m : ℝ)))
    (hw_init : w 0 = Real.exp (-a₀) • φ)
    (hw_ode : ∀ (i : Fin m), ∀ t ∈ Set.Ioo (i : ℝ) (i + 1), ∃ w', HasDerivAt w w' t ∧
      (piecewiseCoeff m c t • (1 : H →L[ℝ] H) + piecewiseCoeff m d t • A) w' +
        (piecewiseCoeff m a t • (1 : H →L[ℝ] H) + piecewiseCoeff m b t • A) (w t) = 0)
    (hε₀ : ‖wTilde (m : ℝ) - w (m : ℝ)‖ ≤ ε₀ * ‖φ‖) :
    IsStrictlyPositive A ∧
      (∀ i : Fin m, 0 ≤ a i • (1 : H →L[ℝ] H) + b i • A ∧
        IsStrictlyPositive (c i • (1 : H →L[ℝ] H) + d i • A)) ∧
      ‖wTilde (m : ℝ) - u‖ ≤
        ε₀ * ‖φ‖ + (Real.exp ε₁ - 1) * weightedNorm (cfc (fun μ ↦ (f μ)⁻¹ ^ 2) A) φ := by
  rw [(cfc_apply_eq_iff hA (fun μ hμ ↦ (hf μ hμ).ne') u φ).mp hu]
  exact ep_positivity_and_norm_approx_sub_exact_le hA hδ hδA hf hb hd hab hcd hε₁
    hw_cont hw_init hw_ode hε₀

end OperatorErrorEstimates

end ErrorEstimates

end Papers.arxiv_2105_10432
