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

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2105_10432.Defs

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Integral Representations of Fractional Operator Powers and Operator Logarithms

Formalization of Section 4 (``–``) of `arXiv:2105.10432v1`: integral
representations for fractional powers $A^{-\alpha}$ and logarithms $\log(A^\alpha)$ of a strictly
positive self-adjoint operator $A$ on a finite-dimensional real Hilbert space, together with the
associated quadrature coefficient identifications for rational, exponential-sum (ES), and
exponential-product (EP) approximations.

## Main declarations

- `Papers.arxiv_2105_10432.eq_rpow_neg_apply_iff`: solution equivalence
  $u = A^{-\alpha}\varphi$ iff $A^\alpha u = \varphi$.
- `Papers.arxiv_2105_10432.integrableOn_balakrishnan`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan`: Balakrishnan integral representation on
  $(0, \infty)$.
- `Papers.arxiv_2105_10432.balakrishnan_quadrature_eq`,
  `Papers.arxiv_2105_10432.cfc_balakrishnan_quadrature`: rational quadrature coefficient
  identification from the Balakrishnan integral.
- `Papers.arxiv_2105_10432.integrable_balakrishnan_exp`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan_exp`: exponential substitution
  $\theta = \exp(\eta)$ on $(-\infty, \infty)$.
- `Papers.arxiv_2105_10432.intervalIntegrable_balakrishnan_cayley`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan_cayley`: Cayley bounded-interval substitution
  $\theta = \mu (1 - \eta) / (1 + \eta)$ on $[-1, 1]$.
- `Papers.arxiv_2105_10432.isStrictlyPositive_smoothSubst_pencil`,
  `Papers.arxiv_2105_10432.continuousOn_balakrishnan_smooth`,
  `Papers.arxiv_2105_10432.intervalIntegrable_balakrishnan_smooth`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan_smooth`: smooth bounded-interval
  substitution on $[0, 1]$ with continuous operator-pencil invertibility everywhere on $[0, 1]$.
- `Papers.arxiv_2105_10432.integrableOn_semigroup_rpow_neg`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_semigroup`,
  `Papers.arxiv_2105_10432.semigroup_quadrature_eq`,
  `Papers.arxiv_2105_10432.cfc_semigroup_quadrature`: semigroup integral representation and ES
  quadrature identification.
- `Papers.arxiv_2105_10432.integrableOn_shifted_semigroup_rpow_neg`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_shifted_semigroup`,
  `Papers.arxiv_2105_10432.shifted_semigroup_quadrature_eq`: shifted semigroup representation with
  parameter $\delta$ and ES quadrature identification.
- `Papers.arxiv_2105_10432.scalar_log_eq_log_add_integral`,
  `Papers.arxiv_2105_10432.log_rpow`,
  `Papers.arxiv_2105_10432.intervalIntegrable_log_rpow`,
  `Papers.arxiv_2105_10432.log_rpow_eq_integral`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_log_rpow_pencil`,
  `Papers.arxiv_2105_10432.log_rpow_quadrature_term_eq`,
  `Papers.arxiv_2105_10432.log_rpow_quadrature_eq`: scalar and operator integral representations
  of $\log(A^\alpha)$ and EP quadrature coefficient identification.

## Source correspondence

`apprOper.tex` (Section 4, `arXiv:2105.10432v1`):
- ``: `Papers.arxiv_2105_10432.eq_rpow_neg_apply_iff`.
- ``: `Papers.arxiv_2105_10432.integrableOn_balakrishnan`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan`.
- `` and lines 522–527: `Papers.arxiv_2105_10432.balakrishnan_quadrature_eq`,
  `Papers.arxiv_2105_10432.cfc_balakrishnan_quadrature`.
- Line 535 (`\theta = \exp(\eta)`): `Papers.arxiv_2105_10432.integrable_balakrishnan_exp`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan_exp`.
- Lines 541–548 (`\theta = \mu (1 - \eta)/(1 + \eta)`):
  `Papers.arxiv_2105_10432.intervalIntegrable_balakrishnan_cayley`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan_cayley`.
- `` (lines 553–565): `Papers.arxiv_2105_10432.isStrictlyPositive_smoothSubst_pencil`,
  `Papers.arxiv_2105_10432.continuousOn_balakrishnan_smooth`,
  `Papers.arxiv_2105_10432.intervalIntegrable_balakrishnan_smooth`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_balakrishnan_smooth`.
- ``: `Papers.arxiv_2105_10432.integrableOn_semigroup_rpow_neg`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_semigroup`.
- `` and lines 581–586: `Papers.arxiv_2105_10432.semigroup_quadrature_eq`,
  `Papers.arxiv_2105_10432.cfc_semigroup_quadrature`.
- `` and lines 597–604:
  `Papers.arxiv_2105_10432.integrableOn_shifted_semigroup_rpow_neg`,
  `Papers.arxiv_2105_10432.rpow_neg_eq_shifted_semigroup`,
  `Papers.arxiv_2105_10432.shifted_semigroup_quadrature_eq`.
- Line 611 (`\log(A^\alpha) = \alpha \log(A)`): `Papers.arxiv_2105_10432.log_rpow`.
- ``: `Papers.arxiv_2105_10432.scalar_log_eq_log_add_integral`.
- `` and lines 625–636: `Papers.arxiv_2105_10432.intervalIntegrable_log_rpow`,
  `Papers.arxiv_2105_10432.log_rpow_eq_integral`,
  `Papers.arxiv_2105_10432.isStrictlyPositive_log_rpow_pencil`,
  `Papers.arxiv_2105_10432.log_rpow_quadrature_term_eq`,
  `Papers.arxiv_2105_10432.log_rpow_quadrature_eq`.

## Formalization Notes

- Line 587 prints $\eta = 0$ and large $\eta$ where the integration variable in `` is
  $\theta$.
- Line 599 refers to the general ES form `(28)` (which carries $g(A)$) where the direct ES form
  `(25)` (with $A$) applies to the stated $a_i, b_i$.
- Lines 630–636 give EP coefficients satisfying $a_i + \delta b_i = 0 \ge 0$ and
  $c_i + \delta d_i = \delta > 0$ (matching $a_i I + b_i A \ge 0$ and $c_i I + d_i A > 0$ for
  $A \ge \delta I$); the earlier constraint `(35)` in Section 3 prints minus signs
  $a_i - \delta b_i \ge 0$ and $c_i - \delta d_i > 0$ instead of plus signs.
- Line 613 states `` for $\lambda \ge \delta$ without repeating $\delta > 0$ from
  ``; the identity holds for all $\delta > 0$ and $\lambda > 0$.
-/

@[expose] public section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2105_10432

section GeneralHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Equivalence between solving $A^\alpha u = \varphi$ and $u = A^{-\alpha} \varphi$ for a
strictly positive operator $A$ and any real exponent $\alpha$. -/
theorem eq_rpow_neg_apply_iff {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A) (α : ℝ) (u φ : H) :
    u = (A ^ (-α)) φ ↔ (A ^ α) u = φ := by
  constructor
  · intro h
    calc
      (A ^ α) u = (A ^ α) ((A ^ (-α)) φ) := by rw [h]
      _ = (A ^ α * A ^ (-α)) φ := by rw [← mul_apply_eq_comp]
      _ = (1 : H →L[ℝ] H) φ := by rw [CFC.rpow_mul_rpow_neg α hsp]
      _ = φ := one_apply_eq_self φ
  · intro h
    calc
      u = (1 : H →L[ℝ] H) u := (one_apply_eq_self u).symm
      _ = (A ^ (-α) * A ^ α) u := by rw [CFC.rpow_neg_mul_rpow α hsp]
      _ = (A ^ (-α)) ((A ^ α) u) := by rw [mul_apply_eq_comp]
      _ = (A ^ (-α)) φ := by rw [h]

/-- Power-log identity $\log(A^\alpha) = \alpha \log(A)$ for a strictly positive operator $A$
and any real exponent $\alpha$. -/
theorem log_rpow {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A) (α : ℝ) :
    CFC.log (A ^ α) = α • CFC.log A := by
  have hsa : IsSelfAdjoint (α • CFC.log A) := by
    rw [IsSelfAdjoint, star_smul, star_trivial, (IsSelfAdjoint.log (a := A)).star_eq]
  rw [CFC.rpow_eq_exp_smul_log A α hsp, CFC.log_exp _ hsa]

/-- Strict positivity of the convex-like operator pencil $\delta (1 - \theta) I + \theta A$ for
$\delta > 0$, $\theta \in [0, 1]$, and strictly positive $A$. -/
theorem isStrictlyPositive_log_rpow_pencil {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {δ θ : ℝ} (hδ : 0 < δ) (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsStrictlyPositive ((δ * (1 - θ)) • (1 : H →L[ℝ] H) + θ • A) := by
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ0
  · simpa using IsStrictlyPositive.smul hδ isStrictlyPositive_one
  · rcases eq_or_lt_of_le hθ.2 with rfl | hθ1
    · simpa using hsp
    · have h1θ : 0 < δ * (1 - θ) := mul_pos hδ (sub_pos.mpr hθ1)
      exact (IsStrictlyPositive.smul h1θ isStrictlyPositive_one).add_nonneg_real
        (smul_nonneg hθ0.le hsp.nonneg)

end GeneralHilbert

section AlgebraicIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Coefficient identification for the rational quadrature approximation of the Balakrishnan
representation: factoring $\frac{\sin(\alpha\pi)}{\pi}$ inside the finite sum yields weights
$a_i = \frac{\sin(\alpha\pi)}{\pi} w_i \theta_i^{-\alpha}$ at nodes $b_i = \theta_i$. -/
theorem balakrishnan_quadrature_eq {m : ℕ} (A : H →L[ℝ] H) (α : ℝ) (w θ : Fin m → ℝ) :
    (Real.sin (α * Real.pi) / Real.pi) •
        ∑ i, (w i * θ i ^ (-α)) • Ring.inverse (θ i • 1 + A) =
      ∑ i, ((Real.sin (α * Real.pi) / Real.pi) * w i * θ i ^ (-α)) •
        Ring.inverse (θ i • 1 + A) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, mul_assoc]

/-- Coefficient identification for the exponential-sum quadrature approximation of the semigroup
representation: $a_i = \Gamma(\alpha)^{-1} w_i$ and $b_i = \theta_i$. -/
theorem semigroup_quadrature_eq {m : ℕ} (A : H →L[ℝ] H) (α : ℝ) (w θ : Fin m → ℝ) :
    (Real.Gamma α)⁻¹ • ∑ i, w i • NormedSpace.exp (-(θ i • A)) =
      ∑ i, ((Real.Gamma α)⁻¹ * w i) • NormedSpace.exp (-(θ i • A)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul]

private lemma ringInverse_smul_of_isUnit {R : Type*} [Ring R] [Module ℝ R] [SMulCommClass ℝ R R]
    [IsScalarTower ℝ R R] {c : ℝ} (hc : c ≠ 0) {x : R} (hx : IsUnit x) :
    Ring.inverse (c • x) = c⁻¹ • Ring.inverse x := by
  let cu : Rˣ :=
    ⟨c • x, c⁻¹ • Ring.inverse x,
      by rw [smul_mul_smul_comm, mul_inv_cancel₀ hc, Ring.mul_inverse_cancel x hx, one_smul],
      by rw [smul_mul_smul_comm, inv_mul_cancel₀ hc, Ring.inverse_mul_cancel x hx, one_smul]⟩
  simpa [cu] using Ring.inverse_unit cu

/-- Term-by-term EP quadrature coefficient identification for $\log(A^\alpha)$: with
$a_i = -\alpha w_i \delta$, $b_i = \alpha w_i$, $c_i = \delta (1 - \theta_i)$, and $d_i = \theta_i$,
the rational term $(a_i I + b_i A)(c_i I + d_i A)^{-1}$ equals
$\alpha w_i (A - \delta I)(\theta_i (A - \delta I) + \delta I)^{-1}$. -/
theorem log_rpow_quadrature_term_eq {A : H →L[ℝ] H} (α δ w θ : ℝ) :
    ((-(α * w * δ)) • (1 : H →L[ℝ] H) + (α * w) • A) *
        Ring.inverse ((δ * (1 - θ)) • 1 + θ • A) =
      (α * w) • ((A - δ • 1) * Ring.inverse (θ • (A - δ • 1) + δ • 1)) := by
  have hnum : (-(α * w * δ)) • (1 : H →L[ℝ] H) + (α * w) • A = (α * w) • (A - δ • 1) := by
    rw [smul_sub, smul_smul]
    module
  have hden : (δ * (1 - θ)) • (1 : H →L[ℝ] H) + θ • A = θ • (A - δ • 1) + δ • 1 := by
    rw [smul_sub, mul_sub, mul_one, sub_smul, smul_smul, mul_comm θ δ]
    module
  rw [hnum, hden, smul_mul_assoc]

/-- Sum-level EP quadrature coefficient identification for $\log(A^\alpha)$ with $a_0 = \alpha
\log \delta$, $a_i = -\alpha w_i \delta$, $b_i = \alpha w_i$, $c_i = \delta (1 - \theta_i)$,
and $d_i = \theta_i$. -/
theorem log_rpow_quadrature_eq {m : ℕ} (A : H →L[ℝ] H) (α δ : ℝ) (w θ : Fin m → ℝ) :
    (α * Real.log δ) • (1 : H →L[ℝ] H) +
        α • ∑ i, w i • ((A - δ • 1) * Ring.inverse (θ i • (A - δ • 1) + δ • 1)) =
      (α * Real.log δ) • 1 +
        ∑ i, ((-(α * w i * δ)) • 1 + (α * w i) • A) *
          Ring.inverse ((δ * (1 - θ i)) • 1 + θ i • A) := by
  congr 1
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_smul, log_rpow_quadrature_term_eq]

private lemma exp_balakrishnan_integrand_eq (A : H →L[ℝ] H) (α η : ℝ) :
    Real.exp ((1 - α) * η) • Ring.inverse (Real.exp η • 1 + A) =
      Real.exp η • ((Real.exp η) ^ (-α) • Ring.inverse (Real.exp η • 1 + A)) := by
  rw [smul_smul, Real.rpow_def_of_pos (Real.exp_pos η), Real.log_exp, ← Real.exp_add]
  congr 2
  ring

private lemma exp_smul_one_eq (c : ℝ) :
    NormedSpace.exp (c • (1 : H →L[ℝ] H)) = Real.exp c • (1 : H →L[ℝ] H) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have h := NormedSpace.map_exp (algebraMap ℝ (H →L[ℝ] H)) (continuous_algebraMap _ _) c
  rw [Algebra.algebraMap_eq_smul_one, ← congrFun Real.exp_eq_exp_ℝ c] at h
  exact h.symm

end AlgebraicIdentities

section ShiftedSemigroupAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma exp_neg_smul_sub_smul_one (A : H →L[ℝ] H) (δ θ : ℝ) :
    NormedSpace.exp (-(θ • (A - δ • (1 : H →L[ℝ] H)))) =
      Real.exp (δ * θ) • NormedSpace.exp (-(θ • A)) := by
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ (H →L[ℝ] H)
  have hsplit : -(θ • (A - δ • (1 : H →L[ℝ] H))) =
      (δ * θ) • (1 : H →L[ℝ] H) + -(θ • A) := by
    rw [smul_sub, smul_smul, mul_comm θ δ]
    module
  have hcomm : Commute ((δ * θ) • (1 : H →L[ℝ] H)) (-(θ • A)) := by
    rw [← Algebra.algebraMap_eq_smul_one]
    exact Algebra.commute_algebraMap_left _ _
  rw [hsplit, NormedSpace.exp_add_of_commute hcomm, exp_smul_one_eq, smul_mul_assoc, one_mul]

/-- Quadrature coefficient identification for the shifted semigroup ES approximation:
$\Gamma(\alpha)^{-1} \sum_i w_i \exp(-\theta_i (A - \delta I)) =
\sum_i \bigl(\Gamma(\alpha)^{-1} \exp(\delta \theta_i) w_i\bigr) \exp(-\theta_i A)$. -/
theorem shifted_semigroup_quadrature_eq {m : ℕ} (A : H →L[ℝ] H) (α δ : ℝ) (w θ : Fin m → ℝ) :
    (Real.Gamma α)⁻¹ • ∑ i, w i • NormedSpace.exp (-(θ i • (A - δ • 1))) =
      ∑ i, ((Real.Gamma α)⁻¹ * Real.exp (δ * θ i) * w i) • NormedSpace.exp (-(θ i • A)) := by
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [exp_neg_smul_sub_smul_one, smul_smul, smul_smul, mul_assoc, mul_comm (w i) (Real.exp _),
    ← mul_assoc]

end ShiftedSemigroupAlgebra

section ScalarIntegrals

/-- Scalar logarithmic integral representation: for any $\delta > 0$ and $\mu > 0$,
$\log \mu = \log \delta + \int_0^1 \frac{\mu - \delta}{\theta (\mu - \delta) + \delta} d\theta$. -/
theorem scalar_log_eq_log_add_integral {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) :
    Real.log μ = Real.log δ + ∫ θ in (0 : ℝ)..1, (μ - δ) / (θ * (μ - δ) + δ) := by
  have hden_pos : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 0 < θ * (μ - δ) + δ := by
    intro θ hθ
    have hrew : θ * (μ - δ) + δ = (1 - θ) * δ + θ * μ := by ring
    rw [hrew]
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · simpa using hδ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) hδ.le) (mul_pos h0 hμ)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ Real.log (t * (μ - δ) + δ))
        ((μ - δ) / (θ * (μ - δ) + δ)) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have hlin : HasDerivAt (fun t : ℝ ↦ t * (μ - δ) + δ) (μ - δ) θ := by
      simpa using ((hasDerivAt_id θ).mul_const (μ - δ)).add_const δ
    exact hlin.log (hden_pos θ hθ).ne'
  have hcont : ContinuousOn (fun θ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦ (hden_pos θ hθ).ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  simp only [one_mul, sub_add_cancel, zero_mul, zero_add] at hint
  linarith

private lemma scalar_balakrishnan_integrableOn {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hμ : 0 < μ) :
    IntegrableOn (fun θ : ℝ ↦ θ ^ (-α) / (θ + μ)) (Ioi 0) := by
  simpa [sub_eq_add_neg] using TauCeti.integrableOn_rpow_div_add (1 - α) μ
    (sub_pos.mpr hα1) (by linarith) hμ

private lemma scalar_balakrishnan_integral {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) :
    (Real.sin (α * Real.pi) / Real.pi) * ∫ θ in Ioi (0 : ℝ), θ ^ (-α) / (θ + μ) =
      μ ^ (-α) := by
  have hint := TauCeti.integral_rpow_div_add (1 - α) μ (sub_pos.mpr hα1) (by linarith) hμ
  have hexp : (1 - α) - 1 = -α := by ring
  have hsin : Real.sin (Real.pi * (1 - α)) = Real.sin (α * Real.pi) := by
    rw [mul_sub, mul_one, Real.sin_pi_sub, mul_comm]
  have hsin_pos : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  rw [hexp, hsin] at hint
  rw [hint]
  field_simp [hsin_pos.ne', Real.pi_ne_zero]

private lemma scalar_semigroup_integral {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    ∫ θ in Ioi (0 : ℝ), θ ^ (α - 1) * Real.exp (-(θ * μ)) = μ ^ (-α) * Real.Gamma α := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := α - 1) (b := μ)
    one_pos (by linarith) hμ
  have hcongr : ∫ θ in Ioi (0 : ℝ), θ ^ (α - 1) * Real.exp (-(θ * μ)) =
      ∫ θ in Ioi (0 : ℝ), θ ^ (α - 1) * Real.exp (-μ * θ ^ (1 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ ?_
    rw [Real.rpow_one, mul_comm θ μ, neg_mul]
  rw [hcongr, h]
  have h1 : -(α - 1 + 1) / 1 = -α := by ring
  have h2 : (α - 1 + 1) / 1 = α := by ring
  rw [h1, h2, div_one, mul_one]

private lemma scalar_semigroup_integrableOn {α μ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    IntegrableOn (fun θ : ℝ ↦ θ ^ (α - 1) * Real.exp (-(θ * μ))) (Ioi 0) := by
  refine Integrable.of_integral_ne_zero ?_
  rw [scalar_semigroup_integral hα hμ]
  have hgam : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  positivity

end ScalarIntegrals

section OperatorIntegrals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

private lemma smul_one_add_eq_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (θ : ℝ) :
    θ • (1 : H →L[ℝ] H) + A = cfc (fun μ : ℝ ↦ θ + μ) A := by
  rw [cfc_add A (fun _ : ℝ ↦ θ) (fun μ : ℝ ↦ μ)
      ((A.finite_spectrum ℝ).continuousOn _) ((A.finite_spectrum ℝ).continuousOn _),
    cfc_const θ A hA, Algebra.algebraMap_eq_smul_one, cfc_id' ℝ A]

private lemma ringInverse_smul_one_add {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {θ : ℝ} (hθ : 0 < θ) :
    Ring.inverse (θ • (1 : H →L[ℝ] H) + A) = cfc (fun μ : ℝ ↦ (θ + μ)⁻¹) A := by
  have hA := hsp.isSelfAdjoint
  rw [smul_one_add_eq_cfc hA θ]
  exact ringInverse_cfc_eq hA fun μ hμ ↦ (add_pos hθ (hsp.spectrum_pos hμ)).ne'

private lemma balakrishnan_integrand_eq_cfc {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {θ : ℝ} (hθ : 0 < θ) :
    θ ^ (-α) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A) =
      cfc (fun μ : ℝ ↦ θ ^ (-α) / (θ + μ)) A := by
  rw [ringInverse_smul_one_add hsp hθ, ← cfc_const_mul (θ ^ (-α)) (fun μ : ℝ ↦ (θ + μ)⁻¹) A
    ((A.finite_spectrum ℝ).continuousOn _)]
  simp_rw [div_eq_mul_inv]

/-- Integrability of the Balakrishnan integrand $\theta^{-\alpha} (\theta I + A)^{-1}$ on
$(0, \infty)$ for a strictly positive self-adjoint operator $A$ and $0 < \alpha < 1$. -/
theorem integrableOn_balakrishnan {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun θ : ℝ ↦ θ ^ (-α) • Ring.inverse (θ • 1 + A)) (Ioi 0) := by
  have hint := integrableOn_cfc_of_finite_spectrum hsp.isSelfAdjoint (s := Ioi 0)
    (g := fun θ μ ↦ θ ^ (-α) / (θ + μ)) fun μ hμ ↦
      scalar_balakrishnan_integrableOn hα0 hα1 (hsp.spectrum_pos hμ)
  exact hint.congr_fun (fun θ hθ ↦ (balakrishnan_integrand_eq_cfc hsp α hθ).symm)
    measurableSet_Ioi

/-- Balakrishnan integral representation of a negative fractional operator power:
$A^{-\alpha} = \frac{\sin(\alpha \pi)}{\pi} \int_0^\infty \theta^{-\alpha} (\theta I + A)^{-1}
d\theta$ for a strictly positive self-adjoint operator $A$ and $0 < \alpha < 1$. -/
theorem rpow_neg_eq_balakrishnan {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    A ^ (-α) = (Real.sin (α * Real.pi) / Real.pi) •
      ∫ θ in Ioi (0 : ℝ), θ ^ (-α) • Ring.inverse (θ • 1 + A) := by
  have hA := hsp.isSelfAdjoint
  have hcongr : ∫ θ in Ioi (0 : ℝ), θ ^ (-α) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A) =
      ∫ θ in Ioi (0 : ℝ), cfc (fun μ : ℝ ↦ θ ^ (-α) / (θ + μ)) A :=
    setIntegral_congr_fun measurableSet_Ioi fun θ hθ ↦ balakrishnan_integrand_eq_cfc hsp α hθ
  rw [hcongr, cfc_setIntegral_of_integrableOn hA fun μ hμ ↦
      scalar_balakrishnan_integrableOn hα0 hα1 (hsp.spectrum_pos hμ),
    ← cfc_const_mul (Real.sin (α * Real.pi) / Real.pi) _ A
      ((A.finite_spectrum ℝ).continuousOn _),
    CFC.rpow_eq_cfc_real hsp.nonneg]
  exact (cfc_congr fun μ hμ ↦ scalar_balakrishnan_integral hα0 hα1 (hsp.spectrum_pos hμ)).symm

/-- Spectral `cfc` representation and coefficient positivity for the Balakrishnan rational
quadrature when weights $w_i > 0$, nodes $\theta_i > 0$, and $0 < \alpha < 1$. -/
theorem cfc_balakrishnan_quadrature {m : ℕ} {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (w θ : Fin m → ℝ)
    (hw : ∀ i, 0 < w i) (hθ : ∀ i, 0 < θ i) :
    (∀ i, 0 < (Real.sin (α * Real.pi) / Real.pi) * w i * θ i ^ (-α) ∧ 0 < θ i) ∧
      ∑ i, ((Real.sin (α * Real.pi) / Real.pi) * w i * θ i ^ (-α)) •
          Ring.inverse (θ i • 1 + A) =
        cfc (fun μ ↦ ∑ i, ((Real.sin (α * Real.pi) / Real.pi) * w i * θ i ^ (-α)) /
          (θ i + μ)) A := by
  have hsin : 0 < Real.sin (α * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hα0 Real.pi_pos) (by nlinarith [Real.pi_pos])
  refine ⟨fun i ↦ ⟨mul_pos (mul_pos (div_pos hsin Real.pi_pos) (hw i))
    (Real.rpow_pos_of_pos (hθ i) (-α)), hθ i⟩, ?_⟩
  have hterm : ∀ i : Fin m,
      ((Real.sin (α * Real.pi) / Real.pi) * w i * θ i ^ (-α)) •
          Ring.inverse (θ i • (1 : H →L[ℝ] H) + A) =
        cfc (fun μ ↦ ((Real.sin (α * Real.pi) / Real.pi) * w i * θ i ^ (-α)) /
          (θ i + μ)) A := by
    intro i
    rw [ringInverse_smul_one_add hsp (hθ i), ← cfc_const_mul _ _ A
      ((A.finite_spectrum ℝ).continuousOn _)]
    simp_rw [div_eq_mul_inv]
  simp_rw [hterm]
  rw [← cfc_sum_univ _ A fun i ↦ (A.finite_spectrum ℝ).continuousOn _]
  exact cfc_congr fun μ _ ↦ by simp only [Finset.sum_apply]

/-- Integrability of the exponentially substituted Balakrishnan integrand
$\exp((1 - \alpha)\eta)(\exp(\eta) I + A)^{-1}$ over $(-\infty, \infty)$. -/
theorem integrable_balakrishnan_exp {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Integrable (fun η : ℝ ↦ Real.exp ((1 - α) * η) • Ring.inverse (Real.exp η • 1 + A)) := by
  have hcomp := (integrable_comp_exp
    (fun θ : ℝ ↦ θ ^ (-α) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A))).mpr
      (integrableOn_balakrishnan hsp hα0 hα1)
  refine hcomp.congr (Eventually.of_forall fun η ↦ ?_)
  exact (exp_balakrishnan_integrand_eq A α η).symm

/-- Exponentially substituted Balakrishnan integral representation on $(-\infty, \infty)$:
$A^{-\alpha} = \frac{\sin(\alpha \pi)}{\pi} \int_{-\infty}^\infty
\exp((1 - \alpha)\eta) (\exp(\eta) I + A)^{-1} d\eta$. -/
theorem rpow_neg_eq_balakrishnan_exp {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    A ^ (-α) = (Real.sin (α * Real.pi) / Real.pi) •
      ∫ η : ℝ, Real.exp ((1 - α) * η) • Ring.inverse (Real.exp η • 1 + A) := by
  have hint := integral_comp_exp (fun θ : ℝ ↦ θ ^ (-α) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A))
  have hcongr : ∫ η : ℝ, Real.exp ((1 - α) * η) • Ring.inverse (Real.exp η • (1 : H →L[ℝ] H) + A) =
      ∫ η : ℝ, Real.exp η • ((Real.exp η) ^ (-α) • Ring.inverse (Real.exp η • 1 + A)) :=
    integral_congr_ae (Eventually.of_forall fun η ↦ exp_balakrishnan_integrand_eq A α η)
  rw [hcongr, hint, ← rpow_neg_eq_balakrishnan hsp hα0 hα1]

private lemma cayley_image_Ioo {μ : ℝ} (hμ : 0 < μ) :
    (fun η : ℝ ↦ μ * (1 - η) / (1 + η)) '' Ioo (-1 : ℝ) 1 = Ioi 0 := by
  ext θ
  constructor
  · rintro ⟨η, hη, rfl⟩
    exact div_pos (mul_pos hμ (sub_pos.mpr hη.2)) (by linarith [hη.1])
  · intro hθ
    have hθ0 : 0 < θ := hθ
    have hsum : 0 < μ + θ := add_pos hμ hθ0
    refine ⟨(μ - θ) / (μ + θ), ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hsum]
      linarith
    · rw [div_lt_one hsum]
      linarith
    · have h1 : 1 - (μ - θ) / (μ + θ) = 2 * θ / (μ + θ) := by
        field_simp [hsum.ne']
        ring
      have h2 : 1 + (μ - θ) / (μ + θ) = 2 * μ / (μ + θ) := by
        field_simp [hsum.ne']
        ring
      dsimp only
      rw [h1, h2]
      field_simp [hsum.ne', hμ.ne']

private lemma cayley_injOn {μ : ℝ} (hμ : 0 < μ) :
    InjOn (fun η : ℝ ↦ μ * (1 - η) / (1 + η)) (Ioo (-1 : ℝ) 1) := by
  intro x hx y hy hxy
  have hx1 : 1 + x ≠ 0 := by linarith [hx.1]
  have hy1 : 1 + y ≠ 0 := by linarith [hy.1]
  have hcross : μ * (1 - x) * (1 + y) = μ * (1 - y) * (1 + x) := by
    have hdiv := (div_eq_div_iff hx1 hy1).mp hxy
    linarith
  have hmul : μ * (y - x) = μ * (x - y) := by linarith
  have heq : y - x = x - y := mul_left_cancel₀ hμ.ne' hmul
  linarith

private lemma cayley_hasDerivWithinAt {μ η : ℝ} (hη : η ∈ Ioo (-1 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ ↦ μ * (1 - t) / (1 + t))
      (-2 * μ / (1 + η) ^ 2) (Ioo (-1 : ℝ) 1) η := by
  have h1 : 1 + η ≠ 0 := by linarith [hη.1]
  have hnum : HasDerivAt (fun t : ℝ ↦ μ * (1 - t)) (-μ) η := by
    simpa using ((hasDerivAt_id η).const_sub 1).const_mul μ
  have hden : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 η := by
    simpa using (hasDerivAt_id η).const_add 1
  refine ((hnum.div hden h1).congr_deriv ?_).hasDerivWithinAt
  ring

private lemma isUnit_smul_one_add {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {θ : ℝ} (hθ : 0 < θ) : IsUnit (θ • (1 : H →L[ℝ] H) + A) :=
  ((IsStrictlyPositive.smul hθ isStrictlyPositive_one).add_nonneg_real hsp.nonneg).isUnit

private lemma cayley_integrand_eq {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α μ η : ℝ} (hμ : 0 < μ) (hη : η ∈ Ioo (-1 : ℝ) 1) :
    |-2 * μ / (1 + η) ^ 2| •
        ((μ * (1 - η) / (1 + η)) ^ (-α) •
          Ring.inverse ((μ * (1 - η) / (1 + η)) • (1 : H →L[ℝ] H) + A)) =
      (2 * μ ^ (1 - α)) •
        (((1 - η) ^ (-α) * (1 + η) ^ (α - 1)) •
          Ring.inverse ((μ * (1 - η)) • 1 + (1 + η) • A)) := by
  have h1m : 0 < 1 - η := sub_pos.mpr hη.2
  have h1p : 0 < 1 + η := by linarith [hη.1]
  have hφ : 0 < μ * (1 - η) / (1 + η) := div_pos (mul_pos hμ h1m) h1p
  have hunit : IsUnit ((μ * (1 - η) / (1 + η)) • (1 : H →L[ℝ] H) + A) :=
    isUnit_smul_one_add hsp hφ
  have hinv : Ring.inverse ((μ * (1 - η)) • (1 : H →L[ℝ] H) + (1 + η) • A) =
      (1 + η)⁻¹ • Ring.inverse ((μ * (1 - η) / (1 + η)) • 1 + A) := by
    have hsmul : (μ * (1 - η)) • (1 : H →L[ℝ] H) + (1 + η) • A =
        (1 + η) • ((μ * (1 - η) / (1 + η)) • 1 + A) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ h1p.ne']
    rw [hsmul, ringInverse_smul_of_isUnit h1p.ne' hunit]
  rw [hinv, smul_smul, smul_smul, smul_smul]
  congr 1
  have habs : |-2 * μ / (1 + η) ^ 2| = 2 * μ / (1 + η) ^ 2 := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (1 + η)), show -2 * μ = -(2 * μ) by ring, abs_neg,
      abs_of_pos (mul_pos two_pos hμ)]
  have hrpow1 : (μ * (1 - η) / (1 + η)) ^ (-α) =
      μ ^ (-α) * (1 - η) ^ (-α) / (1 + η) ^ (-α) := by
    rw [Real.div_rpow (mul_pos hμ h1m).le h1p.le, Real.mul_rpow hμ.le h1m.le]
  have hp1 : μ ^ (1 - α) = μ * μ ^ (-α) := by
    rw [sub_eq_add_neg, Real.rpow_add hμ, Real.rpow_one]
  have hp2 : (1 + η) ^ (α - 1) = (1 + η) ^ α * (1 + η)⁻¹ := by
    rw [sub_eq_add_neg, Real.rpow_add h1p, Real.rpow_neg_one]
  have hp3 : ((1 + η) ^ (-α))⁻¹ = (1 + η) ^ α := by
    rw [Real.rpow_neg h1p.le, inv_inv]
  rw [habs, hrpow1, hp1, hp2, div_eq_mul_inv, div_eq_mul_inv, hp3,
    show (1 + η) ^ (2 : ℕ) = (1 + η) * (1 + η) by ring]
  field_simp [h1p.ne']

/-- Interval integrability on $[-1, 1]$ of the Cayley-substituted Balakrishnan integrand
$(1 - \eta)^{-\alpha} (1 + \eta)^{\alpha - 1} (\mu (1 - \eta) I + (1 + \eta) A)^{-1}$. -/
theorem intervalIntegrable_balakrishnan_cayley {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) :
    IntervalIntegrable (fun η : ℝ ↦ ((1 - η) ^ (-α) * (1 + η) ^ (α - 1)) •
      Ring.inverse ((μ * (1 - η)) • 1 + (1 + η) • A)) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun η hη ↦ cayley_hasDerivWithinAt hη) (cayley_injOn hμ)
    (fun θ : ℝ ↦ θ ^ (-α) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A))).mp
      (by rw [cayley_image_Ioo hμ]; exact integrableOn_balakrishnan hsp hα0 hα1)
  have h2 : IntegrableOn (fun η : ℝ ↦ (2 * μ ^ (1 - α)) •
      (((1 - η) ^ (-α) * (1 + η) ^ (α - 1)) •
        Ring.inverse ((μ * (1 - η)) • 1 + (1 + η) • A))) (Ioo (-1) 1) :=
    h1.congr_fun (fun η hη ↦ cayley_integrand_eq hsp hμ hη) measurableSet_Ioo
  exact (integrable_smul_iff (mul_pos two_pos (Real.rpow_pos_of_pos hμ _)).ne' _).mp h2

/-- Cayley bounded-interval representation on $[-1, 1]$:
$A^{-\alpha} = \frac{2 \mu^{1-\alpha} \sin(\pi \alpha)}{\pi} \int_{-1}^1
(1 - \eta)^{-\alpha} (1 + \eta)^{\alpha - 1} (\mu (1 - \eta) I + (1 + \eta) A)^{-1} d\eta$. -/
theorem rpow_neg_eq_balakrishnan_cayley {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α μ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hμ : 0 < μ) :
    A ^ (-α) = (2 * μ ^ (1 - α) * Real.sin (Real.pi * α) / Real.pi) •
      ∫ η in (-1 : ℝ)..1, ((1 - η) ^ (-α) * (1 + η) ^ (α - 1)) •
        Ring.inverse ((μ * (1 - η)) • 1 + (1 + η) • A) := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun η hη ↦ cayley_hasDerivWithinAt hη) (cayley_injOn hμ)
    (fun θ : ℝ ↦ θ ^ (-α) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A))
  rw [cayley_image_Ioo hμ] at hcov
  have hcongr :
      ∫ η in Ioo (-1 : ℝ) 1, |-2 * μ / (1 + η) ^ 2| •
          ((μ * (1 - η) / (1 + η)) ^ (-α) •
            Ring.inverse ((μ * (1 - η) / (1 + η)) • (1 : H →L[ℝ] H) + A)) =
        (2 * μ ^ (1 - α)) • ∫ η in (-1 : ℝ)..1,
          ((1 - η) ^ (-α) * (1 + η) ^ (α - 1)) •
            Ring.inverse ((μ * (1 - η)) • 1 + (1 + η) • A) := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun η hη ↦ cayley_integrand_eq hsp hμ hη),
      integral_smul, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      integral_Ioc_eq_integral_Ioo]
  rw [hcongr] at hcov
  rw [rpow_neg_eq_balakrishnan hsp hα0 hα1, hcov, smul_smul, mul_comm α Real.pi]
  congr 1
  ring

/-- Strict positivity of the smooth-substitution operator pencil
$\eta^{1/(1-\alpha)} I + (1 - \eta)^{\kappa/\alpha} A$ for every $\eta \in [0, 1]$,
$0 < \alpha < 1$, $\kappa > 0$, and strictly positive $A$. -/
theorem isStrictlyPositive_smoothSubst_pencil {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    IsStrictlyPositive ((η ^ (1 / (1 - α))) • 1 + ((1 - η) ^ (κ / α)) • A) := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  have hq : 0 < κ / α := div_pos hκ hα0
  rcases eq_or_lt_of_le hη.1 with rfl | hη0
  · rw [Real.zero_rpow hp.ne', zero_smul, zero_add, sub_zero, Real.one_rpow, one_smul]
    exact hsp
  · rcases eq_or_lt_of_le hη.2 with rfl | hη1
    · rw [Real.one_rpow, one_smul, sub_self, Real.zero_rpow hq.ne', zero_smul, add_zero]
      exact isStrictlyPositive_one
    · have ha : 0 < η ^ (1 / (1 - α)) := Real.rpow_pos_of_pos hη0 _
      have hb : 0 ≤ (1 - η) ^ (κ / α) := Real.rpow_nonneg (sub_nonneg.mpr hη.2) _
      exact (IsStrictlyPositive.smul ha isStrictlyPositive_one).add_nonneg_real
        (smul_nonneg hb hsp.nonneg)

/-- Continuity on $[0, 1]$ of the smooth-substitution Balakrishnan integrand for $\kappa > 1$,
$0 < \alpha < 1$, and strictly positive $A$. -/
theorem continuousOn_balakrishnan_smooth {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) :
    ContinuousOn (fun η : ℝ ↦
      ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
        Ring.inverse ((η ^ (1 / (1 - α))) • 1 + ((1 - η) ^ (κ / α)) • A))
      (Set.Icc (0 : ℝ) 1) := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  have hq : 0 < κ / α := div_pos (by linarith) hα0
  have hkm : 0 < κ - 1 := sub_pos.mpr hκ
  have hcont_pow1 : Continuous (fun η : ℝ ↦ η ^ (1 / (1 - α))) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp.le
  have hcont_pow2 : Continuous (fun η : ℝ ↦ (1 - η) ^ (κ / α)) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq.le
  have hcont_pencil : Continuous (fun η : ℝ ↦
      (η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A) :=
    (hcont_pow1.smul continuous_const).add (hcont_pow2.smul continuous_const)
  have hcont_inv : ContinuousOn (fun η : ℝ ↦
      Ring.inverse ((η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A))
      (Set.Icc (0 : ℝ) 1) := by
    intro η hη
    have hunit : IsUnit ((η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A) :=
      (isStrictlyPositive_smoothSubst_pencil hsp hα0 hα1 (by linarith) hη).isUnit
    have hci : ContinuousAt Ring.inverse
        ((η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A) := by
      rw [← hunit.unit_spec]
      exact NormedRing.inverse_continuousAt hunit.unit
    exact ContinuousAt.comp_continuousWithinAt (g := Ring.inverse)
      (f := fun t : ℝ ↦ (t ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - t) ^ (κ / α)) • A)
      hci hcont_pencil.continuousWithinAt
  have hcont_scalar : Continuous (fun η : ℝ ↦
      (1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) :=
    ((continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hkm.le).mul
      (continuous_const.add (continuous_const.mul continuous_id))
  exact hcont_scalar.continuousOn.smul hcont_inv

/-- Interval integrability on $[0, 1]$ of the smooth-substitution Balakrishnan integrand. -/
theorem intervalIntegrable_balakrishnan_smooth {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) :
    IntervalIntegrable (fun η : ℝ ↦
      ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
        Ring.inverse ((η ^ (1 / (1 - α))) • 1 + ((1 - η) ^ (κ / α)) • A))
      volume 0 1 :=
  (continuousOn_balakrishnan_smooth hsp hα0 hα1 hκ).intervalIntegrable_of_Icc zero_le_one

private lemma smoothSubst_strictMonoOn {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) :
    StrictMonoOn (fun η : ℝ ↦ η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) (Ioo (0 : ℝ) 1) := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  have hq : 0 < κ / α := div_pos hκ hα0
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx.1.le
  have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
  have hy1 : 0 < 1 - y := sub_pos.mpr hy.2
  have hnum : x ^ (1 / (1 - α)) < y ^ (1 / (1 - α)) := Real.rpow_lt_rpow hx0 hxy hp
  have hden : (1 - y) ^ (κ / α) < (1 - x) ^ (κ / α) :=
    Real.rpow_lt_rpow hy1.le (by linarith) hq
  rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hx1 _) (Real.rpow_pos_of_pos hy1 _)]
  nlinarith [Real.rpow_nonneg hx0 (1 / (1 - α)), Real.rpow_pos_of_pos hy1 (κ / α)]

private lemma smoothSubst_image_Ioo {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 0 < κ) :
    (fun η : ℝ ↦ η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) '' Ioo (0 : ℝ) 1 = Ioi 0 := by
  have hp : 0 < 1 / (1 - α) := one_div_pos.mpr (sub_pos.mpr hα1)
  have hq : 0 < κ / α := div_pos hκ hα0
  let φ : ℝ → ℝ := fun η ↦ η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)
  have hcont1 : Continuous (fun η : ℝ ↦ η ^ (1 / (1 - α))) :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp.le
  have hcont2 : Continuous (fun η : ℝ ↦ (1 - η) ^ (κ / α)) :=
    (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr hq.le
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨η, hη, rfl⟩
    exact div_pos (Real.rpow_pos_of_pos hη.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hη.2) _)
  · have hcont : ContinuousOn φ (Ioo 0 1) :=
      hcont1.continuousOn.div hcont2.continuousOn fun η hη ↦
        (Real.rpow_pos_of_pos (sub_pos.mpr hη.2) _).ne'
    have ht0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun η : ℝ ↦ η ^ (1 / (1 - α))) (𝓝[>] 0) (𝓝 0) := by
        have h0 := (hcont1.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
        rwa [Real.zero_rpow hp.ne'] at h0
      have h2 : Tendsto (fun η : ℝ ↦ (1 - η) ^ (κ / α)) (𝓝[>] 0) (𝓝 1) := by
        simpa [Real.one_rpow] using (hcont2.tendsto 0).mono_left nhdsWithin_le_nhds
      have hdiv := h1.div h2 one_ne_zero
      rw [zero_div] at hdiv
      exact hdiv
    have ht1 : Tendsto φ (𝓝[<] 1) atTop := by
      have h1 : Tendsto (fun η : ℝ ↦ η ^ (1 / (1 - α))) (𝓝[<] 1) (𝓝 1) := by
        simpa [Real.one_rpow] using (hcont1.tendsto 1).mono_left nhdsWithin_le_nhds
      have hsub : Tendsto (fun η : ℝ ↦ (1 - η) ^ (κ / α)) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa [Real.zero_rpow hq.ne'] using (hcont2.tendsto 1).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with η (hη : η < 1)
          exact Real.rpow_pos_of_pos (sub_pos.mpr hη) _
      have hinv : Tendsto (fun η : ℝ ↦ ((1 - η) ^ (κ / α))⁻¹) (𝓝[<] 1) atTop :=
        tendsto_inv_nhdsGT_zero.comp hsub
      simpa [φ, div_eq_mul_inv] using h1.pos_mul_atTop zero_lt_one hinv
    have hl0 : 𝓝[>] (0 : ℝ) ≤ 𝓟 (Ioo 0 1) := by
      rw [le_principal_iff]
      exact Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one))
    have hl1 : 𝓝[<] (1 : ℝ) ≤ 𝓟 (Ioo 0 1) := by
      rw [le_principal_iff]
      exact Filter.inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin
    exact isPreconnected_Ioo.intermediate_value_Ioi hl0 hl1 hcont ht0 ht1

private lemma smoothSubst_hasDerivWithinAt {α κ η : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hη : η ∈ Ioo (0 : ℝ) 1) :
    HasDerivWithinAt (fun t : ℝ ↦ t ^ (1 / (1 - α)) / (1 - t) ^ (κ / α))
      ((1 - α)⁻¹ * (η ^ (1 / (1 - α) - 1) *
        (1 + (κ * ((1 - α) / α) - 1) * η) / (1 - η) ^ (κ / α + 1)))
      (Ioo 0 1) η := by
  have hη0 : 0 < η := hη.1
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / (1 - α)))
      ((1 / (1 - α)) * η ^ (1 / (1 - α) - 1)) η :=
    Real.hasDerivAt_rpow_const (Or.inl hη0.ne')
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (κ / α))
      ((κ / α) * (1 - η) ^ (κ / α - 1) * (-1)) η :=
    (Real.hasDerivAt_rpow_const (Or.inl h1η.ne')).comp η ((hasDerivAt_id η).const_sub 1)
  have hdiv := hd1.div hd2 (Real.rpow_pos_of_pos h1η _).ne'
  refine (hdiv.congr_deriv ?_).hasDerivWithinAt
  have hηpow : η ^ (1 / (1 - α)) = η ^ (1 / (1 - α) - 1) * η := by
    rw [← Real.rpow_add_one hη0.ne']
    ring_nf
  have h1pow : (1 - η) ^ (κ / α) = (1 - η) ^ (κ / α - 1) * (1 - η) := by
    rw [← Real.rpow_add_one h1η.ne']
    ring_nf
  have hden2 : ((1 - η) ^ (κ / α)) ^ 2 = (1 - η) ^ (κ / α + 1) * (1 - η) ^ (κ / α - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1η.le, ← Real.rpow_add h1η]
    congr 1
    push_cast
    ring
  rw [hden2, hηpow, h1pow]
  field_simp [hα0.ne', (sub_pos.mpr hα1).ne', h1η.ne',
    (Real.rpow_pos_of_pos h1η (κ / α - 1)).ne',
    (Real.rpow_pos_of_pos h1η (κ / α + 1)).ne']
  ring

private lemma smoothSubst_integrand_eq {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) (hη : η ∈ Ioo (0 : ℝ) 1) :
    |(1 - α)⁻¹ * (η ^ (1 / (1 - α) - 1) *
        (1 + (κ * ((1 - α) / α) - 1) * η) / (1 - η) ^ (κ / α + 1))| •
        ((η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) ^ (-α) •
          Ring.inverse ((η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) • (1 : H →L[ℝ] H) + A)) =
      (1 - α)⁻¹ • (((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
        Ring.inverse ((η ^ (1 / (1 - α))) • 1 + ((1 - η) ^ (κ / α)) • A)) := by
  have hη0 : 0 < η := hη.1
  have h1η : 0 < 1 - η := sub_pos.mpr hη.2
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hfac : 0 < 1 + (κ * ((1 - α) / α) - 1) * η := by
    have hrew : 1 + (κ * ((1 - α) / α) - 1) * η = (1 - η) + κ * ((1 - α) / α) * η := by ring
    rw [hrew]
    exact add_pos h1η (mul_pos (mul_pos (by linarith) (div_pos h1α hα0)) hη0)
  have hq : 0 < (1 - η) ^ (κ / α) := Real.rpow_pos_of_pos h1η _
  have hφ : 0 < η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α) :=
    div_pos (Real.rpow_pos_of_pos hη0 _) hq
  have hunit : IsUnit ((η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) • (1 : H →L[ℝ] H) + A) :=
    isUnit_smul_one_add hsp hφ
  have hinv : Ring.inverse ((η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A) =
      ((1 - η) ^ (κ / α))⁻¹ •
        Ring.inverse ((η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) • 1 + A) := by
    have hsmul : (η ^ (1 / (1 - α))) • (1 : H →L[ℝ] H) + ((1 - η) ^ (κ / α)) • A =
        ((1 - η) ^ (κ / α)) • ((η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) • 1 + A) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hq.ne']
    rw [hsmul, ringInverse_smul_of_isUnit hq.ne' hunit]
  rw [hinv, smul_smul, smul_smul, smul_smul]
  congr 1
  have habs : |(1 - α)⁻¹ * (η ^ (1 / (1 - α) - 1) *
      (1 + (κ * ((1 - α) / α) - 1) * η) / (1 - η) ^ (κ / α + 1))| =
      (1 - α)⁻¹ * (η ^ (1 / (1 - α) - 1) *
        (1 + (κ * ((1 - α) / α) - 1) * η) / (1 - η) ^ (κ / α + 1)) :=
    abs_of_pos (mul_pos (inv_pos.mpr h1α)
      (div_pos (mul_pos (Real.rpow_pos_of_pos hη0 _) hfac) (Real.rpow_pos_of_pos h1η _)))
  have hrpow : (η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) ^ (-α) =
      η ^ (-(α / (1 - α))) * (1 - η) ^ κ := by
    rw [Real.div_rpow (Real.rpow_nonneg hη0.le _) hq.le, ← Real.rpow_mul hη0.le,
      ← Real.rpow_mul h1η.le, div_eq_mul_inv, ← Real.rpow_neg h1η.le]
    congr 1
    · congr 1; ring
    · congr 1
      field_simp [hα0.ne']
  have hηcancel : η ^ (1 / (1 - α) - 1) * η ^ (-(α / (1 - α))) = 1 := by
    rw [← Real.rpow_add hη0]
    have hexp : 1 / (1 - α) - 1 + -(α / (1 - α)) = 0 := by
      field_simp [h1α.ne']
      ring
    rw [hexp, Real.rpow_zero]
  have h1cancel : (1 - η) ^ κ / (1 - η) ^ (κ / α + 1) =
      (1 - η) ^ (κ - 1) * ((1 - η) ^ (κ / α))⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg h1η.le, ← Real.rpow_neg h1η.le,
      ← Real.rpow_add h1η, ← Real.rpow_add h1η]
    congr 1
    ring
  rw [habs, hrpow]
  calc
    (1 - α)⁻¹ * (η ^ (1 / (1 - α) - 1) * (1 + (κ * ((1 - α) / α) - 1) * η) /
        (1 - η) ^ (κ / α + 1)) * (η ^ (-(α / (1 - α))) * (1 - η) ^ κ)
      = (1 - α)⁻¹ * (1 + (κ * ((1 - α) / α) - 1) * η) *
          (η ^ (1 / (1 - α) - 1) * η ^ (-(α / (1 - α)))) *
          ((1 - η) ^ κ / (1 - η) ^ (κ / α + 1)) := by ring
    _ = (1 - α)⁻¹ * (1 + (κ * ((1 - α) / α) - 1) * η) *
          ((1 - η) ^ κ / (1 - η) ^ (κ / α + 1)) := by rw [hηcancel, mul_one]
    _ = (1 - α)⁻¹ * ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) *
          ((1 - η) ^ (κ / α))⁻¹ := by
        rw [h1cancel]
        ring

/-- Smooth bounded-interval integral representation on $[0, 1]$ (``):
for $\kappa > 1$, $0 < \alpha < 1$, and strictly positive self-adjoint $A$,
$A^{-\alpha} = \frac{\sin(\pi\alpha)}{(1-\alpha)\pi} \int_0^1 (1-\eta)^{\kappa-1}
\bigl(1 + (\kappa \frac{1-\alpha}{\alpha} - 1)\eta\bigr)
\bigl(\eta^{\frac{1}{1-\alpha}} I + (1-\eta)^{\frac{\kappa}{\alpha}} A\bigr)^{-1} d\eta$. -/
theorem rpow_neg_eq_balakrishnan_smooth {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α κ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hκ : 1 < κ) :
    A ^ (-α) = (Real.sin (Real.pi * α) / ((1 - α) * Real.pi)) •
      ∫ η in (0 : ℝ)..1,
        ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
          Ring.inverse ((η ^ (1 / (1 - α))) • 1 + ((1 - η) ^ (κ / α)) • A) := by
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun η hη ↦ smoothSubst_hasDerivWithinAt hα0 hα1 hη)
    (smoothSubst_strictMonoOn hα0 hα1 (by linarith)).injOn
    (fun θ : ℝ ↦ θ ^ (-α) • Ring.inverse (θ • (1 : H →L[ℝ] H) + A))
  rw [smoothSubst_image_Ioo hα0 hα1 (by linarith)] at hcov
  have hcongr :
      ∫ η in Ioo (0 : ℝ) 1,
          |(1 - α)⁻¹ * (η ^ (1 / (1 - α) - 1) *
            (1 + (κ * ((1 - α) / α) - 1) * η) / (1 - η) ^ (κ / α + 1))| •
          ((η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) ^ (-α) •
            Ring.inverse ((η ^ (1 / (1 - α)) / (1 - η) ^ (κ / α)) • (1 : H →L[ℝ] H) + A)) =
        (1 - α)⁻¹ • ∫ η in (0 : ℝ)..1,
          ((1 - η) ^ (κ - 1) * (1 + (κ * ((1 - α) / α) - 1) * η)) •
            Ring.inverse ((η ^ (1 / (1 - α))) • 1 + ((1 - η) ^ (κ / α)) • A) := by
    rw [setIntegral_congr_fun measurableSet_Ioo
        (fun η hη ↦ smoothSubst_integrand_eq hsp hα0 hα1 hκ hη),
      integral_smul, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  rw [hcongr] at hcov
  rw [rpow_neg_eq_balakrishnan hsp hα0 hα1, hcov, smul_smul, mul_comm α Real.pi]
  congr 1
  field_simp

private lemma semigroup_integrand_eq_cfc {A : H →L[ℝ] H} (hA : IsSelfAdjoint A) (α θ : ℝ) :
    θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) =
      cfc (fun μ : ℝ ↦ θ ^ (α - 1) * Real.exp (-(θ * μ))) A := by
  have hneg : -(θ • A) = (-θ) • A := (neg_smul θ A).symm
  rw [hneg, exp_smul_eq_cfc hA (-θ), ← cfc_const_mul (θ ^ (α - 1)) _ A
    ((A.finite_spectrum ℝ).continuousOn _)]
  simp_rw [neg_mul]

/-- Integrability of the semigroup integrand $\theta^{\alpha - 1} \exp(-\theta A)$ on
$(0, \infty)$ for strictly positive self-adjoint $A$ and $\alpha > 0$. -/
theorem integrableOn_semigroup_rpow_neg {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) :
    IntegrableOn (fun θ : ℝ ↦ θ ^ (α - 1) • NormedSpace.exp (-(θ • A))) (Ioi 0) := by
  have hA := hsp.isSelfAdjoint
  have hint := integrableOn_cfc_of_finite_spectrum hA (s := Ioi 0)
    (g := fun θ μ ↦ θ ^ (α - 1) * Real.exp (-(θ * μ))) fun μ hμ ↦
      scalar_semigroup_integrableOn hα (hsp.spectrum_pos hμ)
  exact hint.congr_fun (fun θ _ ↦ (semigroup_integrand_eq_cfc hA α θ).symm) measurableSet_Ioi

/-- Semigroup integral representation of a negative fractional operator power (``):
$A^{-\alpha} = \frac{1}{\Gamma(\alpha)} \int_0^\infty \theta^{\alpha - 1} \exp(-\theta A) d\theta$
for strictly positive self-adjoint $A$ and $\alpha > 0$. -/
theorem rpow_neg_eq_semigroup {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) :
    A ^ (-α) = (Real.Gamma α)⁻¹ •
      ∫ θ in Ioi (0 : ℝ), θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) := by
  have hA := hsp.isSelfAdjoint
  have hcongr : ∫ θ in Ioi (0 : ℝ), θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) =
      ∫ θ in Ioi (0 : ℝ), cfc (fun μ : ℝ ↦ θ ^ (α - 1) * Real.exp (-(θ * μ))) A :=
    setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ semigroup_integrand_eq_cfc hA α θ
  rw [hcongr, cfc_setIntegral_of_integrableOn hA fun μ hμ ↦
      scalar_semigroup_integrableOn hα (hsp.spectrum_pos hμ),
    ← cfc_const_mul (Real.Gamma α)⁻¹ _ A ((A.finite_spectrum ℝ).continuousOn _),
    CFC.rpow_eq_cfc_real hsp.nonneg]
  refine (cfc_congr fun μ hμ ↦ ?_).symm
  have hgam : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  rw [scalar_semigroup_integral hα (hsp.spectrum_pos hμ), mul_comm (μ ^ (-α)), ← mul_assoc,
    inv_mul_cancel₀ hgam.ne', one_mul]

/-- Spectral `cfc` representation and coefficient positivity for the semigroup ES quadrature when
$w_i > 0$, $\theta_i > 0$, and $\alpha > 0$. -/
theorem cfc_semigroup_quadrature {m : ℕ} {A : H →L[ℝ] H} (hA : IsSelfAdjoint A)
    {α : ℝ} (hα : 0 < α) (w θ : Fin m → ℝ) (hw : ∀ i, 0 < w i) (hθ : ∀ i, 0 < θ i) :
    (∀ i, 0 < (Real.Gamma α)⁻¹ * w i ∧ 0 < θ i) ∧
      ∑ i, ((Real.Gamma α)⁻¹ * w i) • NormedSpace.exp (-(θ i • A)) =
        cfc (fun μ ↦ ∑ i, ((Real.Gamma α)⁻¹ * w i) * Real.exp (-(θ i * μ))) A := by
  have hgam : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  refine ⟨fun i ↦ ⟨mul_pos (inv_pos.mpr hgam) (hw i), hθ i⟩, ?_⟩
  have hterm : ∀ i : Fin m,
      ((Real.Gamma α)⁻¹ * w i) • NormedSpace.exp (-(θ i • A)) =
        cfc (fun μ ↦ ((Real.Gamma α)⁻¹ * w i) * Real.exp (-(θ i * μ))) A := by
    intro i
    rw [← neg_smul, exp_smul_eq_cfc hA (-(θ i)), ← cfc_const_mul _ _ A
      ((A.finite_spectrum ℝ).continuousOn _)]
    simp_rw [neg_mul]
  simp_rw [hterm]
  rw [← cfc_sum_univ _ A fun i ↦ (A.finite_spectrum ℝ).continuousOn _]
  exact cfc_congr fun μ _ ↦ by simp only [Finset.sum_apply]

private lemma shifted_semigroup_integrand_eq (A : H →L[ℝ] H) (α δ θ : ℝ) :
    (θ ^ (α - 1) * Real.exp (-(δ * θ))) • NormedSpace.exp (-(θ • (A - δ • 1))) =
      θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) := by
  rw [exp_neg_smul_sub_smul_one, smul_smul, mul_assoc, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, mul_one]

/-- Integrability of the shifted semigroup integrand
$\theta^{\alpha - 1} \exp(-\delta \theta) \exp(-\theta (A - \delta I))$ on $(0, \infty)$ for
strictly positive self-adjoint $A$, $\alpha > 0$, and any shift $\delta \in \mathbb{R}$. -/
theorem integrableOn_shifted_semigroup_rpow_neg {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (δ : ℝ) :
    IntegrableOn (fun θ : ℝ ↦
      (θ ^ (α - 1) * Real.exp (-(δ * θ))) • NormedSpace.exp (-(θ • (A - δ • 1)))) (Ioi 0) :=
  (integrableOn_semigroup_rpow_neg hsp hα).congr_fun
    (fun θ _ ↦ (shifted_semigroup_integrand_eq A α δ θ).symm) measurableSet_Ioi

/-- Shifted semigroup integral representation (``):
$A^{-\alpha} = \frac{1}{\Gamma(\alpha)} \int_0^\infty
\theta^{\alpha - 1} \exp(-\delta \theta) \exp(-\theta (A - \delta I)) d\theta$
for strictly positive self-adjoint $A$, $\alpha > 0$, and any shift $\delta \in \mathbb{R}$. -/
theorem rpow_neg_eq_shifted_semigroup {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {α : ℝ} (hα : 0 < α) (δ : ℝ) :
    A ^ (-α) = (Real.Gamma α)⁻¹ •
      ∫ θ in Ioi (0 : ℝ),
        (θ ^ (α - 1) * Real.exp (-(δ * θ))) • NormedSpace.exp (-(θ • (A - δ • 1))) := by
  have hcongr :
      ∫ θ in Ioi (0 : ℝ),
          (θ ^ (α - 1) * Real.exp (-(δ * θ))) • NormedSpace.exp (-(θ • (A - δ • 1))) =
        ∫ θ in Ioi (0 : ℝ), θ ^ (α - 1) • NormedSpace.exp (-(θ • A)) :=
    setIntegral_congr_fun measurableSet_Ioi fun θ _ ↦ shifted_semigroup_integrand_eq A α δ θ
  rw [hcongr, ← rpow_neg_eq_semigroup hsp hα]

private lemma log_rpow_integrand_eq_cfc {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {δ : ℝ} (hδ : 0 < δ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (θ • (A - δ • 1) + δ • 1) =
      cfc (fun μ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) A := by
  have hA := hsp.isSelfAdjoint
  have hsub : A - δ • (1 : H →L[ℝ] H) = cfc (fun μ : ℝ ↦ μ - δ) A := by
    rw [cfc_sub (fun μ : ℝ ↦ μ) (fun _ : ℝ ↦ δ) A ((A.finite_spectrum ℝ).continuousOn _)
      ((A.finite_spectrum ℝ).continuousOn _), cfc_id' ℝ A, cfc_const δ A hA,
      Algebra.algebraMap_eq_smul_one]
  have hden : θ • (A - δ • (1 : H →L[ℝ] H)) + δ • 1 =
      cfc (fun μ : ℝ ↦ θ * (μ - δ) + δ) A := by
    rw [cfc_add A (fun μ : ℝ ↦ θ * (μ - δ)) (fun _ : ℝ ↦ δ)
        ((A.finite_spectrum ℝ).continuousOn _) ((A.finite_spectrum ℝ).continuousOn _),
      cfc_const_mul θ (fun μ : ℝ ↦ μ - δ) A ((A.finite_spectrum ℝ).continuousOn _),
      ← hsub, cfc_const δ A hA, Algebra.algebraMap_eq_smul_one]
  have hnz : ∀ μ ∈ spectrum ℝ A, θ * (μ - δ) + δ ≠ 0 := by
    intro μ hμ
    have hrew : θ * (μ - δ) + δ = (1 - θ) * δ + θ * μ := by ring
    rw [hrew]
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · simpa using hδ.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) hδ.le)
        (mul_pos h0 (hsp.spectrum_pos hμ))).ne'
  rw [hden, ringInverse_cfc_eq hA hnz, hsub, ← cfc_mul _ _ A
    ((A.finite_spectrum ℝ).continuousOn _) ((A.finite_spectrum ℝ).continuousOn _)]
  simp_rw [div_eq_mul_inv]

private lemma scalar_log_rpow_intervalIntegrable {δ μ : ℝ} (hδ : 0 < δ) (hμ : 0 < μ) :
    IntervalIntegrable (fun θ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) volume 0 1 := by
  have hcont : ContinuousOn (fun θ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) (Set.Icc 0 1) := by
    refine ContinuousOn.div continuousOn_const (by fun_prop) fun θ hθ ↦ ?_
    have hrew : θ * (μ - δ) + δ = (1 - θ) * δ + θ * μ := by ring
    rw [hrew]
    rcases eq_or_lt_of_le hθ.1 with rfl | h0
    · simpa using hδ.ne'
    · exact (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hθ.2) hδ.le)
        (mul_pos h0 hμ)).ne'
  exact hcont.intervalIntegrable_of_Icc zero_le_one

/-- Interval integrability on $[0, 1]$ of the operator logarithm integrand
$(A - \delta I)(\theta(A - \delta I) + \delta I)^{-1}$ for strictly positive $A$ and
$\delta > 0$. -/
theorem intervalIntegrable_log_rpow {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    {δ : ℝ} (hδ : 0 < δ) :
    IntervalIntegrable
      (fun θ : ℝ ↦ (A - δ • 1) * Ring.inverse (θ • (A - δ • 1) + δ • 1)) volume 0 1 := by
  have hA := hsp.isSelfAdjoint
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ cfc (fun μ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) A) volume 0 1 :=
    intervalIntegrable_cfc_of_intervalIntegrable hA fun μ hμ ↦
      scalar_log_rpow_intervalIntegrable hδ (hsp.spectrum_pos hμ)
  refine hint.congr (fun θ hθ ↦ ?_)
  rw [Set.uIoc_of_le zero_le_one] at hθ
  exact (log_rpow_integrand_eq_cfc hsp hδ ⟨hθ.1.le, hθ.2⟩).symm

/-- Integral representation of $\log(A^\alpha)$ (``): for strictly positive $A$,
$\delta > 0$, and any $\alpha \in \mathbb{R}$,
$\log(A^\alpha) = (\alpha \log \delta) I + \alpha \int_0^1 (A - \delta I)
(\theta (A - \delta I) + \delta I)^{-1} d\theta$. -/
theorem log_rpow_eq_integral {A : H →L[ℝ] H} (hsp : IsStrictlyPositive A)
    (α : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    CFC.log (A ^ α) = (α * Real.log δ) • 1 +
      α • ∫ θ in (0 : ℝ)..1, (A - δ • 1) * Ring.inverse (θ • (A - δ • 1) + δ • 1) := by
  have hA := hsp.isSelfAdjoint
  have hcongr :
      ∫ θ in (0 : ℝ)..1,
          (A - δ • (1 : H →L[ℝ] H)) * Ring.inverse (θ • (A - δ • 1) + δ • 1) =
        ∫ θ in (0 : ℝ)..1, cfc (fun μ : ℝ ↦ (μ - δ) / (θ * (μ - δ) + δ)) A := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
    rw [Set.uIoc_of_le zero_le_one] at hθ
    exact log_rpow_integrand_eq_cfc hsp hδ ⟨hθ.1.le, hθ.2⟩
  rw [hcongr, cfc_intervalIntegral_of_intervalIntegrable hA fun μ hμ ↦
      scalar_log_rpow_intervalIntegrable hδ (hsp.spectrum_pos hμ),
    ← cfc_const_mul α _ A ((A.finite_spectrum ℝ).continuousOn _),
    ← Algebra.algebraMap_eq_smul_one, ← cfc_const (α * Real.log δ) A hA,
    ← cfc_add A _ _ ((A.finite_spectrum ℝ).continuousOn _)
      ((A.finite_spectrum ℝ).continuousOn _),
    log_rpow hsp α, CFC.log, ← cfc_const_mul α Real.log A
      ((A.finite_spectrum ℝ).continuousOn _)]
  refine (cfc_congr fun μ hμ ↦ ?_).symm
  rw [scalar_log_eq_log_add_integral hδ (hsp.spectrum_pos hμ)]
  ring

end OperatorIntegrals

end Papers.arxiv_2105_10432
