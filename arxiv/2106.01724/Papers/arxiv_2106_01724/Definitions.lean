module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yadong Zheng, "Liouville theorems to system
   of elliptic differential inequalities on the Heisenberg group", arXiv:2106.01724,
   https://arxiv.org/abs/2106.01724. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HeisenbergHeat.Group
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Monoid

/-!
# Foundations, Exponents, Domains, and Weak Solutions on the Heisenberg Group

This module provides the foundational definitions, algebraic exponent identities, domain and
half-space predicates, horizontal gradient, signed power nonlinearity, local horizontal Sobolev
space $W_{\mathrm{loc}}^{1,p}(\Omega)$, admissible test functions, and distributional weak
solutions (Definition 2.1) for the quasilinear elliptic system
$$
\begin{cases}
  \Delta_{\mathrm{H}} u^{m_1} + |\eta|_{\mathrm{H}}^{\gamma_1} |v|^p \le 0 & \text{in } \Omega, \\
  \Delta_{\mathrm{H}} v^{m_2} + |\eta|_{\mathrm{H}}^{\gamma_2} |u|^q \le 0 & \text{in } \Omega
\end{cases}
$$
on open domains $\Omega \subseteq \mathbf{H}_N$ of the $N$-dimensional Heisenberg group
`HeisenbergGroupN N` ($p > m_2 > 0$, $q > m_1 > 0$).

## Main declarations

- **Homogeneous dimension & scaling exponents**: `homDim`, `conjugateExp1`, `conjugateExp2`,
  `weightExp`, `criticalExp`, `sigmaI1`, `sigmaJ1`, `sigmaI2`, `sigmaJ2`, `sigmaI3`, `sigmaJ3`.
- **Algebraic exponent identities**: `one_lt_conjugateExp1`, `one_lt_conjugateExp2`,
  `one_lt_weightExp`, `conjugateExp1_le_weightExp`, `conjugateExp2_le_weightExp`,
  `one_sub_inv_conjugateExp1`, `one_sub_inv_conjugateExp2`, `one_sub_conjugateExp1`,
  `one_sub_conjugateExp2`, `sub_mul_pos`, `one_sub_mul_div_pos`,
  `sigmaI1_le_zero_or_sigmaJ1_le_zero_iff`, `sigmaI2_le_zero_or_sigmaJ2_le_zero_iff`,
  `sigmaI3_le_zero_or_sigmaJ3_le_zero_iff`.
- **Domains & half-spaces**: `wholeDomain`, `firstCoordHalfSpace`, `verticalHalfSpace`,
  `horizontalHalfSpace`, `tiltedVerticalHalfSpace`, openness theorems, and specialization
  identities `horizontalHalfSpace_single_zero_eq`, `tiltedVerticalHalfSpace_vertical_eq`.
- **Horizontal gradient, signed power & weak solutions**: `horizGradNormSq`, `horizGradNorm`,
  `horizGradInner`, `abs_horizGradInner_le`, `signedRpow`, `MemW1pLoc`, `IsAdmissibleTest`,
  `isAdmissibleTest_of_contDiff_tsupport_subset`, `IsWeakSolution`, `isWeakSolution_zero`,
  `stdBumpTest`, `isAdmissibleTest_stdBumpTest`.

## Source correspondence

* `main.tex` (`arXiv:2106.01724`):
  * Section 1 (Introduction): `wholeDomain` ($\Omega_1$), `firstCoordHalfSpace` ($\Omega_2$),
    `verticalHalfSpace` ($\Omega_3$), `homDim` ($Q = 2N + 2$), `criticalExp` ($\Lambda$),
    `weightExp` ($\alpha$), `horizontalHalfSpace`, and `tiltedVerticalHalfSpace` (Remark 1.4).
  * Section 2 (Preliminaries): `horizGradNormSq`, `horizGradNorm`, `horizGradInner`,
    `MemW1pLoc` ($W_{\mathrm{loc}}^{1,p}(\Omega)$), `IsAdmissibleTest`, `IsWeakSolution`
    (Definition 2.1), `conjugateExp1` ($\lambda_1$), and `conjugateExp2` ($\lambda_2$).
  * Sections 3–4: `sigmaI1`, `sigmaJ1`, `sigmaI2`, `sigmaJ2`, `sigmaI3`, `sigmaJ3`, and their
    equivalence with the critical dimension bounds $Q \le \Lambda$, $Q \le \Lambda - \alpha$, and
    $Q \le \Lambda - 2\alpha$.

## Formalization notes

None. (In `PaperLib.Analysis.HeisenbergHeat.Group`, left-invariant horizontal fields satisfy
$X_j = \partial_{x_j} - 2 y_j \partial_\tau$ and $Y_j = \partial_{y_j} + 2 x_j \partial_\tau$, which
are conjugated to $\partial_{x_j} + 2 y_j \partial_\tau$ and $\partial_{y_j} - 2 x_j \partial_\tau$
by the involutive group automorphism `HeisenbergGroupN.swapXY`; both conventions yield the same
sub-Laplacian $\Delta_{\mathrm{H}}$, horizontal gradient norm $|\nabla_{\mathrm{H}} f|$, Korányi
gauge $|\eta|_{\mathrm{H}}$, and half-space Liouville thresholds.)
-/

@[expose] public section

namespace Papers.arxiv_2106_01724

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Homogeneous Dimension and Critical Exponents -/

section Exponents

/-- The homogeneous dimension $Q = 2N + 2$ of $\mathbf{H}_N$ as a real number. -/
def homDim (N : ℕ) : ℝ := (HeisenbergGroupN.homDimNat N : ℝ)

/-- Definitional unfolding of `homDim`. -/
theorem homDim_def (N : ℕ) : homDim N = (HeisenbergGroupN.homDimNat N : ℝ) := rfl

/-- Explicit formula `homDim N = 2 * N + 2`. -/
theorem homDim_eq (N : ℕ) : homDim N = 2 * (N : ℝ) + 2 := by
  change ((2 * N + 2 : ℕ) : ℝ) = 2 * (N : ℝ) + 2
  push_cast
  ring

/-- Strict positivity `0 < homDim N` for every $N \in \mathbb{N}$. -/
theorem homDim_pos (N : ℕ) : 0 < homDim N := by
  rw [homDim_eq]; positivity

/-- Lower bound `2 ≤ homDim N` for every $N \in \mathbb{N}$. -/
theorem two_le_homDim (N : ℕ) : 2 ≤ homDim N := by
  rw [homDim_eq]; linarith [Nat.cast_nonneg (α := ℝ) N]

/-- First Hölder conjugate exponent $\lambda_1 = \frac{p}{p - m_2}$. -/
noncomputable def conjugateExp1 (p m₂ : ℝ) : ℝ := p / (p - m₂)

/-- Definitional unfolding of `conjugateExp1`. -/
theorem conjugateExp1_def (p m₂ : ℝ) : conjugateExp1 p m₂ = p / (p - m₂) := rfl

/-- Second Hölder conjugate exponent $\lambda_2 = \frac{q}{q - m_1}$. -/
noncomputable def conjugateExp2 (q m₁ : ℝ) : ℝ := q / (q - m₁)

/-- Definitional unfolding of `conjugateExp2`. -/
theorem conjugateExp2_def (q m₁ : ℝ) : conjugateExp2 q m₁ = q / (q - m₁) := rfl

/-- Boundary weight exponent $\alpha = \max\{\frac{p}{p - m_2}, \frac{q}{q - m_1}\}$. -/
noncomputable def weightExp (p q m₁ m₂ : ℝ) : ℝ :=
  max (conjugateExp1 p m₂) (conjugateExp2 q m₁)

/-- Definitional unfolding of `weightExp`. -/
theorem weightExp_def (p q m₁ m₂ : ℝ) :
    weightExp p q m₁ m₂ = max (conjugateExp1 p m₂) (conjugateExp2 q m₁) := rfl

/-- Critical homogeneous dimension threshold
$$\Lambda = 2 + \max\left\{
  \frac{m_1[m_2(\gamma_1 + 2) + p(\gamma_2 + 2)]}{pq - m_1 m_2},
  \frac{m_2[m_1(\gamma_2 + 2) + q(\gamma_1 + 2)]}{pq - m_1 m_2}
\right\}.$$ -/
noncomputable def criticalExp (p q m₁ m₂ γ₁ γ₂ : ℝ) : ℝ :=
  2 + max
    (m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂))
    (m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂))

/-- Definitional unfolding of `criticalExp`. -/
theorem criticalExp_def (p q m₁ m₂ γ₁ γ₂ : ℝ) :
    criticalExp p q m₁ m₂ γ₁ γ₂ =
      2 + max
        (m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂))
        (m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂)) := rfl

/-- Scaling exponent $\sigma_{I_1}$ for the first component on $\Omega_1 = \mathbf{H}_N$. -/
noncomputable def sigmaI1 (Q p q m₁ m₂ γ₁ γ₂ : ℝ) : ℝ :=
  Q * (p * q - m₁ * m₂) / (p * q) - m₁ * (p * γ₂ + m₂ * γ₁) / (p * q) - 2 * (m₁ + q) / q

/-- Definitional unfolding of `sigmaI1`. -/
theorem sigmaI1_def (Q p q m₁ m₂ γ₁ γ₂ : ℝ) :
    sigmaI1 Q p q m₁ m₂ γ₁ γ₂ =
      Q * (p * q - m₁ * m₂) / (p * q) - m₁ * (p * γ₂ + m₂ * γ₁) / (p * q) - 2 * (m₁ + q) / q :=
  rfl

/-- Scaling exponent $\sigma_{J_1}$ for the second component on $\Omega_1 = \mathbf{H}_N$. -/
noncomputable def sigmaJ1 (Q p q m₁ m₂ γ₁ γ₂ : ℝ) : ℝ :=
  Q * (p * q - m₁ * m₂) / (p * q) - m₂ * (q * γ₁ + m₁ * γ₂) / (p * q) - 2 * (m₂ + p) / p

/-- Definitional unfolding of `sigmaJ1`. -/
theorem sigmaJ1_def (Q p q m₁ m₂ γ₁ γ₂ : ℝ) :
    sigmaJ1 Q p q m₁ m₂ γ₁ γ₂ =
      Q * (p * q - m₁ * m₂) / (p * q) - m₂ * (q * γ₁ + m₁ * γ₂) / (p * q) - 2 * (m₂ + p) / p :=
  rfl

/-- Scaling exponent $\sigma_{I_2}$ for the first component on horizontal half-spaces. -/
noncomputable def sigmaI2 (Q p q m₁ m₂ γ₁ γ₂ : ℝ) : ℝ :=
  (weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
    m₁ * (p * γ₂ + m₂ * γ₁) / (p * q) - 2 * (m₁ + q) / q

/-- Definitional unfolding of `sigmaI2`. -/
theorem sigmaI2_def (Q p q m₁ m₂ γ₁ γ₂ : ℝ) :
    sigmaI2 Q p q m₁ m₂ γ₁ γ₂ =
      (weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
        m₁ * (p * γ₂ + m₂ * γ₁) / (p * q) - 2 * (m₁ + q) / q := rfl

/-- Scaling exponent $\sigma_{J_2}$ for the second component on horizontal half-spaces. -/
noncomputable def sigmaJ2 (Q p q m₁ m₂ γ₁ γ₂ : ℝ) : ℝ :=
  (weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
    m₂ * (q * γ₁ + m₁ * γ₂) / (p * q) - 2 * (m₂ + p) / p

/-- Definitional unfolding of `sigmaJ2`. -/
theorem sigmaJ2_def (Q p q m₁ m₂ γ₁ γ₂ : ℝ) :
    sigmaJ2 Q p q m₁ m₂ γ₁ γ₂ =
      (weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
        m₂ * (q * γ₁ + m₁ * γ₂) / (p * q) - 2 * (m₂ + p) / p := rfl

/-- Scaling exponent $\sigma_{I_3}$ for the first component on vertical half-spaces. -/
noncomputable def sigmaI3 (Q p q m₁ m₂ γ₁ γ₂ : ℝ) : ℝ :=
  (2 * weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
    m₁ * (p * γ₂ + m₂ * γ₁) / (p * q) - 2 * (m₁ + q) / q

/-- Definitional unfolding of `sigmaI3`. -/
theorem sigmaI3_def (Q p q m₁ m₂ γ₁ γ₂ : ℝ) :
    sigmaI3 Q p q m₁ m₂ γ₁ γ₂ =
      (2 * weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
        m₁ * (p * γ₂ + m₂ * γ₁) / (p * q) - 2 * (m₁ + q) / q := rfl

/-- Scaling exponent $\sigma_{J_3}$ for the second component on vertical half-spaces. -/
noncomputable def sigmaJ3 (Q p q m₁ m₂ γ₁ γ₂ : ℝ) : ℝ :=
  (2 * weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
    m₂ * (q * γ₁ + m₁ * γ₂) / (p * q) - 2 * (m₂ + p) / p

/-- Definitional unfolding of `sigmaJ3`. -/
theorem sigmaJ3_def (Q p q m₁ m₂ γ₁ γ₂ : ℝ) :
    sigmaJ3 Q p q m₁ m₂ γ₁ γ₂ =
      (2 * weightExp p q m₁ m₂ + Q) * (p * q - m₁ * m₂) / (p * q) -
        m₂ * (q * γ₁ + m₁ * γ₂) / (p * q) - 2 * (m₂ + p) / p := rfl

end Exponents

/-! ### 2. Algebraic Exponent Identities -/

section ExponentAlgebra

/-- When $0 < m_2 < p$, $\lambda_1 = \frac{p}{p - m_2} > 1$. -/
theorem one_lt_conjugateExp1 {p m₂ : ℝ} (hm₂ : 0 < m₂) (hp : m₂ < p) :
    1 < conjugateExp1 p m₂ := by
  rw [conjugateExp1_def, one_lt_div (sub_pos.mpr hp)]; linarith

/-- When $0 < m_1 < q$, $\lambda_2 = \frac{q}{q - m_1} > 1$. -/
theorem one_lt_conjugateExp2 {q m₁ : ℝ} (hm₁ : 0 < m₁) (hq : m₁ < q) :
    1 < conjugateExp2 q m₁ := by
  rw [conjugateExp2_def, one_lt_div (sub_pos.mpr hq)]; linarith

/-- $\lambda_1 \le \alpha$. -/
theorem conjugateExp1_le_weightExp (p q m₁ m₂ : ℝ) :
    conjugateExp1 p m₂ ≤ weightExp p q m₁ m₂ :=
  le_max_left _ _

/-- $\lambda_2 \le \alpha$. -/
theorem conjugateExp2_le_weightExp (p q m₁ m₂ : ℝ) :
    conjugateExp2 q m₁ ≤ weightExp p q m₁ m₂ :=
  le_max_right _ _

/-- When $0 < m_1 < q$ and $0 < m_2 < p$, $\alpha = \max\{\lambda_1, \lambda_2\} > 1$. -/
theorem one_lt_weightExp {p q m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : m₂ < p) (hq : m₁ < q) : 1 < weightExp p q m₁ m₂ :=
  (lt_min (one_lt_conjugateExp1 hm₂ hp) (one_lt_conjugateExp2 hm₁ hq)).trans_le min_le_max

/-- Dual conjugate exponent identity $1 - \frac{1}{\lambda_1} = \frac{m_2}{p}$. -/
theorem one_sub_inv_conjugateExp1 {p m₂ : ℝ} (hm₂ : 0 < m₂) (hp : m₂ < p) :
    1 - 1 / conjugateExp1 p m₂ = m₂ / p := by
  have hp0 : p ≠ 0 := (hm₂.trans hp).ne'
  have hsub : p - m₂ ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [conjugateExp1_def]
  field_simp
  ring

/-- Dual conjugate exponent identity $1 - \frac{1}{\lambda_2} = \frac{m_1}{q}$. -/
theorem one_sub_inv_conjugateExp2 {q m₁ : ℝ} (hm₁ : 0 < m₁) (hq : m₁ < q) :
    1 - 1 / conjugateExp2 q m₁ = m₁ / q := by
  have hq0 : q ≠ 0 := (hm₁.trans hq).ne'
  have hsub : q - m₁ ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [conjugateExp2_def]
  field_simp
  ring

/-- Identity $1 - \lambda_1 = -\frac{m_2}{p - m_2}$. -/
theorem one_sub_conjugateExp1 {p m₂ : ℝ} (hp : m₂ < p) :
    1 - conjugateExp1 p m₂ = -m₂ / (p - m₂) := by
  have hsub : p - m₂ ≠ 0 := sub_ne_zero.mpr hp.ne'
  rw [conjugateExp1_def]
  field_simp
  ring

/-- Identity $1 - \lambda_2 = -\frac{m_1}{q - m_1}$. -/
theorem one_sub_conjugateExp2 {q m₁ : ℝ} (hq : m₁ < q) :
    1 - conjugateExp2 q m₁ = -m₁ / (q - m₁) := by
  have hsub : q - m₁ ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [conjugateExp2_def]
  field_simp
  ring

/-- Strict positivity $pq - m_1 m_2 > 0$ when $0 < m_1 < q$ and $0 < m_2 < p$. -/
theorem sub_mul_pos {p q m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : m₂ < p) (hq : m₁ < q) : 0 < p * q - m₁ * m₂ := by
  nlinarith

/-- Strict positivity $1 - \frac{m_1 m_2}{pq} > 0$ when $0 < m_1 < q$ and $0 < m_2 < p$. -/
theorem one_sub_mul_div_pos {p q m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : m₂ < p) (hq : m₁ < q) : 0 < 1 - m₁ * m₂ / (p * q) := by
  have hpq : 0 < p * q := by nlinarith
  have hdet : 0 < p * q - m₁ * m₂ := sub_mul_pos hm₁ hm₂ hp hq
  rw [sub_pos, div_lt_one hpq]
  linarith

/-- Combined scaling exponent identity for $\sigma_{I_1}$. -/
theorem scalingExponent_I1 {Q p q m₁ m₂ γ₁ γ₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : m₂ < p) (hq : m₁ < q) :
    (m₁ / q) * (((1 - conjugateExp1 p m₂) * γ₁ + Q) / conjugateExp1 p m₂ - 2) +
      (((1 - conjugateExp2 q m₁) * γ₂ + Q) / conjugateExp2 q m₁ - 2) =
      sigmaI1 Q p q m₁ m₂ γ₁ γ₂ := by
  have hp0 : p ≠ 0 := (hm₂.trans hp).ne'
  have hq0 : q ≠ 0 := (hm₁.trans hq).ne'
  have hsub1 : p - m₂ ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hsub2 : q - m₁ ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [conjugateExp1_def, conjugateExp2_def, sigmaI1_def]
  field_simp
  ring

/-- Combined scaling exponent identity for $\sigma_{J_1}$. -/
theorem scalingExponent_J1 {Q p q m₁ m₂ γ₁ γ₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : m₂ < p) (hq : m₁ < q) :
    (((1 - conjugateExp1 p m₂) * γ₁ + Q) / conjugateExp1 p m₂ - 2) +
      (m₂ / p) * (((1 - conjugateExp2 q m₁) * γ₂ + Q) / conjugateExp2 q m₁ - 2) =
      sigmaJ1 Q p q m₁ m₂ γ₁ γ₂ := by
  have hp0 : p ≠ 0 := (hm₂.trans hp).ne'
  have hq0 : q ≠ 0 := (hm₁.trans hq).ne'
  have hsub1 : p - m₂ ≠ 0 := sub_ne_zero.mpr hp.ne'
  have hsub2 : q - m₁ ≠ 0 := sub_ne_zero.mpr hq.ne'
  rw [conjugateExp1_def, conjugateExp2_def, sigmaJ1_def]
  field_simp
  ring

private theorem sigmaI1_le_zero_iff {Q p q m₁ m₂ γ₁ γ₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : m₂ < p) (hq : m₁ < q) :
    sigmaI1 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ↔
      Q ≤ 2 + m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂) := by
  have hp0 : p ≠ 0 := (hm₂.trans hp).ne'
  have hq0 : q ≠ 0 := (hm₁.trans hq).ne'
  have hpq : 0 < p * q := by nlinarith
  have hdet : 0 < p * q - m₁ * m₂ := sub_mul_pos hm₁ hm₂ hp hq
  have hdet0 : p * q - m₁ * m₂ ≠ 0 := hdet.ne'
  have hid : sigmaI1 Q p q m₁ m₂ γ₁ γ₂ * (p * q) =
      (Q - (2 + m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂))) *
        (p * q - m₁ * m₂) := by
    rw [sigmaI1_def]
    field_simp
    ring
  constructor
  · intro h
    have h1 : (Q - (2 + m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂))) *
        (p * q - m₁ * m₂) ≤ 0 := by
      rw [← hid]; exact mul_nonpos_of_nonpos_of_nonneg h hpq.le
    have h2 : Q - (2 + m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂)) ≤ 0 :=
      nonpos_of_mul_nonpos_left h1 hdet
    linarith
  · intro h
    have h1 : (Q - (2 + m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂))) *
        (p * q - m₁ * m₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hdet.le
    rw [← hid] at h1
    exact nonpos_of_mul_nonpos_left h1 hpq

private theorem sigmaJ1_le_zero_iff {Q p q m₁ m₂ γ₁ γ₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hp : m₂ < p) (hq : m₁ < q) :
    sigmaJ1 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ↔
      Q ≤ 2 + m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂) := by
  have hp0 : p ≠ 0 := (hm₂.trans hp).ne'
  have hq0 : q ≠ 0 := (hm₁.trans hq).ne'
  have hpq : 0 < p * q := by nlinarith
  have hdet : 0 < p * q - m₁ * m₂ := sub_mul_pos hm₁ hm₂ hp hq
  have hdet0 : p * q - m₁ * m₂ ≠ 0 := hdet.ne'
  have hid : sigmaJ1 Q p q m₁ m₂ γ₁ γ₂ * (p * q) =
      (Q - (2 + m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂))) *
        (p * q - m₁ * m₂) := by
    rw [sigmaJ1_def]
    field_simp
    ring
  constructor
  · intro h
    have h1 : (Q - (2 + m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂))) *
        (p * q - m₁ * m₂) ≤ 0 := by
      rw [← hid]; exact mul_nonpos_of_nonpos_of_nonneg h hpq.le
    have h2 : Q - (2 + m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂)) ≤ 0 :=
      nonpos_of_mul_nonpos_left h1 hdet
    linarith
  · intro h
    have h1 : (Q - (2 + m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂))) *
        (p * q - m₁ * m₂) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hdet.le
    rw [← hid] at h1
    exact nonpos_of_mul_nonpos_left h1 hpq

/-- Equivalence $\sigma_{I_1} \le 0 \lor \sigma_{J_1} \le 0 \iff Q \le \Lambda$ for the whole
Heisenberg group $\Omega_1 = \mathbf{H}_N$. -/
theorem sigmaI1_le_zero_or_sigmaJ1_le_zero_iff {Q p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hp : m₂ < p) (hq : m₁ < q) :
    sigmaI1 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ∨ sigmaJ1 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ↔
      Q ≤ criticalExp p q m₁ m₂ γ₁ γ₂ := by
  rw [sigmaI1_le_zero_iff hm₁ hm₂ hp hq, sigmaJ1_le_zero_iff hm₁ hm₂ hp hq, criticalExp_def]
  set a := m₁ * (m₂ * (γ₁ + 2) + p * (γ₂ + 2)) / (p * q - m₁ * m₂)
  set b := m₂ * (m₁ * (γ₂ + 2) + q * (γ₁ + 2)) / (p * q - m₁ * m₂)
  rcases le_total a b with hab | hba
  · rw [max_eq_right hab]
    exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ Or.inr h⟩
  · rw [max_eq_left hba]
    exact ⟨fun h ↦ by rcases h with h | h <;> linarith, fun h ↦ Or.inl h⟩

/-- Equivalence $\sigma_{I_2} \le 0 \lor \sigma_{J_2} \le 0 \iff Q \le \Lambda - \alpha$ for
horizontal half-spaces. -/
theorem sigmaI2_le_zero_or_sigmaJ2_le_zero_iff {Q p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hp : m₂ < p) (hq : m₁ < q) :
    sigmaI2 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ∨ sigmaJ2 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ↔
      Q ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - weightExp p q m₁ m₂ := by
  change sigmaI1 (weightExp p q m₁ m₂ + Q) p q m₁ m₂ γ₁ γ₂ ≤ 0 ∨
      sigmaJ1 (weightExp p q m₁ m₂ + Q) p q m₁ m₂ γ₁ γ₂ ≤ 0 ↔ _
  rw [sigmaI1_le_zero_or_sigmaJ1_le_zero_iff hm₁ hm₂ hp hq]
  constructor <;> intro h <;> linarith

/-- Equivalence $\sigma_{I_3} \le 0 \lor \sigma_{J_3} \le 0 \iff Q \le \Lambda - 2\alpha$ for
vertical half-spaces. -/
theorem sigmaI3_le_zero_or_sigmaJ3_le_zero_iff {Q p q m₁ m₂ γ₁ γ₂ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hp : m₂ < p) (hq : m₁ < q) :
    sigmaI3 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ∨ sigmaJ3 Q p q m₁ m₂ γ₁ γ₂ ≤ 0 ↔
      Q ≤ criticalExp p q m₁ m₂ γ₁ γ₂ - 2 * weightExp p q m₁ m₂ := by
  change sigmaI1 (2 * weightExp p q m₁ m₂ + Q) p q m₁ m₂ γ₁ γ₂ ≤ 0 ∨
      sigmaJ1 (2 * weightExp p q m₁ m₂ + Q) p q m₁ m₂ γ₁ γ₂ ≤ 0 ↔ _
  rw [sigmaI1_le_zero_or_sigmaJ1_le_zero_iff hm₁ hm₂ hp hq]
  constructor <;> intro h <;> linarith

end ExponentAlgebra

/-! ### 3. Unbounded Domains and Half-Spaces in $\mathbf{H}_N$ -/

section Domains

/-- The whole Heisenberg group $\Omega_1 = \mathbf{H}_N$. -/
def wholeDomain (N : ℕ) : Set (HeisenbergGroupN N) := Set.univ

/-- Definitional unfolding of `wholeDomain`. -/
theorem wholeDomain_def (N : ℕ) : wholeDomain N = Set.univ := rfl

/-- The first-coordinate horizontal half-space $\Omega_2 = \{(x, y, \tau) \in \mathbf{H}_N :
x_1 > 0\}$ ($N \ge 1$). -/
def firstCoordHalfSpace (N : ℕ) (hN : 1 ≤ N) : Set (HeisenbergGroupN N) :=
  {η | 0 < η.x ⟨0, hN⟩}

/-- Definitional unfolding of `firstCoordHalfSpace`. -/
theorem firstCoordHalfSpace_def (N : ℕ) (hN : 1 ≤ N) :
    firstCoordHalfSpace N hN = {η | 0 < η.x ⟨0, hN⟩} := rfl

/-- The vertical half-space $\Omega_3 = \{(x, y, \tau) \in \mathbf{H}_N : \tau > 0\}$. -/
def verticalHalfSpace (N : ℕ) : Set (HeisenbergGroupN N) :=
  {η | 0 < η.τ}

/-- Definitional unfolding of `verticalHalfSpace`. -/
theorem verticalHalfSpace_def (N : ℕ) : verticalHalfSpace N = {η | 0 < η.τ} := rfl

/-- General horizontal half-space
$\{(x, y, \tau) \in \mathbf{H}_N : \langle a, x \rangle + \langle b, y \rangle + d > 0\}$. -/
def horizontalHalfSpace (N : ℕ) (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ) :
    Set (HeisenbergGroupN N) :=
  {η | 0 < inner ℝ a η.x + inner ℝ b η.y + d}

/-- Definitional unfolding of `horizontalHalfSpace`. -/
theorem horizontalHalfSpace_def (N : ℕ) (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ) :
    horizontalHalfSpace N a b d = {η | 0 < inner ℝ a η.x + inner ℝ b η.y + d} := rfl

/-- General non-horizontal (tilted vertical) half-space
$\{(x, y, \tau) \in \mathbf{H}_N : \langle a, x \rangle + \langle b, y \rangle + c \tau + d > 0\}$.
-/
def tiltedVerticalHalfSpace (N : ℕ) (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    Set (HeisenbergGroupN N) :=
  {η | 0 < inner ℝ a η.x + inner ℝ b η.y + c * η.τ + d}

/-- Definitional unfolding of `tiltedVerticalHalfSpace`. -/
theorem tiltedVerticalHalfSpace_def (N : ℕ) (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    tiltedVerticalHalfSpace N a b c d = {η | 0 < inner ℝ a η.x + inner ℝ b η.y + c * η.τ + d} := rfl

/-- `wholeDomain N` is open. -/
theorem isOpen_wholeDomain (N : ℕ) : IsOpen (wholeDomain N) := isOpen_univ

/-- `firstCoordHalfSpace N hN` is open. -/
theorem isOpen_firstCoordHalfSpace (N : ℕ) (hN : 1 ≤ N) :
    IsOpen (firstCoordHalfSpace N hN) := by
  have hcont : Continuous (fun η : HeisenbergGroupN N ↦ η.x ⟨0, hN⟩) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) ⟨0, hN⟩).comp
      (continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous)
  exact isOpen_lt continuous_const hcont

/-- `verticalHalfSpace N` is open. -/
theorem isOpen_verticalHalfSpace (N : ℕ) : IsOpen (verticalHalfSpace N) := by
  have hcont : Continuous (fun η : HeisenbergGroupN N ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  exact isOpen_lt continuous_const hcont

/-- `horizontalHalfSpace N a b d` is open. -/
theorem isOpen_horizontalHalfSpace (N : ℕ) (a b : EuclideanSpace ℝ (Fin N)) (d : ℝ) :
    IsOpen (horizontalHalfSpace N a b d) := by
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hcont : Continuous (fun η : HeisenbergGroupN N ↦ inner ℝ a η.x + inner ℝ b η.y + d) :=
    ((continuous_const.inner hx).add (continuous_const.inner hy)).add continuous_const
  exact isOpen_lt continuous_const hcont

/-- `tiltedVerticalHalfSpace N a b c d` is open. -/
theorem isOpen_tiltedVerticalHalfSpace (N : ℕ) (a b : EuclideanSpace ℝ (Fin N)) (c d : ℝ) :
    IsOpen (tiltedVerticalHalfSpace N a b c d) := by
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hτ : Continuous (fun η : HeisenbergGroupN N ↦ η.τ) :=
    continuous_snd.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have hcont : Continuous
      (fun η : HeisenbergGroupN N ↦ inner ℝ a η.x + inner ℝ b η.y + c * η.τ + d) :=
    (((continuous_const.inner hx).add (continuous_const.inner hy)).add
      (continuous_const.mul hτ)).add continuous_const
  exact isOpen_lt continuous_const hcont

/-- Specializing `horizontalHalfSpace` to $(a, b, d) = (e_1, 0, 0)$ recovers
`firstCoordHalfSpace`. -/
theorem horizontalHalfSpace_single_zero_eq (N : ℕ) (hN : 1 ≤ N) :
    horizontalHalfSpace N (EuclideanSpace.single ⟨0, hN⟩ 1) 0 0 =
      firstCoordHalfSpace N hN := by
  ext η
  simp [horizontalHalfSpace, firstCoordHalfSpace, EuclideanSpace.inner_single_left]

/-- Specializing `tiltedVerticalHalfSpace` to $(a, b, c, d) = (0, 0, 1, 0)$ recovers
`verticalHalfSpace`. -/
theorem tiltedVerticalHalfSpace_vertical_eq (N : ℕ) :
    tiltedVerticalHalfSpace N 0 0 1 0 = verticalHalfSpace N := by
  ext η
  simp [tiltedVerticalHalfSpace, verticalHalfSpace]

end Domains

/-! ### 4. Horizontal Gradient, Signed Power, and Local Sobolev Space -/

section HorizontalGradientAndSobolev

variable {N : ℕ}

/-- Squared Euclidean norm $|\nabla_{\mathrm{H}} f(\eta)|^2 = \sum_{j=1}^N ((X_j f(\eta))^2 +
(Y_j f(\eta))^2)$ of the horizontal gradient. -/
noncomputable def horizGradNormSq (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) : ℝ :=
  ∑ j : Fin N, (HeisenbergGroupN.leftFieldX j f η ^ 2 + HeisenbergGroupN.leftFieldY j f η ^ 2)

/-- Definitional unfolding of `horizGradNormSq`. -/
theorem horizGradNormSq_def (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    horizGradNormSq f η =
      ∑ j : Fin N,
        (HeisenbergGroupN.leftFieldX j f η ^ 2 + HeisenbergGroupN.leftFieldY j f η ^ 2) :=
  rfl

/-- Nonnegativity of `horizGradNormSq`. -/
theorem horizGradNormSq_nonneg (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    0 ≤ horizGradNormSq f η :=
  Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Vanishing `horizGradNormSq 0 η = 0`. -/
@[simp] theorem horizGradNormSq_zero (η : HeisenbergGroupN N) :
    horizGradNormSq (0 : HeisenbergGroupN N → ℝ) η = 0 := by
  simp [horizGradNormSq_def, HeisenbergGroupN.leftFieldX_def, HeisenbergGroupN.leftFieldY_def]

/-- Euclidean norm $|\nabla_{\mathrm{H}} f(\eta)| = \sqrt{|\nabla_{\mathrm{H}} f(\eta)|^2}$ of
the horizontal gradient. -/
noncomputable def horizGradNorm (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) : ℝ :=
  Real.sqrt (horizGradNormSq f η)

/-- Definitional unfolding of `horizGradNorm`. -/
theorem horizGradNorm_def (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    horizGradNorm f η = Real.sqrt (horizGradNormSq f η) := rfl

/-- Nonnegativity of `horizGradNorm`. -/
theorem horizGradNorm_nonneg (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    0 ≤ horizGradNorm f η :=
  Real.sqrt_nonneg _

/-- Square identity `horizGradNorm f η ^ 2 = horizGradNormSq f η`. -/
theorem horizGradNorm_sq (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    horizGradNorm f η ^ 2 = horizGradNormSq f η :=
  Real.sq_sqrt (horizGradNormSq_nonneg f η)

/-- Vanishing `horizGradNorm 0 η = 0`. -/
@[simp] theorem horizGradNorm_zero (η : HeisenbergGroupN N) :
    horizGradNorm (0 : HeisenbergGroupN N → ℝ) η = 0 := by
  simp [horizGradNorm_def]

/-- Horizontal gradient inner product
$\nabla_{\mathrm{H}} f(\eta) \cdot \nabla_{\mathrm{H}} g(\eta) =
\sum_{j=1}^N (X_j f(\eta) X_j g(\eta) + Y_j f(\eta) Y_j g(\eta))$. -/
noncomputable def horizGradInner (f g : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) : ℝ :=
  ∑ j : Fin N,
    (HeisenbergGroupN.leftFieldX j f η * HeisenbergGroupN.leftFieldX j g η +
      HeisenbergGroupN.leftFieldY j f η * HeisenbergGroupN.leftFieldY j g η)

/-- Definitional unfolding of `horizGradInner`. -/
theorem horizGradInner_def (f g : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    horizGradInner f g η =
      ∑ j : Fin N,
        (HeisenbergGroupN.leftFieldX j f η * HeisenbergGroupN.leftFieldX j g η +
          HeisenbergGroupN.leftFieldY j f η * HeisenbergGroupN.leftFieldY j g η) := rfl

/-- Self inner product equals `horizGradNormSq`. -/
theorem horizGradInner_self (f : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    horizGradInner f f η = horizGradNormSq f η := by
  simp only [horizGradInner_def, horizGradNormSq_def, sq]

/-- Symmetry of `horizGradInner`. -/
theorem horizGradInner_comm (f g : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    horizGradInner f g η = horizGradInner g f η := by
  simp only [horizGradInner_def]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Cauchy–Schwarz inequality $|\nabla_{\mathrm{H}} f(\eta) \cdot \nabla_{\mathrm{H}} g(\eta)| \le
|\nabla_{\mathrm{H}} f(\eta)|\, |\nabla_{\mathrm{H}} g(\eta)|$. -/
theorem abs_horizGradInner_le (f g : HeisenbergGroupN N → ℝ) (η : HeisenbergGroupN N) :
    |horizGradInner f g η| ≤ horizGradNorm f η * horizGradNorm g η := by
  let A := horizGradNormSq f η
  let B := horizGradInner f g η
  let C := horizGradNormSq g η
  have hA : 0 ≤ A := horizGradNormSq_nonneg f η
  have hC : 0 ≤ C := horizGradNormSq_nonneg g η
  have hquad : ∀ t : ℝ, 0 ≤ A + 2 * B * t + C * t ^ 2 := fun t ↦ by
    have hsum : 0 ≤ ∑ j : Fin N,
        ((HeisenbergGroupN.leftFieldX j f η + t * HeisenbergGroupN.leftFieldX j g η) ^ 2 +
          (HeisenbergGroupN.leftFieldY j f η + t * HeisenbergGroupN.leftFieldY j g η) ^ 2) :=
      Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hexp : ∑ j : Fin N,
        ((HeisenbergGroupN.leftFieldX j f η + t * HeisenbergGroupN.leftFieldX j g η) ^ 2 +
          (HeisenbergGroupN.leftFieldY j f η + t * HeisenbergGroupN.leftFieldY j g η) ^ 2) =
        A + 2 * B * t + C * t ^ 2 := by
      simp only [A, B, C, horizGradNormSq_def, horizGradInner_def, Finset.mul_sum, Finset.sum_mul,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    linarith
  have hdisc : B ^ 2 ≤ A * C := by
    rcases hC.eq_or_lt with hC0 | hCpos
    · have hB0 : B = 0 := by
        by_contra hBne
        have h2B : 2 * B ≠ 0 := mul_ne_zero two_ne_zero hBne
        have h1 := hquad (-(A + 1) / (2 * B))
        rw [← hC0] at h1
        have h2 : A + 2 * B * (-(A + 1) / (2 * B)) + 0 * (-(A + 1) / (2 * B)) ^ 2 = -1 := by
          field_simp
          ring
        linarith
      rw [hB0, ← hC0]; norm_num
    · have h1 := hquad (-B / C)
      have hCne : C ≠ 0 := hCpos.ne'
      have h2 : A + 2 * B * (-B / C) + C * (-B / C) ^ 2 = (A * C - B ^ 2) / C := by
        field_simp; ring
      rw [h2, div_nonneg_iff] at h1
      rcases h1 with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  refine le_of_sq_le_sq ?_ (mul_nonneg (horizGradNorm_nonneg f η) (horizGradNorm_nonneg g η))
  rw [sq_abs, mul_pow, horizGradNorm_sq, horizGradNorm_sq]
  exact hdisc

/-- Odd-signed real power $x \mapsto \mathrm{sign}(x)\,|x|^m$ ($0 \mapsto 0$), extending the
power nonlinearity $u^m$ to sign-changing functions. -/
noncomputable def signedRpow (x m : ℝ) : ℝ :=
  if x = 0 then 0 else Real.sign x * |x| ^ m

/-- Definitional unfolding of `signedRpow`. -/
theorem signedRpow_def (x m : ℝ) :
    signedRpow x m = if x = 0 then 0 else Real.sign x * |x| ^ m := rfl

/-- Value at zero `signedRpow 0 m = 0`. -/
@[simp] theorem signedRpow_zero (m : ℝ) : signedRpow 0 m = 0 := by
  simp [signedRpow_def]

/-- For $x > 0$, `signedRpow x m = x ^ m`. -/
theorem signedRpow_of_pos {x m : ℝ} (hx : 0 < x) : signedRpow x m = x ^ m := by
  simp [signedRpow_def, hx.ne', Real.sign_of_pos hx, abs_of_pos hx]

/-- For $x < 0$, `signedRpow x m = -((-x) ^ m)`. -/
theorem signedRpow_of_neg {x m : ℝ} (hx : x < 0) : signedRpow x m = -((-x) ^ m) := by
  simp [signedRpow_def, hx.ne, Real.sign_of_neg hx, abs_of_neg hx]

/-- For $x \ge 0$ and $m > 0$, `signedRpow x m = x ^ m`. -/
theorem signedRpow_of_nonneg {x m : ℝ} (hx : 0 ≤ x) (hm : 0 < m) : signedRpow x m = x ^ m := by
  rcases hx.eq_or_lt with rfl | hpos
  · simp [Real.zero_rpow hm.ne']
  · exact signedRpow_of_pos hpos

/-- Absolute value identity `|signedRpow x m| = |x| ^ m` for $m > 0$. -/
theorem abs_signedRpow {x m : ℝ} (hm : 0 < m) : |signedRpow x m| = |x| ^ m := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [signedRpow_of_neg hneg, abs_neg, abs_of_neg hneg,
      abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  · simp [Real.zero_rpow hm.ne']
  · rw [signedRpow_of_pos hpos, abs_of_pos hpos, abs_of_nonneg (Real.rpow_nonneg hpos.le _)]

/-- Odd symmetry `signedRpow (-x) m = -signedRpow x m`. -/
theorem signedRpow_neg (x m : ℝ) : signedRpow (-x) m = -signedRpow x m := by
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · rw [signedRpow_of_neg hneg, signedRpow_of_pos (neg_pos.mpr hneg), neg_neg]
  · simp
  · rw [signedRpow_of_pos hpos, signedRpow_of_neg (neg_lt_zero.mpr hpos), neg_neg]

/-- Measurability of $x \mapsto \mathrm{signedRpow}(x, m)$ for every $m \in \mathbb{R}$. -/
theorem measurable_signedRpow (m : ℝ) : Measurable (fun x : ℝ ↦ signedRpow x m) := by
  have hsign : Measurable (fun x : ℝ ↦ Real.sign x) := by
    have hfun : (fun x : ℝ ↦ Real.sign x) =
        fun x ↦ if 0 < x then (1 : ℝ) else if x < 0 then -1 else 0 := by
      ext x
      rcases lt_trichotomy x 0 with hneg | rfl | hpos
      · simp [Real.sign_of_neg hneg, hneg, hneg.not_gt]
      · simp
      · simp [Real.sign_of_pos hpos, hpos]
    rw [hfun]
    exact Measurable.ite measurableSet_Ioi measurable_const
      (Measurable.ite measurableSet_Iio measurable_const measurable_const)
  have h1 : Measurable (fun x : ℝ ↦ Real.sign x * |x| ^ m) :=
    hsign.mul ((continuous_abs.measurable).pow_const m)
  exact Measurable.ite (measurableSet_singleton 0) measurable_const h1

/-- Local horizontal Sobolev space $W_{\mathrm{loc}}^{1,p}(\Omega)$: functions on $\mathbf{H}_N$
that are `AEStronglyMeasurable` on $\Omega$ and satisfy $u, |\nabla_{\mathrm{H}} u| \in L^p(K)$
for every compact subset $K \subseteq \Omega$. -/
def MemW1pLoc (Ω : Set (HeisenbergGroupN N)) (p : ℝ) (u : HeisenbergGroupN N → ℝ) : Prop :=
  MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω) ∧
    ∀ K : Set (HeisenbergGroupN N), IsCompact K → K ⊆ Ω →
      MeasureTheory.MemLp u (ENNReal.ofReal p) (MeasureTheory.volume.restrict K) ∧
        MeasureTheory.MemLp (horizGradNorm u) (ENNReal.ofReal p) (MeasureTheory.volume.restrict K)

/-- Definitional unfolding of `MemW1pLoc`. -/
theorem memW1pLoc_def (Ω : Set (HeisenbergGroupN N)) (p : ℝ) (u : HeisenbergGroupN N → ℝ) :
    MemW1pLoc Ω p u ↔
      MeasureTheory.AEStronglyMeasurable u (MeasureTheory.volume.restrict Ω) ∧
        ∀ K : Set (HeisenbergGroupN N), IsCompact K → K ⊆ Ω →
          MeasureTheory.MemLp u (ENNReal.ofReal p) (MeasureTheory.volume.restrict K) ∧
            MeasureTheory.MemLp (horizGradNorm u) (ENNReal.ofReal p)
              (MeasureTheory.volume.restrict K) := Iff.rfl

/-- The zero function lies in $W_{\mathrm{loc}}^{1,p}(\Omega)$ for every $\Omega$ and $p$. -/
theorem memW1pLoc_zero (Ω : Set (HeisenbergGroupN N)) (p : ℝ) :
    MemW1pLoc Ω p 0 := by
  refine ⟨MeasureTheory.aestronglyMeasurable_zero, fun K _ _ ↦ ⟨MeasureTheory.MemLp.zero, ?_⟩⟩
  have hzero : horizGradNorm (0 : HeisenbergGroupN N → ℝ) = 0 := funext horizGradNorm_zero
  rw [hzero]
  exact MeasureTheory.MemLp.zero

end HorizontalGradientAndSobolev

/-! ### 5. Admissible Test Functions and Weak Solutions (Definition 2.1) -/

section WeakSolutions

variable {N : ℕ}

/-- Admissible nonnegative compactly supported test function on $\Omega \subseteq \mathbf{H}_N$
that is globally $C^1$ across $\mathbf{H}_N$, $C^2$ on $\Omega$, vanishes outside $\Omega$ together
with its first Euclidean derivative on $\partial\Omega$, and satisfies
$\Delta_{\mathrm{H}} \psi \in L^1(\Omega)$. -/
def IsAdmissibleTest (Ω : Set (HeisenbergGroupN N)) (ψ : HeisenbergGroupN N → ℝ) : Prop :=
  ContDiff ℝ 1 (ψ ∘ HeisenbergGroupN.equivProd.symm) ∧
    HasCompactSupport ψ ∧
    (∀ η, 0 ≤ ψ η) ∧
    (∀ η ∉ Ω, ψ η = 0) ∧
    ContDiffOn ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd '' Ω) ∧
    (∀ η ∈ frontier Ω,
      fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) = 0) ∧
    MeasureTheory.IntegrableOn (HeisenbergGroupN.subLaplacian ψ) Ω MeasureTheory.volume

/-- Definitional unfolding of `IsAdmissibleTest`. -/
theorem isAdmissibleTest_def (Ω : Set (HeisenbergGroupN N)) (ψ : HeisenbergGroupN N → ℝ) :
    IsAdmissibleTest Ω ψ ↔
      ContDiff ℝ 1 (ψ ∘ HeisenbergGroupN.equivProd.symm) ∧
        HasCompactSupport ψ ∧
        (∀ η, 0 ≤ ψ η) ∧
        (∀ η ∉ Ω, ψ η = 0) ∧
        ContDiffOn ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd '' Ω) ∧
        (∀ η ∈ frontier Ω,
          fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) = 0) ∧
        MeasureTheory.IntegrableOn (HeisenbergGroupN.subLaplacian ψ) Ω MeasureTheory.volume :=
  Iff.rfl

/-- Every admissible test function is continuous on `HeisenbergGroupN N`. -/
theorem IsAdmissibleTest.continuous {Ω : Set (HeisenbergGroupN N)} {ψ : HeisenbergGroupN N → ℝ}
    (hψ : IsAdmissibleTest Ω ψ) : Continuous ψ := by
  have hcomp : ψ = (ψ ∘ HeisenbergGroupN.equivProd.symm) ∘ HeisenbergGroupN.homeomorphProd := by
    ext η; rfl
  rw [hcomp]
  exact hψ.1.continuous.comp HeisenbergGroupN.homeomorphProd.continuous

private theorem subLaplacian_zero_of_notMem_tsupport {ψ : HeisenbergGroupN N → ℝ}
    {η : HeisenbergGroupN N} (hη : η ∉ tsupport ψ) :
    HeisenbergGroupN.subLaplacian ψ η = 0 := by
  have hopen : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
  have hzero_on : ∀ ζ ∈ (tsupport ψ)ᶜ, ψ ζ = 0 := fun ζ hζ ↦ by
    by_contra hne
    exact hζ (subset_tsupport ψ hne)
  have hX_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldX j ψ =ᶠ[𝓝 η] 0 := fun j ↦ by
    filter_upwards [hopen.mem_nhds hη] with ζ hζ
    rw [HeisenbergGroupN.leftFieldX_def]
    have hcurve : (fun s : ℝ ↦ ψ (ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hcont : Continuous
          (fun s : ℝ ↦ ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ ζ * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
            fun s : ℝ ↦ (ζ.x + s • EuclideanSpace.single j 1, ζ.y,
              ζ.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) ζ.y) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
        rw [hcomp]
        fun_prop
      have h0 : ζ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ ∈ (tsupport ψ)ᶜ := by
        have hmul0 : ζ * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = ζ := by ext <;> simp
        rwa [hmul0]
      filter_upwards [(hcont.continuousAt (x := (0 : ℝ))).eventually (hopen.mem_nhds h0)] with s hs
      exact hzero_on _ hs
    rw [hcurve.deriv_eq]
    simp
  have hY_ev : ∀ j : Fin N, HeisenbergGroupN.leftFieldY j ψ =ᶠ[𝓝 η] 0 := fun j ↦ by
    filter_upwards [hopen.mem_nhds hη] with ζ hζ
    rw [HeisenbergGroupN.leftFieldY_def]
    have hcurve : (fun s : ℝ ↦ ψ (ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have hcont : Continuous
          (fun s : ℝ ↦ ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
        rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
        have hcomp : HeisenbergGroupN.homeomorphProd ∘
            (fun s : ℝ ↦ ζ * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
            fun s : ℝ ↦ (ζ.x, ζ.y + s • EuclideanSpace.single j 1,
              ζ.τ + 2 * inner ℝ ζ.x (s • EuclideanSpace.single j 1)) := by
          ext s <;>
            [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
              HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
        rw [hcomp]
        fun_prop
      have h0 : ζ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ ∈ (tsupport ψ)ᶜ := by
        have hmul0 : ζ * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = ζ := by ext <;> simp
        rwa [hmul0]
      filter_upwards [(hcont.continuousAt (x := (0 : ℝ))).eventually (hopen.mem_nhds h0)] with s hs
      exact hzero_on _ hs
    rw [hcurve.deriv_eq]
    simp
  rw [HeisenbergGroupN.subLaplacian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hXX : HeisenbergGroupN.leftFieldX j (HeisenbergGroupN.leftFieldX j ψ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldX_def]
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩) =
          fun s : ℝ ↦ (η.x + s • EuclideanSpace.single j 1, η.y,
            η.τ - 2 * inner ℝ (s • EuclideanSpace.single j 1) η.y) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_right, zero_sub]; ring)]
      rw [hcomp]
      fun_prop
    have h0 : η * ⟨(0 : ℝ) • EuclideanSpace.single j 1, 0, 0⟩ = η := by ext <;> simp
    have hev : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldX j ψ
        (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have htend : Tendsto (fun s : ℝ ↦ η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)
          (𝓝 (0 : ℝ)) (𝓝 η) := by
        have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
        rwa [h0] at ht
      exact htend.eventually (hX_ev j)
    rw [hev.deriv_eq]; simp
  have hYY : HeisenbergGroupN.leftFieldY j (HeisenbergGroupN.leftFieldY j ψ) η = 0 := by
    rw [HeisenbergGroupN.leftFieldY_def]
    have hcont : Continuous (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) := by
      rw [← HeisenbergGroupN.homeomorphProd.comp_continuous_iff]
      have hcomp : HeisenbergGroupN.homeomorphProd ∘
          (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩) =
          fun s : ℝ ↦ (η.x, η.y + s • EuclideanSpace.single j 1,
            η.τ + 2 * inner ℝ η.x (s • EuclideanSpace.single j 1)) := by
        ext s <;>
          [simp; simp; (simp only [Function.comp_apply, HeisenbergGroupN.homeomorphProd_apply,
            HeisenbergGroupN.mul_τ, inner_zero_left, sub_zero]; ring)]
      rw [hcomp]
      fun_prop
    have h0 : η * ⟨0, (0 : ℝ) • EuclideanSpace.single j 1, 0⟩ = η := by ext <;> simp
    have hev : (fun s : ℝ ↦ HeisenbergGroupN.leftFieldY j ψ
        (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =ᶠ[𝓝 (0 : ℝ)] 0 := by
      have htend : Tendsto (fun s : ℝ ↦ η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)
          (𝓝 (0 : ℝ)) (𝓝 η) := by
        have ht := (hcont.continuousAt (x := (0 : ℝ))).tendsto
        rwa [h0] at ht
      exact htend.eventually (hY_ev j)
    rw [hev.deriv_eq]; simp
  rw [hXX, hYY, add_zero]

private theorem continuous_subLaplacian_of_contDiff {ψ : HeisenbergGroupN N → ℝ}
    (hψ : ContDiff ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm)) :
    Continuous (HeisenbergGroupN.subLaplacian ψ) := by
  let F := ψ ∘ HeisenbergGroupN.equivProd.symm
  have hψ1 : ContDiff ℝ 1 (fderiv ℝ F) := hψ.fderiv_right (m := 1) (by norm_num)
  have hH_cont : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hψ1.fderiv_right (m := 0) (by norm_num)).continuous
  have heq : HeisenbergGroupN.subLaplacian ψ = fun η : HeisenbergGroupN N ↦
      (∑ j : Fin N,
        (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
          fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) +
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) *
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) (0, 0, 1) (0, 0, 1) +
      4 * ∑ j : Fin N,
        (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
          η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) :=
    funext fun η ↦ HeisenbergGroupN.subLaplacian_eq_fderiv hψ.contDiffAt
  rw [heq]
  have hev : Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)) :=
    hH_cont.comp HeisenbergGroupN.homeomorphProd.continuous
  have hx : Continuous (fun η : HeisenbergGroupN N ↦ η.x) :=
    continuous_fst.comp HeisenbergGroupN.homeomorphProd.continuous
  have hy : Continuous (fun η : HeisenbergGroupN N ↦ η.y) :=
    continuous_fst.comp (continuous_snd.comp HeisenbergGroupN.homeomorphProd.continuous)
  have happly : ∀ u v, Continuous (fun η : HeisenbergGroupN N ↦
      fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) u v) := fun u v ↦
    ((ContinuousLinearMap.apply ℝ ℝ v).continuous).comp
      (((ContinuousLinearMap.apply ℝ _ u).continuous).comp hev)
  have h1 : Continuous (fun η : HeisenbergGroupN N ↦ ∑ j : Fin N,
      (fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0))) := by
    have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (EuclideanSpace.single j 1, 0, 0) +
          fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, EuclideanSpace.single j 1, 0)) := fun j ↦
      (happly _ _).add (happly _ _)
    fun_prop
  have h2 : Continuous (fun η : HeisenbergGroupN N ↦
      4 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) *
        fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η) (0, 0, 1) (0, 0, 1)) :=
    (continuous_const.mul ((hx.norm.pow 2).add (hy.norm.pow 2))).mul (happly _ _)
  have h3 : Continuous (fun η : HeisenbergGroupN N ↦ 4 * ∑ j : Fin N,
      (η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
        η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
          (EuclideanSpace.single j 1, 0, 0) (0, 0, 1))) := by
    have : ∀ j : Fin N, Continuous (fun η : HeisenbergGroupN N ↦
        η.x j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (0, EuclideanSpace.single j 1, 0) (0, 0, 1) -
          η.y j * fderiv ℝ (fderiv ℝ F) (HeisenbergGroupN.equivProd η)
            (EuclideanSpace.single j 1, 0, 0) (0, 0, 1)) := fun j ↦ by
      have hxj : Continuous (fun η : HeisenbergGroupN N ↦ η.x j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hx
      have hyj : Continuous (fun η : HeisenbergGroupN N ↦ η.y j) :=
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) j).comp hy
      exact (hxj.mul (happly _ _)).sub (hyj.mul (happly _ _))
    fun_prop
  exact (h1.add h2).add h3

private theorem isFiniteMeasureOnCompacts_volume (N : ℕ) :
    MeasureTheory.IsFiniteMeasureOnCompacts
      (MeasureTheory.volume : MeasureTheory.Measure (HeisenbergGroupN N)) where
  lt_top_of_isCompact K hK := by
    rcases hK.isBounded.subset_closedBall (1 : HeisenbergGroupN N) with ⟨r, hr⟩
    have hr0 : 0 ≤ max r 0 := le_max_right r 0
    refine (MeasureTheory.measure_mono
      (hr.trans (Metric.closedBall_subset_closedBall (le_max_left r 0)))).trans_lt ?_
    rw [HeisenbergGroupN.volume_closedBall_eq 1 hr0]
    exact ENNReal.mul_lt_top (HeisenbergGroupN.unitKoranyiBallVol_lt_top N) ENNReal.ofReal_lt_top

/-- Any nonnegative compactly supported $C^2$ function whose topological support lies inside an
open set $\Omega \subseteq \mathbf{H}_N$ is an admissible test function on $\Omega$. -/
theorem isAdmissibleTest_of_contDiff_tsupport_subset {Ω : Set (HeisenbergGroupN N)}
    (hΩ : IsOpen Ω) {ψ : HeisenbergGroupN N → ℝ}
    (hψ_contDiff : ContDiff ℝ 2 (ψ ∘ HeisenbergGroupN.equivProd.symm))
    (hψ_nonneg : ∀ η, 0 ≤ ψ η) (hψ_supp : HasCompactSupport ψ)
    (hψ_subset : tsupport ψ ⊆ Ω) : IsAdmissibleTest Ω ψ := by
  have := isFiniteMeasureOnCompacts_volume N
  have hcontDiff1 : ContDiff ℝ 1 (ψ ∘ HeisenbergGroupN.equivProd.symm) :=
    hψ_contDiff.of_le (by norm_num)
  have hout : ∀ η ∉ Ω, ψ η = 0 := fun η hη ↦ by
    by_contra hne
    exact hη (hψ_subset (subset_tsupport ψ hne))
  have hfrontier : ∀ η ∈ frontier Ω,
      fderiv ℝ (ψ ∘ HeisenbergGroupN.equivProd.symm) (HeisenbergGroupN.equivProd η) = 0 := by
    intro η hη
    have hnotMem_Ω : η ∉ Ω := by
      rw [hΩ.frontier_eq] at hη
      exact hη.2
    have hnotMem_tsupp : η ∉ tsupport ψ := fun h ↦ hnotMem_Ω (hψ_subset h)
    have hopen_compl : IsOpen (tsupport ψ)ᶜ := (isClosed_tsupport ψ).isOpen_compl
    have hev_prod :
        (ψ ∘ HeisenbergGroupN.equivProd.symm) =ᶠ[𝓝 (HeisenbergGroupN.equivProd η)] 0 := by
      have htend : Tendsto HeisenbergGroupN.homeomorphProd.symm
          (𝓝 (HeisenbergGroupN.equivProd η)) (𝓝 η) := by
        simpa using (HeisenbergGroupN.homeomorphProd.symm.continuous.continuousAt
          (x := HeisenbergGroupN.equivProd η)).tendsto
      filter_upwards [htend.eventually (hopen_compl.mem_nhds hnotMem_tsupp)] with p hp
      change ψ (HeisenbergGroupN.homeomorphProd.symm p) = 0
      by_contra hne
      exact hp (subset_tsupport ψ hne)
    rw [hev_prod.fderiv_eq]
    simp
  have hsubLap_cont : Continuous (HeisenbergGroupN.subLaplacian ψ) :=
    continuous_subLaplacian_of_contDiff hψ_contDiff
  have hsubLap_supp : HasCompactSupport (HeisenbergGroupN.subLaplacian ψ) := by
    refine IsCompact.of_isClosed_subset hψ_supp (isClosed_tsupport _) ?_
    exact closure_minimal (fun η hη ↦ by
      by_contra hnot
      exact hη (subLaplacian_zero_of_notMem_tsupport hnot)) (isClosed_tsupport ψ)
  exact ⟨hcontDiff1, hψ_supp, hψ_nonneg, hout, hψ_contDiff.contDiffOn, hfrontier,
    (hsubLap_cont.integrable_of_hasCompactSupport hsubLap_supp).integrableOn⟩

/-- Weak solution pair $(u, v)$ to the quasilinear elliptic system
$$
\begin{cases}
  \Delta_{\mathrm{H}} u^{m_1} + |\eta|_{\mathrm{H}}^{\gamma_1} |v|^p \le 0 & \text{in } \Omega, \\
  \Delta_{\mathrm{H}} v^{m_2} + |\eta|_{\mathrm{H}}^{\gamma_2} |u|^q \le 0 & \text{in } \Omega
\end{cases}
$$
in the sense of Definition 2.1 of `arXiv:2106.01724`. -/
structure IsWeakSolution (Ω : Set (HeisenbergGroupN N)) (p q m₁ m₂ γ₁ γ₂ : ℝ)
    (u v : HeisenbergGroupN N → ℝ) : Prop where
  /-- First component membership $u \in W_{\mathrm{loc}}^{1,q}(\Omega)$. -/
  u_mem : MemW1pLoc Ω q u
  /-- Second component membership $v \in W_{\mathrm{loc}}^{1,p}(\Omega)$. -/
  v_mem : MemW1pLoc Ω p v
  /-- Local weighted integrability of $|\eta|_{\mathrm{H}}^{\gamma_1} |v|^p \psi$ on $\Omega$. -/
  integrableOn_v : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
    MeasureTheory.IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * ψ η) Ω MeasureTheory.volume
  /-- Local weighted integrability of $|\eta|_{\mathrm{H}}^{\gamma_2} |u|^q \psi$ on $\Omega$. -/
  integrableOn_u : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
    MeasureTheory.IntegrableOn
      (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * ψ η) Ω MeasureTheory.volume
  /-- Local integrability of $u^{m_1} \Delta_{\mathrm{H}} \psi$ on $\Omega$. -/
  integrableOn_um1 : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
    MeasureTheory.IntegrableOn
      (fun η ↦ signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η) Ω MeasureTheory.volume
  /-- Local integrability of $v^{m_2} \Delta_{\mathrm{H}} \psi$ on $\Omega$. -/
  integrableOn_vm2 : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
    MeasureTheory.IntegrableOn
      (fun η ↦ signedRpow (v η) m₂ * HeisenbergGroupN.subLaplacian ψ η) Ω MeasureTheory.volume
  /-- First weak differential inequality
  $\int_\Omega |\eta|_{\mathrm{H}}^{\gamma_1} |v|^p \psi\,d\eta \le
  -\int_\Omega u^{m_1} \Delta_{\mathrm{H}} \psi\,d\eta$. -/
  ineq₁ : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
    ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * ψ η ≤
      -∫ η in Ω, signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η
  /-- Second weak differential inequality
  $\int_\Omega |\eta|_{\mathrm{H}}^{\gamma_2} |u|^q \psi\,d\eta \le
  -\int_\Omega v^{m_2} \Delta_{\mathrm{H}} \psi\,d\eta$. -/
  ineq₂ : ∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
    ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * ψ η ≤
      -∫ η in Ω, signedRpow (v η) m₂ * HeisenbergGroupN.subLaplacian ψ η

/-- Definitional unfolding of `IsWeakSolution`. -/
theorem isWeakSolution_iff (Ω : Set (HeisenbergGroupN N)) (p q m₁ m₂ γ₁ γ₂ : ℝ)
    (u v : HeisenbergGroupN N → ℝ) :
    IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ u v ↔
      MemW1pLoc Ω q u ∧
        MemW1pLoc Ω p v ∧
        (∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
          MeasureTheory.IntegrableOn
            (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * ψ η) Ω
            MeasureTheory.volume) ∧
        (∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
          MeasureTheory.IntegrableOn
            (fun η ↦ HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * ψ η) Ω
            MeasureTheory.volume) ∧
        (∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
          MeasureTheory.IntegrableOn
            (fun η ↦ signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η) Ω
            MeasureTheory.volume) ∧
        (∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
          MeasureTheory.IntegrableOn
            (fun η ↦ signedRpow (v η) m₂ * HeisenbergGroupN.subLaplacian ψ η) Ω
            MeasureTheory.volume) ∧
        (∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
          ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ₁ * |v η| ^ p * ψ η ≤
            -∫ η in Ω, signedRpow (u η) m₁ * HeisenbergGroupN.subLaplacian ψ η) ∧
        (∀ ψ : HeisenbergGroupN N → ℝ, IsAdmissibleTest Ω ψ →
          ∫ η in Ω, HeisenbergGroupN.koranyiNorm η ^ γ₂ * |u η| ^ q * ψ η ≤
            -∫ η in Ω, signedRpow (v η) m₂ * HeisenbergGroupN.subLaplacian ψ η) :=
  ⟨fun h ↦ ⟨h.u_mem, h.v_mem, h.integrableOn_v, h.integrableOn_u, h.integrableOn_um1,
      h.integrableOn_vm2, h.ineq₁, h.ineq₂⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

/-- The trivial pair $(0, 0)$ is a weak solution on every domain $\Omega$ whenever $p > 0$ and
$q > 0$. -/
theorem isWeakSolution_zero (Ω : Set (HeisenbergGroupN N)) {p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (m₁ m₂ γ₁ γ₂ : ℝ) : IsWeakSolution Ω p q m₁ m₂ γ₁ γ₂ 0 0 where
  u_mem := memW1pLoc_zero Ω q
  v_mem := memW1pLoc_zero Ω p
  integrableOn_v ψ _ := by
    have hz : (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ γ₁ * |(0 : HeisenbergGroupN N → ℝ) η| ^ p * ψ η) = 0 := by
      ext η; simp [Real.zero_rpow hp.ne']
    rw [hz]; exact MeasureTheory.integrableOn_zero
  integrableOn_u ψ _ := by
    have hz : (fun η : HeisenbergGroupN N ↦
        HeisenbergGroupN.koranyiNorm η ^ γ₂ * |(0 : HeisenbergGroupN N → ℝ) η| ^ q * ψ η) = 0 := by
      ext η; simp [Real.zero_rpow hq.ne']
    rw [hz]; exact MeasureTheory.integrableOn_zero
  integrableOn_um1 ψ _ := by
    have hz : (fun η : HeisenbergGroupN N ↦
        signedRpow ((0 : HeisenbergGroupN N → ℝ) η) m₁ *
          HeisenbergGroupN.subLaplacian ψ η) = 0 := by
      ext η; simp
    rw [hz]; exact MeasureTheory.integrableOn_zero
  integrableOn_vm2 ψ _ := by
    have hz : (fun η : HeisenbergGroupN N ↦
        signedRpow ((0 : HeisenbergGroupN N → ℝ) η) m₂ *
          HeisenbergGroupN.subLaplacian ψ η) = 0 := by
      ext η; simp
    rw [hz]; exact MeasureTheory.integrableOn_zero
  ineq₁ ψ _ := by
    simp [Real.zero_rpow hp.ne']
  ineq₂ ψ _ := by
    simp [Real.zero_rpow hq.ne']

/-- Standard smooth compactly supported bump test function on $\mathbf{H}_N$ built from
`ContDiffBump` on $\mathbb{R}^N \times \mathbb{R}^N \times \mathbb{R}$. -/
noncomputable def stdBumpTest (N : ℕ) : HeisenbergGroupN N → ℝ :=
  (⟨1, 2, zero_lt_one, one_lt_two⟩ :
      ContDiffBump (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ)) ∘
    HeisenbergGroupN.equivProd

/-- The standard bump test function equals $1$ at the group identity $1 \in \mathbf{H}_N$. -/
theorem stdBumpTest_apply_one (N : ℕ) : stdBumpTest N 1 = 1 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  have h0 : HeisenbergGroupN.equivProd (1 : HeisenbergGroupN N) = 0 := by
    ext <;> simp
  change b (HeisenbergGroupN.equivProd 1) = 1
  rw [h0]
  exact b.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)

/-- Non-degenerate witness: `stdBumpTest N` is an admissible test function on `Set.univ` with
`stdBumpTest N 1 = 1`. -/
theorem isAdmissibleTest_stdBumpTest (N : ℕ) :
    IsAdmissibleTest (Set.univ : Set (HeisenbergGroupN N)) (stdBumpTest N) := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N) × ℝ) :=
    ⟨1, 2, zero_lt_one, one_lt_two⟩
  have hcomp : stdBumpTest N ∘ HeisenbergGroupN.equivProd.symm = b := by
    ext p; rfl
  refine isAdmissibleTest_of_contDiff_tsupport_subset isOpen_univ ?_ (fun η ↦ b.nonneg) ?_
    (Set.subset_univ _)
  · rw [hcomp]; exact b.contDiff
  · exact b.hasCompactSupport.comp_isClosedEmbedding
      HeisenbergGroupN.homeomorphProd.isClosedEmbedding

end WeakSolutions

end Papers.arxiv_2106_01724
