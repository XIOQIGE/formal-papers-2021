module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Semyon Yakubovich, "Discrete orthogonal
   polynomials associated with Macdonald function", arXiv:2107.00943,
   https://arxiv.org/abs/2107.00943. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_00943.MacdonaldWeight
public import Papers.arxiv_2107_00943.DiscreteOrthoParamDeriv

import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Macdonald Discrete Orthonormal Polynomials and Parameter Regularity

Specialization of the discrete orthonormal polynomial sequence $P_n^\nu(x; t, \lambda)$ to the
Macdonald weight $\omega_k^\nu(t, \lambda) = \rho_{k + \nu + 1}(t) \lambda^k / k!$, establishing
admissibility on $\nu > -1$, $t \ge 0$, $0 < \lambda < 1$, specializing Eqs. `(1.1)`, `(1.12)`–
`(1.16)`, and `(2.40)`, and proving $(t, \lambda)$-differentiability of the polynomial coefficients,
recurrence coefficients, and weighted polynomial series.

## Main declarations

- **Admissibility & polynomial sequences**:
  `isAdmissibleDiscreteWeight_macdonaldWeight`, `macdonaldOrthoPoly`, `macdonaldLeadCoeff`,
  `macdonaldSubleadCoeff`, `macdonaldSubsubleadCoeff`, `macdonaldRecA`, `macdonaldRecB`.
- **Specialized orthogonality, recurrence & Christoffel–Darboux**:
  `discreteInner_macdonaldOrthoPoly`, `natDegree_macdonaldOrthoPoly`, `macdonaldLeadCoeff_pos`,
  `macdonaldRecA_succ_pos`, `macdonaldRecB_pos`, `mul_eval_macdonaldOrthoPoly`,
  `sum_eval_macdonaldOrthoPoly_mul_eq_div`, `tsum_eval_macdonaldOrthoPoly_mul_pow_self`,
  `tsum_eval_macdonaldOrthoPoly_mul_pow_succ`, `tsum_eval_macdonaldOrthoPoly_mul_pow_add_two`.
- **Parameter differentiability in $t$ and $\lambda$**:
  `differentiableAt_coeff_macdonaldOrthoPoly_time`,
  `differentiableAt_coeff_macdonaldOrthoPoly_lam`,
  `differentiableAt_macdonaldLeadCoeff_time`, `differentiableAt_macdonaldLeadCoeff_lam`,
  `differentiableAt_macdonaldSubleadCoeff_time`, `differentiableAt_macdonaldSubleadCoeff_lam`,
  `differentiableAt_macdonaldSubsubleadCoeff_time`, `differentiableAt_macdonaldSubsubleadCoeff_lam`,
  `differentiableAt_macdonaldRecA_time`, `differentiableAt_macdonaldRecA_lam`,
  `differentiableAt_macdonaldRecB_time`, `differentiableAt_macdonaldRecB_lam`,
  `hasDerivAt_eval_macdonaldOrthoPoly_time`, `hasDerivAt_eval_macdonaldOrthoPoly_lam`,
  `hasDerivAt_tsum_eval_mul_macdonaldWeight_lam`.

## Source correspondence

`main.tex` (`arXiv:2107.00943`):
- Section 1 (`lines 96–163`): Eqs. `(1.1)`, `(1.12)`–`(1.16)` specialized to `macdonaldWeight`.
- Section 2 (`lines 346–358, 490–495`): $C^1$-coefficient differentiability and Eq. `(2.40)`.

## Formalization notes

None.
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2107_00943

/-! ### Admissibility and definitions of $P_n^\nu(x; t, \lambda)$ and its coefficients -/

/-- Admissibility of the Macdonald weight `macdonaldWeight ν t lam` on `-1 < ν`, `0 ≤ t`,
`0 < lam < 1`. -/
theorem isAdmissibleDiscreteWeight_macdonaldWeight {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t)
    (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsAdmissibleDiscreteWeight (macdonaldWeight ν t lam) :=
  ⟨macdonaldWeight_pos hν ht hlam0, summable_pow_mul_macdonaldWeight hν ht hlam0.le hlam1⟩

/-- Eventual admissibility of `t ↦ macdonaldWeight ν t lam` near `0 < t₀`. -/
theorem eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ᶠ t in 𝓝 t₀, IsAdmissibleDiscreteWeight (macdonaldWeight ν t lam) := by
  filter_upwards [eventually_gt_nhds ht₀] with t ht
  exact isAdmissibleDiscreteWeight_macdonaldWeight hν ht.le hlam0 hlam1

/-- Eventual admissibility of `lam ↦ macdonaldWeight ν t lam` near `0 < lam₀ < 1`. -/
theorem eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) :
    ∀ᶠ lam in 𝓝 lam₀, IsAdmissibleDiscreteWeight (macdonaldWeight ν t lam) := by
  filter_upwards [eventually_gt_nhds hlam0, eventually_lt_nhds hlam1] with lam h0 h1
  exact isAdmissibleDiscreteWeight_macdonaldWeight hν ht h0 h1

/-- Orthonormal polynomial $P_n^\nu(x; t, \lambda)$ for the Macdonald weight
$\omega_k^\nu(t, \lambda)$. -/
noncomputable def macdonaldOrthoPoly (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  discreteOrthoPoly (macdonaldWeight ν t lam) n

theorem macdonaldOrthoPoly_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldOrthoPoly ν t lam n = discreteOrthoPoly (macdonaldWeight ν t lam) n := by rfl

/-- Leading coefficient $a_n^\nu(t, \lambda)$ of $P_n^\nu(x; t, \lambda)$. -/
noncomputable def macdonaldLeadCoeff (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteLeadCoeff (macdonaldWeight ν t lam) n

theorem macdonaldLeadCoeff_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldLeadCoeff ν t lam n = discreteLeadCoeff (macdonaldWeight ν t lam) n := by rfl

/-- Subleading coefficient $b_n^\nu(t, \lambda)$ of $P_n^\nu(x; t, \lambda)$. -/
noncomputable def macdonaldSubleadCoeff (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteSubleadCoeff (macdonaldWeight ν t lam) n

theorem macdonaldSubleadCoeff_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldSubleadCoeff ν t lam n = discreteSubleadCoeff (macdonaldWeight ν t lam) n := by rfl

/-- Sub-subleading coefficient $c_n^\nu(t, \lambda)$ of $P_n^\nu(x; t, \lambda)$. -/
noncomputable def macdonaldSubsubleadCoeff (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteSubsubleadCoeff (macdonaldWeight ν t lam) n

theorem macdonaldSubsubleadCoeff_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldSubsubleadCoeff ν t lam n =
      discreteSubsubleadCoeff (macdonaldWeight ν t lam) n := by rfl

/-- Off-diagonal three-term recurrence coefficient $A_n^\nu(t, \lambda) = a_{n-1}^\nu / a_n^\nu$.
-/
noncomputable def macdonaldRecA (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteRecA (macdonaldWeight ν t lam) n

theorem macdonaldRecA_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldRecA ν t lam n = discreteRecA (macdonaldWeight ν t lam) n := by rfl

/-- Diagonal three-term recurrence coefficient
$B_n^\nu(t, \lambda) = b_n^\nu / a_n^\nu - b_{n+1}^\nu / a_{n+1}^\nu$. -/
noncomputable def macdonaldRecB (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteRecB (macdonaldWeight ν t lam) n

theorem macdonaldRecB_def (ν t lam : ℝ) (n : ℕ) :
    macdonaldRecB ν t lam n = discreteRecB (macdonaldWeight ν t lam) n := by rfl

/-! ### Specialized orthogonality, recurrence, and Christoffel–Darboux identities -/

section Specialized

variable {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1)
include hν ht hlam0 hlam1

/-- Orthonormality `(1.1)` of `macdonaldOrthoPoly ν t lam`. -/
theorem discreteInner_macdonaldOrthoPoly (n m : ℕ) :
    discreteInner (macdonaldWeight ν t lam)
      (macdonaldOrthoPoly ν t lam n) (macdonaldOrthoPoly ν t lam m) =
      if n = m then 1 else 0 :=
  discreteInner_discreteOrthoPoly (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n m

/-- Exact degree `n` of `macdonaldOrthoPoly ν t lam n`. -/
theorem natDegree_macdonaldOrthoPoly (n : ℕ) :
    (macdonaldOrthoPoly ν t lam n).natDegree = n :=
  natDegree_discreteOrthoPoly (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n

/-- Strict positivity of `macdonaldLeadCoeff ν t lam n`. -/
theorem macdonaldLeadCoeff_pos (n : ℕ) : 0 < macdonaldLeadCoeff ν t lam n :=
  discreteLeadCoeff_pos (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n

/-- Strict positivity of `macdonaldRecA ν t lam (n + 1)`. -/
theorem macdonaldRecA_succ_pos (n : ℕ) : 0 < macdonaldRecA ν t lam (n + 1) :=
  discreteRecA_succ_pos (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n

/-- Strict positivity of `macdonaldRecB ν t lam n`. -/
theorem macdonaldRecB_pos (n : ℕ) : 0 < macdonaldRecB ν t lam n :=
  discreteRecB_pos (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n

/-- Pointwise three-term recurrence `(1.14)` for `macdonaldOrthoPoly ν t lam`. -/
theorem mul_eval_macdonaldOrthoPoly (n : ℕ) (x : ℝ) :
    x * (macdonaldOrthoPoly ν t lam n).eval x =
      macdonaldRecA ν t lam (n + 1) * (macdonaldOrthoPoly ν t lam (n + 1)).eval x +
        macdonaldRecB ν t lam n * (macdonaldOrthoPoly ν t lam n).eval x +
        macdonaldRecA ν t lam n * (macdonaldOrthoPoly ν t lam (n - 1)).eval x :=
  mul_eval_discreteOrthoPoly (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n x

/-- Christoffel–Darboux kernel formula `(1.16)` for `macdonaldOrthoPoly ν t lam`. -/
theorem sum_eval_macdonaldOrthoPoly_mul_eq_div (n : ℕ) {x y : ℝ} (hxy : x ≠ y) :
    ∑ k ∈ Finset.range (n + 1),
      (macdonaldOrthoPoly ν t lam k).eval x * (macdonaldOrthoPoly ν t lam k).eval y =
      macdonaldRecA ν t lam (n + 1) *
        ((macdonaldOrthoPoly ν t lam (n + 1)).eval x * (macdonaldOrthoPoly ν t lam n).eval y -
          (macdonaldOrthoPoly ν t lam n).eval x * (macdonaldOrthoPoly ν t lam (n + 1)).eval y) /
        (x - y) :=
  sum_eval_discreteOrthoPoly_mul_eq_div
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n hxy

/-- Leading power moment `∑' k, P_n(k) k^n ω_k = 1 / a_n`. -/
theorem tsum_eval_macdonaldOrthoPoly_mul_pow_self (n : ℕ) :
    ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ n *
      macdonaldWeight ν t lam k = 1 / macdonaldLeadCoeff ν t lam n :=
  tsum_eval_discreteOrthoPoly_mul_pow_self
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n

/-- Subleading power moment `∑' k, P_n(k) k^{n+1} ω_k = -b_{n+1} / (a_{n+1} a_n)`. -/
theorem tsum_eval_macdonaldOrthoPoly_mul_pow_succ (n : ℕ) :
    ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ (n + 1) *
      macdonaldWeight ν t lam k =
      -macdonaldSubleadCoeff ν t lam (n + 1) /
        (macdonaldLeadCoeff ν t lam (n + 1) * macdonaldLeadCoeff ν t lam n) :=
  tsum_eval_discreteOrthoPoly_mul_pow_succ
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n

/-- Equation `(2.40)`: `∑' k, P_n(k) k^{n+2} ω_k = b_{n+2} b_{n+1} / (a_{n+2} a_{n+1} a_n) -
c_{n+2} / (a_{n+2} a_n)`. -/
theorem tsum_eval_macdonaldOrthoPoly_mul_pow_add_two (n : ℕ) :
    ∑' k : ℕ, (macdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) ^ (n + 2) *
      macdonaldWeight ν t lam k =
      macdonaldSubleadCoeff ν t lam (n + 2) * macdonaldSubleadCoeff ν t lam (n + 1) /
        (macdonaldLeadCoeff ν t lam (n + 2) * macdonaldLeadCoeff ν t lam (n + 1) *
          macdonaldLeadCoeff ν t lam n) -
        macdonaldSubsubleadCoeff ν t lam (n + 2) /
          (macdonaldLeadCoeff ν t lam (n + 2) * macdonaldLeadCoeff ν t lam n) :=
  tsum_eval_discreteOrthoPoly_mul_pow_add_two
    (isAdmissibleDiscreteWeight_macdonaldWeight hν ht hlam0 hlam1) n

end Specialized

/-! ### Parameter differentiability in $t$ and $\lambda$ -/

section TimeDeriv

variable {ν t₀ lam : ℝ} (hν : -1 < ν) (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1)
include hν ht₀ hlam0 hlam1

theorem differentiableAt_coeff_macdonaldOrthoPoly_time (n j : ℕ) :
    DifferentiableAt ℝ (fun t ↦ (macdonaldOrthoPoly ν t lam n).coeff j) t₀ :=
  differentiableAt_coeff_discreteOrthoPoly
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1) n j

theorem differentiableAt_macdonaldLeadCoeff_time (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ macdonaldLeadCoeff ν t lam n) t₀ :=
  differentiableAt_discreteLeadCoeff
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1) n

theorem differentiableAt_macdonaldSubleadCoeff_time (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ macdonaldSubleadCoeff ν t lam n) t₀ :=
  differentiableAt_discreteSubleadCoeff
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1) n

theorem differentiableAt_macdonaldSubsubleadCoeff_time (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ macdonaldSubsubleadCoeff ν t lam n) t₀ :=
  differentiableAt_discreteSubsubleadCoeff
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1) n

theorem differentiableAt_macdonaldRecA_time (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ macdonaldRecA ν t lam n) t₀ :=
  differentiableAt_discreteRecA
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1) n

theorem differentiableAt_macdonaldRecB_time (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ macdonaldRecB ν t lam n) t₀ :=
  differentiableAt_discreteRecB
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1) n

theorem hasDerivAt_eval_macdonaldOrthoPoly_time (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (macdonaldOrthoPoly ν t lam n).eval x)
      (∑ j ∈ Finset.range (n + 1),
        deriv (fun t ↦ (macdonaldOrthoPoly ν t lam n).coeff j) t₀ * x ^ j) t₀ :=
  hasDerivAt_eval_discreteOrthoPoly
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_time hν ht₀ hlam0.le hlam1) n x

end TimeDeriv

section LamDeriv

variable {ν t lam₀ : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1)
include hν ht hlam0 hlam1

theorem differentiableAt_coeff_macdonaldOrthoPoly_lam (n j : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ (macdonaldOrthoPoly ν t lam n).coeff j) lam₀ :=
  differentiableAt_coeff_discreteOrthoPoly
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1) n j

theorem differentiableAt_macdonaldLeadCoeff_lam (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ macdonaldLeadCoeff ν t lam n) lam₀ :=
  differentiableAt_discreteLeadCoeff
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1) n

theorem differentiableAt_macdonaldSubleadCoeff_lam (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ macdonaldSubleadCoeff ν t lam n) lam₀ :=
  differentiableAt_discreteSubleadCoeff
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1) n

theorem differentiableAt_macdonaldSubsubleadCoeff_lam (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ macdonaldSubsubleadCoeff ν t lam n) lam₀ :=
  differentiableAt_discreteSubsubleadCoeff
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1) n

theorem differentiableAt_macdonaldRecA_lam (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ macdonaldRecA ν t lam n) lam₀ :=
  differentiableAt_discreteRecA
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1) n

theorem differentiableAt_macdonaldRecB_lam (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ macdonaldRecB ν t lam n) lam₀ :=
  differentiableAt_discreteRecB
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1) n

theorem hasDerivAt_eval_macdonaldOrthoPoly_lam (n : ℕ) (x : ℝ) :
    HasDerivAt (fun lam ↦ (macdonaldOrthoPoly ν t lam n).eval x)
      (∑ j ∈ Finset.range (n + 1),
        deriv (fun lam ↦ (macdonaldOrthoPoly ν t lam n).coeff j) lam₀ * x ^ j) lam₀ :=
  hasDerivAt_eval_discreteOrthoPoly
    (eventually_isAdmissibleDiscreteWeight_macdonaldWeight_lam hν ht hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_macdonaldWeight_lam hν ht hlam0 hlam1) n x

end LamDeriv

/-! ### Term-by-term $\lambda$-differentiation of polynomial-weighted series -/

private lemma norm_le_add_one_of_continuousAt_lam {f : ℝ → ℝ} {lam₀ : ℝ}
    (hf : ContinuousAt f lam₀) : ∀ᶠ lam in 𝓝 lam₀, ‖f lam‖ ≤ ‖f lam₀‖ + 1 := by
  filter_upwards [Metric.tendsto_nhds.mp hf.norm 1 zero_lt_one] with lam hlam
  rw [Real.dist_eq, abs_sub_lt_iff] at hlam
  linarith

/-- Term-by-term $\lambda$-differentiation of
`lam ↦ ∑' k, (P lam).eval k * macdonaldWeight ν t lam k` at `0 < lam₀ < 1` for polynomial families
`P : ℝ → ℝ[X]` of locally bounded degree with $C^1$ coefficients. -/
theorem hasDerivAt_tsum_eval_mul_macdonaldWeight_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) {P : ℝ → ℝ[X]} {D : ℕ}
    (hdeg : ∀ᶠ lam in 𝓝 lam₀, (P lam).natDegree ≤ D)
    (hcoeff : ∀ j ≤ D, ContDiffAt ℝ 1 (fun lam ↦ (P lam).coeff j) lam₀) :
    HasDerivAt (fun lam ↦ ∑' k : ℕ, (P lam).eval (k : ℝ) * macdonaldWeight ν t lam k)
      (∑' k : ℕ,
        ((∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam₀ * (k : ℝ) ^ j) *
            macdonaldWeight ν t lam₀ k +
          (P lam₀).eval (k : ℝ) *
            (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam₀ ^ (k - 1)) /
              (k.factorial : ℝ)))) lam₀ := by
  have hc_diff : ∀ᶠ lam in 𝓝 lam₀, ∀ j ∈ Finset.Iic D,
      DifferentiableAt ℝ (fun u ↦ (P u).coeff j) lam := by
    refine Filter.eventually_all_finset _ |>.mpr fun j hj ↦ ?_
    filter_upwards [(hcoeff j (Finset.mem_Iic.mp hj)).eventually
      (by simp : (1 : WithTop ℕ∞) ≠ ∞)] with lam hlam using hlam.differentiableAt_one
  have hc0_bd : ∀ᶠ lam in 𝓝 lam₀, ∀ j ∈ Finset.Iic D,
      ‖(P lam).coeff j‖ ≤ ‖(P lam₀).coeff j‖ + 1 :=
    Filter.eventually_all_finset _ |>.mpr fun j hj ↦
      norm_le_add_one_of_continuousAt_lam (hcoeff j (Finset.mem_Iic.mp hj)).continuousAt
  have hc1_bd : ∀ᶠ lam in 𝓝 lam₀, ∀ j ∈ Finset.Iic D,
      ‖deriv (fun u ↦ (P u).coeff j) lam‖ ≤ ‖deriv (fun u ↦ (P u).coeff j) lam₀‖ + 1 := by
    refine Filter.eventually_all_finset _ |>.mpr fun j hj ↦ ?_
    have hcd : ContinuousAt (deriv (fun u ↦ (P u).coeff j)) lam₀ :=
      ((hcoeff j (Finset.mem_Iic.mp hj)).derivWithin
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
    exact norm_le_add_one_of_continuousAt_lam hcd
  let r : ℝ := (1 + lam₀) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hnhds : ∀ᶠ lam in 𝓝 lam₀,
      lam ∈ Ioo (lam₀ / 2) r ∧ (P lam).natDegree ≤ D ∧
        (∀ j ≤ D, DifferentiableAt ℝ (fun u ↦ (P u).coeff j) lam) ∧
        (∀ j ≤ D, ‖(P lam).coeff j‖ ≤ ‖(P lam₀).coeff j‖ + 1) ∧
        (∀ j ≤ D, ‖deriv (fun u ↦ (P u).coeff j) lam‖ ≤
          ‖deriv (fun u ↦ (P u).coeff j) lam₀‖ + 1) := by
    filter_upwards [eventually_gt_nhds (by linarith : lam₀ / 2 < lam₀),
      eventually_lt_nhds (by dsimp only [r]; linarith : lam₀ < r),
      hdeg, hc_diff, hc0_bd, hc1_bd] with lam h1 h2 h3 h4 h5 h6
    exact ⟨⟨h1, h2⟩, h3, fun j hj ↦ h4 j (Finset.mem_Iic.mpr hj),
      fun j hj ↦ h5 j (Finset.mem_Iic.mpr hj), fun j hj ↦ h6 j (Finset.mem_Iic.mpr hj)⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let g : ℕ → ℝ → ℝ := fun k lam ↦ (P lam).eval (k : ℝ) * macdonaldWeight ν t lam k
  let g' : ℕ → ℝ → ℝ := fun k lam ↦
    (∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) *
        macdonaldWeight ν t lam k +
      (P lam).eval (k : ℝ) *
        (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) / (k.factorial : ℝ))
  have hderiv_eval : ∀ (k : ℕ), ∀ lam ∈ Ioo a b,
      HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
        (∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) lam := by
    intro k lam hlam
    obtain ⟨_, hdeg_l, hdiff_l, _, _⟩ := hab hlam
    have hev : (fun u ↦ (P u).eval (k : ℝ)) =ᶠ[𝓝 lam]
        fun u ↦ ∑ j ∈ Finset.range (D + 1), (P u).coeff j * (k : ℝ) ^ j := by
      filter_upwards [isOpen_Ioo.mem_nhds hlam] with u hu
      exact (P u).eval_eq_sum_range' (Nat.lt_succ_of_le (hab hu).2.1) (k : ℝ)
    refine (HasDerivAt.fun_sum fun j hj ↦ ?_).congr_of_eventuallyEq hev
    exact ((hdiff_l j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).hasDerivAt).mul_const _
  have hderiv_g : ∀ (k : ℕ), ∀ lam ∈ Ioo a b, HasDerivAt (g k) (g' k lam) lam := fun k lam hlam ↦
    (hderiv_eval k lam hlam).mul (hasDerivAt_macdonaldWeight_lam ν t lam k)
  let M₀ : ℝ := ∑ j ∈ Finset.range (D + 1), (‖(P lam₀).coeff j‖ + 1)
  let M₁ : ℝ := ∑ j ∈ Finset.range (D + 1), (‖deriv (fun u ↦ (P u).coeff j) lam₀‖ + 1)
  let u : ℕ → ℝ := fun k ↦
    (M₁ + M₀ * r⁻¹) * (((k : ℝ) + 1) ^ (D + 1) *
      (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ)))
  have hu_sum : Summable u := by
    have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (D + 1) *
        (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by
      have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ (D + 1) *
          (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) =
          fun k : ℕ ↦ ∑ m ∈ Finset.range (D + 2), ((D + 1).choose m : ℝ) *
            ((k : ℝ) ^ m * (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by
        ext k; rw [add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [one_pow, mul_one]; ring
      rw [heq]
      refine summable_sum fun m _ ↦ ?_
      exact (summable_pow_mul_gamma_div_factorial hν hr0.le hr1 m).mul_left _
    exact h1.mul_left _
  have hbound : ∀ (k : ℕ), ∀ lam ∈ Ioo a b, ‖g' k lam‖ ≤ u k := by
    intro k lam hlam
    obtain ⟨hlam_oo, hdeg_l, _, hc0_l, hc1_l⟩ := hab hlam
    have hlam_pos : 0 < lam := lt_trans (by linarith) hlam_oo.1
    have hlam_le : lam ≤ r := hlam_oo.2.le
    have hk_le : ∀ j ∈ Finset.range (D + 1), (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ D := fun j hj ↦ by
      have hjD : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) j
        _ ≤ ((k : ℝ) + 1) ^ D := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hjD
    have hP_bd : ‖(P lam).eval (k : ℝ)‖ ≤ M₀ * ((k : ℝ) + 1) ^ D := by
      rw [(P lam).eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_l) (k : ℝ)]
      calc ‖∑ j ∈ Finset.range (D + 1), (P lam).coeff j * (k : ℝ) ^ j‖
          ≤ ∑ j ∈ Finset.range (D + 1), ‖(P lam).coeff j * (k : ℝ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (D + 1), (‖(P lam₀).coeff j‖ + 1) * ((k : ℝ) + 1) ^ D := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) j)]
            exact mul_le_mul (hc0_l j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hk_le j hj)
              (pow_nonneg (Nat.cast_nonneg k) j) (by positivity)
        _ = M₀ * ((k : ℝ) + 1) ^ D := by rw [← Finset.sum_mul]
    have hdP_bd : ‖∑ j ∈ Finset.range (D + 1),
        deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j‖ ≤ M₁ * ((k : ℝ) + 1) ^ D := by
      calc ‖∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j‖
          ≤ ∑ j ∈ Finset.range (D + 1),
              ‖deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (D + 1),
              (‖deriv (fun u ↦ (P u).coeff j) lam₀‖ + 1) * ((k : ℝ) + 1) ^ D := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) j)]
            exact mul_le_mul (hc1_l j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hk_le j hj)
              (pow_nonneg (Nat.cast_nonneg k) j) (by positivity)
        _ = M₁ * ((k : ℝ) + 1) ^ D := by rw [← Finset.sum_mul]
    have hw_nonneg : 0 ≤ macdonaldWeight ν t lam k :=
      (macdonaldWeight_pos hν ht hlam_pos k).le
    have hw_le : macdonaldWeight ν t lam k ≤
        Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ) :=
      (macdonaldWeight_le_gamma_mul hν ht hlam_pos.le k).trans (by
        have hpow : lam ^ k ≤ r ^ k := pow_le_pow_left₀ hlam_pos.le hlam_le k
        have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hgpos : 0 < Gamma ((k : ℝ) + ν + 1) := Gamma_pos_of_pos hord
        gcongr)
    have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ by positivity
    have hM₁_nonneg : 0 ≤ M₁ := Finset.sum_nonneg fun j _ ↦ by positivity
    dsimp only [g', u]
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hk_le_k1 : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
    have hk1_pow : ((k : ℝ) + 1) ^ D ≤ ((k : ℝ) + 1) ^ (D + 1) :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (Nat.le_succ D)
    have hterm2 : ‖(P lam).eval (k : ℝ) *
        (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) /
          (k.factorial : ℝ))‖ ≤
        (M₀ * r⁻¹) * (((k : ℝ) + 1) ^ (D + 1) *
          (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by
      cases k with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, norm_zero]
        have hg0' : 0 ≤ Gamma ((0 : ℝ) + ν + 1) := (Gamma_pos_of_pos (by linarith)).le
        exact mul_nonneg (by positivity) (by positivity)
      | succ j =>
        simp only [Nat.add_sub_cancel]
        have hord : 0 < ((j + 1 : ℕ) : ℝ) + ν + 1 := by
          linarith [Nat.cast_nonneg (α := ℝ) (j + 1)]
        have hker_le := macdonaldKernel_le_gamma hord ht
        have hker_pos := macdonaldKernel_pos hord ht
        have hpow_le : lam ^ j ≤ r ^ j := pow_le_pow_left₀ hlam_pos.le hlam_le j
        have hval_nonneg : 0 ≤ macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν + 1) t *
            (((j + 1 : ℕ) : ℝ) * lam ^ j) / ((j + 1).factorial : ℝ) := by positivity
        rw [norm_mul, Real.norm_of_nonneg hval_nonneg]
        calc ‖(P lam).eval ((j + 1 : ℕ) : ℝ)‖ *
              (macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν + 1) t *
                (((j + 1 : ℕ) : ℝ) * lam ^ j) / ((j + 1).factorial : ℝ))
            ≤ (M₀ * (((j + 1 : ℕ) : ℝ) + 1) ^ D) *
                (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) *
                  ((((j + 1 : ℕ) : ℝ) + 1) * r ^ j) / ((j + 1).factorial : ℝ)) := by
              refine mul_le_mul hP_bd ?_ hval_nonneg (by positivity)
              have h1 : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by linarith
              gcongr
          _ = (M₀ * r⁻¹) * ((((j + 1 : ℕ) : ℝ) + 1) ^ (D + 1) *
                (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) / ((j + 1).factorial : ℝ))) := by
              have hfac' : ((j + 1).factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
              rw [pow_succ r j, pow_succ (((j + 1 : ℕ) : ℝ) + 1) D]
              field_simp [hr0.ne', hfac']
    calc ‖(∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) *
            macdonaldWeight ν t lam k +
          (P lam).eval (k : ℝ) *
            (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) /
              (k.factorial : ℝ))‖
        ≤ ‖(∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) *
            macdonaldWeight ν t lam k‖ +
          ‖(P lam).eval (k : ℝ) *
            (macdonaldKernel ((k : ℝ) + ν + 1) t * ((k : ℝ) * lam ^ (k - 1)) /
              (k.factorial : ℝ))‖ := norm_add_le _ _
      _ ≤ (M₁ * ((k : ℝ) + 1) ^ (D + 1)) *
            (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ)) +
          (M₀ * r⁻¹) * (((k : ℝ) + 1) ^ (D + 1) *
            (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by
          rw [norm_mul, Real.norm_of_nonneg hw_nonneg]
          refine add_le_add ?_ hterm2
          exact mul_le_mul (hdP_bd.trans (mul_le_mul_of_nonneg_left hk1_pow hM₁_nonneg)) hw_le
            hw_nonneg (by positivity)
      _ = (M₁ + M₀ * r⁻¹) * (((k : ℝ) + 1) ^ (D + 1) *
            (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by ring
  have hg0 : Summable (fun k : ℕ ↦ g k lam₀) := by
    have h0 : Summable (fun k : ℕ ↦ (M₀ * ((k : ℝ) + 1) ^ D) *
        (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by
      have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) + 1) ^ D *
          (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by
        have heq : (fun k : ℕ ↦ ((k : ℝ) + 1) ^ D *
            (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) =
            fun k : ℕ ↦ ∑ m ∈ Finset.range (D + 1), (D.choose m : ℝ) *
              ((k : ℝ) ^ m * (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) := by
          ext k; rw [add_pow, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ ?_; simp only [one_pow, mul_one]; ring
        rw [heq]
        exact summable_sum fun m _ ↦
          (summable_pow_mul_gamma_div_factorial hν hr0.le hr1 m).mul_left _
      exact (h1.mul_left M₀).congr fun k ↦ by ring
    refine Summable.of_norm_bounded h0 fun k ↦ ?_
    obtain ⟨hlam_oo, hdeg_l, _, hc0_l, _⟩ := hab ⟨ha, hb⟩
    have hlam_pos : 0 < lam₀ := hlam0
    have hk_le : ∀ j ∈ Finset.range (D + 1), (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ D := fun j hj ↦ by
      have hjD : j ≤ D := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      calc (k : ℝ) ^ j ≤ ((k : ℝ) + 1) ^ j := pow_le_pow_left₀ (Nat.cast_nonneg k) (by linarith) j
        _ ≤ ((k : ℝ) + 1) ^ D := pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) hjD
    have hP_bd : ‖(P lam₀).eval (k : ℝ)‖ ≤ M₀ * ((k : ℝ) + 1) ^ D := by
      rw [(P lam₀).eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_l) (k : ℝ)]
      calc ‖∑ j ∈ Finset.range (D + 1), (P lam₀).coeff j * (k : ℝ) ^ j‖
          ≤ ∑ j ∈ Finset.range (D + 1), ‖(P lam₀).coeff j * (k : ℝ) ^ j‖ := norm_sum_le _ _
        _ ≤ ∑ j ∈ Finset.range (D + 1), (‖(P lam₀).coeff j‖ + 1) * ((k : ℝ) + 1) ^ D := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            rw [norm_mul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg k) j)]
            exact mul_le_mul (hc0_l j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (hk_le j hj)
              (pow_nonneg (Nat.cast_nonneg k) j) (by positivity)
        _ = M₀ * ((k : ℝ) + 1) ^ D := by rw [← Finset.sum_mul]
    have hw_nonneg : 0 ≤ macdonaldWeight ν t lam₀ k :=
      (macdonaldWeight_pos hν ht hlam_pos k).le
    have hw_le : macdonaldWeight ν t lam₀ k ≤
        Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ) :=
      (macdonaldWeight_le_gamma_mul hν ht hlam_pos.le k).trans (by
        have hpow : lam₀ ^ k ≤ r ^ k := pow_le_pow_left₀ hlam_pos.le hlam_oo.2.le k
        have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hgpos : 0 < Gamma ((k : ℝ) + ν + 1) := Gamma_pos_of_pos hord
        gcongr)
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg hw_nonneg]
    exact mul_le_mul hP_bd hw_le hw_nonneg (by positivity)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hderiv_g hbound ⟨ha, hb⟩ hg0 ⟨ha, hb⟩
  refine hmain.congr_deriv ?_
  refine tsum_congr fun k ↦ ?_
  dsimp only [g']

end Papers.arxiv_2107_00943

end
