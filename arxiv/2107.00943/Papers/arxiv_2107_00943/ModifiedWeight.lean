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

public import Papers.arxiv_2107_00943.MacdonaldOrthoBasic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Modified Macdonald Weight, Orthogonal Polynomials $Q_n^\nu$, and Parameter Regularity

Formalization of the modified discrete orthogonality weight
$$\tilde{\omega}_k^\nu(t, \lambda) = \rho_{k + \nu + 1}(\lambda t) \frac{\lambda^k}{k!}
  = \omega_k^\nu(\lambda t, \lambda)$$
and its orthonormal polynomial sequence $\{Q_n^\nu(x; t, \lambda)\}_{n \ge 0}$ from Section 4
(`lines 742–781`, Eqs. `(4.1)`–`(4.5)`) of Semyon Yakubovich, *Discrete orthogonal polynomials
associated with Macdonald function* (`main.tex`).

We establish:
1. **Modified weight $\tilde{\omega}_k^\nu(t, \lambda)$ and transport PDE**:
   admissibility on $\nu > -1$, $t \ge 0$, $0 < \lambda < 1$, partial derivatives in $t$ and
   $\lambda$, and the transport identity $t \partial_t \tilde{\omega}_k^\nu -
   \lambda \partial_\lambda \tilde{\omega}_k^\nu = -k \tilde{\omega}_k^\nu$.
2. **Orthonormal sequence $Q_n^\nu(x; t, \lambda)$ and recurrence `(4.1)`–`(4.5)`**:
   orthonormality `(4.1)`, vanishing monomial and rising-Pochhammer moments `(4.2)`–`(4.3)`, top
   coefficients $\alpha_n^\nu, \beta_n^\nu$ `(4.4)`, the three-term recurrence `(4.5)` with
   coefficients $q_n^\nu, h_n^\nu$, and the shifted moment identity used in `(4.7)`–`(4.8)`.
3. **Parameter regularity in $t$ and $\lambda$**:
   differentiability and $C^1$ regularity of the moments, polynomial coefficients, leading and
   subleading coefficients, recurrence coefficients $q_n^\nu, h_n^\nu$, and pointwise evaluations
   $Q_n^\nu(x; t, \lambda)$, together with term-by-term differentiation of weighted polynomial
   series in $t$ and $\lambda$.

## Main declarations

- **Modified weight $\tilde{\omega}_k^\nu(t, \lambda)$**:
  `modifiedMacdonaldWeight`, `modifiedMacdonaldWeight_def`, `modifiedMacdonaldWeight_eq_kernel`,
  `modifiedMacdonaldWeight_pos`, `isAdmissibleDiscreteWeight_modifiedMacdonaldWeight`,
  `hasDerivAt_modifiedMacdonaldWeight_time`, `deriv_modifiedMacdonaldWeight_time`,
  `hasDerivAt_modifiedMacdonaldWeight_lam`, `deriv_modifiedMacdonaldWeight_lam`,
  `transport_modifiedMacdonaldWeight`.
- **Modified orthogonal polynomials & recurrence `(4.1)`–`(4.5)`**:
  `modifiedMacdonaldOrthoPoly`, `modifiedMacdonaldOrthoPoly_eq`,
  `modifiedLeadCoeff`, `modifiedLeadCoeff_eq`, `modifiedSubleadCoeff`, `modifiedSubleadCoeff_eq`,
  `modifiedRecQ`, `modifiedRecQ_eq`, `modifiedRecH`, `modifiedRecH_eq`,
  `discreteInner_modifiedMacdonaldOrthoPoly`,
  `tsum_eval_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero`,
  `tsum_eval_modifiedMacdonaldOrthoPoly_mul_ascPochhammer_eq_zero`,
  `mul_eval_modifiedMacdonaldOrthoPoly`, `tsum_eval_modifiedMacdonaldOrthoPoly_mul_X_mul_pow`.
- **Parameter regularity & term-by-term series differentiation**:
  `differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time`,
  `differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam`,
  `differentiableAt_coeff_modifiedMacdonaldOrthoPoly_time`,
  `differentiableAt_coeff_modifiedMacdonaldOrthoPoly_lam`,
  `differentiableAt_modifiedLeadCoeff_time`, `differentiableAt_modifiedLeadCoeff_lam`,
  `differentiableAt_modifiedSubleadCoeff_time`, `differentiableAt_modifiedSubleadCoeff_lam`,
  `differentiableAt_modifiedRecQ_time`, `differentiableAt_modifiedRecQ_lam`,
  `differentiableAt_modifiedRecH_time`, `differentiableAt_modifiedRecH_lam`,
  `hasDerivAt_eval_modifiedMacdonaldOrthoPoly_time`,
  `hasDerivAt_eval_modifiedMacdonaldOrthoPoly_lam`,
  `hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_time`,
  `hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_lam`,
  `contDiffAt_coeff_modifiedMacdonaldOrthoPoly_time`,
  `contDiffAt_coeff_modifiedMacdonaldOrthoPoly_lam`.

## Source correspondence

`main.tex` (`arXiv:2107.00943`), Section 4 (`lines 742–781`):
- Modified weight & Eqs. `(4.1)`–`(4.5)` (`lines 744–767`):
  `modifiedMacdonaldWeight`, `modifiedMacdonaldOrthoPoly`, `modifiedLeadCoeff`,
  `modifiedSubleadCoeff`, `modifiedRecQ`, `modifiedRecH`,
  `discreteInner_modifiedMacdonaldOrthoPoly`,
  `tsum_eval_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero`,
  `tsum_eval_modifiedMacdonaldOrthoPoly_mul_ascPochhammer_eq_zero`,
  `mul_eval_modifiedMacdonaldOrthoPoly`.
- Shifted moment identity (`line 781`):
  `tsum_eval_modifiedMacdonaldOrthoPoly_mul_X_mul_pow`.

## Formalization notes

None (see `Papers/arxiv_2107_00943/ModifiedPolynomials.lean` for Eq. `(4.14)`).
-/

public section

open Filter Finset Polynomial Real Set
open scoped Polynomial Topology ContDiff

namespace Papers.arxiv_2107_00943

/-! ### Modified Macdonald weight $\tilde{\omega}_k^\nu(t, \lambda)$ and derivatives -/

/-- Modified discrete Macdonald weight
$\tilde{\omega}_k^\nu(t, \lambda) = \rho_{k + \nu + 1}(\lambda t) \lambda^k / k!
= \omega_k^\nu(\lambda t, \lambda)$ on `ℕ`. -/
@[pp_nodot]
noncomputable def modifiedMacdonaldWeight (ν t lam : ℝ) (k : ℕ) : ℝ :=
  macdonaldWeight ν (lam * t) lam k

theorem modifiedMacdonaldWeight_def (ν t lam : ℝ) (k : ℕ) :
    modifiedMacdonaldWeight ν t lam k = macdonaldWeight ν (lam * t) lam k := by rfl

/-- Explicit kernel representation
`modifiedMacdonaldWeight ν t lam k = macdonaldKernel (k + ν + 1) (lam * t) * lam ^ k / k!`. -/
theorem modifiedMacdonaldWeight_eq_kernel (ν t lam : ℝ) (k : ℕ) :
    modifiedMacdonaldWeight ν t lam k =
      macdonaldKernel ((k : ℝ) + ν + 1) (lam * t) * lam ^ k / (k.factorial : ℝ) := by
  rw [modifiedMacdonaldWeight_def, macdonaldWeight_def]

/-- Strict positivity of `modifiedMacdonaldWeight ν t lam k` for `-1 < ν`, `0 ≤ t`, and `0 < lam`.
-/
theorem modifiedMacdonaldWeight_pos {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam : 0 < lam)
    (k : ℕ) : 0 < modifiedMacdonaldWeight ν t lam k :=
  macdonaldWeight_pos hν (mul_nonneg hlam.le ht) hlam k

/-- Admissibility of `modifiedMacdonaldWeight ν t lam` on `-1 < ν`, `0 ≤ t`, `0 < lam < 1`. -/
theorem isAdmissibleDiscreteWeight_modifiedMacdonaldWeight {ν t lam : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    IsAdmissibleDiscreteWeight (modifiedMacdonaldWeight ν t lam) :=
  isAdmissibleDiscreteWeight_macdonaldWeight hν (mul_nonneg hlam0.le ht) hlam0 hlam1

/-- Time derivative of `modifiedMacdonaldWeight` at `0 < t` and `0 < lam`:
`∂_t \tilde{ω}_k = -lam * (macdonaldKernel (k + ν) (lam * t) * lam ^ k / k!)`. -/
theorem hasDerivAt_modifiedMacdonaldWeight_time (ν lam : ℝ) {t : ℝ} (ht : 0 < t)
    (hlam : 0 < lam) (k : ℕ) :
    HasDerivAt (fun u ↦ modifiedMacdonaldWeight ν u lam k)
      (-lam * (macdonaldKernel ((k : ℝ) + ν) (lam * t) * lam ^ k / (k.factorial : ℝ))) t := by
  have hd_arg : HasDerivAt (fun u ↦ lam * u) (lam * 1) t := (hasDerivAt_id' t).const_mul lam
  have hd_ker := (hasDerivAt_macdonaldKernel ((k : ℝ) + ν + 1) (mul_pos hlam ht)).comp t hd_arg
  rw [show (k : ℝ) + ν + 1 - 1 = (k : ℝ) + ν by ring] at hd_ker
  have heq : (fun u ↦ modifiedMacdonaldWeight ν u lam k) =
      fun u ↦ macdonaldKernel ((k : ℝ) + ν + 1) (lam * u) * lam ^ k / (k.factorial : ℝ) := by
    ext u; exact modifiedMacdonaldWeight_eq_kernel ν u lam k
  rw [heq]
  refine ((hd_ker.mul_const (lam ^ k)).div_const (k.factorial : ℝ)).congr_deriv ?_
  ring

/-- Formula for `deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t` at `0 < t` and `0 < lam`. -/
theorem deriv_modifiedMacdonaldWeight_time (ν lam : ℝ) {t : ℝ} (ht : 0 < t)
    (hlam : 0 < lam) (k : ℕ) :
    deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t =
      -lam * (macdonaldKernel ((k : ℝ) + ν) (lam * t) * lam ^ k / (k.factorial : ℝ)) :=
  (hasDerivAt_modifiedMacdonaldWeight_time ν lam ht hlam k).deriv

/-- Derivative of `modifiedMacdonaldWeight` with respect to `lam` at `0 < t` and `0 < lam`. -/
theorem hasDerivAt_modifiedMacdonaldWeight_lam (ν : ℝ) {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 < lam) (k : ℕ) :
    HasDerivAt (fun s ↦ modifiedMacdonaldWeight ν t s k)
      ((-t * macdonaldKernel ((k : ℝ) + ν) (lam * t) * lam ^ k +
        macdonaldKernel ((k : ℝ) + ν + 1) (lam * t) * ((k : ℝ) * lam ^ (k - 1))) /
        (k.factorial : ℝ)) lam := by
  have hd_arg : HasDerivAt (fun s ↦ s * t) (1 * t) lam := (hasDerivAt_id' lam).mul_const t
  have hd_ker := (hasDerivAt_macdonaldKernel ((k : ℝ) + ν + 1) (mul_pos hlam ht)).comp lam hd_arg
  rw [show (k : ℝ) + ν + 1 - 1 = (k : ℝ) + ν by ring] at hd_ker
  have heq : (fun s ↦ modifiedMacdonaldWeight ν t s k) =
      fun s ↦ macdonaldKernel ((k : ℝ) + ν + 1) (s * t) * s ^ k / (k.factorial : ℝ) := by
    ext s; exact modifiedMacdonaldWeight_eq_kernel ν t s k
  rw [heq]
  refine ((hd_ker.mul (hasDerivAt_pow k lam)).div_const (k.factorial : ℝ)).congr_deriv ?_
  simp only [Function.comp_apply]; ring

/-- Formula for `deriv (fun s ↦ modifiedMacdonaldWeight ν t s k) lam` at `0 < t` and `0 < lam`. -/
theorem deriv_modifiedMacdonaldWeight_lam (ν : ℝ) {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 < lam) (k : ℕ) :
    deriv (fun s ↦ modifiedMacdonaldWeight ν t s k) lam =
      (-t * macdonaldKernel ((k : ℝ) + ν) (lam * t) * lam ^ k +
        macdonaldKernel ((k : ℝ) + ν + 1) (lam * t) * ((k : ℝ) * lam ^ (k - 1))) /
        (k.factorial : ℝ) :=
  (hasDerivAt_modifiedMacdonaldWeight_lam ν ht hlam k).deriv

/-- Transport differential identity for `modifiedMacdonaldWeight` on `0 < t`, `0 < lam`:
`t ∂_t \tilde{ω}_k - lam ∂_lam \tilde{ω}_k = -k * \tilde{ω}_k`. -/
theorem transport_modifiedMacdonaldWeight (ν : ℝ) {t lam : ℝ} (ht : 0 < t)
    (hlam : 0 < lam) (k : ℕ) :
    t * deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t -
        lam * deriv (fun s ↦ modifiedMacdonaldWeight ν t s k) lam =
      -((k : ℝ) * modifiedMacdonaldWeight ν t lam k) := by
  rw [deriv_modifiedMacdonaldWeight_time ν lam ht hlam k,
    deriv_modifiedMacdonaldWeight_lam ν ht hlam k, modifiedMacdonaldWeight_eq_kernel]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rcases k with _ | m
  · simp only [Nat.cast_zero, pow_zero, mul_one, zero_mul]
    field_simp [hfac]; ring
  · simp only [Nat.add_sub_cancel]; rw [pow_succ lam m]; field_simp [hfac]; ring

/-! ### Modified orthogonal polynomials $Q_n^\nu(x; t, \lambda)$ and recurrence `(4.1)`–`(4.5)` -/

/-- Modified orthonormal polynomial $Q_n^\nu(x; t, \lambda) = P_n^\nu(x; \lambda t, \lambda)$ for
the weight $\rho_{k + \nu + 1}(\lambda t) \lambda^k / k!$. -/
noncomputable def modifiedMacdonaldOrthoPoly (ν t lam : ℝ) (n : ℕ) : ℝ[X] :=
  discreteOrthoPoly (modifiedMacdonaldWeight ν t lam) n

theorem modifiedMacdonaldOrthoPoly_def (ν t lam : ℝ) (n : ℕ) :
    modifiedMacdonaldOrthoPoly ν t lam n =
      discreteOrthoPoly (modifiedMacdonaldWeight ν t lam) n := by rfl

/-- Identification `Q_n^\nu(x; t, \lambda) = P_n^\nu(x; \lambda t, \lambda)`. -/
theorem modifiedMacdonaldOrthoPoly_eq (ν t lam : ℝ) (n : ℕ) :
    modifiedMacdonaldOrthoPoly ν t lam n = macdonaldOrthoPoly ν (lam * t) lam n := by
  rw [modifiedMacdonaldOrthoPoly_def, macdonaldOrthoPoly_def,
    show modifiedMacdonaldWeight ν t lam = macdonaldWeight ν (lam * t) lam from
      funext (modifiedMacdonaldWeight_def ν t lam)]

/-- Leading coefficient $\alpha_n^\nu(t, \lambda)$ of $Q_n^\nu(x; t, \lambda)$. -/
noncomputable def modifiedLeadCoeff (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteLeadCoeff (modifiedMacdonaldWeight ν t lam) n

theorem modifiedLeadCoeff_def (ν t lam : ℝ) (n : ℕ) :
    modifiedLeadCoeff ν t lam n = discreteLeadCoeff (modifiedMacdonaldWeight ν t lam) n := by rfl

/-- Identification `\alpha_n^\nu(t, \lambda) = a_n^\nu(\lambda t, \lambda)`. -/
theorem modifiedLeadCoeff_eq (ν t lam : ℝ) (n : ℕ) :
    modifiedLeadCoeff ν t lam n = macdonaldLeadCoeff ν (lam * t) lam n := by
  rw [modifiedLeadCoeff_def, macdonaldLeadCoeff_def,
    show modifiedMacdonaldWeight ν t lam = macdonaldWeight ν (lam * t) lam from
      funext (modifiedMacdonaldWeight_def ν t lam)]

/-- Subleading coefficient $\beta_n^\nu(t, \lambda)$ of $Q_n^\nu(x; t, \lambda)$. -/
noncomputable def modifiedSubleadCoeff (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteSubleadCoeff (modifiedMacdonaldWeight ν t lam) n

theorem modifiedSubleadCoeff_def (ν t lam : ℝ) (n : ℕ) :
    modifiedSubleadCoeff ν t lam n =
      discreteSubleadCoeff (modifiedMacdonaldWeight ν t lam) n := by rfl

/-- Identification `\beta_n^\nu(t, \lambda) = b_n^\nu(\lambda t, \lambda)`. -/
theorem modifiedSubleadCoeff_eq (ν t lam : ℝ) (n : ℕ) :
    modifiedSubleadCoeff ν t lam n = macdonaldSubleadCoeff ν (lam * t) lam n := by
  rw [modifiedSubleadCoeff_def, macdonaldSubleadCoeff_def,
    show modifiedMacdonaldWeight ν t lam = macdonaldWeight ν (lam * t) lam from
      funext (modifiedMacdonaldWeight_def ν t lam)]

/-- Off-diagonal recurrence coefficient $q_n^\nu(t, \lambda) = \alpha_{n-1}^\nu / \alpha_n^\nu$
for $Q_n^\nu$. -/
noncomputable def modifiedRecQ (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteRecA (modifiedMacdonaldWeight ν t lam) n

theorem modifiedRecQ_def (ν t lam : ℝ) (n : ℕ) :
    modifiedRecQ ν t lam n = discreteRecA (modifiedMacdonaldWeight ν t lam) n := by rfl

/-- Identification `q_n^\nu(t, \lambda) = A_n^\nu(\lambda t, \lambda)`. -/
theorem modifiedRecQ_eq (ν t lam : ℝ) (n : ℕ) :
    modifiedRecQ ν t lam n = macdonaldRecA ν (lam * t) lam n := by
  rw [modifiedRecQ_def, macdonaldRecA_def,
    show modifiedMacdonaldWeight ν t lam = macdonaldWeight ν (lam * t) lam from
      funext (modifiedMacdonaldWeight_def ν t lam)]

@[simp]
theorem modifiedRecQ_zero (ν t lam : ℝ) : modifiedRecQ ν t lam 0 = 0 :=
  discreteRecA_zero _

theorem modifiedRecQ_succ (ν t lam : ℝ) (n : ℕ) :
    modifiedRecQ ν t lam (n + 1) =
      modifiedLeadCoeff ν t lam n / modifiedLeadCoeff ν t lam (n + 1) :=
  discreteRecA_succ _ n

/-- Diagonal recurrence coefficient
$h_n^\nu(t, \lambda) = \beta_n^\nu / \alpha_n^\nu - \beta_{n+1}^\nu / \alpha_{n+1}^\nu$
for $Q_n^\nu$. -/
noncomputable def modifiedRecH (ν t lam : ℝ) (n : ℕ) : ℝ :=
  discreteRecB (modifiedMacdonaldWeight ν t lam) n

theorem modifiedRecH_def (ν t lam : ℝ) (n : ℕ) :
    modifiedRecH ν t lam n = discreteRecB (modifiedMacdonaldWeight ν t lam) n := by rfl

/-- Identification `h_n^\nu(t, \lambda) = B_n^\nu(\lambda t, \lambda)`. -/
theorem modifiedRecH_eq (ν t lam : ℝ) (n : ℕ) :
    modifiedRecH ν t lam n = macdonaldRecB ν (lam * t) lam n := by
  rw [modifiedRecH_def, macdonaldRecB_def,
    show modifiedMacdonaldWeight ν t lam = macdonaldWeight ν (lam * t) lam from
      funext (modifiedMacdonaldWeight_def ν t lam)]

theorem modifiedRecH_eq_sub (ν t lam : ℝ) (n : ℕ) :
    modifiedRecH ν t lam n =
      modifiedSubleadCoeff ν t lam n / modifiedLeadCoeff ν t lam n -
        modifiedSubleadCoeff ν t lam (n + 1) / modifiedLeadCoeff ν t lam (n + 1) :=
  discreteRecB_def _ n

/-- Equation `(4.4)`: leading coefficient `\alpha_n^\nu` of `Q_n^\nu`. -/
theorem coeff_modifiedMacdonaldOrthoPoly_self (ν t lam : ℝ) (n : ℕ) :
    (modifiedMacdonaldOrthoPoly ν t lam n).coeff n = modifiedLeadCoeff ν t lam n := by
  rw [modifiedLeadCoeff_def, discreteLeadCoeff_def, modifiedMacdonaldOrthoPoly_def]

/-- Equation `(4.4)`: subleading coefficient `\beta_{n+1}^\nu` of `Q_{n+1}^\nu`. -/
theorem coeff_modifiedMacdonaldOrthoPoly_sub_one (ν t lam : ℝ) (n : ℕ) :
    (modifiedMacdonaldOrthoPoly ν t lam (n + 1)).coeff n =
      modifiedSubleadCoeff ν t lam (n + 1) := by
  rw [modifiedSubleadCoeff_def, discreteSubleadCoeff_succ, modifiedMacdonaldOrthoPoly_def]

section ModifiedOrtho

variable {ν t lam : ℝ} (hν : -1 < ν) (ht : 0 ≤ t) (hlam0 : 0 < lam) (hlam1 : lam < 1)
include hν ht hlam0 hlam1

/-- Exact degree `n` of `modifiedMacdonaldOrthoPoly ν t lam n`. -/
theorem natDegree_modifiedMacdonaldOrthoPoly (n : ℕ) :
    (modifiedMacdonaldOrthoPoly ν t lam n).natDegree = n :=
  natDegree_discreteOrthoPoly
    (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) n

/-- Strict positivity of `modifiedLeadCoeff ν t lam n`. -/
theorem modifiedLeadCoeff_pos (n : ℕ) : 0 < modifiedLeadCoeff ν t lam n :=
  discreteLeadCoeff_pos (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) n

/-- Strict positivity of `modifiedRecQ ν t lam (n + 1)`. -/
theorem modifiedRecQ_succ_pos (n : ℕ) : 0 < modifiedRecQ ν t lam (n + 1) :=
  discreteRecA_succ_pos (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) n

/-- Strict positivity of `modifiedRecH ν t lam n`. -/
theorem modifiedRecH_pos (n : ℕ) : 0 < modifiedRecH ν t lam n :=
  discreteRecB_pos (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) n

/-- Equation `(4.1)`: discrete orthonormality of `modifiedMacdonaldOrthoPoly ν t lam`. -/
theorem discreteInner_modifiedMacdonaldOrthoPoly (n m : ℕ) :
    discreteInner (modifiedMacdonaldWeight ν t lam)
      (modifiedMacdonaldOrthoPoly ν t lam n) (modifiedMacdonaldOrthoPoly ν t lam m) =
      if n = m then 1 else 0 :=
  discreteInner_discreteOrthoPoly
    (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) n m

/-- Equation `(4.2)`: vanishing of lower-order monomial moments `j < n` for `Q_n^\nu`. -/
theorem tsum_eval_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j = 0 :=
  tsum_eval_discreteOrthoPoly_mul_weight_mul_pow_eq_zero
    (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) hj

/-- Equation `(4.3)`: vanishing of lower-order rising-Pochhammer moments `(-k)_j` (`j < n`) for
`Q_n^\nu`. -/
theorem tsum_eval_modifiedMacdonaldOrthoPoly_mul_ascPochhammer_eq_zero {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
      modifiedMacdonaldWeight ν t lam k * (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 :=
  tsum_eval_discreteOrthoPoly_mul_weight_mul_ascPochhammer_eq_zero
    (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) hj

/-- Equation `(4.5)`: pointwise three-term recurrence
`x * Q_n(x) = q_{n+1} * Q_{n+1}(x) + h_n * Q_n(x) + q_n * Q_{n-1}(x)`. -/
theorem mul_eval_modifiedMacdonaldOrthoPoly (n : ℕ) (x : ℝ) :
    x * (modifiedMacdonaldOrthoPoly ν t lam n).eval x =
      modifiedRecQ ν t lam (n + 1) * (modifiedMacdonaldOrthoPoly ν t lam (n + 1)).eval x +
        modifiedRecH ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam n).eval x +
        modifiedRecQ ν t lam n * (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval x :=
  mul_eval_discreteOrthoPoly
    (isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1) n x

/-- Moment consequence of `(4.5)` used in `(4.7)`–`(4.8)`: for `j < n`,
`∑' k, Q_n(k) k \tilde{ω}_k k^j = q_n ∑' k, Q_{n-1}(k) \tilde{ω}_k k^j`. -/
theorem tsum_eval_modifiedMacdonaldOrthoPoly_mul_X_mul_pow {n j : ℕ} (hj : j < n) :
    ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
      modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j =
      modifiedRecQ ν t lam n * ∑' k : ℕ,
        (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j := by
  have hadm := isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht hlam0 hlam1
  rcases lt_or_eq_of_le (Nat.succ_le_of_lt hj) with hj1 | hj1
  · have h1 : ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j = 0 := by
      have heq : (fun k : ℕ ↦ (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) * (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) =
          fun k : ℕ ↦ (modifiedMacdonaldOrthoPoly ν t lam n).eval (k : ℝ) *
            modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ (j + 1) := by
        ext k; rw [pow_succ]; ring
      rw [heq]; exact tsum_eval_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero hν ht hlam0 hlam1 hj1
    have h2 : ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam (n - 1)).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j = 0 :=
      tsum_eval_modifiedMacdonaldOrthoPoly_mul_pow_eq_zero hν ht hlam0 hlam1 (by omega : j < n - 1)
    rw [h1, h2, mul_zero]
  · subst hj1
    have ha_ne : modifiedLeadCoeff ν t lam j ≠ 0 := (modifiedLeadCoeff_pos hν ht hlam0 hlam1 j).ne'
    have h1 : ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam (j + 1)).eval (k : ℝ) * (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j =
        1 / modifiedLeadCoeff ν t lam (j + 1) := by
      have heq : (fun k : ℕ ↦ (modifiedMacdonaldOrthoPoly ν t lam (j + 1)).eval (k : ℝ) * (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) =
          fun k : ℕ ↦ (modifiedMacdonaldOrthoPoly ν t lam (j + 1)).eval (k : ℝ) *
            (k : ℝ) ^ (j + 1) * modifiedMacdonaldWeight ν t lam k := by
        ext k; rw [pow_succ]; ring
      rw [heq, modifiedMacdonaldOrthoPoly_def, modifiedLeadCoeff_def]
      exact tsum_eval_discreteOrthoPoly_mul_pow_self hadm (j + 1)
    have h2 : ∑' k : ℕ, (modifiedMacdonaldOrthoPoly ν t lam (j + 1 - 1)).eval (k : ℝ) *
        modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j =
        1 / modifiedLeadCoeff ν t lam j := by
      have heq : (fun k : ℕ ↦ (modifiedMacdonaldOrthoPoly ν t lam (j + 1 - 1)).eval (k : ℝ) *
          modifiedMacdonaldWeight ν t lam k * (k : ℝ) ^ j) =
          fun k : ℕ ↦ (modifiedMacdonaldOrthoPoly ν t lam j).eval (k : ℝ) *
            (k : ℝ) ^ j * modifiedMacdonaldWeight ν t lam k := by
        ext k; rw [Nat.add_sub_cancel]; ring
      rw [heq, modifiedMacdonaldOrthoPoly_def, modifiedLeadCoeff_def]
      exact tsum_eval_discreteOrthoPoly_mul_pow_self hadm j
    rw [h1, h2, modifiedRecQ_succ]
    field_simp [ha_ne]

end ModifiedOrtho

/-! ### Parameter regularity in $t$ and $\lambda$ for modified polynomials -/

private lemma eventually_isAdmissible_modified_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    ∀ᶠ t in 𝓝 t₀, IsAdmissibleDiscreteWeight (modifiedMacdonaldWeight ν t lam) := by
  filter_upwards [eventually_gt_nhds ht₀] with t ht
  exact isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht.le hlam0 hlam1

private lemma eventually_isAdmissible_modified_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 ≤ t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) :
    ∀ᶠ lam in 𝓝 lam₀, IsAdmissibleDiscreteWeight (modifiedMacdonaldWeight ν t lam) := by
  filter_upwards [eventually_gt_nhds hlam0, eventually_lt_nhds hlam1] with lam h0 h1
  exact isAdmissibleDiscreteWeight_modifiedMacdonaldWeight hν ht h0 h1

/-- Time differentiability at `0 < t₀` of the `m`-th power moment of `modifiedMacdonaldWeight`
for `-1 < ν` and `0 < lam < 1`. -/
theorem differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : ℕ) :
    DifferentiableAt ℝ (fun t ↦ ∑' k : ℕ, (k : ℝ) ^ m * modifiedMacdonaldWeight ν t lam k) t₀ := by
  have hd := differentiableAt_tsum_pow_mul_macdonaldWeight_time hν (mul_pos hlam0 ht₀)
    hlam0.le hlam1 m
  exact hd.comp t₀ ((differentiableAt_id).const_mul lam)

/-- Time differentiability of each coefficient of `modifiedMacdonaldOrthoPoly ν t lam n`
at `0 < t₀`. -/
theorem differentiableAt_coeff_modifiedMacdonaldOrthoPoly_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n j : ℕ) :
    DifferentiableAt ℝ (fun t ↦ (modifiedMacdonaldOrthoPoly ν t lam n).coeff j) t₀ :=
  differentiableAt_coeff_discreteOrthoPoly
    (eventually_isAdmissible_modified_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time hν ht₀ hlam0 hlam1) n j

/-- Time differentiability of `modifiedLeadCoeff ν t lam n` at `0 < t₀`. -/
theorem differentiableAt_modifiedLeadCoeff_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ modifiedLeadCoeff ν t lam n) t₀ :=
  differentiableAt_discreteLeadCoeff
    (eventually_isAdmissible_modified_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time hν ht₀ hlam0 hlam1) n

/-- Time differentiability of `modifiedSubleadCoeff ν t lam n` at `0 < t₀`. -/
theorem differentiableAt_modifiedSubleadCoeff_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ modifiedSubleadCoeff ν t lam n) t₀ :=
  differentiableAt_discreteSubleadCoeff
    (eventually_isAdmissible_modified_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time hν ht₀ hlam0 hlam1) n

/-- Time differentiability of `modifiedRecQ ν t lam n` at `0 < t₀`. -/
theorem differentiableAt_modifiedRecQ_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ modifiedRecQ ν t lam n) t₀ :=
  differentiableAt_discreteRecA
    (eventually_isAdmissible_modified_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time hν ht₀ hlam0 hlam1) n

/-- Time differentiability of `modifiedRecH ν t lam n` at `0 < t₀`. -/
theorem differentiableAt_modifiedRecH_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun t ↦ modifiedRecH ν t lam n) t₀ :=
  differentiableAt_discreteRecB
    (eventually_isAdmissible_modified_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time hν ht₀ hlam0 hlam1) n

/-- Time derivative of pointwise evaluation `t ↦ (modifiedMacdonaldOrthoPoly ν t lam n).eval x`
at `0 < t₀`. -/
theorem hasDerivAt_eval_modifiedMacdonaldOrthoPoly_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun t ↦ (modifiedMacdonaldOrthoPoly ν t lam n).eval x)
      (∑ j ∈ Finset.range (n + 1),
        deriv (fun t ↦ (modifiedMacdonaldOrthoPoly ν t lam n).coeff j) t₀ * x ^ j) t₀ :=
  hasDerivAt_eval_discreteOrthoPoly
    (eventually_isAdmissible_modified_time hν ht₀ hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_time hν ht₀ hlam0 hlam1) n x

private lemma norm_le_add_one_of_continuousAt_mod {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : ContinuousAt f x₀) : ∀ᶠ x in 𝓝 x₀, ‖f x‖ ≤ ‖f x₀‖ + 1 := by
  filter_upwards [Metric.tendsto_nhds.mp hf.norm 1 zero_lt_one] with x hx
  rw [Real.dist_eq, abs_sub_lt_iff] at hx; linarith

private lemma summable_add_const_pow_mul_gamma_div_factorial_mod {ν r : ℝ} (hν : -1 < ν)
    (hr0 : 0 ≤ r) (hr1 : r < 1) (c : ℝ) (D : ℕ) :
    Summable
      (fun j : ℕ ↦ ((j : ℝ) + c) ^ D *
        (Gamma ((j : ℝ) + ν + 1) * r ^ j / (j.factorial : ℝ))) := by
  have heq :
      (fun j : ℕ ↦ ((j : ℝ) + c) ^ D *
        (Gamma ((j : ℝ) + ν + 1) * r ^ j / (j.factorial : ℝ))) =
      fun j : ℕ ↦ ∑ m ∈ Finset.range (D + 1), (D.choose m : ℝ) * c ^ (D - m) *
        ((j : ℝ) ^ m * (Gamma ((j : ℝ) + ν + 1) * r ^ j / (j.factorial : ℝ))) := by
    ext j; rw [add_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
  rw [heq]
  exact summable_sum fun m _ ↦ (summable_pow_mul_gamma_div_factorial hν hr0 hr1 m).mul_left _

private lemma gamma_le_inv_mul_gamma_add_one_of_succ {ν : ℝ} (hν : -1 < ν) (j : ℕ) :
    Gamma (((j + 1 : ℕ) : ℝ) + ν) ≤ (1 + ν)⁻¹ * Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) := by
  have hj_one : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
  have hord : 0 < ((j + 1 : ℕ) : ℝ) + ν := by linarith
  have h1ν : 0 < 1 + ν := by linarith
  have hrec := Gamma_add_one hord.ne'
  have hmul : (1 + ν) * Gamma (((j + 1 : ℕ) : ℝ) + ν) ≤ Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) := by
    rw [hrec]
    exact mul_le_mul_of_nonneg_right (by linarith) (Gamma_pos_of_pos hord).le
  calc Gamma (((j + 1 : ℕ) : ℝ) + ν)
      = (1 + ν)⁻¹ * ((1 + ν) * Gamma (((j + 1 : ℕ) : ℝ) + ν)) := by field_simp [h1ν.ne']
    _ ≤ (1 + ν)⁻¹ * Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) :=
        mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1ν.le)

private lemma norm_deriv_modifiedMacdonaldWeight_time_le {ν t₀ t lam : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam : 0 < lam)
    (hker : ‖macdonaldKernel ν (lam * t)‖ ≤ ‖macdonaldKernel ν (lam * t₀)‖ + 1) (k : ℕ) :
    ‖deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t‖ ≤
      if k = 0 then lam * (‖macdonaldKernel ν (lam * t₀)‖ + 1)
      else (1 + ν)⁻¹ * lam * (Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ)) := by
  rw [deriv_modifiedMacdonaldWeight_time ν lam ht hlam k]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one,
      div_one, ↓reduceIte, norm_neg, norm_mul, Real.norm_of_nonneg hlam.le]
    exact mul_le_mul_of_nonneg_left hker hlam.le
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    have hj_one : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hord : 0 < ((j + 1 : ℕ) : ℝ) + ν := by linarith
    have h1ν : 0 < 1 + ν := by linarith
    have hker_pos := macdonaldKernel_pos hord (mul_nonneg hlam.le ht.le)
    have hker_le := (macdonaldKernel_le_gamma hord (mul_nonneg hlam.le ht.le)).trans
      (gamma_le_inv_mul_gamma_add_one_of_succ hν j)
    rw [norm_mul, norm_neg, norm_div, Real.norm_of_nonneg hlam.le,
      Real.norm_of_nonneg (mul_nonneg hker_pos.le (pow_nonneg hlam.le _)),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc lam * (macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν) (lam * t) * lam ^ (j + 1) /
          ((j + 1).factorial : ℝ))
        ≤ lam * (((1 + ν)⁻¹ * Gamma (((j + 1 : ℕ) : ℝ) + ν + 1)) * lam ^ (j + 1) /
            ((j + 1).factorial : ℝ)) := by gcongr
      _ = (1 + ν)⁻¹ * lam * (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (j + 1) /
            ((j + 1).factorial : ℝ)) := by ring

private lemma norm_deriv_modifiedMacdonaldWeight_lam_le {ν t lam₀ lam r : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam) (hlam_r : lam ≤ r) (hr0 : 0 < r)
    (hker : ‖macdonaldKernel ν (lam * t)‖ ≤ ‖macdonaldKernel ν (lam₀ * t)‖ + 1) (k : ℕ) :
    ‖deriv (fun s ↦ modifiedMacdonaldWeight ν t s k) lam‖ ≤
      if k = 0 then t * (‖macdonaldKernel ν (lam₀ * t)‖ + 1)
      else ((1 + ν)⁻¹ * t + r⁻¹) * ((k : ℝ) + 1) *
        (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ)) := by
  rw [deriv_modifiedMacdonaldWeight_lam ν ht hlam0 k]
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, zero_mul, mul_zero, add_zero, pow_zero, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte, neg_mul, norm_neg, norm_mul,
      Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left hker ht.le
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have hj_one : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
    have hord1 : 0 < ((j + 1 : ℕ) : ℝ) + ν := by linarith
    have hord2 : 0 < ((j + 1 : ℕ) : ℝ) + ν + 1 := by linarith
    have h1ν : 0 < 1 + ν := by linarith
    have hker1_pos := macdonaldKernel_pos hord1 (mul_nonneg hlam0.le ht.le)
    have hker1_le := (macdonaldKernel_le_gamma hord1 (mul_nonneg hlam0.le ht.le)).trans
      (gamma_le_inv_mul_gamma_add_one_of_succ hν j)
    have hker2_pos := macdonaldKernel_pos hord2 (mul_nonneg hlam0.le ht.le)
    have hker2_le := macdonaldKernel_le_gamma hord2 (mul_nonneg hlam0.le ht.le)
    have hpow1 : lam ^ (j + 1) ≤ r ^ (j + 1) := pow_le_pow_left₀ hlam0.le hlam_r (j + 1)
    have hpow0 : lam ^ j ≤ r ^ j := pow_le_pow_left₀ hlam0.le hlam_r j
    have hfac : ((j + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + 1).factorial_ne_zero
    rw [norm_div, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc ‖-t * macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν) (lam * t) * lam ^ (j + 1) +
          macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν + 1) (lam * t) *
            (((j + 1 : ℕ) : ℝ) * lam ^ j)‖ / ((j + 1).factorial : ℝ)
        ≤ (‖-t * macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν) (lam * t) * lam ^ (j + 1)‖ +
            ‖macdonaldKernel (((j + 1 : ℕ) : ℝ) + ν + 1) (lam * t) *
              (((j + 1 : ℕ) : ℝ) * lam ^ j)‖) / ((j + 1).factorial : ℝ) :=
          div_le_div_of_nonneg_right (norm_add_le _ _) (Nat.cast_nonneg _)
      _ ≤ (t * ((1 + ν)⁻¹ * Gamma (((j + 1 : ℕ) : ℝ) + ν + 1)) * r ^ (j + 1) +
            Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * (((j + 1 : ℕ) : ℝ) + 1) * r ^ j) /
            ((j + 1).factorial : ℝ) := by
          refine div_le_div_of_nonneg_right (add_le_add ?_ ?_) (Nat.cast_nonneg _)
          · rw [norm_mul, norm_mul, norm_neg, Real.norm_of_nonneg ht.le,
              Real.norm_of_nonneg hker1_pos.le,
              Real.norm_of_nonneg (pow_nonneg hlam0.le (j + 1))]
            gcongr
          · rw [norm_mul, norm_mul, Real.norm_of_nonneg hker2_pos.le,
              Real.norm_of_nonneg (Nat.cast_nonneg _),
              Real.norm_of_nonneg (pow_nonneg hlam0.le j), ← mul_assoc]
            have hm_le : ((j + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by linarith
            gcongr
      _ = ((1 + ν)⁻¹ * t + r⁻¹ * (((j + 1 : ℕ) : ℝ) + 1)) *
            (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
          rw [pow_succ r j]; field_simp [hr0.ne', hfac]
      _ ≤ ((1 + ν)⁻¹ * t + r⁻¹) * (((j + 1 : ℕ) : ℝ) + 1) *
            (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
          have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) + 1 := by linarith
          have hpos_prod : 0 < (1 + ν)⁻¹ * t := mul_pos (inv_pos.mpr h1ν) ht
          have h2 : (1 + ν)⁻¹ * t + r⁻¹ * (((j + 1 : ℕ) : ℝ) + 1) ≤
              ((1 + ν)⁻¹ * t + r⁻¹) * (((j + 1 : ℕ) : ℝ) + 1) := by nlinarith
          gcongr

/-- Term-by-term time differentiation of
`t ↦ ∑' k, (P t).eval k * modifiedMacdonaldWeight ν t lam k` at `0 < t₀` for `0 < lam < 1`. -/
theorem hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) {P : ℝ → ℝ[X]} {D : ℕ}
    (hdeg : ∀ᶠ t in 𝓝 t₀, (P t).natDegree ≤ D)
    (hcoeff : ∀ j ≤ D, ContDiffAt ℝ 1 (fun t ↦ (P t).coeff j) t₀) :
    HasDerivAt (fun t ↦ ∑' k : ℕ, (P t).eval (k : ℝ) * modifiedMacdonaldWeight ν t lam k)
      (∑' k : ℕ,
        (deriv (fun u ↦ (P u).eval (k : ℝ)) t₀ * modifiedMacdonaldWeight ν t₀ lam k +
          (P t₀).eval (k : ℝ) *
            deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t₀)) t₀ := by
  let Q : ℝ → ℝ[X] := fun u ↦ P (u / lam)
  have hdiv_lin : ContDiff ℝ 1 (fun u : ℝ ↦ u / lam) := contDiff_id.div_const lam
  have hQ_deg : ∀ᶠ u in 𝓝 (lam * t₀), (Q u).natDegree ≤ D := by
    have hc : Tendsto (fun u : ℝ ↦ u / lam) (𝓝 (lam * t₀)) (𝓝 (lam * t₀ / lam)) :=
      (continuous_id.div_const lam).continuousAt
    rw [mul_div_cancel_left₀ t₀ hlam0.ne'] at hc
    exact hc.eventually hdeg
  have hQ_coeff : ∀ j ≤ D, ContDiffAt ℝ 1 (fun u ↦ (Q u).coeff j) (lam * t₀) := by
    intro j hj; dsimp only [Q]
    have hc := hcoeff j hj
    rw [← mul_div_cancel_left₀ t₀ hlam0.ne'] at hc
    exact hc.comp (lam * t₀) hdiv_lin.contDiffAt
  have hd_u := hasDerivAt_tsum_eval_mul_macdonaldWeight_time hν (mul_pos hlam0 ht₀)
    hlam0.le hlam1 (P := Q) hQ_deg hQ_coeff
  have hd_comp := hd_u.comp t₀ ((hasDerivAt_id' t₀).const_mul lam)
  have heq_fn :
      ((fun u ↦ ∑' k : ℕ, (Q u).eval (k : ℝ) * macdonaldWeight ν u lam k) ∘
        fun t ↦ lam * t) =
      fun t ↦ ∑' k : ℕ, (P t).eval (k : ℝ) * modifiedMacdonaldWeight ν t lam k := by
    ext t; simp only [Function.comp_apply, Q, mul_div_cancel_left₀ t hlam0.ne',
      modifiedMacdonaldWeight_def]
  rw [heq_fn] at hd_comp
  refine hd_comp.congr_deriv ?_
  rw [← tsum_mul_right]
  refine tsum_congr fun k ↦ ?_
  have hd_eval_Q : HasDerivAt (fun u ↦ (Q u).eval (k : ℝ))
      (deriv (fun t ↦ (P t).eval (k : ℝ)) t₀ * (1 / lam)) (lam * t₀) := by
    dsimp only [Q]
    have hdiff_P : DifferentiableAt ℝ (fun t ↦ (P t).eval (k : ℝ)) t₀ := by
      have hev : (fun t ↦ (P t).eval (k : ℝ)) =ᶠ[𝓝 t₀]
          fun t ↦ ∑ j ∈ Finset.range (D + 1), (P t).coeff j * (k : ℝ) ^ j := by
        filter_upwards [hdeg] with t ht
        exact (P t).eval_eq_sum_range' (Nat.lt_succ_of_le ht) (k : ℝ)
      exact (DifferentiableAt.fun_sum fun j hj ↦
        ((hcoeff j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).differentiableAt_one).mul_const
          _).congr_of_eventuallyEq hev
    have hd_div : HasDerivAt (fun u ↦ u / lam) (1 / lam) (lam * t₀) := by
      simpa using (hasDerivAt_id' (lam * t₀)).div_const lam
    exact (hdiff_P.hasDerivAt.comp_of_eq (lam * t₀) hd_div
      (mul_div_cancel_left₀ t₀ hlam0.ne').symm)
  have hd_w_u : HasDerivAt (fun u ↦ macdonaldWeight ν u lam k)
      (deriv (fun t ↦ modifiedMacdonaldWeight ν t lam k) t₀ * (1 / lam)) (lam * t₀) := by
    have hd_div : HasDerivAt (fun u ↦ u / lam) (1 / lam) (lam * t₀) := by
      simpa using (hasDerivAt_id' (lam * t₀)).div_const lam
    have hd_w_t := hasDerivAt_modifiedMacdonaldWeight_time ν lam ht₀ hlam0 k
    have hc := hd_w_t.comp_of_eq (lam * t₀) hd_div (mul_div_cancel_left₀ t₀ hlam0.ne').symm
    have heq_w : ((fun t ↦ modifiedMacdonaldWeight ν t lam k) ∘ fun u ↦ u / lam) =
        fun u ↦ macdonaldWeight ν u lam k := by
      ext u; simp [modifiedMacdonaldWeight_def, mul_div_cancel₀ u hlam0.ne']
    rw [heq_w, ← hd_w_t.deriv] at hc
    exact hc
  have hQ0 : (Q (lam * t₀)).eval (k : ℝ) = (P t₀).eval (k : ℝ) := by
    simp [Q, mul_div_cancel_left₀ t₀ hlam0.ne']
  have hw0 : macdonaldWeight ν (lam * t₀) lam k = modifiedMacdonaldWeight ν t₀ lam k := rfl
  rw [hd_eval_Q.deriv, hd_w_u.deriv, hQ0, hw0]
  field_simp [hlam0.ne']

/-- Term-by-term $\lambda$-differentiation of
`lam ↦ ∑' k, (P lam).eval k * modifiedMacdonaldWeight ν t lam k` at `0 < lam₀ < 1` for
`0 < t` and polynomial families `P : ℝ → ℝ[X]` of locally bounded degree with $C^1$ coefficients. -/
theorem hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) {P : ℝ → ℝ[X]} {D : ℕ}
    (hdeg : ∀ᶠ lam in 𝓝 lam₀, (P lam).natDegree ≤ D)
    (hcoeff : ∀ j ≤ D, ContDiffAt ℝ 1 (fun lam ↦ (P lam).coeff j) lam₀) :
    HasDerivAt (fun lam ↦ ∑' k : ℕ, (P lam).eval (k : ℝ) * modifiedMacdonaldWeight ν t lam k)
      (∑' k : ℕ,
        ((∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam₀ * (k : ℝ) ^ j) *
            modifiedMacdonaldWeight ν t lam₀ k +
          (P lam₀).eval (k : ℝ) *
            deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam₀)) lam₀ := by
  have hker_cont : ContinuousAt (fun lam ↦ macdonaldKernel ν (lam * t)) lam₀ := by
    have h1 : ContinuousAt (macdonaldKernel ν) (lam₀ * t) :=
      (contDiffOn_macdonaldKernel_Ioi ν).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos hlam0 ht))
    have h2 : ContinuousAt (fun lam ↦ lam * t) lam₀ := continuousAt_id.mul continuousAt_const
    exact ContinuousAt.comp (f := fun lam ↦ lam * t) h1 h2
  have hc_diff : ∀ᶠ lam in 𝓝 lam₀, ∀ j ∈ Finset.Iic D,
      DifferentiableAt ℝ (fun u ↦ (P u).coeff j) lam := by
    refine Filter.eventually_all_finset _ |>.mpr fun j hj ↦ ?_
    filter_upwards [(hcoeff j (Finset.mem_Iic.mp hj)).eventually
      (by simp : (1 : WithTop ℕ∞) ≠ ∞)] with lam hlam using hlam.differentiableAt_one
  have hc0_bd : ∀ᶠ lam in 𝓝 lam₀, ∀ j ∈ Finset.Iic D,
      ‖(P lam).coeff j‖ ≤ ‖(P lam₀).coeff j‖ + 1 :=
    Filter.eventually_all_finset _ |>.mpr fun j hj ↦
      norm_le_add_one_of_continuousAt_mod (hcoeff j (Finset.mem_Iic.mp hj)).continuousAt
  have hc1_bd : ∀ᶠ lam in 𝓝 lam₀, ∀ j ∈ Finset.Iic D,
      ‖deriv (fun u ↦ (P u).coeff j) lam‖ ≤ ‖deriv (fun u ↦ (P u).coeff j) lam₀‖ + 1 := by
    refine Filter.eventually_all_finset _ |>.mpr fun j hj ↦ ?_
    have hcd : ContinuousAt (deriv (fun u ↦ (P u).coeff j)) lam₀ :=
      ((hcoeff j (Finset.mem_Iic.mp hj)).derivWithin
        (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuousAt
    exact norm_le_add_one_of_continuousAt_mod hcd
  let r : ℝ := (1 + lam₀) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hnhds : ∀ᶠ lam in 𝓝 lam₀,
      lam ∈ Ioo (lam₀ / 2) r ∧ (P lam).natDegree ≤ D ∧
        ‖macdonaldKernel ν (lam * t)‖ ≤ ‖macdonaldKernel ν (lam₀ * t)‖ + 1 ∧
        (∀ j ≤ D, DifferentiableAt ℝ (fun u ↦ (P u).coeff j) lam) ∧
        (∀ j ≤ D, ‖(P lam).coeff j‖ ≤ ‖(P lam₀).coeff j‖ + 1) ∧
        (∀ j ≤ D, ‖deriv (fun u ↦ (P u).coeff j) lam‖ ≤
          ‖deriv (fun u ↦ (P u).coeff j) lam₀‖ + 1) := by
    filter_upwards [eventually_gt_nhds (by linarith : lam₀ / 2 < lam₀),
      eventually_lt_nhds (by dsimp only [r]; linarith : lam₀ < r),
      hdeg, norm_le_add_one_of_continuousAt_mod hker_cont, hc_diff, hc0_bd, hc1_bd] with
      lam h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨h1, h2⟩, h3, h4, fun j hj ↦ h5 j (Finset.mem_Iic.mpr hj),
      fun j hj ↦ h6 j (Finset.mem_Iic.mpr hj), fun j hj ↦ h7 j (Finset.mem_Iic.mpr hj)⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let g : ℕ → ℝ → ℝ := fun k lam ↦ (P lam).eval (k : ℝ) * modifiedMacdonaldWeight ν t lam k
  let g' : ℕ → ℝ → ℝ := fun k lam ↦
    (∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) *
        modifiedMacdonaldWeight ν t lam k +
      (P lam).eval (k : ℝ) * deriv (fun u ↦ modifiedMacdonaldWeight ν t u k) lam
  have hderiv_eval : ∀ k : ℕ, ∀ lam ∈ Ioo a b,
      HasDerivAt (fun u ↦ (P u).eval (k : ℝ))
        (∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (k : ℝ) ^ j) lam := by
    intro k lam hlam
    obtain ⟨_, hdeg_l, _, hdiff_l, _, _⟩ := hab hlam
    have hev : (fun u ↦ (P u).eval (k : ℝ)) =ᶠ[𝓝 lam]
        fun u ↦ ∑ j ∈ Finset.range (D + 1), (P u).coeff j * (k : ℝ) ^ j := by
      filter_upwards [isOpen_Ioo.mem_nhds hlam] with u hu
      exact (P u).eval_eq_sum_range' (Nat.lt_succ_of_le (hab hu).2.1) (k : ℝ)
    refine (HasDerivAt.fun_sum fun j hj ↦ ?_).congr_of_eventuallyEq hev
    exact ((hdiff_l j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).hasDerivAt).mul_const _
  have hderiv_g : ∀ k : ℕ, ∀ lam ∈ Ioo a b, HasDerivAt (g k) (g' k lam) lam := by
    intro k lam hlam
    have hlam_pos : 0 < lam := lt_trans (by linarith) (hab hlam).1.1
    dsimp only [g, g']
    rw [deriv_modifiedMacdonaldWeight_lam ν ht hlam_pos k]
    exact (hderiv_eval k lam hlam).mul
      (hasDerivAt_modifiedMacdonaldWeight_lam ν ht hlam_pos k)
  let M₀ : ℝ := ∑ j ∈ Finset.range (D + 1), (‖(P lam₀).coeff j‖ + 1)
  let M₁ : ℝ := ∑ j ∈ Finset.range (D + 1), (‖deriv (fun u ↦ (P u).coeff j) lam₀‖ + 1)
  let u : ℕ → ℝ := fun k ↦
    if k = 0 then
      M₁ * (Gamma (ν + 1) * 1 / 1) + M₀ * (t * (‖macdonaldKernel ν (lam₀ * t)‖ + 1))
    else
      (M₁ + M₀ * ((1 + ν)⁻¹ * t + r⁻¹)) * (((k : ℝ) + 1) ^ (D + 1) *
        (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ)))
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun m : ℕ ↦ u (m + 1)) = fun m : ℕ ↦
        (M₁ + M₀ * ((1 + ν)⁻¹ * t + r⁻¹)) * ((((m + 1 : ℕ) : ℝ) + 1) ^ (D + 1) *
          (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * r ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
      ext m; simp [u]
    rw [heq]
    exact ((summable_nat_add_iff 1).mpr
      (summable_add_const_pow_mul_gamma_div_factorial_mod hν hr0.le hr1 1 (D + 1))).mul_left _
  have hbound : ∀ k : ℕ, ∀ lam ∈ Ioo a b, ‖g' k lam‖ ≤ u k := by
    intro k lam hlam
    obtain ⟨hlam_oo, hdeg_l, hker_l, _, hc0_l, hc1_l⟩ := hab hlam
    have hlam_pos : 0 < lam := lt_trans (by linarith) hlam_oo.1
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
    have hw_nonneg : 0 ≤ modifiedMacdonaldWeight ν t lam k :=
      (modifiedMacdonaldWeight_pos hν ht.le hlam_pos k).le
    have hw_le : modifiedMacdonaldWeight ν t lam k ≤
        Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ) :=
      (macdonaldWeight_le_gamma_mul hν (mul_nonneg hlam_pos.le ht.le) hlam_pos.le k).trans (by
        have hpow : lam ^ k ≤ r ^ k := pow_le_pow_left₀ hlam_pos.le hlam_oo.2.le k
        have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hgpos : 0 < Gamma ((k : ℝ) + ν + 1) := Gamma_pos_of_pos hord
        gcongr)
    have hM₀_nonneg : 0 ≤ M₀ := Finset.sum_nonneg fun j _ ↦ by positivity
    have hM₁_nonneg : 0 ≤ M₁ := Finset.sum_nonneg fun j _ ↦ by positivity
    have hdw_le := norm_deriv_modifiedMacdonaldWeight_lam_le hν ht hlam_pos hlam_oo.2.le hr0
      hker_l k
    dsimp only [g', u]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg hw_nonneg]
    cases k with
    | zero =>
      simp only [Nat.cast_zero, ↓reduceIte] at hdw_le ⊢
      have hw0_le : modifiedMacdonaldWeight ν t lam 0 ≤ Gamma (ν + 1) * 1 / 1 := by
        simpa using hw_le
      have hdP0 : ‖∑ j ∈ Finset.range (D + 1), deriv (fun u ↦ (P u).coeff j) lam * (0 : ℝ) ^ j‖ ≤
          M₁ * 1 := by simpa using hdP_bd
      have hP0 : ‖(P lam).eval 0‖ ≤ M₀ * 1 := by simpa using hP_bd
      calc _ ≤ (M₁ * 1) * (Gamma (ν + 1) * 1 / 1) +
            (M₀ * 1) * (t * (‖macdonaldKernel ν (lam₀ * t)‖ + 1)) :=
          add_le_add (mul_le_mul hdP0 hw0_le hw_nonneg (by positivity))
            (mul_le_mul hP0 hdw_le (norm_nonneg _) (by positivity))
        _ = M₁ * (Gamma (ν + 1) * 1 / 1) + M₀ * (t * (‖macdonaldKernel ν (lam₀ * t)‖ + 1)) := by
          ring
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hdw_le ⊢
      have hk1_pow : (((m + 1 : ℕ) : ℝ) + 1) ^ D ≤ (((m + 1 : ℕ) : ℝ) + 1) ^ (D + 1) :=
        pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) (m + 1)]) (Nat.le_succ D)
      calc _ ≤ (M₁ * (((m + 1 : ℕ) : ℝ) + 1) ^ (D + 1)) *
              (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * r ^ (m + 1) / ((m + 1).factorial : ℝ)) +
            (M₀ * (((m + 1 : ℕ) : ℝ) + 1) ^ D) *
              (((1 + ν)⁻¹ * t + r⁻¹) * (((m + 1 : ℕ) : ℝ) + 1) *
                (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * r ^ (m + 1) /
                  ((m + 1).factorial : ℝ))) :=
          add_le_add (mul_le_mul (hdP_bd.trans (mul_le_mul_of_nonneg_left hk1_pow hM₁_nonneg))
            hw_le hw_nonneg (by positivity))
            (mul_le_mul hP_bd hdw_le (norm_nonneg _) (by positivity))
        _ = (M₁ + M₀ * ((1 + ν)⁻¹ * t + r⁻¹)) * ((((m + 1 : ℕ) : ℝ) + 1) ^ (D + 1) *
              (Gamma (((m + 1 : ℕ) : ℝ) + ν + 1) * r ^ (m + 1) / ((m + 1).factorial : ℝ))) := by
          rw [pow_succ (((m + 1 : ℕ) : ℝ) + 1) D]; ring
  have hg0 : Summable (fun k : ℕ ↦ g k lam₀) := by
    have h0 : Summable (fun k : ℕ ↦ (M₀ * ((k : ℝ) + 1) ^ D) *
        (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ))) :=
      ((summable_add_const_pow_mul_gamma_div_factorial_mod hν hr0.le hr1 1 D).mul_left M₀).congr
        fun k ↦ by ring
    refine Summable.of_norm_bounded h0 fun k ↦ ?_
    obtain ⟨_, hdeg_l, _, _, hc0_l, _⟩ := hab ⟨ha, hb⟩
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
    have hw_nonneg : 0 ≤ modifiedMacdonaldWeight ν t lam₀ k :=
      (modifiedMacdonaldWeight_pos hν ht.le hlam0 k).le
    have hw_le : modifiedMacdonaldWeight ν t lam₀ k ≤
        Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ) :=
      (macdonaldWeight_le_gamma_mul hν (mul_nonneg hlam0.le ht.le) hlam0.le k).trans (by
        have hpow : lam₀ ^ k ≤ r ^ k :=
          pow_le_pow_left₀ hlam0.le (by dsimp only [r]; linarith) k
        have hord : 0 < (k : ℝ) + ν + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hgpos : 0 < Gamma ((k : ℝ) + ν + 1) := Gamma_pos_of_pos hord
        gcongr)
    dsimp only [g]; rw [norm_mul, Real.norm_of_nonneg hw_nonneg]
    exact mul_le_mul hP_bd hw_le hw_nonneg (by positivity)
  have hmain := hasDerivAt_tsum_of_isPreconnected hu_sum isOpen_Ioo isPreconnected_Ioo
    hderiv_g hbound ⟨ha, hb⟩ hg0 ⟨ha, hb⟩
  refine hmain.congr_deriv ?_
  refine tsum_congr fun k ↦ ?_
  dsimp only [g']

/-- $\lambda$-differentiability at `0 < lam₀ < 1` of the `m`-th power moment of
`modifiedMacdonaldWeight` for `-1 < ν` and `0 < t`. -/
theorem differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (m : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ ∑' k : ℕ, (k : ℝ) ^ m * modifiedMacdonaldWeight ν t lam k)
      lam₀ := by
  have hd := hasDerivAt_tsum_eval_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1
    (P := fun _ : ℝ ↦ (X : ℝ[X]) ^ m) (D := m)
    (Eventually.of_forall fun _ ↦ natDegree_X_pow_le m)
    (fun j _ ↦ contDiffAt_const)
  simpa only [eval_X_pow] using hd.differentiableAt

/-- $\lambda$-differentiability of each coefficient of `modifiedMacdonaldOrthoPoly ν t lam n` at
`0 < lam₀ < 1` for `0 < t`. -/
theorem differentiableAt_coeff_modifiedMacdonaldOrthoPoly_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n j : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ (modifiedMacdonaldOrthoPoly ν t lam n).coeff j) lam₀ :=
  differentiableAt_coeff_discreteOrthoPoly
    (eventually_isAdmissible_modified_lam hν ht.le hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1) n j

/-- $\lambda$-differentiability of `modifiedLeadCoeff ν t lam n` at `0 < lam₀ < 1` for `0 < t`. -/
theorem differentiableAt_modifiedLeadCoeff_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ modifiedLeadCoeff ν t lam n) lam₀ :=
  differentiableAt_discreteLeadCoeff
    (eventually_isAdmissible_modified_lam hν ht.le hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1) n

/-- $\lambda$-differentiability of `modifiedSubleadCoeff ν t lam n` at `0 < lam₀ < 1` for `0 < t`.
-/
theorem differentiableAt_modifiedSubleadCoeff_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ modifiedSubleadCoeff ν t lam n) lam₀ :=
  differentiableAt_discreteSubleadCoeff
    (eventually_isAdmissible_modified_lam hν ht.le hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1) n

/-- $\lambda$-differentiability of `modifiedRecQ ν t lam n` at `0 < lam₀ < 1` for `0 < t`. -/
theorem differentiableAt_modifiedRecQ_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ modifiedRecQ ν t lam n) lam₀ :=
  differentiableAt_discreteRecA
    (eventually_isAdmissible_modified_lam hν ht.le hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1) n

/-- $\lambda$-differentiability of `modifiedRecH ν t lam n` at `0 < lam₀ < 1` for `0 < t`. -/
theorem differentiableAt_modifiedRecH_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n : ℕ) :
    DifferentiableAt ℝ (fun lam ↦ modifiedRecH ν t lam n) lam₀ :=
  differentiableAt_discreteRecB
    (eventually_isAdmissible_modified_lam hν ht.le hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1) n

/-- $\lambda$-derivative of pointwise evaluation
`lam ↦ (modifiedMacdonaldOrthoPoly ν t lam n).eval x` at `0 < lam₀ < 1` for `0 < t`. -/
theorem hasDerivAt_eval_modifiedMacdonaldOrthoPoly_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun lam ↦ (modifiedMacdonaldOrthoPoly ν t lam n).eval x)
      (∑ j ∈ Finset.range (n + 1),
        deriv (fun lam ↦ (modifiedMacdonaldOrthoPoly ν t lam n).coeff j) lam₀ * x ^ j) lam₀ :=
  hasDerivAt_eval_discreteOrthoPoly
    (eventually_isAdmissible_modified_lam hν ht.le hlam0 hlam1)
    (differentiableAt_tsum_pow_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1) n x

private lemma contDiffAt_sqrt_of_pos_mod {f : ℝ → ℝ} {x₀ : ℝ} (hf : ContDiffAt ℝ 1 f x₀)
    (hpos : 0 < f x₀) : ContDiffAt ℝ 1 (fun x ↦ √(f x)) x₀ := by
  have hd_ev : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x := by
    filter_upwards [hf.eventually (by simp : (1 : WithTop ℕ∞) ≠ ∞)] with x hx
    exact hx.differentiableAt_one
  have hcont_d_ev : ∀ᶠ x in 𝓝 x₀, ContinuousAt (deriv f) x := by
    filter_upwards [(hf.derivWithin (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).eventually
      (by simp : (0 : WithTop ℕ∞) ≠ ∞)] with x hx
    exact hx.continuousAt
  have hnhds : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ f x ∧ 0 < f x ∧ ContinuousAt (deriv f) x := by
    filter_upwards [hd_ev, continuousAt_const.eventually_lt hf.continuousAt hpos,
      hcont_d_ev] with x h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨a, b, hmem, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  have hcont_quot : ContinuousOn (fun x ↦ deriv f x / (2 * √(f x))) (Ioo a b) := fun x hx ↦
    ((hab hx).2.2.div
      (continuousAt_const.mul (continuous_sqrt.continuousAt.comp (hab hx).1.continuousAt))
      (mul_ne_zero two_ne_zero (Real.sqrt_pos.mpr (hab hx).2.1).ne')).continuousWithinAt
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun x ↦ L (deriv f x / (2 * √(f x))),
    ⟨Ioo a b, isOpen_Ioo.mem_nhds hmem, fun x hx ↦
      ((hab hx).1.hasDerivAt.sqrt (hab hx).2.1.ne').hasFDerivAt⟩,
    L.contDiff.contDiffAt.comp x₀
      (contDiffAt_zero.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds hmem, hcont_quot⟩)⟩

private lemma contDiffAt_discreteOrthoPoly_of_moments {w : ℝ → ℕ → ℝ} {s₀ : ℝ}
    (hw : ∀ᶠ s in 𝓝 s₀, IsAdmissibleDiscreteWeight (w s))
    (hmom : ∀ m : ℕ, ContDiffAt ℝ 1 (fun s ↦ ∑' k : ℕ, (k : ℝ) ^ m * w s k) s₀)
    (n j : ℕ) :
    ContDiffAt ℝ 1 (fun s ↦ (discreteOrthoPoly (w s) n).coeff j) s₀ := by
  have hinner : ∀ {P Q : ℝ → ℝ[X]} {d e : ℕ},
      (∀ᶠ s in 𝓝 s₀, (P s).natDegree ≤ d) →
      (∀ᶠ s in 𝓝 s₀, (Q s).natDegree ≤ e) →
      (∀ i ≤ d, ContDiffAt ℝ 1 (fun s ↦ (P s).coeff i) s₀) →
      (∀ k ≤ e, ContDiffAt ℝ 1 (fun s ↦ (Q s).coeff k) s₀) →
      ContDiffAt ℝ 1 (fun s ↦ discreteInner (w s) (P s) (Q s)) s₀ := by
    intro P Q d e hPd hQe hPc hQc
    have hev : (fun s ↦ discreteInner (w s) (P s) (Q s)) =ᶠ[𝓝 s₀]
        fun s ↦ ∑ i ∈ Finset.range (d + 1), ∑ k ∈ Finset.range (e + 1),
          (P s).coeff i * (Q s).coeff k * ∑' m : ℕ, (m : ℝ) ^ (i + k) * w s m := by
      filter_upwards [hw, hPd, hQe] with s hws hPs hQs
      exact discreteInner_eq_sum_moments_of_natDegree_le hws hPs hQs
    refine (ContDiffAt.sum fun i hi ↦ ContDiffAt.sum fun k hk ↦ ?_).congr_of_eventuallyEq hev
    exact ((hPc i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).mul
      (hQc k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))).mul (hmom (i + k))
  have hmonic : ∀ m k : ℕ,
      ContDiffAt ℝ 1 (fun s ↦ (discreteMonicOrthoPoly (w s) m).coeff k) s₀ := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k
      have hw0 := hw.self_of_nhds
      have heq : (fun s ↦ (discreteMonicOrthoPoly (w s) m).coeff k) =
          fun s ↦ (X ^ m : ℝ[X]).coeff k - ∑ r ∈ (Finset.range m).attach,
            (discreteInner (w s) (X ^ m) (discreteMonicOrthoPoly (w s) r.1) /
              discreteInner (w s) (discreteMonicOrthoPoly (w s) r.1)
                (discreteMonicOrthoPoly (w s) r.1)) *
            (discreteMonicOrthoPoly (w s) r.1).coeff k := by
        ext s; rw [discreteMonicOrthoPoly_def, coeff_sub, ← Finset.sum_attach (Finset.range m)]
        simp_rw [← lcoeff_apply, map_sum, lcoeff_apply, coeff_C_mul]
      rw [heq]; refine contDiffAt_const.sub (ContDiffAt.sum fun r _ ↦ ?_)
      have hr : r.1 < m := Finset.mem_range.mp r.2
      have hdeg_r : ∀ᶠ s in 𝓝 s₀, (discreteMonicOrthoPoly (w s) r.1).natDegree ≤ r.1 :=
        Eventually.of_forall fun s ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ r.1)
      have hnum := hinner (d := m) (e := r.1)
        (Eventually.of_forall fun _ ↦ natDegree_X_pow_le m) hdeg_r
        (fun _ _ ↦ contDiffAt_const) (fun i _ ↦ ih r.1 hr i)
      have hden := hinner (d := r.1) (e := r.1) hdeg_r hdeg_r
        (fun i _ ↦ ih r.1 hr i) (fun i _ ↦ ih r.1 hr i)
      exact (hnum.div hden (discreteInner_discreteMonicOrthoPoly_self_pos hw0 r.1).ne').mul
        (ih r.1 hr k)
  have hw0 := hw.self_of_nhds
  have hpos0 := discreteInner_discreteMonicOrthoPoly_self_pos hw0 n
  have hdeg_n : ∀ᶠ s in 𝓝 s₀, (discreteMonicOrthoPoly (w s) n).natDegree ≤ n :=
    Eventually.of_forall fun s ↦ le_of_eq (natDegree_discreteMonicOrthoPoly _ n)
  have hnorm_c1 := hinner (d := n) (e := n) hdeg_n hdeg_n
    (fun i _ ↦ hmonic n i) (fun i _ ↦ hmonic n i)
  have heq : (fun s ↦ (discreteOrthoPoly (w s) n).coeff j) =
      fun s ↦ (1 / √(discreteInner (w s) (discreteMonicOrthoPoly (w s) n)
        (discreteMonicOrthoPoly (w s) n))) * (discreteMonicOrthoPoly (w s) n).coeff j := by
    ext s; rw [discreteOrthoPoly_def, coeff_C_mul]
  rw [heq]
  exact (contDiffAt_const.div (contDiffAt_sqrt_of_pos_mod hnorm_c1 hpos0)
    (Real.sqrt_pos.mpr hpos0).ne').mul (hmonic n j)

private lemma contDiffAt_tsum_pow_mul_modifiedMacdonaldWeight_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (m : ℕ) :
    ContDiffAt ℝ 1 (fun t ↦ ∑' k : ℕ, (k : ℝ) ^ m * modifiedMacdonaldWeight ν t lam k) t₀ := by
  have hker_cont : ContinuousAt (fun t ↦ macdonaldKernel ν (lam * t)) t₀ :=
    ((contDiffOn_macdonaldKernel_Ioi ν).continuousOn.continuousAt
      (isOpen_Ioi.mem_nhds (mul_pos hlam0 ht₀))).comp
      (continuous_const.mul continuous_id).continuousAt
  have hnhds : ∀ᶠ t in 𝓝 t₀,
      t ∈ Ioo (0 : ℝ) (t₀ + 1) ∧
        ‖macdonaldKernel ν (lam * t)‖ ≤ ‖macdonaldKernel ν (lam * t₀)‖ + 1 := by
    filter_upwards [Ioo_mem_nhds ht₀ (lt_add_one t₀),
      norm_le_add_one_of_continuousAt_mod hker_cont] with t h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let g : ℕ → ℝ → ℝ := fun k t ↦ (k : ℝ) ^ m * modifiedMacdonaldWeight ν t lam k
  let g' : ℕ → ℝ → ℝ := fun k t ↦
    (k : ℝ) ^ m * deriv (fun u ↦ modifiedMacdonaldWeight ν u lam k) t
  let u : ℕ → ℝ := fun k ↦
    if k = 0 then (0 : ℝ) ^ m * (lam * (‖macdonaldKernel ν (lam * t₀)‖ + 1))
    else (1 + ν)⁻¹ * lam *
      ((k : ℝ) ^ m * (Gamma ((k : ℝ) + ν + 1) * lam ^ k / (k.factorial : ℝ)))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ ↦ u (j + 1)) = fun j : ℕ ↦
        ((1 + ν)⁻¹ * lam) * (((j + 1 : ℕ) : ℝ) ^ m *
          (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (j + 1) / ((j + 1).factorial : ℝ))) := by
      ext j; simp only [u, Nat.succ_ne_zero, ↓reduceIte]
    rw [heq]
    exact ((summable_nat_add_iff 1).mpr
      (summable_pow_mul_gamma_div_factorial hν hlam0.le hlam1 m)).mul_left _
  have hg : ∀ k : ℕ, ∀ t ∈ Ioo a b, HasDerivAt (g k) (g' k t) t := by
    intro k t ht; dsimp only [g, g']
    rw [deriv_modifiedMacdonaldWeight_time ν lam (hab ht).1.1 hlam0 k]
    exact (hasDerivAt_modifiedMacdonaldWeight_time ν lam (hab ht).1.1 hlam0 k).const_mul _
  have hg' : ∀ k : ℕ, ∀ t ∈ Ioo a b, ‖g' k t‖ ≤ u k := by
    intro k t ht
    obtain ⟨ht_oo, hker_t⟩ := hab ht
    have hdw := norm_deriv_modifiedMacdonaldWeight_time_le hν ht_oo.1 hlam0 hker_t k
    dsimp only [g', u]; rw [norm_mul]
    cases k with
    | zero =>
      simp only [↓reduceIte] at hdw ⊢
      rw [Nat.cast_zero, Real.norm_of_nonneg (pow_nonneg le_rfl m)]
      exact mul_le_mul_of_nonneg_left hdw (pow_nonneg le_rfl m)
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hdw ⊢
      rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) m)]
      calc ((j + 1 : ℕ) : ℝ) ^ m * ‖deriv (fun u ↦ modifiedMacdonaldWeight ν u lam (j + 1)) t‖
          ≤ ((j + 1 : ℕ) : ℝ) ^ m *
              ((1 + ν)⁻¹ * lam * (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (j + 1) /
                ((j + 1).factorial : ℝ))) :=
            mul_le_mul_of_nonneg_left hdw (pow_nonneg (Nat.cast_nonneg _) m)
        _ = (1 + ν)⁻¹ * lam * (((j + 1 : ℕ) : ℝ) ^ m *
              (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * lam ^ (j + 1) /
                ((j + 1).factorial : ℝ))) := by ring
  have hd_on : ∀ t ∈ Ioo a b, HasDerivAt (fun s ↦ ∑' k : ℕ, g k s) (∑' k : ℕ, g' k t) t :=
    fun t ht ↦ hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' ht
      (summable_pow_mul_macdonaldWeight hν (mul_nonneg hlam0.le (hab ht).1.1.le)
        hlam0.le hlam1 m) ht
  have hcont_g' : ContinuousOn (fun t ↦ ∑' k : ℕ, g' k t) (Ioo a b) := by
    refine continuousOn_tsum (fun k ↦ ?_) hu hg'
    intro t ht
    have ht_pos : 0 < t := (hab ht).1.1
    have hker_c : ContinuousAt (fun s ↦ macdonaldKernel ((k : ℝ) + ν) (lam * s)) t :=
      ContinuousAt.comp (x := t)
        ((contDiffOn_macdonaldKernel_Ioi ((k : ℝ) + ν)).continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds (mul_pos hlam0 ht_pos)))
        (continuousAt_const.mul continuousAt_id)
    have hev_g' : g' k =ᶠ[𝓝 t] fun s ↦ (k : ℝ) ^ m *
        (-lam * (macdonaldKernel ((k : ℝ) + ν) (lam * s) * lam ^ k / (k.factorial : ℝ))) := by
      filter_upwards [eventually_gt_nhds ht_pos] with s hs
      dsimp only [g']; rw [deriv_modifiedMacdonaldWeight_time ν lam hs hlam0 k]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hev_g'.symm)
    exact continuousAt_const.mul
      (continuousAt_const.mul ((hker_c.mul continuousAt_const).div_const _))
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun t ↦ L (∑' k : ℕ, g' k t),
    ⟨Ioo a b, isOpen_Ioo.mem_nhds ⟨ha, hb⟩, fun t ht ↦ (hd_on t ht).hasFDerivAt⟩,
    L.contDiff.contDiffAt.comp t₀
      (contDiffAt_zero.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ⟨ha, hb⟩, hcont_g'⟩)⟩

private lemma contDiffAt_tsum_pow_mul_modifiedMacdonaldWeight_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (m : ℕ) :
    ContDiffAt ℝ 1 (fun lam ↦ ∑' k : ℕ, (k : ℝ) ^ m * modifiedMacdonaldWeight ν t lam k) lam₀ := by
  have hker_cont : ContinuousAt (fun lam ↦ macdonaldKernel ν (lam * t)) lam₀ := by
    have h1 : ContinuousAt (macdonaldKernel ν) (lam₀ * t) :=
      (contDiffOn_macdonaldKernel_Ioi ν).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (mul_pos hlam0 ht))
    have h2 : ContinuousAt (fun lam ↦ lam * t) lam₀ := continuousAt_id.mul continuousAt_const
    exact ContinuousAt.comp (f := fun lam ↦ lam * t) h1 h2
  let r : ℝ := (1 + lam₀) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith
  have hr1 : r < 1 := by dsimp only [r]; linarith
  have hnhds : ∀ᶠ lam in 𝓝 lam₀,
      lam ∈ Ioo (lam₀ / 2) r ∧
        ‖macdonaldKernel ν (lam * t)‖ ≤ ‖macdonaldKernel ν (lam₀ * t)‖ + 1 := by
    filter_upwards [eventually_gt_nhds (by linarith : lam₀ / 2 < lam₀),
      eventually_lt_nhds (by dsimp only [r]; linarith : lam₀ < r),
      norm_le_add_one_of_continuousAt_mod hker_cont] with lam h1 h2 h3
    exact ⟨⟨h1, h2⟩, h3⟩
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  let g : ℕ → ℝ → ℝ := fun k lam ↦ (k : ℝ) ^ m * modifiedMacdonaldWeight ν t lam k
  let g' : ℕ → ℝ → ℝ := fun k lam ↦
    (k : ℝ) ^ m * deriv (fun s ↦ modifiedMacdonaldWeight ν t s k) lam
  let u : ℕ → ℝ := fun k ↦
    if k = 0 then (0 : ℝ) ^ m * (t * (‖macdonaldKernel ν (lam₀ * t)‖ + 1))
    else ((1 + ν)⁻¹ * t + r⁻¹) *
      (((k : ℝ) + 1) ^ (m + 1) * (Gamma ((k : ℝ) + ν + 1) * r ^ k / (k.factorial : ℝ)))
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    have heq : (fun j : ℕ ↦ u (j + 1)) = fun j : ℕ ↦
        ((1 + ν)⁻¹ * t + r⁻¹) * ((((j + 1 : ℕ) : ℝ) + 1) ^ (m + 1) *
          (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) / ((j + 1).factorial : ℝ))) := by
      ext j; simp [u]
    rw [heq]
    exact ((summable_nat_add_iff 1).mpr
      (summable_add_const_pow_mul_gamma_div_factorial_mod hν hr0.le hr1 1 (m + 1))).mul_left _
  have hg : ∀ k : ℕ, ∀ lam ∈ Ioo a b, HasDerivAt (g k) (g' k lam) lam := by
    intro k lam hlam; dsimp only [g, g']
    have hlam_pos : 0 < lam := lt_trans (by linarith) (hab hlam).1.1
    rw [deriv_modifiedMacdonaldWeight_lam ν ht hlam_pos k]
    exact (hasDerivAt_modifiedMacdonaldWeight_lam ν ht hlam_pos k).const_mul _
  have hg' : ∀ k : ℕ, ∀ lam ∈ Ioo a b, ‖g' k lam‖ ≤ u k := by
    intro k lam hlam
    obtain ⟨hlam_oo, hker_l⟩ := hab hlam
    have hlam_pos : 0 < lam := lt_trans (by linarith) hlam_oo.1
    have hdw := norm_deriv_modifiedMacdonaldWeight_lam_le hν ht hlam_pos hlam_oo.2.le hr0 hker_l k
    dsimp only [g', u]; rw [norm_mul]
    cases k with
    | zero =>
      simp only [↓reduceIte] at hdw ⊢
      rw [Nat.cast_zero, Real.norm_of_nonneg (pow_nonneg le_rfl m)]
      exact mul_le_mul_of_nonneg_left hdw (pow_nonneg le_rfl m)
    | succ j =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hdw ⊢
      rw [Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) m)]
      have hpow_le : ((j + 1 : ℕ) : ℝ) ^ m ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ m :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) m
      calc ((j + 1 : ℕ) : ℝ) ^ m *
            ‖deriv (fun s ↦ modifiedMacdonaldWeight ν t s (j + 1)) lam‖
          ≤ (((j + 1 : ℕ) : ℝ) + 1) ^ m *
              (((1 + ν)⁻¹ * t + r⁻¹) * (((j + 1 : ℕ) : ℝ) + 1) *
                (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) /
                  ((j + 1).factorial : ℝ))) :=
            mul_le_mul hpow_le hdw (norm_nonneg _) (by positivity)
        _ = ((1 + ν)⁻¹ * t + r⁻¹) * ((((j + 1 : ℕ) : ℝ) + 1) ^ (m + 1) *
              (Gamma (((j + 1 : ℕ) : ℝ) + ν + 1) * r ^ (j + 1) /
                ((j + 1).factorial : ℝ))) := by
            rw [pow_succ' (((j + 1 : ℕ) : ℝ) + 1) m]; ring
  have hd_on : ∀ lam ∈ Ioo a b, HasDerivAt (fun s ↦ ∑' k : ℕ, g k s) (∑' k : ℕ, g' k lam) lam :=
    fun lam hlam ↦ hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hg hg' hlam
      (summable_pow_mul_macdonaldWeight hν
        (mul_nonneg (lt_trans (by linarith) (hab hlam).1.1).le ht.le)
        (lt_trans (by linarith) (hab hlam).1.1).le
        (lt_trans (hab hlam).1.2 hr1) m) hlam
  have hcont_g' : ContinuousOn (fun lam ↦ ∑' k : ℕ, g' k lam) (Ioo a b) := by
    refine continuousOn_tsum (fun k ↦ ?_) hu hg'
    intro lam hlam
    have hlam_pos : 0 < lam := lt_trans (by linarith) (hab hlam).1.1
    have hker_c1 : ContinuousAt (fun s ↦ macdonaldKernel ((k : ℝ) + ν) (s * t)) lam := by
      have h1 : ContinuousAt (macdonaldKernel ((k : ℝ) + ν)) (lam * t) :=
        (contDiffOn_macdonaldKernel_Ioi ((k : ℝ) + ν)).continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds (mul_pos hlam_pos ht))
      have h2 : ContinuousAt (fun s ↦ s * t) lam := continuousAt_id.mul continuousAt_const
      exact ContinuousAt.comp (f := fun s ↦ s * t) h1 h2
    have hker_c2 : ContinuousAt (fun s ↦ macdonaldKernel ((k : ℝ) + ν + 1) (s * t)) lam := by
      have h1 : ContinuousAt (macdonaldKernel ((k : ℝ) + ν + 1)) (lam * t) :=
        (contDiffOn_macdonaldKernel_Ioi ((k : ℝ) + ν + 1)).continuousOn.continuousAt
          (isOpen_Ioi.mem_nhds (mul_pos hlam_pos ht))
      have h2 : ContinuousAt (fun s ↦ s * t) lam := continuousAt_id.mul continuousAt_const
      exact ContinuousAt.comp (f := fun s ↦ s * t) h1 h2
    have hev_g' : g' k =ᶠ[𝓝 lam] fun s ↦ (k : ℝ) ^ m *
        ((-t * macdonaldKernel ((k : ℝ) + ν) (s * t) * s ^ k +
          macdonaldKernel ((k : ℝ) + ν + 1) (s * t) * ((k : ℝ) * s ^ (k - 1))) /
          (k.factorial : ℝ)) := by
      filter_upwards [eventually_gt_nhds hlam_pos] with s hs
      dsimp only [g']; rw [deriv_modifiedMacdonaldWeight_lam ν ht hs k]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ hev_g'.symm)
    exact continuousAt_const.mul
      (((continuousAt_const.mul hker_c1).mul (continuous_pow k).continuousAt).add
        (hker_c2.mul (continuousAt_const.mul (continuous_pow (k - 1)).continuousAt)) |>.div_const _)
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1
  exact contDiffAt_succ_iff_hasFDerivAt.mpr ⟨fun lam ↦ L (∑' k : ℕ, g' k lam),
    ⟨Ioo a b, isOpen_Ioo.mem_nhds ⟨ha, hb⟩, fun lam hlam ↦ (hd_on lam hlam).hasFDerivAt⟩,
    L.contDiff.contDiffAt.comp lam₀
      (contDiffAt_zero.mpr ⟨Ioo a b, isOpen_Ioo.mem_nhds ⟨ha, hb⟩, hcont_g'⟩)⟩

/-- $C^1$ regularity in $t$ at `0 < t₀` of each coefficient of
`modifiedMacdonaldOrthoPoly ν t lam n`. -/
theorem contDiffAt_coeff_modifiedMacdonaldOrthoPoly_time {ν t₀ lam : ℝ} (hν : -1 < ν)
    (ht₀ : 0 < t₀) (hlam0 : 0 < lam) (hlam1 : lam < 1) (n j : ℕ) :
    ContDiffAt ℝ 1 (fun t ↦ (modifiedMacdonaldOrthoPoly ν t lam n).coeff j) t₀ :=
  contDiffAt_discreteOrthoPoly_of_moments
    (eventually_isAdmissible_modified_time hν ht₀ hlam0 hlam1)
    (contDiffAt_tsum_pow_mul_modifiedMacdonaldWeight_time hν ht₀ hlam0 hlam1) n j

/-- $C^1$ regularity in $\lambda$ at `0 < lam₀ < 1` of each coefficient of
`modifiedMacdonaldOrthoPoly ν t lam n` for `0 < t`. -/
theorem contDiffAt_coeff_modifiedMacdonaldOrthoPoly_lam {ν t lam₀ : ℝ} (hν : -1 < ν)
    (ht : 0 < t) (hlam0 : 0 < lam₀) (hlam1 : lam₀ < 1) (n j : ℕ) :
    ContDiffAt ℝ 1 (fun lam ↦ (modifiedMacdonaldOrthoPoly ν t lam n).coeff j) lam₀ :=
  contDiffAt_discreteOrthoPoly_of_moments
    (eventually_isAdmissible_modified_lam hν ht.le hlam0 hlam1)
    (contDiffAt_tsum_pow_mul_modifiedMacdonaldWeight_lam hν ht hlam0 hlam1) n j

end Papers.arxiv_2107_00943

end
