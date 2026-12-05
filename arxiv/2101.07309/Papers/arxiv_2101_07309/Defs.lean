module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernhard Heim, Markus Neuhauser,
   "Asymptotic expansion of Fourier coefficients of reciprocals of Eisenstein series",
   arXiv:2101.07309, https://arxiv.org/abs/2101.07309, DOI:
   https://doi.org/10.1007/s11139-022-00563-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.EisensteinZeros.MinimalZero
public import Mathlib.Data.List.SignVariations
public import Mathlib.NumberTheory.ModularForms.Derivative
public import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Series

import PaperLib.Analysis.Complex.PolarAsymptotics.Basic
import PaperLib.NumberTheory.ModularForms.EisensteinZeros.FundamentalDomain
import PaperLib.NumberTheory.ModularForms.EisensteinZeros.RankinSwinnertonDyer
import PaperLib.NumberTheory.ModularForms.EisensteinZeros.SpecialValues
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.NumberTheory.ModularForms.RamanujanFormula
import TauCeti.NumberTheory.ModularForms.LevelOne.QExpansion

/-!
# Eisenstein Reciprocal Power Series and Ramanujan Differential Identities

Foundational definitions, recurrence relations, cusp-function bridges, and Ramanujan
$\Theta$-operator identities for the Fourier coefficients of reciprocals of level-one
Eisenstein series studied in Bernhard Heim and Markus Neuhauser,
*Asymptotic expansion of Fourier coefficients of reciprocals of Eisenstein series*
(`arXiv:2101.07309`).

For even weight $k \ge 2$, the normalized level-one Eisenstein $q$-series
$$
  \mathrm{E}_k(q) = 1 - \frac{2k}{B_k} \sum_{n=1}^{\infty} \sigma_{k-1}(n)\, q^n
$$
has constant term $1$, so its formal reciprocal $\mathrm{E}_k(q)^{-1} = \sum_{n=0}^{\infty}
\beta_k(n)\, q^n$ and $m$-th power $\mathrm{E}_4(q)^{-m} = \sum_{n=0}^{\infty}
\beta_{4,m}(n)\, q^n$ are well-defined in `ℂ⟦X⟧` with real coefficients satisfying a convolution
recurrence. On the open unit $q$-disc `Metric.ball 0 1`, the analytic Ramanujan operator
$\Theta = q \frac{d}{dq}$ corresponds under `cuspFunction 1` and `qExpansion 1` to the normalized
upper-half-plane derivative $D = \frac{1}{2\pi i}\frac{d}{dz}$, yielding Ramanujan's identities for
$\Theta(\mathrm{E}_4)$ and $\Theta(\mathrm{E}_6)$ together with explicit evaluations at
$q_i = e^{-2\pi}$ and $q_\rho = -e^{-\pi\sqrt{3}}$.

## Main declarations

(All declarations live inside `namespace Papers.arxiv_2101_07309`.)

* **Eisenstein $q$-series**:
  `eisensteinQSeries`, `eisensteinQSeries_def`, `eisensteinQSeries_two`,
  `eisensteinQSeries_of_three_le`, `qExpansion_E2_coeff`, `qExpansion_E2`,
  `eisensteinQSeries_coeff`, `eisensteinQSeries_constantCoeff`, `eisensteinRealQSeries`,
  `eisensteinRealQSeries_def`, `coeff_eisensteinRealQSeries`, `eisensteinRealQSeries_constantCoeff`,
  `map_eisensteinRealQSeries`.
* **Reciprocal series and Fourier coefficients**:
  `eisensteinRecipSeries`, `eisensteinRecipSeries_def`, `eisensteinRecipCoeff`,
  `eisensteinRecipCoeff_def`, `eisensteinRecipReal`, `eisensteinRecipReal_def`, `beta4PowerCoeff`,
  `beta4PowerCoeff_def`, `eisensteinRecipCoeff_zero`, `eisensteinRecipReal_zero`,
  `beta4PowerCoeff_zero`, `map_inv_eisensteinRealQSeries`, `eisensteinRecipCoeff_eq_ofReal`,
  `eisensteinRecipCoeff_rec`, `eisensteinRecipReal_rec`, `eisensteinRecipCoeff_four_one`,
  `eisensteinRecipCoeff_six_one`, `eisensteinRecipReal_four_one`, `eisensteinRecipReal_six_one`.
* **Cusp-function and Taylor bridges**:
  `analyticOnNhd_cuspFunction_E`, `analyticOnNhd_cuspFunction_E2`, `cuspFunction_E_zero`,
  `eisensteinQSeries_eq_taylorMk`, `cuspFunction_E_conj`, `cuspFunction_E_eight`,
  `cuspFunction_E_ten`, `cuspFunction_E_fourteen`, `cuspFunction_E₄_at_qI`,
  `cuspFunction_E₄_at_qI_gamma`, `cuspFunction_E₆_at_qI`, `cuspFunction_E₄_at_qRho`,
  `exists_ball_zero_cuspFunction_E_subset_sphere`, `eisensteinRecipSeries_pow_eq_taylorMk`.
* **Ramanujan $\Theta$-operator and special-point evaluations**:
  `thetaPowerSeries`, `thetaPowerSeries_def`, `coeff_thetaPowerSeries`, `thetaComplex`,
  `thetaComplex_def`, `thetaComplex_apply`, `thetaComplex_mul`, `thetaComplex_cuspFunction_qParam`,
  `thetaComplex_cuspFunction_eq`, `qExpansion_normalizedDerivOfComplex`, `thetaPowerSeries_E₄`,
  `thetaPowerSeries_E₆`, `thetaComplex_cuspFunction_E₄`, `thetaComplex_cuspFunction_E₆`,
  `deriv_cuspFunction_E_conj`, `thetaComplex_cuspFunction_E_conj`, `thetaComplex_E₆_at_qI`,
  `thetaComplex_E₆_at_qI_gamma`, `thetaComplex_E₁₀_at_qI`, `thetaComplex_E₁₄_at_qI`,
  `thetaComplex_E₄_at_qRho`, `cuspFunction_E₆_qRho_ne_zero`,
  `thetaComplex_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff`,
  `thetaComplex_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero`.
* **Sign-change and nonzero coefficient counts**:
  `signChangeCount`, `signChangeCount_def`, `signChangeCount_zero`, `nonzeroCoeffCount`,
  `nonzeroCoeffCount_def`, `nonzeroCoeffCount_zero`.

## Source correspondence

* Section 1 (Introduction, equations (1), (5)): `eisensteinQSeries`,
  `eisensteinQSeries_coeff`, `eisensteinRecipSeries`, `eisensteinRecipCoeff`, `eisensteinRecipReal`.
* Section 2:
  * Formal and analytic $\Theta$-operators and $\mathrm{E}_2$ $q$-series (equations (6)–(7)):
    `qExpansion_E2`, `thetaPowerSeries`, `thetaComplex`, `thetaPowerSeries_E₄`,
    `thetaPowerSeries_E₆`, `thetaComplex_cuspFunction_E₄`, `thetaComplex_cuspFunction_E₆`.
  * Special value $\Theta(\mathrm{E}_6)(q_i) = -\frac{1}{2}\mathrm{E}_4(q_i)^2$ (equation (10))
    and $\Theta(\mathrm{E}_{10})(q_i)$, $\Theta(\mathrm{E}_{14})(q_i)$ (Section 3.1):
    `thetaComplex_E₆_at_qI`, `thetaComplex_E₆_at_qI_gamma`, `thetaComplex_E₁₀_at_qI`,
    `thetaComplex_E₁₄_at_qI`.
  * Reciprocal-power coefficients $\beta_{4,m}(n)$ (`\label{prop1}`, equation (13)) and low-weight
    identities: `beta4PowerCoeff`, `cuspFunction_E_eight`,
    `cuspFunction_E_ten`, `cuspFunction_E_fourteen`.
  * Evaluation $\Theta(\mathrm{E}_4)(q_\rho) = -\mathrm{E}_6(q_\rho)/3$ (`\label{th3}`,
    equation (15)): `thetaComplex_E₄_at_qRho`, `cuspFunction_E₆_qRho_ne_zero`.
  * Sign-change count $A_k(n)$ and nonzero count $B_k(n)$:
    `signChangeCount`, `nonzeroCoeffCount`.
* Section 3.2 (convolution recurrence in the proof of `\label{th2}`):
  `eisensteinRecipCoeff_rec`, `eisensteinRecipReal_rec`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex EisensteinSeries Filter Metric ModularForm ModularGroup Set Topology UpperHalfPlane
open scoped ArithmeticFunction.sigma ComplexConjugate Manifold MatrixGroups PowerSeries Real

namespace Papers.arxiv_2101_07309

/-! ### 1. Eisenstein $q$-Series ($k \ge 2$) -/

private lemma bernoulli_two : bernoulli 2 = 1 / 6 := by decide +kernel

private lemma bernoulli_four : bernoulli 4 = -1 / 30 := by decide +kernel

private lemma bernoulli_six : bernoulli 6 = 1 / 42 := by decide +kernel

/-- The cusp function of the weight-$2$ Eisenstein series `EisensteinSeries.E2` is holomorphic on
the open unit $q$-disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_E2 :
    AnalyticOnNhd ℂ (cuspFunction 1 EisensteinSeries.E2) (Metric.ball 0 1) :=
  (UpperHalfPlane.differentiableOn_cuspFunction_ball one_pos EisensteinSeries.E2_periodic
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2).analyticOnNhd Metric.isOpen_ball

private lemma analyticAt_cuspFunction_E2_zero :
    AnalyticAt ℂ (cuspFunction 1 EisensteinSeries.E2) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero one_pos EisensteinSeries.E2_periodic
    E2_mdifferentiable EisensteinSeries.isBoundedAtImInfty_E2

/-- Coefficient formula for the $q$-expansion of `EisensteinSeries.E2`: constant term $1$ and
$m$-th coefficient $-24\,\sigma_1(m)$ for $m \ge 1$. -/
theorem qExpansion_E2_coeff (m : ℕ) :
    (qExpansion 1 EisensteinSeries.E2).coeff m =
      if m = 0 then 1 else -24 * (ArithmeticFunction.sigma 1 m : ℂ) := by
  symm
  refine TauCeti.UpperHalfPlane.qExpansion_coeff_unique
    (c := fun n ↦ if n = 0 then (1 : ℂ) else -24 * (ArithmeticFunction.sigma 1 n : ℂ))
    one_pos analyticAt_cuspFunction_E2_zero (fun τ ↦ ?_) m
  simpa only [Function.Periodic.qParam, Complex.ofReal_one, div_one] using
    EisensteinSeries.hasSum_qExpansion_E2 τ

/-- Formal power-series identity $\mathrm{E}_2(q) = 1 - 24 \sum_{m \ge 1} \sigma_1(m)\,q^m$. -/
theorem qExpansion_E2 :
    qExpansion 1 EisensteinSeries.E2 = 1 - 24 * TauCeti.divisorSumSeries (R := ℂ) 1 := by
  ext m
  rw [qExpansion_E2_coeff, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_ofNat_mul,
    TauCeti.coeff_divisorSumSeries]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp [hm]

/-- Formal $q$-series in `ℂ⟦X⟧` of the normalized level-one Eisenstein series of weight $k$:
`qExpansion 1 EisensteinSeries.E2` for $k = 2$, `qExpansion 1 (E hk)` for $k \ge 3$, and $0$ for
$k < 2$. -/
def eisensteinQSeries (k : ℕ) : ℂ⟦X⟧ :=
  if k = 2 then qExpansion 1 EisensteinSeries.E2
  else if hk : 3 ≤ k then qExpansion 1 (E hk)
  else 0

/-- Definitional unfolding of `eisensteinQSeries`. -/
theorem eisensteinQSeries_def (k : ℕ) :
    eisensteinQSeries k =
      if k = 2 then qExpansion 1 EisensteinSeries.E2
      else if hk : 3 ≤ k then qExpansion 1 (E hk)
      else 0 := by
  rw [eisensteinQSeries]

/-- At weight $k = 2$, `eisensteinQSeries 2` is `qExpansion 1 EisensteinSeries.E2`. -/
@[simp]
theorem eisensteinQSeries_two : eisensteinQSeries 2 = qExpansion 1 EisensteinSeries.E2 := by
  rw [eisensteinQSeries_def, ite_eq_left rfl]

/-- For every weight $k \ge 3$, `eisensteinQSeries k` is `qExpansion 1 (E hk)`. -/
@[simp]
theorem eisensteinQSeries_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    eisensteinQSeries k = qExpansion 1 (E hk) := by
  rw [eisensteinQSeries_def, ite_eq_right (by omega), dite_eq_left hk]

/-- Unified $q$-expansion coefficient formula for all even weights $k \ge 2$:
constant term $1$ and $m$-th coefficient $-\frac{2k}{B_k} \sigma_{k-1}(m)$ for $m \ge 1$. -/
theorem eisensteinQSeries_coeff {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) (m : ℕ) :
    (eisensteinQSeries k).coeff m =
      if m = 0 then 1
      else -(2 * k / bernoulli k : ℂ) * (ArithmeticFunction.sigma (k - 1) m) := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · rw [eisensteinQSeries_two, qExpansion_E2_coeff, bernoulli_two]
    rcases eq_or_ne m 0 with rfl | hm
    · simp
    · simp only [hm, ↓reduceIte]
      norm_num
  · rw [eisensteinQSeries_of_three_le hk3]
    exact EisensteinSeries.E_qExpansion_coeff hk3 hk2 m

/-- Constant coefficient of `eisensteinQSeries k` is $1$ for every even weight $k \ge 2$. -/
@[simp]
theorem eisensteinQSeries_constantCoeff {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) :
    PowerSeries.constantCoeff (eisensteinQSeries k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, eisensteinQSeries_coeff hk hk2 0,
    ite_eq_left rfl]

/-- Real formal power series in `ℝ⟦X⟧` extracted from the real parts of the coefficients of
`eisensteinQSeries`. -/
def eisensteinRealQSeries (k : ℕ) : ℝ⟦X⟧ :=
  PowerSeries.mk fun m ↦ ((eisensteinQSeries k).coeff m).re

/-- Definitional unfolding of `eisensteinRealQSeries`. -/
theorem eisensteinRealQSeries_def (k : ℕ) :
    eisensteinRealQSeries k = PowerSeries.mk fun m ↦ ((eisensteinQSeries k).coeff m).re := by
  rw [eisensteinRealQSeries]

/-- Coefficient evaluation for `eisensteinRealQSeries`. -/
@[simp]
theorem coeff_eisensteinRealQSeries (k m : ℕ) :
    (eisensteinRealQSeries k).coeff m = ((eisensteinQSeries k).coeff m).re := by
  rw [eisensteinRealQSeries_def, PowerSeries.coeff_mk]

/-- Constant coefficient of `eisensteinRealQSeries k` is $1$ for every even weight $k \ge 2$. -/
@[simp]
theorem eisensteinRealQSeries_constantCoeff {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) :
    PowerSeries.constantCoeff (eisensteinRealQSeries k) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_eisensteinRealQSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, eisensteinQSeries_constantCoeff hk hk2,
    Complex.one_re]

/-- For every even weight $k \ge 2$, `eisensteinQSeries k` has real coefficients, so mapping
`eisensteinRealQSeries k` along `Complex.ofRealHom` recovers `eisensteinQSeries k`. -/
theorem map_eisensteinRealQSeries {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) :
    (eisensteinRealQSeries k).map Complex.ofRealHom = eisensteinQSeries k := by
  ext m
  rw [PowerSeries.coeff_map, coeff_eisensteinRealQSeries, Complex.ofRealHom_eq_coe,
    eisensteinQSeries_coeff hk hk2 m]
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · simp only [hm, ↓reduceIte]
    have hcast :
        -(2 * (k : ℂ) / (bernoulli k : ℂ)) * (ArithmeticFunction.sigma (k - 1) m : ℂ) =
          ((-(2 * (k : ℝ) / (bernoulli k : ℝ)) *
            (ArithmeticFunction.sigma (k - 1) m : ℝ) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]

/-! ### 2. Reciprocal Power Series and Fourier Coefficients -/

/-- Formal reciprocal power series $\mathrm{E}_k(q)^{-1} \in \mathbb{C}\llbracket X \rrbracket$. -/
def eisensteinRecipSeries (k : ℕ) : ℂ⟦X⟧ :=
  (eisensteinQSeries k)⁻¹

/-- Definitional unfolding of `eisensteinRecipSeries`. -/
theorem eisensteinRecipSeries_def (k : ℕ) :
    eisensteinRecipSeries k = (eisensteinQSeries k)⁻¹ := by
  rw [eisensteinRecipSeries]

/-- Complex $n$-th Fourier coefficient $\beta_k(n)$ of the reciprocal Eisenstein series
$\mathrm{E}_k(q)^{-1} = \sum_{n \ge 0} \beta_k(n)\,q^n$. -/
def eisensteinRecipCoeff (k n : ℕ) : ℂ :=
  (eisensteinRecipSeries k).coeff n

/-- Definitional unfolding of `eisensteinRecipCoeff`. -/
theorem eisensteinRecipCoeff_def (k n : ℕ) :
    eisensteinRecipCoeff k n = (eisensteinRecipSeries k).coeff n := by
  rw [eisensteinRecipCoeff]

/-- Real $n$-th Fourier coefficient $\beta_k(n) \in \mathbb{R}$ of the reciprocal Eisenstein series
$\mathrm{E}_k(q)^{-1}$. -/
def eisensteinRecipReal (k n : ℕ) : ℝ :=
  (eisensteinRecipCoeff k n).re

/-- Definitional unfolding of `eisensteinRecipReal`. -/
theorem eisensteinRecipReal_def (k n : ℕ) :
    eisensteinRecipReal k n = (eisensteinRecipCoeff k n).re := by
  rw [eisensteinRecipReal]

/-- The $n$-th Fourier coefficient $\beta_{4,m}(n)$ of the $m$-th reciprocal power
$\mathrm{E}_4(q)^{-m} = \sum_{n \ge 0} \beta_{4,m}(n)\,q^n$. -/
def beta4PowerCoeff (m n : ℕ) : ℂ :=
  (eisensteinRecipSeries 4 ^ m).coeff n

/-- Definitional unfolding of `beta4PowerCoeff`. -/
theorem beta4PowerCoeff_def (m n : ℕ) :
    beta4PowerCoeff m n = (eisensteinRecipSeries 4 ^ m).coeff n := by
  rw [beta4PowerCoeff]

/-- Initial complex reciprocal coefficient $\beta_k(0) = 1$ for even $k \ge 2$. -/
@[simp]
theorem eisensteinRecipCoeff_zero {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) :
    eisensteinRecipCoeff k 0 = 1 := by
  rw [eisensteinRecipCoeff_def, eisensteinRecipSeries_def,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
    eisensteinQSeries_constantCoeff hk hk2, inv_one]

/-- Initial real reciprocal coefficient $\beta_k(0) = 1$ for even $k \ge 2$. -/
@[simp]
theorem eisensteinRecipReal_zero {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) :
    eisensteinRecipReal k 0 = 1 := by
  rw [eisensteinRecipReal_def, eisensteinRecipCoeff_zero hk hk2, Complex.one_re]

/-- Initial reciprocal-power coefficient $\beta_{4,m}(0) = 1$ for every $m \in \mathbb{N}$. -/
@[simp]
theorem beta4PowerCoeff_zero (m : ℕ) : beta4PowerCoeff m 0 = 1 := by
  rw [beta4PowerCoeff_def, eisensteinRecipSeries_def,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, PowerSeries.constantCoeff_inv,
    eisensteinQSeries_constantCoeff (by norm_num) (by decide), inv_one, one_pow]

/-- Mapping `(eisensteinRealQSeries k)⁻¹` along `Complex.ofRealHom` yields
`eisensteinRecipSeries k` for every even $k \ge 2$. -/
theorem map_inv_eisensteinRealQSeries {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) :
    ((eisensteinRealQSeries k)⁻¹).map Complex.ofRealHom = eisensteinRecipSeries k := by
  have hc_real : PowerSeries.constantCoeff (eisensteinRealQSeries k) ≠ 0 := by
    rw [eisensteinRealQSeries_constantCoeff hk hk2]
    exact one_ne_zero
  have hc_cplx : PowerSeries.constantCoeff (eisensteinQSeries k) ≠ 0 := by
    rw [eisensteinQSeries_constantCoeff hk hk2]
    exact one_ne_zero
  rw [eisensteinRecipSeries_def, PowerSeries.eq_inv_iff_mul_eq_one hc_cplx,
    ← map_eisensteinRealQSeries hk hk2, ← map_mul,
    PowerSeries.inv_mul_cancel _ hc_real, map_one]

/-- For every even weight $k \ge 2$, the reciprocal Fourier coefficients $\beta_k(n)$ are real:
`(eisensteinRecipReal k n : ℂ) = eisensteinRecipCoeff k n`. -/
theorem eisensteinRecipCoeff_eq_ofReal {k : ℕ} (hk : 2 ≤ k) (hk2 : Even k) (n : ℕ) :
    (eisensteinRecipReal k n : ℂ) = eisensteinRecipCoeff k n := by
  have hcoeff : (((eisensteinRealQSeries k)⁻¹).coeff n : ℂ) = eisensteinRecipCoeff k n := by
    simpa only [PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, eisensteinRecipCoeff_def] using
      congrArg (PowerSeries.coeff n) (map_inv_eisensteinRealQSeries hk hk2)
  rw [eisensteinRecipReal_def, ← hcoeff, Complex.ofReal_re]

/-- Convolution recurrence for the complex reciprocal Eisenstein coefficients $\beta_k(n)$
($k \ge 2$ even, $n \ge 1$):
$\beta_k(n) = \sum_{j=1}^n \frac{2k}{B_k} \sigma_{k-1}(j)\,\beta_k(n - j)$. -/
theorem eisensteinRecipCoeff_rec {k n : ℕ} (hk : 2 ≤ k) (hk2 : Even k) (hn : 1 ≤ n) :
    eisensteinRecipCoeff k n =
      ∑ j ∈ Finset.Icc 1 n,
        (2 * (k : ℂ) / (bernoulli k : ℂ)) * (ArithmeticFunction.sigma (k - 1) j : ℂ) *
          eisensteinRecipCoeff k (n - j) := by
  have hmul : eisensteinQSeries k * eisensteinRecipSeries k = 1 := by
    rw [eisensteinRecipSeries_def]
    exact PowerSeries.mul_inv_cancel _ (by
      rw [eisensteinQSeries_constantCoeff hk hk2]
      exact one_ne_zero)
  have hcn := congrArg (PowerSeries.coeff n) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_one, ite_eq_right (by omega : n ≠ 0)] at hcn
  have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), eisensteinQSeries_coeff hk hk2 0, ite_eq_left rfl,
    one_mul, Nat.sub_zero, ← eisensteinRecipCoeff_def] at hcn
  have hsum_eq :
      ∑ j ∈ Finset.Icc 1 n, (eisensteinQSeries k).coeff j *
          (eisensteinRecipSeries k).coeff (n - j) =
        -∑ j ∈ Finset.Icc 1 n,
          (2 * (k : ℂ) / (bernoulli k : ℂ)) * (ArithmeticFunction.sigma (k - 1) j : ℂ) *
            eisensteinRecipCoeff k (n - j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj0 : j ≠ 0 := by
      have hj1 := (Finset.mem_Icc.mp hj).1
      omega
    rw [eisensteinQSeries_coeff hk hk2 j, ite_eq_right hj0, ← eisensteinRecipCoeff_def]
    ring
  rw [hsum_eq] at hcn
  exact eq_of_sub_eq_zero (by simpa only [sub_eq_add_neg] using hcn)

/-- Convolution recurrence for the real reciprocal Eisenstein coefficients $\beta_k(n) \in
\mathbb{R}$ ($k \ge 2$ even, $n \ge 1$):
$\beta_k(n) = \sum_{j=1}^n \frac{2k}{B_k} \sigma_{k-1}(j)\,\beta_k(n - j)$. -/
theorem eisensteinRecipReal_rec {k n : ℕ} (hk : 2 ≤ k) (hk2 : Even k) (hn : 1 ≤ n) :
    eisensteinRecipReal k n =
      ∑ j ∈ Finset.Icc 1 n,
        (2 * (k : ℝ) / (bernoulli k : ℝ)) * (ArithmeticFunction.sigma (k - 1) j : ℝ) *
          eisensteinRecipReal k (n - j) := by
  apply Complex.ofReal_injective
  rw [eisensteinRecipCoeff_eq_ofReal hk hk2 n, eisensteinRecipCoeff_rec hk hk2 hn,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rw [eisensteinRecipCoeff_eq_ofReal hk hk2 (n - j)]

/-- First reciprocal Fourier coefficient at weight $4$: $\beta_4(1) = -240$. -/
theorem eisensteinRecipCoeff_four_one : eisensteinRecipCoeff 4 1 = -240 := by
  rw [eisensteinRecipCoeff_rec (by norm_num) (by decide) le_rfl]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    eisensteinRecipCoeff_zero (k := 4) (by norm_num) (by decide), bernoulli_four,
    ArithmeticFunction.sigma_one]
  norm_num

/-- First reciprocal Fourier coefficient at weight $6$: $\beta_6(1) = 504$. -/
theorem eisensteinRecipCoeff_six_one : eisensteinRecipCoeff 6 1 = 504 := by
  rw [eisensteinRecipCoeff_rec (by norm_num) (by decide) le_rfl]
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self,
    eisensteinRecipCoeff_zero (k := 6) (by norm_num) (by decide), bernoulli_six,
    ArithmeticFunction.sigma_one]
  norm_num

/-- Real first reciprocal Fourier coefficient at weight $4$: $\beta_4(1) = -240$. -/
theorem eisensteinRecipReal_four_one : eisensteinRecipReal 4 1 = -240 := by
  rw [eisensteinRecipReal_def, eisensteinRecipCoeff_four_one]
  norm_num

/-- Real first reciprocal Fourier coefficient at weight $6$: $\beta_6(1) = 504$. -/
theorem eisensteinRecipReal_six_one : eisensteinRecipReal 6 1 = 504 := by
  rw [eisensteinRecipReal_def, eisensteinRecipCoeff_six_one]
  norm_num

/-! ### 3. Cusp-Function and Taylor Bridges -/

/-- For every weight $k \ge 3$, `cuspFunction 1 (⇑(E hk))` is holomorphic (`AnalyticOnNhd ℂ`) on
the open unit $q$-disc `Metric.ball 0 1`. -/
theorem analyticOnNhd_cuspFunction_E {k : ℕ} (hk : 3 ≤ k) :
    AnalyticOnNhd ℂ (cuspFunction 1 (⇑(E hk))) (Metric.ball 0 1) :=
  DifferentiableOn.analyticOnNhd
    (fun _ hq ↦ (ModularFormClass.differentiableAt_cuspFunction (E hk) one_pos
      one_mem_strictPeriods_SL (mem_ball_zero_iff.mp hq)).differentiableWithinAt)
    Metric.isOpen_ball

/-- At the cusp $q = 0$, `cuspFunction 1 (⇑(E hk)) 0 = 1` for every even weight $k \ge 3$. -/
theorem cuspFunction_E_zero {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    cuspFunction 1 (⇑(E hk)) 0 = 1 := by
  have h0 : cuspFunction 1 (⇑(E hk)) 0 = (qExpansion 1 (E hk)).coeff 0 := by
    simp [UpperHalfPlane.qExpansion_coeff]
  rw [h0, EisensteinSeries.E_qExpansion_coeff_zero hk hk2]

/-- Maclaurin power-series representation of `eisensteinQSeries k` at $q = 0$ for $k \ge 3$. -/
theorem eisensteinQSeries_eq_taylorMk {k : ℕ} (hk : 3 ≤ k) :
    eisensteinQSeries k =
      PowerSeries.mk fun n ↦
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n (cuspFunction 1 (⇑(E hk))) 0 := by
  rw [eisensteinQSeries_of_three_le hk]
  ext n
  rw [UpperHalfPlane.qExpansion_coeff, PowerSeries.coeff_mk]

/-- Schwarz reflection (`star`-symmetry) of `cuspFunction 1 (⇑(E hk))` on `Metric.ball 0 1` for
every even weight $k \ge 3$: $\mathrm{E}_k(\overline{q}) = \overline{\mathrm{E}_k(q)}$. -/
theorem cuspFunction_E_conj {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {q : ℂ}
    (hq : q ∈ Metric.ball 0 1) :
    cuspFunction 1 (⇑(E hk)) (star q) = star (cuspFunction 1 (⇑(E hk)) q) := by
  have hper : Function.Periodic (⇑(E hk) ∘ UpperHalfPlane.ofComplex) 1 :=
    SlashInvariantFormClass.periodic_comp_ofComplex (E hk) one_mem_strictPeriods_SL
  have hbdd : IsBoundedAtImInfty ⇑(E hk) :=
    (EisensteinSeries.tendsto_E_atImInfty hk hk2).isBigO_one ℝ
  have hq_norm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
  have hsq_norm : ‖star q‖ < 1 := by simpa only [norm_star] using hq_norm
  have hsum_q := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos hper
    (ModularFormClass.holo (E hk)) hbdd hq_norm
  have hsum_sq := UpperHalfPlane.hasSum_qExpansion_of_norm_lt one_pos hper
    (ModularFormClass.holo (E hk)) hbdd hsq_norm
  have hconj := hsum_q.map Complex.conjCLE Complex.conjCLE.continuous
  refine hsum_sq.unique (hconj.congr_fun fun m ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Complex.conjCLE_apply, smul_eq_mul, smul_eq_mul, map_mul, map_pow, ← Complex.star_def,
    ← eisensteinQSeries_of_three_le hk, ← map_eisensteinRealQSeries (by omega) hk2,
    PowerSeries.coeff_map, Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal]

/-- Cusp-function lift of the weight-$8$ polynomial identity $\mathrm{E}_8(q) =
\mathrm{E}_4(q)^2$. -/
theorem cuspFunction_E_eight (q : ℂ) :
    cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 8))) q = cuspFunction 1 (⇑E₄) q ^ 2 := by
  have hfun : (⇑(E (by norm_num : 3 ≤ 8)) : ℍ → ℂ) = ⇑E₄ ^ 2 :=
    funext fun z ↦ E_eight_eq_E₄_sq z
  have hE4_cts : ContinuousAt (cuspFunction 1 (⇑E₄)) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).continuousAt
  rw [hfun, TauCeti.UpperHalfPlane.cuspFunction_pow hE4_cts 2, Pi.pow_apply]

/-- Cusp-function lift of the weight-$10$ polynomial identity $\mathrm{E}_{10}(q) =
\mathrm{E}_4(q)\,\mathrm{E}_6(q)$. -/
theorem cuspFunction_E_ten (q : ℂ) :
    cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 10))) q =
      cuspFunction 1 (⇑E₄) q * cuspFunction 1 (⇑E₆) q := by
  have hfun : (⇑(E (by norm_num : 3 ≤ 10)) : ℍ → ℂ) = ⇑E₄ * ⇑E₆ :=
    funext fun z ↦ E_ten_eq_E₄_mul_E₆ z
  have hE4_cts : ContinuousAt (cuspFunction 1 (⇑E₄)) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).continuousAt
  have hE6_cts : ContinuousAt (cuspFunction 1 (⇑E₆)) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL).continuousAt
  rw [hfun, UpperHalfPlane.cuspFunction_mul hE4_cts hE6_cts, Pi.mul_apply]

/-- Cusp-function lift of the weight-$14$ polynomial identity $\mathrm{E}_{14}(q) =
\mathrm{E}_4(q)^2\,\mathrm{E}_6(q)$. -/
theorem cuspFunction_E_fourteen (q : ℂ) :
    cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 14))) q =
      cuspFunction 1 (⇑E₄) q ^ 2 * cuspFunction 1 (⇑E₆) q := by
  have hfun : (⇑(E (by norm_num : 3 ≤ 14)) : ℍ → ℂ) = ⇑E₄ ^ 2 * ⇑E₆ :=
    funext fun z ↦ E_fourteen_eq_E₄_sq_mul_E₆ z
  have hE4_cts : ContinuousAt (cuspFunction 1 (⇑E₄)) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).continuousAt
  have hE6_cts : ContinuousAt (cuspFunction 1 (⇑E₆)) 0 :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL).continuousAt
  have hE4_sq_cts : ContinuousAt (cuspFunction 1 (⇑E₄ ^ 2)) 0 := by
    rw [TauCeti.UpperHalfPlane.cuspFunction_pow hE4_cts 2]
    exact hE4_cts.pow 2
  rw [hfun, UpperHalfPlane.cuspFunction_mul hE4_sq_cts hE6_cts,
    TauCeti.UpperHalfPlane.cuspFunction_pow hE4_cts 2, Pi.mul_apply, Pi.pow_apply]

/-- Evaluation of $\mathrm{E}_4(q)$ at $q_i = e^{-2\pi}$ identifies with $E_4(i)$. -/
theorem cuspFunction_E₄_at_qI :
    cuspFunction 1 (⇑E₄) (Real.exp (-2 * Real.pi)) = E₄ UpperHalfPlane.I := by
  rw [← UpperHalfPlane.qParam_I]
  exact SlashInvariantFormClass.eq_cuspFunction E₄ UpperHalfPlane.I one_mem_strictPeriods_SL
    one_ne_zero

/-- Explicit Gamma-function evaluation $\mathrm{E}_4(e^{-2\pi}) = 3\,\Gamma(1/4)^8 / (2\pi)^6$. -/
theorem cuspFunction_E₄_at_qI_gamma :
    cuspFunction 1 (⇑E₄) (Real.exp (-2 * Real.pi)) =
      ((3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6 : ℝ) : ℂ) := by
  rw [cuspFunction_E₄_at_qI, E₄_I_eq_Gamma_one_fourth]

/-- Vanishing of $\mathrm{E}_6(q)$ at $q_i = e^{-2\pi}$. -/
theorem cuspFunction_E₆_at_qI :
    cuspFunction 1 (⇑E₆) (Real.exp (-2 * Real.pi)) = 0 := by
  rw [← UpperHalfPlane.qParam_I,
    SlashInvariantFormClass.eq_cuspFunction E₆ UpperHalfPlane.I one_mem_strictPeriods_SL
      one_ne_zero,
    ← eisensteinMaxImZero_eq_I (by norm_num : 4 ≤ 6) (by decide) (by norm_num)]
  exact E_eisensteinMaxImZero (by norm_num : 4 ≤ 6) (by decide)

/-- Vanishing of $\mathrm{E}_4(q)$ at $q_\rho = -e^{-\pi\sqrt{3}}$. -/
theorem cuspFunction_E₄_at_qRho :
    cuspFunction 1 (⇑E₄) (-Real.exp (-Real.pi * Real.sqrt 3)) = 0 := by
  rw [← UpperHalfPlane.qParam_rhoFD,
    SlashInvariantFormClass.eq_cuspFunction E₄ UpperHalfPlane.rhoFD one_mem_strictPeriods_SL
      one_ne_zero,
    ← eisensteinMaxImZero_four]
  exact E_eisensteinMaxImZero (by norm_num : 4 ≤ 4) (by decide)

/-! ### 4. Ramanujan $\Theta$-Operator and Differential Identities -/

/-- Ramanujan's formal differential operator $\Theta = X \frac{d}{dX}$ on `ℂ⟦X⟧`. -/
def thetaPowerSeries (F : ℂ⟦X⟧) : ℂ⟦X⟧ :=
  PowerSeries.X * PowerSeries.derivative F

/-- Definitional unfolding of `thetaPowerSeries`. -/
theorem thetaPowerSeries_def (F : ℂ⟦X⟧) :
    thetaPowerSeries F = PowerSeries.X * PowerSeries.derivative F := by
  rw [thetaPowerSeries]

/-- Coefficient formula $(\Theta F)_n = n \, F_n$ for `thetaPowerSeries`. -/
@[simp]
theorem coeff_thetaPowerSeries (F : ℂ⟦X⟧) (n : ℕ) :
    (thetaPowerSeries F).coeff n = (n : ℂ) * F.coeff n := by
  rw [thetaPowerSeries_def]
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    push_cast
    ring

/-- Analytic Ramanujan differential operator $\Theta F(q) = q \cdot F'(q)$ on complex functions. -/
def thetaComplex (F : ℂ → ℂ) (q : ℂ) : ℂ :=
  q * deriv F q

/-- Function-level unfolding of `thetaComplex`. -/
theorem thetaComplex_def (F : ℂ → ℂ) : thetaComplex F = fun q ↦ q * deriv F q := by
  rfl

/-- Pointwise unfolding of `thetaComplex`. -/
theorem thetaComplex_apply (F : ℂ → ℂ) (q : ℂ) : thetaComplex F q = q * deriv F q := by
  rw [thetaComplex]

/-- Leibniz product rule for `thetaComplex` at a point of differentiability. -/
theorem thetaComplex_mul {F G : ℂ → ℂ} {q : ℂ} (hF : DifferentiableAt ℂ F q)
    (hG : DifferentiableAt ℂ G q) :
    thetaComplex (fun w ↦ F w * G w) q = thetaComplex F q * G q + F q * thetaComplex G q := by
  rw [thetaComplex_apply, thetaComplex_apply, thetaComplex_apply, deriv_fun_mul hF hG]
  ring

private lemma periodic_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) :
    Function.Periodic (Derivative.normalizedDerivOfComplex f ∘ UpperHalfPlane.ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ ?_
  have hshift : (fun w : ℂ ↦ (f ∘ UpperHalfPlane.ofComplex) (w + 1)) =
      f ∘ UpperHalfPlane.ofComplex :=
    funext fun w ↦ by simpa only [Nat.cast_one] using hfper w
  have hd : deriv (f ∘ UpperHalfPlane.ofComplex) ((τ : ℂ) + 1) =
      deriv (f ∘ UpperHalfPlane.ofComplex) (τ : ℂ) := by
    rw [← deriv_comp_add_const (f ∘ UpperHalfPlane.ofComplex) 1 (τ : ℂ), hshift]
  simp only [Derivative.normalizedDerivOfComplex, UpperHalfPlane.coe_vadd, Complex.ofReal_one]
  rw [add_comm (1 : ℂ) (τ : ℂ), hd]

/-- Chain-rule compatibility along $q_z = e^{2\pi i z}$: for periodic holomorphic `f : ℍ → ℂ`
bounded at $i\infty$, $\Theta(\mathrm{cuspFunction}\ 1\ f)(q_z) = (D f)(z)$. -/
theorem thetaComplex_cuspFunction_qParam {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) (z : ℍ) :
    thetaComplex (cuspFunction 1 f) (Function.Periodic.qParam 1 (z : ℂ)) =
      Derivative.normalizedDerivOfComplex f z := by
  let q := Function.Periodic.qParam 1 (z : ℂ)
  have hdiff_F : DifferentiableAt ℂ (cuspFunction 1 f) q :=
    UpperHalfPlane.differentiableAt_cuspFunction one_pos hfper hfhol hfbdd
      (Function.Periodic.norm_qParam_lt_one one_pos z.im_pos)
  have hcomp : cuspFunction 1 f ∘ Function.Periodic.qParam 1 = f ∘ UpperHalfPlane.ofComplex :=
    funext fun w ↦ Function.Periodic.eq_cuspFunction one_ne_zero hfper w
  have hderiv :
      HasDerivAt (f ∘ UpperHalfPlane.ofComplex)
        (deriv (cuspFunction 1 f) q * (q * (2 * Real.pi * Complex.I / (1 : ℝ)))) (z : ℂ) := by
    rw [← hcomp]
    exact hdiff_F.hasDerivAt.comp (z : ℂ) (TauCeti.Periodic.hasDerivAt_qParam 1 (z : ℂ))
  rw [thetaComplex_apply, Derivative.normalizedDerivOfComplex, hderiv.deriv]
  simp only [q, Complex.ofReal_one, div_one]
  field_simp [Complex.two_pi_I_ne_zero]

/-- On the open unit $q$-disc `Metric.ball 0 1`, $\Theta(\mathrm{cuspFunction}\ 1\ f)$ agrees
pointwise with `cuspFunction 1 (Derivative.normalizedDerivOfComplex f)`. -/
theorem thetaComplex_cuspFunction_eq {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) {q : ℂ} (hq : q ∈ Metric.ball 0 1) :
    thetaComplex (cuspFunction 1 f) q =
      cuspFunction 1 (Derivative.normalizedDerivOfComplex f) q := by
  rcases eq_or_ne q 0 with rfl | hq_ne
  · rw [thetaComplex_apply, zero_mul,
      (Derivative.isZeroAtImInfty_normalizedDerivOfComplex hfhol hfbdd).cuspFunction_apply_zero
        one_pos]
  · have hnorm : ‖q‖ < 1 := mem_ball_zero_iff.mp hq
    let z : ℍ := ⟨Function.Periodic.invQParam 1 q,
      Function.Periodic.im_invQParam_pos_of_norm_lt_one one_pos hnorm hq_ne⟩
    have hqz : Function.Periodic.qParam 1 (z : ℂ) = q :=
      Function.Periodic.qParam_right_inv one_ne_zero hq_ne
    rw [← hqz, thetaComplex_cuspFunction_qParam hfper hfhol hfbdd z,
      UpperHalfPlane.eq_cuspFunction z one_ne_zero (periodic_normalizedDerivOfComplex hfper)]

/-- Formal $q$-expansion compatibility between `Derivative.normalizedDerivOfComplex` and
`thetaPowerSeries`: $q\text{-expansion}(D f) = \Theta(q\text{-expansion}(f))$. -/
theorem qExpansion_normalizedDerivOfComplex {f : ℍ → ℂ}
    (hfper : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) (hfhol : MDiff f)
    (hfbdd : IsBoundedAtImInfty f) :
    qExpansion 1 (Derivative.normalizedDerivOfComplex f) =
      thetaPowerSeries (qExpansion 1 f) := by
  let F := cuspFunction 1 f
  have hF_an : AnalyticAt ℂ F 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_zero one_pos hfper hfhol hfbdd
  have hev : cuspFunction 1 (Derivative.normalizedDerivOfComplex f) =ᶠ[𝓝 (0 : ℂ)]
      fun q ↦ q * deriv F q :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one) fun q hq ↦ by
      rw [← thetaComplex_cuspFunction_eq hfper hfhol hfbdd hq, thetaComplex_apply]
  ext m
  rw [UpperHalfPlane.qExpansion_coeff, coeff_thetaPowerSeries, hev.iteratedDeriv_eq]
  rcases m with _ | n
  · simp
  · have hid : ContDiffAt ℂ (n + 1) (fun q : ℂ ↦ q) 0 := analyticAt_id.contDiffAt
    have hdF : ContDiffAt ℂ (n + 1) (deriv F) 0 := hF_an.deriv.contDiffAt
    have hmul_eq : (fun q : ℂ ↦ q * deriv F q) = (fun q : ℂ ↦ q) * deriv F := rfl
    rw [hmul_eq, iteratedDeriv_mul hid hdF]
    have hsum :
        ∑ i ∈ Finset.range (n + 2),
            ↑((n + 1).choose i) * iteratedDeriv i (fun q : ℂ ↦ q) 0 *
              iteratedDeriv (n + 1 - i) (deriv F) 0 =
          ((n + 1 : ℕ) : ℂ) * iteratedDeriv (n + 1) F 0 := by
      rw [Finset.sum_range_succ', iteratedDeriv_zero, mul_zero, zero_mul, add_zero]
      rcases n with _ | k
      · simp [iteratedDeriv_one, iteratedDeriv_zero]
      · rw [Finset.sum_range_succ', Nat.choose_one_right, iteratedDeriv_one, deriv_id'',
          mul_one, show k + 1 + 1 - 1 = k + 1 by omega, ← iteratedDeriv_succ']
        have hrest :
            ∑ x ∈ Finset.range (k + 1),
              ↑((k + 1 + 1).choose (x + 1 + 1)) *
                iteratedDeriv (x + 1 + 1) (fun q : ℂ ↦ q) 0 *
                iteratedDeriv (k + 1 + 1 - (x + 1 + 1)) (deriv F) 0 = 0 := by
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          rw [iteratedDeriv_succ' (n := x + 1), deriv_id'', iteratedDeriv_succ' (n := x)]
          simp
        rw [hrest, zero_add]
    rw [hsum, UpperHalfPlane.qExpansion_coeff]
    change (((n + 1).factorial : ℂ)⁻¹ * (((n + 1 : ℕ) : ℂ) * iteratedDeriv (n + 1) F 0)) =
      ((n + 1 : ℕ) : ℂ) * (((n + 1).factorial : ℂ)⁻¹ * iteratedDeriv (n + 1) F 0)
    ring

/-- Ramanujan's formal power-series identity for $E_4$:
$\Theta(\mathrm{E}_4) = \frac{1}{3}(\mathrm{E}_4\,\mathrm{E}_2 - \mathrm{E}_6)$. -/
theorem thetaPowerSeries_E₄ :
    thetaPowerSeries (qExpansion 1 E₄) =
      (3⁻¹ : ℂ) • (qExpansion 1 E₄ * qExpansion 1 EisensteinSeries.E2 - qExpansion 1 E₆) := by
  have hE4_an : AnalyticAt ℂ (cuspFunction 1 (⇑E₄)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL
  have hE6_an : AnalyticAt ℂ (cuspFunction 1 (⇑E₆)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hmul_an : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₄)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAt_cuspFunction_E2_zero.continuousAt
      hE4_an.continuousAt]
    exact analyticAt_cuspFunction_E2_zero.mul hE4_an
  have hsub_an : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₄ - ⇑E₆)) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hmul_an.continuousAt hE6_an.continuousAt]
    exact hmul_an.sub hE6_an
  rw [← qExpansion_normalizedDerivOfComplex
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
      (ModularFormClass.holo E₄) ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).isBigO_one ℝ),
    Derivative.normalizedDerivOfComplex_E₄, UpperHalfPlane.qExpansion_smul hsub_an,
    UpperHalfPlane.qExpansion_sub hmul_an hE6_an,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2_zero hE4_an,
    mul_comm (qExpansion 1 EisensteinSeries.E2)]

/-- Ramanujan's formal power-series identity for $E_6$:
$\Theta(\mathrm{E}_6) = \frac{1}{2}(\mathrm{E}_6\,\mathrm{E}_2 - \mathrm{E}_8)$. -/
theorem thetaPowerSeries_E₆ :
    thetaPowerSeries (qExpansion 1 E₆) =
      (2⁻¹ : ℂ) •
        (qExpansion 1 E₆ * qExpansion 1 EisensteinSeries.E2 -
          qExpansion 1 (E (by norm_num : 3 ≤ 8))) := by
  have hE6_an : AnalyticAt ℂ (cuspFunction 1 (⇑E₆)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL
  have hE8_an : AnalyticAt ℂ (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 8)))) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero (E (by norm_num : 3 ≤ 8)) one_pos
      one_mem_strictPeriods_SL
  have hE8_eq : (⇑E₄ : ℍ → ℂ) ^ 2 = ⇑(E (by norm_num : 3 ≤ 8)) :=
    funext fun z ↦ (E_eight_eq_E₄_sq z).symm
  have hmul_an : AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₆)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul analyticAt_cuspFunction_E2_zero.continuousAt
      hE6_an.continuousAt]
    exact analyticAt_cuspFunction_E2_zero.mul hE6_an
  have hsub_an :
      AnalyticAt ℂ (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₆ - ⇑(E (by norm_num : 3 ≤ 8)))) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hmul_an.continuousAt hE8_an.continuousAt]
    exact hmul_an.sub hE8_an
  rw [← qExpansion_normalizedDerivOfComplex
      (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
      (ModularFormClass.holo E₆) ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).isBigO_one ℝ),
    Derivative.normalizedDerivOfComplex_E₆, hE8_eq, UpperHalfPlane.qExpansion_smul hsub_an,
    UpperHalfPlane.qExpansion_sub hmul_an hE8_an,
    UpperHalfPlane.qExpansion_mul analyticAt_cuspFunction_E2_zero hE6_an,
    mul_comm (qExpansion 1 EisensteinSeries.E2)]

/-- Ramanujan's analytic differential identity for $\mathrm{E}_4$ on `Metric.ball 0 1`:
$\Theta(\mathrm{E}_4)(q) = (\mathrm{E}_4(q)\,\mathrm{E}_2(q) - \mathrm{E}_6(q)) / 3$. -/
theorem thetaComplex_cuspFunction_E₄ {q : ℂ} (hq : q ∈ Metric.ball 0 1) :
    thetaComplex (cuspFunction 1 (⇑E₄)) q =
      (cuspFunction 1 (⇑E₄) q * cuspFunction 1 EisensteinSeries.E2 q -
        cuspFunction 1 (⇑E₆) q) / 3 := by
  have hE2_cts := analyticAt_cuspFunction_E2_zero.continuousAt
  have hE4_cts :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₄ one_pos one_mem_strictPeriods_SL).continuousAt
  have hE6_cts :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL).continuousAt
  have hmul_cts : ContinuousAt (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₄)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hE2_cts hE4_cts]
    exact hE2_cts.mul hE4_cts
  have hsub_cts : ContinuousAt (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₄ - ⇑E₆)) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hmul_cts hE6_cts]
    exact hmul_cts.sub hE6_cts
  rw [thetaComplex_cuspFunction_eq
      (SlashInvariantFormClass.periodic_comp_ofComplex E₄ one_mem_strictPeriods_SL)
      (ModularFormClass.holo E₄) ((EisensteinSeries.tendsto_E_atImInfty (k := 4)).isBigO_one ℝ) hq,
    Derivative.normalizedDerivOfComplex_E₄, UpperHalfPlane.cuspFunction_smul hsub_cts,
    UpperHalfPlane.cuspFunction_sub hmul_cts hE6_cts,
    UpperHalfPlane.cuspFunction_mul hE2_cts hE4_cts]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Ramanujan's analytic differential identity for $\mathrm{E}_6$ on `Metric.ball 0 1`:
$\Theta(\mathrm{E}_6)(q) = (\mathrm{E}_6(q)\,\mathrm{E}_2(q) - \mathrm{E}_8(q)) / 2$. -/
theorem thetaComplex_cuspFunction_E₆ {q : ℂ} (hq : q ∈ Metric.ball 0 1) :
    thetaComplex (cuspFunction 1 (⇑E₆)) q =
      (cuspFunction 1 (⇑E₆) q * cuspFunction 1 EisensteinSeries.E2 q -
        cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 8))) q) / 2 := by
  have hE2_cts := analyticAt_cuspFunction_E2_zero.continuousAt
  have hE6_cts :=
    (ModularFormClass.analyticAt_cuspFunction_zero E₆ one_pos one_mem_strictPeriods_SL).continuousAt
  have hE8_cts :=
    (ModularFormClass.analyticAt_cuspFunction_zero (E (by norm_num : 3 ≤ 8)) one_pos
      one_mem_strictPeriods_SL).continuousAt
  have hE8_eq : (⇑E₄ : ℍ → ℂ) ^ 2 = ⇑(E (by norm_num : 3 ≤ 8)) :=
    funext fun z ↦ (E_eight_eq_E₄_sq z).symm
  have hmul_cts : ContinuousAt (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₆)) 0 := by
    rw [UpperHalfPlane.cuspFunction_mul hE2_cts hE6_cts]
    exact hE2_cts.mul hE6_cts
  have hsub_cts :
      ContinuousAt (cuspFunction 1 (EisensteinSeries.E2 * ⇑E₆ - ⇑(E (by norm_num : 3 ≤ 8)))) 0 := by
    rw [UpperHalfPlane.cuspFunction_sub hmul_cts hE8_cts]
    exact hmul_cts.sub hE8_cts
  rw [thetaComplex_cuspFunction_eq
      (SlashInvariantFormClass.periodic_comp_ofComplex E₆ one_mem_strictPeriods_SL)
      (ModularFormClass.holo E₆) ((EisensteinSeries.tendsto_E_atImInfty (k := 6)).isBigO_one ℝ) hq,
    Derivative.normalizedDerivOfComplex_E₆, hE8_eq, UpperHalfPlane.cuspFunction_smul hsub_cts,
    UpperHalfPlane.cuspFunction_sub hmul_cts hE8_cts,
    UpperHalfPlane.cuspFunction_mul hE2_cts hE6_cts]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul]
  ring

/-- Conjugate symmetry of `deriv (cuspFunction 1 (⇑(E hk)))` on `Metric.ball 0 1` for even
$k \ge 3$. -/
theorem deriv_cuspFunction_E_conj {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {q : ℂ}
    (hq : q ∈ Metric.ball 0 1) :
    deriv (cuspFunction 1 (⇑(E hk))) (star q) = star (deriv (cuspFunction 1 (⇑(E hk))) q) := by
  let F := cuspFunction 1 (⇑(E hk))
  have hsq : star q ∈ Metric.ball (0 : ℂ) 1 := by
    simpa only [Metric.mem_ball, dist_zero_right, norm_star] using hq
  have hd_q : HasDerivAt F (deriv F q) q :=
    (analyticOnNhd_cuspFunction_E hk q hq).differentiableAt.hasDerivAt
  have hstar_nhds : Tendsto (fun w : ℂ ↦ star w) (𝓝[≠] (star q)) (𝓝[≠] q) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(Complex.continuous_conj.tendsto (star q)).mono_left nhdsWithin_le_nhds |>.trans
      (by simp), ?_⟩
    filter_upwards [self_mem_nhdsWithin] with w hw h
    exact hw (by simpa using congrArg star h)
  have hslope := (Complex.continuous_conj.tendsto (deriv F q)).comp
    (hd_q.tendsto_slope.comp hstar_nhds)
  have hslope_eq : HasDerivAt F (star (deriv F q)) (star q) := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine hslope.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hsq)] with w hw
    dsimp only [Function.comp_apply]
    rw [← Complex.star_def, slope_def_field, slope_def_field, star_div₀, star_sub, star_sub,
      star_star,
      ← cuspFunction_E_conj hk hk2
        (by simpa [Metric.mem_ball] using hw : star w ∈ Metric.ball 0 1),
      star_star, ← cuspFunction_E_conj hk hk2 hq]
  exact hslope_eq.deriv

/-- Conjugate symmetry of $\Theta(\mathrm{E}_k)$ on `Metric.ball 0 1` for even $k \ge 3$:
$\Theta(\mathrm{E}_k)(\overline{q}) = \overline{\Theta(\mathrm{E}_k)(q)}$. -/
theorem thetaComplex_cuspFunction_E_conj {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) {q : ℂ}
    (hq : q ∈ Metric.ball 0 1) :
    thetaComplex (cuspFunction 1 (⇑(E hk))) (star q) =
      star (thetaComplex (cuspFunction 1 (⇑(E hk))) q) := by
  rw [thetaComplex_apply, thetaComplex_apply, deriv_cuspFunction_E_conj hk hk2 hq, star_mul,
    mul_comm]

private lemma exp_neg_two_pi_mem_ball :
    (Real.exp (-2 * Real.pi) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [← UpperHalfPlane.qParam_I, Metric.mem_ball, dist_zero_right]
  exact Function.Periodic.norm_qParam_lt_one one_pos UpperHalfPlane.I.im_pos

private lemma neg_exp_neg_pi_sqrt_three_mem_ball :
    (-Real.exp (-Real.pi * Real.sqrt 3) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [← UpperHalfPlane.qParam_rhoFD, Metric.mem_ball, dist_zero_right]
  exact Function.Periodic.norm_qParam_lt_one one_pos UpperHalfPlane.rhoFD.im_pos

/-- Exact evaluation $\Theta(\mathrm{E}_6)(e^{-2\pi}) = -\frac{1}{2} E_4(i)^2$. -/
theorem thetaComplex_E₆_at_qI :
    thetaComplex (cuspFunction 1 (⇑E₆)) (Real.exp (-2 * Real.pi)) =
      -(1 / 2 : ℂ) * E₄ UpperHalfPlane.I ^ 2 := by
  rw [thetaComplex_cuspFunction_E₆ exp_neg_two_pi_mem_ball, cuspFunction_E₆_at_qI, zero_mul,
    zero_sub, cuspFunction_E_eight, cuspFunction_E₄_at_qI]
  ring

/-- Explicit Gamma-function formula for $\Theta(\mathrm{E}_6)(e^{-2\pi})$:
$\Theta(\mathrm{E}_6)(e^{-2\pi}) = -\frac{1}{2}\left(\frac{3\,\Gamma(1/4)^8}{(2\pi)^6}\right)^2$. -/
theorem thetaComplex_E₆_at_qI_gamma :
    thetaComplex (cuspFunction 1 (⇑E₆)) (Real.exp (-2 * Real.pi)) =
      -(1 / 2 : ℂ) * ((3 * Real.Gamma (1 / 4) ^ 8 / (2 * Real.pi) ^ 6 : ℝ) : ℂ) ^ 2 := by
  rw [thetaComplex_E₆_at_qI, E₄_I_eq_Gamma_one_fourth]

/-- Exact evaluation $\Theta(\mathrm{E}_{10})(e^{-2\pi}) = -\frac{1}{2} E_4(i)^3$. -/
theorem thetaComplex_E₁₀_at_qI :
    thetaComplex (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 10)))) (Real.exp (-2 * Real.pi)) =
      -(1 / 2 : ℂ) * E₄ UpperHalfPlane.I ^ 3 := by
  have hfun : cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 10))) =
      fun q ↦ cuspFunction 1 (⇑E₄) q * cuspFunction 1 (⇑E₆) q :=
    funext cuspFunction_E_ten
  rw [hfun, thetaComplex_mul
      ((analyticOnNhd_cuspFunction_E (by norm_num : 3 ≤ 4)) _
        exp_neg_two_pi_mem_ball).differentiableAt
      ((analyticOnNhd_cuspFunction_E (by norm_num : 3 ≤ 6)) _
        exp_neg_two_pi_mem_ball).differentiableAt,
    cuspFunction_E₆_at_qI, mul_zero, zero_add, cuspFunction_E₄_at_qI, thetaComplex_E₆_at_qI]
  ring

/-- Exact evaluation $\Theta(\mathrm{E}_{14})(e^{-2\pi}) = -\frac{1}{2} E_4(i)^4$. -/
theorem thetaComplex_E₁₄_at_qI :
    thetaComplex (cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 14)))) (Real.exp (-2 * Real.pi)) =
      -(1 / 2 : ℂ) * E₄ UpperHalfPlane.I ^ 4 := by
  have hfun : cuspFunction 1 (⇑(E (by norm_num : 3 ≤ 14))) =
      fun q ↦ cuspFunction 1 (⇑E₄) q ^ 2 * cuspFunction 1 (⇑E₆) q :=
    funext cuspFunction_E_fourteen
  rw [hfun, thetaComplex_mul
      (((analyticOnNhd_cuspFunction_E (by norm_num : 3 ≤ 4)) _
        exp_neg_two_pi_mem_ball).differentiableAt.fun_pow 2)
      ((analyticOnNhd_cuspFunction_E (by norm_num : 3 ≤ 6)) _
        exp_neg_two_pi_mem_ball).differentiableAt,
    cuspFunction_E₆_at_qI, mul_zero, zero_add, cuspFunction_E₄_at_qI, thetaComplex_E₆_at_qI]
  ring

/-- Exact evaluation $\Theta(\mathrm{E}_4)(-e^{-\pi\sqrt{3}}) =
-\mathrm{E}_6(-e^{-\pi\sqrt{3}}) / 3$. -/
theorem thetaComplex_E₄_at_qRho :
    thetaComplex (cuspFunction 1 (⇑E₄)) (-Real.exp (-Real.pi * Real.sqrt 3)) =
      -cuspFunction 1 (⇑E₆) (-Real.exp (-Real.pi * Real.sqrt 3)) / 3 := by
  rw [thetaComplex_cuspFunction_E₄ neg_exp_neg_pi_sqrt_three_mem_ball, cuspFunction_E₄_at_qRho,
    zero_mul, zero_sub]

/-- Nonvanishing of $\mathrm{E}_6$ at $q_\rho = -e^{-\pi\sqrt{3}}$ (since
$\mathrm{ord}_{\rho + 1}(E_6) = 6 \bmod 3 = 0$). -/
theorem cuspFunction_E₆_qRho_ne_zero :
    cuspFunction 1 (⇑E₆) (-Real.exp (-Real.pi * Real.sqrt 3)) ≠ 0 := by
  rw [← UpperHalfPlane.qParam_rhoFD,
    SlashInvariantFormClass.eq_cuspFunction E₆ UpperHalfPlane.rhoFD one_mem_strictPeriods_SL
      one_ne_zero]
  have hne : (⇑E₆ : ℍ → ℂ) ≠ 0 := fun h ↦
    EisensteinSeries.E_ne_zero (by norm_num : 3 ≤ 6) (by decide) (DFunLike.coe_injective h)
  have hord := orderOfVanishingAt_E_rhoFD (by norm_num : 4 ≤ 6) (by decide)
  exact (TauCeti.orderOfVanishingAt_eq_zero_iff (ModularFormClass.holo E₆) hne).mp
    (by simpa using hord)

/-- Nonvanishing of $\Theta(\mathrm{E}_k)$ at the minimal $q$-disc zero
$q(z_0(k))$ for even $k \ge 4$: $\Theta(\mathrm{E}_k)(q(z_0(k))) \neq 0 \iff k \neq 8$. -/
theorem thetaComplex_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff {k : ℕ} (hk : 4 ≤ k)
    (hk2 : Even k) :
    thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
        (Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)) ≠ 0 ↔ k ≠ 8 := by
  rw [thetaComplex_apply, mul_ne_zero_iff]
  exact ⟨fun h ↦ (deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff hk hk2).mp h.2,
    fun hk8 ↦ ⟨Function.Periodic.qParam_ne_zero _,
      (deriv_cuspFunction_E_qParam_eisensteinMaxImZero_ne_zero_iff hk hk2).mpr hk8⟩⟩

/-- Nonvanishing of $\Theta(\mathrm{E}_k)$ at the conjugate minimal $q$-disc zero
$\overline{q(z_0(k))}$ when $k \ge 12$ and $4 \mid k$. -/
theorem thetaComplex_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero {k : ℕ} (hk : 12 ≤ k)
    (hk2 : Even k) (hk4 : k % 4 = 0) :
    thetaComplex (cuspFunction 1 (⇑(E (by omega : 3 ≤ k))))
        (star (Function.Periodic.qParam 1 (eisensteinMaxImZero (by omega : 4 ≤ k) hk2 : ℂ))) ≠
      0 := by
  rw [thetaComplex_apply]
  exact mul_ne_zero (star_ne_zero.mpr (Function.Periodic.qParam_ne_zero _))
    (deriv_cuspFunction_E_star_qParam_eisensteinMaxImZero_ne_zero hk hk2 hk4)

/-! ### 5. Sign-Change and Nonzero Coefficient Counts -/

/-- Number of sign changes $A_k(n)$ in the finite prefix
$(\beta_k(0), \beta_k(1), \dots, \beta_k(n))$ after removing zero entries. -/
def signChangeCount (k n : ℕ) : ℕ :=
  List.signVariations ((List.range (n + 1)).map (eisensteinRecipReal k))

/-- Definitional unfolding of `signChangeCount`. -/
theorem signChangeCount_def (k n : ℕ) :
    signChangeCount k n =
      List.signVariations ((List.range (n + 1)).map (eisensteinRecipReal k)) := by
  rw [signChangeCount]

/-- Zero sign changes in the singleton prefix $(\beta_k(0))$. -/
@[simp]
theorem signChangeCount_zero (k : ℕ) : signChangeCount k 0 = 0 := by
  rw [signChangeCount_def, List.range_one, List.map_singleton, List.signVariations_singleton]

/-- Number of nonzero reciprocal Fourier coefficients $B_k(n)$ among
$\{\beta_k(m)\}_{m = 0}^{n - 1}$. -/
def nonzeroCoeffCount (k n : ℕ) : ℕ :=
  ((Finset.range n).filter fun m ↦ eisensteinRecipReal k m ≠ 0).card

/-- Definitional unfolding of `nonzeroCoeffCount`. -/
theorem nonzeroCoeffCount_def (k n : ℕ) :
    nonzeroCoeffCount k n =
      ((Finset.range n).filter fun m ↦ eisensteinRecipReal k m ≠ 0).card := by
  rw [nonzeroCoeffCount]

/-- Zero nonzero coefficients in the empty prefix $n = 0$. -/
@[simp]
theorem nonzeroCoeffCount_zero (k : ℕ) : nonzeroCoeffCount k 0 = 0 := by
  rw [nonzeroCoeffCount_def, Finset.range_zero, Finset.filter_empty, Finset.card_empty]

/-- Existence of a slightly larger radius `R ∈ (‖q₀‖, 1]` such that every zero of
`cuspFunction 1 (⇑(E hk))` inside `Metric.ball 0 R` lies on the minimal-modulus circle
`Metric.sphere 0 ‖q₀‖` (`q₀ = qParam 1 (eisensteinMaxImZero hk hk2)`). -/
theorem exists_ball_zero_cuspFunction_E_subset_sphere {k : ℕ} (hk : 4 ≤ k) (hk2 : Even k) :
    ∃ R : ℝ,
      ‖Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)‖ < R ∧ R ≤ 1 ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R,
        cuspFunction 1 (⇑(E (by omega : 3 ≤ k))) z = 0 →
        ‖z‖ = ‖Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)‖ := by
  let F : ℂ → ℂ := cuspFunction 1 (⇑(E (by omega : 3 ≤ k)))
  let r₀ : ℝ := ‖Function.Periodic.qParam 1 (eisensteinMaxImZero hk hk2 : ℂ)‖
  have hr₀_lt : r₀ < 1 := by
    simpa only [r₀, Nat.cast_one] using
      UpperHalfPlane.norm_qParam_lt_one 1 (eisensteinMaxImZero hk hk2)
  let r₂ : ℝ := (r₀ + 1) / 2
  have hr₀_r₂ : r₀ < r₂ := by dsimp [r₂]; linarith
  have hr₂_lt : r₂ < 1 := by dsimp [r₂]; linarith
  by_contra hnone
  push Not at hnone
  have hz_exists : ∀ n : ℕ, ∃ z ∈ Metric.ball (0 : ℂ) (min r₂ (r₀ + 1 / ((n : ℝ) + 1))),
      F z = 0 ∧ ‖z‖ ≠ r₀ := fun n ↦ by
    have hlt : r₀ < min r₂ (r₀ + 1 / ((n : ℝ) + 1)) :=
      lt_min hr₀_r₂ (lt_add_of_pos_right r₀ (by positivity))
    have hle : min r₂ (r₀ + 1 / ((n : ℝ) + 1)) ≤ 1 := (min_le_left _ _).trans hr₂_lt.le
    exact hnone _ hlt hle
  choose z hz_ball hz_zero hz_norm using hz_exists
  have hz_cb : ∀ n : ℕ, z n ∈ Metric.closedBall (0 : ℂ) r₂ := fun n ↦
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (min_le_left _ _) (hz_ball n))
  obtain ⟨w, hw_cb, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) r₂).tendsto_subseq hz_cb
  have hw_ball1 : w ∈ Metric.ball (0 : ℂ) 1 := Metric.closedBall_subset_ball hr₂_lt hw_cb
  have hF_an : AnalyticOnNhd ℂ F (Metric.ball 0 1) := analyticOnNhd_cuspFunction_E (by omega)
  have hFw : F w = 0 :=
    tendsto_nhds_unique ((hF_an w hw_ball1).continuousAt.tendsto.comp hφ_lim)
      (tendsto_const_nhds.congr fun t ↦ (hz_zero (φ t)).symm)
  have hz_ge : ∀ n : ℕ, r₀ ≤ ‖z n‖ := fun n ↦
    norm_qParam_eisensteinMaxImZero_le_of_cuspFunction_eq_zero hk hk2
      (Metric.ball_subset_ball ((min_le_left _ _).trans hr₂_lt.le) (hz_ball n)) (hz_zero n)
  have hw_norm : ‖w‖ = r₀ := by
    have hnorm_lim : Tendsto (fun t : ℕ ↦ ‖z (φ t)‖) atTop (𝓝 ‖w‖) := hφ_lim.norm
    have hle : ‖w‖ ≤ r₀ := by
      have h_den : Tendsto (fun t : ℕ ↦ ((φ t : ℕ) : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have h_hi : Tendsto (fun t : ℕ ↦ r₀ + 1 / (((φ t : ℕ) : ℝ) + 1)) atTop (𝓝 r₀) := by
        simpa only [add_zero] using
          (tendsto_const_nhds (x := r₀)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop h_den)
      exact le_of_tendsto_of_tendsto' hnorm_lim h_hi fun t ↦
        ((mem_ball_zero_iff.mp (hz_ball (φ t))).trans_le (min_le_right _ _)).le
    have hge : r₀ ≤ ‖w‖ := ge_of_tendsto hnorm_lim (Eventually.of_forall fun t ↦ hz_ge (φ t))
    exact le_antisymm hle hge
  have hz_ne_w : ∀ n : ℕ, z n ≠ w := fun n h ↦ hz_norm n (by rw [h, hw_norm])
  have hten : Tendsto (fun t : ℕ ↦ z (φ t)) atTop (𝓝[≠] w) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφ_lim, Eventually.of_forall fun t ↦ hz_ne_w (φ t)⟩
  have hfreq : ∃ᶠ y in 𝓝[≠] w, F y = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hten hU)
    exact ⟨z (φ N), hN N le_rfl, hz_zero (φ N)⟩
  have hev_zero : ∀ᶠ y in 𝓝 w, F y = 0 :=
    ((hF_an w hw_ball1).frequently_zero_iff_eventually_zero).mp hfreq
  have hF0 : F 0 = 0 :=
    hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hw_ball1 hev_zero (Metric.mem_ball_self one_pos)
  exact one_ne_zero ((cuspFunction_E_zero (by omega : 3 ≤ k) hk2).symm.trans hF0)

/-- Formal reciprocal power `(eisensteinRecipSeries k) ^ m` agrees with the Maclaurin series of
`q ↦ (cuspFunction 1 (⇑(E hk)) q)⁻¹ ^ m` for every `k ≥ 3` (`hk2 : Even k`) and `m : ℕ`. -/
theorem eisensteinRecipSeries_pow_eq_taylorMk {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) (m : ℕ) :
    eisensteinRecipSeries k ^ m =
      PowerSeries.mk fun n ↦
        (n.factorial : ℂ)⁻¹ * iteratedDeriv n (fun q ↦ (cuspFunction 1 (⇑(E hk)) q)⁻¹ ^ m) 0 := by
  have hg0 : cuspFunction 1 (⇑(E hk)) 0 ≠ 0 := by
    rw [cuspFunction_E_zero hk hk2]
    exact one_ne_zero
  rw [eisensteinRecipSeries_def, eisensteinQSeries_eq_taylorMk hk]
  ext n
  rw [(PowerSeries.inv_pow_taylor_bridge one_pos (analyticOnNhd_cuspFunction_E hk) hg0 m).1 n,
    PowerSeries.coeff_mk]

end Papers.arxiv_2101_07309

end
