module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Guo, Mahir Hadžić, Juhi Jang, Matthew
   Schrecker, "Gravitational Collapse for Polytropic Gaseous Stars: Self-Similar Solutions",
   arXiv:2107.12056v1, https://arxiv.org/abs/2107.12056v1, DOI:
   https://doi.org/10.1007/s00205-022-01827-8. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_12056.BranchBounds
public import Papers.arxiv_2107_12056.CombinatorialLemmas
public import Papers.arxiv_2107_12056.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-!
# Formal Sonic Power-Series Equations, ODE Bridges, and First-Order System

This module formalizes the formal Taylor-series equations around a sonic point $y_*$ for the
self-similar polytropic Euler-Poisson system (`arxiv-2107.12056`), proving both directions of the
real-analytic ODE bridge (including the global upgrade to `IsClearedEulerPoissonSolOn` on any
preconnected domain) as well as the $N = 0$ and $N = 1$ reductions to the algebraic sonic system.

## Main declarations

- `sonicGCoeff`, `hasFPowerSeriesAt_epG_sonicGCoeff`: Taylor-coefficient
  sequence of $y \mapsto G(y, f(y), g(y))$ around $y_*$.
- `epCoeffLHS1`, `epCoeffRHS1`, `epCoeffEq1`,
  `epCoeffLHS2`, `epCoeffRHS2`, `epCoeffEq2`: formal
  power-series coefficient equations at order $N$.
- `epCoeffEq_of_eventually_clearedODE`,
  `eventually_clearedODE_of_epCoeffEq`,
  `isClearedEulerPoissonSolOn_of_epCoeffEq`: forward and converse bridges between the
  cleared Euler-Poisson ODE and the formal coefficient equations.
- `epCoeffEq1_zero_of_sonic`, `epCoeffEq2_zero_of_sonic`,
  `sonicGCoeff_one_eq_sonicDetCN`, `epCoeffEq1_one_iff`,
  `epCoeffEq2_one_iff`, `omega_mul_sonicRho1Quad_sub_sonicOm1Quad`,
  `sonicFirstOrder_of_sonicGCoeff_one_ne_zero`,
  `sonicRWLinear_eq_zero_of_isEulerPoissonSolOn`, `lemma_rho1_om1`:
  $N = 0$ and $N = 1$ reductions to the algebraic sonic system.
- `witness_epCoeffEq`: concrete positive and negative witnesses for `epCoeffEq1` and
  `epCoeffEq2`.

## Source correspondence

Corresponds to `arXiv:2107.12056v1`:
- Section 2.2 (Lemma 2.3 and Lemma 2.4; note that the $N \ge 2$ sign discrepancy in Lemma 2.6 is
  documented and refuted in `Papers.arxiv_2107_12056.SonicRecursion`).
-/

@[expose] public section

noncomputable section

open Real Set Filter Topology

namespace Papers.arxiv_2107_12056

/-! ### 1. Power-Series Coefficients of $G$ and Formal ODE Bridges -/

section SonicGCoeffAndEquations

/-- The $j$-th Taylor coefficient of $y \mapsto G(y, \rho(y), \omega(y))$ around $y_*$:
$\gamma P_j - y_*^2 (\omega^2)_j - 2 y_* (\omega^2)_{j-1} - (\omega^2)_{j-2}$. -/
def sonicGCoeff (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (j : ℕ) : ℝ :=
  γ * faaDiBrunoP γ ρ j - y_star ^ 2 * cauchyProd2 ω ω j -
    2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 j - shiftCoeff (cauchyProd2 ω ω) 2 j

theorem sonicGCoeff_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (j : ℕ) :
    sonicGCoeff γ y_star ρ ω j = γ * faaDiBrunoP γ ρ j - y_star ^ 2 * cauchyProd2 ω ω j -
      2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 j - shiftCoeff (cauchyProd2 ω ω) 2 j := rfl

@[simp, grind =]
theorem sonicGCoeff_zero (γ y_star : ℝ) (ρ ω : ℕ → ℝ) :
    sonicGCoeff γ y_star ρ ω 0 = epG γ y_star (ρ 0) (ω 0) := by
  rw [sonicGCoeff_def, faaDiBrunoP_zero, cauchyProd2_zero,
    shiftCoeff_of_lt _ (by omega : 0 < 1), shiftCoeff_of_lt _ (by omega : 0 < 2), epG_def]; ring

/-- Explicit first-order Taylor coefficient of $G$ around $y_*$ when $\rho_0 > 0$:
$\gamma (\gamma - 1) \rho_0^{\gamma - 2} \rho_1 - 2 y_*^2 \omega_0 \omega_1 - 2 y_* \omega_0^2$. -/
theorem sonicGCoeff_one (γ y_star : ℝ) {ρ : ℕ → ℝ} (ω : ℕ → ℝ) (hρ0 : 0 < ρ 0) :
    sonicGCoeff γ y_star ρ ω 1 =
      γ * (γ - 1) * (ρ 0) ^ (γ - 2) * ρ 1 - 2 * y_star ^ 2 * ω 0 * ω 1 -
        2 * y_star * (ω 0) ^ 2 := by
  rw [sonicGCoeff_def, faaDiBrunoP_one γ hρ0, cauchyProd2_one,
    shiftCoeff_of_le _ (le_refl 1), Nat.sub_self, cauchyProd2_zero,
    shiftCoeff_of_lt _ (by omega : 1 < 2)]; ring

/-- Congruence of `faaDiBrunoP γ ρ j` under agreement of $\rho$ on $\{0, \ldots, j\}$. -/
theorem faaDiBrunoP_congr (γ : ℝ) {ρ₁ ρ₂ : ℕ → ℝ} {j : ℕ} (hρ : ∀ k ≤ j, ρ₁ k = ρ₂ k) :
    faaDiBrunoP γ ρ₁ j = faaDiBrunoP γ ρ₂ j := by
  rw [faaDiBrunoP_def, faaDiBrunoP_def, hρ 0 (Nat.zero_le j)]
  split_ifs
  · rfl
  · congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun lam _ ↦ ?_
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ by rw [hρ ((i : ℕ) + 1) (by omega)]

/-- Congruence of `sonicGCoeff γ y_star ρ ω j` under agreement of $(\rho, \omega)$ up to $j$. -/
theorem sonicGCoeff_congr (γ y_star : ℝ) {ρ₁ ρ₂ ω₁ ω₂ : ℕ → ℝ} {j : ℕ}
    (h : ∀ k ≤ j, ρ₁ k = ρ₂ k ∧ ω₁ k = ω₂ k) :
    sonicGCoeff γ y_star ρ₁ ω₁ j = sonicGCoeff γ y_star ρ₂ ω₂ j := by
  have hωp : ∀ m ≤ j, cauchyProd2 ω₁ ω₁ m = cauchyProd2 ω₂ ω₂ m := fun m hm ↦
    cauchyProd2_congr (fun k hk ↦ (h k (hk.trans hm)).2) (fun k hk ↦ (h k (hk.trans hm)).2)
  have hsh : ∀ s, shiftCoeff (cauchyProd2 ω₁ ω₁) s j = shiftCoeff (cauchyProd2 ω₂ ω₂) s j := by
    intro s; rw [shiftCoeff_def, shiftCoeff_def]; split_ifs
    · exact hωp (j - s) (Nat.sub_le j s)
    · rfl
  rw [sonicGCoeff_def, sonicGCoeff_def, faaDiBrunoP_congr γ (fun k hk ↦ (h k hk).1),
    hωp j le_rfl, hsh 1, hsh 2]

private lemma hasFPowerSeriesAt_const_mul_ofScalars (c : ℝ) {f : ℝ → ℝ} {a : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star) :
    HasFPowerSeriesAt (fun y ↦ c * f y)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ c * a n) y_star := by
  have h := hf.const_smul (c := c)
  rw [← FormalMultilinearSeries.ofScalars_smul] at h; exact h

private lemma hasFPowerSeriesAt_add_ofScalars {f g : ℝ → ℝ} {a b : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ b) y_star) :
    HasFPowerSeriesAt (fun y ↦ f y + g y)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ a n + b n) y_star := by
  have h := hf.add hg
  rw [← FormalMultilinearSeries.ofScalars_add] at h; exact h

private lemma hasFPowerSeriesAt_sub_ofScalars {f g : ℝ → ℝ} {a b : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ b) y_star) :
    HasFPowerSeriesAt (fun y ↦ f y - g y)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ a n - b n) y_star := by
  have h := hasFPowerSeriesAt_add_ofScalars hf (hasFPowerSeriesAt_const_mul_ofScalars (-1) hg)
  have hfun : (fun y ↦ f y + -1 * g y) = fun y ↦ f y - g y := by ext y; ring
  have hser : (fun n ↦ a n + -1 * b n) = fun n ↦ a n - b n := by ext n; ring
  rwa [hfun, hser] at h

/-- Scalar power-series expansion of $y \mapsto G(y, f(y), g(y))$ around $y_*$ via `sonicGCoeff`
when $f$ has scalar series $\rho$ with $\rho_0 > 0$ and $g$ has scalar series $\omega$. -/
theorem hasFPowerSeriesAt_epG_sonicGCoeff {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {y_star : ℝ} (γ : ℝ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star) (hρ0 : 0 < ρ 0) :
    HasFPowerSeriesAt (fun y ↦ epG γ y (f y) (g y))
      (FormalMultilinearSeries.ofScalars ℝ (sonicGCoeff γ y_star ρ ω)) y_star := by
  have hsub := hasFPowerSeriesAt_sub_ofScalars
    (hasFPowerSeriesAt_const_mul_ofScalars γ (hasFPowerSeriesAt_rpow_faaDiBrunoP γ hf hρ0))
    (hasFPowerSeriesAt_sq_mul_ofScalars (hasFPowerSeriesAt_mul_ofScalars hg hg))
  have hfun : (fun y ↦ γ * f y ^ (γ - 1) - y ^ 2 * (g y * g y)) =
      fun y ↦ epG γ y (f y) (g y) := by ext y; rw [epG_def]; ring
  have hser : (fun n ↦ γ * faaDiBrunoP γ ρ n -
        (y_star ^ 2 * cauchyProd2 ω ω n + 2 * y_star * shiftCoeff (cauchyProd2 ω ω) 1 n +
          shiftCoeff (cauchyProd2 ω ω) 2 n)) = sonicGCoeff γ y_star ρ ω := by
    ext n; rw [sonicGCoeff_def]; ring
  rwa [hfun, hser] at hsub

/-- Left-hand side of the $N$-th formal density power-series relation (`\label{eq:coefficients1}`).
-/
def epCoeffLHS1 (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  cauchyProd2 (fun k ↦ ((k : ℝ) + 1) * ρ (k + 1)) (sonicGCoeff γ y_star ρ ω) N

theorem epCoeffLHS1_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    epCoeffLHS1 γ y_star ρ ω N =
      cauchyProd2 (fun k ↦ ((k : ℝ) + 1) * ρ (k + 1)) (sonicGCoeff γ y_star ρ ω) N := rfl

/-- Right-hand side of the $N$-th formal density power-series relation
(`\label{eq:coefficients1}`). -/
def epCoeffRHS1 (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  (γ - 1) * (2 - γ) * (y_star * ρ N + shiftCoeff ρ 1 N) +
    (γ - 1) * (y_star * cauchyProd2 ρ ω N + shiftCoeff (cauchyProd2 ρ ω) 1 N) -
    4 * π / (4 - 3 * γ) * (y_star * cauchyProd3 ρ ρ ω N + shiftCoeff (cauchyProd3 ρ ρ ω) 1 N) +
    2 * (y_star * cauchyProd3 ρ ω ω N + shiftCoeff (cauchyProd3 ρ ω ω) 1 N)

theorem epCoeffRHS1_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    epCoeffRHS1 γ y_star ρ ω N =
      (γ - 1) * (2 - γ) * (y_star * ρ N + shiftCoeff ρ 1 N) +
        (γ - 1) * (y_star * cauchyProd2 ρ ω N + shiftCoeff (cauchyProd2 ρ ω) 1 N) -
        4 * π / (4 - 3 * γ) *
          (y_star * cauchyProd3 ρ ρ ω N + shiftCoeff (cauchyProd3 ρ ρ ω) 1 N) +
        2 * (y_star * cauchyProd3 ρ ω ω N + shiftCoeff (cauchyProd3 ρ ω ω) 1 N) := rfl

/-- The $N$-th formal density power-series coefficient equation (`\label{eq:coefficients1}`). -/
def epCoeffEq1 (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : Prop :=
  epCoeffLHS1 γ y_star ρ ω N = epCoeffRHS1 γ y_star ρ ω N

@[simp, grind =]
theorem epCoeffEq1_iff {γ y_star : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ} :
    epCoeffEq1 γ y_star ρ ω N ↔ epCoeffLHS1 γ y_star ρ ω N = epCoeffRHS1 γ y_star ρ ω N := Iff.rfl

/-- Left-hand side of the $N$-th formal relative-velocity power-series relation
(`\label{eq:coefficients2}`). -/
def epCoeffLHS2 (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  cauchyProd2 (fun k ↦ ((k : ℝ) + 1) * ω (k + 1)) (sonicGCoeff γ y_star ρ ω) N

theorem epCoeffLHS2_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    epCoeffLHS2 γ y_star ρ ω N =
      cauchyProd2 (fun k ↦ ((k : ℝ) + 1) * ω (k + 1)) (sonicGCoeff γ y_star ρ ω) N := rfl

/-- Right-hand side of the $N$-th formal relative-velocity power-series relation
(`\label{eq:coefficients2}`). -/
def epCoeffRHS2 (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : ℝ :=
  (4 - 3 * γ) / y_star *
      cauchyProd2 (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k) (sonicGCoeff γ y_star ρ ω) N -
    3 / y_star *
      cauchyProd3 ω (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k) (sonicGCoeff γ y_star ρ ω) N -
    (γ - 1) * (2 - γ) * (y_star * ω N + shiftCoeff ω 1 N) -
    (γ - 1) * (y_star * cauchyProd2 ω ω N + shiftCoeff (cauchyProd2 ω ω) 1 N) +
    4 * π / (4 - 3 * γ) * (y_star * cauchyProd3 ρ ω ω N + shiftCoeff (cauchyProd3 ρ ω ω) 1 N) -
    2 * (y_star * cauchyProd3 ω ω ω N + shiftCoeff (cauchyProd3 ω ω ω) 1 N)

theorem epCoeffRHS2_def (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) :
    epCoeffRHS2 γ y_star ρ ω N =
      (4 - 3 * γ) / y_star *
          cauchyProd2 (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k) (sonicGCoeff γ y_star ρ ω) N -
        3 / y_star *
          cauchyProd3 ω (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k) (sonicGCoeff γ y_star ρ ω) N -
        (γ - 1) * (2 - γ) * (y_star * ω N + shiftCoeff ω 1 N) -
        (γ - 1) * (y_star * cauchyProd2 ω ω N + shiftCoeff (cauchyProd2 ω ω) 1 N) +
        4 * π / (4 - 3 * γ) *
          (y_star * cauchyProd3 ρ ω ω N + shiftCoeff (cauchyProd3 ρ ω ω) 1 N) -
        2 * (y_star * cauchyProd3 ω ω ω N + shiftCoeff (cauchyProd3 ω ω ω) 1 N) := rfl

/-- The $N$-th formal relative-velocity power-series coefficient equation
(`\label{eq:coefficients2}`). -/
def epCoeffEq2 (γ y_star : ℝ) (ρ ω : ℕ → ℝ) (N : ℕ) : Prop :=
  epCoeffLHS2 γ y_star ρ ω N = epCoeffRHS2 γ y_star ρ ω N

@[simp, grind =]
theorem epCoeffEq2_iff {γ y_star : ℝ} {ρ ω : ℕ → ℝ} {N : ℕ} :
    epCoeffEq2 γ y_star ρ ω N ↔ epCoeffLHS2 γ y_star ρ ω N = epCoeffRHS2 γ y_star ρ ω N := Iff.rfl

private lemma hasFPowerSeriesAt_epCoeffLHS1 {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {y_star : ℝ} (γ : ℝ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star) (hρ0 : 0 < ρ 0) :
    HasFPowerSeriesAt (fun y ↦ epG γ y (f y) (g y) * deriv f y)
      (FormalMultilinearSeries.ofScalars ℝ (epCoeffLHS1 γ y_star ρ ω)) y_star := by
  have h := hasFPowerSeriesAt_mul_ofScalars (hasFPowerSeriesAt_deriv_ofScalars hf)
    (hasFPowerSeriesAt_epG_sonicGCoeff γ hf hg hρ0)
  have hfun : (fun y ↦ deriv f y * epG γ y (f y) (g y)) =
      fun y ↦ epG γ y (f y) (g y) * deriv f y := by ext y; ring
  rwa [hfun, ← funext (epCoeffLHS1_def γ y_star ρ ω)] at h

private lemma hasFPowerSeriesAt_epCoeffRHS1 {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {y_star : ℝ} (γ : ℝ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star) :
    HasFPowerSeriesAt (fun y ↦ epRhoClearedRHS γ y (f y) (g y))
      (FormalMultilinearSeries.ofScalars ℝ (epCoeffRHS1 γ y_star ρ ω)) y_star := by
  have h := hasFPowerSeriesAt_add_ofScalars (hasFPowerSeriesAt_sub_ofScalars
    (hasFPowerSeriesAt_add_ofScalars
      (hasFPowerSeriesAt_const_mul_ofScalars ((γ - 1) * (2 - γ))
        (hasFPowerSeriesAt_id_mul_ofScalars hf))
      (hasFPowerSeriesAt_const_mul_ofScalars (γ - 1)
        (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul_ofScalars hf hg))))
    (hasFPowerSeriesAt_const_mul_ofScalars (4 * π / (4 - 3 * γ))
      (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul3_ofScalars hf hf hg))))
    (hasFPowerSeriesAt_const_mul_ofScalars 2
      (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul3_ofScalars hf hg hg)))
  have hfun : (fun y ↦ ((γ - 1) * (2 - γ) * (y * f y) + (γ - 1) * (y * (f y * g y)) -
        4 * π / (4 - 3 * γ) * (y * (f y * f y * g y))) + 2 * (y * (f y * g y * g y))) =
      fun y ↦ epRhoClearedRHS γ y (f y) (g y) := by ext y; rw [epRhoClearedRHS_def, epH_def]; ring
  rwa [hfun, ← funext (epCoeffRHS1_def γ y_star ρ ω)] at h

private lemma hasFPowerSeriesAt_epCoeffLHS2 {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {y_star : ℝ} (γ : ℝ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star) (hρ0 : 0 < ρ 0) :
    HasFPowerSeriesAt (fun y ↦ epG γ y (f y) (g y) * deriv g y)
      (FormalMultilinearSeries.ofScalars ℝ (epCoeffLHS2 γ y_star ρ ω)) y_star := by
  have h := hasFPowerSeriesAt_mul_ofScalars (hasFPowerSeriesAt_deriv_ofScalars hg)
    (hasFPowerSeriesAt_epG_sonicGCoeff γ hf hg hρ0)
  have hfun : (fun y ↦ deriv g y * epG γ y (f y) (g y)) =
      fun y ↦ epG γ y (f y) (g y) * deriv g y := by ext y; ring
  rwa [hfun, ← funext (epCoeffLHS2_def γ y_star ρ ω)] at h

private lemma hasFPowerSeriesAt_epCoeffRHS2 {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {y_star : ℝ} (γ : ℝ)
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star)
    (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) :
    HasFPowerSeriesAt (fun y ↦ y⁻¹ * epOmegaClearedRHS γ y (f y) (g y))
      (FormalMultilinearSeries.ofScalars ℝ (epCoeffRHS2 γ y_star ρ ω)) y_star := by
  have hinv_scaled : HasFPowerSeriesAt (fun y : ℝ ↦ y_star * y⁻¹)
      (FormalMultilinearSeries.ofScalars ℝ fun k ↦ (-1 : ℝ) ^ k / y_star ^ k) y_star := by
    have h := hasFPowerSeriesAt_const_mul_ofScalars y_star (hasFPowerSeriesAt_inv_ofScalars hy)
    have hser : (fun k ↦ y_star * ((-1 : ℝ) ^ k / y_star ^ (k + 1))) =
        fun k ↦ (-1 : ℝ) ^ k / y_star ^ k := by ext k; rw [pow_succ']; field_simp [hy]
    rwa [hser] at h
  have hG := hasFPowerSeriesAt_epG_sonicGCoeff γ hf hg hρ0
  have h := hasFPowerSeriesAt_sub_ofScalars (hasFPowerSeriesAt_add_ofScalars
    (hasFPowerSeriesAt_sub_ofScalars (hasFPowerSeriesAt_sub_ofScalars
      (hasFPowerSeriesAt_sub_ofScalars
        (hasFPowerSeriesAt_const_mul_ofScalars ((4 - 3 * γ) / y_star)
          (hasFPowerSeriesAt_mul_ofScalars hinv_scaled hG))
        (hasFPowerSeriesAt_const_mul_ofScalars (3 / y_star)
          (hasFPowerSeriesAt_mul3_ofScalars hg hinv_scaled hG)))
      (hasFPowerSeriesAt_const_mul_ofScalars ((γ - 1) * (2 - γ))
        (hasFPowerSeriesAt_id_mul_ofScalars hg)))
      (hasFPowerSeriesAt_const_mul_ofScalars (γ - 1)
        (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul_ofScalars hg hg))))
    (hasFPowerSeriesAt_const_mul_ofScalars (4 * π / (4 - 3 * γ))
      (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul3_ofScalars hf hg hg))))
    (hasFPowerSeriesAt_const_mul_ofScalars 2
      (hasFPowerSeriesAt_id_mul_ofScalars (hasFPowerSeriesAt_mul3_ofScalars hg hg hg)))
  have hcongr : (fun y ↦ (((4 - 3 * γ) / y_star * (y_star * y⁻¹ * epG γ y (f y) (g y)) -
      3 / y_star * (g y * (y_star * y⁻¹) * epG γ y (f y) (g y)) -
      (γ - 1) * (2 - γ) * (y * g y) - (γ - 1) * (y * (g y * g y))) +
      4 * π / (4 - 3 * γ) * (y * (f y * g y * g y))) - 2 * (y * (g y * g y * g y))) =ᶠ[𝓝 y_star]
      fun y ↦ y⁻¹ * epOmegaClearedRHS γ y (f y) (g y) := by
    filter_upwards [eventually_ne_nhds hy] with y hy'
    rw [epOmegaClearedRHS_def, epH_def]; field_simp [hy, hy']; ring
  have hser :
      (fun n ↦ (4 - 3 * γ) / y_star * cauchyProd2 (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k)
          (sonicGCoeff γ y_star ρ ω) n -
        3 / y_star * cauchyProd3 ω (fun k ↦ (-1 : ℝ) ^ k / y_star ^ k)
          (sonicGCoeff γ y_star ρ ω) n -
        (γ - 1) * (2 - γ) * (y_star * ω n + shiftCoeff ω 1 n) -
        (γ - 1) * (y_star * cauchyProd2 ω ω n + shiftCoeff (cauchyProd2 ω ω) 1 n) +
        4 * π / (4 - 3 * γ) * (y_star * cauchyProd3 ρ ω ω n +
          shiftCoeff (cauchyProd3 ρ ω ω) 1 n) -
        2 * (y_star * cauchyProd3 ω ω ω n + shiftCoeff (cauchyProd3 ω ω ω) 1 n)) =
      epCoeffRHS2 γ y_star ρ ω :=
    funext fun n ↦ (epCoeffRHS2_def γ y_star ρ ω n).symm
  rw [hser] at h
  exact h.congr hcongr

private lemma eventuallyEq_of_hasFPowerSeriesAt {F G : ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ ℝ ℝ} {y_star : ℝ}
    (hF : HasFPowerSeriesAt F p y_star) (hG : HasFPowerSeriesAt G p y_star) :
    F =ᶠ[𝓝 y_star] G :=
  (hasFPowerSeriesAt_iff'.mp hF).mp ((hasFPowerSeriesAt_iff'.mp hG).mono fun _ h2 h1 ↦ h1.unique h2)

private lemma eval_center_of_hasFPowerSeriesAt {f : ℝ → ℝ} {a : ℕ → ℝ} {y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ a) y_star) :
    f y_star = a 0 := by
  have h1 := (hasFPowerSeriesAt_iff'.mp hf).self_of_nhds
  have h2 : HasSum (fun n ↦ (y_star - y_star) ^ n •
      (FormalMultilinearSeries.ofScalars ℝ a).coeff n) (a 0) := by
    convert hasSum_single 0 (fun n hn ↦ ?_) using 1
    · simp
    · simp [sub_self, zero_pow hn]
  exact h1.unique h2

/-- **Forward real-analytic ODE bridge** (`\label{eq:coefficients1}`, `\label{eq:coefficients2}`):
if $f$ and $g$ have scalar power series $\rho$ and $\omega$ around $y_* \ne 0$ with $\rho_0 > 0$
and satisfy the cleared-denominator Euler-Poisson ODE in a neighborhood of $y_*$, then all formal
power-series coefficient equations hold for every $N \in \mathbb{N}$. -/
theorem epCoeffEq_of_eventually_clearedODE {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {γ y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star)
    (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0)
    (hode1 : ∀ᶠ y in 𝓝 y_star, epG γ y (f y) (g y) * deriv f y = epRhoClearedRHS γ y (f y) (g y))
    (hode2 : ∀ᶠ y in 𝓝 y_star,
      y * epG γ y (f y) (g y) * deriv g y = epOmegaClearedRHS γ y (f y) (g y)) :
    ∀ N : ℕ, epCoeffEq1 γ y_star ρ ω N ∧ epCoeffEq2 γ y_star ρ ω N := by
  have heq1 : epCoeffLHS1 γ y_star ρ ω = epCoeffRHS1 γ y_star ρ ω :=
    FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
      ((hasFPowerSeriesAt_epCoeffLHS1 γ hf hg hρ0).eq_formalMultilinearSeries_of_eventually
        (hasFPowerSeriesAt_epCoeffRHS1 γ hf hg) hode1)
  have hode2' : ∀ᶠ y in 𝓝 y_star,
      epG γ y (f y) (g y) * deriv g y = y⁻¹ * epOmegaClearedRHS γ y (f y) (g y) := by
    filter_upwards [hode2, eventually_ne_nhds hy] with y h2 hy'
    rw [← h2]; field_simp [hy']
  have heq2 : epCoeffLHS2 γ y_star ρ ω = epCoeffRHS2 γ y_star ρ ω :=
    FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ
      ((hasFPowerSeriesAt_epCoeffLHS2 γ hf hg hρ0).eq_formalMultilinearSeries_of_eventually
        (hasFPowerSeriesAt_epCoeffRHS2 γ hf hg hy hρ0) hode2')
  exact fun N ↦ ⟨congrFun heq1 N, congrFun heq2 N⟩

/-- **Converse local real-analytic ODE bridge**: if $f$ and $g$ have scalar power series $\rho$ and
$\omega$ around $y_* \ne 0$ with $\rho_0 > 0$ and satisfy `epCoeffEq1` and `epCoeffEq2` for all
$N \in \mathbb{N}$, then $(f, g)$ solves the cleared-denominator Euler-Poisson equations on a
neighborhood of $y_*$. -/
theorem eventually_clearedODE_of_epCoeffEq {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {γ y_star : ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star)
    (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0)
    (hcoeff : ∀ N : ℕ, epCoeffEq1 γ y_star ρ ω N ∧ epCoeffEq2 γ y_star ρ ω N) :
    ∀ᶠ y in 𝓝 y_star,
      epG γ y (f y) (g y) * deriv f y = epRhoClearedRHS γ y (f y) (g y) ∧
      y * epG γ y (f y) (g y) * deriv g y = epOmegaClearedRHS γ y (f y) (g y) := by
  have hev1 := eventuallyEq_of_hasFPowerSeriesAt (hasFPowerSeriesAt_epCoeffLHS1 γ hf hg hρ0)
    ((funext fun N ↦ (hcoeff N).1) ▸ hasFPowerSeriesAt_epCoeffRHS1 γ hf hg)
  have hev2 := eventuallyEq_of_hasFPowerSeriesAt (hasFPowerSeriesAt_epCoeffLHS2 γ hf hg hρ0)
    ((funext fun N ↦ (hcoeff N).2) ▸ hasFPowerSeriesAt_epCoeffRHS2 γ hf hg hy hρ0)
  filter_upwards [hev1, hev2, eventually_ne_nhds hy] with y h1 h2 hy'
  exact ⟨h1, by rw [mul_assoc, h2, mul_inv_cancel_left₀ hy']⟩

private lemma analyticAt_rpow_of_analyticAt_pos {f : ℝ → ℝ} {y : ℝ} (γ : ℝ)
    (hf : AnalyticAt ℝ f y) (hfy : 0 < f y) :
    AnalyticAt ℝ (fun x ↦ f x ^ (γ - 1)) y := by
  have hsh : AnalyticAt ℝ (fun x ↦ (f x - f y) * (f y)⁻¹) y :=
    (hf.sub analyticAt_const).mul analyticAt_const
  have hcomp : AnalyticAt ℝ (fun x ↦ (1 + (f x - f y) * (f y)⁻¹) ^ (γ - 1)) y :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := γ - 1)).analyticAt.comp_of_eq hsh (by simp)
  refine ((analyticAt_const (v := f y ^ (γ - 1))).mul hcomp).congr ?_
  filter_upwards [hf.continuousAt.eventually (lt_mem_nhds hfy)] with x hfx
  have h1 : f y * (1 + (f x - f y) * (f y)⁻¹) = f x := by field_simp [hfy.ne']; ring
  have hnn : 0 ≤ 1 + (f x - f y) * (f y)⁻¹ := ((mul_pos_iff_of_pos_left hfy).mp (by rwa [h1])).le
  simp only [Pi.mul_apply]; rw [← Real.mul_rpow hfy.le hnn, h1]

/-- **Global real-analytic upgrade**: if $I \subseteq \mathbb{R}$ is preconnected (for instance any
open interval `Set.Ioo a b`), $y_* \in I$ with $y_* \ne 0$, $f$ and $g$ are real-analytic on $I$
with $f > 0$ on $I$, $f$ and $g$ have scalar power series $\rho$ and $\omega$ at $y_*$, and all
formal coefficient equations `epCoeffEq1` and `epCoeffEq2` hold, then $(f, g)$ solves
`IsClearedEulerPoissonSolOn γ I f g` globally on $I$. -/
theorem isClearedEulerPoissonSolOn_of_epCoeffEq {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {γ y_star : ℝ}
    {I : Set ℝ} (hI : IsPreconnected I) (hy_mem : y_star ∈ I)
    (hf_an : AnalyticOnNhd ℝ f I) (hg_an : AnalyticOnNhd ℝ g I)
    (hf_pos : ∀ y ∈ I, 0 < f y)
    (hf_ser : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg_ser : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star)
    (hy : y_star ≠ 0)
    (hcoeff : ∀ N : ℕ, epCoeffEq1 γ y_star ρ ω N ∧ epCoeffEq2 γ y_star ρ ω N) :
    IsClearedEulerPoissonSolOn γ I f g := by
  have hρ0 : 0 < ρ 0 := eval_center_of_hasFPowerSeriesAt hf_ser ▸ hf_pos y_star hy_mem
  have hloc := eventually_clearedODE_of_epCoeffEq hf_ser hg_ser hy hρ0 hcoeff
  have hG_an : AnalyticOnNhd ℝ (fun y ↦ epG γ y (f y) (g y)) I := fun y hyI ↦
    ((analyticAt_const.mul (analyticAt_rpow_of_analyticAt_pos γ (hf_an y hyI)
      (hf_pos y hyI))).sub ((analyticAt_id.pow 2).mul ((hg_an y hyI).pow 2))).congr
      (Eventually.of_forall fun x ↦ (epG_def γ x (f x) (g x)).symm)
  have hH_an : AnalyticOnNhd ℝ (fun y ↦ epH γ (f y) (g y)) I := fun y hyI ↦
    ((((analyticAt_const.mul ((hg_an y hyI).pow 2)).add
      (analyticAt_const.mul (hg_an y hyI))).add analyticAt_const).sub
      ((analyticAt_const.mul (hf_an y hyI)).mul (hg_an y hyI))).congr
      (Eventually.of_forall fun x ↦ (epH_def γ (f x) (g x)).symm)
  have hL1_an : AnalyticOnNhd ℝ (fun y ↦ epG γ y (f y) (g y) * deriv f y) I :=
    fun y hyI ↦ (hG_an y hyI).mul (hf_an y hyI).deriv
  have hR1_an : AnalyticOnNhd ℝ (fun y ↦ epRhoClearedRHS γ y (f y) (g y)) I :=
    fun y hyI ↦ ((analyticAt_id.mul (hf_an y hyI)).mul (hH_an y hyI)).congr
      (Eventually.of_forall fun x ↦ (epRhoClearedRHS_def γ x (f x) (g x)).symm)
  have hL2_an : AnalyticOnNhd ℝ (fun y ↦ y * epG γ y (f y) (g y) * deriv g y) I :=
    fun y hyI ↦ (analyticAt_id.mul (hG_an y hyI)).mul (hg_an y hyI).deriv
  have hR2_an : AnalyticOnNhd ℝ (fun y ↦ epOmegaClearedRHS γ y (f y) (g y)) I :=
    fun y hyI ↦ (((analyticAt_const.sub (analyticAt_const.mul (hg_an y hyI))).mul
      (hG_an y hyI)).sub (((analyticAt_id.pow 2).mul (hg_an y hyI)).mul (hH_an y hyI))).congr
      (Eventually.of_forall fun x ↦ (epOmegaClearedRHS_def γ x (f x) (g x)).symm)
  have heq1 := hL1_an.eqOn_of_preconnected_of_eventuallyEq hR1_an hI hy_mem
    (hloc.mono fun _ h ↦ h.1)
  have heq2 := hL2_an.eqOn_of_preconnected_of_eventuallyEq hR2_an hI hy_mem
    (hloc.mono fun _ h ↦ h.2)
  rw [isClearedEulerPoissonSolOn_def]
  exact ⟨fun y hyI ↦ (hf_an y hyI).contDiffAt.contDiffWithinAt,
    fun y hyI ↦ (hg_an y hyI).contDiffAt.contDiffWithinAt,
    fun y hyI ↦ ⟨hf_pos y hyI, deriv f y, deriv g y,
      (hf_an y hyI).differentiableAt.hasDerivAt.hasDerivWithinAt,
      (hg_an y hyI).differentiableAt.hasDerivAt.hasDerivWithinAt, heq1 hyI, heq2 hyI⟩⟩

end SonicGCoeffAndEquations

/-! ### 2. Order $N = 0$ and First-Order $N = 1$ Sonic System (`\label{lemma:rho1om1}`) -/

section ZeroAndFirstOrder

@[simp, grind =]
theorem epCoeffLHS1_zero (γ y_star : ℝ) (ρ ω : ℕ → ℝ) :
    epCoeffLHS1 γ y_star ρ ω 0 = ρ 1 * epG γ y_star (ρ 0) (ω 0) := by
  rw [epCoeffLHS1_def, cauchyProd2_zero, sonicGCoeff_zero]; ring

@[simp, grind =]
theorem epCoeffRHS1_zero (γ y_star : ℝ) (ρ ω : ℕ → ℝ) :
    epCoeffRHS1 γ y_star ρ ω 0 = y_star * ρ 0 * epH γ (ρ 0) (ω 0) := by
  simp only [epCoeffRHS1_def, shiftCoeff_of_lt _ Nat.zero_lt_one,
    cauchyProd2_zero, cauchyProd3_zero, epH_def]; ring

@[simp, grind =]
theorem epCoeffLHS2_zero (γ y_star : ℝ) (ρ ω : ℕ → ℝ) :
    epCoeffLHS2 γ y_star ρ ω 0 = ω 1 * epG γ y_star (ρ 0) (ω 0) := by
  rw [epCoeffLHS2_def, cauchyProd2_zero, sonicGCoeff_zero]; ring

@[simp, grind =]
theorem epCoeffRHS2_zero (γ y_star : ℝ) (ρ ω : ℕ → ℝ) :
    epCoeffRHS2 γ y_star ρ ω 0 =
      (4 - 3 * γ - 3 * ω 0) / y_star * epG γ y_star (ρ 0) (ω 0) -
        y_star * ω 0 * epH γ (ρ 0) (ω 0) := by
  simp only [epCoeffRHS2_def, shiftCoeff_of_lt _ Nat.zero_lt_one,
    cauchyProd2_zero, cauchyProd3_zero, sonicGCoeff_zero, epH_def]; ring

/-- At any sonic pair satisfying $G(y_*, \rho_0, \omega_0) = 0$ and $h(\rho_0, \omega_0) = 0$, the
zeroth-order density relation `epCoeffEq1 γ y_star ρ ω 0` holds identically. -/
theorem epCoeffEq1_zero_of_sonic {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffEq1 γ y_star ρ ω 0 := by
  rw [epCoeffEq1_iff, epCoeffLHS1_zero, epCoeffRHS1_zero, hG, hH]; ring

/-- At any sonic pair satisfying $G(y_*, \rho_0, \omega_0) = 0$ and $h(\rho_0, \omega_0) = 0$, the
zeroth-order velocity relation `epCoeffEq2 γ y_star ρ ω 0` holds identically. -/
theorem epCoeffEq2_zero_of_sonic {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffEq2 γ y_star ρ ω 0 := by
  rw [epCoeffEq2_iff, epCoeffLHS2_zero, epCoeffRHS2_zero, hG, hH]; ring

/-- Sonic elimination identity $\gamma \rho_0^{\gamma - 2} = y_*^2 \omega_0^2 / \rho_0$ when
$\rho_0 > 0$ and $G(y_*, \rho_0, \omega_0) = 0$. -/
theorem gamma_mul_rpow_sub_two_of_sonic {γ y_star ρ₀ ω₀ : ℝ}
    (hρ0 : 0 < ρ₀) (hG : epG γ y_star ρ₀ ω₀ = 0) :
    γ * ρ₀ ^ (γ - 2) = y_star ^ 2 * ω₀ ^ 2 / ρ₀ := by
  rw [epG_def, sub_eq_zero, show γ - 1 = (γ - 2) + 1 by ring, Real.rpow_add_one hρ0.ne'] at hG
  rw [eq_div_iff hρ0.ne']; linarith

/-- Sonic elimination identity for $4\pi \rho_0 / (4 - 3\gamma)$ when $h(\rho_0, \omega_0) = 0$. -/
theorem four_pi_div_mul_rho0_of_epH {γ ρ₀ ω₀ : ℝ}
    (hγ : 4 - 3 * γ ≠ 0) (hω0 : ω₀ ≠ 0) (hH : epH γ ρ₀ ω₀ = 0) :
    4 * π / (4 - 3 * γ) * ρ₀ = (2 * ω₀ ^ 2 + (γ - 1) * ω₀ + (γ - 1) * (2 - γ)) / ω₀ := by
  rw [(epH_eq_zero_iff_eq_sonicDensityOfOmega (fun h ↦ hγ (by linarith)) hω0).mp hH,
    sonicDensityOfOmega_def]
  field_simp [hγ, hω0, Real.pi_ne_zero]

/-- Under $\rho_0 > 0$ and $G(y_*, \rho_0, \omega_0) = 0$, the first Taylor coefficient of $G$
factors as $y_* \cdot \mathrm{sonicDetCN}(\gamma, \omega_0, y_* \rho_1 / \rho_0, y_* \omega_1)$. -/
theorem sonicGCoeff_one_eq_sonicDetCN {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hρ0 : 0 < ρ 0) (hG : epG γ y_star (ρ 0) (ω 0) = 0) :
    sonicGCoeff γ y_star ρ ω 1 =
      y_star * sonicDetCN γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) := by
  rw [sonicGCoeff_one γ y_star ω hρ0, sonicDetCN_def,
    show γ * (γ - 1) * (ρ 0) ^ (γ - 2) * ρ 1 = (γ - 1) * (γ * (ρ 0) ^ (γ - 2)) * ρ 1 by ring,
    gamma_mul_rpow_sub_two_of_sonic hρ0 hG]
  field_simp [hρ0.ne']

/-- Exact first-order density residual identity: under the sonic constraints,
$\mathrm{epCoeffLHS1}_1 - \mathrm{epCoeffRHS1}_1 = \rho_0 \cdot \mathrm{sonicRho1Quad}$. -/
theorem epCoeffLHS1_sub_epCoeffRHS1_one {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hγ : 4 - 3 * γ ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffLHS1 γ y_star ρ ω 1 - epCoeffRHS1 γ y_star ρ ω 1 =
      ρ 0 * sonicRho1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) := by
  simp only [epCoeffLHS1_def, epCoeffRHS1_def, cauchyProd2_one, cauchyProd3_one, sonicGCoeff_zero,
    hG, mul_zero, add_zero, sonicGCoeff_one_eq_sonicDetCN hρ0 hG, sonicDetCN_def,
    shiftCoeff_of_le _ (le_refl 1), Nat.sub_self, cauchyProd2_zero, cauchyProd3_zero,
    sonicRho1Quad_def]
  rw [show 4 * π / (4 - 3 * γ) *
        (y_star * (ρ 0 * ρ 0 * ω 1 + ρ 0 * ρ 1 * ω 0 + ρ 1 * ρ 0 * ω 0) + ρ 0 * ρ 0 * ω 0) =
      (4 * π / (4 - 3 * γ) * ρ 0) * (y_star * (ρ 0 * ω 1 + 2 * ρ 1 * ω 0) + ρ 0 * ω 0) by ring,
    four_pi_div_mul_rho0_of_epH hγ hω0 hH]
  field_simp [hρ0.ne', hω0]; ring

/-- Exact equivalence at $N = 1$ between `epCoeffEq1` and `sonicRho1Quad = 0`
(`\label{eq:rho1quad}`). -/
theorem epCoeffEq1_one_iff {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hγ : 4 - 3 * γ ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffEq1 γ y_star ρ ω 1 ↔
      sonicRho1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 := by
  rw [epCoeffEq1_iff, ← sub_eq_zero, epCoeffLHS1_sub_epCoeffRHS1_one hγ hρ0 hω0 hG hH,
    mul_eq_zero, or_iff_right hρ0.ne']

/-- Exact first-order velocity residual identity: under the sonic constraints,
$\mathrm{epCoeffRHS2}_1 - \mathrm{epCoeffLHS2}_1 = \mathrm{sonicOm1Quad}$. -/
theorem epCoeffRHS2_sub_epCoeffLHS2_one {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hγ : 4 - 3 * γ ≠ 0) (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffRHS2 γ y_star ρ ω 1 - epCoeffLHS2 γ y_star ρ ω 1 =
      sonicOm1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) := by
  simp only [epCoeffLHS2_def, epCoeffRHS2_def, cauchyProd2_one, cauchyProd3_one, sonicGCoeff_zero,
    hG, mul_zero, add_zero, sonicGCoeff_one_eq_sonicDetCN hρ0 hG, sonicDetCN_def,
    shiftCoeff_of_le _ (le_refl 1), Nat.sub_self, cauchyProd2_zero, cauchyProd3_zero,
    sonicOm1Quad_def]
  have hρ1_rw : y_star * (ρ 0 * ω 0 * ω 1 + ρ 0 * ω 1 * ω 0 + ρ 1 * ω 0 * ω 0) +
        ρ 0 * ω 0 * ω 0 =
      ρ 0 * (2 * y_star * ω 0 * ω 1 + (y_star * ρ 1 / ρ 0) * (ω 0) ^ 2 + (ω 0) ^ 2) := by
    field_simp [hρ0.ne']; ring
  rw [hρ1_rw, ← mul_assoc (4 * π / (4 - 3 * γ)) (ρ 0), four_pi_div_mul_rho0_of_epH hγ hω0 hH]
  field_simp [hy, hρ0.ne', hω0]; ring

/-- Exact equivalence at $N = 1$ between `epCoeffEq2` and `sonicOm1Quad = 0`
(`\label{eq:om1quad}`). -/
theorem epCoeffEq2_one_iff {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hγ : 4 - 3 * γ ≠ 0) (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0) :
    epCoeffEq2 γ y_star ρ ω 1 ↔
      sonicOm1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 := by
  rw [epCoeffEq2_iff, eq_comm, ← sub_eq_zero,
    epCoeffRHS2_sub_epCoeffLHS2_one hγ hy hρ0 hω0 hG hH]

/-- Exact syzygy relating `sonicRho1Quad`, `sonicOm1Quad`, `sonicDetCN`, and `sonicRWLinear` for
$\omega_0 \ne 0$: $\omega_0 \cdot \mathrm{sonicRho1Quad} - \mathrm{sonicOm1Quad} =
\mathrm{sonicDetCN} \cdot \mathrm{sonicRWLinear}$. -/
theorem omega_mul_sonicRho1Quad_sub_sonicOm1Quad {γ ω₀ R W : ℝ} (hω₀ : ω₀ ≠ 0) :
    ω₀ * sonicRho1Quad γ ω₀ R W - sonicOm1Quad γ ω₀ R W =
      sonicDetCN γ ω₀ R W * sonicRWLinear γ ω₀ R W := by
  rw [sonicRho1Quad_def, sonicOm1Quad_def, sonicDetCN_def, sonicRWLinear_def]
  field_simp [hω₀]; ring

/-- Purely formal deduction of the full first-order sonic system (`\label{lemma:rho1om1}`) whenever
`sonicGCoeff γ y_star ρ ω 1 ≠ 0`. -/
theorem sonicFirstOrder_of_sonicGCoeff_one_ne_zero {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hγ : 4 - 3 * γ ≠ 0) (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0)
    (heq1 : epCoeffEq1 γ y_star ρ ω 1) (heq2 : epCoeffEq2 γ y_star ρ ω 1)
    (hG1 : sonicGCoeff γ y_star ρ ω 1 ≠ 0) :
    sonicRho1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 ∧
    sonicOm1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 ∧
    sonicRWLinear γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 := by
  have hRho := (epCoeffEq1_one_iff hγ hρ0 hω0 hG hH).mp heq1
  have hOm := (epCoeffEq2_one_iff hγ hy hρ0 hω0 hG hH).mp heq2
  have hcN : sonicDetCN γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) ≠ 0 := fun hc0 ↦
    hG1 (by rw [sonicGCoeff_one_eq_sonicDetCN hρ0 hG, hc0, mul_zero])
  have hsyz := omega_mul_sonicRho1Quad_sub_sonicOm1Quad (γ := γ)
    (R := y_star * ρ 1 / ρ 0) (W := y_star * ω 1) hω0
  rw [hRho, hOm, mul_zero, sub_self, eq_comm, mul_eq_zero] at hsyz
  exact ⟨hRho, hOm, hsyz.resolve_left hcN⟩

/-- Momentum conservation deduction of `sonicRWLinear = 0` (`\label{eq:RWlinear}`) for any pair
$(f, g)$ with scalar power series $(\rho, \omega)$ at $y_* \ne 0$ ($\rho_0 > 0$) solving the
non-sonic Euler-Poisson ODE on a set $S$ with `UniqueDiffOn ℝ S` and $y_* \in \overline{S}$. -/
theorem sonicRWLinear_eq_zero_of_isEulerPoissonSolOn {f g : ℝ → ℝ} {ρ ω : ℕ → ℝ} {γ y_star : ℝ}
    {S : Set ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star)
    (hg : HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star)
    (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) (hS : UniqueDiffOn ℝ S) (hcl : y_star ∈ closure S)
    (hsol : IsEulerPoissonSolOn γ S f g) :
    sonicRWLinear γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 := by
  have hf0 : f y_star = ρ 0 := eval_center_of_hasFPowerSeriesAt hf
  have hg0 : g y_star = ω 0 := eval_center_of_hasFPowerSeriesAt hg
  have hf1 : deriv f y_star = ρ 1 := by
    simpa using eval_center_of_hasFPowerSeriesAt (hasFPowerSeriesAt_deriv_ofScalars hf)
  have hg1 : deriv g y_star = ω 1 := by
    simpa using eval_center_of_hasFPowerSeriesAt (hasFPowerSeriesAt_deriv_ofScalars hg)
  obtain ⟨U, hU_nhds, hfU⟩ := hf.analyticAt.eventually_analyticAt.exists_mem
  obtain ⟨V, hV_nhds, hgU⟩ := hg.analyticAt.eventually_analyticAt.exists_mem
  have heq_on : ∀ᶠ y in 𝓝[S] y_star,
      deriv f y * g y + f y * deriv g y = (4 - 3 * γ - 3 * g y) / y * f y := by
    filter_upwards [nhdsWithin_le_nhds (Filter.inter_mem hU_nhds hV_nhds), self_mem_nhdsWithin]
      with y ⟨hyU, hyV⟩ hyS
    have hdf1 : HasDerivWithinAt (fun z ↦ f z * g z) (deriv f y * g y + f y * deriv g y) S y :=
      ((hfU y hyU).differentiableAt.hasDerivAt.mul
        (hgU y hyV).differentiableAt.hasDerivAt).hasDerivWithinAt
    rw [isEulerPoissonSolOn_def] at hsol
    rcases hsol.2.2 y hyS with ⟨_, hfy_pos, _, hdρ, hdω⟩
    have hdf2 : HasDerivWithinAt (fun z ↦ f z * g z) ((4 - 3 * γ - 3 * g y) / y * f y) S y := by
      refine (hdρ.mul hdω).congr_deriv ?_
      rw [epRhoRHS_def, epOmegaRHS_def]; field_simp [hfy_pos.ne']; ring
    rw [← hdf1.derivWithin (hS y hyS), hdf2.derivWithin (hS y hyS)]
  have hlim1 : Tendsto (fun y ↦ deriv f y * g y + f y * deriv g y) (𝓝[S] y_star)
      (𝓝 (ρ 1 * ω 0 + ρ 0 * ω 1)) := by
    rw [← hf0, ← hg0, ← hf1, ← hg1]
    exact ((hf.analyticAt.deriv.continuousAt.mul hg.analyticAt.continuousAt).add
      (hf.analyticAt.continuousAt.mul hg.analyticAt.deriv.continuousAt)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hlim2 : Tendsto (fun y ↦ (4 - 3 * γ - 3 * g y) / y * f y) (𝓝[S] y_star)
      (𝓝 ((4 - 3 * γ - 3 * ω 0) / y_star * ρ 0)) := by
    rw [← hf0, ← hg0]
    exact (((continuousAt_const.sub (continuousAt_const.mul hg.analyticAt.continuousAt)).div
      continuousAt_id hy).mul hf.analyticAt.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  have hneBot : (𝓝[S] y_star).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have hid := tendsto_nhds_unique (hlim1.congr' heq_on) hlim2
  rw [sonicRWLinear_def]
  have hmul : (y_star * ρ 1 / ρ 0) * ω 0 + y_star * ω 1 - (4 - 3 * γ - 3 * ω 0) =
      y_star / ρ 0 * (ρ 1 * ω 0 + ρ 0 * ω 1 - (4 - 3 * γ - 3 * ω 0) / y_star * ρ 0) := by
    field_simp [hy, hρ0.ne']
  rw [hmul, hid, sub_self, mul_zero]

/-- **First-order sonic Taylor theorem** (`\label{lemma:rho1om1}`): if `epCoeffEq1 ... 1` and
`epCoeffEq2 ... 1` hold at a sonic pair $(y_*, \rho_0, \omega_0)$ and either
`sonicGCoeff γ y_star ρ ω 1 ≠ 0` or $(\rho, \omega)$ is the Taylor expansion at $y_*$ of a
non-sonic Euler-Poisson solution on a set $S$ with `UniqueDiffOn ℝ S` and $y_* \in \overline{S}$,
then $(R, W) = (y_* \rho_1 / \rho_0, y_* \omega_1)$ solves the full three-equation algebraic system
`sonicRho1Quad = 0 ∧ sonicOm1Quad = 0 ∧ sonicRWLinear = 0`. -/
theorem lemma_rho1_om1 {γ y_star : ℝ} {ρ ω : ℕ → ℝ}
    (hγ : 4 - 3 * γ ≠ 0) (hy : y_star ≠ 0) (hρ0 : 0 < ρ 0) (hω0 : ω 0 ≠ 0)
    (hG : epG γ y_star (ρ 0) (ω 0) = 0) (hH : epH γ (ρ 0) (ω 0) = 0)
    (heq1 : epCoeffEq1 γ y_star ρ ω 1) (heq2 : epCoeffEq2 γ y_star ρ ω 1)
    (hextra : sonicGCoeff γ y_star ρ ω 1 ≠ 0 ∨
      ∃ (S : Set ℝ) (f g : ℝ → ℝ),
        UniqueDiffOn ℝ S ∧ y_star ∈ closure S ∧
        HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ ρ) y_star ∧
        HasFPowerSeriesAt g (FormalMultilinearSeries.ofScalars ℝ ω) y_star ∧
        IsEulerPoissonSolOn γ S f g) :
    sonicRho1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 ∧
    sonicOm1Quad γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 ∧
    sonicRWLinear γ (ω 0) (y_star * ρ 1 / ρ 0) (y_star * ω 1) = 0 := by
  rcases hextra with hG1 | ⟨S, f, g, hS, hcl, hf, hg, hsol⟩
  · exact sonicFirstOrder_of_sonicGCoeff_one_ne_zero hγ hy hρ0 hω0 hG hH heq1 heq2 hG1
  · exact ⟨(epCoeffEq1_one_iff hγ hρ0 hω0 hG hH).mp heq1,
      (epCoeffEq2_one_iff hγ hy hρ0 hω0 hG hH).mp heq2,
      sonicRWLinear_eq_zero_of_isEulerPoissonSolOn hf hg hy hρ0 hS hcl hsol⟩

/-- Scalar power-series representation of a constant function $y \mapsto c$ around $y_*$. -/
theorem hasFPowerSeriesAt_const_ofScalars (c y_star : ℝ) :
    HasFPowerSeriesAt (fun _ : ℝ ↦ c)
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ if n = 0 then c else 0) y_star := by
  rw [hasFPowerSeriesAt_iff']
  refine Eventually.of_forall fun z ↦ ?_
  convert hasSum_single 0 (fun n hn ↦ ?_) using 1
  · simp
  · simp [hn]

/-- Concrete positive and negative witnesses for `epCoeffEq1` and `epCoeffEq2` at $\gamma = 7/6$:
the constant Friedman Taylor sequence at $y_F(7/6)$ satisfies both equations for all
$N \in \mathbb{N}$, while the constant non-sonic pair $(1, 0)$ at $y_* = 1$ refutes both at
$N = 0$. -/
theorem witness_epCoeffEq :
    let y_star := friedmanSonicPoint (7 / 6)
    let ρF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanRho else 0
    let ωF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanOmega (7 / 6) else 0
    (∀ N : ℕ, epCoeffEq1 (7 / 6) y_star ρF ωF N ∧ epCoeffEq2 (7 / 6) y_star ρF ωF N) ∧
    ¬ epCoeffEq1 (7 / 6) 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 ∧
    ¬ epCoeffEq2 (7 / 6) 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 := by
  have hγ1 : (1 : ℝ) < 7 / 6 := by norm_num
  have hγ2 : (7 / 6 : ℝ) < 4 / 3 := by norm_num
  set y_star := friedmanSonicPoint (7 / 6)
  let ρF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanRho else 0
  let ωF : ℕ → ℝ := fun n ↦ if n = 0 then friedmanOmega (7 / 6) else 0
  have hF_ode : ∀ N : ℕ, epCoeffEq1 (7 / 6) y_star ρF ωF N ∧ epCoeffEq2 (7 / 6) y_star ρF ωF N := by
    refine epCoeffEq_of_eventually_clearedODE (hasFPowerSeriesAt_const_ofScalars friedmanRho y_star)
      (hasFPowerSeriesAt_const_ofScalars (friedmanOmega (7 / 6)) y_star)
      (friedmanSonicPoint_pos hγ1 hγ2).ne' (by simpa [ρF] using friedmanRho_pos) ?_ ?_
    · exact Eventually.of_forall fun y ↦ by
        rw [deriv_const, mul_zero, epRhoClearedRHS_def, epH_friedman (by norm_num), mul_zero]
    · exact Eventually.of_forall fun y ↦ by
        rw [deriv_const, mul_zero, epOmegaClearedRHS_def, epH_friedman (by norm_num), mul_zero,
          sub_zero, friedmanOmega_def]; ring
  have hbad1 : ¬ epCoeffEq1 (7 / 6) 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 := by
    rw [epCoeffEq1_iff, epCoeffLHS1_zero, epCoeffRHS1_zero, epG_def, epH_def, Real.one_rpow]
    norm_num
  have hbad2 : ¬ epCoeffEq2 (7 / 6) 1 (fun _ ↦ 1) (fun _ ↦ 0) 0 := by
    rw [epCoeffEq2_iff, epCoeffLHS2_zero, epCoeffRHS2_zero, epG_def, epH_def, Real.one_rpow]
    norm_num
  exact ⟨hF_ode, hbad1, hbad2⟩

end ZeroAndFirstOrder

end Papers.arxiv_2107_12056

end
