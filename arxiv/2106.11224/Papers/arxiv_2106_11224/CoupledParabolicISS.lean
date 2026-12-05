module

public import Papers.arxiv_2106_11224.CoupledParabolicODE
public import Papers.arxiv_2106_11224.DwellTimeISS

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Dashkovskiy, Vitalii Slynko,
   "Dwell-time stability conditions for infinite dimensional impulsive systems",
   arXiv:2106.11224v1, https://arxiv.org/abs/2106.11224. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Dwell-Time ISS of the Coupled Parabolic--ODE Impulsive System

Formalization of Proposition 3 and Appendix Section 7.3 (`\eqref{App2}`) from
Dashkovskiy and Slynko (`arXiv:2106.11224v1`). All matrix, eigenvector, Chetaev/Lyapunov derivative,
and jump-bound computations are proved under standard Lean axioms; the impulsive trajectory theorems
`proposition3_case_a`, `proposition3_case_b`, and `proposition3` invoke `theorem1` via
`coupled_isISSLyapunovFunction_case_a` and `coupled_isISSLyapunovFunction_case_b` along
`coupledImpulsiveTraj`. (Subsection 5.1 is formalized in `CoupledParabolicExample.lean`.)

## Main declarations

* `symMat2MaxEigvec`, `symMat2_mulVec_maxEigvec`, `symMat2MaxEigvec_ne_zero`,
  `symMat2_quad_Gminus_of_eigvec_nonneg`, `symMat2_quad_Gplus_of_eigvec_neg`: explicit maximal
  eigenvector of a $2 \times 2$ symmetric matrix and cone bounds on $G^+$ and $G^-$.
* `matB0`, `matB0MaxEig`, `matB1`, `matB1Norm`, `sigmaParam`, `varthetaParam`, `kappaParam`:
  system matrices and stability parameters for `\eqref{Exampl}`.
* `vH1`, `wH1`, `wDot`, `hasDerivAt_W_coupled`, `wDot_lower_bound`, `wDot_pos_on_zero_set`,
  `vJump_bound`: $H_0^1 \times \mathbb{R}$ Lyapunov and Chetaev functionals and `\eqref{App2}`.
* `proposition3_case_a`, `proposition3_case_b`, `proposition3`: dwell-time ISS criteria for the
  coupled parabolic--ODE impulsive system.

## Source correspondence

* `ISS-2.tex` (`arXiv:2106.11224v1`, Section 5 & Appendix 7.3):
  * Matrices & parameters (`ISS-2.tex:1140--1164, 1407--1414`): `matB0`, `matB0MaxEig`, `matB1`,
    `matB1Norm`, `sigmaParam`, `varthetaParam`, `kappaParam`, `symMat2MaxEigvec`.
  * Chetaev derivative & `\eqref{App2}` (`ISS-2.tex:1305, 1353--1421, 1535--1542`): `vH1`, `wH1`,
    `wDot`, `hasDerivAt_W_coupled`, `wDot_lower_bound`, `wDot_pos_on_zero_set`, `vJump_bound`.
  * Proposition 3 (`\label{prop3}`, `ISS-2.tex:1165--1191`):
    `proposition3_case_a`, `proposition3_case_b`, `proposition3`.

## Formalization notes

* In `\eqref{metka}` (`ISS-2.tex:1478`), combining the `+\varepsilon y^2` diagonal slack with
  `\varepsilon^{-1}\|\xi\|_{U_1}^2 \le \varepsilon V` yields `(-\vartheta + 2\varepsilon)V` (rather
  than `(-\vartheta + \varepsilon)V`), which holds for all small enough `\varepsilon > 0`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_11224

open Filter Matrix MeasureTheory Metric Set SemilinearParabolicODE TauCeti TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Matrix Real Topology
open intervalIntegral

/-! ### 1. $2 \times 2$ Symmetric Maximal Eigenvectors and Cone Inequalities -/

section SymmetricMatrixCones

private lemma symMat2_00 (p q r : ℝ) : symMat2 p q r 0 0 = p := rfl
private lemma symMat2_01 (p q r : ℝ) : symMat2 p q r 0 1 = q := rfl
private lemma symMat2_10 (p q r : ℝ) : symMat2 p q r 1 0 = q := rfl
private lemma symMat2_11 (p q r : ℝ) : symMat2 p q r 1 1 = r := rfl
private lemma symMat2MaxEig_eq (p q r : ℝ) :
    symMat2MaxEig p q r = (p + r + Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2)) / 2 := rfl

/-- Explicit nonzero eigenvector `ϱ_max` corresponding to `symMat2MaxEig p q r`. -/
def symMat2MaxEigvec (p q r : ℝ) : Fin 2 → ℝ :=
  if q = 0 ∧ r ≤ p then ![1, 0] else ![q, symMat2MaxEig p q r - p]

private lemma symMat2MaxEig_sub_left_nonneg (p q r : ℝ) : 0 ≤ symMat2MaxEig p q r - p := by
  have hD : p - r ≤ Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2) := (le_abs_self _).trans <| by
    simpa only [Real.sqrt_sq_eq_abs] using
      Real.sqrt_le_sqrt (by linarith [sq_nonneg q] : (p - r) ^ 2 ≤ (p - r) ^ 2 + 4 * q ^ 2)
  rw [symMat2MaxEig_eq]; linarith

private lemma symMat2MaxEig_sub_left_prod (p q r : ℝ) :
    (symMat2MaxEig p q r - p) * (symMat2MaxEig p q r - r) = q ^ 2 := by
  have := Real.sq_sqrt (by positivity : 0 ≤ (p - r) ^ 2 + 4 * q ^ 2)
  rw [symMat2MaxEig_eq]; nlinarith

theorem symMat2MaxEigvec_ne_zero (p q r : ℝ) : symMat2MaxEigvec p q r ≠ 0 := by
  dsimp [symMat2MaxEigvec]; split_ifs with h
  · intro h0; simpa using congrFun h0 0
  · intro h0
    have hq0 : q = 0 := by simpa using congrFun h0 0
    have hl0 : symMat2MaxEig p q r - p = 0 := by simpa using congrFun h0 1
    have hlt : p < r := lt_of_not_ge fun hrp ↦ h ⟨hq0, hrp⟩
    have hD : Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2) = r - p := by
      rw [hq0, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hlt.le)]
    rw [symMat2MaxEig_eq] at hl0; linarith

theorem symMat2_mulVec_maxEigvec (p q r : ℝ) :
    symMat2 p q r *ᵥ symMat2MaxEigvec p q r = symMat2MaxEig p q r • symMat2MaxEigvec p q r := by
  dsimp [symMat2MaxEigvec]; split_ifs with h
  · have hD : Real.sqrt ((p - r) ^ 2 + 4 * q ^ 2) = p - r := by
      rw [h.1, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h.2)]
    rw [show symMat2MaxEig p q r = p by rw [symMat2MaxEig_eq]; linarith]; ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symMat2_00, symMat2_01,
        symMat2_10, symMat2_11, h.1]
  · have hprod := symMat2MaxEig_sub_left_prod p q r
    ext i; fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, symMat2_00, symMat2_01,
        symMat2_10, symMat2_11] <;> nlinarith

/-- Quadratic form `(symMat2MaxEigvec p q r)ᵀ diag(-1, 1) (symMat2MaxEigvec p q r)`. -/
def symMat2EigvecSign (p q r : ℝ) : ℝ :=
  symMat2MaxEigvec p q r ⬝ᵥ (Matrix.diagonal (![-1, 1] : Fin 2 → ℝ) *ᵥ symMat2MaxEigvec p q r)

theorem symMat2EigvecSign_eq (p q r : ℝ) :
    symMat2EigvecSign p q r = (symMat2MaxEigvec p q r 1) ^ 2 - (symMat2MaxEigvec p q r 0) ^ 2 := by
  simp [symMat2EigvecSign, dotProduct, Matrix.mulVec, Matrix.diagonal, Fin.sum_univ_two]; ring

theorem symMat2EigvecSign_pos_of_lt {p q r : ℝ} (hq : 0 ≤ q) (hpr : p < r) :
    0 < symMat2EigvecSign p q r := by
  have hnot : ¬ (q = 0 ∧ r ≤ p) := fun h ↦ not_le.mpr hpr h.2; rw [symMat2EigvecSign_eq]
  simp only [symMat2MaxEigvec, hnot, ↓reduceIte, Matrix.cons_val_one, Matrix.cons_val_zero]
  have hlp_nn := symMat2MaxEig_sub_left_nonneg p q r
  have hprod := symMat2MaxEig_sub_left_prod p q r
  rcases hq.eq_or_lt with rfl | hq_pos
  · have hD : Real.sqrt ((p - r) ^ 2 + 4 * (0 : ℝ) ^ 2) = r - p := by
      rw [zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_sq_eq_abs, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.mpr hpr.le)]
    rw [symMat2MaxEig_eq, hD]; nlinarith
  · have hlp_pos : 0 < symMat2MaxEig p q r - p := by
      by_contra h0; have : symMat2MaxEig p q r - p = 0 := le_antisymm (not_lt.mp h0) hlp_nn
      rw [this, zero_mul] at hprod; nlinarith
    have hgt : q < symMat2MaxEig p q r - p := by nlinarith
    nlinarith

theorem symMat2EigvecSign_neg_of_gt {p q r : ℝ} (hq : 0 ≤ q) (hrp : r < p) :
    symMat2EigvecSign p q r < 0 := by
  rw [symMat2EigvecSign_eq]; dsimp [symMat2MaxEigvec]; split_ifs with h
  · simp
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    have hq_pos : 0 < q := lt_of_le_of_ne hq fun hq0 ↦ h ⟨hq0.symm, hrp.le⟩
    have hlp_nn := symMat2MaxEig_sub_left_nonneg p q r
    have hprod := symMat2MaxEig_sub_left_prod p q r
    have hlt : symMat2MaxEig p q r - p < q := by nlinarith
    nlinarith

/-- Cone bound on $G^-$ (`0 ≤ v₂ ≤ v₁`) when `symMat2EigvecSign p q r ≥ 0`
(`ISS-2.tex:1478,1501`). -/
theorem symMat2_quad_Gminus_of_eigvec_nonneg {p q r v₁ v₂ : ℝ} (hq : 0 ≤ q)
    (hsign : 0 ≤ symMat2EigvecSign p q r) (hv₂ : 0 ≤ v₂) (hv : v₂ ≤ v₁) :
    p * v₁ ^ 2 + 2 * q * v₁ * v₂ + r * v₂ ^ 2 ≤ ((p + 2 * q + r) / 2) * (v₁ ^ 2 + v₂ ^ 2) := by
  have hnot : ¬ (q = 0 ∧ r ≤ p) := fun h ↦ by
    rw [symMat2EigvecSign_eq] at hsign; simp [symMat2MaxEigvec, h] at hsign; linarith
  rw [symMat2EigvecSign_eq] at hsign
  simp only [symMat2MaxEigvec, hnot, ↓reduceIte, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hsign
  have hlp_nn := symMat2MaxEig_sub_left_nonneg p q r
  have hprod := symMat2MaxEig_sub_left_prod p q r
  have hlp_ge : q ≤ symMat2MaxEig p q r - p := by nlinarith
  have hrp_nn : 0 ≤ r - p := by
    rcases hq.eq_or_lt with rfl | hq_pos
    · exact sub_nonneg.mpr (le_of_lt (not_le.mp fun hrp ↦ hnot ⟨rfl, hrp⟩))
    · nlinarith
  have := mul_nonneg (sub_nonneg.mpr hv)
    (by nlinarith : 0 ≤ ((r - p) / 2) * (v₁ + v₂) + q * (v₁ - v₂))
  linarith [show ((p + 2 * q + r) / 2) * (v₁ ^ 2 + v₂ ^ 2) -
    (p * v₁ ^ 2 + 2 * q * v₁ * v₂ + r * v₂ ^ 2) =
    (v₁ - v₂) * (((r - p) / 2) * (v₁ + v₂) + q * (v₁ - v₂)) by ring]

/-- Cone bound on $G^+$ (`0 ≤ v₁ ≤ v₂`) when `symMat2EigvecSign p q r < 0` (`ISS-2.tex:1513`). -/
theorem symMat2_quad_Gplus_of_eigvec_neg {p q r v₁ v₂ : ℝ} (hq : 0 ≤ q)
    (hsign : symMat2EigvecSign p q r < 0) (hv₁ : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    p * v₁ ^ 2 + 2 * q * v₁ * v₂ + r * v₂ ^ 2 ≤ ((p + 2 * q + r) / 2) * (v₁ ^ 2 + v₂ ^ 2) := by
  have hpr_nn : 0 ≤ p - r := by
    rw [symMat2EigvecSign_eq] at hsign; dsimp [symMat2MaxEigvec] at hsign; split_ifs at hsign with h
    · linarith [h.2]
    · simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hsign
      have hlp_nn := symMat2MaxEig_sub_left_nonneg p q r
      have hprod := symMat2MaxEig_sub_left_prod p q r
      have hlp_lt : symMat2MaxEig p q r - p < q := by nlinarith
      nlinarith
  have := mul_nonneg (sub_nonneg.mpr hv)
    (by nlinarith : 0 ≤ ((p - r) / 2) * (v₁ + v₂) + q * (v₂ - v₁))
  linarith [show ((p + 2 * q + r) / 2) * (v₁ ^ 2 + v₂ ^ 2) -
    (p * v₁ ^ 2 + 2 * q * v₁ * v₂ + r * v₂ ^ 2) =
    (v₂ - v₁) * (((p - r) / 2) * (v₁ + v₂) + q * (v₂ - v₁)) by ring]

end SymmetricMatrixCones

/-! ### 2. Matrices `B₀`, `B₁` and Stability Parameters `σ`, `ϑ`, `κ(ε)` -/

section MatricesAndParameters

/-- Supremum norm `‖f‖_{C[0, l]} = sup_{z ∈ [0, l]} |f(z)|` on `[0, l]`. -/
def supNormIcc (l : ℝ) (f : ℝ → ℝ) : ℝ := sSup ((fun z ↦ |f z|) '' Icc 0 l)

theorem supNormIcc_def (l : ℝ) (f : ℝ → ℝ) :
    supNormIcc l f = sSup ((fun z ↦ |f z|) '' Icc 0 l) := by rfl

theorem supNormIcc_nonneg {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l)) :
    0 ≤ supNormIcc l f :=
  (abs_nonneg (f 0)).trans (le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove
    ⟨0, left_mem_Icc.mpr hl.le, rfl⟩)

theorem abs_le_supNormIcc {l : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l))
    {z : ℝ} (hz : z ∈ Icc 0 l) : |f z| ≤ supNormIcc l f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove ⟨z, hz, rfl⟩

/-- Interval `L^2(0, l)` norm `√(∫_0^l f(z)^2 dz)`. -/
def l2NormIoo (l : ℝ) (f : ℝ → ℝ) : ℝ := Real.sqrt (∫ z in (0 : ℝ)..l, f z ^ 2)

theorem l2NormIoo_def (l : ℝ) (f : ℝ → ℝ) :
    l2NormIoo l f = Real.sqrt (∫ z in (0 : ℝ)..l, f z ^ 2) := by rfl

theorem l2NormIoo_nonneg (l : ℝ) (f : ℝ → ℝ) : 0 ≤ l2NormIoo l f := Real.sqrt_nonneg _

theorem l2NormIoo_sq {l : ℝ} (hl : 0 < l) (f : ℝ → ℝ) :
    l2NormIoo l f ^ 2 = ∫ z in (0 : ℝ)..l, f z ^ 2 :=
  Real.sq_sqrt (intervalIntegral.integral_nonneg hl.le fun _ _ ↦ sq_nonneg _)

theorem l2NormIoo_lp {l : ℝ} (hl : 0 < l) (u : Lp ℝ 2 (volume.restrict (Ioo 0 l))) :
    l2NormIoo l u = ‖u‖ := by
  refine (sq_eq_sq₀ (l2NormIoo_nonneg l u) (norm_nonneg u)).mp ?_
  rw [l2NormIoo_sq hl, ← real_inner_self_eq_norm_sq, L2.inner_def,
    intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (ae_of_all _ fun z ↦ by simp only [RCLike.inner_apply, conj_trivial, sq])

theorem l2NormIoo_toLp {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 l))) : ‖hf.toLp f‖ = l2NormIoo l f := by
  rw [← l2NormIoo_lp hl]; refine (sq_eq_sq₀ (l2NormIoo_nonneg _ _) (l2NormIoo_nonneg _ _)).mp ?_
  rw [l2NormIoo_sq hl, l2NormIoo_sq hl, intervalIntegral.integral_of_le hl.le,
    intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun z hz ↦ congrArg (· ^ 2) hz)

theorem abs_integral_mul_le_l2NormIoo {l : ℝ} (hl : 0 < l) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 l))) (hg : MemLp g 2 (volume.restrict (Ioo 0 l))) :
    |∫ z in (0 : ℝ)..l, f z * g z| ≤ l2NormIoo l f * l2NormIoo l g := by
  have heq : ∫ z in (0 : ℝ)..l, f z * g z = ⟪hf.toLp f, hg.toLp g⟫_ℝ := by
    rw [← l2_integral_eq_inner hl, intervalIntegral.integral_of_le hl.le,
      intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((hf.coeFn_toLp.mul hg.coeFn_toLp).mono fun z hz ↦ hz.symm)
  rw [heq, ← l2NormIoo_toLp hl hf, ← l2NormIoo_toLp hl hg]; exact abs_real_inner_le_norm _ _

/-- Symmetric $2 \times 2$ matrix $B_0$ (`ISS-2.tex:1151--1154`) governing the impulsive jump
estimate in $H_0^1(0, l) \times \mathbb{R}$. -/
def matB0 {l : ℝ} (P : CoupledParabolicSystem l) : Matrix (Fin 2) (Fin 2) ℝ :=
  let dα := derivWithin P.α (Icc 0 l); let d2α := iteratedDerivWithin 2 P.α (Icc 0 l)
  let dβ := (W1p.gradient (P.β.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
  let b11 := supNormIcc l P.α ^ 2 +
    (l / Real.pi) ^ 2 * supNormIcc l (fun z ↦ P.α z * d2α z) + (l / Real.pi) ^ 2 * ‖P.γ‖ ^ 2
  let b12 := l2NormIoo l (fun z ↦ dα z * dβ z + P.γ z * P.δ) * (l / Real.pi) +
    l2NormIoo l (fun z ↦ P.α z * dβ z)
  symMat2 b11 b12 (P.δ ^ 2 + ‖P.β‖ ^ 2)

theorem matB0_00_def {l : ℝ} (P : CoupledParabolicSystem l) :
    matB0 P 0 0 = supNormIcc l P.α ^ 2 +
      (l / Real.pi) ^ 2 * supNormIcc l (fun z ↦ P.α z * iteratedDerivWithin 2 P.α (Icc 0 l) z) +
      (l / Real.pi) ^ 2 * ‖P.γ‖ ^ 2 := by rfl

theorem matB0_01_def {l : ℝ} (P : CoupledParabolicSystem l) :
    matB0 P 0 1 = l2NormIoo l (fun z ↦ derivWithin P.α (Icc 0 l) z *
      (W1p.gradient (P.β.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ) z +
      P.γ z * P.δ) * (l / Real.pi) +
      l2NormIoo l (fun z ↦ P.α z *
        (W1p.gradient (P.β.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ) z) := by rfl

theorem matB0_11_def {l : ℝ} (P : CoupledParabolicSystem l) :
    matB0 P 1 1 = P.δ ^ 2 + ‖P.β‖ ^ 2 := by rfl

/-- Largest eigenvalue $\lambda_{\max}(B_0)$ of `matB0 P`. -/
def matB0MaxEig {l : ℝ} (P : CoupledParabolicSystem l) : ℝ :=
  symMat2MaxEig (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1)

theorem matB0MaxEig_def {l : ℝ} (P : CoupledParabolicSystem l) :
    matB0MaxEig P = symMat2MaxEig (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) := by rfl

/-- Diagonal perturbation matrix $B_1$ (`ISS-2.tex:1407--1411`) in `\eqref{App2}`. -/
def matB1 {l : ℝ} (P : CoupledParabolicSystem l) : Matrix (Fin 2) (Fin 2) ℝ :=
  let dα := derivWithin P.α (Icc 0 l)
  let b11 := (l / Real.pi) ^ 2 * supNormIcc l dα + supNormIcc l P.α + ‖P.γ‖ * (l / Real.pi) ^ 2
  symMat2 b11 0 (‖P.β‖ + |P.δ|)

/-- Spectral norm `‖B₁‖ = max((B₁)₀₀, (B₁)₁₁)` of the diagonal nonnegative matrix `matB1 P`. -/
def matB1Norm {l : ℝ} (P : CoupledParabolicSystem l) : ℝ := max (matB1 P 0 0) (matB1 P 1 1)

/-- Jump trace-plus-off-diagonal parameter $\sigma$ (`ISS-2.tex:1159--1160`). -/
def sigmaParam {l : ℝ} (P : CoupledParabolicSystem l) : ℝ :=
  matB0 P 0 0 + 2 * matB0 P 0 1 + matB0 P 1 1

theorem sigmaParam_def {l : ℝ} (P : CoupledParabolicSystem l) :
    sigmaParam P = matB0 P 0 0 + 2 * matB0 P 0 1 + matB0 P 1 1 := by rfl

/-- Continuous dissipation margin $\vartheta$ (`ISS-2.tex:1161`). -/
def varthetaParam {l : ℝ} (P : CoupledParabolicSystem l) : ℝ :=
  Real.pi ^ 2 * P.a ^ 2 / l ^ 2 - ‖P.B‖ - (l / Real.pi) * ‖P.D‖ - P.c ^ 2

theorem varthetaParam_def {l : ℝ} (P : CoupledParabolicSystem l) :
    varthetaParam P = Real.pi ^ 2 * P.a ^ 2 / l ^ 2 - ‖P.B‖ - (l / Real.pi) * ‖P.D‖ - P.c ^ 2 := by
  rfl

/-- Discrete disturbance gain $\kappa(\varepsilon)$ (`ISS-2.tex:1412--1413`). -/
def kappaParam {l : ℝ} (P : CoupledParabolicSystem l) (ε : ℝ) : ℝ :=
  let dα := derivWithin P.α (Icc 0 l)
  max (1 + ε⁻¹ * (supNormIcc l dα + ‖P.β‖ + supNormIcc l P.α)) (1 + ε⁻¹ * (|P.δ| + ‖P.γ‖))

theorem matB0_entries_nonneg {l : ℝ} (P : CoupledParabolicSystem l) :
    0 ≤ matB0 P 0 0 ∧ 0 ≤ matB0 P 0 1 ∧ 0 ≤ matB0 P 1 1 := by
  have h1 : 0 ≤ supNormIcc l (fun z ↦ P.α z * iteratedDerivWithin 2 P.α (Icc 0 l) z) :=
    supNormIcc_nonneg P.hl ((P.hα.of_le one_le_two).continuousOn.mul
      (P.hα.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc P.hl)))
  have h2 := l2NormIoo_nonneg l (fun z ↦ derivWithin P.α (Icc 0 l) z *
    (W1p.gradient (P.β.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ) z + P.γ z * P.δ)
  have h3 := l2NormIoo_nonneg l (fun z ↦ P.α z *
    (W1p.gradient (P.β.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ) z)
  have h4 := div_nonneg P.hl.le Real.pi_pos.le
  dsimp [matB0]; rw [symMat2_00, symMat2_01, symMat2_11]
  refine ⟨by positivity, by positivity, by positivity⟩

theorem matB1Norm_nonneg {l : ℝ} (P : CoupledParabolicSystem l) : 0 ≤ matB1Norm P := by
  have := supNormIcc_nonneg P.hl
    ((P.hα.of_le one_le_two).continuousOn_derivWithin (uniqueDiffOn_Icc P.hl) le_rfl)
  have := supNormIcc_nonneg P.hl (P.hα.of_le one_le_two).continuousOn
  have := div_nonneg P.hl.le Real.pi_pos.le
  exact (show 0 ≤ matB1 P 0 0 by dsimp [matB1]; rw [symMat2_00]; positivity).trans (le_max_left _ _)

theorem kappaParam_pos {l : ℝ} (P : CoupledParabolicSystem l) {ε : ℝ} (hε : 0 < ε) :
    0 < kappaParam P ε :=
  lt_of_lt_of_le (by positivity : 0 < 1 + ε⁻¹ * (|P.δ| + ‖P.γ‖)) (le_max_right _ _)

end MatricesAndParameters

/-! ### 3. $H_0^1 \times \mathbb{R}$ Lyapunov and Chetaev Functions and Cone Estimates -/

section LyapunovAndChetaev

/-- Lyapunov functional `V(x, y) = ‖x‖_{H₀¹}² + y²` (`ISS-2.tex:1304`). -/
def vH1 (l : ℝ) (z : CoupledState l) : ℝ := ‖z.ofLp.1‖ ^ 2 + z.ofLp.2 ^ 2

theorem vH1_def (l : ℝ) (z : CoupledState l) : vH1 l z = ‖z.ofLp.1‖ ^ 2 + z.ofLp.2 ^ 2 := by rfl

theorem vH1_eq_norm_sq {l : ℝ} (z : CoupledState l) : vH1 l z = ‖z‖ ^ 2 := by
  rw [vH1, WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]

/-- Chetaev functional `W(x, y) = y² - ‖x‖_{H₀¹}²` (`ISS-2.tex:1305`). -/
def wH1 (l : ℝ) (z : CoupledState l) : ℝ := z.ofLp.2 ^ 2 - ‖z.ofLp.1‖ ^ 2

/-- Time derivative $\dot{W}(x, y, \xi)$ of `wH1` on
$(H^2(0, l) \cap H_0^1(0, l)) \times \mathbb{R}$ (`ISS-2.tex:1355--1356`). -/
def wDot {l : ℝ} (P : CoupledParabolicSystem l) (x : DirichletH10Space l)
    (w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2) (y : ℝ) (ξ : CoupledState l) : ℝ :=
  2 * y * (P.c ^ 2 * y + (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z) + ξ.ofLp.2) +
    2 * P.a ^ 2 * ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w)‖ ^ 2 -
    2 * ⟪x, compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x⟫_ℝ -
    2 * y * ⟪x, P.B⟫_ℝ - 2 * ⟪x, ξ.ofLp.1⟫_ℝ

private lemma inv_mul_sq_le_of_le {ε a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (h : ε⁻¹ * a ≤ b) :
    ε⁻¹ * a ^ 2 ≤ ε * b ^ 2 := by
  have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hε.le
  have h2 : ε * (ε⁻¹ * a) ^ 2 = ε⁻¹ * a ^ 2 := by field_simp [hε.ne']
  linarith

/-- Derivative of $t \mapsto W(x(t), y(t))$ along any classical solution of `\eqref{ExamplCD}` at
interior times $t \in (t_0, T)$. -/
theorem hasDerivAt_W_coupled {l t₀ : ℝ} {T : WithTop ℝ}
    (P : CoupledParabolicSystem l) (d₁ : CoupledSignal l)
    {x₀ : DirichletH10Space l} {y₀ : ℝ} {x : ℝ → DirichletH10Space l} {y : ℝ → ℝ}
    (hsol : IsClassicalCoupledParabolicODESol l P.a P.c t₀ T
      (coupledForcing₁ P d₁) (coupledForcing₂ P d₁) x₀ y₀ x y)
    {t : ℝ} (ht₀ : t₀ < t) (htT : (t : WithTop ℝ) < T) :
    ∃ w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2,
      ((x t).toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w ∧
      HasDerivAt (fun s ↦ y s ^ 2 - ‖x s‖ ^ 2)
        (wDot P (x t) w (y t) (coupledEval₁ d₁ t)) t := by
  obtain ⟨w, hxw, hpde, hode⟩ := hsol.evolution_at ht₀ htT
  set wdd := W1p.gradient (Wkp.derivW1pL 0 l 2 w); have hx_deriv : HasDerivAt (fun s ↦ ‖x s‖ ^ 2)
      (-2 * ⟪wdd, dirichletH10ToL2L l (deriv x t)⟫_ℝ) t := by
    simpa only [← wkp_inner_eq_integral P.hl w] using
      hasDerivAt_norm_sq_dirichletH10_of_wkp P.hl (hsol.hasDerivAt_x ht₀ htT) hxw
  have hy_deriv : HasDerivAt (fun s ↦ y s ^ 2) (2 * y t * deriv y t) t := by
    convert ((hsol.hasDerivAt_y ht₀ htT).fun_pow 2) using 1; ring
  have hibp : ∀ u : DirichletH10Space l, ⟪wdd, dirichletH10ToL2L l u⟫_ℝ = -⟪x t, u⟫_ℝ := fun u ↦ by
    rw [wkp_dirichlet_ibp_dirichletH10Space P.hl hxw u, wkp_inner_eq_integral P.hl w, neg_neg]
  have heq : 2 * y t * deriv y t - (-2 * ⟪wdd, dirichletH10ToL2L l (deriv x t)⟫_ℝ) =
      wDot P (x t) w (y t) (coupledEval₁ d₁ t) := by
    rw [hpde, hode, coupledForcing₁_apply, coupledForcing₂_apply]
    simp only [inner_add_right, inner_smul_right, hibp, real_inner_self_eq_norm_sq]
    dsimp [wDot]; ring
  exact ⟨w, hxw, heq ▸ hy_deriv.sub hx_deriv⟩

/-- Quadratic lower bound on `wDot` (`ISS-2.tex:1370--1373`). -/
theorem wDot_lower_bound {l : ℝ} (P : CoupledParabolicSystem l)
    {x : DirichletH10Space l} {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hxw : (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w)
    (y : ℝ) (ξ : CoupledState l) {ε : ℝ} (hε : 0 < ε) :
    (2 * P.c ^ 2 - ε) * y ^ 2 + (2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 - ε) * ‖x‖ ^ 2 -
        2 * ((l / Real.pi) * ‖P.D‖ + ‖P.B‖) * ‖x‖ * |y| - ε⁻¹ * ‖ξ‖ ^ 2 ≤
      wDot P x w y ξ := by
  have hdiff : (2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) * ‖x‖ ^ 2 ≤
      2 * P.a ^ 2 * ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w)‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (dirichletH10_friedrichs_second_deriv P.hl x w hxw) (by positivity : 0 ≤ 2 * P.a ^ 2)
    rwa [show 2 * P.a ^ 2 * ((Real.pi / l) ^ 2 * ‖x‖ ^ 2) =
      (2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2) * ‖x‖ ^ 2 by field_simp [P.hl.ne']] at h1
  have hphi_nonpos : ⟪x, compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x⟫_ℝ ≤ 0 := by
    have h1 := wkp_nonlinear_pairing_nonneg P x w hxw
    rw [wkp_inner_eq_integral P.hl w] at h1; rw [wkp_dirichlet_ibp_dirichletH10Space P.hl hxw _]
    linarith
  have hB_bd : 2 * y * ⟪x, P.B⟫_ℝ ≤ 2 * ‖P.B‖ * ‖x‖ * |y| := by
    have h1 := le_abs_self (y * ⟪x, P.B⟫_ℝ); rw [abs_mul] at h1
    linarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x P.B)
      (by positivity : 0 ≤ 2 * |y|)]
  have hD_bd : -2 * y * (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z) ≤
      2 * ((l / Real.pi) * ‖P.D‖) * ‖x‖ * |y| := by
    rw [l2_integral_eq_inner P.hl]
    have h1 := le_abs_self (-y * ⟪P.D, dirichletH10ToL2L l x⟫_ℝ); rw [abs_mul, abs_neg] at h1
    linarith [mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm P.D _).trans
      (mul_le_mul_of_nonneg_left (norm_dirichletH10ToL2L_le P.hl x) (norm_nonneg _)))
      (by positivity : 0 ≤ 2 * |y|)]
  have hd1_bd : 2 * ⟪x, ξ.ofLp.1⟫_ℝ ≤ ε * ‖x‖ ^ 2 + ε⁻¹ * ‖ξ.ofLp.1‖ ^ 2 :=
    two_inner_le_eps hε x ξ.ofLp.1
  have hd2_bd : -2 * y * ξ.ofLp.2 ≤ ε * y ^ 2 + ε⁻¹ * ξ.ofLp.2 ^ 2 := by
    linarith [two_mul_le_eps hε (-y) ξ.ofLp.2, show (-y) ^ 2 = y ^ 2 by ring]
  have h_inv : ε⁻¹ * ‖ξ.ofLp.1‖ ^ 2 + ε⁻¹ * ξ.ofLp.2 ^ 2 = ε⁻¹ * ‖ξ‖ ^ 2 := by
    rw [← mul_add, ← vH1, vH1_eq_norm_sq]
  have hexp : wDot P x w y ξ =
      2 * P.c ^ 2 * y ^ 2 - (-2 * y * (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z)) -
        (-2 * y * ξ.ofLp.2) + 2 * P.a ^ 2 * ‖W1p.gradient (Wkp.derivW1pL 0 l 2 w)‖ ^ 2 -
        2 * ⟪x, compContDiffDirichletH10 P.hl P.hΦ P.phi_zero x⟫_ℝ -
        2 * y * ⟪x, P.B⟫_ℝ + (-2 * ⟪x, ξ.ofLp.1⟫_ℝ) := by dsimp [wDot]; ring
  rw [hexp]
  have hB_bd' : 2 * y * ⟪x, P.B⟫_ℝ ≤ 2 * ‖P.B‖ * ‖x‖ * |y| := hB_bd
  have hD_bd' : -2 * y * (∫ z in (0 : ℝ)..l, P.D z * dirichletH10ToL2L l x z) ≤
      2 * ((l / Real.pi) * ‖P.D‖) * ‖x‖ * |y| := hD_bd
  have hring : (2 * P.c ^ 2 - ε) * y ^ 2 +
      (2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 - ε) * ‖x‖ ^ 2 -
      2 * ((l / Real.pi) * ‖P.D‖ + ‖P.B‖) * ‖x‖ * |y| - ε⁻¹ * ‖ξ‖ ^ 2 =
    (2 * P.c ^ 2 * y ^ 2 - 2 * ((l / Real.pi) * ‖P.D‖) * ‖x‖ * |y|) +
      2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 * ‖x‖ ^ 2 -
      2 * ‖P.B‖ * ‖x‖ * |y| - (ε * ‖x‖ ^ 2 + ε⁻¹ * ‖ξ.ofLp.1‖ ^ 2) -
      (ε * y ^ 2 + ε⁻¹ * ξ.ofLp.2 ^ 2) +
      ((ε⁻¹ * ‖ξ.ofLp.1‖ ^ 2 + ε⁻¹ * ξ.ofLp.2 ^ 2) - ε⁻¹ * ‖ξ‖ ^ 2) := by ring
  rw [hring, h_inv, sub_self, add_zero]
  linarith [hdiff, hphi_nonpos, hB_bd', hD_bd', hd1_bd, hd2_bd]

/-- Strict positivity of `wDot` on the Chetaev boundary `W = 0` (`ISS-2.tex:1535--1542`). -/
theorem wDot_pos_on_zero_set {l : ℝ} (P : CoupledParabolicSystem l)
    {z : CoupledState l} {w : Wkp volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2 2}
    (hxw : (z.ofLp.1.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) = Wkp.lowerOrder 1 w)
    (hw0 : wH1 l z = 0) (hz_ne : z ≠ 0) (ξ : CoupledState l)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : 2 * ε < varthetaParam P) (hξ : ε⁻¹ * ‖ξ‖ ≤ ‖z‖) :
    0 < wDot P z.ofLp.1 w z.ofLp.2 ξ := by
  set x := z.ofLp.1; set y := z.ofLp.2; have hy_sq : y ^ 2 = ‖x‖ ^ 2 := sub_eq_zero.mp hw0
  have hxy : 2 * ‖x‖ * |y| = ‖x‖ ^ 2 + y ^ 2 :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by rw [mul_pow, mul_pow, sq_abs, hy_sq]; ring
  have hξ_sq : ε⁻¹ * ‖ξ‖ ^ 2 ≤ ε * (‖x‖ ^ 2 + y ^ 2) := by
    simpa only [← vH1_eq_norm_sq z, vH1] using inv_mul_sq_le_of_le hε (norm_nonneg ξ) hξ
  have hlb := wDot_lower_bound P hxw y ξ hε; have hpos_v : 0 < ‖x‖ ^ 2 + y ^ 2 := by
    rw [← vH1, vH1_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hz_ne)
  have hcoeff1 : (varthetaParam P - ε) * (‖x‖ ^ 2 + y ^ 2) ≤
      (varthetaParam P + 2 * P.c ^ 2 - ε) * (‖x‖ ^ 2 + y ^ 2) :=
    mul_le_mul_of_nonneg_right (by linarith [sq_nonneg P.c]) hpos_v.le
  have hcoeff2 : (varthetaParam P + 2 * P.c ^ 2 - ε) * (‖x‖ ^ 2 + y ^ 2) =
      (2 * P.c ^ 2 - ε) * y ^ 2 + (2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 - ε) * ‖x‖ ^ 2 -
        2 * ((l / Real.pi) * ‖P.D‖ + ‖P.B‖) * ‖x‖ * |y| := by
    dsimp [varthetaParam]
    linear_combination ((l / Real.pi) * ‖P.D‖ + ‖P.B‖) * hxy +
      (Real.pi ^ 2 * P.a ^ 2 / l ^ 2 - P.c ^ 2) * hy_sq
  have hmargin : 0 < (varthetaParam P - 2 * ε) * (‖x‖ ^ 2 + y ^ 2) := mul_pos (by linarith) hpos_v
  linarith

private lemma matA0MaxEig_eq {l : ℝ} (P : CoupledParabolicSystem l) :
    matA0MaxEig P = symMat2MaxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2) := rfl

/-- Region $G^+$ bound (`0 ≤ W(x, y)`) on $\dot{V}$ (`ISS-2.tex:1466--1473`). -/
theorem vDot_Gplus_bound {l : ℝ} (P : CoupledParabolicSystem l) {z ξ : CoupledState l} {v' : ℝ}
    (hv' : ∀ ε > (0 : ℝ), v' ≤ (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 + ε) * ‖z.ofLp.1‖ ^ 2 +
        2 * (‖P.B‖ + (l / Real.pi) * ‖P.D‖) * ‖z.ofLp.1‖ * |z.ofLp.2| +
        (2 * P.c ^ 2 + ε) * z.ofLp.2 ^ 2 + ε⁻¹ * ‖ξ‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hξ : ε⁻¹ * ‖ξ‖ ≤ ‖z‖) :
    v' ≤ (matA0MaxEig P + 2 * ε) * vH1 l z := by
  have hq := symMat2_quad_le_maxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
    (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2) ‖z.ofLp.1‖ |z.ofLp.2|
  rw [sq_abs] at hq; have hξ_sq : ε⁻¹ * ‖ξ‖ ^ 2 ≤ ε * vH1 l z :=
    vH1_eq_norm_sq z ▸ inv_mul_sq_le_of_le hε (norm_nonneg ξ) hξ
  have h1 := hv' ε hε; rw [matA0MaxEig_eq]; dsimp only [vH1] at hq hξ_sq ⊢; linarith

/-- Region $G^-$ bound (`W(x, y) ≤ 0`) on $\dot{V}$ (`ISS-2.tex:1475--1482`). -/
theorem vDot_Gminus_bound {l : ℝ} (P : CoupledParabolicSystem l)
    (hA0_sign : 0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2))
    {z ξ : CoupledState l} (hW : wH1 l z ≤ 0) {v' : ℝ}
    (hv' : ∀ ε > (0 : ℝ), v' ≤ (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 + ε) * ‖z.ofLp.1‖ ^ 2 +
        2 * (‖P.B‖ + (l / Real.pi) * ‖P.D‖) * ‖z.ofLp.1‖ * |z.ofLp.2| +
        (2 * P.c ^ 2 + ε) * z.ofLp.2 ^ 2 + ε⁻¹ * ‖ξ‖ ^ 2)
    {ε : ℝ} (hε : 0 < ε) (hξ : ε⁻¹ * ‖ξ‖ ≤ ‖z‖) :
    v' ≤ -(varthetaParam P - 2 * ε) * vH1 l z := by
  have hy_le_x : |z.ofLp.2| ≤ ‖z.ofLp.1‖ :=
    le_of_sq_le_sq (by rw [sq_abs]; linarith [show z.ofLp.2 ^ 2 - ‖z.ofLp.1‖ ^ 2 ≤ 0 from hW])
      (norm_nonneg _)
  have hlp : 0 ≤ l / Real.pi := div_nonneg P.hl.le Real.pi_pos.le
  have hcone := symMat2_quad_Gminus_of_eigvec_nonneg (by positivity) hA0_sign.le
    (abs_nonneg _) hy_le_x
  rw [sq_abs, show (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2 +
      2 * (‖P.B‖ + (l / Real.pi) * ‖P.D‖) + 2 * P.c ^ 2) / 2 = -varthetaParam P by
    dsimp [varthetaParam]; ring] at hcone
  have hξ_sq : ε⁻¹ * ‖ξ‖ ^ 2 ≤ ε * vH1 l z :=
    vH1_eq_norm_sq z ▸ inv_mul_sq_le_of_le hε (norm_nonneg ξ) hξ
  have h1 := hv' ε hε; dsimp only [vH1] at hcone hξ_sq ⊢; linarith

end LyapunovAndChetaev

/-! ### 4. Impulsive Jump Bound `\eqref{App2}` and Region Jump Estimates -/

section JumpBound

private lemma memLp_continuousOn_mul {l : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l))
    {u : ℝ → ℝ} (hu : MemLp u 2 (volume.restrict (Ioo 0 l))) :
    MemLp (fun z ↦ f z * u z) 2 (volume.restrict (Ioo 0 l)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine (hu.const_mul (max M 0)).mono
    (((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).mul
      hu.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with z hzI
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right M 0)]
  exact mul_le_mul_of_nonneg_right ((Real.norm_eq_abs _).symm.trans_le
    ((hM z (Ioo_subset_Icc_self hzI)).trans (le_max_left _ _))) (abs_nonneg _)

private lemma memLp_of_continuousOn_Icc {l : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l)) :
    MemLp f 2 (volume.restrict (Ioo 0 l)) :=
  ContinuousOn.memLp_restrict_of_subset_isCompact hf isCompact_Icc measurableSet_Ioo
    Ioo_subset_Icc_self 2

private lemma intervalIntegrable_mul_of_memLp {l : ℝ} (hl : 0 < l) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 l))) (hg : MemLp g 2 (volume.restrict (Ioo 0 l))) :
    IntervalIntegrable (fun z ↦ f z * g z) volume 0 l :=
  (intervalIntegrable_iff_integrableOn_Ioo_of_le hl.le).mpr (hf.integrable_mul hg)

private lemma intervalIntegrable_sq_of_memLp {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 l))) :
    IntervalIntegrable (fun z ↦ f z ^ 2) volume 0 l := by
  simpa only [sq] using intervalIntegrable_mul_of_memLp hl hf hf

private lemma intervalIntegral_congr_ae_Ioo {l : ℝ} (hl : 0 < l) {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo 0 l)] g) :
    ∫ r in (0 : ℝ)..l, f r = ∫ r in (0 : ℝ)..l, g r := by
  rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]; exact integral_congr_ae h

private lemma contDiffOn_derivWithin_one {l : ℝ} {α : ℝ → ℝ} (hl : 0 < l)
    (hα : ContDiffOn ℝ 2 α (Icc 0 l)) : ContDiffOn ℝ 1 (derivWithin α (Icc 0 l)) (Icc 0 l) :=
  ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hl)).mp
    (hα : ContDiffOn ℝ ((1 : ℕ) + 1) _ _)).2.2

/-- Integration by parts identity eliminating `2 ∫ α α' x x' dz` in `\eqref{App2}`
(`ISS-2.tex:1380--1381`). -/
private lemma ibp_alpha_mul_deriv_alpha_sq {l : ℝ} (P : CoupledParabolicSystem l)
    (x : DirichletH10Space l) :
    let dα := derivWithin P.α (Icc 0 l); let d2α := iteratedDerivWithin 2 P.α (Icc 0 l)
    let xrep : ℝ → ℝ := fun z ↦ dirichletH10RepL P.hl x (projIcc 0 l P.hl.le z)
    let dx : ℝ → ℝ := (W1p.gradient (x.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
    ∫ z in (0 : ℝ)..l, (dα z ^ 2 * xrep z ^ 2 + 2 * P.α z * dα z * xrep z * dx z) =
      -∫ z in (0 : ℝ)..l, P.α z * d2α z * xrep z ^ 2 := by
  dsimp only; simp only [dirichletH10RepL_apply]; let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩
  let dα := derivWithin P.α (Icc 0 l); let d2α := iteratedDerivWithin 2 P.α (Icc 0 l)
  let xrep : ℝ → ℝ := fun z ↦
    W1p.intervalRepresentativeL P.hl (x.toW1p0 : W1p volume Ω 2) (projIcc 0 l P.hl.le z)
  let dx : ℝ → ℝ := (W1p.gradient (x.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
  have hα1 := P.hα.of_le one_le_two; have hdα1 := contDiffOn_derivWithin_one P.hl P.hα
  have hα_uIcc : ContDiffOn ℝ 1 P.α (uIcc 0 l) := by rwa [uIcc_of_le P.hl.le]
  have hdα_uIcc : ContDiffOn ℝ 1 dα (uIcc 0 l) := by rwa [uIcc_of_le P.hl.le]
  have hF_ac : AbsolutelyContinuousOnInterval (fun z ↦ P.α z * dα z * xrep z ^ 2) 0 l := by
    rw [show (fun z ↦ P.α z * dα z * xrep z ^ 2) = fun z ↦ (P.α z * dα z) * (xrep z * xrep z) by
      ext z; ring]
    have hx_ac :=
      W1p.absolutelyContinuousOnInterval_intervalRepresentativeL P.hl (x.toW1p0 : W1p volume Ω 2)
    exact (hα_uIcc.absolutelyContinuousOnInterval.fun_mul
      hdα_uIcc.absolutelyContinuousOnInterval).fun_mul (hx_ac.fun_mul hx_ac)
  have hderiv_ae : deriv (fun z ↦ P.α z * dα z * xrep z ^ 2) =ᵐ[volume.restrict (Ioo 0 l)]
      fun z ↦ (dα z ^ 2 + P.α z * d2α z) * xrep z ^ 2 + 2 * P.α z * dα z * xrep z * dx z := by
    filter_upwards [ae_restrict_of_ae (W1p.ae_hasDerivAt_intervalRepresentativeL P.hl
      (x.toW1p0 : W1p volume Ω 2)), ae_restrict_mem measurableSet_Ioo] with z hz_x hzI
    have hnhds : Icc 0 l ∈ 𝓝 z := Icc_mem_nhds hzI.1 hzI.2
    have hd_α : HasDerivAt P.α (dα z) z := by
      have hd1 := ((hα1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
      rwa [← derivWithin_of_mem_nhds hnhds] at hd1
    have hd_dα : HasDerivAt dα (d2α z) z := by
      have hd2 := ((hdα1.differentiableOn one_ne_zero).differentiableAt hnhds).hasDerivAt
      rw [← derivWithin_of_mem_nhds hnhds] at hd2
      dsimp only [d2α, dα]; rw [iteratedDerivWithin_succ, iteratedDerivWithin_one]
      simpa only [iteratedDerivWithin_one] using hd2
    have hdF := (hd_α.mul hd_dα).mul
      ((hz_x (uIoc_of_le P.hl.le ▸ Ioo_subset_Ioc_self hzI)).fun_pow 2)
    change deriv (P.α * dα * fun i ↦ _) z = _; rw [hdF.deriv]; dsimp [xrep, dx, Pi.mul_apply]; ring
  have hftc := hF_ac.integral_deriv_eq_sub
  rw [show P.α l * dα l * xrep l ^ 2 = 0 by dsimp [xrep]; rw [projIcc_of_mem P.hl.le
        (right_mem_Icc.mpr P.hl.le), ← dirichletH10RepL_apply, dirichletH10RepL_length]; ring,
    show P.α 0 * dα 0 * xrep 0 ^ 2 = 0 by dsimp [xrep]; rw [projIcc_of_mem P.hl.le
        (left_mem_Icc.mpr P.hl.le), ← dirichletH10RepL_apply, dirichletH10RepL_zero]; ring,
    sub_zero] at hftc
  rw [intervalIntegral_congr_ae_Ioo P.hl hderiv_ae] at hftc
  have hm_xrep : MemLp xrep 2 (volume.restrict (Ioo 0 l)) := memLp_of_continuousOn_Icc
    ((W1p.intervalRepresentativeL P.hl _).continuous.comp continuous_projIcc).continuousOn
  have hm_1 := memLp_continuousOn_mul hdα1.continuousOn hm_xrep
  have hm_2 : MemLp (fun z ↦ P.α z * dx z) 2 (volume.restrict (Ioo 0 l)) :=
    memLp_continuousOn_mul hα1.continuousOn (Lp.memLp _)
  have hm_3 := memLp_continuousOn_mul (hα1.continuousOn.mul
    (P.hα.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc P.hl))) hm_xrep
  rw [show (fun z ↦ (dα z ^ 2 + P.α z * d2α z) * xrep z ^ 2 + 2 * P.α z * dα z * xrep z * dx z) =
      fun z ↦ ((dα z * xrep z) ^ 2 + 2 * ((dα z * xrep z) * (P.α z * dx z))) +
        (P.α * d2α) z * xrep z * xrep z by ext z; dsimp [Pi.mul_apply]; ring] at hftc
  have hint_add := intervalIntegral.integral_add ((intervalIntegrable_sq_of_memLp P.hl hm_1).add
    ((intervalIntegrable_mul_of_memLp P.hl hm_1 hm_2).const_mul 2))
    (intervalIntegrable_mul_of_memLp P.hl hm_3 hm_xrep)
  dsimp only [dα, d2α] at hftc; rw [hint_add] at hftc
  linarith [intervalIntegral.integral_congr (μ := volume) (a := 0) (b := l)
    (f := fun z ↦ (dα z * xrep z) ^ 2 + 2 * ((dα z * xrep z) * (P.α z * dx z)))
    (g := fun z ↦ dα z ^ 2 * xrep z ^ 2 + 2 * P.α z * dα z * xrep z * dx z) (fun _ _ ↦ by ring),
    intervalIntegral.integral_congr (μ := volume) (a := 0) (b := l)
    (f := fun z ↦ (P.α * d2α) z * xrep z * xrep z)
    (g := fun z ↦ P.α z * d2α z * xrep z ^ 2) (fun _ _ ↦ by dsimp [Pi.mul_apply]; ring)]

private lemma jump_fst_grad_ae {l : ℝ} (P : CoupledParabolicSystem l)
    (x μ₁ : DirichletH10Space l) (y : ℝ) :
    let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩; let dα := derivWithin P.α (Icc 0 l)
    let xrep : ℝ → ℝ := fun r ↦ dirichletH10RepL P.hl x (projIcc 0 l P.hl.le r)
    let dx : ℝ → ℝ := (W1p.gradient (x.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
    let dβ : ℝ → ℝ := (W1p.gradient (P.β.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
    let dμ₁ : ℝ → ℝ := (W1p.gradient (μ₁.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
    let g₁ := mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) x + y • P.β + μ₁
    (W1p.gradient (g₁.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 l)] fun r ↦ (dα r * xrep r + P.α r * dx r) + y * dβ r + dμ₁ r := by
  dsimp only; let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩; let hα1 := P.hα.of_le one_le_two
  set g₁ := mulContDiffDirichletH10 P.hl hα1 x + y • P.β + μ₁
  have h1 : W1p.gradient (g₁.toW1p0 : W1p volume Ω 2) =
      W1p.gradient ((mulContDiffDirichletH10 P.hl hα1 x).toW1p0 : W1p volume Ω 2) +
        y • W1p.gradient (P.β.toW1p0 : W1p volume Ω 2) +
        W1p.gradient (μ₁.toW1p0 : W1p volume Ω 2) := by
    dsimp [g₁]; rw [← W1p.gradientL_apply, map_add, map_add, map_smul,
      W1p.gradientL_apply, W1p.gradientL_apply, W1p.gradientL_apply]
  have hlin : (W1p.gradient (g₁.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo 0 l)] fun r ↦
        W1p.gradient ((mulContDiffDirichletH10 P.hl hα1 x).toW1p0 : W1p volume Ω 2) r +
          y * (W1p.gradient (P.β.toW1p0 : W1p volume Ω 2) : ℝ → ℝ) r +
          (W1p.gradient (μ₁.toW1p0 : W1p volume Ω 2) : ℝ → ℝ) r := by
    rw [h1]
    filter_upwards [Lp.coeFn_add _ (W1p.gradient (μ₁.toW1p0 : W1p volume Ω 2)),
      Lp.coeFn_add (W1p.gradient ((mulContDiffDirichletH10 P.hl hα1 x).toW1p0 : W1p volume Ω 2))
        (y • W1p.gradient (P.β.toW1p0 : W1p volume Ω 2)),
      Lp.coeFn_smul y (W1p.gradient (P.β.toW1p0 : W1p volume Ω 2))] with r ha1 ha2 hsm
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul]
  filter_upwards [hlin, gradient_mulContDiffDirichletH10_ae P.hl hα1 x,
    ae_restrict_mem measurableSet_Ioo] with r hr hmul hrI
  exact hr.trans (by rw [hmul, derivWithin_of_mem_nhds (Icc_mem_nhds hrI.1 hrI.2)])

private lemma two_integral_mul_le_eps {l : ℝ} (hl : 0 < l) {f g : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 l))) (hg : MemLp g 2 (volume.restrict (Ioo 0 l)))
    {C A : ℝ} (hC : 0 ≤ C) (hf_le : l2NormIoo l f ≤ C * A) {ε : ℝ} (hε : 0 < ε) :
    2 * ∫ r in (0 : ℝ)..l, f r * g r ≤ ε * C * A ^ 2 + ε⁻¹ * C * l2NormIoo l g ^ 2 := by
  have hI : ∫ r in (0 : ℝ)..l, f r * g r ≤ C * A * l2NormIoo l g :=
    (le_abs_self _).trans ((abs_integral_mul_le_l2NormIoo hl hf hg).trans
      (mul_le_mul_of_nonneg_right hf_le (l2NormIoo_nonneg _ _)))
  have hmul := mul_le_mul_of_nonneg_left (two_mul_le_eps hε A (l2NormIoo l g)) hC; nlinarith

private lemma l2NormIoo_mul_continuousOn_le {l : ℝ} (hl : 0 < l) {c u : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 l)) (hu : MemLp u 2 (volume.restrict (Ioo 0 l))) :
    l2NormIoo l (fun r ↦ c r * u r) ≤ supNormIcc l c * l2NormIoo l u := by
  have hm_cu := memLp_continuousOn_mul hc hu
  refine (sq_le_sq₀ (l2NormIoo_nonneg _ _)
    (mul_nonneg (supNormIcc_nonneg hl hc) (l2NormIoo_nonneg _ _))).mp ?_
  rw [l2NormIoo_sq hl, mul_pow, l2NormIoo_sq hl, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hl.le (intervalIntegrable_sq_of_memLp hl hm_cu)
    ((intervalIntegrable_sq_of_memLp hl hu).const_mul _) fun r hr ↦ ?_
  rw [mul_pow]; exact mul_le_mul_of_nonneg_right
    (sq_abs (c r) ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_le_supNormIcc hc hr) 2) (sq_nonneg _)

private lemma integral_sq_two_add {l : ℝ} (hl : 0 < l) {u v : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 l))) (hv : MemLp v 2 (volume.restrict (Ioo 0 l))) :
    ∫ r in (0 : ℝ)..l, (u r + v r) ^ 2 =
      (∫ r in (0 : ℝ)..l, u r ^ 2) + (∫ r in (0 : ℝ)..l, v r ^ 2) +
        2 * ∫ r in (0 : ℝ)..l, u r * v r := by
  have hi_u := intervalIntegrable_sq_of_memLp hl hu
  have hi_v := intervalIntegrable_sq_of_memLp hl hv
  rw [show (fun r ↦ (u r + v r) ^ 2) = fun r ↦ (u r ^ 2 + v r ^ 2) + 2 * (u r * v r) by ext r; ring,
    intervalIntegral.integral_add (hi_u.add hi_v)
      ((intervalIntegrable_mul_of_memLp hl hu hv).const_mul 2),
    intervalIntegral.integral_add hi_u hi_v, intervalIntegral.integral_const_mul]

private lemma integral_sq_four_add {l : ℝ} (hl : 0 < l) {a b c d : ℝ → ℝ}
    (ha : MemLp a 2 (volume.restrict (Ioo 0 l))) (hb : MemLp b 2 (volume.restrict (Ioo 0 l)))
    (hc : MemLp c 2 (volume.restrict (Ioo 0 l))) (hd : MemLp d 2 (volume.restrict (Ioo 0 l))) :
    ∫ r in (0 : ℝ)..l, ((a r + b r) + c r + d r) ^ 2 =
      (∫ r in (0 : ℝ)..l, (a r ^ 2 + 2 * a r * b r)) +
      (∫ r in (0 : ℝ)..l, b r ^ 2) + (∫ r in (0 : ℝ)..l, c r ^ 2) + (∫ r in (0 : ℝ)..l, d r ^ 2) +
      2 * (∫ r in (0 : ℝ)..l, a r * c r) + 2 * (∫ r in (0 : ℝ)..l, b r * c r) +
      2 * (∫ r in (0 : ℝ)..l, a r * d r) + 2 * (∫ r in (0 : ℝ)..l, b r * d r) +
      2 * (∫ r in (0 : ℝ)..l, c r * d r) := by
  have i_ac := intervalIntegrable_mul_of_memLp hl ha hc
  have i_bc := intervalIntegrable_mul_of_memLp hl hb hc
  have i_ad := intervalIntegrable_mul_of_memLp hl ha hd
  have i_bd := intervalIntegrable_mul_of_memLp hl hb hd
  have i_cd := intervalIntegrable_mul_of_memLp hl hc hd
  rw [integral_sq_two_add hl (u := fun r ↦ a r + b r + c r) (v := d) ((ha.add hb).add hc) hd,
    integral_sq_two_add hl (u := fun r ↦ a r + b r) (v := c) (ha.add hb) hc,
    integral_sq_two_add hl ha hb,
    show (∫ r in (0 : ℝ)..l, (a r + b r) * c r) =
        (∫ r in (0 : ℝ)..l, a r * c r) + ∫ r in (0 : ℝ)..l, b r * c r by
      simpa only [add_mul] using intervalIntegral.integral_add i_ac i_bc,
    show (∫ r in (0 : ℝ)..l, ((a r + b r) + c r) * d r) =
        (∫ r in (0 : ℝ)..l, a r * d r) + (∫ r in (0 : ℝ)..l, b r * d r) +
          ∫ r in (0 : ℝ)..l, c r * d r by
      rw [show (fun r ↦ ((a r + b r) + c r) * d r) =
            fun r ↦ (a r * d r + b r * d r) + c r * d r by ext r; ring,
        intervalIntegral.integral_add (i_ad.add i_bd) i_cd,
        intervalIntegral.integral_add i_ad i_bd],
    show (∫ r in (0 : ℝ)..l, (a r ^ 2 + 2 * a r * b r)) =
        (∫ r in (0 : ℝ)..l, a r ^ 2) + 2 * ∫ r in (0 : ℝ)..l, a r * b r by
      rw [show (fun r ↦ a r ^ 2 + 2 * a r * b r) = fun r ↦ a r ^ 2 + 2 * (a r * b r) by ext r; ring,
        intervalIntegral.integral_add (intervalIntegrable_sq_of_memLp hl ha)
          ((intervalIntegrable_mul_of_memLp hl ha hb).const_mul 2),
        intervalIntegral.integral_const_mul]]
  ring

private lemma two_mul_y_integral_le {l : ℝ} (hl : 0 < l) {f u : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 l))) (hu : MemLp u 2 (volume.restrict (Ioo 0 l)))
    {B : ℝ} (hu_le : l2NormIoo l u ≤ B) (y : ℝ) :
    2 * y * ∫ r in (0 : ℝ)..l, f r * u r ≤ 2 * (l2NormIoo l f * B) * |y| := by
  have hcs := (abs_integral_mul_le_l2NormIoo hl hf hu).trans
    (mul_le_mul_of_nonneg_left hu_le (l2NormIoo_nonneg _ _))
  have habs := le_abs_self (2 * y * ∫ r in (0 : ℝ)..l, f r * u r)
  rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le] at habs
  have := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 * |y|); nlinarith

private lemma two_integral_mul_grad_le_eps {l : ℝ} (hl : 0 < l) {c u dμ₁ : ℝ → ℝ}
    (hc : ContinuousOn c (Icc 0 l)) (hu : MemLp u 2 (volume.restrict (Ioo 0 l)))
    (hdμ₁ : MemLp dμ₁ 2 (volume.restrict (Ioo 0 l)))
    {K A : ℝ} (hu_le : l2NormIoo l u ≤ K * A) {ε : ℝ} (hε : 0 < ε) :
    2 * ∫ r in (0 : ℝ)..l, (c r * u r) * dμ₁ r ≤
      ε * (K ^ 2 * supNormIcc l c) * A ^ 2 + ε⁻¹ * supNormIcc l c * l2NormIoo l dμ₁ ^ 2 := by
  have hsup := supNormIcc_nonneg hl hc
  have h := two_integral_mul_le_eps hl (memLp_continuousOn_mul hc hu) hdμ₁ hsup
    ((l2NormIoo_mul_continuousOn_le hl hc hu).trans (mul_le_mul_of_nonneg_left hu_le hsup)) hε
  convert h using 1; ring

/-- First-component expansion of `‖(coupledJump P z μ).ofLp.1‖_{H₀¹}²` (`ISS-2.tex:1378--1389`). -/
private lemma jump_fst_norm_sq_le {l : ℝ} (P : CoupledParabolicSystem l)
    (x μ₁ : DirichletH10Space l) (y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    let dα := derivWithin P.α (Icc 0 l); let d2α := iteratedDerivWithin 2 P.α (Icc 0 l)
    let dβ := (W1p.gradient (P.β.toW1p0 : W1p volume ⟨Ioo 0 l, isOpen_Ioo⟩ 2) : ℝ → ℝ)
    let g₂₀ := ∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l x r
    ‖mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) x + y • P.β + μ₁‖ ^ 2 +
        2 * (P.δ * y) * g₂₀ ≤
      (supNormIcc l P.α ^ 2 + (l / Real.pi) ^ 2 * supNormIcc l (fun r ↦ P.α r * d2α r) +
        ε * ((l / Real.pi) ^ 2 * supNormIcc l dα + supNormIcc l P.α)) * ‖x‖ ^ 2 +
      2 * (l2NormIoo l (fun r ↦ dα r * dβ r + P.γ r * P.δ) * (l / Real.pi) +
        l2NormIoo l (fun r ↦ P.α r * dβ r)) * ‖x‖ * |y| +
      (‖P.β‖ ^ 2 + ε * ‖P.β‖) * y ^ 2 +
      (1 + ε⁻¹ * (supNormIcc l dα + ‖P.β‖ + supNormIcc l P.α)) * ‖μ₁‖ ^ 2 := by
  dsimp only; let Ω : Opens ℝ := ⟨Ioo 0 l, isOpen_Ioo⟩
  let dα := derivWithin P.α (Icc 0 l); let d2α := iteratedDerivWithin 2 P.α (Icc 0 l)
  let xrep : ℝ → ℝ := fun r ↦ dirichletH10RepL P.hl x (projIcc 0 l P.hl.le r)
  let dx : ℝ → ℝ := (W1p.gradient (x.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
  let dβ : ℝ → ℝ := (W1p.gradient (P.β.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
  let dμ₁ : ℝ → ℝ := (W1p.gradient (μ₁.toW1p0 : W1p volume Ω 2) : ℝ → ℝ)
  have hα1 := P.hα.of_le one_le_two; have hdα1 := contDiffOn_derivWithin_one P.hl P.hα
  have hm_xrep : MemLp xrep 2 (volume.restrict (Ioo 0 l)) := memLp_of_continuousOn_Icc
    ((dirichletH10RepL P.hl x).continuous.comp continuous_projIcc).continuousOn
  have hm_dx : MemLp dx 2 (volume.restrict (Ioo 0 l)) := Lp.memLp _
  have hm_dβ : MemLp dβ 2 (volume.restrict (Ioo 0 l)) := Lp.memLp _
  have hm_dμ₁ : MemLp dμ₁ 2 (volume.restrict (Ioo 0 l)) := Lp.memLp _
  have hm_A := memLp_continuousOn_mul hdα1.continuousOn hm_xrep
  have hm_B := memLp_continuousOn_mul hα1.continuousOn hm_dx; have hm_C := hm_dβ.const_mul y
  have hm_γδ : MemLp (fun r ↦ P.γ r * P.δ) 2 (volume.restrict (Ioo 0 l)) :=
    ((Lp.memLp P.γ).const_mul P.δ).ae_eq (ae_of_all _ fun r ↦ mul_comm P.δ (P.γ r))
  set g₁ := mulContDiffDirichletH10 P.hl hα1 x + y • P.β + μ₁
  have hg₁_sq : ‖g₁‖ ^ 2 =
      ∫ r in (0 : ℝ)..l, ((dα r * xrep r + P.α r * dx r) + y * dβ r + dμ₁ r) ^ 2 := by
    rw [norm_dirichletH10Space_sq_eq_integral P.hl.le g₁]
    exact intervalIntegral_congr_ae_Ioo P.hl
      ((jump_fst_grad_ae P x μ₁ y).mono fun r hr ↦ congrArg (· ^ 2) hr)
  have hxrep_l2 : l2NormIoo l xrep = ‖dirichletH10ToL2L l x‖ := by
    rw [← l2NormIoo_toLp P.hl hm_xrep, show hm_xrep.toLp xrep = dirichletH10ToL2L l x from
      Lp.ext (hm_xrep.coeFn_toLp.trans (dirichletH10ToL2L_ae_eq_dirichletH10RepL P.hl x).symm)]
  have hxrep_le : l2NormIoo l xrep ≤ (l / Real.pi) * ‖x‖ :=
    hxrep_l2 ▸ norm_dirichletH10ToL2L_le P.hl x
  have hdx_norm : l2NormIoo l dx = ‖x‖ := by rw [l2NormIoo_lp P.hl, ← norm_dirichletH10Space_eq]
  have hdβ_norm : l2NormIoo l dβ = ‖P.β‖ := by rw [l2NormIoo_lp P.hl, ← norm_dirichletH10Space_eq]
  have hdμ₁_norm : l2NormIoo l dμ₁ = ‖μ₁‖ := by rw [l2NormIoo_lp P.hl, ← norm_dirichletH10Space_eq]
  have h_AB : (∫ r in (0 : ℝ)..l, ((dα r * xrep r) ^ 2 + 2 * (dα r * xrep r) * (P.α r * dx r))) ≤
      (l / Real.pi) ^ 2 * supNormIcc l (fun r ↦ P.α r * d2α r) * ‖x‖ ^ 2 := by
    have h_ibp := ibp_alpha_mul_deriv_alpha_sq P x; dsimp only at h_ibp
    change ∫ z in (0 : ℝ)..l, _ = -∫ z in (0 : ℝ)..l, P.α z * d2α z * xrep z ^ 2 at h_ibp
    rw [show (fun r ↦ (dα r * xrep r) ^ 2 + 2 * (dα r * xrep r) * (P.α r * dx r)) =
        fun r ↦ dα r ^ 2 * xrep r ^ 2 + 2 * P.α r * dα r * xrep r * dx r by ext r; ring, h_ibp]
    have h1 : -∫ r in (0 : ℝ)..l, P.α r * d2α r * xrep r ^ 2 ≤
        ∫ r in (0 : ℝ)..l, |P.α r * d2α r * xrep r ^ 2| :=
      (neg_le_abs _).trans (intervalIntegral.abs_integral_le_integral_abs P.hl.le)
    have hαd2_cont : ContinuousOn (fun r ↦ P.α r * d2α r) (Icc 0 l) := hα1.continuousOn.mul
      (P.hα.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc P.hl))
    have hi_abs : IntegrableOn (fun r ↦ |P.α r * d2α r * xrep r ^ 2|) (Ioo 0 l) volume := by
      simpa only [IntegrableOn, Real.norm_eq_abs, Pi.mul_apply, mul_assoc, sq] using
        ((memLp_continuousOn_mul hαd2_cont hm_xrep).integrable_mul hm_xrep).norm
    have hm := intervalIntegral.integral_mono_on P.hl.le
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le P.hl.le).mpr hi_abs)
      ((intervalIntegrable_sq_of_memLp P.hl hm_xrep).const_mul _) fun r hr ↦ by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (xrep r))]
        exact mul_le_mul_of_nonneg_right (abs_le_supNormIcc hαd2_cont hr) (sq_nonneg (xrep r))
    rw [intervalIntegral.integral_const_mul, ← l2NormIoo_sq P.hl] at hm
    have hmul := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (l2NormIoo_nonneg l xrep) hxrep_le 2)
      (supNormIcc_nonneg P.hl hαd2_cont)
    convert h1.trans (hm.trans hmul) using 1; ring
  have h_B2 : (∫ r in (0 : ℝ)..l, (P.α r * dx r) ^ 2) ≤ supNormIcc l P.α ^ 2 * ‖x‖ ^ 2 := by
    have h1 := l2NormIoo_mul_continuousOn_le P.hl hα1.continuousOn hm_dx; rw [hdx_norm] at h1
    have hsq := pow_le_pow_left₀ (l2NormIoo_nonneg _ _) h1 2
    rw [l2NormIoo_sq P.hl] at hsq; nlinarith
  have h_C2 : (∫ r in (0 : ℝ)..l, (y * dβ r) ^ 2) = ‖P.β‖ ^ 2 * y ^ 2 := by
    rw [show (fun r ↦ (y * dβ r) ^ 2) = fun r ↦ y ^ 2 * dβ r ^ 2 by ext r; ring,
      intervalIntegral.integral_const_mul, ← l2NormIoo_sq P.hl, hdβ_norm, mul_comm]
  have h_D2 : (∫ r in (0 : ℝ)..l, dμ₁ r ^ 2) = ‖μ₁‖ ^ 2 := by
    rw [← l2NormIoo_sq P.hl, hdμ₁_norm]
  have h_AC_γ : 2 * (∫ r in (0 : ℝ)..l, (dα r * xrep r) * (y * dβ r)) +
      2 * (P.δ * y) * (∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l x r) ≤
      2 * (l2NormIoo l (fun r ↦ dα r * dβ r + P.γ r * P.δ) * (l / Real.pi)) * ‖x‖ * |y| := by
    have hg₂₀_eq : (∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l x r) =
        ∫ r in (0 : ℝ)..l, P.γ r * xrep r := intervalIntegral_congr_ae_Ioo P.hl
      ((dirichletH10ToL2L_ae_eq_dirichletH10RepL P.hl x).mono fun r hr ↦ by
        change P.γ r * dirichletH10ToL2L l x r = P.γ r * xrep r; rw [hr])
    have hac_eq : (∫ r in (0 : ℝ)..l, (dα r * xrep r) * (y * dβ r)) =
        y * ∫ r in (0 : ℝ)..l, (dα r * dβ r) * xrep r := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hsum_eq : 2 * (y * ∫ r in (0 : ℝ)..l, (dα r * dβ r) * xrep r) +
        2 * (P.δ * y) * ∫ r in (0 : ℝ)..l, P.γ r * xrep r =
        2 * y * ∫ r in (0 : ℝ)..l, (dα r * dβ r + P.γ r * P.δ) * xrep r := by
      rw [show (fun r ↦ (dα r * dβ r + P.γ r * P.δ) * xrep r) =
          fun r ↦ (dα r * dβ r) * xrep r + (P.γ r * P.δ) * xrep r by ext r; ring,
        intervalIntegral.integral_add
          (intervalIntegrable_mul_of_memLp P.hl (memLp_continuousOn_mul hdα1.continuousOn hm_dβ)
            hm_xrep)
          (intervalIntegrable_mul_of_memLp P.hl hm_γδ hm_xrep),
        show (∫ r in (0 : ℝ)..l, (P.γ r * P.δ) * xrep r) =
          P.δ * ∫ r in (0 : ℝ)..l, P.γ r * xrep r by
            rw [← intervalIntegral.integral_const_mul]
            exact intervalIntegral.integral_congr fun _ _ ↦ by ring]; ring
    rw [hg₂₀_eq, hac_eq, hsum_eq]
    exact (two_mul_y_integral_le P.hl (f := fun r ↦ dα r * dβ r + P.γ r * P.δ)
      (((memLp_continuousOn_mul hdα1.continuousOn hm_dβ).add hm_γδ).ae_eq
        (ae_of_all _ fun _ ↦ rfl)) hm_xrep hxrep_le y).trans_eq (by ring)
  have h_BC : 2 * (∫ r in (0 : ℝ)..l, (P.α r * dx r) * (y * dβ r)) ≤
      2 * l2NormIoo l (fun r ↦ P.α r * dβ r) * ‖x‖ * |y| := by
    rw [show (∫ r in (0 : ℝ)..l, (P.α r * dx r) * (y * dβ r)) =
        y * ∫ r in (0 : ℝ)..l, (P.α r * dβ r) * dx r by
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_congr fun _ _ ↦ by ring, ← mul_assoc]
    exact (two_mul_y_integral_le P.hl (memLp_continuousOn_mul hα1.continuousOn hm_dβ)
      hm_dx (le_of_eq hdx_norm) y).trans_eq (by ring)
  have h_AD := two_integral_mul_grad_le_eps P.hl hdα1.continuousOn hm_xrep hm_dμ₁ hxrep_le hε
  have h_BD := two_integral_mul_grad_le_eps P.hl hα1.continuousOn hm_dx hm_dμ₁
    (by rw [one_mul, hdx_norm]) hε
  rw [hdμ₁_norm] at h_AD h_BD; rw [one_pow, one_mul] at h_BD
  have h_CD : 2 * (∫ r in (0 : ℝ)..l, (y * dβ r) * dμ₁ r) ≤
      ε * ‖P.β‖ * y ^ 2 + ε⁻¹ * ‖P.β‖ * ‖μ₁‖ ^ 2 := by
    have hC_le : l2NormIoo l (fun r ↦ y * dβ r) ≤ ‖P.β‖ * |y| := by
      refine (sq_le_sq₀ (l2NormIoo_nonneg _ _) (mul_nonneg (norm_nonneg _) (abs_nonneg _))).mp ?_
      rw [l2NormIoo_sq P.hl, mul_pow, sq_abs, ← hdβ_norm, l2NormIoo_sq P.hl,
        mul_comm _ (y ^ 2), ← intervalIntegral.integral_const_mul]
      exact le_of_eq (intervalIntegral.integral_congr fun _ _ ↦ by ring)
    have h := two_integral_mul_le_eps P.hl hm_C hm_dμ₁ (norm_nonneg P.β) hC_le hε
    rwa [hdμ₁_norm, sq_abs] at h
  change ‖g₁‖ ^ 2 + 2 * (P.δ * y) * (∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l x r) ≤ _
  rw [hg₁_sq, integral_sq_four_add P.hl hm_A hm_B hm_C hm_dμ₁]; linarith

private lemma matB_quad_expand {l : ℝ} (P : CoupledParabolicSystem l) (ε u v : ℝ) :
    (![u, |v|] : Fin 2 → ℝ) ⬝ᵥ ((matB0 P + ε • matB1 P) *ᵥ ![u, |v|]) =
      matB0 P 0 0 * u ^ 2 + 2 * matB0 P 0 1 * u * |v| + matB0 P 1 1 * v ^ 2 +
        ε * (matB1 P 0 0 * u ^ 2 + matB1 P 1 1 * v ^ 2) := by
  have h01 : matB0 P 1 0 = matB0 P 0 1 := rfl
  simp only [dotProduct, Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, h01,
    show matB1 P 0 1 = 0 from rfl, show matB1 P 1 0 = 0 from rfl, mul_zero, add_zero]
  linear_combination (matB0 P 1 1 + ε * matB1 P 1 1) * sq_abs v

/-- Quadratic jump bound `\eqref{App2}` (`ISS-2.tex:1376--1421`) for `coupledJump P z μ`. -/
theorem vJump_bound {l : ℝ} (P : CoupledParabolicSystem l) (z μ : CoupledState l)
    {ε : ℝ} (hε : 0 < ε) :
    let ζ : Fin 2 → ℝ := ![‖z.ofLp.1‖, |z.ofLp.2|]
    vH1 l (coupledJump P z μ) ≤
      ζ ⬝ᵥ ((matB0 P + ε • matB1 P) *ᵥ ζ) + kappaParam P ε * ‖μ‖ ^ 2 := by
  dsimp only; set x := z.ofLp.1; set y := z.ofLp.2; set μ₁ := μ.ofLp.1; set μ₂ := μ.ofLp.2
  let dα := derivWithin P.α (Icc 0 l)
  have hlp_nn : 0 ≤ l / Real.pi := div_nonneg P.hl.le Real.pi_pos.le
  set g₂₀ := ∫ r in (0 : ℝ)..l, P.γ r * dirichletH10ToL2L l x r
  have hg₁_bd := jump_fst_norm_sq_le P x μ₁ y hε; dsimp only at hg₁_bd
  have hg₂₀_abs : |g₂₀| ≤ ‖P.γ‖ * ((l / Real.pi) * ‖x‖) := by
    dsimp [g₂₀]; rw [l2_integral_eq_inner P.hl]; exact (abs_real_inner_le_norm P.γ _).trans
      (mul_le_mul_of_nonneg_left (norm_dirichletH10ToL2L_le P.hl x) (norm_nonneg _))
  have hg₂₀_sq : g₂₀ ^ 2 ≤ (l / Real.pi) ^ 2 * ‖P.γ‖ ^ 2 * ‖x‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hg₂₀_abs 2; rw [sq_abs] at h1; nlinarith
  have hg₂₀_μ₂ : 2 * g₂₀ * μ₂ ≤
      ε * (‖P.γ‖ * (l / Real.pi) ^ 2) * ‖x‖ ^ 2 + ε⁻¹ * ‖P.γ‖ * μ₂ ^ 2 := by
    have habs := le_abs_self (2 * g₂₀ * μ₂); rw [abs_mul, abs_mul, abs_of_nonneg two_pos.le] at habs
    have hy := two_mul_le_eps hε ((l / Real.pi) * ‖x‖) |μ₂|; rw [sq_abs] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (norm_nonneg P.γ); nlinarith [abs_nonneg μ₂]
  have hδy_μ₂ : 2 * (P.δ * y) * μ₂ ≤ ε * |P.δ| * y ^ 2 + ε⁻¹ * |P.δ| * μ₂ ^ 2 := by
    have habs := le_abs_self (2 * (P.δ * y) * μ₂)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg two_pos.le] at habs
    have hy := two_mul_le_eps hε |y| |μ₂|; rw [sq_abs, sq_abs] at hy
    have hmul := mul_le_mul_of_nonneg_left hy (abs_nonneg P.δ); nlinarith
  have hμ_sq : ‖μ₁‖ ^ 2 + μ₂ ^ 2 = ‖μ‖ ^ 2 := by simpa only [vH1, μ₁, μ₂] using vH1_eq_norm_sq μ
  have hμ_bd : (1 + ε⁻¹ * (supNormIcc l dα + ‖P.β‖ + supNormIcc l P.α)) * ‖μ₁‖ ^ 2 +
      (1 + ε⁻¹ * (|P.δ| + ‖P.γ‖)) * μ₂ ^ 2 ≤ kappaParam P ε * ‖μ‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left (1 + (ε⁻¹ * (supNormIcc l dα + ‖P.β‖) +
      ε⁻¹ * supNormIcc l P.α)) (1 + ε⁻¹ * (|P.δ| + ‖P.γ‖))) (sq_nonneg ‖μ₁‖)
    have h2 := mul_le_mul_of_nonneg_right (le_max_right (1 + (ε⁻¹ * (supNormIcc l dα + ‖P.β‖) +
      ε⁻¹ * supNormIcc l P.α)) (1 + ε⁻¹ * (|P.δ| + ‖P.γ‖))) (sq_nonneg μ₂)
    dsimp [kappaParam]; rw [← hμ_sq, mul_add]
    linarith [mul_add ε⁻¹ (supNormIcc l dα + ‖P.β‖) (supNormIcc l P.α)]
  change ‖mulContDiffDirichletH10 P.hl (P.hα.of_le one_le_two) x + y • P.β + μ₁‖ ^ 2 +
    (g₂₀ + P.δ * y + μ₂) ^ 2 ≤ _
  rw [show (g₂₀ + P.δ * y + μ₂) ^ 2 = g₂₀ ^ 2 + P.δ ^ 2 * y ^ 2 + μ₂ ^ 2 +
      2 * (P.δ * y) * g₂₀ + 2 * g₂₀ * μ₂ + 2 * (P.δ * y) * μ₂ by ring, matB_quad_expand]
  dsimp [matB0, matB1]; rw [symMat2_00, symMat2_01, symMat2_11, symMat2_00, symMat2_11]; linarith

private lemma vJump_bound_of_quad_le {l : ℝ} (P : CoupledParabolicSystem l)
    {z μ : CoupledState l} {ε c : ℝ} (hε : 0 < ε)
    (hμ : Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖)
    (hquad : matB0 P 0 0 * ‖z.ofLp.1‖ ^ 2 + 2 * matB0 P 0 1 * ‖z.ofLp.1‖ * |z.ofLp.2| +
      matB0 P 1 1 * z.ofLp.2 ^ 2 ≤ c * vH1 l z) :
    vH1 l (coupledJump P z μ) ≤ (c + ε * (1 + matB1Norm P)) * vH1 l z := by
  have hjb := vJump_bound P z μ hε; dsimp only at hjb; rw [matB_quad_expand] at hjb
  have hB1_le : matB1 P 0 0 * ‖z.ofLp.1‖ ^ 2 + matB1 P 1 1 * z.ofLp.2 ^ 2 ≤
      matB1Norm P * vH1 l z := by
    dsimp [matB1Norm, vH1]; nlinarith [le_max_left (matB1 P 0 0) (matB1 P 1 1),
      le_max_right (matB1 P 0 0) (matB1 P 1 1), sq_nonneg ‖z.ofLp.1‖, sq_nonneg z.ofLp.2]
  have hμ_sq : kappaParam P ε * ‖μ‖ ^ 2 ≤ ε * vH1 l z := by
    have hκ := (kappaParam_pos P hε).le
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hμ 2) hε.le
    rw [mul_pow, Real.sq_sqrt (by positivity), ← vH1_eq_norm_sq (z := z)] at h1
    rw [show ε * (ε⁻¹ * kappaParam P ε * ‖μ‖ ^ 2) = kappaParam P ε * ‖μ‖ ^ 2 by
      field_simp [hε.ne']] at h1; linarith
  nlinarith

/-- Region $G^+$ jump bound in case (a) (`symMat2EigvecSign B₀ ≥ 0`, `ISS-2.tex:1488--1496`). -/
theorem vJump_case_a_Gplus {l : ℝ} (P : CoupledParabolicSystem l)
    {z μ : CoupledState l} {ε : ℝ} (hε : 0 < ε)
    (hμ : Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖) :
    vH1 l (coupledJump P z μ) ≤ (matB0MaxEig P + ε * (1 + matB1Norm P)) * vH1 l z := by
  have hq := symMat2_quad_le_maxEig (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) ‖z.ofLp.1‖ |z.ofLp.2|
  rw [sq_abs] at hq; exact vJump_bound_of_quad_le P hε hμ hq

/-- Region $G^-$ jump bound in case (a) (`symMat2EigvecSign B₀ ≥ 0`, `ISS-2.tex:1498--1505`). -/
theorem vJump_case_a_Gminus {l : ℝ} (P : CoupledParabolicSystem l)
    (hB0_sign : 0 ≤ symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1))
    {z μ : CoupledState l} (hW : wH1 l z ≤ 0) {ε : ℝ} (hε : 0 < ε)
    (hμ : Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖) :
    vH1 l (coupledJump P z μ) ≤ (sigmaParam P / 2 + ε * (1 + matB1Norm P)) * vH1 l z := by
  have hy_le : |z.ofLp.2| ≤ ‖z.ofLp.1‖ := (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    (by rw [sq_abs]; linarith [show z.ofLp.2 ^ 2 - ‖z.ofLp.1‖ ^ 2 ≤ 0 from hW])
  have hcone := symMat2_quad_Gminus_of_eigvec_nonneg (matB0_entries_nonneg P).2.1 hB0_sign
    (abs_nonneg _) hy_le
  rw [sq_abs] at hcone; exact vJump_bound_of_quad_le P hε hμ hcone

/-- Region $G^+$ jump bound in case (b) (`symMat2EigvecSign B₀ < 0`, `ISS-2.tex:1509--1516`). -/
theorem vJump_case_b_Gplus {l : ℝ} (P : CoupledParabolicSystem l)
    (hB0_sign : symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) < 0)
    {z μ : CoupledState l} (hW : 0 ≤ wH1 l z) {ε : ℝ} (hε : 0 < ε)
    (hμ : Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖) :
    vH1 l (coupledJump P z μ) ≤ (sigmaParam P / 2 + ε * (1 + matB1Norm P)) * vH1 l z := by
  have hx_le : ‖z.ofLp.1‖ ≤ |z.ofLp.2| := (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    (by rw [sq_abs]; linarith [show 0 ≤ z.ofLp.2 ^ 2 - ‖z.ofLp.1‖ ^ 2 from hW])
  have hcone := symMat2_quad_Gplus_of_eigvec_neg (matB0_entries_nonneg P).2.1 hB0_sign
    (norm_nonneg _) hx_le
  rw [sq_abs] at hcone; exact vJump_bound_of_quad_le P hε hμ hcone

/-- Region $G^-$ jump bound in case (b) (`symMat2EigvecSign B₀ < 0`, `ISS-2.tex:1518--1526`). -/
theorem vJump_case_b_Gminus {l : ℝ} (P : CoupledParabolicSystem l)
    {z μ : CoupledState l} {ε : ℝ} (hε : 0 < ε)
    (hμ : Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖) :
    vH1 l (coupledJump P z μ) ≤ (matB0MaxEig P + ε * (1 + matB1Norm P)) * vH1 l z :=
  vJump_case_a_Gplus P hε hμ

end JumpBound

/-! ### 5. ISS-Lyapunov and Chetaev Pair Verification (`Proposition3`) -/

section Proposition3

private lemma isClassKInf_sq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) :=
  ⟨⟨(continuous_pow 2).continuousOn, zero_pow two_ne_zero,
    fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha two_ne_zero⟩, tendsto_pow_atTop two_ne_zero⟩

private lemma sigmaParam_nonneg {l : ℝ} (P : CoupledParabolicSystem l) : 0 ≤ sigmaParam P := by
  have hb := matB0_entries_nonneg P; dsimp [sigmaParam]; linarith

private lemma matB0MaxEig_nonneg {l : ℝ} (P : CoupledParabolicSystem l) : 0 ≤ matB0MaxEig P := by
  have hb := matB0_entries_nonneg P
  have hq := symMat2_quad_le_maxEig (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) 1 0
  dsimp [matB0MaxEig]; nlinarith

private lemma coupled_isISSLyapunovFunction_of_jump {l : ℝ} (P : CoupledParabolicSystem l)
    (hA0_sign : 0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2))
    {ε : ℝ} (hε : 0 < ε) (hε_lt : 2 * ε < varthetaParam P)
    {ψ₁ ψ₂ : ℝ → ℝ} (hψ₁ : IsClassP ψ₁) (hψ₂ : IsClassP ψ₂)
    (hjump₁ : ∀ (z μ : CoupledState l), wH1 l z ≤ 0 →
      Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖ → vH1 l (coupledJump P z μ) ≤ ψ₁ (vH1 l z))
    (hjump₂ : ∀ (z μ : CoupledState l), 0 ≤ wH1 l z →
      Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖ → vH1 l (coupledJump P z μ) ≤ ψ₂ (vH1 l z)) :
    let cχ := max ε⁻¹ (Real.sqrt (ε⁻¹ * kappaParam P ε))
    IsISSLyapunovFunction (coupledEval₁ (l := l)) (coupledFlow P) (fun _ _ _ ↦ ⊤)
      (coupledJump P) (vH1 l) (wH1 l) (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) (fun r ↦ cχ * r)
      (fun s ↦ (varthetaParam P - 2 * ε) * s) (fun s ↦ (matA0MaxEig P + 2 * ε) * s) ψ₁ ψ₂ := by
  dsimp only; set cχ := max ε⁻¹ (Real.sqrt (ε⁻¹ * kappaParam P ε))
  have hcχ : 0 < cχ := lt_of_lt_of_le (inv_pos.mpr hε) (le_max_left _ _)
  have hA0_nn : 0 ≤ matA0MaxEig P := by
    have hq := symMat2_quad_le_maxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2) 0 1
    rw [matA0MaxEig_eq]; nlinarith [sq_nonneg P.c]
  have hcont_V : Continuous (vH1 l) := by
    rw [show vH1 l = fun z ↦ ‖z‖ ^ 2 from funext vH1_eq_norm_sq]; exact continuous_norm.pow 2
  have hcont_W : Continuous (wH1 l) := by
    have hsnd_lip : LipschitzWith 1 (fun z : CoupledState l ↦ z.ofLp.2) :=
      LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
        simpa [Real.dist_eq, dist_eq_norm] using coupledState_abs_snd_le (z₁ - z₂)
    rw [show wH1 l = fun z ↦ 2 * z.ofLp.2 ^ 2 - ‖z‖ ^ 2 from funext fun z ↦ by
      dsimp [wH1]; rw [WithLp.prod_norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]; ring]
    exact (continuous_const.mul (hsnd_lip.continuous.pow 2)).sub (continuous_norm.pow 2)
  have hχ_jump : ∀ z μ : CoupledState l, cχ * ‖μ‖ ≤ ‖z‖ →
      Real.sqrt (ε⁻¹ * kappaParam P ε) * ‖μ‖ ≤ ‖z‖ := fun _ μ h ↦
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg μ)).trans h
  refine ⟨hcont_V, hcont_W, by simp [wH1], ⟨0, by simp [wH1]⟩, ⟨0, by simp [wH1]⟩,
    isClassKInf_sq, isClassKInf_sq, ODE.isClassKInf_mul_left hcχ,
    isClassP_mul_left (by linarith), isClassP_mul_left (by linarith), hψ₁, hψ₂,
    fun z ↦ ⟨by rw [vH1_eq_norm_sq], by rw [vH1_eq_norm_sq]⟩, ?_,
    fun z μ hW hχ ↦ hjump₁ z μ hW (hχ_jump z μ hχ),
    fun z μ hW hχ ↦ hjump₂ z μ hW (hχ_jump z μ hχ)⟩
  intro z₀ d₁ T _ _
  refine ⟨hcont_V.comp_continuousOn ((coupledFlow_continuousOn_Ici P 0 z₀ d₁).mono fun _ h ↦ h.1),
    hcont_W.comp_continuousOn ((coupledFlow_continuousOn_Ici P 0 z₀ d₁).mono fun _ h ↦ h.1),
    fun t ht ↦ ?_⟩
  have hsol := coupledFlow_isSol P 0 z₀ d₁
  obtain ⟨v', hv', hv'_bd, _⟩ := hasDerivAt_V_coupled P rfl rfl d₁ hsol ht.1 (WithTop.coe_lt_top t)
  obtain ⟨w, hxw, hw'⟩ := hasDerivAt_W_coupled P d₁ hsol ht.1 (WithTop.coe_lt_top t)
  have hχ_imp : cχ * ‖coupledEval₁ d₁ t‖ ≤ ‖coupledFlow P t 0 z₀ d₁‖ →
      ε⁻¹ * ‖coupledEval₁ d₁ t‖ ≤ ‖coupledFlow P t 0 z₀ d₁‖ := fun h ↦
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)).trans h
  exact ⟨v', wDot P (coupledFlow P t 0 z₀ d₁).ofLp.1 w (coupledFlow P t 0 z₀ d₁).ofLp.2
      (coupledEval₁ d₁ t), hv'.hasDerivWithinAt, hw'.hasDerivWithinAt,
    fun hW hχ ↦ by simpa only [neg_mul] using vDot_Gminus_bound P hA0_sign hW hv'_bd hε (hχ_imp hχ),
    fun _ hχ ↦ vDot_Gplus_bound P hv'_bd hε (hχ_imp hχ),
    fun hW0 hne hχ ↦ wDot_pos_on_zero_set P hxw hW0 hne (coupledEval₁ d₁ t) hε hε_lt (hχ_imp hχ)⟩

/-- ISS-Lyapunov and Chetaev pair verification for Proposition 3(a). -/
theorem coupled_isISSLyapunovFunction_case_a {l : ℝ} (P : CoupledParabolicSystem l)
    (hA0_sign : 0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2))
    (hB0_sign : 0 ≤ symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1))
    {ε : ℝ} (hε : 0 < ε) (hε_lt : 2 * ε < varthetaParam P) :
    let cχ := max ε⁻¹ (Real.sqrt (ε⁻¹ * kappaParam P ε))
    IsISSLyapunovFunction (coupledEval₁ (l := l)) (coupledFlow P) (fun _ _ _ ↦ ⊤)
      (coupledJump P) (vH1 l) (wH1 l) (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) (fun r ↦ cχ * r)
      (fun s ↦ (varthetaParam P - 2 * ε) * s) (fun s ↦ (matA0MaxEig P + 2 * ε) * s)
      (fun s ↦ (sigmaParam P / 2 + ε * (1 + matB1Norm P)) * s)
      (fun s ↦ (matB0MaxEig P + ε * (1 + matB1Norm P)) * s) := by
  have := sigmaParam_nonneg P; have := matB0MaxEig_nonneg P; have := matB1Norm_nonneg P
  exact coupled_isISSLyapunovFunction_of_jump P hA0_sign hε hε_lt
    (isClassP_mul_left (by positivity)) (isClassP_mul_left (by positivity))
    (fun z μ hW hμ ↦ vJump_case_a_Gminus P hB0_sign hW hε hμ)
    (fun z μ _ hμ ↦ vJump_case_a_Gplus P hε hμ)

/-- ISS-Lyapunov and Chetaev pair verification for Proposition 3(b). -/
theorem coupled_isISSLyapunovFunction_case_b {l : ℝ} (P : CoupledParabolicSystem l)
    (hA0_sign : 0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2))
    (hB0_sign : symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) < 0)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : 2 * ε < varthetaParam P) :
    let cχ := max ε⁻¹ (Real.sqrt (ε⁻¹ * kappaParam P ε))
    IsISSLyapunovFunction (coupledEval₁ (l := l)) (coupledFlow P) (fun _ _ _ ↦ ⊤)
      (coupledJump P) (vH1 l) (wH1 l) (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) (fun r ↦ cχ * r)
      (fun s ↦ (varthetaParam P - 2 * ε) * s) (fun s ↦ (matA0MaxEig P + 2 * ε) * s)
      (fun s ↦ (matB0MaxEig P + ε * (1 + matB1Norm P)) * s)
      (fun s ↦ (sigmaParam P / 2 + ε * (1 + matB1Norm P)) * s) := by
  have := sigmaParam_nonneg P; have := matB0MaxEig_nonneg P; have := matB1Norm_nonneg P
  exact coupled_isISSLyapunovFunction_of_jump P hA0_sign hε hε_lt
    (isClassP_mul_left (by positivity)) (isClassP_mul_left (by positivity))
    (fun z μ _ hμ ↦ vJump_case_b_Gminus P hε hμ)
    (fun z μ hW hμ ↦ vJump_case_b_Gplus P hB0_sign hW hε hμ)

private lemma integral_const_mul_inv' {c a b : ℝ} (hc : c ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    ∫ s in a..b, (c * s)⁻¹ = c⁻¹ * Real.log (b / a) := by
  rw [show (fun s : ℝ ↦ (c * s)⁻¹) = fun s ↦ c⁻¹ * s⁻¹ from funext fun s ↦ by field_simp,
    intervalIntegral.integral_const_mul, integral_inv_of_pos ha hb]

private lemma exists_eps_dwellTime_margins {v lamA lamB lamC cB1 θ₁ θ₂ : ℝ}
    (hv : 0 < v) (hlamA : 0 < lamA) (hlamB : 0 < lamB) (hlamC : 0 < lamC)
    (h1 : v⁻¹ * Real.log lamB < θ₁) (h2 : θ₂ < lamA⁻¹ * Real.log (lamC⁻¹)) :
    ∃ ε δ : ℝ, 0 < ε ∧ 2 * ε < v ∧ 0 < δ ∧ (v - 2 * ε)⁻¹ * Real.log (lamB + ε * cB1) ≤ θ₁ - δ ∧
      θ₂ + δ ≤ (lamA + 2 * ε)⁻¹ * Real.log ((lamC + ε * cB1)⁻¹) := by
  let f : ℝ → ℝ := fun e ↦ (v - 2 * e)⁻¹ * Real.log (lamB + e * cB1)
  let g : ℝ → ℝ := fun e ↦ (lamA + 2 * e)⁻¹ * Real.log ((lamC + e * cB1)⁻¹)
  have hf_cont : ContinuousAt f 0 :=
    ((continuousAt_const.sub (continuousAt_id.const_mul 2)).inv₀ (by simp [hv.ne'])).mul
      ((Real.continuousAt_log (by simpa using hlamB.ne')).comp
        (continuousAt_const.add (continuousAt_id.mul continuousAt_const)))
  have hg_cont : ContinuousAt g 0 :=
    ((continuousAt_const.add (continuousAt_id.const_mul 2)).inv₀ (by simp [hlamA.ne'])).mul
      ((Real.continuousAt_log (by simpa using (inv_pos.mpr hlamC).ne')).comp
        ((continuousAt_const.add (continuousAt_id.mul continuousAt_const)).inv₀
          (by simpa using hlamC.ne')))
  obtain ⟨s, hs, hmem⟩ :=
    (((hf_cont.tendsto.eventually (Iio_mem_nhds (by simpa [f] using h1))).and
      (hg_cont.tendsto.eventually (Ioi_mem_nhds (by simpa [g] using h2)))).and
      (Iio_mem_nhds (by positivity : (0 : ℝ) < v / 2))).exists_mem
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hs
  set ε := min (r / 2) (v / 4); have hε_pos : 0 < ε := lt_min (half_pos hr) (by positivity)
  have hε_ball : ε ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr)
  obtain ⟨⟨hε_f, hε_g⟩, _⟩ := hmem ε (hsub hε_ball)
  set A := θ₁ - f ε; set B := g ε - θ₂
  refine ⟨ε, min A B / 2, hε_pos, by linarith [min_le_right (r / 2) (v / 4)],
    half_pos (lt_min (sub_pos.mpr hε_f) (sub_pos.mpr hε_g)), ?_, ?_⟩
  · have := min_le_left A B; dsimp only [A, f] at this ⊢; linarith
  · have := min_le_right A B; dsimp only [B, g] at this ⊢; linarith

private lemma matA0MaxEig_nonneg {l : ℝ} (P : CoupledParabolicSystem l) : 0 ≤ matA0MaxEig P := by
  have hq := symMat2_quad_le_maxEig (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
    (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2) 0 1
  rw [matA0MaxEig_eq]; nlinarith [sq_nonneg P.c]

private lemma matB0MaxEig_pos_of_sigmaParam_pos {l : ℝ} {P : CoupledParabolicSystem l}
    (hσ : 0 < sigmaParam P) : 0 < matB0MaxEig P := by
  refine lt_of_le_of_ne (matB0MaxEig_nonneg P) fun heq ↦ ?_
  have hb := matB0_entries_nonneg P
  have h0 : matB0 P 0 0 + matB0 P 1 1 +
      Real.sqrt ((matB0 P 0 0 - matB0 P 1 1) ^ 2 + 4 * matB0 P 0 1 ^ 2) = 0 := by
    rw [matB0MaxEig_def, symMat2MaxEig_eq] at heq; linarith
  have hrad_nn : 0 ≤ Real.sqrt ((matB0 P 0 0 - matB0 P 1 1) ^ 2 + 4 * matB0 P 0 1 ^ 2) :=
    Real.sqrt_nonneg _
  have hrad0 : Real.sqrt ((matB0 P 0 0 - matB0 P 1 1) ^ 2 + 4 * matB0 P 0 1 ^ 2) = 0 := by
    linarith
  have hsq0 : (matB0 P 0 0 - matB0 P 1 1) ^ 2 + 4 * matB0 P 0 1 ^ 2 = 0 := by
    nlinarith [Real.sq_sqrt (by positivity :
      0 ≤ (matB0 P 0 0 - matB0 P 1 1) ^ 2 + 4 * matB0 P 0 1 ^ 2)]
  have hq0 : matB0 P 0 1 = 0 := by nlinarith [sq_nonneg (matB0 P 0 0 - matB0 P 1 1)]
  dsimp [sigmaParam] at hσ; linarith

private lemma sigmaParam_pos_of_matB0MaxEig_pos {l : ℝ} {P : CoupledParabolicSystem l}
    (hB0 : 0 < matB0MaxEig P) : 0 < sigmaParam P := by
  by_contra hnot; have hb := matB0_entries_nonneg P
  have h0 : sigmaParam P = 0 := le_antisymm (not_lt.mp hnot) (sigmaParam_nonneg P)
  dsimp [sigmaParam] at h0
  have h11 : matB0 P 0 0 = 0 := by linarith
  have h12 : matB0 P 0 1 = 0 := by linarith
  have h22 : matB0 P 1 1 = 0 := by linarith
  rw [matB0MaxEig_def, symMat2MaxEig_eq, h11, h12, h22] at hB0; simp at hB0

private lemma proposition3_aux {l θ₁ θ₂ : ℝ} (P : CoupledParabolicSystem l)
    {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hϑ : 0 < varthetaParam P) (hA0_pos : 0 < matA0MaxEig P)
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (h1 : (varthetaParam P)⁻¹ * Real.log lam₁ < θ₁) (h2 : θ₂ < (matA0MaxEig P)⁻¹ * Real.log lam₂⁻¹)
    (hlyap_fn : ∀ {ε : ℝ}, 0 < ε → 2 * ε < varthetaParam P →
      let cχ := max ε⁻¹ (Real.sqrt (ε⁻¹ * kappaParam P ε))
      IsISSLyapunovFunction (coupledEval₁ (l := l)) (coupledFlow P) (fun _ _ _ ↦ ⊤)
        (coupledJump P) (vH1 l) (wH1 l) (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) (fun r ↦ cχ * r)
        (fun s ↦ (varthetaParam P - 2 * ε) * s) (fun s ↦ (matA0MaxEig P + 2 * ε) * s)
        (fun s ↦ (lam₁ + ε * (1 + matB1Norm P)) * s)
        (fun s ↦ (lam₂ + ε * (1 + matB1Norm P)) * s)) :
    IsImpulsiveISS (coupledImpulsiveTraj P τ) := by
  obtain ⟨ε, δ, hε, hε_lt, hδ, hA3_m, hA4_m⟩ :=
    exists_eps_dwellTime_margins hϑ hA0_pos hlam₁ hlam₂ h1 h2
  have hcB1 := matB1Norm_nonneg P; have hL1 : 0 < lam₁ + ε * (1 + matB1Norm P) := by positivity
  have hL2 : 0 < lam₂ + ε * (1 + matB1Norm P) := by positivity
  refine theorem1 (coupledSignal_isContinuousInputSpace l)
    (coupledDiscreteSignal_isDiscreteInputSpace l) (coupledImpulsive_isImpulsiveSystem P hτ)
    (coupledImpulsive_satisfiesGrowthAssumption P) (hlyap_fn hε hε_lt) hδ hdwell
    (fun a ha ↦ ?_) (fun a ha ↦ ?_)
  · rw [integral_const_mul_inv' (sub_pos.mpr hε_lt).ne' ha (mul_pos hL1 ha),
      mul_div_cancel_right₀ _ ha.ne']
    exact hA3_m
  · rw [integral_const_mul_inv' (by positivity) (mul_pos hL2 ha) ha,
      mul_comm _ a, div_mul_eq_div_div, div_self ha.ne', one_div]
    exact hA4_m

/-- **Proposition 3(a)** (`\label{prop3}`, `ISS-2.tex:1165--1181`): dwell-time ISS when
`ϱ_max(B₀)ᵀ diag(-1, 1) ϱ_max(B₀) ≥ 0`. -/
theorem proposition3_case_a {l θ₁ θ₂ : ℝ} (P : CoupledParabolicSystem l)
    {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hϑ : 0 < varthetaParam P)
    (hA0_sign : 0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2))
    (hB0_sign : 0 ≤ symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1))
    (h1 : (varthetaParam P)⁻¹ * Real.log (sigmaParam P / 2) < θ₁)
    (h2 : θ₂ < -(matA0MaxEig P)⁻¹ * Real.log (matB0MaxEig P)) :
    IsImpulsiveISS (coupledImpulsiveTraj P τ) := by
  have hθ₂ : 0 < θ₂ := (sub_pos.mpr (hτ.1 zero_lt_one)).trans_le (hdwell 0).2
  have hprod : 0 < -(matA0MaxEig P)⁻¹ * Real.log (matB0MaxEig P) := hθ₂.trans h2
  have hA0_pos : 0 < matA0MaxEig P := lt_of_le_of_ne (matA0MaxEig_nonneg P) fun h0 ↦ by
    rw [← h0, _root_.inv_zero, neg_zero, zero_mul] at hprod; exact lt_irrefl 0 hprod
  have hB0_pos : 0 < matB0MaxEig P := lt_of_le_of_ne (matB0MaxEig_nonneg P) fun h0 ↦ by
    rw [← h0, Real.log_zero, mul_zero] at hprod; exact lt_irrefl 0 hprod
  exact proposition3_aux P hτ hdwell hϑ hA0_pos
    (half_pos (sigmaParam_pos_of_matB0MaxEig_pos hB0_pos))
    hB0_pos h1 (by rw [Real.log_inv]; linarith)
    (fun hε hε_lt ↦ coupled_isISSLyapunovFunction_case_a P hA0_sign hB0_sign hε hε_lt)

/-- **Proposition 3(b)** (`\label{prop3}`, `ISS-2.tex:1165--1190`): dwell-time ISS when
`ϱ_max(B₀)ᵀ diag(-1, 1) ϱ_max(B₀) < 0`. -/
theorem proposition3_case_b {l θ₁ θ₂ : ℝ} (P : CoupledParabolicSystem l)
    {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hϑ : 0 < varthetaParam P)
    (hA0_sign : 0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2))
    (hB0_sign : symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) < 0)
    (h1 : (varthetaParam P)⁻¹ * Real.log (matB0MaxEig P) < θ₁)
    (h2 : θ₂ < (matA0MaxEig P)⁻¹ * Real.log (2 / sigmaParam P)) :
    IsImpulsiveISS (coupledImpulsiveTraj P τ) := by
  have hθ₂ : 0 < θ₂ := (sub_pos.mpr (hτ.1 zero_lt_one)).trans_le (hdwell 0).2
  have hprod : 0 < (matA0MaxEig P)⁻¹ * Real.log (2 / sigmaParam P) := hθ₂.trans h2
  have hA0_pos : 0 < matA0MaxEig P := lt_of_le_of_ne (matA0MaxEig_nonneg P) fun h0 ↦ by
    rw [← h0, _root_.inv_zero, zero_mul] at hprod; exact lt_irrefl 0 hprod
  have hσ_pos : 0 < sigmaParam P := lt_of_le_of_ne (sigmaParam_nonneg P) fun h0 ↦ by
    rw [← h0, div_zero, Real.log_zero, mul_zero] at hprod; exact lt_irrefl 0 hprod
  exact proposition3_aux P hτ hdwell hϑ hA0_pos (matB0MaxEig_pos_of_sigmaParam_pos hσ_pos)
    (half_pos hσ_pos) h1 (by rwa [inv_div])
    (fun hε hε_lt ↦ coupled_isISSLyapunovFunction_case_b P hA0_sign hB0_sign hε hε_lt)

/-- **Proposition 3** (`\label{prop3}`, `ISS-2.tex:1165--1191`): unified dwell-time ISS theorem
combining cases (a) and (b) for the coupled parabolic--ODE impulsive system. -/
theorem proposition3 {l θ₁ θ₂ : ℝ} (P : CoupledParabolicSystem l)
    {τ : ℕ → ℝ} (hτ : IsImpulsiveSchedule τ)
    (hdwell : ∀ k : ℕ, θ₁ ≤ τ (k + 1) - τ k ∧ τ (k + 1) - τ k ≤ θ₂)
    (hϑ : 0 < varthetaParam P)
    (hA0_sign : 0 < symMat2EigvecSign (-2 * Real.pi ^ 2 * P.a ^ 2 / l ^ 2)
      (‖P.B‖ + (l / Real.pi) * ‖P.D‖) (2 * P.c ^ 2))
    (hcase :
      (0 ≤ symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) ∧
        (varthetaParam P)⁻¹ * Real.log (sigmaParam P / 2) < θ₁ ∧
        θ₂ < -(matA0MaxEig P)⁻¹ * Real.log (matB0MaxEig P)) ∨
      (symMat2EigvecSign (matB0 P 0 0) (matB0 P 0 1) (matB0 P 1 1) < 0 ∧
        (varthetaParam P)⁻¹ * Real.log (matB0MaxEig P) < θ₁ ∧
        θ₂ < (matA0MaxEig P)⁻¹ * Real.log (2 / sigmaParam P))) :
    IsImpulsiveISS (coupledImpulsiveTraj P τ) := by
  rcases hcase with ⟨hs, h1, h2⟩ | ⟨hs, h1, h2⟩
  · exact proposition3_case_a P hτ hdwell hϑ hA0_sign hs h1 h2
  · exact proposition3_case_b P hτ hdwell hϑ hA0_sign hs h1 h2

end Proposition3

end Papers.arxiv_2106_11224

end
