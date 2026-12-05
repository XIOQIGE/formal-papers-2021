/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keyi Wu, Peng Chen, Omar Ghattas, "An
   efficient method for goal-oriented linear Bayesian optimal experimental design: Application
   to optimal sensor placement", arXiv:2102.06627, https://arxiv.org/abs/2102.06627. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.LogDetLoewner
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2102_06627.LinearInverse
public import TauCeti.LinearAlgebra.Matrix.Cholesky.Basic

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic

/-!
# Goal-Oriented EIG and Offline–Online Decomposition

This module formalizes Sections 3.1 and 3.2 (lines 196–334) of Wu, Chen,
and Ghattas (`arXiv:2102.06627v2`):

1. **Goal-oriented prior/posterior and QoI conditioning (Equation (3.1), Proposition 3.1,
   Equations (3.2)–(3.3))**:
   - Linear QoI $\boldsymbol{\rho} = \mathbf{P}\mathbf{m}$ with prior covariance
     $\mathbf{\Sigma}_{\mathrm{pr}} = \mathbf{P} \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T$ and
     posterior covariance
     $\mathbf{\Sigma}_{\mathrm{post}} = \mathbf{P} \mathbf{\Gamma}_{\mathrm{post}} \mathbf{P}^T$.
   - Oblique lifting operator
     $\mathbf{P}_{\dagger} := \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T
     \mathbf{\Sigma}_{\mathrm{pr}}^{-1}$ and effective noise
     $\boldsymbol{\eta} = \boldsymbol{\epsilon} + \mathbf{F}(\mathbf{I}_m -
     \mathbf{P}_{\dagger}\mathbf{P})\mathbf{m}$, proving:
     - exact decomposition
       $\mathbf{y} = \mathbf{F}\mathbf{P}_{\dagger}\boldsymbol{\rho} + \boldsymbol{\eta}$,
     - covariance equivalence
       $\mathbf{\Gamma}_{\eta} := \mathbf{\Gamma}_{\mathrm{n}} +
       \mathbf{F}(\mathbf{\Gamma}_{\mathrm{pr}} - \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T
       \mathbf{\Sigma}_{\mathrm{pr}}^{-1} \mathbf{P} \mathbf{\Gamma}_{\mathrm{pr}})\mathbf{F}^T =
       \mathbf{\Gamma}_{\mathrm{n}} + \mathbf{F}(\mathbf{I}_m - \mathbf{P}_{\dagger}\mathbf{P})
       \mathbf{\Gamma}_{\mathrm{pr}}(\mathbf{I}_m - \mathbf{P}_{\dagger}\mathbf{P})^T\mathbf{F}^T$,
     - vanishing cross-covariance
       $\mathbf{P}\mathbf{\Gamma}_{\mathrm{pr}}(\mathbf{I}_m -
       \mathbf{P}_{\dagger}\mathbf{P})^T = \mathbf{0}$ (orthogonality/independence of
       $\boldsymbol{\rho}$ and $\boldsymbol{\eta}$).
2. **Goal-oriented EIG and Weinstein–Aronszajn (Equation (3.4), Theorem 3.2,
   Proposition 3.3, Equations (3.6)–(3.13))**:
   - Offline model-constrained operators
     $\mathbf{H}_d := \mathbf{F}_d \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{F}_d^T$,
     $\mathbf{H}_d^{\rho} := \mathbf{F}_d \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T
     \mathbf{\Sigma}_{\mathrm{pr}}^{-1} \mathbf{P} \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{F}_d^T$,
     and $\Delta \mathbf{H}_d := \mathbf{H}_d - \mathbf{H}_d^{\rho}$, proving all three are
     positive semidefinite.
   - Design-dependent effective noise identity
     $\mathbf{\Gamma}_{\eta}(W) = W(\mathbf{\Gamma}_{\mathrm{n}}^d + \Delta \mathbf{H}_d)W^T$.
   - Weinstein–Aronszajn determinant identity
     $\det(\mathbf{I}_n + BA) = \det(\mathbf{I}_m + AB)$ (Proposition 3.3, Equation (3.8)).
   - Offline–online decomposition theorem (Theorem 3.2, Equation (3.6)): for any
     design $W$ and Cholesky factor $L$ with $\mathbf{\Gamma}_{\eta}(W)^{-1} = L L^T$,
     $\Psi^{\rho}(W) = \frac{1}{2} \log \det (\mathbf{I}_r + L^T W \mathbf{H}_d^{\rho} W^T L)$,
     together with explicit construction of the Cholesky factor $L$ via `TauCeti.cholesky` and
     a concrete `Fin 2` non-vacuity check.

## Main declarations

- `qoiPriorCov`, `qoiPosteriorCov`, `qoiLift`, `goalNoiseCov`,
  `qoi_observation_decomposition`, `goalNoiseCov_eq_residual_cov`,
  `qoi_residual_crossCov_eq_zero`, `goalNoiseCov_posDef`.
- `goalDataMisfitHessian`, `goalEIG`, `fullDataHessian`, `goalDataHessian`,
  `complementDataHessian`, `goalDataHessian_posSemidef`, `complementDataHessian_posSemidef`,
  `goalNoiseCov_design_eq`, `weinstein_aronszajn_det`, `goalEIG_offline_online`,
  `goalEIG_offline_online_cholesky`, `goalEIG_offline_online_fin_two_witness`.

## Source correspondence

`paper.tex` (`arXiv:2102.06627v2`, Sections 3.1–3.2, lines 196–334):
- Equation (3.1) and lines 205–209: `qoiPriorCov`, `qoiPosteriorCov`.
- Proposition 3.1, Equations (3.2)–(3.3): `qoiLift`, `goalNoiseCov`,
  `qoi_observation_decomposition`, `goalNoiseCov_eq_residual_cov`,
  `qoi_residual_crossCov_eq_zero`.
- Equation (3.4): `goalDataMisfitHessian`, `goalEIG`.
- Theorem 3.2, Proposition 3.3, Equations (3.6)–(3.13): `fullDataHessian`, `goalDataHessian`,
  `complementDataHessian`, `goalNoiseCov_design_eq`, `weinstein_aronszajn_det`,
  `goalEIG_offline_online`, `goalEIG_offline_online_cholesky`.

## Formalization notes

None.
-/

public section

open scoped BigOperators Matrix MatrixOrder

namespace Papers.arxiv_2102_06627

/-! ### 1. Goal-Oriented Inverse Problem and QoI Conditioning (`\label{prop:qoi}`) -/

section QoIConditioning

/-- Prior QoI covariance
$\mathbf{\Sigma}_{\mathrm{pr}} = \mathbf{P} \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T$
(`\label{eq:QoI}`, line 206). -/
@[expose] def qoiPriorCov {dm dp : Type*} [Fintype dm]
    (P : Matrix dp dm ℝ) (Γpr : Matrix dm dm ℝ) : Matrix dp dp ℝ :=
  P * Γpr * Pᵀ

/-- Posterior QoI covariance
$\mathbf{\Sigma}_{\mathrm{post}} = \mathbf{P} \mathbf{\Gamma}_{\mathrm{post}} \mathbf{P}^T$
(line 208). -/
@[expose] def qoiPosteriorCov {dm dp : Type*} [Fintype dm]
    (P : Matrix dp dm ℝ) (Γpost : Matrix dm dm ℝ) : Matrix dp dp ℝ :=
  P * Γpost * Pᵀ

/-- Oblique QoI lifting operator
$\mathbf{P}_{\dagger} := \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T
\mathbf{\Sigma}_{\mathrm{pr}}^{-1}$
(`\label{prop:qoi}`, line 224). -/
@[expose] def qoiLift {dm dp : Type*} [Fintype dm] [Fintype dp]
    (Γpr : Matrix dm dm ℝ) (P : Matrix dp dm ℝ) (SρInv : Matrix dp dp ℝ) : Matrix dm dp ℝ :=
  Γpr * Pᵀ * SρInv

/-- Unfolding lemma for `qoiLift`. -/
lemma qoiLift_def {dm dp : Type*} [Fintype dm] [Fintype dp]
    (Γpr : Matrix dm dm ℝ) (P : Matrix dp dm ℝ) (SρInv : Matrix dp dp ℝ) :
    qoiLift Γpr P SρInv = Γpr * Pᵀ * SρInv :=
  rfl

/-- Effective noise covariance for goal-oriented inference:
$\mathbf{\Gamma}_{\eta} := \mathbf{\Gamma}_{\mathrm{n}} + \mathbf{F}(\mathbf{\Gamma}_{\mathrm{pr}} -
\mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T \mathbf{\Sigma}_{\mathrm{pr}}^{-1} \mathbf{P}
\mathbf{\Gamma}_{\mathrm{pr}})\mathbf{F}^T$
(`\label{eq:GammaEta}`, line 226). -/
@[expose] def goalNoiseCov {dm dy dp : Type*} [Fintype dm] [Fintype dp]
    (Γn : Matrix dy dy ℝ) (F : Matrix dy dm ℝ) (Γpr : Matrix dm dm ℝ)
    (P : Matrix dp dm ℝ) (SρInv : Matrix dp dp ℝ) : Matrix dy dy ℝ :=
  Γn + F * (Γpr - Γpr * Pᵀ * SρInv * P * Γpr) * Fᵀ

/-- Unfolding lemma for `goalNoiseCov`. -/
lemma goalNoiseCov_def {dm dy dp : Type*} [Fintype dm] [Fintype dp]
    (Γn : Matrix dy dy ℝ) (F : Matrix dy dm ℝ) (Γpr : Matrix dm dm ℝ)
    (P : Matrix dp dm ℝ) (SρInv : Matrix dp dp ℝ) :
    goalNoiseCov Γn F Γpr P SρInv = Γn + F * (Γpr - Γpr * Pᵀ * SρInv * P * Γpr) * Fᵀ :=
  rfl

/-- **Proposition 3.1, Observation Decomposition (`\label{prop:qoi}`, `\label{eq:model-rho}`)**:
for $\mathbf{y} = \mathbf{F}\mathbf{m} + \boldsymbol{\epsilon}$ and
$\boldsymbol{\rho} = \mathbf{P}\mathbf{m}$, setting
$\boldsymbol{\eta} = \boldsymbol{\epsilon} + \mathbf{F}(\mathbf{I}_m -
\mathbf{P}_{\dagger}\mathbf{P})\mathbf{m}$
yields $\mathbf{y} = \mathbf{F}\mathbf{P}_{\dagger}\boldsymbol{\rho} + \boldsymbol{\eta}$. -/
theorem qoi_observation_decomposition {dm dy dp : Type*} [Fintype dm] [DecidableEq dm]
    [Fintype dp]
    (F : Matrix dy dm ℝ) (P : Matrix dp dm ℝ) (Pdag : Matrix dm dp ℝ)
    (m : dm → ℝ) (ε : dy → ℝ) :
    F.mulVec m + ε =
      (F * Pdag).mulVec (P.mulVec m) +
        (ε + F.mulVec (((1 : Matrix dm dm ℝ) - Pdag * P).mulVec m)) := by
  have h1 : (F * Pdag).mulVec (P.mulVec m) = F.mulVec ((Pdag * P).mulVec m) := by
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have h2 : F.mulVec (((1 : Matrix dm dm ℝ) - Pdag * P).mulVec m) =
      F.mulVec m - F.mulVec ((Pdag * P).mulVec m) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub]
  rw [h1, h2]
  ext i
  simp only [Pi.add_apply, Pi.sub_apply]
  ring

/-- **Proposition 3.1, Vanishing Cross-Covariance (`\label{prop:qoi}`, line 228)**:
when $\mathbf{\Sigma}_{\mathrm{pr}} = \mathbf{P}\mathbf{\Gamma}_{\mathrm{pr}}\mathbf{P}^T$
satisfies $\mathbf{\Sigma}_{\mathrm{pr}}\mathbf{\Sigma}_{\mathrm{pr}}^{-1} = \mathbf{I}_\rho$,
the cross-covariance between $\boldsymbol{\rho} = \mathbf{P}\mathbf{m}$ and
$(\mathbf{I}_m - \mathbf{P}_{\dagger}\mathbf{P})\mathbf{m}$ vanishes:
$\mathbf{P}\mathbf{\Gamma}_{\mathrm{pr}}(\mathbf{I}_m - \mathbf{P}_{\dagger}\mathbf{P})^T =
\mathbf{0}$.
Hence jointly Gaussian $\boldsymbol{\rho}$ and $\boldsymbol{\eta}$ are independent. -/
theorem qoi_residual_crossCov_eq_zero {dm dp : Type*} [Fintype dm] [DecidableEq dm]
    [Fintype dp] [DecidableEq dp]
    {Γpr : Matrix dm dm ℝ} (hΓpr : Γpr.IsSymm)
    (P : Matrix dp dm ℝ) {SρInv : Matrix dp dp ℝ} (hSInv : SρInv.IsSymm)
    (hS : qoiPriorCov P Γpr * SρInv = 1) :
    P * Γpr * ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P)ᵀ = 0 := by
  have htranspose :
      ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P)ᵀ =
        1 - Pᵀ * SρInv * P * Γpr := by
    simp only [qoiLift_def, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose, hSInv.eq, hΓpr.eq, Matrix.mul_assoc]
  rw [htranspose, Matrix.mul_sub, Matrix.mul_one]
  have hcancel : P * Γpr * (Pᵀ * SρInv * P * Γpr) = P * Γpr := by
    calc P * Γpr * (Pᵀ * SρInv * P * Γpr)
        = (qoiPriorCov P Γpr * SρInv) * (P * Γpr) := by simp only [qoiPriorCov, Matrix.mul_assoc]
      _ = (1 : Matrix dp dp ℝ) * (P * Γpr) := by rw [hS]
      _ = P * Γpr := Matrix.one_mul _
  rw [hcancel, sub_self]

/-- **Proposition 3.1, Covariance Identity (`\label{prop:qoi}`, `\label{eq:GammaEta}`)**:
when $\mathbf{\Gamma}_{\mathrm{pr}}$ and $\mathbf{\Sigma}_{\mathrm{pr}}^{-1}$ are symmetric and
$\mathbf{\Sigma}_{\mathrm{pr}}\mathbf{\Sigma}_{\mathrm{pr}}^{-1} = \mathbf{I}_\rho$,
$\mathbf{\Gamma}_{\eta} = \mathbf{\Gamma}_{\mathrm{n}} + \mathbf{F}(\mathbf{I}_m -
\mathbf{P}_{\dagger}\mathbf{P})\mathbf{\Gamma}_{\mathrm{pr}}(\mathbf{I}_m -
\mathbf{P}_{\dagger}\mathbf{P})^T \mathbf{F}^T$. -/
theorem goalNoiseCov_eq_residual_cov {dm dy dp : Type*} [Fintype dm] [DecidableEq dm]
    [Fintype dp] [DecidableEq dp]
    (Γn : Matrix dy dy ℝ) (F : Matrix dy dm ℝ)
    {Γpr : Matrix dm dm ℝ} (hΓpr : Γpr.IsSymm)
    (P : Matrix dp dm ℝ) {SρInv : Matrix dp dp ℝ} (hSInv : SρInv.IsSymm)
    (hS : qoiPriorCov P Γpr * SρInv = 1) :
    goalNoiseCov Γn F Γpr P SρInv =
      Γn + (F * ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P)) * Γpr *
        (F * ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P))ᵀ := by
  let Pdag := qoiLift Γpr P SρInv
  have hPdag_t : (Pdag * P)ᵀ = Pᵀ * SρInv * P * Γpr := by
    simp only [Pdag, qoiLift_def, Matrix.transpose_mul, Matrix.transpose_transpose,
      hSInv.eq, hΓpr.eq, Matrix.mul_assoc]
  have hidem : (Pdag * P) * Γpr * (Pdag * P)ᵀ = Γpr * Pᵀ * SρInv * P * Γpr := by
    calc (Pdag * P) * Γpr * (Pdag * P)ᵀ
        = (Γpr * Pᵀ * SρInv * P) * Γpr * (Pᵀ * SρInv * P * Γpr) := by
            rw [hPdag_t]; simp only [Pdag, qoiLift_def, Matrix.mul_assoc]
      _ = Γpr * Pᵀ * SρInv * ((qoiPriorCov P Γpr * SρInv) * P * Γpr) := by
            simp only [qoiPriorCov, Matrix.mul_assoc]
      _ = Γpr * Pᵀ * SρInv * ((1 : Matrix dp dp ℝ) * P * Γpr) := by rw [hS]
      _ = Γpr * Pᵀ * SρInv * P * Γpr := by simp only [Matrix.one_mul, Matrix.mul_assoc]
  have hmid :
      ((1 : Matrix dm dm ℝ) - Pdag * P) * Γpr * ((1 : Matrix dm dm ℝ) - Pdag * P)ᵀ =
        Γpr - Γpr * Pᵀ * SρInv * P * Γpr := by
    calc ((1 : Matrix dm dm ℝ) - Pdag * P) * Γpr * ((1 : Matrix dm dm ℝ) - Pdag * P)ᵀ
        = (Γpr - Pdag * P * Γpr) * (1 - (Pdag * P)ᵀ) := by
            rw [Matrix.sub_mul, Matrix.one_mul, Matrix.transpose_sub, Matrix.transpose_one]
      _ = Γpr - Γpr * (Pdag * P)ᵀ - Pdag * P * Γpr + (Pdag * P) * Γpr * (Pdag * P)ᵀ := by
            rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_one]
            abel
      _ = Γpr - Γpr * (Pᵀ * SρInv * P * Γpr) - (Γpr * Pᵀ * SρInv * P) * Γpr +
            Γpr * Pᵀ * SρInv * P * Γpr := by
            rw [hidem, hPdag_t]
            simp only [Pdag, qoiLift_def]
      _ = Γpr - Γpr * Pᵀ * SρInv * P * Γpr := by
            simp only [Matrix.mul_assoc]
            abel
  rw [goalNoiseCov_def]
  congr 1
  calc F * (Γpr - Γpr * Pᵀ * SρInv * P * Γpr) * Fᵀ
      = F * (((1 : Matrix dm dm ℝ) - Pdag * P) * Γpr *
          ((1 : Matrix dm dm ℝ) - Pdag * P)ᵀ) * Fᵀ := by
          rw [hmid]
    _ = (F * ((1 : Matrix dm dm ℝ) - Pdag * P)) * Γpr *
          (F * ((1 : Matrix dm dm ℝ) - Pdag * P))ᵀ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]

/-- Positive definiteness of $\mathbf{\Gamma}_{\eta}$ whenever $\mathbf{\Gamma}_{\mathrm{n}}$
is positive definite and $\mathbf{\Gamma}_{\mathrm{pr}}$ is positive semidefinite. -/
theorem goalNoiseCov_posDef {dm dy dp : Type*} [Fintype dm]
    [Finite dy] [Fintype dp] [DecidableEq dp]
    {Γn : Matrix dy dy ℝ} (hΓn : Γn.PosDef) (F : Matrix dy dm ℝ)
    {Γpr : Matrix dm dm ℝ} (hΓpr : Γpr.PosSemidef)
    (P : Matrix dp dm ℝ) {SρInv : Matrix dp dp ℝ} (hSInv : SρInv.IsSymm)
    (hS : qoiPriorCov P Γpr * SρInv = 1) :
    (goalNoiseCov Γn F Γpr P SρInv).PosDef := by
  classical
  let _ := Fintype.ofFinite dy
  rw [goalNoiseCov_eq_residual_cov Γn F hΓpr.isHermitian.isSymm P hSInv hS]
  have hres :
      ((F * ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P)) * Γpr *
        (F * ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P))ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hΓpr.mul_mul_conjTranspose_same (F * ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P))
  exact hΓn.add_posSemidef hres

end QoIConditioning

/-! ### 2. Goal-Oriented EIG and Offline–Online Decomposition (`\label{eq:OffOn}`) -/

section OfflineOnlineDecomposition

/-- Goal-oriented data-misfit Hessian
$\mathbf{H}_m^{\rho}(W) = (\mathbf{F}(W)\mathbf{P}_{\dagger})^T
\mathbf{\Gamma}_{\eta}^{-1}(W) (\mathbf{F}(W)\mathbf{P}_{\dagger})$
(`\label{eq:EIGz}`, Eq. (13)). -/
@[expose] def goalDataMisfitHessian {dy dp : Type*} [Fintype dy]
    (FPdag : Matrix dy dp ℝ) (ΓηInv : Matrix dy dy ℝ) : Matrix dp dp ℝ :=
  FPdagᵀ * ΓηInv * FPdag

/-- Goal-oriented expected information gain
$\Psi^{\rho}(W) = \frac{1}{2} \log \det (\mathbf{I}_\rho +
\mathbf{\Sigma}_{\mathrm{pr}}^{1/2} \mathbf{H}_m^{\rho}(W) \mathbf{\Sigma}_{\mathrm{pr}}^{1/2})$
(`\label{eq:EIGz}`, Eq. (12)). -/
@[expose] noncomputable def goalEIG {dy dp : Type*} [Fintype dy] [Fintype dp] [DecidableEq dp]
    (SρSqrt : Matrix dp dp ℝ) (FPdag : Matrix dy dp ℝ) (ΓηInv : Matrix dy dy ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log (1 + SρSqrt * goalDataMisfitHessian FPdag ΓηInv * SρSqrt).det

/-- Unfolding lemma for `goalEIG`. -/
lemma goalEIG_def {dy dp : Type*} [Fintype dy] [Fintype dp] [DecidableEq dp]
    (SρSqrt : Matrix dp dp ℝ) (FPdag : Matrix dy dp ℝ) (ΓηInv : Matrix dy dy ℝ) :
    goalEIG SρSqrt FPdag ΓηInv =
      (1 / 2 : ℝ) * Real.log (1 + SρSqrt * goalDataMisfitHessian FPdag ΓηInv * SρSqrt).det :=
  rfl

/-- Full candidate-sensor Hessian
$\mathbf{H}_d := \mathbf{F}_d \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{F}_d^T$
(`\label{eq:GammaW}`, line 332). -/
@[expose] def fullDataHessian {dm d : Type*} [Fintype dm]
    (Fd : Matrix d dm ℝ) (Γpr : Matrix dm dm ℝ) : Matrix d d ℝ :=
  Fd * Γpr * Fdᵀ

/-- Goal-oriented candidate-sensor Hessian
$\mathbf{H}_d^{\rho} := \mathbf{F}_d \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{P}^T
\mathbf{\Sigma}_{\mathrm{pr}}^{-1} \mathbf{P} \mathbf{\Gamma}_{\mathrm{pr}} \mathbf{F}_d^T$
(`\label{eq:Hdrho}`, Eq. (15)). -/
@[expose] def goalDataHessian {dm d dp : Type*} [Fintype dm] [Fintype dp]
    (Fd : Matrix d dm ℝ) (Γpr : Matrix dm dm ℝ)
    (P : Matrix dp dm ℝ) (SρInv : Matrix dp dp ℝ) : Matrix d d ℝ :=
  Fd * Γpr * Pᵀ * SρInv * P * Γpr * Fdᵀ

/-- Complement candidate-sensor Hessian
$\Delta \mathbf{H}_d := \mathbf{H}_d - \mathbf{H}_d^{\rho}$ (`\label{eq:gammaeta}`, line 301). -/
@[expose] def complementDataHessian {dm d dp : Type*} [Fintype dm] [Fintype dp]
    (Fd : Matrix d dm ℝ) (Γpr : Matrix dm dm ℝ)
    (P : Matrix dp dm ℝ) (SρInv : Matrix dp dp ℝ) : Matrix d d ℝ :=
  fullDataHessian Fd Γpr - goalDataHessian Fd Γpr P SρInv

/-- Positive semidefiniteness of $\mathbf{H}_d^{\rho}$ whenever
$\mathbf{\Sigma}_{\mathrm{pr}}^{-1}$ is positive semidefinite. -/
theorem goalDataHessian_posSemidef {dm d dp : Type*} [Fintype dm] [Finite d] [Fintype dp]
    (Fd : Matrix d dm ℝ) {Γpr : Matrix dm dm ℝ} (hΓpr : Γpr.IsSymm)
    (P : Matrix dp dm ℝ) {SρInv : Matrix dp dp ℝ} (hSInv : SρInv.PosSemidef) :
    (goalDataHessian Fd Γpr P SρInv).PosSemidef := by
  have heq : goalDataHessian Fd Γpr P SρInv =
      (Fd * Γpr * Pᵀ) * SρInv * (Fd * Γpr * Pᵀ)ᵀ := by
    simp only [goalDataHessian, Matrix.transpose_mul, Matrix.transpose_transpose, hΓpr.eq,
      Matrix.mul_assoc]
  rw [heq]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSInv.mul_mul_conjTranspose_same (Fd * Γpr * Pᵀ)

/-- Positive semidefiniteness of $\Delta \mathbf{H}_d = \mathbf{H}_d - \mathbf{H}_d^{\rho}$
whenever $\mathbf{\Gamma}_{\mathrm{pr}}$ is positive semidefinite,
$\mathbf{\Sigma}_{\mathrm{pr}}^{-1}$ is symmetric, and
$\mathbf{\Sigma}_{\mathrm{pr}}\mathbf{\Sigma}_{\mathrm{pr}}^{-1} = \mathbf{I}_\rho$. -/
theorem complementDataHessian_posSemidef {dm d dp : Type*} [Fintype dm] [Finite d]
    [Fintype dp] [DecidableEq dp]
    (Fd : Matrix d dm ℝ) {Γpr : Matrix dm dm ℝ} (hΓpr : Γpr.PosSemidef)
    (P : Matrix dp dm ℝ) {SρInv : Matrix dp dp ℝ} (hSInv : SρInv.IsSymm)
    (hS : qoiPriorCov P Γpr * SρInv = 1) :
    (complementDataHessian Fd Γpr P SρInv).PosSemidef := by
  classical
  have _ := Fintype.ofFinite d
  have h0 := goalNoiseCov_eq_residual_cov (0 : Matrix d d ℝ) Fd hΓpr.isHermitian.isSymm P hSInv hS
  simp only [goalNoiseCov_def, zero_add] at h0
  have hdiff : complementDataHessian Fd Γpr P SρInv =
      Fd * (Γpr - Γpr * Pᵀ * SρInv * P * Γpr) * Fdᵀ := by
    simp only [complementDataHessian, fullDataHessian, goalDataHessian, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
  rw [hdiff, h0]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hΓpr.mul_mul_conjTranspose_same (Fd * ((1 : Matrix dm dm ℝ) - qoiLift Γpr P SρInv * P))

/-- **Design-dependent effective noise covariance (`\label{eq:GammaW}`, Eq. (18))**:
for any design matrix $W$,
$\mathbf{\Gamma}_{\eta}(W) = W(\mathbf{\Gamma}_{\mathrm{n}}^d + \Delta \mathbf{H}_d)W^T$. -/
theorem goalNoiseCov_design_eq {dm d r dp : Type*} [Fintype dm] [Fintype d]
    [Fintype dp]
    (W : Matrix r d ℝ) (Γnd : Matrix d d ℝ) (Fd : Matrix d dm ℝ)
    (Γpr : Matrix dm dm ℝ) (P : Matrix dp dm ℝ) (SρInv : Matrix dp dp ℝ) :
    goalNoiseCov (W * Γnd * Wᵀ) (W * Fd) Γpr P SρInv =
      W * (Γnd + complementDataHessian Fd Γpr P SρInv) * Wᵀ := by
  simp only [goalNoiseCov_def, complementDataHessian, fullDataHessian, goalDataHessian,
    Matrix.transpose_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_assoc]

/-- **Proposition 3.3, Weinstein–Aronszajn Determinant Identity
(`\label{prop:WA}`, `\label{eq:WA}`)**:
for matrices $A \in \mathbb{R}^{m \times n}$ and $B \in \mathbb{R}^{n \times m}$,
$\det(\mathbf{I}_n + B A) = \det(\mathbf{I}_m + A B)$. -/
theorem weinstein_aronszajn_det {m n R : Type*} [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] [CommRing R]
    (A : Matrix m n R) (B : Matrix n m R) :
    (1 + B * A).det = (1 + A * B).det :=
  Matrix.det_one_add_mul_comm B A

/-- **Theorem 3.2, Offline–Online Decomposition for Goal-Oriented EIG
(`\label{eq:OffOn}`, `\label{eq:PsiRhoW}`)**:
for each design $W \in \mathbb{R}^{r \times d}$, if
$\mathbf{\Sigma}_{\mathrm{pr}} = \mathbf{\Sigma}_{\mathrm{pr}}^{1/2}
\mathbf{\Sigma}_{\mathrm{pr}}^{1/2}$ with $\mathbf{\Sigma}_{\mathrm{pr}} > 0$ and
$\mathbf{\Gamma}_{\eta}(W)^{-1} = L L^T$, then
$$\Psi^{\rho}(W) = \frac{1}{2} \log \det (\mathbf{I}_r + L^T W \mathbf{H}_d^{\rho} W^T L).$$ -/
theorem goalEIG_offline_online {dm d r dp : Type*} [Fintype dm] [Fintype d]
    [Fintype r] [DecidableEq r] [Fintype dp] [DecidableEq dp]
    (W : Matrix r d ℝ) (Fd : Matrix d dm ℝ)
    {Γpr : Matrix dm dm ℝ} (hΓpr : Γpr.IsSymm)
    (P : Matrix dp dm ℝ)
    {Sρ SρSqrt SρInv : Matrix dp dp ℝ}
    (hSρ : Sρ.PosDef) (hSsqrt : SρSqrt * SρSqrt = Sρ)
    (hSInv : Sρ * SρInv = 1)
    {ΓηInv L : Matrix r r ℝ} (hchol : ΓηInv = L * Lᵀ) :
    goalEIG SρSqrt ((W * Fd) * qoiLift Γpr P SρInv) ΓηInv =
      (1 / 2 : ℝ) * Real.log (1 + Lᵀ * W * goalDataHessian Fd Γpr P SρInv * Wᵀ * L).det := by
  rw [goalEIG_def]
  congr 1
  congr 1
  let A : Matrix dp r ℝ :=
    SρSqrt * ((W * Fd) * qoiLift Γpr P SρInv)ᵀ * L
  let B : Matrix r dp ℝ :=
    Lᵀ * ((W * Fd) * qoiLift Γpr P SρInv) * SρSqrt
  have hlhs :
      1 + SρSqrt * goalDataMisfitHessian ((W * Fd) * qoiLift Γpr P SρInv) ΓηInv * SρSqrt =
        1 + A * B := by
    simp only [goalDataMisfitHessian, A, B, hchol, Matrix.mul_assoc]
  have hScancel : SρInv * Sρ * SρInv = SρInv := by
    calc SρInv * Sρ * SρInv
        = SρInv * (Sρ * SρInv) := by simp only [Matrix.mul_assoc]
      _ = SρInv * 1 := by rw [hSInv]
      _ = SρInv := Matrix.mul_one _
  have hrhs :
      1 + Lᵀ * W * goalDataHessian Fd Γpr P SρInv * Wᵀ * L =
        1 + B * A := by
    have hBA : B * A = Lᵀ * W * goalDataHessian Fd Γpr P SρInv * Wᵀ * L := by
      calc B * A
          = Lᵀ * W * Fd * qoiLift Γpr P SρInv * (SρSqrt * SρSqrt) *
              (qoiLift Γpr P SρInv)ᵀ * Fdᵀ * Wᵀ * L := by
              simp only [B, A, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Lᵀ * W * Fd * (Γpr * Pᵀ * SρInv) * Sρ *
              (SρInvᵀ * P * Γpr) * Fdᵀ * Wᵀ * L := by
              rw [hSsqrt]
              simp only [qoiLift_def, Matrix.transpose_mul, Matrix.transpose_transpose,
                hΓpr.eq, Matrix.mul_assoc]
        _ = Lᵀ * W * Fd * Γpr * Pᵀ * (SρInv * Sρ * SρInv) * P * Γpr * Fdᵀ * Wᵀ * L := by
              have hSInv_symm : SρInv.IsSymm := by
                have hinv_eq : SρInv = Sρ⁻¹ := (Matrix.inv_eq_right_inv hSInv).symm
                rw [hinv_eq]
                exact hSρ.inv.isHermitian.isSymm
              rw [hSInv_symm.eq]
              simp only [Matrix.mul_assoc]
        _ = Lᵀ * W * goalDataHessian Fd Γpr P SρInv * Wᵀ * L := by
              rw [hScancel]
              simp only [goalDataHessian, Matrix.mul_assoc]
    rw [hBA]
  rw [hlhs, hrhs, weinstein_aronszajn_det B A]

/-- Explicit construction of the lower-triangular Cholesky factor $L$ with positive diagonal
and $\mathbf{\Gamma}_{\eta}(W)^{-1} = L L^T$ via `TauCeti.cholesky`, establishing the
offline–online EIG representation whenever $\mathbf{\Gamma}_{\eta}(W)$ is positive definite
(`\label{eq:OffOn}`, line 273). -/
theorem goalEIG_offline_online_cholesky {dm d dp : Type*} [Fintype dm] [Fintype d]
    [Fintype dp] [DecidableEq dp] {r : ℕ}
    (W : Matrix (Fin r) d ℝ) (Fd : Matrix d dm ℝ)
    {Γpr : Matrix dm dm ℝ} (hΓpr : Γpr.IsSymm)
    (P : Matrix dp dm ℝ)
    {Sρ SρSqrt SρInv : Matrix dp dp ℝ}
    (hSρ : Sρ.PosDef) (hSsqrt : SρSqrt * SρSqrt = Sρ)
    (hSInv : Sρ * SρInv = 1)
    {Γη : Matrix (Fin r) (Fin r) ℝ} (hΓη : Γη.PosDef) :
    let ΓηInvPos : TauCeti.PosDefMatrix r := ⟨⟨Γη⁻¹, hΓη.inv.isHermitian⟩, hΓη.inv⟩;
    let L : Matrix (Fin r) (Fin r) ℝ := (TauCeti.cholesky ΓηInvPos).1;
    L.IsLowerTriangular ∧ (∀ i, 0 < L i i) ∧
      Γη⁻¹ = L * Lᵀ ∧
      goalEIG SρSqrt ((W * Fd) * qoiLift Γpr P SρInv) Γη⁻¹ =
        (1 / 2 : ℝ) * Real.log (1 + Lᵀ * W * goalDataHessian Fd Γpr P SρInv * Wᵀ * L).det := by
  let ΓηInvPos : TauCeti.PosDefMatrix r := ⟨⟨Γη⁻¹, hΓη.inv.isHermitian⟩, hΓη.inv⟩
  let L : Matrix (Fin r) (Fin r) ℝ := (TauCeti.cholesky ΓηInvPos).1
  have hL_tri : L.IsLowerTriangular := (TauCeti.cholesky ΓηInvPos).2.1
  have hL_diag : ∀ i, 0 < L i i := (TauCeti.cholesky ΓηInvPos).2.2
  have hL_eq : Γη⁻¹ = L * Lᵀ :=
    (TauCeti.cholesky_mul_transpose ΓηInvPos).symm
  exact ⟨hL_tri, hL_diag, hL_eq,
    goalEIG_offline_online W Fd hΓpr P hSρ hSsqrt hSInv hL_eq⟩

/-- Concrete non-vacuity witness on `Fin 2` (`d = 2`, `r = 1`, `dm = 2`, `dp = 1`):
verifies joint satisfiability of all hypotheses of `goalEIG_offline_online_cholesky` on a
non-degenerate system and equality of both sides. -/
theorem goalEIG_offline_online_fin_two_witness :
    let W : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let Fd : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γpr : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let Sρ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
    let SρSqrt : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ Real.sqrt 2
    let SρInv : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 / 2 : ℝ)
    let Γnd : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Γη := goalNoiseCov (W * Γnd * Wᵀ) (W * Fd) Γpr P SρInv
    IsSensorDesignMatrix W ∧
      Sρ.PosDef ∧
      Γη.PosDef ∧
      ∃ L : Matrix (Fin 1) (Fin 1) ℝ,
        Γη⁻¹ = L * Lᵀ ∧
        goalEIG SρSqrt ((W * Fd) * qoiLift Γpr P SρInv) Γη⁻¹ =
          (1 / 2 : ℝ) * Real.log (1 + Lᵀ * W * goalDataHessian Fd Γpr P SρInv * Wᵀ * L).det := by
  intro W Fd Γpr P Sρ SρSqrt SρInv Γnd Γη
  have hW : IsSensorDesignMatrix W := by
    refine ⟨?_, ?_, ?_⟩
    · intro i j; fin_cases i; fin_cases j <;> simp [W]
    · intro i; fin_cases i; simp [W]
    · intro j; fin_cases j <;> simp [W]
  have hSρ : Sρ.PosDef := by
    rw [show Sρ = Matrix.diagonal ![2] by ext i j; fin_cases i; fin_cases j; simp [Sρ],
      Matrix.posDef_diagonal_iff]
    intro i; fin_cases i; norm_num
  have hSsqrt : SρSqrt * SρSqrt = Sρ := by
    ext i j; fin_cases i; fin_cases j
    simp [SρSqrt, Sρ, Matrix.mul_apply, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hSInv : Sρ * SρInv = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Sρ, SρInv, Matrix.mul_apply]
  have hΓη_eq : Γη = Matrix.diagonal ![(3 / 2 : ℝ)] := by
    ext i j; fin_cases i; fin_cases j
    simp [Γη, goalNoiseCov_def, W, Fd, Γpr, P, SρInv, Γnd, Matrix.mul_apply, Matrix.sub_apply]
    norm_num
  have hΓη : Γη.PosDef := by
    rw [hΓη_eq, Matrix.posDef_diagonal_iff]
    intro i; fin_cases i; norm_num
  have hchol :=
    goalEIG_offline_online_cholesky W Fd Matrix.isSymm_one P hSρ hSsqrt hSInv hΓη
  obtain ⟨_, _, hL_eq, hmain⟩ := hchol
  exact ⟨hW, hSρ, hΓη, _, hL_eq, hmain⟩

end OfflineOnlineDecomposition

end Papers.arxiv_2102_06627
