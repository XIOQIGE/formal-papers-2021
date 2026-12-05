module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakytzhan Kurmanbek, Yogi Erlangga, Yerlan
   Amanbek, "Inverse properties of a class of pentadiagonal matrices related to higher order
   difference operators", arXiv:2104.02280 (v1), https://arxiv.org/abs/2104.02280. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.InducedLpNorm
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Poisson
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Core Definitions for `arXiv:2104.02280v1`

Shared definitions and definitional unfolding lemmas for the fourth-order nonlinear beam BVP,
discrete finite-difference system, fixed-point iteration (via `Matrix.lpOpNorm`), clamped-free
matrix and inverse, and clamped-clamped matrix and contraction-rate factor.
-/

public section

open scoped ENNReal Matrix

namespace Papers.arxiv_2104_02280

/-! ### Continuous fourth-order nonlinear beam BVP -/

/-- $C^4$ solution of $\phi^{(4)}(x) = K e^{-\phi(x)}$ on $(0, 1)$. -/
def IsBeamEquationSolution (K : ℝ) (φ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 4 φ ∧ ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 4 φ x = K * Real.exp (-φ x)

@[simp, grind =] theorem isBeamEquationSolution_iff (K : ℝ) (φ : ℝ → ℝ) :
    IsBeamEquationSolution K φ ↔ ContDiff ℝ 4 φ ∧
      ∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 4 φ x = K * Real.exp (-φ x) := by rfl

/-- Clamped-free boundary conditions $\phi(0) = \phi'(0) = 0$ and $\phi''(1) = \phi'''(1) = 0$. -/
def IsClampedFreeBeamBC (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ deriv φ 0 = 0 ∧ iteratedDeriv 2 φ 1 = 0 ∧ iteratedDeriv 3 φ 1 = 0

@[simp, grind =] theorem isClampedFreeBeamBC_iff (φ : ℝ → ℝ) : IsClampedFreeBeamBC φ ↔
    φ 0 = 0 ∧ deriv φ 0 = 0 ∧ iteratedDeriv 2 φ 1 = 0 ∧ iteratedDeriv 3 φ 1 = 0 := by rfl

/-- Clamped-clamped boundary conditions $\phi(0) = \phi'(0) = 0$ and $\phi(1) = \phi'(1) = 0$. -/
def IsClampedClampedBeamBC (φ : ℝ → ℝ) : Prop :=
  φ 0 = 0 ∧ deriv φ 0 = 0 ∧ φ 1 = 0 ∧ deriv φ 1 = 0

@[simp, grind =] theorem isClampedClampedBeamBC_iff (φ : ℝ → ℝ) :
    IsClampedClampedBeamBC φ ↔ φ 0 = 0 ∧ deriv φ 0 = 0 ∧ φ 1 = 0 ∧ deriv φ 1 = 0 := by rfl

/-- Mixed formulation $\omega'' = K e^{-\phi}$, $\omega(1)=\omega'(1)=0$, $\phi'' = \omega$,
$\phi(0)=\phi'(0)=0$. -/
def IsMixedClampedFreeBeamSystem (K : ℝ) (φ ω : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 φ ∧ ContDiff ℝ 2 ω ∧
    (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 ω x = K * Real.exp (-φ x)) ∧
    ω 1 = 0 ∧ deriv ω 1 = 0 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 φ x = ω x) ∧
    φ 0 = 0 ∧ deriv φ 0 = 0

@[simp, grind =] theorem isMixedClampedFreeBeamSystem_iff (K : ℝ) (φ ω : ℝ → ℝ) :
    IsMixedClampedFreeBeamSystem K φ ω ↔ ContDiff ℝ 2 φ ∧ ContDiff ℝ 2 ω ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, iteratedDeriv 2 ω x = K * Real.exp (-φ x)) ∧
      ω 1 = 0 ∧ deriv ω 1 = 0 ∧ (∀ x ∈ Set.Icc (0 : ℝ) 1, iteratedDeriv 2 φ x = ω x) ∧
      φ 0 = 0 ∧ deriv φ 0 = 0 := by rfl

/-! ### Nonlinear discrete system and fixed-point iteration -/

/-- Componentwise negative exponential $\exp(-u)$ on $\mathbb{R}^n$. -/
noncomputable def vecExpNeg {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ := fun i ↦ Real.exp (-u i)

@[simp, grind =] theorem vecExpNeg_apply {n : ℕ} (u : Fin n → ℝ) (i : Fin n) :
    vecExpNeg u i = Real.exp (-u i) := by rfl

/-- Discrete nonlinear finite-difference beam equation $A u = h^4 K \exp(-u)$. -/
def IsDiscreteBeamSolution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ) (u : Fin n → ℝ) :
    Prop := A *ᵥ u = (h ^ 4 * K) • vecExpNeg u

@[simp, grind =] theorem isDiscreteBeamSolution_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (h K : ℝ) (u : Fin n → ℝ) :
    IsDiscreteBeamSolution A h K u ↔ A *ᵥ u = (h ^ 4 * K) • vecExpNeg u := by rfl

/-- Fixed-point operator $u \mapsto h^4 K A^{-1} \exp(-u)$ on $\mathbb{R}^n$. -/
noncomputable def fixedPointStep {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ)
    (u : Fin n → ℝ) : Fin n → ℝ := (h ^ 4 * K) • (A⁻¹ *ᵥ vecExpNeg u)

theorem fixedPointStep_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ) (u : Fin n → ℝ) :
    fixedPointStep A h K u = (h ^ 4 * K) • (A⁻¹ *ᵥ vecExpNeg u) := by rfl

@[simp, grind =] theorem fixedPointStep_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ)
    (u : Fin n → ℝ) (i : Fin n) :
    fixedPointStep A h K u i = h ^ 4 * K * (A⁻¹ *ᵥ vecExpNeg u) i := by rfl

/-- Fixed-point iterates $u^{\ell + 1} = h^4 K A^{-1} \exp(-u^\ell)$ starting from $u_0$. -/
noncomputable def fixedPointIter {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ)
    (u₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => u₀
  | ℓ + 1 => fixedPointStep A h K (fixedPointIter A h K u₀ ℓ)

@[simp, grind =] theorem fixedPointIter_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ)
    (u₀ : Fin n → ℝ) : fixedPointIter A h K u₀ 0 = u₀ := by rfl

@[simp, grind =] theorem fixedPointIter_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ)
    (u₀ : Fin n → ℝ) (ℓ : ℕ) :
    fixedPointIter A h K u₀ (ℓ + 1) = fixedPointStep A h K (fixedPointIter A h K u₀ ℓ) := by rfl

/-- Contraction rate factor $L_p = h^4 K \|A^{-1}\|_p$ using canonical `Matrix.lpOpNorm`. -/
noncomputable def contractionFactor (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ) : ℝ := h ^ 4 * K * Matrix.lpOpNorm p A⁻¹

theorem contractionFactor_def (p : ℝ≥0∞) [Fact (1 ≤ p)] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (h K : ℝ) :
    contractionFactor p A h K = h ^ 4 * K * Matrix.lpOpNorm p A⁻¹ := by rfl

/-! ### Clamped-free and clamped-clamped pentadiagonal matrices -/

/-- Nonsymmetric $n \times n$ clamped-free finite-difference matrix $A$ (Eq. `\eqref{eq6}`). -/
def clampedFreeMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
  if i.1 = 0 then if j.1 = 0 then 7 else if j.1 = 1 then -4 else if j.1 = 2 then 1 else 0
  else if i.1 = 1 then
    if j.1 = 0 then -4 else if j.1 = 1 then 6 else if j.1 = 2 then -4 else if j.1 = 3 then 1 else 0
  else if i.1 + 2 < n then
    if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -4 else if j.1 = i.1 then 6
    else if j.1 = i.1 + 1 then -4 else if j.1 = i.1 + 2 then 1 else 0
  else if i.1 + 2 = n then
    if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -4 else if j.1 = i.1 then 5
    else if j.1 = i.1 + 1 then -2 else 0
  else if j.1 + 2 = i.1 then 2 else if j.1 + 1 = i.1 then -4 else if j.1 = i.1 then 2 else 0

@[simp, grind =] theorem clampedFreeMat_apply (n : ℕ) (i j : Fin n) : clampedFreeMat n i j =
    if i.1 = 0 then if j.1 = 0 then 7 else if j.1 = 1 then -4 else if j.1 = 2 then 1 else 0
    else if i.1 = 1 then
      if j.1 = 0 then -4 else if j.1 = 1 then 6 else if j.1 = 2 then -4 else if j.1 =
        3 then 1 else 0
    else if i.1 + 2 < n then
      if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -4 else if j.1 = i.1 then 6
      else if j.1 = i.1 + 1 then -4 else if j.1 = i.1 + 2 then 1 else 0
    else if i.1 + 2 = n then
      if j.1 + 2 = i.1 then 1 else if j.1 + 1 = i.1 then -4 else if j.1 = i.1 then 5
      else if j.1 = i.1 + 1 then -2 else 0
    else if j.1 + 2 = i.1 then 2 else if j.1 + 1 = i.1 then -4
      else if j.1 = i.1 then 2 else 0 := by rfl

/-- Explicit inverse $B = A^{-1}$ of `clampedFreeMat n` for $n \ge 5$ (Theorem `\ref{theo01}`). -/
noncomputable def clampedFreeInvMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
  let I : ℝ := (i.1 : ℝ) + 1; let J : ℝ := (j.1 : ℝ) + 1
  if i.1 + 1 = n ∧ j.1 + 1 = n then (n : ℝ) * (2 * (n : ℝ) ^ 2 + 1) / 12
  else if j.1 + 1 = n then (1 / 2) * ((3 * (n : ℝ) * I ^ 2 + I - I ^ 3) / 6)
  else if j ≤ i then (3 * I * J ^ 2 + J - J ^ 3) / 6 else (3 * J * I ^ 2 + I - I ^ 3) / 6

@[simp, grind =] theorem clampedFreeInvMat_apply (n : ℕ) (i j : Fin n) :
    clampedFreeInvMat n i j =
      if i.1 + 1 = n ∧ j.1 + 1 = n then (n : ℝ) * (2 * (n : ℝ) ^ 2 + 1) / 12
      else if j.1 + 1 = n then
        (1 / 2) * ((3 * (n : ℝ) * ((i.1 : ℝ) + 1) ^ 2 + ((i.1 : ℝ) + 1) - ((i.1 : ℝ) + 1) ^ 3) / 6)
      else if j ≤ i then
        (3 * ((i.1 : ℝ) + 1) * ((j.1 : ℝ) + 1) ^ 2 + ((j.1 : ℝ) + 1) - ((j.1 : ℝ) + 1) ^ 3) / 6
      else
        (3 * ((j.1 : ℝ) + 1) * ((i.1 : ℝ) + 1) ^ 2 + ((i.1 : ℝ) + 1) - ((i.1 : ℝ) + 1) ^ 3) / 6 :=
  by rfl

/-- Symmetric centrosymmetric $n \times n$ clamped-clamped matrix $A$ (Eq. `\eqref{cc1}`). -/
def clampedClampedMat (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then
      if i.1 = 0 ∧ i.1 + 1 = n then 8 else if i.1 = 0 ∨ i.1 + 1 = n then 7 else 6
    else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
    else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0

@[simp, grind =] theorem clampedClampedMat_apply (n : ℕ) (i j : Fin n) :
    clampedClampedMat n i j =
      if i.1 = j.1 then
        if i.1 = 0 ∧ i.1 + 1 = n then 8 else if i.1 = 0 ∨ i.1 + 1 = n then 7 else 6
      else if i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then -4
      else if i.1 + 2 = j.1 ∨ j.1 + 2 = i.1 then 1 else 0 := by rfl

/-- Contraction-rate factor $(1 + 8 / (n + 1)^2) / 384$ for the clamped-clamped problem. -/
noncomputable def clampedClampedRateFactor (n : ℕ) : ℝ := (1 + 8 / ((n : ℝ) + 1) ^ 2) / 384

theorem clampedClampedRateFactor_def (n : ℕ) :
    clampedClampedRateFactor n = (1 + 8 / ((n : ℝ) + 1) ^ 2) / 384 := by rfl

end Papers.arxiv_2104_02280
