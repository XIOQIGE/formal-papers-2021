/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Microlocal.MoyalPolynomial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Lp
public import TauCeti.LinearAlgebra.Matrix.Pauli
import Mathlib.Tactic.FinCases

/-!
# Shared definitions for `arXiv:2110.13024v1` (Berry-Chern monopoles and spectral flows)

This module defines the canonical matrices, Schwartz-space differential operators, symbol maps,
and Hermite-Fock spinor states shared across the formalization of Pierre Delplace,
*Berry-Chern monopoles and spectral flows* (`arXiv:2110.13024v1`, CC BY 4.0).

## Main definitions

* `Papers.arxiv_2110_13024.spinVal`, `spinProj`, `spinZ`, `spinPlus`, `spinMinus`, `spinX`,
  `spinY`, `spinDot`: spin-`S` (`2S = N`) `su(2)` matrices on `ℂ^{N+1}` with descending
  quantization axis `m_S = N/2 - i`.
* `Papers.arxiv_2110_13024.annihilOp`, `createOp`, `scaledAnnihilOp`, `scaledCreateOp`:
  bosonic ladder operators on complex Schwartz space `𝓢(ℝ, ℂ)`.
* `Papers.arxiv_2110_13024.spinMatrixOp`, `dirac2DOp`, `dirac2DTildeOp`, `polaritonOp`,
  `ezawaOp`, `ezawaDiffOp`, `ezawaDiffAdjOp`, `shallowWaterOp`: differential operator Hamiltonians
  and off-diagonal Fredholm building blocks acting on `Fin (N + 1) → 𝓢(ℝ, ℂ)`.
* `Papers.arxiv_2110_13024.ezawaMap`, `unitSphereVec`, `spinHalfSouthSpinor`,
  `spinHalfNorthSpinor`, `polaritonSymbol`: symbol Hamiltonian maps and spinor gauges.

## Source correspondence

* Section 2.1 (`eq:Dirac2D`, `eq:ann1`, `eq:H_Dop`), Section 2.3 (`eq:2x2simple`, `eq:gauge_S`,
  `eq:gauge_N`), Section 2.4 (`eq:polariton`), Section 3.1 (`eq:h.S`, `eq:spin_ladder`),
  Section 3.2 (`eq:gen_hop`, `eq:gen_symbol_model`), Appendix C (`sec:appendix_SW`) of
  `Berry-Chern_monopoles.tex` (`arXiv:2110.13024v1`).
-/

public section

noncomputable section

open Complex Matrix SchwartzMap
open scoped ComplexConjugate

namespace Papers.arxiv_2110_13024

/-! ### Spin-`S` (`2S = N`) representation matrices -/

/-- The spin quantum number `S = N / 2` corresponding to an `(N + 1)`-dimensional irreducible
representation of `su(2)`. -/
def spinVal (N : ℕ) : ℝ := (N : ℝ) / 2

theorem spinVal_def (N : ℕ) : spinVal N = (N : ℝ) / 2 := (rfl)

/-- The `z`-projection `m_S = N / 2 - i` of basis index `i : Fin (N + 1)` in descending order
`S, S - 1, ..., -S`. -/
def spinProj (N : ℕ) (i : Fin (N + 1)) : ℝ := (N : ℝ) / 2 - (i : ℝ)

theorem spinProj_def (N : ℕ) (i : Fin (N + 1)) :
    spinProj N i = (N : ℝ) / 2 - (i : ℝ) := (rfl)

@[simp]
theorem spinProj_zero (N : ℕ) : spinProj N 0 = spinVal N := by
  simp [spinProj_def, spinVal_def]

@[simp]
theorem spinProj_last (N : ℕ) : spinProj N (Fin.last N) = -spinVal N := by
  simp [spinProj_def, spinVal_def]
  ring

/-- The spin ladder coefficient `√((i + 1)(N - i))` coupling spin projections `S - i - 1` and
`S - i`. -/
def spinLadderWeight (N i : ℕ) : ℝ :=
  Real.sqrt (((i : ℝ) + 1) * ((N : ℝ) - (i : ℝ)))

theorem spinLadderWeight_def (N i : ℕ) :
    spinLadderWeight N i = Real.sqrt (((i : ℝ) + 1) * ((N : ℝ) - (i : ℝ))) := (rfl)

/-- The spin ladder squared identity `((i + 1)(N - i)) = S(S + 1) - m_S (m_S + 1)` for
`m_S = N / 2 - (i + 1)`. -/
theorem spinLadderWeight_sq {N : ℕ} (j : Fin (N + 1)) (hj : 0 < (j : ℕ)) :
    spinLadderWeight N ((j : ℕ) - 1) ^ 2 =
      spinVal N * (spinVal N + 1) - spinProj N j * (spinProj N j + 1) := by
  have hjle : (j : ℕ) ≤ N := Nat.le_of_lt_succ j.isLt
  have hcast : (((j : ℕ) - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
    rw [Nat.cast_sub hj, Nat.cast_one]
  rw [spinLadderWeight_def, Real.sq_sqrt]
  · rw [hcast, spinVal_def, spinProj_def]
    ring
  · have h1 : (0 : ℝ) ≤ (((j : ℕ) - 1 : ℕ) : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) ≤ (N : ℝ) - (((j : ℕ) - 1 : ℕ) : ℝ) := by
      rw [hcast]
      have hjr : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hjle
      linarith
    exact mul_nonneg h1 h2

/-- The diagonal spin operator `S_z` on `ℂ^{N + 1}` in the descending `|m_S⟩` basis. -/
def spinZ (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.diagonal fun i ↦ (spinProj N i : ℂ)

theorem spinZ_def (N : ℕ) :
    spinZ N = Matrix.diagonal fun i ↦ (spinProj N i : ℂ) := (rfl)

@[simp]
theorem spinZ_apply (N : ℕ) (i j : Fin (N + 1)) :
    spinZ N i j = if i = j then (spinProj N i : ℂ) else 0 := by
  simp [spinZ_def, Matrix.diagonal_apply]

/-- The spin raising operator `S_+` mapping `|m_S⟩ ↦ √(S(S+1) - m_S(m_S+1)) |m_S + 1⟩`. -/
def spinPlus (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun (i j : Fin (N + 1)) ↦
    if (i : ℕ) + 1 = (j : ℕ) then (spinLadderWeight N i : ℂ) else 0

theorem spinPlus_def (N : ℕ) :
    spinPlus N =
      Matrix.of fun (i j : Fin (N + 1)) ↦
        if (i : ℕ) + 1 = (j : ℕ) then (spinLadderWeight N i : ℂ) else 0 :=
  (rfl)

@[simp]
theorem spinPlus_apply (N : ℕ) (i j : Fin (N + 1)) :
    spinPlus N i j = if (i : ℕ) + 1 = (j : ℕ) then (spinLadderWeight N i : ℂ) else 0 := (rfl)

/-- The spin lowering operator `S_-` mapping `|m_S⟩ ↦ √(S(S+1) - m_S(m_S-1)) |m_S - 1⟩`. -/
def spinMinus (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.of fun (i j : Fin (N + 1)) ↦
    if (j : ℕ) + 1 = (i : ℕ) then (spinLadderWeight N j : ℂ) else 0

theorem spinMinus_def (N : ℕ) :
    spinMinus N =
      Matrix.of fun (i j : Fin (N + 1)) ↦
        if (j : ℕ) + 1 = (i : ℕ) then (spinLadderWeight N j : ℂ) else 0 :=
  (rfl)

@[simp]
theorem spinMinus_apply (N : ℕ) (i j : Fin (N + 1)) :
    spinMinus N i j = if (j : ℕ) + 1 = (i : ℕ) then (spinLadderWeight N j : ℂ) else 0 := (rfl)

/-- The spin `x`-component matrix `S_x = (1 / 2) (S_+ + S_-)`. -/
def spinX (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((2 : ℂ)⁻¹) • (spinPlus N + spinMinus N)

theorem spinX_def (N : ℕ) : spinX N = ((2 : ℂ)⁻¹) • (spinPlus N + spinMinus N) := (rfl)

@[simp]
theorem spinX_apply (N : ℕ) (i j : Fin (N + 1)) :
    spinX N i j = (2 : ℂ)⁻¹ * (spinPlus N i j + spinMinus N i j) := by
  simp [spinX_def]

/-- The spin `y`-component matrix `S_y = (1 / (2i)) (S_+ - S_-)`. -/
def spinY (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  ((2 * Complex.I)⁻¹) • (spinPlus N - spinMinus N)

theorem spinY_def (N : ℕ) :
    spinY N = ((2 * Complex.I)⁻¹) • (spinPlus N - spinMinus N) := (rfl)

@[simp]
theorem spinY_apply (N : ℕ) (i j : Fin (N + 1)) :
    spinY N i j = (2 * Complex.I)⁻¹ * (spinPlus N i j - spinMinus N i j) := by
  simp [spinY_def]

/-- The symbol Hamiltonian `h · Ŝ = h₀ S_x + h₁ S_y + h₂ S_z` of a spin-`S` `h · Ŝ` model. -/
def spinDot (N : ℕ) (h : Fin 3 → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  (h 0 : ℂ) • spinX N + (h 1 : ℂ) • spinY N + (h 2 : ℂ) • spinZ N

theorem spinDot_def (N : ℕ) (h : Fin 3 → ℝ) :
    spinDot N h = (h 0 : ℂ) • spinX N + (h 1 : ℂ) • spinY N + (h 2 : ℂ) • spinZ N := (rfl)

@[simp]
theorem spinDot_apply (N : ℕ) (h : Fin 3 → ℝ) (i j : Fin (N + 1)) :
    spinDot N h i j =
      (h 0 : ℂ) * spinX N i j + (h 1 : ℂ) * spinY N i j + (h 2 : ℂ) * spinZ N i j := by
  simp [spinDot_def]

/-! ### Complex Hermite states and bosonic ladder operators on `𝓢(ℝ, ℂ)` -/

/-- The `n`-th Hermite function regarded as a complex-valued Schwartz function `𝓢(ℝ, ℂ)`. -/
def hermiteSchwartzC (n : ℕ) : 𝓢(ℝ, ℂ) :=
  (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM

theorem hermiteSchwartzC_def (n : ℕ) :
    hermiteSchwartzC n = (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM := (rfl)

@[simp]
theorem hermiteSchwartzC_apply (n : ℕ) (x : ℝ) :
    hermiteSchwartzC n x = (TauCeti.hermiteFunction n x : ℂ) := by
  simp [hermiteSchwartzC_def, TauCeti.hermiteSchwartzMap_apply]

/-- The `n`-th Hermite basis vector in `L²(ℝ, ℂ)`. -/
def hermiteLpC (n : ℕ) : MeasureTheory.Lp ℂ 2 (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  TauCeti.hermiteFunctionLp ℂ n

theorem hermiteLpC_def (n : ℕ) : hermiteLpC n = TauCeti.hermiteFunctionLp ℂ n := (rfl)

/-- The bosonic annihilation operator `a = (x + ∂_x) / √2` on `𝓢(ℝ, ℂ)`. -/
def annihilOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (Analysis.Microlocal.posOp + Complex.I • Analysis.Microlocal.momOp)

theorem annihilOp_def :
    annihilOp =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (Analysis.Microlocal.posOp + Complex.I • Analysis.Microlocal.momOp) := (rfl)

@[simp]
theorem annihilOp_apply (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    annihilOp u x = ((Real.sqrt 2 : ℂ)⁻¹) * ((x : ℂ) * u x + deriv u x) := by
  rw [annihilOp_def, smul_apply, add_apply,
    smul_apply, smul_apply, add_apply, smul_apply,
    Analysis.Microlocal.posOp_apply, Analysis.Microlocal.momOp_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- The bosonic creation operator `a† = (x - ∂_x) / √2` on `𝓢(ℝ, ℂ)`. -/
def createOp : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (Analysis.Microlocal.posOp - Complex.I • Analysis.Microlocal.momOp)

theorem createOp_def :
    createOp =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        (Analysis.Microlocal.posOp - Complex.I • Analysis.Microlocal.momOp) := (rfl)

@[simp]
theorem createOp_apply (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    createOp u x = ((Real.sqrt 2 : ℂ)⁻¹) * ((x : ℂ) * u x - deriv u x) := by
  rw [createOp_def, smul_apply, sub_apply,
    smul_apply, smul_apply, sub_apply, smul_apply,
    Analysis.Microlocal.posOp_apply, Analysis.Microlocal.momOp_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- The rescaled annihilation operator `a_ℓ = (x / ℓ + ℓ ∂_x) / √2` on `𝓢(ℝ, ℂ)`. -/
def scaledAnnihilOp (ℓ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    ((ℓ⁻¹ : ℂ) • Analysis.Microlocal.posOp +
      (ℓ : ℂ) • (Complex.I • Analysis.Microlocal.momOp))

theorem scaledAnnihilOp_def (ℓ : ℝ) :
    scaledAnnihilOp ℓ =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        ((ℓ⁻¹ : ℂ) • Analysis.Microlocal.posOp +
          (ℓ : ℂ) • (Complex.I • Analysis.Microlocal.momOp)) := (rfl)

@[simp]
theorem scaledAnnihilOp_apply (ℓ : ℝ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    scaledAnnihilOp ℓ u x =
      ((Real.sqrt 2 : ℂ)⁻¹) * ((ℓ⁻¹ : ℂ) * ((x : ℂ) * u x) + (ℓ : ℂ) * deriv u x) := by
  rw [scaledAnnihilOp_def, smul_apply, add_apply,
    smul_apply, smul_apply,
    smul_apply, smul_apply, add_apply, smul_apply, smul_apply, smul_apply,
    Analysis.Microlocal.posOp_apply, Analysis.Microlocal.momOp_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-- The rescaled creation operator `a_ℓ† = (x / ℓ - ℓ ∂_x) / √2` on `𝓢(ℝ, ℂ)`. -/
def scaledCreateOp (ℓ : ℝ) : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  ((Real.sqrt 2 : ℂ)⁻¹) •
    ((ℓ⁻¹ : ℂ) • Analysis.Microlocal.posOp -
      (ℓ : ℂ) • (Complex.I • Analysis.Microlocal.momOp))

theorem scaledCreateOp_def (ℓ : ℝ) :
    scaledCreateOp ℓ =
      ((Real.sqrt 2 : ℂ)⁻¹) •
        ((ℓ⁻¹ : ℂ) • Analysis.Microlocal.posOp -
          (ℓ : ℂ) • (Complex.I • Analysis.Microlocal.momOp)) := (rfl)

@[simp]
theorem scaledCreateOp_apply (ℓ : ℝ) (u : 𝓢(ℝ, ℂ)) (x : ℝ) :
    scaledCreateOp ℓ u x =
      ((Real.sqrt 2 : ℂ)⁻¹) * ((ℓ⁻¹ : ℂ) * ((x : ℂ) * u x) - (ℓ : ℂ) * deriv u x) := by
  rw [scaledCreateOp_def, smul_apply, sub_apply,
    smul_apply, smul_apply,
    smul_apply, smul_apply, sub_apply, smul_apply, smul_apply, smul_apply,
    Analysis.Microlocal.posOp_apply, Analysis.Microlocal.momOp_apply, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, ← mul_assoc Complex.I, mul_neg, Complex.I_mul_I, neg_neg, one_mul]

/-! ### Spinor-valued differential operators -/

/-- Lift a spin matrix `M` and scalar Schwartz operator `T` to their tensor product action
`(M ⊗ T) ψ i = ∑ j, M i j • T (ψ j)` on `(N + 1)`-component Schwartz spinors. -/
def spinMatrixOp {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    (Fin (N + 1) → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin (N + 1) → 𝓢(ℝ, ℂ)) :=
  ContinuousLinearMap.pi fun i ↦
    ∑ j : Fin (N + 1), M i j • (T.comp (ContinuousLinearMap.proj j))

theorem spinMatrixOp_def {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) :
    spinMatrixOp M T =
      ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin (N + 1), M i j • (T.comp (ContinuousLinearMap.proj j)) := (rfl)

@[simp]
theorem spinMatrixOp_apply {N : ℕ} (M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)
    (T : 𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ)) (ψ : Fin (N + 1) → 𝓢(ℝ, ℂ)) (i : Fin (N + 1)) :
    spinMatrixOp M T ψ i = ∑ j : Fin (N + 1), M i j • T (ψ j) := by
  simp [spinMatrixOp_def]

/-- The 2D anisotropic-mass Dirac Hamiltonian `H_D` in position representation `p_x = -i ħ ∂_x`,
`p_y = ħ k_y` with linearized mass `m(x) = β x`. -/
def dirac2DOp (c β ky hbar : ℝ) :
    (Fin 2 → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin 2 → 𝓢(ℝ, ℂ)) :=
  ((c * hbar) : ℂ) • spinMatrixOp !![0, 1; 1, 0] Analysis.Microlocal.momOp +
    ((c * hbar * ky) : ℂ) • spinMatrixOp !![0, -Complex.I; Complex.I, 0]
      (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
    ((c ^ 2 * β) : ℂ) • spinMatrixOp !![1, 0; 0, -1] Analysis.Microlocal.posOp

theorem dirac2DOp_def (c β ky hbar : ℝ) :
    dirac2DOp c β ky hbar =
      ((c * hbar) : ℂ) • spinMatrixOp !![0, 1; 1, 0] Analysis.Microlocal.momOp +
        ((c * hbar * ky) : ℂ) • spinMatrixOp !![0, -Complex.I; Complex.I, 0]
          (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
        ((c ^ 2 * β) : ℂ) • spinMatrixOp !![1, 0; 0, -1] Analysis.Microlocal.posOp := (rfl)

@[simp]
theorem dirac2DOp_apply_zero (c β ky hbar : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) (x : ℝ) :
    dirac2DOp c β ky hbar ψ 0 x =
      (c : ℂ) * ((c * β : ℂ) * ((x : ℂ) * ψ 0 x) -
        Complex.I * ((hbar : ℂ) * deriv (ψ 1) x + (hbar * ky : ℂ) * ψ 1 x)) := by
  rw [dirac2DOp_def]
  simp only [Nat.reduceAdd, Fin.isValue, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply,
    spinMatrixOp_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, Fin.sum_univ_two, zero_smul, Matrix.cons_val_one, one_smul, zero_add,
    ContinuousLinearMap.id_apply, neg_smul, smul_neg, add_zero, Analysis.Microlocal.momOp_apply,
    neg_mul, smul_eq_mul, neg_apply, Analysis.Microlocal.posOp_apply]
  ring

@[simp]
theorem dirac2DOp_apply_one (c β ky hbar : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) (x : ℝ) :
    dirac2DOp c β ky hbar ψ 1 x =
      (c : ℂ) * ((-Complex.I * (hbar : ℂ) * deriv (ψ 0) x +
        Complex.I * (hbar * ky : ℂ) * ψ 0 x) - (c * β : ℂ) * ((x : ℂ) * ψ 1 x)) := by
  rw [dirac2DOp_def]
  simp only [Nat.reduceAdd, Fin.isValue, add_apply, smul_apply, Pi.add_apply, Pi.smul_apply,
    spinMatrixOp_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Fin.sum_univ_two, Matrix.cons_val_zero, one_smul, zero_smul, add_zero,
    ContinuousLinearMap.id_apply, neg_smul, zero_add, smul_neg, Analysis.Microlocal.momOp_apply,
    neg_mul, smul_eq_mul, neg_apply, Analysis.Microlocal.posOp_apply]
  ring

/-- The spin-rotated 2D Dirac Hamiltonian `H̃_D = [[ħ c k_y, β c² x - ħ c ∂_x],
[β c² x + ħ c ∂_x, -ħ c k_y]]`. -/
def dirac2DTildeOp (c β ky hbar : ℝ) :
    (Fin 2 → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin 2 → 𝓢(ℝ, ℂ)) :=
  spinMatrixOp !![(hbar * c * ky : ℂ), 0; 0, -(hbar * c * ky : ℂ)]
      (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
    spinMatrixOp !![0, 1; 1, 0] ((β * c ^ 2 : ℂ) • Analysis.Microlocal.posOp) +
    spinMatrixOp !![0, -1; 1, 0]
      (((hbar * c : ℂ) * Complex.I) • Analysis.Microlocal.momOp)

theorem dirac2DTildeOp_def (c β ky hbar : ℝ) :
    dirac2DTildeOp c β ky hbar =
      spinMatrixOp !![(hbar * c * ky : ℂ), 0; 0, -(hbar * c * ky : ℂ)]
          (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
        spinMatrixOp !![0, 1; 1, 0] ((β * c ^ 2 : ℂ) • Analysis.Microlocal.posOp) +
        spinMatrixOp !![0, -1; 1, 0]
          (((hbar * c : ℂ) * Complex.I) • Analysis.Microlocal.momOp) := (rfl)

@[simp]
theorem dirac2DTildeOp_apply_zero (c β ky hbar : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) (x : ℝ) :
    dirac2DTildeOp c β ky hbar ψ 0 x =
      (hbar * c * ky : ℂ) * ψ 0 x +
        ((β * c ^ 2 : ℂ) * ((x : ℂ) * ψ 1 x) - (hbar * c : ℂ) * deriv (ψ 1) x) := by
  rw [dirac2DTildeOp_def]
  simp only [Nat.reduceAdd, Fin.isValue, add_apply, Pi.add_apply, spinMatrixOp_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    ContinuousLinearMap.id_apply, Fin.sum_univ_two, Matrix.cons_val_one, zero_smul, add_zero,
    smul_apply, one_smul, zero_add, neg_smul, smul_eq_mul, Analysis.Microlocal.posOp_apply,
    neg_apply, Analysis.Microlocal.momOp_apply, neg_mul, mul_neg, neg_neg]
  linear_combination ((hbar * c : ℂ) * deriv (ψ 1) x) * Complex.I_mul_I

@[simp]
theorem dirac2DTildeOp_apply_one (c β ky hbar : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) (x : ℝ) :
    dirac2DTildeOp c β ky hbar ψ 1 x =
      ((β * c ^ 2 : ℂ) * ((x : ℂ) * ψ 0 x) + (hbar * c : ℂ) * deriv (ψ 0) x) -
        (hbar * c * ky : ℂ) * ψ 1 x := by
  rw [dirac2DTildeOp_def]
  simp only [Nat.reduceAdd, Fin.isValue, add_apply, Pi.add_apply, spinMatrixOp_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
    ContinuousLinearMap.id_apply, Fin.sum_univ_two, Matrix.cons_val_zero, zero_smul, neg_smul,
    zero_add, smul_apply, one_smul, add_zero, neg_apply, smul_eq_mul,
    Analysis.Microlocal.posOp_apply, Analysis.Microlocal.momOp_apply, neg_mul, mul_neg]
  linear_combination -((hbar * c : ℂ) * deriv (ψ 0) x) * Complex.I_mul_I

/-- The polariton-like two-band symbol matrix `[[c k_x, conj γ], [γ, Ω]]`. -/
def polaritonSymbol (c kx Ω : ℝ) (γ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(c * kx : ℂ), star γ; γ, (Ω : ℂ)]

theorem polaritonSymbol_def (c kx Ω : ℝ) (γ : ℂ) :
    polaritonSymbol c kx Ω γ = !![(c * kx : ℂ), star γ; γ, (Ω : ℂ)] := (rfl)

@[simp]
theorem polaritonSymbol_apply (c kx Ω : ℝ) (γ : ℂ) :
    polaritonSymbol c kx Ω γ = !![(c * kx : ℂ), star γ; γ, (Ω : ℂ)] := (rfl)

/-- The quantized polariton-like operator Hamiltonian obtained via `k_y ↦ -i ∂_y` and
`m(y) = sgn * β * y` in `γ(k_y, m) = k_y + i m`. -/
def polaritonOp (c kx Ω β sgn : ℝ) :
    (Fin 2 → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin 2 → 𝓢(ℝ, ℂ)) :=
  spinMatrixOp !![(c * kx : ℂ), 0; 0, (Ω : ℂ)] (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
    spinMatrixOp !![0, 1; 0, 0]
      (Analysis.Microlocal.momOp - (Complex.I * (sgn * β : ℂ)) • Analysis.Microlocal.posOp) +
    spinMatrixOp !![0, 0; 1, 0]
      (Analysis.Microlocal.momOp + (Complex.I * (sgn * β : ℂ)) • Analysis.Microlocal.posOp)

theorem polaritonOp_def (c kx Ω β sgn : ℝ) :
    polaritonOp c kx Ω β sgn =
      spinMatrixOp !![(c * kx : ℂ), 0; 0, (Ω : ℂ)] (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
        spinMatrixOp !![0, 1; 0, 0]
          (Analysis.Microlocal.momOp - (Complex.I * (sgn * β : ℂ)) • Analysis.Microlocal.posOp) +
        spinMatrixOp !![0, 0; 1, 0]
          (Analysis.Microlocal.momOp +
            (Complex.I * (sgn * β : ℂ)) • Analysis.Microlocal.posOp) := (rfl)

@[simp]
theorem polaritonOp_apply_zero (c kx Ω β sgn : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) (y : ℝ) :
    polaritonOp c kx Ω β sgn ψ 0 y =
      (c * kx : ℂ) * ψ 0 y -
        Complex.I * (deriv (ψ 1) y + (sgn * β : ℂ) * ((y : ℂ) * ψ 1 y)) := by
  rw [polaritonOp_def]
  simp only [Nat.reduceAdd, Fin.isValue, add_apply, Pi.add_apply, spinMatrixOp_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero,
    ContinuousLinearMap.id_apply, Fin.sum_univ_two, Matrix.cons_val_one, zero_smul, add_zero,
    sub_apply, smul_apply, one_smul, zero_add, smul_add, smul_eq_mul,
    Analysis.Microlocal.momOp_apply, neg_mul, Analysis.Microlocal.posOp_apply]
  ring

@[simp]
theorem polaritonOp_apply_one (c kx Ω β sgn : ℝ) (ψ : Fin 2 → 𝓢(ℝ, ℂ)) (y : ℝ) :
    polaritonOp c kx Ω β sgn ψ 1 y =
      (Ω : ℂ) * ψ 1 y -
        Complex.I * (deriv (ψ 0) y - (sgn * β : ℂ) * ((y : ℂ) * ψ 0 y)) := by
  rw [polaritonOp_def]
  simp only [Nat.reduceAdd, Fin.isValue, add_apply, Pi.add_apply, spinMatrixOp_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one,
    ContinuousLinearMap.id_apply, Fin.sum_univ_two, Matrix.cons_val_zero, zero_smul,
    Complex.coe_smul, zero_add, sub_apply, smul_apply, add_zero, smul_add, one_smul, real_smul,
    Analysis.Microlocal.momOp_apply, neg_mul, Analysis.Microlocal.posOp_apply, smul_eq_mul]
  ring

/-- The off-diagonal Fredholm building-block operator `D = a^d ⊗ S_-` on
`Fin (N + 1) → 𝓢(ℝ, ℂ)`. -/
def ezawaDiffOp (N d : ℕ) : (Fin (N + 1) → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin (N + 1) → 𝓢(ℝ, ℂ)) :=
  spinMatrixOp (spinMinus N) (annihilOp ^ d)

theorem ezawaDiffOp_def (N d : ℕ) :
    ezawaDiffOp N d = spinMatrixOp (spinMinus N) (annihilOp ^ d) := (rfl)

@[simp]
theorem ezawaDiffOp_apply (N d : ℕ) (ψ : Fin (N + 1) → 𝓢(ℝ, ℂ)) (i : Fin (N + 1)) :
    ezawaDiffOp N d ψ i = ∑ j : Fin (N + 1), spinMinus N i j • (annihilOp ^ d) (ψ j) := by
  rw [ezawaDiffOp_def, spinMatrixOp_apply]

/-- The formal adjoint building-block operator `D† = (a†)^d ⊗ S_+` on
`Fin (N + 1) → 𝓢(ℝ, ℂ)`. -/
def ezawaDiffAdjOp (N d : ℕ) : (Fin (N + 1) → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin (N + 1) → 𝓢(ℝ, ℂ)) :=
  spinMatrixOp (spinPlus N) (createOp ^ d)

theorem ezawaDiffAdjOp_def (N d : ℕ) :
    ezawaDiffAdjOp N d = spinMatrixOp (spinPlus N) (createOp ^ d) := (rfl)

@[simp]
theorem ezawaDiffAdjOp_apply (N d : ℕ) (ψ : Fin (N + 1) → 𝓢(ℝ, ℂ)) (i : Fin (N + 1)) :
    ezawaDiffAdjOp N d ψ i = ∑ j : Fin (N + 1), spinPlus N i j • (createOp ^ d) (ψ j) := by
  rw [ezawaDiffAdjOp_def, spinMatrixOp_apply]

/-- The generalized Ezawa `h · Ŝ` operator Hamiltonian `H_op = (a†)^d S_+ + a^d S_- + λ S_z`. -/
def ezawaOp (N d : ℕ) (lam : ℝ) :
    (Fin (N + 1) → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin (N + 1) → 𝓢(ℝ, ℂ)) :=
  ezawaDiffAdjOp N d + ezawaDiffOp N d +
    (lam : ℂ) • spinMatrixOp (spinZ N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ))

theorem ezawaOp_def (N d : ℕ) (lam : ℝ) :
    ezawaOp N d lam =
      ezawaDiffAdjOp N d + ezawaDiffOp N d +
        (lam : ℂ) • spinMatrixOp (spinZ N) (ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) := (rfl)

@[simp]
theorem ezawaOp_apply (N d : ℕ) (lam : ℝ) (ψ : Fin (N + 1) → 𝓢(ℝ, ℂ)) (i : Fin (N + 1)) :
    ezawaOp N d lam ψ i =
      ezawaDiffAdjOp N d ψ i + ezawaDiffOp N d ψ i + (lam * spinProj N i : ℂ) • ψ i := by
  rw [ezawaOp_def]
  simp only [add_apply, smul_apply, Pi.add_apply, Pi.smul_apply, spinMatrixOp_apply, spinZ_apply,
    ContinuousLinearMap.id_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, smul_smul]

/-- The equatorial shallow water Hamiltonian `H_SW` in the `β`-plane approximation
`f(y) = (2Ω / R) y` with gravity-wave speed `c` and zonal wave number `k_x`. -/
def shallowWaterOp (c Ω R kx : ℝ) :
    (Fin 3 → 𝓢(ℝ, ℂ)) →L[ℂ] (Fin 3 → 𝓢(ℝ, ℂ)) :=
  spinMatrixOp !![0, 0, 1; 0, 0, 0; 1, 0, 0] ((c * kx : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
    spinMatrixOp !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
      ((2 * Ω / R : ℂ) • Analysis.Microlocal.posOp) +
    spinMatrixOp !![0, 0, 0; 0, 0, 1; 0, 1, 0] (-(c : ℂ) • Analysis.Microlocal.momOp)

theorem shallowWaterOp_def (c Ω R kx : ℝ) :
    shallowWaterOp c Ω R kx =
      spinMatrixOp !![0, 0, 1; 0, 0, 0; 1, 0, 0]
          ((c * kx : ℂ) • ContinuousLinearMap.id ℂ 𝓢(ℝ, ℂ)) +
        spinMatrixOp !![0, -Complex.I, 0; Complex.I, 0, 0; 0, 0, 0]
          ((2 * Ω / R : ℂ) • Analysis.Microlocal.posOp) +
        spinMatrixOp !![0, 0, 0; 0, 0, 1; 0, 1, 0] (-(c : ℂ) • Analysis.Microlocal.momOp) :=
  (rfl)

@[simp]
theorem shallowWaterOp_apply_zero (c Ω R kx : ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (y : ℝ) :
    shallowWaterOp c Ω R kx ψ 0 y =
      -Complex.I * (2 * Ω / R : ℂ) * ((y : ℂ) * ψ 1 y) + (c * kx : ℂ) * ψ 2 y := by
  rw [shallowWaterOp_def]
  simp only [Nat.reduceAdd, neg_smul, Complex.coe_smul, Fin.isValue, add_apply, Pi.add_apply,
    spinMatrixOp_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_zero, smul_apply, ContinuousLinearMap.id_apply, Fin.sum_univ_three, zero_smul,
    Matrix.cons_val_one, add_zero, Matrix.cons_val, one_smul, zero_add, neg_apply, smul_neg,
    Finset.sum_neg_distrib, neg_zero, smul_eq_mul, Analysis.Microlocal.posOp_apply, neg_mul]
  ring

@[simp]
theorem shallowWaterOp_apply_one (c Ω R kx : ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (y : ℝ) :
    shallowWaterOp c Ω R kx ψ 1 y =
      Complex.I * (2 * Ω / R : ℂ) * ((y : ℂ) * ψ 0 y) + Complex.I * (c : ℂ) * deriv (ψ 2) y := by
  rw [shallowWaterOp_def]
  simp only [Nat.reduceAdd, neg_smul, Complex.coe_smul, Fin.isValue, add_apply, Pi.add_apply,
    spinMatrixOp_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val_one, Matrix.cons_val_zero, smul_apply, ContinuousLinearMap.id_apply,
    Fin.sum_univ_three, zero_smul, add_zero, Matrix.cons_val, zero_add, neg_apply, smul_neg,
    Finset.sum_neg_distrib, one_smul, Analysis.Microlocal.posOp_apply, smul_eq_mul,
    Analysis.Microlocal.momOp_apply, neg_mul, real_smul, neg_neg]
  ring

@[simp]
theorem shallowWaterOp_apply_two (c Ω R kx : ℝ) (ψ : Fin 3 → 𝓢(ℝ, ℂ)) (y : ℝ) :
    shallowWaterOp c Ω R kx ψ 2 y =
      (c * kx : ℂ) * ψ 0 y + Complex.I * (c : ℂ) * deriv (ψ 1) y := by
  rw [shallowWaterOp_def]
  simp only [Nat.reduceAdd, neg_smul, Complex.coe_smul, Fin.isValue, add_apply, Pi.add_apply,
    spinMatrixOp_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
    Matrix.cons_val, Matrix.cons_val_one, smul_apply, ContinuousLinearMap.id_apply,
    Fin.sum_univ_three, Matrix.cons_val_zero, one_smul, zero_smul, add_zero, neg_apply, smul_neg,
    Finset.sum_neg_distrib, zero_add, smul_eq_mul, Analysis.Microlocal.momOp_apply, neg_mul,
    real_smul, neg_neg, add_right_inj]
  ring

/-- The unitary basis-change matrix `U` diagonalizing the spin-1 shallow-water `S_3` matrix into
`S_z`. -/
def shallowWaterU : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 0, 1; 0, (Real.sqrt 2 : ℂ), 0; -1, 0, 1]

theorem shallowWaterU_def :
    shallowWaterU =
      ((Real.sqrt 2 : ℂ)⁻¹) • !![1, 0, 1; 0, (Real.sqrt 2 : ℂ), 0; -1, 0, 1] := (rfl)

@[simp]
theorem shallowWaterU_apply (i j : Fin 3) :
    shallowWaterU i j =
      ((Real.sqrt 2 : ℂ)⁻¹) * !![1, 0, 1; 0, (Real.sqrt 2 : ℂ), 0; -1, 0, 1] i j := (rfl)

/-! ### Symbol Hamiltonian maps, spherical coordinates, and spin-`1/2` gauges -/

/-- The Ezawa Hamiltonian map `h_d(λ₁, λ₂, λ) = (2 Re(λ₁ - i λ₂)^d, -2 Im(λ₁ - i λ₂)^d, λ)`. -/
def ezawaMap (d : ℕ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![2 * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ d).re,
    -2 * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ d).im, x 2]

theorem ezawaMap_def (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x =
      ![2 * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ d).re,
        -2 * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ d).im, x 2] := (rfl)

@[simp]
theorem ezawaMap_zero (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x 0 = 2 * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ d).re := (rfl)

@[simp]
theorem ezawaMap_one (d : ℕ) (x : Fin 3 → ℝ) :
    ezawaMap d x 1 = -2 * (((x 0 : ℂ) - Complex.I * (x 1 : ℂ)) ^ d).im := (rfl)

@[simp]
theorem ezawaMap_two (d : ℕ) (x : Fin 3 → ℝ) : ezawaMap d x 2 = x 2 := (rfl)

/-- The unit sphere parameterization `n(θ, φ) = (sin θ cos φ, sin θ sin φ, cos θ)`. -/
def unitSphereVec (θ φ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ]

theorem unitSphereVec_def (θ φ : ℝ) :
    unitSphereVec θ φ =
      ![Real.sin θ * Real.cos φ, Real.sin θ * Real.sin φ, Real.cos θ] := (rfl)

@[simp]
theorem unitSphereVec_zero (θ φ : ℝ) : unitSphereVec θ φ 0 = Real.sin θ * Real.cos φ := (rfl)

@[simp]
theorem unitSphereVec_one (θ φ : ℝ) : unitSphereVec θ φ 1 = Real.sin θ * Real.sin φ := (rfl)

@[simp]
theorem unitSphereVec_two (θ φ : ℝ) : unitSphereVec θ φ 2 = Real.cos θ := (rfl)

/-- The spin-`1/2` upper eigenstate in the south gauge (`χ = 0`, regular for `θ ≠ 0`). -/
def spinHalfSouthSpinor (θ φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (θ / 2) : ℂ) * Complex.exp (-Complex.I * φ), (Real.sin (θ / 2) : ℂ)]

theorem spinHalfSouthSpinor_def (θ φ : ℝ) :
    spinHalfSouthSpinor θ φ =
      ![(Real.cos (θ / 2) : ℂ) * Complex.exp (-Complex.I * φ), (Real.sin (θ / 2) : ℂ)] := (rfl)

@[simp]
theorem spinHalfSouthSpinor_zero (θ φ : ℝ) :
    spinHalfSouthSpinor θ φ 0 = (Real.cos (θ / 2) : ℂ) * Complex.exp (-Complex.I * φ) := (rfl)

@[simp]
theorem spinHalfSouthSpinor_one (θ φ : ℝ) :
    spinHalfSouthSpinor θ φ 1 = (Real.sin (θ / 2) : ℂ) := (rfl)

/-- The spin-`1/2` upper eigenstate in the north gauge (`χ = φ`, regular for `θ ≠ π`). -/
def spinHalfNorthSpinor (θ φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * φ)]

theorem spinHalfNorthSpinor_def (θ φ : ℝ) :
    spinHalfNorthSpinor θ φ =
      ![(Real.cos (θ / 2) : ℂ), (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * φ)] := (rfl)

@[simp]
theorem spinHalfNorthSpinor_zero (θ φ : ℝ) :
    spinHalfNorthSpinor θ φ 0 = (Real.cos (θ / 2) : ℂ) := (rfl)

@[simp]
theorem spinHalfNorthSpinor_one (θ φ : ℝ) :
    spinHalfNorthSpinor θ φ 1 = (Real.sin (θ / 2) : ℂ) * Complex.exp (Complex.I * φ) := (rfl)

/-- The spin-`1/2` lower eigenstate in the south gauge (`χ = 0`). -/
def spinHalfMinusSouthSpinor (θ φ : ℝ) : Fin 2 → ℂ :=
  ![(Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * φ), -(Real.cos (θ / 2) : ℂ)]

theorem spinHalfMinusSouthSpinor_def (θ φ : ℝ) :
    spinHalfMinusSouthSpinor θ φ =
      ![(Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * φ), -(Real.cos (θ / 2) : ℂ)] := (rfl)

@[simp]
theorem spinHalfMinusSouthSpinor_zero (θ φ : ℝ) :
    spinHalfMinusSouthSpinor θ φ 0 = (Real.sin (θ / 2) : ℂ) * Complex.exp (-Complex.I * φ) := (rfl)

@[simp]
theorem spinHalfMinusSouthSpinor_one (θ φ : ℝ) :
    spinHalfMinusSouthSpinor θ φ 1 = -(Real.cos (θ / 2) : ℂ) := (rfl)

/-- The rank-1 orthogonal projector `|ψ⟩⟨ψ|` of a spinor `ψ : Fin m → ℂ`. -/
def stateProjector {m : ℕ} (ψ : Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦ ψ i * star (ψ j)

theorem stateProjector_def {m : ℕ} (ψ : Fin m → ℂ) :
    stateProjector ψ = Matrix.of fun i j ↦ ψ i * star (ψ j) := (rfl)

@[simp]
theorem stateProjector_apply {m : ℕ} (ψ : Fin m → ℂ) (i j : Fin m) :
    stateProjector ψ i j = ψ i * star (ψ j) := (rfl)

/-- The Berry connection 1-form component `A_j(x) = Re(i ⟨ψ(x), ∂_j ψ(x)⟩)` for a smooth
parameterized family `ψ : P → Fin m → ℂ` on a normed parameter space `P = (ι → ℝ)`. -/
def berryConnCoeff {ι : Type*} [DecidableEq ι] {m : ℕ}
    (ψ : (ι → ℝ) → Fin m → ℂ) (j : ι) (x : ι → ℝ) : ℝ :=
  (Complex.I * dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single j 1))).re

theorem berryConnCoeff_def {ι : Type*} [DecidableEq ι] {m : ℕ}
    (ψ : (ι → ℝ) → Fin m → ℂ) (j : ι) (x : ι → ℝ) :
    berryConnCoeff ψ j x =
      (Complex.I * dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single j 1))).re := (rfl)

@[simp]
theorem berryConnCoeff_apply {ι : Type*} [DecidableEq ι] {m : ℕ}
    (ψ : (ι → ℝ) → Fin m → ℂ) (j : ι) (x : ι → ℝ) :
    berryConnCoeff ψ j x =
      (Complex.I * dotProduct (star (ψ x)) (fderiv ℝ ψ x (Pi.single j 1))).re := (rfl)

/-- The Berry curvature 2-form tensor component `F_{jk}(x) = ∂_j A_k(x) - ∂_k A_j(x)`. -/
def berryCurvCoeff {ι : Type*} [DecidableEq ι] {m : ℕ}
    (ψ : (ι → ℝ) → Fin m → ℂ) (j k : ι) (x : ι → ℝ) : ℝ :=
  fderiv ℝ (berryConnCoeff ψ k) x (Pi.single j 1) -
    fderiv ℝ (berryConnCoeff ψ j) x (Pi.single k 1)

theorem berryCurvCoeff_def {ι : Type*} [DecidableEq ι] {m : ℕ}
    (ψ : (ι → ℝ) → Fin m → ℂ) (j k : ι) (x : ι → ℝ) :
    berryCurvCoeff ψ j k x =
      fderiv ℝ (berryConnCoeff ψ k) x (Pi.single j 1) -
        fderiv ℝ (berryConnCoeff ψ j) x (Pi.single k 1) := (rfl)

@[simp]
theorem berryCurvCoeff_apply {ι : Type*} [DecidableEq ι] {m : ℕ}
    (ψ : (ι → ℝ) → Fin m → ℂ) (j k : ι) (x : ι → ℝ) :
    berryCurvCoeff ψ j k x =
      fderiv ℝ (berryConnCoeff ψ k) x (Pi.single j 1) -
        fderiv ℝ (berryConnCoeff ψ j) x (Pi.single k 1) := (rfl)

end Papers.arxiv_2110_13024

end
