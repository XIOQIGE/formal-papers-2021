module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.TwoGridConvergence

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# V-Cycle Operators, Kato–Szyld Bound, and Smoother Energy Norm

Foundational definitions and analytic building blocks for Section 2.2 (V-cycle subsection of
`\label{sect:two_grid}`, lines 213–246) of Bolten, Donatelli, Ferrari, and Furci
(`arXiv:2101.06434v2`), under standard Lean axioms.

## Main declarations

* `vCycleCoarseMatrix`, `mgmIterMatrix`, `mgmStep`, `mgmStep_sub_inv_mulVec`: recursive Galerkin
  hierarchy, V-cycle global iteration matrix $\mathrm{MGM}_\ell$, concrete recursive V-cycle
  solver step, and exact linear error-propagation recurrence.
* `l2_opNorm_one_sub_le_of_idempotent`, `l2_opNorm_one_sub_eq_of_idempotent`: Kato–Szyld oblique
  idempotent norm identity $\|I - Q\|_2 \le \|Q\|_2$ (with equality when $Q \neq 0, I$).
* `posDef_smootherEnergyMatrix`, `hermitianOpNorm_smootherEnergy_eq`,
  `napov_notay_block_loewner_step`: positive definiteness of $B_\ell = A_\ell (I -
  V_\ell^{2\nu})^{-1}$, its operator-norm congruence, and the core Schur-complement Loewner bound.

## Source correspondence

`file.tex` (`arXiv:2101.06434v2`), Section 2.2 (lines 213–246):
* Lines 216–228: `vCycleCoarseMatrix`, `mgmIterMatrix`, `mgmIterMatrix_base`,
  `mgmIterMatrix_one_zero`, `mgmIterMatrix_step`, `mgmStep`, `mgmStep_sub_inv_mulVec`.
* Lines 231–246 (`\label{eq:bound_notay_pi}`): `l2_opNorm_one_sub_le_of_idempotent`,
  `l2_opNorm_one_sub_eq_of_idempotent`, `posDef_smootherEnergyMatrix`,
  `hermitianOpNorm_smootherEnergy_eq`, `napov_notay_block_loewner_step`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2101_06434

open Matrix

/-! ### 1. Recursive V-Cycle Hierarchy, Iteration Matrix, and Solver Step -/

section VCycleDefinitions
variable {𝕜 : Type*} [CommRing 𝕜] [StarRing 𝕜]

/-- Recursive Galerkin coarse-grid matrix hierarchy starting from `A₀` and prolongations `P`. -/
@[expose] noncomputable def vCycleCoarseMatrix {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    (A₀ : Matrix (n 0) (n 0) 𝕜) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜
  | 0 => A₀
  | ℓ + 1 => amgCoarseMatrix (P ℓ)ᴴ (vCycleCoarseMatrix A₀ P ℓ) (P ℓ)
/-- At level `0`, `vCycleCoarseMatrix A₀ P 0 = A₀`. -/
@[simp] theorem vCycleCoarseMatrix_zero {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    (A₀ : Matrix (n 0) (n 0) 𝕜) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    vCycleCoarseMatrix A₀ P 0 = A₀ := rfl
/-- At level `ℓ + 1`, `vCycleCoarseMatrix` applies the Galerkin coarse-grid product. -/
@[simp] theorem vCycleCoarseMatrix_succ {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    (A₀ : Matrix (n 0) (n 0) 𝕜) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (ℓ : ℕ) :
    vCycleCoarseMatrix A₀ P (ℓ + 1) =
      amgCoarseMatrix (P ℓ)ᴴ (vCycleCoarseMatrix A₀ P ℓ) (P ℓ) := rfl

/-- Auxiliary bottom-up recursion for the global V-cycle iteration matrix with `rem` coarse levels
remaining above level `ℓ`. -/
@[expose] noncomputable def mgmIterMatrixAux {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    ∀ _rem ℓ : ℕ, Matrix (n ℓ) (n ℓ) 𝕜
  | 0, _ => 0
  | rem + 1, ℓ =>
      V ℓ ^ ν *
        (1 - P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
          (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) * V ℓ ^ ν

/-- Base case `mgmIterMatrixAux A V ν P 0 ℓ = 0`. -/
@[simp] theorem mgmIterMatrixAux_zero {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (ℓ : ℕ) :
    mgmIterMatrixAux A V ν P 0 ℓ = 0 := rfl

/-- Step equation for `mgmIterMatrixAux`. -/
@[simp] theorem mgmIterMatrixAux_succ {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜)
    (rem ℓ : ℕ) :
    mgmIterMatrixAux A V ν P (rem + 1) ℓ =
      V ℓ ^ ν *
        (1 - P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
          (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) * V ℓ ^ ν := rfl

/-- Global iteration matrix $\mathrm{MGM}_\ell$ of the $L$-level V-cycle method (coarsest level
`L` has exact solve, so $\mathrm{MGM}_\ell = 0$ for $\ell \ge L$). -/
@[expose] noncomputable def mgmIterMatrix {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (ℓ : ℕ) :
    Matrix (n ℓ) (n ℓ) 𝕜 :=
  mgmIterMatrixAux A V ν P (L - ℓ) ℓ

/-- Definitional expansion of `mgmIterMatrix`. -/
theorem mgmIterMatrix_def {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (ℓ : ℕ) :
    mgmIterMatrix L A V ν P ℓ = mgmIterMatrixAux A V ν P (L - ℓ) ℓ := rfl

/-- For `L ≤ ℓ`, `mgmIterMatrix` vanishes (exact solve at or beyond the coarsest level). -/
@[simp] theorem mgmIterMatrix_of_le {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    {L ℓ : ℕ} (h : L ≤ ℓ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    mgmIterMatrix L A V ν P ℓ = 0 := by
  rw [mgmIterMatrix_def, Nat.sub_eq_zero_of_le h]; rfl

/-- At the coarsest level `L`, `mgmIterMatrix L A V ν P L = 0`. -/
theorem mgmIterMatrix_base {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    mgmIterMatrix L A V ν P L = 0 := mgmIterMatrix_of_le le_rfl A V ν P

/-- Recursive step identity for `mgmIterMatrix` when `ℓ < L`. -/
theorem mgmIterMatrix_step {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    {L ℓ : ℕ} (h : ℓ < L) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (ν : ℕ) (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    mgmIterMatrix L A V ν P ℓ =
      V ℓ ^ ν * (1 - P ℓ * (1 - mgmIterMatrix L A V ν P (ℓ + 1)) *
        (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) * V ℓ ^ ν := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt h).ne'
  rw [mgmIterMatrix_def, hk, mgmIterMatrixAux, mgmIterMatrix_def, show L - (ℓ + 1) = k by omega]

/-- At `L = 1`, the finest-level V-cycle iteration matrix coincides with the two-grid matrix. -/
theorem mgmIterMatrix_one_zero {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    mgmIterMatrix 1 A V ν P 0 = tgmIterMatrix (A 0) (V 0) ν (V 0) ν (P 0) := by
  rw [mgmIterMatrix_step zero_lt_one, mgmIterMatrix_of_le (show 1 ≤ 0 + 1 by decide),
    sub_zero, Matrix.mul_one, tgmIterMatrix_def, amgErrorPropagation_def, amgCoarseCorrection_def,
    Matrix.mul_assoc]

/-- Auxiliary bottom-up recursion for the concrete V-cycle solver step with `rem` levels
remaining. -/
@[expose] noncomputable def mgmStepAux {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)]
    [∀ ℓ, DecidableEq (n ℓ)] (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (S : ∀ ℓ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) :
    ∀ _rem ℓ : ℕ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)
  | 0, ℓ, b, _ => (A ℓ)⁻¹ *ᵥ b
  | rem + 1, ℓ, b, x =>
      let x_tilde := (S ℓ b)^[ν] x
      let r_coarse := (P ℓ)ᴴ *ᵥ (b - A ℓ *ᵥ x_tilde)
      (S ℓ b)^[ν] (x_tilde + P ℓ *ᵥ mgmStepAux A S ν P rem (ℓ + 1) r_coarse 0)

/-- Concrete recursive V-cycle solver step for `A ℓ *ᵥ x = b` with coarsest level `L`,
pre/post-smoother `S ℓ b`, smoothing steps `ν`, and prolongations `P`. -/
@[expose] noncomputable def mgmStep {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (S : ∀ ℓ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (ℓ : ℕ) (b x : n ℓ → 𝕜) : n ℓ → 𝕜 :=
  mgmStepAux A S ν P (L - ℓ) ℓ b x

/-- Definitional expansion of `mgmStep`. -/
theorem mgmStep_def {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (S : ∀ ℓ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (ℓ : ℕ) (b x : n ℓ → 𝕜) :
    mgmStep L A S ν P ℓ b x = mgmStepAux A S ν P (L - ℓ) ℓ b x := rfl

/-- At the coarsest level `L`, `mgmStep` performs the exact direct solve `(A L)⁻¹ *ᵥ b`. -/
@[simp] theorem mgmStep_base {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (S : ∀ ℓ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (b x : n L → 𝕜) :
    mgmStep L A S ν P L b x = (A L)⁻¹ *ᵥ b := by rw [mgmStep_def, Nat.sub_self]; rfl

/-- Recursive step identity for `mgmStep` when `ℓ < L`. -/
theorem mgmStep_step {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    {L ℓ : ℕ} (h : ℓ < L) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (S : ∀ ℓ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜) (b x : n ℓ → 𝕜) :
    mgmStep L A S ν P ℓ b x =
      let x_tilde := (S ℓ b)^[ν] x
      let r_coarse := (P ℓ)ᴴ *ᵥ (b - A ℓ *ᵥ x_tilde)
      (S ℓ b)^[ν] (x_tilde + P ℓ *ᵥ mgmStep L A S ν P (ℓ + 1) r_coarse 0) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt h).ne'
  simp only [mgmStep_def, hk, mgmStepAux, show L - (ℓ + 1) = k by omega]

private lemma iterate_smoother_sub {I R : Type*} [Fintype I] [DecidableEq I] [CommRing R]
    {T : (I → R) → (I → R)} {V : Matrix I I R} {x_star : I → R}
    (hT : ∀ z, T z - x_star = V *ᵥ (z - x_star)) (ν : ℕ) (z : I → R) :
    T^[ν] z - x_star = (V ^ ν) *ᵥ (z - x_star) := by
  induction ν with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', hT, ih, mulVec_mulVec, ← pow_succ']

/-- **Exact recursive V-cycle error propagation**: if `A` satisfies the Galerkin relation
`A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ)` and each level's matrix `A ℓ` is invertible with
stationary smoother error matrix `V ℓ`, then `mgmStepAux` propagates `x - (A ℓ)⁻¹ *ᵥ b` by
`mgmIterMatrixAux A V ν P rem ℓ`. -/
theorem mgmStep_sub_inv_mulVec {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (S : ∀ ℓ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜)
    (hGal : ∀ ℓ < L, A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))
    (hUnit : ∀ ℓ ≤ L, IsUnit (A ℓ))
    (hS : ∀ ℓ < L, ∀ b z : n ℓ → 𝕜,
      S ℓ b z - (A ℓ)⁻¹ *ᵥ b = V ℓ *ᵥ (z - (A ℓ)⁻¹ *ᵥ b)) :
    ∀ rem ℓ : ℕ, rem + ℓ ≤ L → ∀ b x : n ℓ → 𝕜,
      mgmStepAux A S ν P rem ℓ b x - (A ℓ)⁻¹ *ᵥ b =
        mgmIterMatrixAux A V ν P rem ℓ *ᵥ (x - (A ℓ)⁻¹ *ᵥ b)
  | 0, ℓ, _, b, _ => by simp [mgmStepAux, mgmIterMatrixAux]
  | rem + 1, ℓ, hle, b, x => by
      have hℓL : ℓ < L := by omega
      have hA_det : IsUnit (A ℓ).det := (A ℓ).isUnit_iff_isUnit_det.mp (hUnit ℓ (by omega))
      set x_star := (A ℓ)⁻¹ *ᵥ b; set x_tilde := (S ℓ b)^[ν] x
      set r_c := (P ℓ)ᴴ *ᵥ (b - A ℓ *ᵥ x_tilde)
      have hAx_star : A ℓ *ᵥ x_star = b := by
        rw [mulVec_mulVec, mul_nonsing_inv (A ℓ) hA_det, one_mulVec]
      have hr : b - A ℓ *ᵥ x_tilde = -(A ℓ *ᵥ (x_tilde - x_star)) := by
        rw [mulVec_sub, hAx_star, neg_sub]
      have ih := mgmStep_sub_inv_mulVec L A V S ν P hGal hUnit hS rem (ℓ + 1) (by omega) r_c 0
      have hy_c : mgmStepAux A S ν P rem (ℓ + 1) r_c 0 =
          (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *ᵥ ((A (ℓ + 1))⁻¹ *ᵥ r_c) := by
        have hsub : mgmStepAux A S ν P rem (ℓ + 1) r_c 0 - (A (ℓ + 1))⁻¹ *ᵥ r_c =
            -(mgmIterMatrixAux A V ν P rem (ℓ + 1) *ᵥ ((A (ℓ + 1))⁻¹ *ᵥ r_c)) := by
          simpa only [zero_sub, mulVec_neg] using ih
        rw [sub_mulVec, one_mulVec, eq_add_of_sub_eq hsub]; abel
      have hcorr : (x_tilde + P ℓ *ᵥ mgmStepAux A S ν P rem (ℓ + 1) r_c 0) - x_star =
          (1 - P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
            (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) *ᵥ (x_tilde - x_star) := by
        have h1 : (A (ℓ + 1))⁻¹ *ᵥ r_c =
            -((A (ℓ + 1))⁻¹ *ᵥ ((P ℓ)ᴴ *ᵥ (A ℓ *ᵥ (x_tilde - x_star)))) := by
          simp only [r_c, hr, mulVec_neg]
        have hprod : P ℓ *ᵥ mgmStepAux A S ν P rem (ℓ + 1) r_c 0 =
            -((P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
              (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) *ᵥ
              (x_tilde - x_star)) := by
          rw [hy_c, h1, mulVec_neg, mulVec_neg, ← hGal ℓ hℓL]
          congr 1; simp only [mulVec_mulVec, Matrix.mul_assoc]
        rw [hprod, sub_mulVec, one_mulVec]; abel
      have hpre : x_tilde - x_star = (V ℓ ^ ν) *ᵥ (x - x_star) :=
        iterate_smoother_sub (hS ℓ hℓL b) ν x
      change (S ℓ b)^[ν] (x_tilde + P ℓ *ᵥ mgmStepAux A S ν P rem (ℓ + 1) r_c 0) - x_star =
        (V ℓ ^ ν * (1 - P ℓ * (1 - mgmIterMatrixAux A V ν P rem (ℓ + 1)) *
          (amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))⁻¹ * (P ℓ)ᴴ * A ℓ) * V ℓ ^ ν) *ᵥ (x - x_star)
      rw [iterate_smoother_sub (hS ℓ hℓL b) ν, hcorr, hpre]
      simp only [mulVec_mulVec, Matrix.mul_assoc]

/-- Exact error propagation theorem for `mgmStep` at any level `ℓ ≤ L`. -/
theorem mgmStep_sub_inv_mulVec_eq {n : ℕ → Type*} [∀ ℓ, Fintype (n ℓ)] [∀ ℓ, DecidableEq (n ℓ)]
    (L : ℕ) (A : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜) (V : ∀ ℓ, Matrix (n ℓ) (n ℓ) 𝕜)
    (S : ∀ ℓ, (n ℓ → 𝕜) → (n ℓ → 𝕜) → (n ℓ → 𝕜)) (ν : ℕ)
    (P : ∀ ℓ, Matrix (n ℓ) (n (ℓ + 1)) 𝕜)
    (hGal : ∀ ℓ < L, A (ℓ + 1) = amgCoarseMatrix (P ℓ)ᴴ (A ℓ) (P ℓ))
    (hUnit : ∀ ℓ ≤ L, IsUnit (A ℓ))
    (hS : ∀ ℓ < L, ∀ b z : n ℓ → 𝕜,
      S ℓ b z - (A ℓ)⁻¹ *ᵥ b = V ℓ *ᵥ (z - (A ℓ)⁻¹ *ᵥ b))
    {ℓ : ℕ} (hℓ : ℓ ≤ L) (b x : n ℓ → 𝕜) :
    mgmStep L A S ν P ℓ b x - (A ℓ)⁻¹ *ᵥ b =
      mgmIterMatrix L A V ν P ℓ *ᵥ (x - (A ℓ)⁻¹ *ᵥ b) :=
  mgmStep_sub_inv_mulVec L A V S ν P hGal hUnit hS (L - ℓ) ℓ (by omega) b x

end VCycleDefinitions

/-! ### 2. Kato–Szyld Oblique Idempotent Norm Identity -/

section KatoSzyld
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- Every nonzero idempotent matrix `Q` (`Q * Q = Q`, `Q ≠ 0`) has `1 ≤ ‖Q‖`. -/
theorem one_le_l2_opNorm_of_idempotent {Q : Matrix I I 𝕜} (hQ : Q * Q = Q) (hQ0 : Q ≠ 0) :
    1 ≤ ‖Q‖ := by
  have hQ_pos : 0 < ‖Q‖ := norm_pos_iff.mpr hQ0
  have hle : ‖Q‖ ≤ ‖Q‖ * ‖Q‖ := by calc ‖Q‖ = ‖Q * Q‖ := by rw [hQ]
    _ ≤ ‖Q‖ * ‖Q‖ := l2_opNorm_mul Q Q
  nlinarith [mul_le_mul_of_nonneg_right (by linarith : (0 : ℝ) ≤ ‖Q‖) hQ_pos.le]

/-- **Kato–Szyld theorem (1960 / 2006)**: for any nonzero idempotent matrix `Q` ($Q^2 = Q$,
$Q \neq 0$), $\|I - Q\|_2 \le \|Q\|_2$. -/
theorem l2_opNorm_one_sub_le_of_idempotent {Q : Matrix I I 𝕜} (hQ : Q * Q = Q) (hQ0 : Q ≠ 0) :
    ‖1 - Q‖ ≤ ‖Q‖ := by
  have h1le : 1 ≤ ‖Q‖ := one_le_l2_opNorm_of_idempotent hQ hQ0
  rw [cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg Q) fun x ↦ ?_
  let T : EuclideanSpace 𝕜 I →L[𝕜] EuclideanSpace 𝕜 I := toEuclideanCLM (n := I) (𝕜 := 𝕜) Q
  have hT_norm : ‖T‖ = ‖Q‖ := l2_opNorm_toEuclideanCLM Q
  have hT_idem : ∀ z : EuclideanSpace 𝕜 I, T (T z) = T z := fun z ↦
    WithLp.ofLp_injective 2 (by change Q *ᵥ (Q *ᵥ z.ofLp) = Q *ᵥ z.ofLp; rw [mulVec_mulVec, hQ])
  let u : EuclideanSpace 𝕜 I := T x
  let v : EuclideanSpace 𝕜 I := (toEuclideanCLM (n := I) (𝕜 := 𝕜) (1 - Q)) x
  change ‖v‖ ≤ ‖Q‖ * ‖x‖
  have hx_eq : x = u + v := WithLp.ofLp_injective 2 (by
    change x.ofLp = Q *ᵥ x.ofLp + (1 - Q) *ᵥ x.ofLp; rw [sub_mulVec, one_mulVec, add_sub_cancel])
  have hTv : T v = 0 := WithLp.ofLp_injective 2 (by
    change Q *ᵥ ((1 - Q) *ᵥ x.ofLp) = 0
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hQ, sub_self, zero_mulVec])
  by_cases hv : v = 0
  · rw [hv, norm_zero]; exact mul_nonneg (norm_nonneg Q) (norm_nonneg x)
  by_cases hu : u = 0
  · rw [hx_eq, hu, zero_add]; exact le_mul_of_one_le_left (norm_nonneg v) h1le
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  let e₁ : EuclideanSpace 𝕜 I := ((‖u‖⁻¹ : ℝ) : 𝕜) • u
  have he₁_norm : ‖e₁‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hu_pos),
      inv_mul_cancel₀ hu_pos.ne']
  have hTe₁ : T e₁ = e₁ := by dsimp only [e₁]; rw [map_smul, show T u = u from hT_idem x]
  let c : 𝕜 := ⟪e₁, v⟫_𝕜; let w : EuclideanSpace 𝕜 I := v - c • e₁
  have he₁w : ⟪e₁, w⟫_𝕜 = 0 := by
    dsimp only [w, c]
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he₁_norm]; simp
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hv_eq : v = c • e₁ := sub_eq_zero.mp hw0
    have h0 : (0 : EuclideanSpace 𝕜 I) = c • e₁ := by
      calc (0 : EuclideanSpace 𝕜 I) = T v := hTv.symm
        _ = T (c • e₁) := by rw [hv_eq]
        _ = c • e₁ := by rw [map_smul, hTe₁]
    rcases smul_eq_zero.mp h0.symm with hc0 | he0
    · rw [hc0, zero_smul] at hv_eq; exact hv hv_eq
    · rw [he0, norm_zero] at he₁_norm; norm_num at he₁_norm
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  let e₂ : EuclideanSpace 𝕜 I := ((‖w‖⁻¹ : ℝ) : 𝕜) • w
  have he₂_norm : ‖e₂‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.mpr hw_pos),
      inv_mul_cancel₀ hw_pos.ne']
  have he₁e₂ : ⟪e₁, e₂⟫_𝕜 = 0 := by dsimp only [e₂]; rw [inner_smul_right, he₁w, mul_zero]
  have hv_sq : ‖v‖ ^ 2 = ‖c‖ ^ 2 + ‖w‖ ^ 2 := by
    have hperp : ⟪c • e₁, w⟫_𝕜 = 0 := by rw [inner_smul_left, he₁w, mul_zero]
    rw [show v = c • e₁ + w by dsimp only [w]; abel, sq,
      norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp, ← sq, ← sq,
      norm_smul, he₁_norm, mul_one]
  have hw_le_x : ‖w‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hu_eq : u = ((‖u‖ : ℝ) : 𝕜) • e₁ := by
      dsimp only [e₁]; rw [smul_smul, ← RCLike.ofReal_mul, mul_inv_cancel₀ hu_pos.ne',
        RCLike.ofReal_one, one_smul]
    have hx_decomp : x = (((‖u‖ : ℝ) : 𝕜) + c) • e₁ + w := by
      calc x = u + v := hx_eq
        _ = ((‖u‖ : ℝ) : 𝕜) • e₁ + (c • e₁ + w) := by nth_rw 1 [hu_eq]; rw [add_sub_cancel]
        _ = (((‖u‖ : ℝ) : 𝕜) + c) • e₁ + w := by rw [← add_assoc, add_smul]
    have hperp : ⟪(((‖u‖ : ℝ) : 𝕜) + c) • e₁, w⟫_𝕜 = 0 := by
      rw [inner_smul_left, he₁w, mul_zero]
    rw [hx_decomp, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp,
      ← sq, ← sq]
    linarith [sq_nonneg ‖((((‖u‖ : ℝ) : 𝕜) + c) • e₁)‖]
  let b : 𝕜 := -c / ((‖w‖ : ℝ) : 𝕜)
  have hTe₂ : T e₂ = b • e₁ := by
    dsimp only [e₂, w, b]
    rw [map_smul, map_sub, hTv, zero_sub, map_smul, hTe₁, smul_neg, smul_smul, ← neg_smul,
      RCLike.ofReal_inv]; congr 1; ring
  let z : EuclideanSpace 𝕜 I := e₁ + star b • e₂
  have hz_sq : ‖z‖ ^ 2 = 1 + ‖b‖ ^ 2 := by
    have hperp : ⟪e₁, star b • e₂⟫_𝕜 = 0 := by rw [inner_smul_right, he₁e₂, mul_zero]
    dsimp only [z]
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ hperp,
      ← sq, ← sq, he₁_norm, one_pow, norm_smul, norm_star, he₂_norm, mul_one]
  have hTz : T z = ((1 + ‖b‖ ^ 2 : ℝ) : 𝕜) • e₁ := by
    dsimp only [z]; rw [map_add, hTe₁, map_smul, hTe₂, smul_smul]
    calc e₁ + (star b * b) • e₁ = (1 + star b * b) • e₁ := by
          nth_rw 1 [← one_smul 𝕜 e₁]; rw [← add_smul]
      _ = ((1 + ‖b‖ ^ 2 : ℝ) : 𝕜) • e₁ := by
          rw [RCLike.star_def, RCLike.conj_mul, RCLike.ofReal_add, RCLike.ofReal_one,
            RCLike.ofReal_pow]
  have hTz_sq : ‖T z‖ ^ 2 = (1 + ‖b‖ ^ 2) ^ 2 := by
    rw [hTz, norm_smul, he₁_norm, mul_one, RCLike.norm_ofReal,
      abs_of_pos (by positivity : 0 < 1 + ‖b‖ ^ 2)]
  have hb_sq : 1 + ‖b‖ ^ 2 = ‖v‖ ^ 2 / ‖w‖ ^ 2 := by
    dsimp only [b]; rw [norm_div, norm_neg, RCLike.norm_ofReal, abs_of_pos hw_pos, div_pow, hv_sq]
    field_simp [hw_pos.ne']; ring
  have hnorm_T : (1 + ‖b‖ ^ 2) ^ 2 ≤ ‖T‖ ^ 2 * (1 + ‖b‖ ^ 2) := by
    calc (1 + ‖b‖ ^ 2) ^ 2 = ‖T z‖ ^ 2 := hTz_sq.symm
      _ ≤ (‖T‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm z) 2
      _ = ‖T‖ ^ 2 * (1 + ‖b‖ ^ 2) := by rw [mul_pow, hz_sq]
  have h1b_le_T : 1 + ‖b‖ ^ 2 ≤ ‖T‖ ^ 2 :=
    le_of_mul_le_mul_right (by simpa only [sq] using hnorm_T) (by positivity)
  have hv_le_T : ‖v‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := by
    calc ‖v‖ ^ 2 = (‖v‖ ^ 2 / ‖w‖ ^ 2) * ‖w‖ ^ 2 := by field_simp [hw_pos.ne']
      _ = (1 + ‖b‖ ^ 2) * ‖w‖ ^ 2 := by rw [hb_sq]
      _ ≤ ‖T‖ ^ 2 * ‖x‖ ^ 2 := mul_le_mul h1b_le_T hw_le_x (sq_nonneg ‖w‖) (sq_nonneg ‖T‖)
  rw [hT_norm, ← mul_pow] at hv_le_T
  exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (norm_nonneg Q) (norm_nonneg x))).mp hv_le_T

/-- Equality $\|I - Q\|_2 = \|Q\|_2$ holds whenever $Q$ is idempotent with $Q \neq 0$ and
$Q \neq 1$. -/
theorem l2_opNorm_one_sub_eq_of_idempotent {Q : Matrix I I 𝕜} (hQ : Q * Q = Q) (hQ0 : Q ≠ 0)
    (hQ1 : Q ≠ 1) : ‖1 - Q‖ = ‖Q‖ := by
  have h1Q_idem : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ, sub_self, sub_zero]
  have h1Q_ne : 1 - Q ≠ 0 := fun h ↦ hQ1 (sub_eq_zero.mp h).symm
  refine le_antisymm (l2_opNorm_one_sub_le_of_idempotent hQ hQ0) ?_
  simpa only [sub_sub_cancel] using l2_opNorm_one_sub_le_of_idempotent h1Q_idem h1Q_ne

end KatoSzyld

/-! ### 3. Napov–Notay Smoother Energy Matrix and Congruence Helpers -/

section NapovNotayHelpers
variable {I 𝕜 : Type*} [Fintype I] [DecidableEq I] [RCLike 𝕜]

/-- For `A`-self-adjoint `V` (`A * V = Vᴴ * A`), every power `V ^ k` is `A`-self-adjoint. -/
theorem isHermitian_pow_of_mul_eq_conjTranspose_mul {A V : Matrix I I 𝕜}
    (hSA : A * V = Vᴴ * A) : ∀ k : ℕ, A * V ^ k = (V ^ k)ᴴ * A
  | 0 => by simp
  | k + 1 => by
      calc A * V ^ (k + 1) = (A * V ^ k) * V := by rw [pow_succ, Matrix.mul_assoc]
        _ = (V ^ k)ᴴ * (A * V) := by
            rw [isHermitian_pow_of_mul_eq_conjTranspose_mul hSA k, Matrix.mul_assoc]
        _ = (V ^ (k + 1))ᴴ * A := by
            rw [hSA, ← Matrix.mul_assoc, ← conjTranspose_mul, ← pow_succ']

/-- For positive-definite `A` and `A`-self-adjoint `X` (`A * X = Xᴴ * A`), the similarity
`CFC.sqrt A * X * (CFC.sqrt A)⁻¹` is Hermitian. -/
theorem isHermitian_sqrt_conj_of_posDef {A X : Matrix I I 𝕜} (hA : A.PosDef)
    (hSA : A * X = Xᴴ * A) : (CFC.sqrt A * X * (CFC.sqrt A)⁻¹).IsHermitian := by
  set S := CFC.sqrt A
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hA.isStrictlyPositive.isUnit_cfcSqrt
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hS_herm.eq]
  calc S⁻¹ * (Xᴴ * S) = S⁻¹ * (Xᴴ * (S * S) * S⁻¹) := by
          simp only [Matrix.mul_assoc, mul_nonsing_inv S hS_det, Matrix.mul_one]
    _ = S⁻¹ * (A * X) * S⁻¹ := by rw [hS_sq, hSA]; simp only [Matrix.mul_assoc]
    _ = (S⁻¹ * S) * S * X * S⁻¹ := by
          rw [← Matrix.mul_assoc S⁻¹ A X, ← hS_sq, Matrix.mul_assoc (S⁻¹ * S) S X]
          simp only [Matrix.mul_assoc]
    _ = S * X * S⁻¹ := by rw [nonsing_inv_mul S hS_det, Matrix.one_mul]

/-- Multiplicativity of similarity conjugation by `CFC.sqrt A` for positive-definite `A`. -/
theorem sqrt_conj_mul_eq {A X Y : Matrix I I 𝕜} (hA : A.PosDef) :
    (CFC.sqrt A * X * (CFC.sqrt A)⁻¹) * (CFC.sqrt A * Y * (CFC.sqrt A)⁻¹) =
      CFC.sqrt A * (X * Y) * (CFC.sqrt A)⁻¹ := by
  set S := CFC.sqrt A
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hA.isStrictlyPositive.isUnit_cfcSqrt
  calc (S * X * S⁻¹) * (S * Y * S⁻¹) = S * X * (S⁻¹ * S) * Y * S⁻¹ := by
          simp only [Matrix.mul_assoc]
    _ = S * (X * Y) * S⁻¹ := by
          rw [nonsing_inv_mul S hS_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]

/-- Power compatibility of similarity conjugation by `CFC.sqrt A`. -/
theorem sqrt_conj_pow {A X : Matrix I I 𝕜} (hA : A.PosDef) (k : ℕ) :
    (CFC.sqrt A * X * (CFC.sqrt A)⁻¹) ^ k = CFC.sqrt A * X ^ k * (CFC.sqrt A)⁻¹ := by
  set S := CFC.sqrt A
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hA.isStrictlyPositive.isUnit_cfcSqrt
  induction k with
  | zero => simp [mul_nonsing_inv S hS_det]
  | succ k ih => rw [pow_succ, ih, sqrt_conj_mul_eq hA, ← pow_succ]

/-- For Hermitian `W` with `‖W‖ < 1`, `1 - W ^ 2` is positive definite. -/
theorem posDef_one_sub_sq_of_isHermitian {W : Matrix I I 𝕜} (hW : W.IsHermitian)
    (hW_lt : ‖W‖ < 1) : (1 - W ^ 2).PosDef := by
  rw [show (1 - W ^ 2 : Matrix I I 𝕜) = (1 - (1 : ℝ) • (W ^ 2)) by simp,
    (hW.pow 2).posDef_one_sub_smul_iff]
  intro i
  have hle : |(hW.pow 2).eigenvalues i| ≤ ‖W ^ 2‖ := by
    rw [← Real.norm_eq_abs, (hW.pow 2).l2_opNorm_eq_norm_eigenvalues]
    exact norm_le_pi_norm (hW.pow 2).eigenvalues i
  have hsq_lt : ‖W ^ 2‖ < 1 := by
    calc ‖W ^ 2‖ = ‖W * W‖ := by rw [sq]
      _ ≤ ‖W‖ * ‖W‖ := l2_opNorm_mul W W
      _ < 1 * 1 := mul_lt_mul' hW_lt.le hW_lt (norm_nonneg W) zero_lt_one
      _ = 1 := one_mul 1
  linarith [le_abs_self ((hW.pow 2).eigenvalues i)]

/-- Inverse factorization `H⁻¹ = (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹` for positive-definite `H`. -/
theorem inv_eq_inv_sqrt_mul_inv_sqrt {H : Matrix I I 𝕜} (hH : H.PosDef) :
    H⁻¹ = (CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹ := by
  set S := CFC.sqrt H
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hH.isStrictlyPositive.isUnit_cfcSqrt
  refine Matrix.inv_eq_right_inv ?_
  calc H * (S⁻¹ * S⁻¹) = (S * S) * (S⁻¹ * S⁻¹) := by
          rw [CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg]
    _ = S * (S * S⁻¹) * S⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [mul_nonsing_inv S hS_det, Matrix.mul_one, mul_nonsing_inv S hS_det]

/-- **Positive definiteness of the Napov–Notay smoother energy matrix**
`B = A * (1 - V ^ (2 * ν))⁻¹` when `A` is positive definite, `A * V = Vᴴ * A`, and
`hermitianOpNorm A (V ^ ν) < 1`. -/
theorem posDef_smootherEnergyMatrix {A V : Matrix I I 𝕜} {ν : ℕ} (hA : A.PosDef)
    (hSA : A * V = Vᴴ * A) (hV_lt : hermitianOpNorm A (V ^ ν) < 1) :
    (A * (1 - V ^ (2 * ν))⁻¹).PosDef := by
  set S := CFC.sqrt A
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_unit : IsUnit S := hA.isStrictlyPositive.isUnit_cfcSqrt
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hS_unit
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hW_herm :=
    isHermitian_sqrt_conj_of_posDef hA (isHermitian_pow_of_mul_eq_conjTranspose_mul hSA ν)
  have hH_pd :=
    posDef_one_sub_sq_of_isHermitian hW_herm (by simpa only [hermitianOpNorm_def] using hV_lt)
  have hH_eq : 1 - (S * V ^ ν * S⁻¹) ^ 2 = S * (1 - V ^ (2 * ν)) * S⁻¹ := by
    rw [sqrt_conj_pow hA, ← pow_mul, mul_comm ν 2, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      mul_nonsing_inv S hS_det]
  have h1V_eq : 1 - V ^ (2 * ν) = S⁻¹ * (1 - (S * V ^ ν * S⁻¹) ^ 2) * S := by
    rw [hH_eq]; simp only [Matrix.mul_assoc, nonsing_inv_mul S hS_det, Matrix.one_mul,
      ← Matrix.mul_assoc S⁻¹ S, Matrix.mul_one]
  have hH_det := (1 - (S * V ^ ν * S⁻¹) ^ 2).isUnit_iff_isUnit_det.mp hH_pd.isUnit
  have hinv_eq : (1 - V ^ (2 * ν))⁻¹ = S⁻¹ * (1 - (S * V ^ ν * S⁻¹) ^ 2)⁻¹ * S := by
    refine Matrix.inv_eq_right_inv ?_; rw [h1V_eq]
    calc (S⁻¹ * (1 - (S * V ^ ν * S⁻¹) ^ 2) * S) * (S⁻¹ * (1 - (S * V ^ ν * S⁻¹) ^ 2)⁻¹ * S)
        = S⁻¹ * ((1 - (S * V ^ ν * S⁻¹) ^ 2) * (S * S⁻¹) *
            (1 - (S * V ^ ν * S⁻¹) ^ 2)⁻¹) * S := by simp only [Matrix.mul_assoc]
      _ = 1 := by
          rw [mul_nonsing_inv S hS_det, Matrix.mul_one, mul_nonsing_inv _ hH_det, Matrix.mul_one,
            nonsing_inv_mul S hS_det]
  have hB_eq : A * (1 - V ^ (2 * ν))⁻¹ = Sᴴ * (1 - (S * V ^ ν * S⁻¹) ^ 2)⁻¹ * S := by
    calc A * (1 - V ^ (2 * ν))⁻¹ = (S * S) * (S⁻¹ * (1 - (S * V ^ ν * S⁻¹) ^ 2)⁻¹ * S) := by
          rw [hS_sq, hinv_eq]
      _ = Sᴴ * (1 - (S * V ^ ν * S⁻¹) ^ 2)⁻¹ * S := by
          simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc S S⁻¹, mul_nonsing_inv S hS_det,
            Matrix.one_mul, hS_herm.eq]
  rw [hB_eq]; exact hH_pd.inv.conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hS_unit)

/-- Exact operator norm identity for the smoother energy norm `B = A * (1 - V ^ (2 * ν))⁻¹`
via congruence by `S = CFC.sqrt A` and `CFC.sqrt (1 - W ^ 2)`. -/
theorem hermitianOpNorm_smootherEnergy_eq {A V : Matrix I I 𝕜} {ν : ℕ} (hA : A.PosDef)
    (hSA : A * V = Vᴴ * A) (hV_lt : hermitianOpNorm A (V ^ ν) < 1) (M : Matrix I I 𝕜) :
    let S := CFC.sqrt A; let H := 1 - (S * V ^ ν * S⁻¹) ^ 2
    hermitianOpNorm (A * (1 - V ^ (2 * ν))⁻¹) M =
      ‖(CFC.sqrt H)⁻¹ * (S * M * S⁻¹) * CFC.sqrt H‖ := by
  intro S H
  have hS_herm : S.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_det : IsUnit S.det := S.isUnit_iff_isUnit_det.mp hA.isStrictlyPositive.isUnit_cfcSqrt
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hW_herm :=
    isHermitian_sqrt_conj_of_posDef hA (isHermitian_pow_of_mul_eq_conjTranspose_mul hSA ν)
  have hH_pd :=
    posDef_one_sub_sq_of_isHermitian hW_herm (by simpa only [hermitianOpNorm_def] using hV_lt)
  have hB_pd := posDef_smootherEnergyMatrix hA hSA hV_lt
  have hH_det := H.isUnit_iff_isUnit_det.mp hH_pd.isUnit
  have hSH_herm : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSH_det := (CFC.sqrt H).isUnit_iff_isUnit_det.mp hH_pd.isStrictlyPositive.isUnit_cfcSqrt
  have hH_inv := inv_eq_inv_sqrt_mul_inv_sqrt hH_pd
  have hB_eq : A * (1 - V ^ (2 * ν))⁻¹ = S * H⁻¹ * S := by
    have h1V_eq : 1 - V ^ (2 * ν) = S⁻¹ * H * S := by
      have hH_eq : H = S * (1 - V ^ (2 * ν)) * S⁻¹ := by
        dsimp only [H]; rw [sqrt_conj_pow hA, ← pow_mul, mul_comm ν 2, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_one, mul_nonsing_inv S hS_det]
      rw [hH_eq]; simp only [Matrix.mul_assoc, nonsing_inv_mul S hS_det, Matrix.one_mul,
        ← Matrix.mul_assoc S⁻¹ S, Matrix.mul_one]
    have hinv_eq : (1 - V ^ (2 * ν))⁻¹ = S⁻¹ * H⁻¹ * S := Matrix.inv_eq_right_inv <| by
      rw [h1V_eq]; calc (S⁻¹ * H * S) * (S⁻¹ * H⁻¹ * S)
          = S⁻¹ * (H * (S * S⁻¹) * H⁻¹) * S := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [mul_nonsing_inv S hS_det, Matrix.mul_one, mul_nonsing_inv H hH_det, Matrix.mul_one,
            nonsing_inv_mul S hS_det]
    calc A * (1 - V ^ (2 * ν))⁻¹ = (S * S) * (S⁻¹ * H⁻¹ * S) := by rw [hS_sq, hinv_eq]
      _ = S * ((S * S⁻¹) * H⁻¹ * S) := by simp only [Matrix.mul_assoc]
      _ = S * H⁻¹ * S := by rw [mul_nonsing_inv S hS_det, Matrix.one_mul, ← Matrix.mul_assoc]
  have hnormSq_B : ∀ x : I → 𝕜, hermitianNormSq (A * (1 - V ^ (2 * ν))⁻¹) x =
      ‖WithLp.toLp 2 ((CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ x))‖ ^ 2 := fun x ↦ by
    have hSH_inv_herm : ((CFC.sqrt H)⁻¹).IsHermitian := by
      rw [IsHermitian, conjTranspose_nonsing_inv, hSH_herm.eq]
    have hquad_eq : star x ⬝ᵥ ((A * (1 - V ^ (2 * ν))⁻¹) *ᵥ x) =
        star ((CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ x)) ⬝ᵥ ((CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ x)) := by
      rw [hB_eq, hH_inv, star_mulVec, star_mulVec, hS_herm.eq, hSH_inv_herm.eq]
      dsimp only [H, S]; simp only [dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
    rw [hermitianNormSq_def, hquad_eq, ← hermitianNormSq_one (I := I) (𝕜 := 𝕜),
      hermitianNormSq_def, one_mulVec]
  set Z := (CFC.sqrt H)⁻¹ * (S * M * S⁻¹) * CFC.sqrt H
  have hZ_conj : ∀ x : I → 𝕜,
      (CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ (M *ᵥ x)) = Z *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ x)) := fun x ↦ by
    have hmat : (CFC.sqrt H)⁻¹ * S * M = Z * ((CFC.sqrt H)⁻¹ * S) := by
      calc (CFC.sqrt H)⁻¹ * S * M = (CFC.sqrt H)⁻¹ * (S * M) * (S⁻¹ * S) := by
              rw [nonsing_inv_mul S hS_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (CFC.sqrt H)⁻¹ * (S * M * S⁻¹) * (CFC.sqrt H * (CFC.sqrt H)⁻¹) * S := by
              rw [mul_nonsing_inv _ hSH_det, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Z * ((CFC.sqrt H)⁻¹ * S) := by simp only [Z, Matrix.mul_assoc]
    calc (CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ (M *ᵥ x))
        = ((CFC.sqrt H)⁻¹ * S * M) *ᵥ x := by simp only [mulVec_mulVec, Matrix.mul_assoc]
      _ = (Z * ((CFC.sqrt H)⁻¹ * S)) *ᵥ x := by rw [hmat]
      _ = Z *ᵥ ((CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ x)) := by simp only [mulVec_mulVec]
  refine le_antisymm ?_ ?_
  · rw [hermitianOpNorm_le_iff hB_pd M (norm_nonneg Z)]; intro x
    rw [hermitianNorm_def, hermitianNorm_def, hnormSq_B (M *ᵥ x), hnormSq_B x,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), hZ_conj x]
    have hle := (toEuclideanCLM (n := I) (𝕜 := 𝕜) Z).le_opNorm
      (WithLp.toLp 2 ((CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ x)))
    rwa [toEuclideanCLM_toLp, l2_opNorm_toEuclideanCLM] at hle
  · rw [cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (hermitianOpNorm_nonneg _ M) fun w ↦ ?_
    let x : I → 𝕜 := S⁻¹ *ᵥ (CFC.sqrt H *ᵥ w.ofLp)
    have hwx : (CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ x) = w.ofLp := by
      calc (CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ (S⁻¹ *ᵥ (CFC.sqrt H *ᵥ w.ofLp)))
          = ((CFC.sqrt H)⁻¹ * (S * S⁻¹) * CFC.sqrt H) *ᵥ w.ofLp := by
              simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = w.ofLp := by
            rw [mul_nonsing_inv S hS_det, Matrix.mul_one, nonsing_inv_mul _ hSH_det, one_mulVec]
    have hnorm_w : ‖w‖ = hermitianNorm (A * (1 - V ^ (2 * ν))⁻¹) x := by
      rw [hermitianNorm_def, hnormSq_B x, hwx, WithLp.toLp_ofLp, Real.sqrt_sq (norm_nonneg _)]
    have hnorm_Zw : ‖toEuclideanCLM (n := I) (𝕜 := 𝕜) Z w‖ =
        hermitianNorm (A * (1 - V ^ (2 * ν))⁻¹) (M *ᵥ x) := by
      have h1 : (toEuclideanCLM (n := I) (𝕜 := 𝕜) Z w).ofLp =
          (CFC.sqrt H)⁻¹ *ᵥ (S *ᵥ (M *ᵥ x)) := by rw [ofLp_toEuclideanCLM, hZ_conj x, hwx]
      rw [hermitianNorm_def, hnormSq_B (M *ᵥ x), ← h1, WithLp.toLp_ofLp,
        Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm_Zw, hnorm_w]; exact hermitianNorm_mulVec_le_hermitianOpNorm hB_pd M x

private lemma napov_notay_block_Hinv_bound {W Q : Matrix I I 𝕜} (hW : W.IsHermitian)
    (hQ_herm : Q.IsHermitian) (hQ_idem : Q * Q = Q) (hW_lt : ‖W‖ < 1) {σ τ δ : ℝ}
    (hT_le : ‖W * (1 - Q) * W‖ ≤ σ) (hσ_lt : σ < 1)
    (hKS_adj : ‖CFC.sqrt (1 - W ^ 2) * (1 - Q) * (CFC.sqrt (1 - W ^ 2))⁻¹‖ ^ 2 ≤ τ)
    (hτ_pos : 0 < τ) (hδ_pos : 0 < δ) (hδ_le : δ ≤ (1 - σ) / τ) :
    ∀ v : I → 𝕜, (1 - Q) *ᵥ v = v →
      RCLike.re (star v ⬝ᵥ ((1 - W ^ 2)⁻¹ *ᵥ v)) ≤ (1 / δ) * ‖WithLp.toLp 2 v‖ ^ 2 := by
  set H : Matrix I I 𝕜 := 1 - W ^ 2
  have hH_pd : H.PosDef := posDef_one_sub_sq_of_isHermitian hW hW_lt
  have hSH_herm : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSH_inv_herm : ((CFC.sqrt H)⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hSH_herm.eq]
  have hH_inv := inv_eq_inv_sqrt_mul_inv_sqrt hH_pd
  have hE_herm : (1 - Q).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hQ_herm.eq]
  have hE_idem : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ_idem, sub_self, sub_zero]
  have hEW_norm : ‖(1 - Q) * W‖ ^ 2 ≤ σ := by
    have hX : ((1 - Q) * W)ᴴ * ((1 - Q) * W) = W * (1 - Q) * W := by
      rw [conjTranspose_mul, hW.eq, hE_herm.eq, Matrix.mul_assoc,
        ← Matrix.mul_assoc (1 - Q) (1 - Q) W, hE_idem, ← Matrix.mul_assoc]
    rw [sq, ← l2_opNorm_conjTranspose_mul_self, hX]; exact hT_le
  intro v hv; by_cases hv0 : v = 0
  · simp [hv0]
  set u : I → 𝕜 := (1 - Q) *ᵥ (H⁻¹ *ᵥ v)
  have hu_idem : (1 - Q) *ᵥ u = u := by
    dsimp only [u]; rw [mulVec_mulVec, hE_idem]
  have hdot_vu : RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) =
      RCLike.re ⟪WithLp.toLp 2 v, WithLp.toLp 2 u⟫_𝕜 := by
    have hinner : ⟪WithLp.toLp 2 v, WithLp.toLp 2 u⟫_𝕜 = star v ⬝ᵥ u := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.star_def,
        mul_comm]
    rw [hinner]; congr 1
    calc star v ⬝ᵥ (H⁻¹ *ᵥ v) = star ((1 - Q) *ᵥ v) ⬝ᵥ (H⁻¹ *ᵥ v) := by rw [hv]
      _ = star v ⬝ᵥ u := by dsimp only [u]; rw [star_mulVec, hE_herm.eq, ← dotProduct_mulVec]
  have hcs_vu : RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) ^ 2 ≤
      ‖WithLp.toLp 2 v‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
    rw [hdot_vu]
    have hre := (RCLike.re_le_norm (⟪WithLp.toLp 2 v, WithLp.toLp 2 u⟫_𝕜)).trans
      (norm_inner_le_norm (WithLp.toLp 2 v) (WithLp.toLp 2 u))
    have hsq := pow_le_pow_left₀
      (by rw [← hdot_vu]; exact hH_pd.inv.posSemidef.re_dotProduct_nonneg v) hre 2
    rwa [mul_pow] at hsq
  have hre_self : ∀ z : I → 𝕜, RCLike.re (star z ⬝ᵥ z) = ‖WithLp.toLp 2 z‖ ^ 2 := fun z ↦ by
    simpa only [hermitianNormSq_def, one_mulVec] using hermitianNormSq_one z
  have hE_H_lower : (1 - σ) * ‖WithLp.toLp 2 u‖ ^ 2 ≤ RCLike.re (star u ⬝ᵥ (H *ᵥ u)) := by
    have hquad : star u ⬝ᵥ ((W ^ 2) *ᵥ u) =
        star (((1 - Q) * W)ᴴ *ᵥ u) ⬝ᵥ (((1 - Q) * W)ᴴ *ᵥ u) := by
      have h1 : ((1 - Q) * W)ᴴ *ᵥ u = W *ᵥ u := by
        rw [conjTranspose_mul, hW.eq, hE_herm.eq, ← mulVec_mulVec, hu_idem]
      rw [h1, sq, ← mulVec_mulVec, star_mulVec W u, hW.eq, dotProduct_mulVec]
    have hnorm : ‖WithLp.toLp 2 (((1 - Q) * W)ᴴ *ᵥ u)‖ ^ 2 ≤
        ‖(1 - Q) * W‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2 := by
      have hle := (toEuclideanCLM (n := I) (𝕜 := 𝕜) (((1 - Q) * W)ᴴ)).le_opNorm (WithLp.toLp 2 u)
      rw [l2_opNorm_toEuclideanCLM, l2_opNorm_conjTranspose] at hle
      simpa only [toEuclideanCLM_toLp, mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hW_upper : RCLike.re (star u ⬝ᵥ ((W ^ 2) *ᵥ u)) ≤ σ * ‖WithLp.toLp 2 u‖ ^ 2 := by
      rw [hquad, hre_self]
      exact hnorm.trans (mul_le_mul_of_nonneg_right hEW_norm (sq_nonneg _))
    have hH_split : RCLike.re (star u ⬝ᵥ (H *ᵥ u)) =
        ‖WithLp.toLp 2 u‖ ^ 2 - RCLike.re (star u ⬝ᵥ ((W ^ 2) *ᵥ u)) := by
      rw [show H = 1 - W ^ 2 from rfl, sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hre_self]
    linarith
  have hu_H_upper : RCLike.re (star u ⬝ᵥ (H *ᵥ u)) ≤ τ * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) := by
    let z : I → 𝕜 := (CFC.sqrt H)⁻¹ *ᵥ v
    have hz_norm : ‖WithLp.toLp 2 z‖ ^ 2 = RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) := by
      rw [← hre_self]; congr 1
      rw [show star z ⬝ᵥ z = star v ⬝ᵥ (((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) *ᵥ v) by
        simp only [z, star_mulVec, hSH_inv_herm.eq, dotProduct_mulVec, vecMul_vecMul], ← hH_inv]
    have hSu_eq : CFC.sqrt H *ᵥ u = (CFC.sqrt H * (1 - Q) * (CFC.sqrt H)⁻¹) *ᵥ z := by
      dsimp only [u, z]; rw [hH_inv]; simp only [mulVec_mulVec, Matrix.mul_assoc]
    have hSu_norm : RCLike.re (star u ⬝ᵥ (H *ᵥ u)) =
        ‖WithLp.toLp 2 ((CFC.sqrt H * (1 - Q) * (CFC.sqrt H)⁻¹) *ᵥ z)‖ ^ 2 := by
      rw [← hSu_eq, ← hermitianNormSq_def, hermitianNormSq_eq_norm_sqrt_sq hH_pd.posSemidef]; rfl
    have hle_z := (toEuclideanCLM (n := I) (𝕜 := 𝕜)
      (CFC.sqrt H * (1 - Q) * (CFC.sqrt H)⁻¹)).le_opNorm (WithLp.toLp 2 z)
    rw [l2_opNorm_toEuclideanCLM] at hle_z
    have hsq_z := (pow_le_pow_left₀ (norm_nonneg _) hle_z 2).trans_eq (mul_pow _ _ 2)
    rw [hSu_norm, ← hz_norm]
    simpa only [toEuclideanCLM_toLp] using hsq_z.trans (mul_le_mul_of_nonneg_right hKS_adj
      (sq_nonneg _))
  have hq_pos : 0 < RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) := hH_pd.inv.re_dotProduct_pos hv0
  have hmul : (1 - σ) * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) ^ 2 ≤
      τ * ‖WithLp.toLp 2 v‖ ^ 2 * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) := by
    calc (1 - σ) * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) ^ 2
        ≤ (1 - σ) * (‖WithLp.toLp 2 v‖ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs_vu (sub_nonneg.mpr hσ_lt.le)
      _ = ‖WithLp.toLp 2 v‖ ^ 2 * ((1 - σ) * ‖WithLp.toLp 2 u‖ ^ 2) := by ring
      _ ≤ ‖WithLp.toLp 2 v‖ ^ 2 * (τ * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v))) :=
          mul_le_mul_of_nonneg_left (hE_H_lower.trans hu_H_upper) (sq_nonneg _)
      _ = τ * ‖WithLp.toLp 2 v‖ ^ 2 * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) := by ring
  have hmul' : ((1 - σ) * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v))) * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) ≤
      (τ * ‖WithLp.toLp 2 v‖ ^ 2) * RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) := by
    linarith [hmul]
  have hdiv1 := le_of_mul_le_mul_right hmul' hq_pos
  have hdiv2 : RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) ≤ (τ / (1 - σ)) * ‖WithLp.toLp 2 v‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hσ_lt)]; linarith
  have hrecip : τ / (1 - σ) ≤ 1 / δ := by
    rw [le_div_iff₀ hδ_pos, div_mul_eq_mul_div, div_le_one (sub_pos.mpr hσ_lt)]
    linarith [(le_div_iff₀ hτ_pos).mp hδ_le]
  exact hdiv2.trans (mul_le_mul_of_nonneg_right hrecip (sq_nonneg _))

/-- **Core Napov–Notay Schur-complement Loewner inequality**: for Hermitian `W` (`‖W‖ < 1`),
Hermitian nonzero idempotent `Q`, `H := 1 - W ^ 2`, `‖W * (1 - Q) * W‖ ≤ σ < 1`,
`‖(CFC.sqrt H)⁻¹ * Q * CFC.sqrt H‖ ^ 2 ≤ τ`, and `0 < δ ≤ (1 - σ) / τ`, we have
`δ • (W * (1 - Q) * W) ≤ (1 - δ) • (1 - W ^ 2)`. -/
theorem napov_notay_block_loewner_step {W Q : Matrix I I 𝕜} (hW : W.IsHermitian)
    (hQ_herm : Q.IsHermitian) (hQ_idem : Q * Q = Q) (hQ_ne : Q ≠ 0)
    (hW_lt : ‖W‖ < 1) {σ τ δ : ℝ} (hT_le : ‖W * (1 - Q) * W‖ ≤ σ) (hσ_lt : σ < 1)
    (hB_le : ‖(CFC.sqrt (1 - W ^ 2))⁻¹ * Q * CFC.sqrt (1 - W ^ 2)‖ ^ 2 ≤ τ) (hτ_pos : 0 < τ)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ (1 - σ) / τ) :
    ((δ : ℝ) : 𝕜) • (W * (1 - Q) * W) ≤ ((1 - δ : ℝ) : 𝕜) • (1 - W ^ 2) := by
  set H : Matrix I I 𝕜 := 1 - W ^ 2
  have hH_pd : H.PosDef := posDef_one_sub_sq_of_isHermitian hW hW_lt
  have hH_det : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH_pd.isUnit
  have hSH_herm : (CFC.sqrt H).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)).isHermitian
  have hSH_det := (CFC.sqrt H).isUnit_iff_isUnit_det.mp hH_pd.isStrictlyPositive.isUnit_cfcSqrt
  have hSH_inv_herm : ((CFC.sqrt H)⁻¹).IsHermitian := by
    rw [IsHermitian, conjTranspose_nonsing_inv, hSH_herm.eq]
  have hH_inv := inv_eq_inv_sqrt_mul_inv_sqrt hH_pd
  have hE_herm : (1 - Q).IsHermitian := by
    rw [IsHermitian, conjTranspose_sub, conjTranspose_one, hQ_herm.eq]
  have hE_idem : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, hQ_idem, sub_self, sub_zero]
  have hre_self : ∀ z : I → 𝕜, RCLike.re (star z ⬝ᵥ z) = ‖WithLp.toLp 2 z‖ ^ 2 := fun z ↦ by
    simpa only [hermitianNormSq_def, one_mulVec] using hermitianNormSq_one z
  set R : Matrix I I 𝕜 := (CFC.sqrt H)⁻¹ * Q * CFC.sqrt H
  have hR_idem : R * R = R := by
    calc R * R = (CFC.sqrt H)⁻¹ * Q * (CFC.sqrt H * (CFC.sqrt H)⁻¹) * Q * CFC.sqrt H := by
          simp only [R, Matrix.mul_assoc]
      _ = R := by
          rw [mul_nonsing_inv _ hSH_det, Matrix.mul_one]; simp only [R, Matrix.mul_assoc, hQ_idem]
  have hR_ne : R ≠ 0 := fun hR0 ↦ hQ_ne <| by
    calc Q = CFC.sqrt H * R * (CFC.sqrt H)⁻¹ := by
          simp only [R, Matrix.mul_assoc, mul_nonsing_inv _ hSH_det, Matrix.mul_one,
            ← Matrix.mul_assoc (CFC.sqrt H) (CFC.sqrt H)⁻¹, Matrix.one_mul]
      _ = 0 := by rw [hR0, Matrix.mul_zero, Matrix.zero_mul]
  have hKS_adj : ‖CFC.sqrt H * (1 - Q) * (CFC.sqrt H)⁻¹‖ ^ 2 ≤ τ := by
    have h1R : 1 - R = (CFC.sqrt H)⁻¹ * (1 - Q) * CFC.sqrt H := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, nonsing_inv_mul _ hSH_det]
    have hconj : (CFC.sqrt H * (1 - Q) * (CFC.sqrt H)⁻¹)ᴴ =
        (CFC.sqrt H)⁻¹ * (1 - Q) * CFC.sqrt H := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_nonsing_inv, hSH_herm.eq, hE_herm.eq,
        Matrix.mul_assoc]
    rw [← l2_opNorm_conjTranspose, hconj, ← h1R]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (l2_opNorm_one_sub_le_of_idempotent hR_idem hR_ne) 2).trans hB_le
  have hδ_le_one : δ ≤ 1 := by
    have h1 : 1 ≤ τ :=
      (one_le_pow₀ (one_le_l2_opNorm_of_idempotent hR_idem hR_ne) (n := 2)).trans hB_le
    have h0 : 0 ≤ σ := (norm_nonneg _).trans hT_le
    exact hδ_le.trans ((div_le_one hτ_pos).mpr (by linarith))
  have hE_Hinv := napov_notay_block_Hinv_bound hW hQ_herm hQ_idem hW_lt hT_le hσ_lt hKS_adj hτ_pos
    hδ_pos hδ_le
  have hWHinv : W * H⁻¹ * W = H⁻¹ - 1 := by
    have hW_comm : W * H = H * W := by
      dsimp only [H]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, sq, Matrix.mul_assoc]
    have hW_Hinv : W * H⁻¹ = H⁻¹ * W := by
      calc W * H⁻¹ = H⁻¹ * (H * W) * H⁻¹ := by
              rw [← Matrix.mul_assoc, nonsing_inv_mul H hH_det, Matrix.one_mul]
        _ = H⁻¹ * (W * H) * H⁻¹ := by rw [hW_comm]
        _ = H⁻¹ * W := by simp only [Matrix.mul_assoc, mul_nonsing_inv H hH_det, Matrix.mul_one]
    calc W * H⁻¹ * W = H⁻¹ * W ^ 2 := by rw [hW_Hinv, sq, Matrix.mul_assoc]
      _ = H⁻¹ * (1 - H) := by simp only [H, sub_sub_cancel]
      _ = H⁻¹ - 1 := by rw [Matrix.mul_sub, Matrix.mul_one, nonsing_inv_mul H hH_det]
  have hE_proj_contr : ∀ x : I → 𝕜,
      ‖WithLp.toLp 2 ((1 - Q) *ᵥ x)‖ ^ 2 ≤ ‖WithLp.toLp 2 x‖ ^ 2 := fun x ↦ by
    have hsplit : WithLp.toLp 2 x = WithLp.toLp 2 (Q *ᵥ x) + WithLp.toLp 2 ((1 - Q) *ᵥ x) :=
      WithLp.ofLp_injective 2
        (by change x = Q *ᵥ x + (1 - Q) *ᵥ x; rw [sub_mulVec, one_mulVec, add_sub_cancel])
    have horth : ⟪WithLp.toLp 2 (Q *ᵥ x), WithLp.toLp 2 ((1 - Q) *ᵥ x)⟫_𝕜 = 0 := by
      have hinner : ⟪WithLp.toLp 2 (Q *ᵥ x), WithLp.toLp 2 ((1 - Q) *ᵥ x)⟫_𝕜 =
          star (Q *ᵥ x) ⬝ᵥ ((1 - Q) *ᵥ x) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, dotProduct, Pi.star_apply, RCLike.star_def,
          mul_comm]
      have hQ1Q : Q * (1 - Q) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hQ_idem, sub_self]
      rw [hinner, star_mulVec, hQ_herm.eq, dotProduct_mulVec, vecMul_vecMul, hQ1Q, vecMul_zero,
        zero_dotProduct]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [hsplit, sq, sq, hpyth]
    linarith [mul_self_nonneg ‖WithLp.toLp 2 (Q *ᵥ x)‖]
  set X : Matrix I I 𝕜 := (CFC.sqrt H)⁻¹ * W * (1 - Q)
  have hXH_X_eq : Xᴴ * X = (1 - Q) * (H⁻¹ - 1) * (1 - Q) := by
    calc Xᴴ * X = ((1 - Q) * W * (CFC.sqrt H)⁻¹) * ((CFC.sqrt H)⁻¹ * W * (1 - Q)) := by
          simp only [X, conjTranspose_mul, hE_herm.eq, hW.eq, hSH_inv_herm.eq, Matrix.mul_assoc]
      _ = (1 - Q) * (W * ((CFC.sqrt H)⁻¹ * (CFC.sqrt H)⁻¹) * W) * (1 - Q) := by
          simp only [Matrix.mul_assoc]
      _ = (1 - Q) * (H⁻¹ - 1) * (1 - Q) := by rw [← hH_inv, hWHinv]
  have hXH_norm_sq : ‖Xᴴ‖ ^ 2 ≤ (1 - δ) / δ := by
    have hXH_X_bound : ∀ x : I → 𝕜,
        RCLike.re (star x ⬝ᵥ ((Xᴴ * X) *ᵥ x)) ≤ ((1 - δ) / δ) * ‖WithLp.toLp 2 x‖ ^ 2 := fun x ↦ by
      set v : I → 𝕜 := (1 - Q) *ᵥ x
      have hv : (1 - Q) *ᵥ v = v := by
        dsimp only [v]; rw [mulVec_mulVec, hE_idem]
      have hre_sub : RCLike.re (star x ⬝ᵥ ((Xᴴ * X) *ᵥ x)) =
          RCLike.re (star v ⬝ᵥ (H⁻¹ *ᵥ v)) - ‖WithLp.toLp 2 v‖ ^ 2 := by
        have h1 : star x ⬝ᵥ ((Xᴴ * X) *ᵥ x) = star v ⬝ᵥ ((H⁻¹ - 1) *ᵥ v) := by
          rw [hXH_X_eq]
          simp only [v, star_mulVec, hE_herm.eq, dotProduct_mulVec, vecMul_vecMul, Matrix.mul_assoc]
        rw [h1, sub_mulVec, one_mulVec, dotProduct_sub, map_sub, hre_self]
      have hdiv_eq : 1 / δ - 1 = (1 - δ) / δ := by field_simp [hδ_pos.ne']
      have h1_sub : RCLike.re (star x ⬝ᵥ ((Xᴴ * X) *ᵥ x)) ≤
          ((1 - δ) / δ) * ‖WithLp.toLp 2 v‖ ^ 2 := by
        linarith [hE_Hinv v hv,
          show (1 / δ - 1) * ‖WithLp.toLp 2 v‖ ^ 2 = ((1 - δ) / δ) * ‖WithLp.toLp 2 v‖ ^ 2 by
            rw [hdiv_eq]]
      exact h1_sub.trans (mul_le_mul_of_nonneg_left (hE_proj_contr x)
        (div_nonneg (sub_nonneg.mpr hδ_le_one) hδ_pos.le))
    have hM_psd : (Xᴴ * X).PosSemidef := posSemidef_conjTranspose_mul_self X
    have hM_norm : ‖Xᴴ * X‖ ≤ (1 - δ) / δ := by
      rw [hM_psd.isHermitian.l2_opNorm_eq_norm_eigenvalues]
      refine (pi_norm_le_iff_of_nonneg (div_nonneg (sub_nonneg.mpr hδ_le_one) hδ_pos.le)).mpr
        fun i ↦ ?_
      rw [Real.norm_of_nonneg (hM_psd.eigenvalues_nonneg i), hM_psd.isHermitian.eigenvalues_eq i]
      have hvec_norm : ‖WithLp.toLp 2 ((hM_psd.isHermitian.eigenvectorBasis i :
          EuclideanSpace 𝕜 I).ofLp)‖ ^ 2 = 1 := by
        rw [WithLp.toLp_ofLp, hM_psd.isHermitian.eigenvectorBasis.orthonormal.1 i, one_pow]
      simpa only [hvec_norm, mul_one] using
        hXH_X_bound (hM_psd.isHermitian.eigenvectorBasis i).ofLp
    rwa [l2_opNorm_conjTranspose, sq, ← l2_opNorm_conjTranspose_mul_self]
  have hquad_final : ∀ w : I → 𝕜, δ * RCLike.re (star w ⬝ᵥ ((W * (1 - Q) * W) *ᵥ w)) ≤
      (1 - δ) * RCLike.re (star w ⬝ᵥ (H *ᵥ w)) := fun w ↦ by
    have hXw : Xᴴ *ᵥ (CFC.sqrt H *ᵥ w) = (1 - Q) *ᵥ (W *ᵥ w) := by
      have hprod : Xᴴ * CFC.sqrt H = (1 - Q) * W := by
        calc Xᴴ * CFC.sqrt H = (1 - Q) * W * ((CFC.sqrt H)⁻¹ * CFC.sqrt H) := by
              simp only [X, conjTranspose_mul, hE_herm.eq, hW.eq, hSH_inv_herm.eq, Matrix.mul_assoc]
          _ = (1 - Q) * W := by rw [nonsing_inv_mul _ hSH_det, Matrix.mul_one]
      rw [mulVec_mulVec, hprod, ← mulVec_mulVec]
    have hlhs : RCLike.re (star w ⬝ᵥ ((W * (1 - Q) * W) *ᵥ w)) =
        ‖WithLp.toLp 2 (Xᴴ *ᵥ (CFC.sqrt H *ᵥ w))‖ ^ 2 := by
      have hdot : star w ⬝ᵥ ((W * (1 - Q) * W) *ᵥ w) =
          star (Xᴴ *ᵥ (CFC.sqrt H *ᵥ w)) ⬝ᵥ (Xᴴ *ᵥ (CFC.sqrt H *ᵥ w)) := by
        rw [hXw, star_mulVec, hE_herm.eq, ← dotProduct_mulVec, mulVec_mulVec, hE_idem,
          star_mulVec, hW.eq, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
      rw [hdot, hre_self]
    have hrhs : RCLike.re (star w ⬝ᵥ (H *ᵥ w)) = ‖WithLp.toLp 2 (CFC.sqrt H *ᵥ w)‖ ^ 2 := by
      rw [← hermitianNormSq_def, hermitianNormSq_eq_norm_sqrt_sq hH_pd.posSemidef]; rfl
    have hle_w := (toEuclideanCLM (n := I) (𝕜 := 𝕜) Xᴴ).le_opNorm
      (WithLp.toLp 2 (CFC.sqrt H *ᵥ w))
    rw [l2_opNorm_toEuclideanCLM] at hle_w
    have hsq_w := (pow_le_pow_left₀ (norm_nonneg _) hle_w 2).trans_eq (mul_pow _ _ 2)
    rw [toEuclideanCLM_toLp] at hsq_w
    have hdiv : RCLike.re (star w ⬝ᵥ ((W * (1 - Q) * W) *ᵥ w)) ≤
        ((1 - δ) / δ) * RCLike.re (star w ⬝ᵥ (H *ᵥ w)) := by
      rw [hlhs, hrhs]; exact hsq_w.trans (mul_le_mul_of_nonneg_right hXH_norm_sq (sq_nonneg _))
    have hmul := mul_le_mul_of_nonneg_left hdiv hδ_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hδ_pos.ne'] at hmul
  rw [Matrix.le_iff, posSemidef_iff_dotProduct_mulVec]
  have hdiff_herm : (((1 - δ : ℝ) : 𝕜) • H - ((δ : ℝ) : 𝕜) • (W * (1 - Q) * W)).IsHermitian := by
    have hWQW_herm : (W * (1 - Q) * W).IsHermitian := by
      rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hW.eq, hE_herm.eq, Matrix.mul_assoc]
    simp only [IsHermitian, conjTranspose_sub, conjTranspose_smul, RCLike.star_def,
      RCLike.conj_ofReal, hH_pd.isHermitian.eq, hWQW_herm.eq]
  refine ⟨hdiff_herm, fun w ↦ RCLike.nonneg_iff.mpr
    ⟨?_, hdiff_herm.im_star_dotProduct_mulVec_self w⟩⟩
  simp only [sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, smul_eq_mul, map_sub,
    RCLike.mul_re, RCLike.ofReal_re, RCLike.ofReal_im, zero_mul, sub_zero]
  exact sub_nonneg.mpr (hquad_final w)

end NapovNotayHelpers

end Papers.arxiv_2101_06434

