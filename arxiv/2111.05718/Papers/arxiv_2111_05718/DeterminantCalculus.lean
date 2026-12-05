module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Chen, Bao-Feng Feng, "General
   bright and dark soliton solutions to the massive Thirring model via KP hierarchy reductions",
   arXiv:2111.05718 (v1), https://arxiv.org/abs/2111.05718. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import PaperLib.LinearAlgebra.Determinant.Condensation
import PaperLib.LinearAlgebra.Matrix.CofactorCriticalGroup
import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Determinant Calculus for KP Hierarchy Tau-Function Reductions

This module builds the reusable bordered-determinant, rank-one perturbation,
derivative-of-determinant, and Jacobi / Desnanot–Jacobi determinantal identities over
`PaperLib` and `TauCeti` used to prove the two-component KP-Toda and extended KP bilinear
identities in `BrightKPBilinear.lean`, `BrightReduction.lean`, `DarkKPBilinear.lean`, and
`DarkReduction.lean`.

## Main declarations

* `Papers.arxiv_2111_05718.det_fromBlocks_finOne`: bordered determinant
  `det [[N, u], [vᵀ, t]] = N.det * t - v ⬝ᵥ (N.adjugate *ᵥ u)` indexed by `Fin n ⊕ Fin 1`.
* `Papers.arxiv_2111_05718.det_add_vecMulVec_eq_border`: rank-one shift formula
  `det (M + vecMulVec u v) = det [[M, u], [-vᵀ, 1]]`.
* `Papers.arxiv_2111_05718.deriv_det_eq_trace_adjugate_mul` and
  `Papers.arxiv_2111_05718.deriv_det_of_rankOne`: determinant derivative for general
  `C¹` matrix paths and rank-one `∂M = vecMulVec u v` paths as bordered determinants.
* `Papers.arxiv_2111_05718.det_jacobi_twoBorder`: Desnanot–Jacobi identity for a
  doubly-bordered `(m + 2) × (m + 2)` matrix `[[M, u₁, u₂], [v₁ᵀ, d₁₁, d₁₂], [v₂ᵀ, d₂₁, d₂₂]]`.

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Section 2.2 (lines 260--409): "By using the differential formula of determinant..." and
    "By using the Jacobi identity of determinant..."
  - Section 3.2 (line 751, Remark 3): Jacobi identity proof method for extended KP Gram matrices.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_05718

open Matrix Finset

section BorderedFinOne

variable {R : Type*} [CommRing R]

private def equivFinSumFinOneUnit (m : ℕ) : Fin m ⊕ Fin 1 ≃ Fin m ⊕ Unit :=
  Equiv.sumCongr (Equiv.refl (Fin m))
    ⟨fun _ ↦ (), fun _ ↦ 0, fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩

/-- Bordered determinant indexed by `Fin m ⊕ Fin 1` over any commutative ring `R`. -/
theorem det_fromBlocks_finOne {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u v : Fin m → R) (t : R) :
    (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
      (of fun (_ _ : Fin 1) ↦ t)).det =
      M.det * t - v ⬝ᵥ (M.adjugate *ᵥ u) := by
  let e := equivFinSumFinOneUnit m
  have hsub : fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (of fun (_ _ : Fin 1) ↦ t) =
      (fromBlocks M (replicateCol Unit u) (replicateRow Unit v)
        (of fun (_ _ : Unit) ↦ t)).submatrix e e := by
    ext (r | i) (s | j) <;> simp [e, equivFinSumFinOneUnit]
  rw [hsub, det_submatrix_equiv_self, det_fromBlocks_border]

/-- Rank-one update expressed as a bordered determinant over any commutative ring `R`:
`det (M + vecMulVec u v) = det [[M, u], [-vᵀ, 1]]`. -/
theorem det_add_vecMulVec_eq_border {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u v : Fin m → R) :
    (M + vecMulVec u v).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ -v s)
        (of fun (_ _ : Fin 1) ↦ (1 : R))).det := by
  rw [det_add_vecMulVec_adjugate, det_fromBlocks_finOne]
  have hneg : (fun s ↦ -v s) ⬝ᵥ (M.adjugate *ᵥ u) = -(v ⬝ᵥ (M.adjugate *ᵥ u)) := by
    simp [dotProduct]
  rw [hneg]
  ring

/-- Rank-one subtraction expressed as a bordered determinant over any commutative ring `R`:
`det (M - vecMulVec u v) = det [[M, u], [vᵀ, 1]]`. -/
theorem det_sub_vecMulVec_eq_border {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u v : Fin m → R) :
    (M - vecMulVec u v).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (of fun (_ _ : Fin 1) ↦ (1 : R))).det := by
  rw [det_sub_vecMulVec_adjugate, det_fromBlocks_finOne]
  ring

/-- Bordered determinant of a matrix with `0` in the bottom-right corner equals
`- v ⬝ᵥ (M.adjugate *ᵥ u)`. -/
theorem det_fromBlocks_finOne_zero {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u v : Fin m → R) :
    (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
      (0 : Matrix (Fin 1) (Fin 1) R)).det =
      -(v ⬝ᵥ (M.adjugate *ᵥ u)) := by
  have h0 : (0 : Matrix (Fin 1) (Fin 1) R) = of fun (_ _ : Fin 1) ↦ (0 : R) := by
    ext _ _; rfl
  rw [h0, det_fromBlocks_finOne, mul_zero, zero_sub]

/-- Simultaneous permutation of `(Fin a ⊕ Fin b) ⊕ Fin 1` swapping the first `a` and `b` blocks
inside a singly bordered matrix: useful for complex conjugate symmetry `f^*`, `g^*`. -/
theorem det_fromBlocks_conjugate_swap {a b : ℕ}
    (A : Matrix (Fin a) (Fin a) R) (B : Matrix (Fin b) (Fin b) R)
    (C : Matrix (Fin a) (Fin b) R) (D : Matrix (Fin b) (Fin a) R)
    (u₁ : Fin a → R) (u₂ : Fin b → R) (v₁ : Fin a → R) (v₂ : Fin b → R) (t : R) :
    (fromBlocks (fromBlocks A C D B)
        (of fun (r : Fin a ⊕ Fin b) (_ : Fin 1) ↦ Sum.elim u₁ u₂ r)
        (of fun (_ : Fin 1) (c : Fin a ⊕ Fin b) ↦ Sum.elim v₁ v₂ c)
        (of fun (_ _ : Fin 1) ↦ t)).det =
      (fromBlocks (fromBlocks B D C A)
        (of fun (r : Fin b ⊕ Fin a) (_ : Fin 1) ↦ Sum.elim u₂ u₁ r)
        (of fun (_ : Fin 1) (c : Fin b ⊕ Fin a) ↦ Sum.elim v₂ v₁ c)
        (of fun (_ _ : Fin 1) ↦ t)).det := by
  let e1 : Fin b ⊕ Fin a ≃ Fin a ⊕ Fin b := Equiv.sumComm (Fin b) (Fin a)
  let e : (Fin b ⊕ Fin a) ⊕ Fin 1 ≃ (Fin a ⊕ Fin b) ⊕ Fin 1 :=
    Equiv.sumCongr e1 (Equiv.refl (Fin 1))
  have hsub : fromBlocks (fromBlocks B D C A)
        (of fun (r : Fin b ⊕ Fin a) (_ : Fin 1) ↦ Sum.elim u₂ u₁ r)
        (of fun (_ : Fin 1) (c : Fin b ⊕ Fin a) ↦ Sum.elim v₂ v₁ c)
        (of fun (_ _ : Fin 1) ↦ t) =
      (fromBlocks (fromBlocks A C D B)
        (of fun (r : Fin a ⊕ Fin b) (_ : Fin 1) ↦ Sum.elim u₁ u₂ r)
        (of fun (_ : Fin 1) (c : Fin a ⊕ Fin b) ↦ Sum.elim v₁ v₂ c)
        (of fun (_ _ : Fin 1) ↦ t)).submatrix e e := by
    ext ((r | r) | i) ((s | s) | j) <;> simp [e, e1]
  rw [hsub, det_submatrix_equiv_self]

/-- Sign flip on the identity off-diagonal blocks
`det [[A, -1], [1, B]] = det [[A, 1], [-1, B]]`. -/
theorem det_fromBlocks_neg_eye {m : ℕ} (A B : Matrix (Fin m) (Fin m) R) :
    (fromBlocks A (-1) (1 : Matrix (Fin m) (Fin m) R) B).det =
      (fromBlocks A (1 : Matrix (Fin m) (Fin m) R) (-1) B).det := by
  let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
    fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 (-1 : Matrix (Fin m) (Fin m) R)
  have hS_det : S.det = (-1 : R) ^ m := by
    simp [S, det_neg, det_one]
  have hmul1 : S * fromBlocks A (1 : Matrix (Fin m) (Fin m) R) (-1) B * S =
      fromBlocks A (-1) (1 : Matrix (Fin m) (Fin m) R) B := by
    simp only [S, fromBlocks_multiply]
    ext (r | r) (s | s) <;> simp
  calc (fromBlocks A (-1) (1 : Matrix (Fin m) (Fin m) R) B).det
      = (S * fromBlocks A (1 : Matrix (Fin m) (Fin m) R) (-1) B * S).det := by rw [hmul1]
    _ = S.det * (fromBlocks A 1 (-1) B).det * S.det := by simp [det_mul]
    _ = (fromBlocks A 1 (-1) B).det * (S.det * S.det) := by ring
    _ = (fromBlocks A 1 (-1) B).det * ((-1 : R) ^ m * (-1 : R) ^ m) := by rw [hS_det]
    _ = (fromBlocks A 1 (-1) B).det * ((-1 : R) * (-1 : R)) ^ m := by rw [← mul_pow]
    _ = (fromBlocks A 1 (-1) B).det := by norm_num

/-- Sign flip on the off-diagonal identity blocks inside a bordered `(m ⊕ m) ⊕ Fin 1` matrix:
conjugating by `diag(I_m, -I_m, 1)` flips `1 ↔ -1` off-diagonally and negates `u₂, v₂`. -/
theorem det_fromBlocks_border_flip_eye {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R)
    (u₁ u₂ v₁ v₂ : Fin m → R) (t : R) :
    (fromBlocks (fromBlocks A (-1) (1 : Matrix (Fin m) (Fin m) R) B)
        (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ u₂ r)
        (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ v₂ c)
        (of fun (_ _ : Fin 1) ↦ t)).det =
      (fromBlocks (fromBlocks A (1 : Matrix (Fin m) (Fin m) R) (-1) B)
        (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ (-u₂) r)
        (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ (-v₂) c)
        (of fun (_ _ : Fin 1) ↦ t)).det := by
  let S : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R :=
    fromBlocks (1 : Matrix (Fin m) (Fin m) R) 0 0 (-1 : Matrix (Fin m) (Fin m) R)
  let D : Matrix ((Fin m ⊕ Fin m) ⊕ Fin 1) ((Fin m ⊕ Fin m) ⊕ Fin 1) R :=
    fromBlocks S 0 0 (1 : Matrix (Fin 1) (Fin 1) R)
  have hD_det : D.det = (-1 : R) ^ m := by
    simp [D, S, det_neg, det_one]
  have hmul : D * fromBlocks (fromBlocks A (1 : Matrix (Fin m) (Fin m) R) (-1) B)
        (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ (-u₂) r)
        (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ (-v₂) c)
        (of fun (_ _ : Fin 1) ↦ t) * D =
      fromBlocks (fromBlocks A (-1) (1 : Matrix (Fin m) (Fin m) R) B)
        (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ u₂ r)
        (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ v₂ c)
        (of fun (_ _ : Fin 1) ↦ t) := by
    rw [fromBlocks_multiply, fromBlocks_multiply]
    simp only [S, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · ext (r | r) (s | s) <;> simp
    · ext (r | r) j <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · ext i (s | s) <;>
        simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  calc _ = (D * fromBlocks (fromBlocks A 1 (-1) B)
            (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ (-u₂) r)
            (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ (-v₂) c)
            (of fun (_ _ : Fin 1) ↦ t) * D).det := by rw [hmul]
    _ = D.det * (fromBlocks (fromBlocks A 1 (-1) B)
          (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ (-u₂) r)
          (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ (-v₂) c)
          (of fun (_ _ : Fin 1) ↦ t)).det * D.det := by simp [det_mul]
    _ = (fromBlocks (fromBlocks A 1 (-1) B)
          (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ (-u₂) r)
          (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ (-v₂) c)
          (of fun (_ _ : Fin 1) ↦ t)).det * (D.det * D.det) := by ring
    _ = (fromBlocks (fromBlocks A 1 (-1) B)
          (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim u₁ (-u₂) r)
          (of fun (_ : Fin 1) (c : Fin m ⊕ Fin m) ↦ Sum.elim v₁ (-v₂) c)
          (of fun (_ _ : Fin 1) ↦ t)).det * ((-1 : R) * (-1 : R)) ^ m := by
        rw [hD_det, ← mul_pow]
    _ = _ := by norm_num

end BorderedFinOne

section DerivDet

open scoped Matrix.Norms.Frobenius

/-- Derivative of `t ↦ (M t).det` expressed via the adjugate trace formula
`((M t).adjugate * (of (deriv M))).trace` for a differentiable matrix path
`M : ℝ → Matrix n n ℂ`. -/
theorem deriv_det_eq_trace_adjugate_mul {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {t : ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t) :
    deriv (fun s ↦ (M s).det) t =
      ((M t).adjugate * Matrix.of (fun i j ↦ deriv (fun s ↦ M s i j) t)).trace := by
  have hdetC : HasFDerivAt (det : Matrix n n ℂ → ℂ)
      (fderiv ℂ (det : Matrix n n ℂ → ℂ) (M t)) (M t) :=
    (differentiable_det (𝕜 := ℂ) (n := n) (M t)).hasFDerivAt
  let H : Matrix n n ℂ := Matrix.of fun i j ↦ deriv (fun s ↦ M s i j) t
  have hM_hasDeriv : HasDerivAt M H t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ (hM i j).hasDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ (M s).det)
      ((fderiv ℂ (det : Matrix n n ℂ → ℂ) (M t)) H) t :=
    (hdetC.restrictScalars ℝ).comp_hasDerivAt t hM_hasDeriv
  rw [hcomp.deriv, fderiv_det_apply_adjugate]

/-- Derivative of `t ↦ (M t).det` when `deriv (M · i j) t = u i * v j` is rank-one:
equals `- det [[M t, u], [vᵀ, 0]] = v ⬝ᵥ ((M t).adjugate *ᵥ u)`. -/
theorem deriv_det_of_rankOne {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ} {t : ℝ}
    (u v : Fin m → ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t)
    (hderiv : ∀ i j, deriv (fun s ↦ M s i j) t = u i * v j) :
    deriv (fun s ↦ (M s).det) t =
      -(fromBlocks (M t) (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  rw [deriv_det_eq_trace_adjugate_mul hM, det_fromBlocks_finOne_zero, neg_neg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    dotProduct, mulVec, hderiv]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Derivative of `t ↦ (M t).det` when the derivative of `M` is the sum of two rank-one
matrices `u₁ ⊗ v₁ + u₂ ⊗ v₂` (used for the `2N × 2N` KP-Toda block `[[A, I], [-I, B]]` or
simultaneous upper/lower perturbations). -/
theorem deriv_det_of_add_rankOne {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℂ} {t : ℝ}
    (u₁ v₁ u₂ v₂ : Fin m → ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t)
    (hderiv : ∀ i j, deriv (fun s ↦ M s i j) t = u₁ i * v₁ j + u₂ i * v₂ j) :
    deriv (fun s ↦ (M s).det) t =
      -(fromBlocks (M t) (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det -
      (fromBlocks (M t) (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  rw [deriv_det_eq_trace_adjugate_mul hM, det_fromBlocks_finOne_zero,
    det_fromBlocks_finOne_zero, neg_neg, sub_neg_eq_add]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    dotProduct, mulVec, hderiv, mul_add, Finset.sum_add_distrib]
  have hswap : ∀ (a b : Fin m → ℂ),
      ∑ i, ∑ j, (M t).adjugate i j * (a j * b i) =
        ∑ i, b i * ∑ j, (M t).adjugate i j * a j := by
    intro a b
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hswap u₁ v₁, hswap u₂ v₂]

end DerivDet

section JacobiTwoBorder

variable {R : Type*} [CommRing R]

/-- **Desnanot–Jacobi identity for doubly-bordered matrices**:
For any `M : Matrix (Fin m) (Fin m) R`, border vectors `u₁, u₂, v₁, v₂ : Fin m → R`, and
corner entries `d₁₁, d₁₂, d₂₁, d₂₂ : R`,
`M.det * det [[M, u₁, u₂], [v₁ᵀ, d₁₁, d₁₂], [v₂ᵀ, d₂₁, d₂₂]] =
  det [[M, u₁], [v₁ᵀ, d₁₁]] * det [[M, u₂], [v₂ᵀ, d₂₂]] -
  det [[M, u₁], [v₂ᵀ, d₂₁]] * det [[M, u₂], [v₁ᵀ, d₁₂]]`.
Proved unconditionally over any commutative ring `R` via Sylvester's bordered-minor identity
`Matrix.det_borderedMinor` (`PaperLib.LinearAlgebra.Determinant.Condensation`). -/
theorem det_jacobi_twoBorder {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u₁ u₂ v₁ v₂ : Fin m → R) (d₁₁ d₁₂ d₂₁ d₂₂ : R) :
    M.det *
      (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c)
        (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => d₁₁ | 0, 1 => d₁₂ | 1, 0 => d₂₁ | 1, 1 => d₂₂)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (of fun (_ _ : Fin 1) ↦ d₁₁)).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₂)).det -
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₁)).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (of fun (_ _ : Fin 1) ↦ d₁₂)).det := by
  let B : Matrix (Fin m) (Fin 2) R := of fun r c ↦ if c = 0 then u₁ r else u₂ r
  let C : Matrix (Fin 2) (Fin m) R := of fun r c ↦ if r = 0 then v₁ c else v₂ c
  let D : Matrix (Fin 2) (Fin 2) R := of fun r c : Fin 2 ↦ match r, c with
    | 0, 0 => d₁₁ | 0, 1 => d₁₂ | 1, 0 => d₂₁ | 1, 1 => d₂₂
  have hsyl := Matrix.det_borderedMinor M B C D (by omega)
  simp only [det_fin_two] at hsyl
  have h00 : borderedMinor M B C D 0 0 =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (of fun (_ _ : Fin 1) ↦ d₁₁)).det := by
    simp [borderedMinor_apply, B, C, D]
  have h11 : borderedMinor M B C D 1 1 =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₂)).det := by
    simp [borderedMinor_apply, B, C, D]
  have h10 : borderedMinor M B C D 1 0 =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₁)).det := by
    simp [borderedMinor_apply, B, C, D]
  have h01 : borderedMinor M B C D 0 1 =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (of fun (_ _ : Fin 1) ↦ d₁₂)).det := by
    simp [borderedMinor_apply, B, C, D]
  rw [h00, h11, h10, h01] at hsyl
  linear_combination -hsyl

/-- Specialization of `det_jacobi_twoBorder` for `(Fin m ⊕ Fin m)` blocks where we directly
compare `f * d₂₂` and bordered expressions with `0` corners, matching the four Plücker /
Jacobi relations in the paper. -/
theorem det_jacobi_twoBorder_zeroCorner {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u₁ u₂ v₁ v₂ : Fin m → R) (d₁₂ d₂₁ d₂₂ : R) :
    M.det *
      (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c)
        (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => d₁₂ | 1, 0 => d₂₁ | 1, 1 => d₂₂)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (0 : Matrix (Fin 1) (Fin 1) R)).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₂)).det -
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₁)).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (of fun (_ _ : Fin 1) ↦ d₁₂)).det := by
  have h := det_jacobi_twoBorder M u₁ u₂ v₁ v₂ 0 d₁₂ d₂₁ d₂₂
  rwa [show (of fun (_ _ : Fin 1) ↦ (0 : R)) = (0 : Matrix (Fin 1) (Fin 1) R) by
    ext _ _; rfl] at h

end JacobiTwoBorder

section BlockEliminationAndDiag

variable {R : Type*} [CommRing R]

/-- Adding `w` times the bottom row of a bordered matrix `(M, u; vᵀ, t)` to the top `m` rows
preserves the determinant. -/
theorem det_fromBlocks_add_rowMul_finOne {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u v w : Fin m → R) (t : R) :
    (fromBlocks (M + vecMulVec w v) (of fun r (_ : Fin 1) ↦ u r + t * w r)
      (of fun (_ : Fin 1) s ↦ v s) (of fun (_ _ : Fin 1) ↦ t)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (of fun (_ _ : Fin 1) ↦ t)).det := by
  let L : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) R :=
    fromBlocks 1 (of fun r (_ : Fin 1) ↦ w r) 0 1
  have hL : L.det = 1 := by
    simp [L, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one]
  have hmul : L * fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (of fun (_ _ : Fin 1) ↦ t) =
      fromBlocks (M + vecMulVec w v) (of fun r (_ : Fin 1) ↦ u r + t * w r)
        (of fun (_ : Fin 1) s ↦ v s) (of fun (_ _ : Fin 1) ↦ t) := by
    simp only [L, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add]
    congr 1
    · ext i j
      simp [Matrix.mul_apply, vecMulVec_apply, mul_comm]
    · ext i j
      simp [Matrix.mul_apply, mul_comm]
  rw [← hmul, det_mul, hL, one_mul]

/-- Adding `z` times the right column of a bordered matrix `(M, u; vᵀ, t)` to the left `m`
columns preserves the determinant. -/
theorem det_fromBlocks_add_colMul_finOne {m : ℕ} (M : Matrix (Fin m) (Fin m) R)
    (u v z : Fin m → R) (t : R) :
    (fromBlocks (M + vecMulVec u z) (of fun r (_ : Fin 1) ↦ u r)
      (of fun (_ : Fin 1) s ↦ v s + t * z s) (of fun (_ _ : Fin 1) ↦ t)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (of fun (_ _ : Fin 1) ↦ t)).det := by
  let U : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) R :=
    fromBlocks 1 0 (of fun (_ : Fin 1) s ↦ z s) 1
  have hU : U.det = 1 := by
    simp [U, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one]
  have hmul : fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (of fun (_ _ : Fin 1) ↦ t) * U =
      fromBlocks (M + vecMulVec u z) (of fun r (_ : Fin 1) ↦ u r)
        (of fun (_ : Fin 1) s ↦ v s + t * z s) (of fun (_ _ : Fin 1) ↦ t) := by
    simp only [U, fromBlocks_multiply, Matrix.mul_one, Matrix.mul_zero, zero_add]
    congr 1
    · ext i j
      simp [Matrix.mul_apply, vecMulVec_apply]
    · ext i j
      simp [Matrix.mul_apply]
  rw [← hmul, det_mul, hU, mul_one]

private lemma diagonal_mul_inv_eq_one {K : Type*} [Field K] {m : ℕ}
    (u : Fin m → K) (hu : ∀ i, u i ≠ 0) :
    diagonal u * diagonal (fun i ↦ (u i)⁻¹) = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.mul_apply, diagonal_apply, Matrix.one_apply, hij, hu]

private lemma diagonal_inv_mul_eq_one {K : Type*} [Field K] {m : ℕ}
    (v : Fin m → K) (hv : ∀ i, v i ≠ 0) :
    diagonal (fun i ↦ (v i)⁻¹) * diagonal v = 1 := by
  ext i j
  by_cases hij : i = j <;> simp [Matrix.mul_apply, diagonal_apply, Matrix.one_apply, hij, hv]

/-- Diagonal scaling invariance for `[[A, 1], [-1, B]]` over a field `K`. -/
theorem det_fromBlocks_diag_conj {K : Type*} [Field K] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) K) (u v : Fin m → K)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0) :
    (fromBlocks (diagonal u * A * diagonal v) (1 : Matrix (Fin m) (Fin m) K) (-1)
      (diagonal (fun i ↦ (v i)⁻¹) * B * diagonal (fun i ↦ (u i)⁻¹))).det =
      (fromBlocks A (1 : Matrix (Fin m) (Fin m) K) (-1) B).det := by
  have hdu := diagonal_mul_inv_eq_one u hu
  have hdv := diagonal_inv_mul_eq_one v hv
  let L : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
    fromBlocks (diagonal u) 0 0 (diagonal (fun i ↦ (v i)⁻¹))
  let R : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
    fromBlocks (diagonal v) 0 0 (diagonal (fun i ↦ (u i)⁻¹))
  have hL : L.det = (∏ i, u i) * (∏ i, (v i)⁻¹) := by
    simp [L, det_diagonal]
  have hR : R.det = (∏ i, v i) * (∏ i, (u i)⁻¹) := by
    simp [R, det_diagonal]
  have hmul : L * fromBlocks A 1 (-1) B * R =
      fromBlocks (diagonal u * A * diagonal v) 1 (-1)
        (diagonal (fun i ↦ (v i)⁻¹) * B * diagonal (fun i ↦ (u i)⁻¹)) := by
    simp only [L, R, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero, hdu, hdv]
  rw [← hmul, det_mul, det_mul, hL, hR]
  have hpu : (∏ i, u i) * (∏ i, (u i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hu i)
  have hpv : (∏ i, (v i)⁻¹) * (∏ i, v i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hv i)
  calc ((∏ i, u i) * (∏ i, (v i)⁻¹)) * (fromBlocks A 1 (-1) B).det *
        ((∏ i, v i) * (∏ i, (u i)⁻¹))
      = (fromBlocks A 1 (-1) B).det * ((∏ i, u i) * (∏ i, (u i)⁻¹)) *
          ((∏ i, (v i)⁻¹) * (∏ i, v i)) := by ring
    _ = (fromBlocks A 1 (-1) B).det := by rw [hpu, hpv, mul_one, mul_one]

/-- Diagonal scaling invariance for bordered `[[[A, 1], [-1, B]], [uCol, vRow, 0]]` over `K`. -/
theorem det_fromBlocks_border_diag_conj {K : Type*} [Field K] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) K) (u v : Fin m → K)
    (hu : ∀ i, u i ≠ 0) (hv : ∀ i, v i ≠ 0)
    (cA cB : Fin m → K) (rA rB : Fin m → K) :
    (fromBlocks
      (fromBlocks (diagonal u * A * diagonal v) (1 : Matrix (Fin m) (Fin m) K) (-1)
        (diagonal (fun i ↦ (v i)⁻¹) * B * diagonal (fun i ↦ (u i)⁻¹)))
      (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦
        Sum.elim (fun i ↦ u i * cA i) (fun i ↦ (v i)⁻¹ * cB i) r)
      (of fun (_ : Fin 1) (s : Fin m ⊕ Fin m) ↦
        Sum.elim (fun j ↦ rA j * v j) (fun j ↦ rB j * (u j)⁻¹) s)
      (0 : Matrix (Fin 1) (Fin 1) K)).det =
      (fromBlocks
        (fromBlocks A (1 : Matrix (Fin m) (Fin m) K) (-1) B)
        (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim cA cB r)
        (of fun (_ : Fin 1) (s : Fin m ⊕ Fin m) ↦ Sum.elim rA rB s)
        (0 : Matrix (Fin 1) (Fin 1) K)).det := by
  have hdu := diagonal_mul_inv_eq_one u hu
  have hdv := diagonal_inv_mul_eq_one v hv
  let L₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
    fromBlocks (diagonal u) 0 0 (diagonal (fun i ↦ (v i)⁻¹))
  let R₀ : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K :=
    fromBlocks (diagonal v) 0 0 (diagonal (fun i ↦ (u i)⁻¹))
  let L : Matrix ((Fin m ⊕ Fin m) ⊕ Fin 1) ((Fin m ⊕ Fin m) ⊕ Fin 1) K :=
    fromBlocks L₀ 0 0 1
  let R : Matrix ((Fin m ⊕ Fin m) ⊕ Fin 1) ((Fin m ⊕ Fin m) ⊕ Fin 1) K :=
    fromBlocks R₀ 0 0 1
  have hL : L.det = (∏ i, u i) * (∏ i, (v i)⁻¹) := by
    simp [L, L₀, det_diagonal]
  have hR : R.det = (∏ i, v i) * (∏ i, (u i)⁻¹) := by
    simp [R, R₀, det_diagonal]
  have hmul : L * fromBlocks (fromBlocks A 1 (-1) B)
        (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim cA cB r)
        (of fun (_ : Fin 1) (s : Fin m ⊕ Fin m) ↦ Sum.elim rA rB s)
        (0 : Matrix (Fin 1) (Fin 1) K) * R =
      fromBlocks
        (fromBlocks (diagonal u * A * diagonal v) 1 (-1)
          (diagonal (fun i ↦ (v i)⁻¹) * B * diagonal (fun i ↦ (u i)⁻¹)))
        (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦
          Sum.elim (fun i ↦ u i * cA i) (fun i ↦ (v i)⁻¹ * cB i) r)
        (of fun (_ : Fin 1) (s : Fin m ⊕ Fin m) ↦
          Sum.elim (fun j ↦ rA j * v j) (fun j ↦ rB j * (u j)⁻¹) s)
        (0 : Matrix (Fin 1) (Fin 1) K) := by
    simp only [L, R, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.mul_one, Matrix.one_mul]
    congr 1
    · simp only [L₀, R₀, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero,
        zero_add, Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, neg_zero, hdu, hdv]
    · ext (r | r) j <;> simp [L₀, Matrix.mul_apply, diagonal]
    · ext i (s | s) <;> simp [R₀, Matrix.mul_apply, diagonal]
  rw [← hmul, det_mul, det_mul, hL, hR]
  have hpu : (∏ i, u i) * (∏ i, (u i)⁻¹) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ mul_inv_cancel₀ (hu i)
  have hpv : (∏ i, (v i)⁻¹) * (∏ i, v i) = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ ↦ inv_mul_cancel₀ (hv i)
  let X := (fromBlocks (fromBlocks A (1 : Matrix (Fin m) (Fin m) K) (-1) B)
    (of fun (r : Fin m ⊕ Fin m) (_ : Fin 1) ↦ Sum.elim cA cB r)
    (of fun (_ : Fin 1) (s : Fin m ⊕ Fin m) ↦ Sum.elim rA rB s)
    (0 : Matrix (Fin 1) (Fin 1) K)).det
  change ((∏ i, u i) * (∏ i, (v i)⁻¹)) * X * ((∏ i, v i) * (∏ i, (u i)⁻¹)) = X
  calc ((∏ i, u i) * (∏ i, (v i)⁻¹)) * X * ((∏ i, v i) * (∏ i, (u i)⁻¹))
      = X * ((∏ i, u i) * (∏ i, (u i)⁻¹)) * ((∏ i, (v i)⁻¹) * (∏ i, v i)) := by ring
    _ = X := by rw [hpu, hpv, mul_one, mul_one]

/-- Diagonal similarity identity `det (I + D₁ C D₂) = det (I + (D₁ D₂) C)` for nonvanishing
diagonal weights `d₂` over a field `K`. -/
theorem det_one_add_diagonal_mul_diagonal {K : Type*} [Field K] {m : ℕ}
    (C : Matrix (Fin m) (Fin m) K) (d₁ d₂ : Fin m → K) (hd₂ : ∀ i, d₂ i ≠ 0) :
    ((1 : Matrix (Fin m) (Fin m) K) + diagonal d₁ * C * diagonal d₂).det =
      ((1 : Matrix (Fin m) (Fin m) K) + diagonal (fun i ↦ d₁ i * d₂ i) * C).det := by
  let D : Matrix (Fin m) (Fin m) K := diagonal d₂
  let Dinv : Matrix (Fin m) (Fin m) K := diagonal (fun i ↦ (d₂ i)⁻¹)
  have hDDinv : D * Dinv = 1 := diagonal_mul_inv_eq_one d₂ hd₂
  have hDdet : D.det * Dinv.det = 1 := by
    rw [← det_mul, hDDinv, det_one]
  have hmul : D * (1 + diagonal d₁ * C * D) * Dinv =
      1 + diagonal (fun i ↦ d₁ i * d₂ i) * C := by
    calc D * (1 + diagonal d₁ * C * D) * Dinv
        = D * Dinv + D * diagonal d₁ * C * (D * Dinv) := by
            simp only [mul_add, add_mul, Matrix.mul_one, mul_assoc]
      _ = 1 + diagonal (fun i ↦ d₁ i * d₂ i) * C := by
            rw [hDDinv, Matrix.mul_one]
            congr 1
            ext i j
            simp [D, diagonal, Matrix.mul_apply, mul_comm]
  have hdet := congrArg Matrix.det hmul
  rw [det_mul, det_mul] at hdet
  linear_combination hdet - (1 + diagonal d₁ * C * D).det * hDdet

/-- Complex conjugation commutes with determinant via conjugate transpose: `star M.det = Mᴴ.det`. -/
theorem star_det_eq_det_conjTranspose {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) :
    star (M.det) = (Mᴴ).det := by
  change (starRingEnd ℂ) (M.det) = (Mᴴ).det
  rw [RingHom.map_det, ← det_transpose]
  rfl

end BlockEliminationAndDiag

end Papers.arxiv_2111_05718
