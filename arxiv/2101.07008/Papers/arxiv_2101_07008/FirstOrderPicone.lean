module

/- Source paper attribution (adapted work):
   Adapted from: Michael Ruzhansky and Bolys Sabitbek, "Hardy and Rellich inequalities with Bessel
   pairs", arXiv:2101.07008 (2021-01-18), https://arxiv.org/abs/2101.07008; published in
   Proc. Edinb. Math. Soc. 68 (2025), 825-842, DOI: 10.1017/S0013091524000051.
   Copyright (c) 2021-2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode),
   provided without warranties (Section 5 of CC BY 4.0).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.PDE.Ellipticity.Basic

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Connected.Basic

/-!
# First-Order `A`-Weighted Picone Identity

Formalization of the first-order matrix-weighted Picone identity and its equality characterization
on `EuclideanSpace ℝ (Fin n)` for a symmetric positive semidefinite (respectively positive definite)
matrix field `A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ`, together with `C^1`
regularity of `‖u‖ ^ p` for `1 < p`.

## Main declarations

* `Papers.arxiv_2101_07008.matrixGradInner`: `A`-weighted gradient inner product
  `⟨A(x) ∇f(x), ∇g(x)⟩` via `TauCeti.PDE.matrixBilinearForm`.
* `Papers.arxiv_2101_07008.matrixGradNormSqReal`,
  `Papers.arxiv_2101_07008.matrixGradNormReal`: real `A`-gradient squared norm and norm `|∇f|_A`.
* `Papers.arxiv_2101_07008.matrixGradNormSq`, `Papers.arxiv_2101_07008.matrixGradNorm`: complex
  `A`-gradient squared norm `|∇(Re u)|_A^2 + |∇(Im u)|_A^2` and norm `|∇u|_A`.
* `Papers.arxiv_2101_07008.piconeFirstR`, `Papers.arxiv_2101_07008.piconeFirstL`: right-hand
  and left-hand first-order `A`-weighted Picone expressions.
* `Papers.arxiv_2101_07008.piconeFirstR_eq_piconeFirstL`: pointwise identity `R(u, v) = L(u, v)`
  at points where `u x ≠ 0`, `0 < v x`, and `(A x).PosSemidef`.
* `Papers.arxiv_2101_07008.piconeFirstL_nonneg`,
  `Papers.arxiv_2101_07008.piconeFirstR_nonneg`: pointwise nonnegativity for symmetric positive
  semidefinite `A x` (with `piconeFirstR_nonneg` valid everywhere on `C^1` maps without
  nonvanishing hypotheses on `u`).
* `Papers.arxiv_2101_07008.piconeFirstR_eq_zero_iff`: equality characterization on connected open
  sets for `C^1` functions and positive definite `A(x)`: `piconeFirstR A p u v = 0` on `Ω` iff
  `u = c * v` for some constant `c : ℂ`.
* `Papers.arxiv_2101_07008.contDiffOn_norm_rpow`: `C^1` regularity of `y ↦ ‖u y‖ ^ p` for
  `1 < p` and `C^1` `u`.
* `Papers.arxiv_2101_07008.piconeFirst_witness_three`: non-vacuity witness on
  `EuclideanSpace ℝ (Fin 3)`.

## Source correspondence

* `main.tex`, Section 2, lines 185--188 and lines
  319--379, Lemma 2.4 (`piconeFirstR`, `piconeFirstL`,
  `piconeFirstR_eq_piconeFirstL`, `piconeFirstL_nonneg`, `piconeFirstR_nonneg`,
  `piconeFirstR_eq_zero_iff`).

## Formalization Notes

* Lemma 2.4 (line 331) states that `L(u, v) = 0` a.e. iff `u ≥ 0` and `u = c v` a.e.
  on each connected component. For complex-valued (or negative real-valued) `u = c v` with `v > 0`
  and `c ∈ ℂ \ [0, ∞)` (such as `u = -v` or `u = i v`), we still have `L(u, v) = R(u, v) = 0`
  identically even though `u ≥ 0` fails. Moreover, if `u` is only differentiable a.e., indicator
  functions such as `1_{x_0 > 0} * v` satisfy `L(u, v) = 0` a.e. on connected open domains without
  being a single constant multiple of `v`. Under `C^1` regularity on a connected open domain `Ω`
  with `A(x)` positive definite, `piconeFirstR_eq_zero_iff` proves equivalence with
  `∃ c : ℂ, ∀ x ∈ Ω, u x = c * (v x : ℂ)`.
-/

@[expose] public section

namespace Papers.arxiv_2101_07008

open Filter Set Topology
open scoped ContDiff Gradient RealInnerProductSpace

section MatrixGradDefs

variable {n : ℕ}

/-- The `A`-weighted gradient inner product `⟨A(x) ∇f(x), ∇g(x)⟩` for real scalar functions
`f, g` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def matrixGradInner
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  TauCeti.PDE.matrixBilinearForm (A x) (gradient f x) (gradient g x)

/-- Function-level unfolding of `matrixGradInner`. -/
theorem matrixGradInner_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    matrixGradInner A f g =
      fun x ↦ TauCeti.PDE.matrixBilinearForm (A x) (gradient f x) (gradient g x) :=
  rfl

/-- Evaluation of `matrixGradInner` at a point. -/
@[simp, grind =]
theorem matrixGradInner_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f g : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixGradInner A f g x =
      TauCeti.PDE.matrixBilinearForm (A x) (gradient f x) (gradient g x) :=
  rfl

/-- Real squared `A`-gradient norm `|∇f|_A^2(x) = ⟨A(x) ∇f(x), ∇f(x)⟩`. -/
noncomputable def matrixGradNormSqReal
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  matrixGradInner A f f x

/-- Function-level unfolding of `matrixGradNormSqReal`. -/
theorem matrixGradNormSqReal_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    matrixGradNormSqReal A f = fun x ↦ matrixGradInner A f f x :=
  rfl

/-- Evaluation of `matrixGradNormSqReal` at a point. -/
@[simp, grind =]
theorem matrixGradNormSqReal_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixGradNormSqReal A f x = matrixGradInner A f f x :=
  rfl

/-- Real `A`-gradient norm `|∇f|_A(x) = √(⟨A(x) ∇f(x), ∇f(x)⟩)`. -/
noncomputable def matrixGradNormReal
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (matrixGradNormSqReal A f x)

/-- Function-level unfolding of `matrixGradNormReal`. -/
theorem matrixGradNormReal_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    matrixGradNormReal A f = fun x ↦ Real.sqrt (matrixGradNormSqReal A f x) :=
  rfl

/-- Evaluation of `matrixGradNormReal` at a point. -/
@[simp, grind =]
theorem matrixGradNormReal_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixGradNormReal A f x = Real.sqrt (matrixGradNormSqReal A f x) :=
  rfl

/-- Complex squared `A`-gradient norm `|∇u|_A^2(x) = |∇(Re u)|_A^2(x) + |∇(Im u)|_A^2(x)`. -/
noncomputable def matrixGradNormSq
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  matrixGradNormSqReal A (fun y ↦ (u y).re) x + matrixGradNormSqReal A (fun y ↦ (u y).im) x

/-- Function-level unfolding of `matrixGradNormSq`. -/
theorem matrixGradNormSq_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    matrixGradNormSq A u =
      fun x ↦
        matrixGradNormSqReal A (fun y ↦ (u y).re) x +
          matrixGradNormSqReal A (fun y ↦ (u y).im) x :=
  rfl

/-- Evaluation of `matrixGradNormSq` at a point. -/
@[simp, grind =]
theorem matrixGradNormSq_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixGradNormSq A u x =
      matrixGradNormSqReal A (fun y ↦ (u y).re) x +
        matrixGradNormSqReal A (fun y ↦ (u y).im) x :=
  rfl

/-- Complex `A`-gradient norm `|∇u|_A(x) = √(|∇(Re u)|_A^2(x) + |∇(Im u)|_A^2(x))`. -/
noncomputable def matrixGradNorm
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (matrixGradNormSq A u x)

/-- Function-level unfolding of `matrixGradNorm`. -/
theorem matrixGradNorm_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    matrixGradNorm A u = fun x ↦ Real.sqrt (matrixGradNormSq A u x) :=
  rfl

/-- Evaluation of `matrixGradNorm` at a point. -/
@[simp, grind =]
theorem matrixGradNorm_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixGradNorm A u x = Real.sqrt (matrixGradNormSq A u x) :=
  rfl

/-- Right-hand expression of the first-order `A`-weighted Picone identity:
`|∇u|_A^p - |∇v|_A^{p-2} ⟨A ∇(|u|^p / v^{p-1}), ∇v⟩`. -/
noncomputable def piconeFirstR
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  matrixGradNorm A u x ^ p -
    matrixGradInner A (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) v x *
      matrixGradNormReal A v x ^ (p - 2)

/-- Function-level unfolding of `piconeFirstR`. -/
theorem piconeFirstR_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    piconeFirstR A p u v = fun x ↦
      matrixGradNorm A u x ^ p -
        matrixGradInner A (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) v x *
          matrixGradNormReal A v x ^ (p - 2) :=
  rfl

/-- Evaluation of `piconeFirstR` at a point. -/
@[simp, grind =]
theorem piconeFirstR_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    piconeFirstR A p u v x =
      matrixGradNorm A u x ^ p -
        matrixGradInner A (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) v x *
          matrixGradNormReal A v x ^ (p - 2) :=
  rfl

/-- Left-hand expanded expression of the first-order `A`-weighted Picone identity:
`|∇u|_A^p - p (|u|/v)^{p-1} |∇v|_A^{p-2} ⟨A ∇|u|, ∇v⟩ + (p-1) (|u|/v)^p |∇v|_A^p`. -/
noncomputable def piconeFirstL
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  matrixGradNorm A u x ^ p -
    p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
      matrixGradInner A (fun y ↦ ‖u y‖) v x +
    (p - 1) * (‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p

/-- Function-level unfolding of `piconeFirstL`. -/
theorem piconeFirstL_def
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    piconeFirstL A p u v = fun x ↦
      matrixGradNorm A u x ^ p -
        p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
          matrixGradInner A (fun y ↦ ‖u y‖) v x +
        (p - 1) * (‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p :=
  rfl

/-- Evaluation of `piconeFirstL` at a point. -/
@[simp, grind =]
theorem piconeFirstL_apply
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℂ) (v : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    piconeFirstL A p u v x =
      matrixGradNorm A u x ^ p -
        p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
          matrixGradInner A (fun y ↦ ‖u y‖) v x +
        (p - 1) * (‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p :=
  rfl

end MatrixGradDefs

section QuadraticHelpers

variable {n : ℕ}

/-- Nonnegativity of `TauCeti.PDE.matrixBilinearForm` on the diagonal for a positive semidefinite
matrix `M`. -/
theorem matrixBilinearForm_self_nonneg {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ TauCeti.PDE.matrixBilinearForm M ξ ξ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply]
  simpa using hM.dotProduct_mulVec_nonneg ξ.ofLp

/-- Symmetry of `TauCeti.PDE.matrixBilinearForm` for a positive semidefinite matrix `M`. -/
theorem matrixBilinearForm_comm_of_posSemidef {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.matrixBilinearForm M ξ η = TauCeti.PDE.matrixBilinearForm M η ξ := by
  have hsymm : M.transpose = M := by simpa [Matrix.IsHermitian] using hM.isHermitian
  rw [← TauCeti.PDE.matrixBilinearForm_transpose_apply, hsymm]

/-- Positivity of `TauCeti.PDE.matrixBilinearForm M ξ ξ` for `ξ ≠ 0` and positive definite `M`. -/
theorem matrixBilinearForm_self_pos_of_ne {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {ξ : EuclideanSpace ℝ (Fin n)} (hξ : ξ ≠ 0) :
    0 < TauCeti.PDE.matrixBilinearForm M ξ ξ := by
  rw [TauCeti.PDE.matrixBilinearForm_apply]
  have hne : ξ.ofLp ≠ 0 := fun h ↦ hξ (by ext i; exact congrFun h i)
  simpa using hM.dotProduct_mulVec_pos hne

/-- If `M` is positive definite and `TauCeti.PDE.matrixBilinearForm M ξ ξ = 0`, then `ξ = 0`. -/
theorem eq_zero_of_matrixBilinearForm_self_eq_zero {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosDef)
    {ξ : EuclideanSpace ℝ (Fin n)} (h : TauCeti.PDE.matrixBilinearForm M ξ ξ = 0) :
    ξ = 0 := by
  by_contra hξ
  exact (matrixBilinearForm_self_pos_of_ne hM hξ).ne' h

/-- Cauchy–Schwarz inequality for `TauCeti.PDE.matrixBilinearForm` when `M` is symmetric positive
semidefinite. -/
theorem matrixBilinearForm_sq_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    TauCeti.PDE.matrixBilinearForm M ξ η ^ 2 ≤
      TauCeti.PDE.matrixBilinearForm M ξ ξ * TauCeti.PDE.matrixBilinearForm M η η := by
  let a : ℝ := TauCeti.PDE.matrixBilinearForm M η η
  let b : ℝ := TauCeti.PDE.matrixBilinearForm M ξ η
  let c : ℝ := TauCeti.PDE.matrixBilinearForm M ξ ξ
  have hquad : ∀ t : ℝ, 0 ≤ a * t ^ 2 + 2 * b * t + c := fun t ↦ by
    have hnn := matrixBilinearForm_self_nonneg hM (ξ + t • η)
    have hcomm : TauCeti.PDE.matrixBilinearForm M η ξ = b :=
      matrixBilinearForm_comm_of_posSemidef hM η ξ
    simp only [map_add, add_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at hnn
    rw [hcomm] at hnn
    dsimp [a, b, c]
    linarith
  have ha0 : 0 ≤ a := matrixBilinearForm_self_nonneg hM η
  rcases eq_or_lt_of_le ha0 with ha_eq | ha_pos
  · have hb0 : b = 0 := by
      by_contra hne
      have ht := hquad (-(c + 1) / (2 * b))
      rw [← ha_eq, zero_mul, zero_add] at ht
      have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hne
      have hsimp : 2 * b * (-(c + 1) / (2 * b)) = -(c + 1) := by field_simp
      rw [hsimp] at ht
      linarith
    change b ^ 2 ≤ c * a
    rw [hb0, ← ha_eq]
    norm_num
  · have ht := hquad (-b / a)
    have hsimp : a * (-b / a) ^ 2 + 2 * b * (-b / a) + c = (a * c - b ^ 2) / a := by
      field_simp
      ring
    rw [hsimp, le_div_iff₀ ha_pos, zero_mul] at ht
    change b ^ 2 ≤ c * a
    linarith

/-- Square-root Cauchy–Schwarz inequality for `TauCeti.PDE.matrixBilinearForm` when `M` is
symmetric positive semidefinite. -/
theorem abs_matrixBilinearForm_le {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef)
    (ξ η : EuclideanSpace ℝ (Fin n)) :
    |TauCeti.PDE.matrixBilinearForm M ξ η| ≤
      Real.sqrt (TauCeti.PDE.matrixBilinearForm M ξ ξ) *
        Real.sqrt (TauCeti.PDE.matrixBilinearForm M η η) := by
  have hsq : |TauCeti.PDE.matrixBilinearForm M ξ η| ^ 2 ≤
      (Real.sqrt (TauCeti.PDE.matrixBilinearForm M ξ ξ) *
        Real.sqrt (TauCeti.PDE.matrixBilinearForm M η η)) ^ 2 := by
    rw [sq_abs, mul_pow, Real.sq_sqrt (matrixBilinearForm_self_nonneg hM ξ),
      Real.sq_sqrt (matrixBilinearForm_self_nonneg hM η)]
    exact matrixBilinearForm_sq_le hM ξ η
  exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Nonnegativity of `matrixGradNormSqReal` for positive semidefinite `A x`. -/
theorem matrixGradNormSqReal_nonneg
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hA : (A x).PosSemidef) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ matrixGradNormSqReal A f x :=
  matrixBilinearForm_self_nonneg hA _

/-- Nonnegativity of `matrixGradNormSq` for positive semidefinite `A x`. -/
theorem matrixGradNormSq_nonneg
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hA : (A x).PosSemidef) (u : EuclideanSpace ℝ (Fin n) → ℂ) :
    0 ≤ matrixGradNormSq A u x :=
  add_nonneg (matrixGradNormSqReal_nonneg hA _) (matrixGradNormSqReal_nonneg hA _)

/-- Nonnegativity of `matrixGradNormReal` everywhere. -/
theorem matrixGradNormReal_nonneg
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ matrixGradNormReal A f x :=
  Real.sqrt_nonneg _

/-- Nonnegativity of `matrixGradNorm` everywhere. -/
theorem matrixGradNorm_nonneg
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ matrixGradNorm A u x :=
  Real.sqrt_nonneg _

/-- Cauchy–Schwarz bound for `matrixGradInner` when `(A x).PosSemidef`. -/
theorem matrixGradInner_le_mul
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hA : (A x).PosSemidef) (f g : EuclideanSpace ℝ (Fin n) → ℝ) :
    matrixGradInner A f g x ≤ matrixGradNormReal A f x * matrixGradNormReal A g x :=
  (le_abs_self _).trans (abs_matrixBilinearForm_le hA (gradient f x) (gradient g x))

/-- For a real function embedded in `ℂ`, `matrixGradNormSq` agrees with `matrixGradNormSqReal`. -/
theorem matrixGradNormSq_ofReal
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixGradNormSq A (fun y ↦ (f y : ℂ)) x = matrixGradNormSqReal A f x := by
  simp [matrixGradNormSq_apply, matrixGradNormSqReal_apply, matrixGradInner_apply, gradient]

/-- For a real function embedded in `ℂ`, `matrixGradNorm` agrees with `matrixGradNormReal`. -/
theorem matrixGradNorm_ofReal
    (A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    matrixGradNorm A (fun y ↦ (f y : ℂ)) x = matrixGradNormReal A f x := by
  simp [matrixGradNorm_apply, matrixGradNormReal_apply]

end QuadraticHelpers

section GradientIdentities

variable {n : ℕ}

private theorem hasGradientAt_of_hasFDerivAt
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : HasFDerivAt f L x) :
    HasGradientAt f ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm L) x :=
  (hasGradientAt_iff_hasFDerivAt).mpr (by simpa using hf)

private theorem gradient_norm_eq
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hu : DifferentiableAt ℝ u x) (hux : u x ≠ 0) :
    gradient (fun y ↦ ‖u y‖) x =
      ((u x).re / ‖u x‖) • gradient (fun y ↦ (u y).re) x +
        ((u x).im / ‖u x‖) • gradient (fun y ↦ (u y).im) x := by
  have hre : DifferentiableAt ℝ (fun y ↦ (u y).re) x := Complex.reCLM.differentiableAt.comp x hu
  have him : DifferentiableAt ℝ (fun y ↦ (u y).im) x := Complex.imCLM.differentiableAt.comp x hu
  have hnorm_sq : (fun y ↦ ‖u y‖ ^ 2) = fun y ↦ (u y).re ^ 2 + (u y).im ^ 2 := by
    ext y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpos : 0 < ‖u x‖ := norm_pos_iff.mpr hux
  have hsqrt_deriv : HasDerivAt Real.sqrt (1 / (2 * ‖u x‖)) (‖u x‖ ^ 2) := by
    have hsq_pos : 0 < ‖u x‖ ^ 2 := sq_pos_of_pos hpos
    simpa [Real.sqrt_sq hpos.le, div_eq_mul_inv] using Real.hasDerivAt_sqrt hsq_pos.ne'
  have hsq_deriv : HasFDerivAt (fun y ↦ ‖u y‖ ^ 2)
      ((2 * (u x).re) • fderiv ℝ (fun y ↦ (u y).re) x +
        (2 * (u x).im) • fderiv ℝ (fun y ↦ (u y).im) x) x := by
    rw [hnorm_sq]
    have h1 : HasFDerivAt (fun y ↦ (u y).re ^ 2)
        ((2 * (u x).re) • fderiv ℝ (fun y ↦ (u y).re) x) x := by
      convert (hre.hasFDerivAt.pow 2) using 1
      ext v
      simp [smul_eq_mul]
    have h2 : HasFDerivAt (fun y ↦ (u y).im ^ 2)
        ((2 * (u x).im) • fderiv ℝ (fun y ↦ (u y).im) x) x := by
      convert (him.hasFDerivAt.pow 2) using 1
      ext v
      simp [smul_eq_mul]
    exact h1.add h2
  have hnorm_deriv : HasFDerivAt (fun y ↦ ‖u y‖)
      ((1 / (2 * ‖u x‖)) • ((2 * (u x).re) • fderiv ℝ (fun y ↦ (u y).re) x +
        (2 * (u x).im) • fderiv ℝ (fun y ↦ (u y).im) x)) x := by
    have hc := hsqrt_deriv.comp_hasFDerivAt x hsq_deriv
    simpa [Function.comp_def, Real.sqrt_sq hpos.le] using hc
  have hgrad := (hasGradientAt_of_hasFDerivAt hnorm_deriv).gradient
  rw [hgrad, map_smul, map_add, map_smul, map_smul, smul_add, smul_smul, smul_smul]
  have hre_g : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (fun y ↦ (u y).re) x) = gradient (fun y ↦ (u y).re) x := rfl
  have him_g : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
      (fderiv ℝ (fun y ↦ (u y).im) x) = gradient (fun y ↦ (u y).im) x := rfl
  rw [hre_g, him_g]
  congr 1 <;> congr 1 <;> field_simp

/-- Exact orthogonal deficit identity comparing `|∇u|_A^2` and `|∇|u||_A^2` when `u x ≠ 0` and
`(A x).PosSemidef`. -/
theorem norm_sq_mul_matrixGradNormSq_sub_eq
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hA : (A x).PosSemidef) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : DifferentiableAt ℝ u x) (hux : u x ≠ 0) :
    ‖u x‖ ^ 2 * matrixGradNormSq A u x -
        ‖u x‖ ^ 2 * matrixGradNormSqReal A (fun y ↦ ‖u y‖) x =
      TauCeti.PDE.matrixBilinearForm (A x)
        ((u x).im • gradient (fun y ↦ (u y).re) x - (u x).re • gradient (fun y ↦ (u y).im) x)
        ((u x).im • gradient (fun y ↦ (u y).re) x - (u x).re • gradient (fun y ↦ (u y).im) x) := by
  let R := fun y ↦ (u y).re
  let I := fun y ↦ (u y).im
  have hnsq : ‖u x‖ ^ 2 = R x ^ 2 + I x ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [R, I]
    ring
  have hgrad := gradient_norm_eq hu hux
  have hcomm := matrixBilinearForm_comm_of_posSemidef hA (gradient I x) (gradient R x)
  have hnorm_ne : ‖u x‖ ≠ 0 := norm_ne_zero_iff.mpr hux
  simp only [matrixGradNormSq_apply, matrixGradNormSqReal_apply, matrixGradInner_apply]
  rw [hgrad]
  simp only [map_add, add_apply, map_sub, sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  rw [hcomm]
  change ‖u x‖ ^ 2 * (TauCeti.PDE.matrixBilinearForm (A x) (gradient R x) (gradient R x) +
      TauCeti.PDE.matrixBilinearForm (A x) (gradient I x) (gradient I x)) -
    ‖u x‖ ^ 2 * _ = _
  rw [hnsq]
  field_simp [hnorm_ne]
  rw [hnsq]
  ring

/-- Diamagnetic-type pointwise inequality `|∇|u||_A ≤ |∇u|_A` at points where `u x ≠ 0` and
`A x` is symmetric positive semidefinite. -/
theorem matrixGradNormReal_norm_le
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hA : (A x).PosSemidef) {u : EuclideanSpace ℝ (Fin n) → ℂ}
    (hu : DifferentiableAt ℝ u x) (hux : u x ≠ 0) :
    matrixGradNormReal A (fun y ↦ ‖u y‖) x ≤ matrixGradNorm A u x := by
  have hpos : 0 < ‖u x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hux)
  have hdiff : 0 ≤ TauCeti.PDE.matrixBilinearForm (A x)
      ((u x).im • gradient (fun y ↦ (u y).re) x - (u x).re • gradient (fun y ↦ (u y).im) x)
      ((u x).im • gradient (fun y ↦ (u y).re) x - (u x).re • gradient (fun y ↦ (u y).im) x) :=
    matrixBilinearForm_self_nonneg hA _
  rw [← norm_sq_mul_matrixGradNormSq_sub_eq hA hu hux] at hdiff
  have hsq_le : matrixGradNormSqReal A (fun y ↦ ‖u y‖) x ≤ matrixGradNormSq A u x :=
    le_of_mul_le_mul_left (by linarith) hpos
  exact Real.sqrt_le_sqrt hsq_le

/-- `C^1` regularity of `y ↦ ‖u y‖ ^ p` on an open set `s` whenever `1 < p` and `u` is `C^1` on
`s` (without nonvanishing assumptions on `u`), together with vanishing of its Fréchet derivative at
points where `u x = 0`. -/
theorem contDiffOn_norm_rpow {p : ℝ} (hp : 1 < p) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {u : E → F}
    {s : Set E} (hs : IsOpen s) (hu : ContDiffOn ℝ 1 u s) :
    ContDiffOn ℝ 1 (fun y ↦ ‖u y‖ ^ p) s ∧
      ∀ x ∈ s, u x = 0 → fderiv ℝ (fun y ↦ ‖u y‖ ^ p) x = 0 := by
  let g : E → E →L[ℝ] ℝ := fun y ↦
    if ‖u y‖ = 0 then 0
    else (p * ‖u y‖ ^ (p - 2)) • (innerSL ℝ (u y)).comp (fderiv ℝ u y)
  have hu_diff : ∀ y ∈ s, DifferentiableAt ℝ u y := fun y hy ↦
    (hu.differentiableOn one_ne_zero y hy).differentiableAt (hs.mem_nhds hy)
  have hg_fderiv : ∀ y ∈ s, HasFDerivAt (fun z ↦ ‖u z‖ ^ p) (g y) y := fun y hy ↦ by
    by_cases huy : ‖u y‖ = 0
    · have huy0 : u y = 0 := norm_eq_zero.mp huy
      have hdiff_y : DifferentiableAt ℝ u y := hu_diff y hy
      have hlip : ∃ C > 0, ∀ᶠ z in 𝓝 y, ‖u z‖ ≤ C * ‖z - y‖ := by
        refine ⟨‖fderiv ℝ u y‖ + 1, by positivity, ?_⟩
        have hlittle := hdiff_y.hasFDerivAt.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2)
        filter_upwards [hlittle] with z hz
        rw [huy0, sub_zero] at hz
        have htri : ‖u z‖ ≤ ‖u z - fderiv ℝ u y (z - y)‖ + ‖fderiv ℝ u y (z - y)‖ := by
          calc ‖u z‖ = ‖(u z - fderiv ℝ u y (z - y)) + fderiv ℝ u y (z - y)‖ := by abel_nf
            _ ≤ _ := norm_add_le _ _
        have hle1 : ‖fderiv ℝ u y (z - y)‖ ≤ ‖fderiv ℝ u y‖ * ‖z - y‖ :=
          (fderiv ℝ u y).le_opNorm _
        nlinarith [norm_nonneg (z - y)]
      obtain ⟨C, hC_pos, hC_ev⟩ := hlip
      have hlittle : (fun z ↦ ‖u z‖ ^ p - ‖u y‖ ^ p - (0 : E →L[ℝ] ℝ) (z - y)) =o[𝓝 y]
          fun z ↦ z - y := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
        let δ : ℝ := (c / C ^ p) ^ (1 / (p - 1))
        have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hc (Real.rpow_pos_of_pos hC_pos p)) _
        have hball : ∀ᶠ z in 𝓝 y, ‖z - y‖ ≤ δ := by
          filter_upwards [Metric.closedBall_mem_nhds y hδ_pos] with z hz
          simpa [Metric.mem_closedBall, dist_eq_norm] using hz
        filter_upwards [hC_ev, hball] with z hzu hzd
        have hpow_le : ‖u z‖ ^ p ≤ C ^ p * ‖z - y‖ ^ p := by
          calc ‖u z‖ ^ p ≤ (C * ‖z - y‖) ^ p :=
                Real.rpow_le_rpow (norm_nonneg _) hzu (zero_le_one.trans hp.le)
            _ = C ^ p * ‖z - y‖ ^ p := Real.mul_rpow hC_pos.le (norm_nonneg _)
        have hp_split : ‖z - y‖ ^ p = ‖z - y‖ ^ (p - 1) * ‖z - y‖ := by
          by_cases hz : z - y = 0
          · simp [hz, Real.zero_rpow (zero_lt_one.trans hp).ne']
          · rw [← Real.rpow_add_one (norm_pos_iff.mpr hz).ne' (p - 1)]
            congr 1
            ring
        have hpm_le : ‖z - y‖ ^ (p - 1) ≤ c / C ^ p := by
          calc ‖z - y‖ ^ (p - 1) ≤ δ ^ (p - 1) :=
                Real.rpow_le_rpow (norm_nonneg _) hzd hp1_pos.le
            _ = (c / C ^ p) ^ ((1 / (p - 1)) * (p - 1)) :=
                (Real.rpow_mul (div_pos hc (Real.rpow_pos_of_pos hC_pos p)).le _ _).symm
            _ = c / C ^ p := by
                have hpne : p - 1 ≠ 0 := hp1_pos.ne'
                rw [one_div_mul_cancel hpne, Real.rpow_one]
        have hnorm_lhs : ‖‖u z‖ ^ p - ‖u y‖ ^ p - (0 : E →L[ℝ] ℝ) (z - y)‖ = ‖u z‖ ^ p := by
          simp [huy, Real.zero_rpow (zero_lt_one.trans hp).ne',
            Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg (u z)) p)]
        rw [hnorm_lhs]
        calc ‖u z‖ ^ p ≤ C ^ p * ‖z - y‖ ^ p := hpow_le
          _ = C ^ p * ‖z - y‖ ^ (p - 1) * ‖z - y‖ := by rw [hp_split]; ring
          _ ≤ C ^ p * (c / C ^ p) * ‖z - y‖ := by gcongr
          _ = c * ‖z - y‖ := by
              have hCne : C ^ p ≠ 0 := (Real.rpow_pos_of_pos hC_pos p).ne'
              field_simp
      have hg0 : g y = 0 := by simp [g, huy]
      rw [hg0, hasFDerivAt_iff_isLittleO_nhds_zero]
      rw [Asymptotics.isLittleO_iff] at hlittle ⊢
      intro c hc
      have h0 : Tendsto (fun h ↦ y + h) (𝓝 0) (𝓝 y) := by
        simpa [add_zero] using ((continuous_const_add y).continuousAt (x := 0)).tendsto
      have hsub := h0.eventually (hlittle hc)
      filter_upwards [hsub] with h hh
      simpa [add_sub_cancel_left] using hh
    · have hsq_pos : 0 < ‖u y‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm huy))
      have hcomp := (Real.hasDerivAt_rpow_const (p := p / 2)
        (Or.inl hsq_pos.ne')).comp_hasFDerivAt y ((hu_diff y hy).hasFDerivAt.norm_sq)
      have heq : ((fun t : ℝ ↦ t ^ (p / 2)) ∘ fun z ↦ ‖u z‖ ^ 2) = fun z ↦ ‖u z‖ ^ p := by
        ext z
        simp only [Function.comp_apply]
        rw [← Real.rpow_natCast ‖u z‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [heq] at hcomp
      refine hcomp.congr_fderiv ?_
      have hg_val : g y = (p * ‖u y‖ ^ (p - 2)) • (innerSL ℝ (u y)).comp (fderiv ℝ u y) := by
        simp [g, huy]
      rw [hg_val]
      ext v
      simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, nsmul_eq_mul,
        smul_eq_mul, Nat.cast_ofNat]
      have hpow : (‖u y‖ ^ 2) ^ (p / 2 - 1) = ‖u y‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast ‖u y‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [hpow]; ring
  have hg_cont : ContinuousOn g s := by
    have hu_cont : ContinuousOn u s := hu.continuousOn
    have hfd_cont : ContinuousOn (fderiv ℝ u) s := hu.continuousOn_fderiv_of_isOpen hs le_rfl
    intro y hy
    by_cases huy : ‖u y‖ = 0
    · have hnorm_g : ∀ z, ‖g z‖ ≤ p * ‖u z‖ ^ (p - 1) * ‖fderiv ℝ u z‖ := fun z ↦ by
        by_cases huz : ‖u z‖ = 0
        · simp [g, huz, Real.zero_rpow (sub_pos.mpr hp).ne']
        · have hgz : g z = (p * ‖u z‖ ^ (p - 2)) • (innerSL ℝ (u z)).comp (fderiv ℝ u z) := by
            simp [g, huz]
          rw [hgz, norm_smul, Real.norm_of_nonneg
            (mul_nonneg (zero_le_one.trans hp.le) (Real.rpow_nonneg (norm_nonneg _) _))]
          have hin : ‖innerSL ℝ (u z)‖ ≤ ‖u z‖ :=
            ((innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).le_opNorm (u z)).trans
              (mul_le_of_le_one_left (norm_nonneg (u z)) (norm_innerSL_le ℝ (E := F)))
          have hop : ‖(innerSL ℝ (u z)).comp (fderiv ℝ u z)‖ ≤ ‖u z‖ * ‖fderiv ℝ u z‖ :=
            ((innerSL ℝ (u z)).opNorm_comp_le _).trans
              (mul_le_mul_of_nonneg_right hin (norm_nonneg _))
          have hpow1 : ‖u z‖ ^ (p - 2) * ‖u z‖ = ‖u z‖ ^ (p - 1) := by
            rw [← Real.rpow_add_one huz (p - 2)]; congr 1; ring
          calc p * ‖u z‖ ^ (p - 2) * ‖(innerSL ℝ (u z)).comp (fderiv ℝ u z)‖
              ≤ p * ‖u z‖ ^ (p - 2) * (‖u z‖ * ‖fderiv ℝ u z‖) := by gcongr
            _ = p * (‖u z‖ ^ (p - 2) * ‖u z‖) * ‖fderiv ℝ u z‖ := by ring
            _ = p * ‖u z‖ ^ (p - 1) * ‖fderiv ℝ u z‖ := by rw [hpow1]
      have hbound_cont : ContinuousWithinAt (fun z ↦ p * ‖u z‖ ^ (p - 1) * ‖fderiv ℝ u z‖) s y := by
        refine (continuousWithinAt_const.mul ?_).mul (hfd_cont y hy).norm
        exact (Real.continuousAt_rpow_const _ _
          (Or.inr (sub_pos.mpr hp).le)).comp_continuousWithinAt (hu_cont y hy).norm
      have hbound_tend : Tendsto (fun z ↦ p * ‖u z‖ ^ (p - 1) * ‖fderiv ℝ u z‖) (𝓝[s] y) (𝓝 0) := by
        simpa [huy, Real.zero_rpow (sub_pos.mpr hp).ne'] using hbound_cont.tendsto
      have hgy : g y = 0 := by simp [g, huy]
      rw [ContinuousWithinAt, hgy, tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound_tend
        (fun _ ↦ norm_nonneg _) hnorm_g
    · have hne_ev : ∀ᶠ z in 𝓝[s] y, ‖u z‖ ≠ 0 :=
        nhdsWithin_le_nhds
          (((hu_cont y hy).norm.continuousAt (hs.mem_nhds hy)).eventually_ne huy)
      have hgnz_cont : ContinuousWithinAt
          (fun z ↦ (p * ‖u z‖ ^ (p - 2)) • (innerSL ℝ (u z)).comp (fderiv ℝ u z)) s y := by
        have hnorm_cont : ContinuousWithinAt (fun z ↦ ‖u z‖) s y := (hu_cont y hy).norm
        have hsc : ContinuousWithinAt (fun z ↦ p * ‖u z‖ ^ (p - 2)) s y :=
          continuousWithinAt_const.mul
            ((Real.continuousAt_rpow_const _ _ (Or.inl huy)).tendsto.comp hnorm_cont)
        have h1 : ContinuousWithinAt (fun z ↦ innerSL ℝ (u z)) s y :=
          (innerSL ℝ : F →L[ℝ] F →L[ℝ] ℝ).continuous.continuousAt.comp_continuousWithinAt
            (hu_cont y hy)
        have hcomp : Continuous (fun q : (F →L[ℝ] ℝ) × (E →L[ℝ] F) ↦ q.1.comp q.2) :=
          (ContinuousLinearMap.compL ℝ E F ℝ).isBoundedBilinearMap.continuous
        exact hsc.smul (hcomp.continuousAt.comp_continuousWithinAt (h1.prodMk (hfd_cont y hy)))
      exact hgnz_cont.congr_of_eventuallyEq
        (hne_ev.mono fun z hz ↦ by simp [g, hz]) (by simp [g, huy])
  have hdiff_on : DifferentiableOn ℝ (fun y ↦ ‖u y‖ ^ p) s := fun y hy ↦
    (hg_fderiv y hy).differentiableAt.differentiableWithinAt
  have hfw_eq : Set.EqOn (fderivWithin ℝ (fun y ↦ ‖u y‖ ^ p) s) g s := fun y hy ↦ by
    rw [((hg_fderiv y hy).hasFDerivWithinAt).fderivWithin (hs.uniqueDiffWithinAt hy)]
  refine ⟨?_, fun x hx hux ↦ ?_⟩
  · rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 from rfl,
      contDiffOn_succ_iff_fderivWithin hs.uniqueDiffOn]
    refine ⟨hdiff_on, by simp, ?_⟩
    change ContDiffOn ℝ 0 (fderivWithin ℝ (fun y ↦ ‖u y‖ ^ p) s) s
    rw [contDiffOn_zero]
    exact hg_cont.congr hfw_eq
  · rw [(hg_fderiv x hx).fderiv]
    simp [g, hux]

end GradientIdentities

section FirstOrderPicone

variable {n : ℕ}

private theorem young_ineq_eq_iff {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 1 < p) :
    0 ≤ a ^ p - p * a * b ^ (p - 1) + (p - 1) * b ^ p ∧
      (a ^ p - p * a * b ^ (p - 1) + (p - 1) * b ^ p = 0 ↔ a = b) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hineq : 0 ≤ a ^ p - p * a * b ^ (p - 1) + (p - 1) * b ^ p := by
    let q : ℝ := p / (p - 1)
    have hpq : p.HolderConjugate q := by
      rw [Real.holderConjugate_iff]
      refine ⟨hp, ?_⟩
      dsimp [q]; field_simp; ring
    have hy := Real.young_inequality_of_nonneg ha (Real.rpow_nonneg hb (p - 1)) hpq
    have hmul : (b ^ (p - 1)) ^ q = b ^ p := by
      rw [← Real.rpow_mul hb]; congr 1; dsimp [q]; field_simp
    rw [hmul] at hy
    have hy' := mul_le_mul_of_nonneg_left hy hp0.le
    have hdivq : p * (b ^ p / q) = (p - 1) * b ^ p := by dsimp [q]; field_simp
    have hdivp : p * (a ^ p / p) = a ^ p := by field_simp
    rw [mul_add, hdivp, hdivq] at hy'
    linarith
  refine ⟨hineq, ⟨fun heq ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hne
    let f : ℝ → ℝ := fun t ↦ t ^ p - p * b ^ (p - 1) * t + (p - 1) * b ^ p
    have hf_cont : Continuous f := by
      dsimp [f]
      exact ((continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).sub
        (continuous_const.mul continuous_id)).add continuous_const
    have hf_deriv : ∀ t > 0, HasDerivAt f (p * (t ^ (p - 1) - b ^ (p - 1))) t := fun t ht ↦ by
      have hd1 := Real.hasDerivAt_rpow_const (x := t) (p := p) (Or.inl ht.ne')
      have hd2 := (hasDerivAt_id t).const_mul (p * b ^ (p - 1))
      simpa [f, mul_sub] using (hd1.sub hd2).add_const ((p - 1) * b ^ p)
    have hfb : f b = 0 := by
      dsimp [f]
      have hbp : b * b ^ (p - 1) = b ^ p := by
        rcases eq_or_lt_of_le hb with rfl | hb_pos
        · simp [Real.zero_rpow hp0.ne']
        · rw [mul_comm, ← Real.rpow_add_one hb_pos.ne' (p - 1)]; congr 1; ring
      rw [show p * b ^ (p - 1) * b = p * (b * b ^ (p - 1)) by ring, hbp]; ring
    have hfa : f a = 0 := by simpa [f, mul_comm, mul_left_comm, mul_assoc] using heq
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, ⟨hac, hcb⟩, hc⟩ := exists_hasDerivAt_eq_slope f _ hlt hf_cont.continuousOn
        fun t ht ↦ hf_deriv t (ha.trans_lt ht.1)
      have hc_val : p * (c ^ (p - 1) - b ^ (p - 1)) = 0 := by
        rw [hfa, hfb, sub_zero, zero_div] at hc
        exact hc
      have hcp : c ^ (p - 1) = b ^ (p - 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hc_val).resolve_left hp0.ne')
      exact (Real.rpow_lt_rpow (ha.trans_lt hac).le hcb hp1).ne hcp
    · obtain ⟨c, ⟨hbc, hca⟩, hc⟩ := exists_hasDerivAt_eq_slope f _ hgt hf_cont.continuousOn
        fun t ht ↦ hf_deriv t (hb.trans_lt ht.1)
      have hc_val : p * (c ^ (p - 1) - b ^ (p - 1)) = 0 := by
        rw [hfa, hfb, sub_zero, zero_div] at hc
        exact hc
      have hcp : c ^ (p - 1) = b ^ (p - 1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp hc_val).resolve_left hp0.ne')
      exact (Real.rpow_lt_rpow hb hbc hp1).ne' hcp
  · rw [h]
    have hbp : b * b ^ (p - 1) = b ^ p := by
      rcases eq_or_lt_of_le hb with rfl | hb_pos
      · simp [Real.zero_rpow hp0.ne']
      · rw [mul_comm, ← Real.rpow_add_one hb_pos.ne' (p - 1)]; congr 1; ring
    rw [show p * b * b ^ (p - 1) = p * (b * b ^ (p - 1)) by ring, hbp]; ring

private lemma rpow_sq_mul_rpow_sub_two {r p : ℝ} (hr : 0 ≤ r) (hp : 1 < p) :
    r * Real.sqrt r ^ (p - 2) = Real.sqrt r ^ p := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · have hs_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    calc r * Real.sqrt r ^ (p - 2)
        = Real.sqrt r ^ (2 : ℝ) * Real.sqrt r ^ (p - 2) := by
          rw [Real.rpow_two, Real.sq_sqrt hr]
      _ = Real.sqrt r ^ (2 + (p - 2)) := (Real.rpow_add hs_pos _ _).symm
      _ = Real.sqrt r ^ p := by ring_nf

/-- First-order `A`-weighted Picone identity: at any point `x` where `(A x).PosSemidef`,
`u` is differentiable with `u x ≠ 0`, and `v` is differentiable with `0 < v x`,
`piconeFirstR A p u v x = piconeFirstL A p u v x` for `1 < p`. -/
theorem piconeFirstR_eq_piconeFirstL
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : (A x).PosSemidef)
    (hu : DifferentiableAt ℝ u x) (hux : u x ≠ 0)
    (hv : DifferentiableAt ℝ v x) (hvx : 0 < v x) :
    piconeFirstR A p u v x = piconeFirstL A p u v x := by
  have hun : DifferentiableAt ℝ (fun y ↦ ‖u y‖) x := hu.norm ℝ hux
  have hup_pos : 0 < ‖u x‖ := norm_pos_iff.mpr hux
  have hnum : HasFDerivAt (fun y ↦ ‖u y‖ ^ p)
      ((p * ‖u x‖ ^ (p - 1)) • fderiv ℝ (fun y ↦ ‖u y‖) x) x := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_rpow_const (p := p) (Or.inl hup_pos.ne')).comp_hasFDerivAt x hun.hasFDerivAt
  have hden : HasFDerivAt (fun y ↦ v y ^ (-(p - 1)))
      ((-(p - 1) * v x ^ (-p)) • fderiv ℝ v x) x := by
    have h := (Real.hasDerivAt_rpow_const (p := -(p - 1))
      (Or.inl hvx.ne')).comp_hasFDerivAt x hv.hasFDerivAt
    rwa [show -(p - 1) - 1 = -p by ring] at h
  have hprod : HasFDerivAt (fun y ↦ ‖u y‖ ^ p * v y ^ (-(p - 1)))
      ((‖u x‖ ^ p) • ((-(p - 1) * v x ^ (-p)) • fderiv ℝ v x) +
        (v x ^ (-(p - 1))) • ((p * ‖u x‖ ^ (p - 1)) • fderiv ℝ (fun y ↦ ‖u y‖) x)) x :=
    hnum.mul hden
  have hcongr : (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) =ᶠ[𝓝 x]
      fun y ↦ ‖u y‖ ^ p * v y ^ (-(p - 1)) := by
    filter_upwards [hv.continuousAt.eventually (isOpen_Ioi.mem_nhds hvx)] with y hy
    rw [Real.rpow_neg hy.le, div_eq_mul_inv]
  have hquot : HasFDerivAt (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1))
      ((p * (‖u x‖ / v x) ^ (p - 1)) • fderiv ℝ (fun y ↦ ‖u y‖) x -
        ((p - 1) * (‖u x‖ / v x) ^ p) • fderiv ℝ v x) x := by
    refine (hprod.congr_of_eventuallyEq hcongr).congr_fderiv ?_
    ext w
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    rw [Real.div_rpow hup_pos.le hvx.le, Real.div_rpow hup_pos.le hvx.le,
      Real.rpow_neg hvx.le (p - 1), Real.rpow_neg hvx.le p]
    have hvp : v x ^ p = v x ^ (p - 1) * v x := by
      rw [← Real.rpow_add_one hvx.ne']; ring_nf
    have hvne : v x ≠ 0 := hvx.ne'
    have hvpow : v x ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos hvx _).ne'
    have hvpowp : v x ^ p ≠ 0 := (Real.rpow_pos_of_pos hvx _).ne'
    rw [hvp] at hvpowp ⊢
    field_simp; ring
  have hgrad : gradient (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x =
      (p * (‖u x‖ / v x) ^ (p - 1)) • gradient (fun y ↦ ‖u y‖) x -
        ((p - 1) * (‖u x‖ / v x) ^ p) • gradient v x := by
    rw [(hasGradientAt_of_hasFDerivAt hquot).gradient, map_sub, map_smul, map_smul]; rfl
  simp only [piconeFirstR_apply, piconeFirstL_apply, matrixGradInner_apply]
  rw [hgrad, map_sub, sub_apply, map_smul, smul_apply, map_smul, smul_apply,
    smul_eq_mul, smul_eq_mul]
  change matrixGradNorm A u x ^ p -
      (p * (‖u x‖ / v x) ^ (p - 1) * matrixGradInner A (fun y ↦ ‖u y‖) v x -
        (p - 1) * (‖u x‖ / v x) ^ p * matrixGradNormSqReal A v x) *
        matrixGradNormReal A v x ^ (p - 2) =
      matrixGradNorm A u x ^ p -
        p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
          matrixGradInner A (fun y ↦ ‖u y‖) v x +
        (p - 1) * (‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p
  have hvv : matrixGradNormSqReal A v x * matrixGradNormReal A v x ^ (p - 2) =
      matrixGradNormReal A v x ^ p := by
    rw [matrixGradNormReal_apply]
    exact rpow_sq_mul_rpow_sub_two (matrixGradNormSqReal_nonneg hA v) hp
  calc matrixGradNorm A u x ^ p -
        (p * (‖u x‖ / v x) ^ (p - 1) * matrixGradInner A (fun y ↦ ‖u y‖) v x -
          (p - 1) * (‖u x‖ / v x) ^ p * matrixGradNormSqReal A v x) *
          matrixGradNormReal A v x ^ (p - 2)
      = matrixGradNorm A u x ^ p -
          p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
            matrixGradInner A (fun y ↦ ‖u y‖) v x +
          (p - 1) * (‖u x‖ / v x) ^ p *
            (matrixGradNormSqReal A v x * matrixGradNormReal A v x ^ (p - 2)) := by ring
    _ = _ := by rw [hvv]

private lemma gradient_rpow_norm_div_eq_zero_of_eq_zero
    {p : ℝ} (hp : 1 < p) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 1 u Ω) (hv : DifferentiableAt ℝ v x)
    (hx : x ∈ Ω) (hux : u x = 0) (hvx : 0 < v x) :
    gradient (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x = 0 := by
  have hq := contDiffOn_norm_rpow hp hΩ hu
  have hnum_diff : DifferentiableAt ℝ (fun y ↦ ‖u y‖ ^ p) x :=
    (hq.1.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  have hden_diff : DifferentiableAt ℝ (fun y ↦ (v y ^ (p - 1))⁻¹) x :=
    (hasFDerivAt_inv' (𝕜 := ℝ) (R := ℝ) (Real.rpow_pos_of_pos hvx _).ne').comp x
      ((Real.differentiableAt_rpow_const_of_ne (p - 1) hvx.ne').comp x hv).hasFDerivAt
      |>.differentiableAt
  have hf_quot : fderiv ℝ (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x = 0 := by
    have hdiv := hnum_diff.hasFDerivAt.fun_mul hden_diff.hasFDerivAt
    have heq : (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) =
        fun y ↦ ‖u y‖ ^ p * (v y ^ (p - 1))⁻¹ := by
      ext y; rw [div_eq_mul_inv]
    rw [heq, hdiv.fderiv, hq.2 x hx hux, hux, norm_zero,
      Real.zero_rpow (zero_lt_one.trans hp).ne']
    simp
  simp [gradient, hf_quot]

private lemma gradient_eq_zero_of_matrixGradNorm_eq_zero
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {x : EuclideanSpace ℝ (Fin n)}
    (hA : (A x).PosDef) (hgn : matrixGradNorm A u x = 0) :
    gradient (fun y ↦ (u y).re) x = 0 ∧ gradient (fun y ↦ (u y).im) x = 0 := by
  have hAx_psd := hA.posSemidef
  have hgsq : matrixGradNormSq A u x = 0 := by
    have h := congrArg (· ^ 2) hgn
    rw [matrixGradNorm_apply, Real.sq_sqrt (matrixGradNormSq_nonneg hAx_psd u),
      zero_pow two_ne_zero] at h
    exact h
  have hr0 := matrixGradNormSqReal_nonneg hAx_psd (fun y ↦ (u y).re)
  have hi0 := matrixGradNormSqReal_nonneg hAx_psd (fun y ↦ (u y).im)
  rw [matrixGradNormSq_apply] at hgsq
  have hre_sq : matrixGradNormSqReal A (fun y ↦ (u y).re) x = 0 := by linarith
  have him_sq : matrixGradNormSqReal A (fun y ↦ (u y).im) x = 0 := by linarith
  exact ⟨eq_zero_of_matrixBilinearForm_self_eq_zero hA hre_sq,
    eq_zero_of_matrixBilinearForm_self_eq_zero hA him_sq⟩

private lemma piconeFirst_cross_term_le
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : (A x).PosSemidef)
    (hu : DifferentiableAt ℝ u x) (hux : u x ≠ 0) (hvx : 0 < v x) :
    p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
        matrixGradInner A (fun y ↦ ‖u y‖) v x ≤
      p * matrixGradNorm A u x * ((‖u x‖ / v x) * matrixGradNormReal A v x) ^ (p - 1) := by
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hr : 0 ≤ ‖u x‖ / v x := div_nonneg (norm_nonneg _) hvx.le
  have hgrad_v_nn : 0 ≤ matrixGradNormReal A v x := matrixGradNormReal_nonneg A v x
  have hgrad_abs_le : matrixGradNormReal A (fun y ↦ ‖u y‖) x ≤ matrixGradNorm A u x :=
    matrixGradNormReal_norm_le hA hu hux
  have hcs : matrixGradInner A (fun y ↦ ‖u y‖) v x ≤
      matrixGradNormReal A (fun y ↦ ‖u y‖) x * matrixGradNormReal A v x :=
    matrixGradInner_le_mul hA _ v
  have hcs_u : matrixGradInner A (fun y ↦ ‖u y‖) v x ≤
      matrixGradNorm A u x * matrixGradNormReal A v x :=
    hcs.trans (mul_le_mul_of_nonneg_right hgrad_abs_le hgrad_v_nn)
  have hcoef_nn : 0 ≤ p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) :=
    mul_nonneg (mul_nonneg hp0 (Real.rpow_nonneg hr _)) (Real.rpow_nonneg hgrad_v_nn _)
  rw [Real.mul_rpow hr hgrad_v_nn]
  have hpow : matrixGradNormReal A v x ^ (p - 2) * matrixGradNormReal A v x =
      matrixGradNormReal A v x ^ (p - 1) := by
    rcases eq_or_lt_of_le hgrad_v_nn with h0 | hpos
    · rw [← h0, Real.zero_rpow (sub_pos.mpr hp).ne', mul_zero]
    · rw [← Real.rpow_add_one hpos.ne' (p - 2)]; congr 1; ring
  calc p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
        matrixGradInner A (fun y ↦ ‖u y‖) v x
      ≤ p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
          (matrixGradNorm A u x * matrixGradNormReal A v x) :=
        mul_le_mul_of_nonneg_left hcs_u hcoef_nn
    _ = p * matrixGradNorm A u x * (‖u x‖ / v x) ^ (p - 1) *
          (matrixGradNormReal A v x ^ (p - 2) * matrixGradNormReal A v x) := by ring
    _ = p * matrixGradNorm A u x * ((‖u x‖ / v x) ^ (p - 1) *
          matrixGradNormReal A v x ^ (p - 1)) := by rw [hpow]; ring

private lemma grad_component_eq_of_linear_system
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {gR gI gV : E} {a b d v : ℝ} (hnsq : a ^ 2 + b ^ 2 = d) (hd : d ≠ 0)
    (hsum : a • gR + b • gI = (d / v) • gV) (hphase : b • gR - a • gI = 0) :
    gR = (a / v) • gV ∧ gI = (b / v) • gV := by
  have h1 : d • gR = ((a * d) / v) • gV := by
    calc d • gR = (a ^ 2 + b ^ 2) • gR := by rw [hnsq]
      _ = a • (a • gR + b • gI) + b • (b • gR - a • gI) := by
          rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]; module
      _ = a • ((d / v) • gV) + b • (0 : E) := by rw [hsum, hphase]
      _ = ((a * d) / v) • gV := by rw [smul_zero, add_zero, smul_smul]; congr 1; ring
  have h2 : d • gI = ((b * d) / v) • gV := by
    calc d • gI = (a ^ 2 + b ^ 2) • gI := by rw [hnsq]
      _ = b • (a • gR + b • gI) - a • (b • gR - a • gI) := by
          rw [smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]; module
      _ = b • ((d / v) • gV) - a • (0 : E) := by rw [hsum, hphase]
      _ = ((b * d) / v) • gV := by rw [smul_zero, sub_zero, smul_smul]; congr 1; ring
  constructor
  · calc gR = d⁻¹ • (d • gR) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
      _ = d⁻¹ • (((a * d) / v) • gV) := by rw [h1]
      _ = (a / v) • gV := by rw [smul_smul]; congr 1; field_simp
  · calc gI = d⁻¹ • (d • gI) := by rw [smul_smul, inv_mul_cancel₀ hd, one_smul]
      _ = d⁻¹ • (((b * d) / v) • gV) := by rw [h2]
      _ = (b / v) • gV := by rw [smul_smul]; congr 1; field_simp

private lemma isOpen_pred_of_fderiv_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) {f : E → F} (hf : DifferentiableOn ℝ f Ω)
    (hf' : ∀ x ∈ Ω, fderiv ℝ f x = 0) (P : F → Prop) :
    IsOpen {z ∈ Ω | P (f z)} := by
  rw [isOpen_iff_mem_nhds]
  intro z hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ z hz.1
  refine Filter.mem_of_superset (Metric.ball_mem_nhds z hr) fun w hw ↦ ?_
  have hfw : ∀ q ∈ Metric.ball z r, fderivWithin ℝ f (Metric.ball z r) q = 0 := fun q hq ↦ by
    have hd : DifferentiableAt ℝ f q :=
      (hf q (hball hq)).differentiableAt (hΩ.mem_nhds (hball hq))
    rw [hd.hasFDerivAt.hasFDerivWithinAt.fderivWithin (Metric.isOpen_ball.uniqueDiffWithinAt hq),
      hf' q (hball hq)]
  have heq : f w = f z := (convex_ball z r).is_const_of_fderivWithin_eq_zero
    (hf.mono hball) hfw hw (Metric.mem_ball_self hr)
  exact ⟨hball hw, heq ▸ hz.2⟩

/-- Pointwise nonnegativity of `piconeFirstL` when `(A x).PosSemidef`, `1 < p`, `u` is
differentiable at `x` with `u x ≠ 0`, and `0 < v x`. -/
theorem piconeFirstL_nonneg
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hA : (A x).PosSemidef)
    (hu : DifferentiableAt ℝ u x) (hux : u x ≠ 0) (hvx : 0 < v x) :
    0 ≤ piconeFirstL A p u v x := by
  have hr : 0 ≤ ‖u x‖ / v x := div_nonneg (norm_nonneg _) hvx.le
  have hgrad_v_nn : 0 ≤ matrixGradNormReal A v x := matrixGradNormReal_nonneg A v x
  have hterm := piconeFirst_cross_term_le hp hA hu hux hvx
  have hy := (young_ineq_eq_iff (matrixGradNorm_nonneg A u x)
    (mul_nonneg hr hgrad_v_nn) hp).1
  rw [Real.mul_rpow hr hgrad_v_nn, Real.mul_rpow hr hgrad_v_nn] at hy
  rw [Real.mul_rpow hr hgrad_v_nn] at hterm
  have hmul : (p - 1) * ((‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p) =
      (p - 1) * (‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p := by ring
  have hmul2 : p * matrixGradNorm A u x *
      ((‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 1)) =
      p * matrixGradNorm A u x * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 1) := by
    ring
  rw [piconeFirstL_apply]
  linarith [hy, hterm, hmul, hmul2]

/-- Pointwise nonnegativity of `piconeFirstR A p u v x` everywhere on an open set `Ω` when
`1 < p`, `A x` is positive semidefinite, `u` is `C^1` on `Ω` (without assuming `u x ≠ 0`), and
`v` is differentiable and positive at `x`. -/
theorem piconeFirstR_nonneg
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hu : ContDiffOn ℝ 1 u Ω) (hv : DifferentiableAt ℝ v x)
    (hx : x ∈ Ω) (hA : (A x).PosSemidef) (hvx : 0 < v x) :
    0 ≤ piconeFirstR A p u v x := by
  by_cases hux : u x = 0
  · have hgrad_quot := gradient_rpow_norm_div_eq_zero_of_eq_zero hp hΩ hu hv hx hux hvx
    rw [piconeFirstR_apply, matrixGradInner_apply, hgrad_quot, map_zero,
      zero_apply, zero_mul, sub_zero]
    exact Real.rpow_nonneg (matrixGradNorm_nonneg A u x) p
  · have hud : DifferentiableAt ℝ u x :=
      (hu.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
    rw [piconeFirstR_eq_piconeFirstL hp hA hud hux hv hvx]
    exact piconeFirstL_nonneg hp hA hud hux hvx

private theorem gradient_div_eq_zero_of_picone_eq_zero
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hA : ∀ x ∈ Ω, (A x).PosDef) (hv_pos : ∀ x ∈ Ω, 0 < v x)
    (hpic : ∀ x ∈ Ω, piconeFirstR A p u v x = 0) :
    ∀ x ∈ Ω, fderiv ℝ (fun y ↦ u y / (v y : ℂ)) x = 0 := by
  intro x hx
  have hud := (hu.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  have hvd := (hv.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
  have hAx_pd : (A x).PosDef := hA x hx
  have hAx_psd : (A x).PosSemidef := hAx_pd.posSemidef
  have hvx_pos : 0 < v x := hv_pos x hx
  have hinv_real : HasFDerivAt (fun y ↦ (v y)⁻¹)
      ((-(v x ^ 2)⁻¹) • fderiv ℝ v x) x :=
    ((hasFDerivAt_inv hvx_pos.ne').comp x hvd.hasFDerivAt).congr_fderiv (by
      ext w; simp [smul_eq_mul, mul_comm])
  have hinv_diff : HasFDerivAt (fun y ↦ (v y : ℂ)⁻¹)
      (Complex.ofRealCLM.comp ((-(v x ^ 2)⁻¹) • fderiv ℝ v x)) x := by
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Complex.ofReal_inv] using
      Complex.ofRealCLM.hasFDerivAt.comp x hinv_real
  have hdiv_eq : (fun y ↦ u y / (v y : ℂ)) = fun y ↦ u y * (v y : ℂ)⁻¹ := by
    ext y; rw [div_eq_mul_inv]
  by_cases hux : u x = 0
  · have hgrad_quot := gradient_rpow_norm_div_eq_zero_of_eq_zero hp hΩ hu hvd hx hux hvx_pos
    have hp0 : matrixGradNorm A u x ^ p = 0 := by
      have hp_eq := hpic x hx
      rw [piconeFirstR_apply, matrixGradInner_apply, hgrad_quot, map_zero,
        zero_apply, zero_mul, sub_zero] at hp_eq
      exact hp_eq
    have hgn : matrixGradNorm A u x = 0 :=
      (Real.rpow_eq_zero (matrixGradNorm_nonneg A u x) (zero_lt_one.trans hp).ne').mp hp0
    obtain ⟨hgR, hgI⟩ := gradient_eq_zero_of_matrixGradNorm_eq_zero hAx_pd hgn
    have hfR : fderiv ℝ (fun y ↦ (u y).re) x = 0 := by
      have : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (gradient (fun y ↦ (u y).re) x) = 0 := by
        rw [hgR, map_zero]
      simpa [gradient] using this
    have hfI : fderiv ℝ (fun y ↦ (u y).im) x = 0 := by
      have : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
          (gradient (fun y ↦ (u y).im) x) = 0 := by
        rw [hgI, map_zero]
      simpa [gradient] using this
    have hfu : fderiv ℝ u x = 0 := by
      ext w
      apply Complex.ext
      · have h1 := (Complex.reCLM.hasFDerivAt.comp x hud.hasFDerivAt).fderiv
        have h2 : fderiv ℝ (fun y ↦ (u y).re) x w = 0 := by rw [hfR]; simp
        have h3 : (fderiv ℝ u x w).re = (fderiv ℝ (fun y ↦ (u y).re) x) w := by
          have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L w) h1
          exact this.symm
        simpa using h3.trans h2
      · have h1 := (Complex.imCLM.hasFDerivAt.comp x hud.hasFDerivAt).fderiv
        have h2 : fderiv ℝ (fun y ↦ (u y).im) x w = 0 := by rw [hfI]; simp
        have h3 : (fderiv ℝ u x w).im = (fderiv ℝ (fun y ↦ (u y).im) x) w := by
          have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L w) h1
          exact this.symm
        simpa using h3.trans h2
    rw [hdiv_eq, (hud.hasFDerivAt.fun_mul hinv_diff).fderiv, hfu, hux]
    simp
  · have hp_eq := hpic x hx
    rw [piconeFirstR_eq_piconeFirstL hp hAx_psd hud hux hvd hvx_pos] at hp_eq
    have hr : 0 ≤ ‖u x‖ / v x := div_nonneg (norm_nonneg _) hvx_pos.le
    have hgrad_v_nn : 0 ≤ matrixGradNormReal A v x := matrixGradNormReal_nonneg A v x
    have hgrad_abs_le : matrixGradNormReal A (fun y ↦ ‖u y‖) x ≤ matrixGradNorm A u x :=
      matrixGradNormReal_norm_le hAx_psd hud hux
    have hcs : matrixGradInner A (fun y ↦ ‖u y‖) v x ≤
        matrixGradNormReal A (fun y ↦ ‖u y‖) x * matrixGradNormReal A v x :=
      matrixGradInner_le_mul hAx_psd _ v
    have hterm := piconeFirst_cross_term_le hp hAx_psd hud hux hvx_pos
    have hy := young_ineq_eq_iff (matrixGradNorm_nonneg A u x) (mul_nonneg hr hgrad_v_nn) hp
    have hmul_rpow : ((‖u x‖ / v x) * matrixGradNormReal A v x) ^ p =
        (‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p := Real.mul_rpow hr hgrad_v_nn
    have hy1 : 0 ≤ matrixGradNorm A u x ^ p -
        p * matrixGradNorm A u x * ((‖u x‖ / v x) * matrixGradNormReal A v x) ^ (p - 1) +
        (p - 1) * ((‖u x‖ / v x) ^ p * matrixGradNormReal A v x ^ p) := by
      simpa only [hmul_rpow] using hy.1
    have h_young_zero : matrixGradNorm A u x ^ p -
        p * matrixGradNorm A u x * ((‖u x‖ / v x) * matrixGradNormReal A v x) ^ (p - 1) +
        (p - 1) * ((‖u x‖ / v x) * matrixGradNormReal A v x) ^ p = 0 := by
      rw [piconeFirstL_apply] at hp_eq
      rw [hmul_rpow]
      linarith [hy1, hterm]
    have hnorm_eq : matrixGradNorm A u x = (‖u x‖ / v x) * matrixGradNormReal A v x :=
      hy.2.mp h_young_zero
    have hterm_eq : p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
        matrixGradInner A (fun y ↦ ‖u y‖) v x =
        p * matrixGradNorm A u x * ((‖u x‖ / v x) * matrixGradNormReal A v x) ^ (p - 1) := by
      rw [piconeFirstL_apply] at hp_eq
      linarith [hy1, hterm]
    have hcs_of_pos : 0 < matrixGradNormReal A v x →
        matrixGradInner A (fun y ↦ ‖u y‖) v x = matrixGradNorm A u x * matrixGradNormReal A v x ∧
          matrixGradNormReal A (fun y ↦ ‖u y‖) x = matrixGradNorm A u x := fun hgv_pos ↦ by
      have hcoef_pos : 0 < p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) :=
        mul_pos (mul_pos (zero_lt_one.trans hp)
          (Real.rpow_pos_of_pos (div_pos (norm_pos_iff.mpr hux) hvx_pos) _))
          (Real.rpow_pos_of_pos hgv_pos _)
      have hcs_eq : matrixGradInner A (fun y ↦ ‖u y‖) v x =
          matrixGradNorm A u x * matrixGradNormReal A v x := by
        have hpow : matrixGradNormReal A v x ^ (p - 2) * matrixGradNormReal A v x =
            matrixGradNormReal A v x ^ (p - 1) := by
          rw [← Real.rpow_add_one hgv_pos.ne' (p - 2)]; congr 1; ring
        have heq1 : p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
            matrixGradInner A (fun y ↦ ‖u y‖) v x =
            p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 2) *
              (matrixGradNorm A u x * matrixGradNormReal A v x) := by
          rw [hterm_eq, Real.mul_rpow hr hgrad_v_nn]
          calc p * matrixGradNorm A u x *
                ((‖u x‖ / v x) ^ (p - 1) * matrixGradNormReal A v x ^ (p - 1))
              = p * (‖u x‖ / v x) ^ (p - 1) * matrixGradNorm A u x *
                  (matrixGradNormReal A v x ^ (p - 2) * matrixGradNormReal A v x) := by
                rw [hpow]; ring
            _ = _ := by ring
        exact mul_left_cancel₀ hcoef_pos.ne' heq1
      have hgrad_abs_eq : matrixGradNormReal A (fun y ↦ ‖u y‖) x = matrixGradNorm A u x := by
        have h1 : matrixGradNorm A u x * matrixGradNormReal A v x ≤
            matrixGradNormReal A (fun y ↦ ‖u y‖) x * matrixGradNormReal A v x :=
          hcs_eq ▸ hcs
        exact le_antisymm hgrad_abs_le (le_of_mul_le_mul_right h1 hgv_pos)
      exact ⟨hcs_eq, hgrad_abs_eq⟩
    have h_phase_vec_sq :
        TauCeti.PDE.matrixBilinearForm (A x)
          ((u x).im • gradient (fun y ↦ (u y).re) x -
            (u x).re • gradient (fun y ↦ (u y).im) x)
          ((u x).im • gradient (fun y ↦ (u y).re) x -
            (u x).re • gradient (fun y ↦ (u y).im) x) = 0 := by
      rcases eq_or_lt_of_le hgrad_v_nn with hgv0 | hgv_pos
      · have hgu0 : matrixGradNorm A u x = 0 := by rw [hnorm_eq, ← hgv0, mul_zero]
        obtain ⟨hgR, hgI⟩ := gradient_eq_zero_of_matrixGradNorm_eq_zero hAx_pd hgu0
        simp [hgR, hgI]
      · obtain ⟨-, hgrad_abs_eq⟩ := hcs_of_pos hgv_pos
        have hsq_eq : matrixGradNormSq A u x = matrixGradNormSqReal A (fun y ↦ ‖u y‖) x := by
          have := congrArg (· ^ 2) hgrad_abs_eq
          rw [matrixGradNormReal_apply, matrixGradNorm_apply,
            Real.sq_sqrt (matrixGradNormSqReal_nonneg hAx_psd _),
            Real.sq_sqrt (matrixGradNormSq_nonneg hAx_psd u)] at this
          exact this.symm
        rw [← norm_sq_mul_matrixGradNormSq_sub_eq hAx_psd hud hux, hsq_eq, sub_self]
    have h_phase_vec : (u x).im • gradient (fun y ↦ (u y).re) x -
        (u x).re • gradient (fun y ↦ (u y).im) x = 0 :=
      eq_zero_of_matrixBilinearForm_self_eq_zero hAx_pd h_phase_vec_sq
    have h_diff_abs_sq : TauCeti.PDE.matrixBilinearForm (A x)
        (gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x)
        (gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x) = 0 := by
      have hcomm := matrixBilinearForm_comm_of_posSemidef hAx_psd (gradient v x)
        (gradient (fun y ↦ ‖u y‖) x)
      simp only [map_sub, sub_apply, map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [hcomm]
      have h_lhs :
          TauCeti.PDE.matrixBilinearForm (A x) (gradient (fun y ↦ ‖u y‖) x)
              (gradient (fun y ↦ ‖u y‖) x) -
            (‖u x‖ / v x) * TauCeti.PDE.matrixBilinearForm (A x) (gradient (fun y ↦ ‖u y‖) x)
              (gradient v x) -
            (‖u x‖ / v x) * (TauCeti.PDE.matrixBilinearForm (A x) (gradient (fun y ↦ ‖u y‖) x)
                (gradient v x) -
              (‖u x‖ / v x) *
                TauCeti.PDE.matrixBilinearForm (A x) (gradient v x) (gradient v x)) =
          matrixGradNormSqReal A (fun y ↦ ‖u y‖) x -
            (‖u x‖ / v x) * matrixGradInner A (fun y ↦ ‖u y‖) v x -
            (‖u x‖ / v x) * (matrixGradInner A (fun y ↦ ‖u y‖) v x -
              (‖u x‖ / v x) * matrixGradNormSqReal A v x) := by
        simp [matrixGradNormSqReal_apply, matrixGradInner_apply]
      rw [h_lhs]
      rcases eq_or_lt_of_le hgrad_v_nn with hgv0 | hgv_pos
      · have hgu0 : matrixGradNorm A u x = 0 := by rw [hnorm_eq, ← hgv0, mul_zero]
        have hga0 : matrixGradNormReal A (fun y ↦ ‖u y‖) x = 0 :=
          le_antisymm (hgrad_abs_le.trans hgu0.le) (matrixGradNormReal_nonneg A _ x)
        have hgasq : matrixGradNormSqReal A (fun y ↦ ‖u y‖) x = 0 := by
          have := congrArg (· ^ 2) hga0
          rwa [matrixGradNormReal_apply, Real.sq_sqrt (matrixGradNormSqReal_nonneg hAx_psd _),
            zero_pow two_ne_zero] at this
        have hgvsq : matrixGradNormSqReal A v x = 0 := by
          have := congrArg (· ^ 2) hgv0
          rw [matrixGradNormReal_apply, Real.sq_sqrt (matrixGradNormSqReal_nonneg hAx_psd _),
            zero_pow two_ne_zero] at this
          exact this.symm
        have hcs0 : matrixGradInner A (fun y ↦ ‖u y‖) v x = 0 := by
          have h := abs_matrixBilinearForm_le hAx_psd (gradient (fun y ↦ ‖u y‖) x) (gradient v x)
          change |matrixGradInner A (fun y ↦ ‖u y‖) v x| ≤
            matrixGradNormReal A (fun y ↦ ‖u y‖) x * matrixGradNormReal A v x at h
          rw [hga0, ← hgv0, zero_mul] at h
          exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
        rw [hgasq, hgvsq, hcs0]
        ring
      · obtain ⟨hcs_eq, hgrad_abs_eq⟩ := hcs_of_pos hgv_pos
        have h1 : matrixGradNormSqReal A (fun y ↦ ‖u y‖) x =
            matrixGradNormReal A (fun y ↦ ‖u y‖) x ^ 2 := by
          rw [matrixGradNormReal_apply, Real.sq_sqrt (matrixGradNormSqReal_nonneg hAx_psd _)]
        have h2 : matrixGradNormSqReal A v x = matrixGradNormReal A v x ^ 2 := by
          rw [matrixGradNormReal_apply, Real.sq_sqrt (matrixGradNormSqReal_nonneg hAx_psd _)]
        rw [h1, h2, hcs_eq, hgrad_abs_eq, hnorm_eq]
        ring
    have h_abs_vec : gradient (fun y ↦ ‖u y‖) x - (‖u x‖ / v x) • gradient v x = 0 :=
      eq_zero_of_matrixBilinearForm_self_eq_zero hAx_pd h_diff_abs_sq
    have hgrad_abs := gradient_norm_eq hud hux
    have hsub := sub_eq_zero.mp h_abs_vec
    rw [hgrad_abs] at hsub
    have hnsq : (u x).re ^ 2 + (u x).im ^ 2 = ‖u x‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hne : ‖u x‖ ≠ 0 := norm_ne_zero_iff.mpr hux
    have hmul_sub : ‖u x‖ • (((u x).re / ‖u x‖) • gradient (fun y ↦ (u y).re) x +
          ((u x).im / ‖u x‖) • gradient (fun y ↦ (u y).im) x) =
        (u x).re • gradient (fun y ↦ (u y).re) x + (u x).im • gradient (fun y ↦ (u y).im) x := by
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hne, mul_div_cancel₀ _ hne]
    have hsum_vec : (u x).re • gradient (fun y ↦ (u y).re) x +
        (u x).im • gradient (fun y ↦ (u y).im) x = (‖u x‖ ^ 2 / v x) • gradient v x := by
      rw [← hmul_sub, hsub, smul_smul]
      congr 1
      ring
    obtain ⟨hR_eq, hI_eq⟩ := grad_component_eq_of_linear_system hnsq (pow_ne_zero 2 hne)
      hsum_vec h_phase_vec
    have hfd_R : fderiv ℝ (fun y ↦ (u y).re) x = ((u x).re / v x) • fderiv ℝ v x := by
      have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) hR_eq
      simpa [gradient] using this
    have hfd_I : fderiv ℝ (fun y ↦ (u y).im) x = ((u x).im / v x) • fderiv ℝ v x := by
      have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) hI_eq
      simpa [gradient] using this
    rw [hdiv_eq, (hud.hasFDerivAt.fun_mul hinv_diff).fderiv]
    ext w
    have hre_fderiv : (fderiv ℝ u x w).re = fderiv ℝ (fun y ↦ (u y).re) x w := by
      have h1 := (Complex.reCLM.hasFDerivAt.comp x hud.hasFDerivAt).fderiv
      have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L w) h1
      exact this.symm
    have him_fderiv : (fderiv ℝ u x w).im = fderiv ℝ (fun y ↦ (u y).im) x w := by
      have h1 := (Complex.imCLM.hasFDerivAt.comp x hud.hasFDerivAt).fderiv
      have := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L w) h1
      exact this.symm
    simp only [zero_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      Complex.ofRealCLM_apply, smul_eq_mul]
    rw [← Complex.ofReal_inv]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_re]
      rw [hre_fderiv, hfd_R, smul_apply, smul_eq_mul]
      field_simp [hvx_pos.ne']
      ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.zero_im]
      rw [him_fderiv, hfd_I, smul_apply, smul_eq_mul]
      field_simp [hvx_pos.ne']
      ring

private theorem is_const_on_open_isPreconnected_of_fderiv_eq_zero
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Set E} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {f : E → F}
    (hf : DifferentiableOn ℝ f Ω) (hf' : ∀ x ∈ Ω, fderiv ℝ f x = 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, f x = f y := by
  intro x hx y hy
  let U : Set E := {z ∈ Ω | f z = f x}
  let V : Set E := {z ∈ Ω | f z ≠ f x}
  have hU_open : IsOpen U := isOpen_pred_of_fderiv_eq_zero hΩ hf hf' (· = f x)
  have hV_open : IsOpen V := isOpen_pred_of_fderiv_eq_zero hΩ hf hf' (· ≠ f x)
  have hdisj : Disjoint U V := Set.disjoint_left.mpr fun _ hzu hzv ↦ hzv.2 hzu.2
  have hsub : Ω ⊆ U ∪ V := fun z hz ↦ by
    by_cases h : f z = f x
    · left; exact ⟨hz, h⟩
    · right; exact ⟨hz, h⟩
  have hmeet : (Ω ∩ U).Nonempty := ⟨x, hx, hx, rfl⟩
  have hΩU : Ω ⊆ U := hconn.subset_left_of_subset_union hU_open hV_open hdisj hsub hmeet
  exact (hΩU hy).2.symm

/-- Equality characterization for the first-order `A`-weighted Picone identity on an open
connected set `Ω`: for `1 < p`, `A(x)` positive definite on `Ω`, `u, v ∈ C^1(Ω)` with `v > 0`
on `Ω`, we have `piconeFirstR A p u v x = 0` for all `x ∈ Ω` if and only if `u = c * v` on `Ω` for
some complex constant `c : ℂ`. -/
theorem piconeFirstR_eq_zero_iff
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {p : ℝ} (hp : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    {u : EuclideanSpace ℝ (Fin n) → ℂ} {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hA : ∀ x ∈ Ω, (A x).PosDef) (hv_pos : ∀ x ∈ Ω, 0 < v x) :
    (∀ x ∈ Ω, piconeFirstR A p u v x = 0) ↔ ∃ c : ℂ, ∀ x ∈ Ω, u x = c * (v x : ℂ) := by
  constructor
  · intro hpic
    by_cases hne : Ω.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      let f : EuclideanSpace ℝ (Fin n) → ℂ := fun y ↦ u y / (v y : ℂ)
      have hf_diff : DifferentiableOn ℝ f Ω := fun y hy ↦ by
        have hud := (hu.differentiableOn one_ne_zero y hy).differentiableAt (hΩ.mem_nhds hy)
        have hvd := (hv.differentiableOn one_ne_zero y hy).differentiableAt (hΩ.mem_nhds hy)
        have hvc : DifferentiableAt ℝ (fun z ↦ (v z : ℂ)) y :=
          Complex.ofRealCLM.differentiableAt.comp y hvd
        have hinv := hvc.inv (Complex.ofReal_ne_zero.mpr (hv_pos y hy).ne')
        exact ((hud.fun_mul hinv).congr_of_eventuallyEq (Eventually.of_forall fun z ↦
          div_eq_mul_inv (u z) (v z : ℂ))).differentiableWithinAt
      have hf' := gradient_div_eq_zero_of_picone_eq_zero hp hΩ hu hv hA hv_pos hpic
      have hconst := is_const_on_open_isPreconnected_of_fderiv_eq_zero hΩ hconn hf_diff hf'
      refine ⟨f x₀, fun x hx ↦ ?_⟩
      have heq : f x = f x₀ := hconst x hx x₀ hx₀
      have hvc_ne : (v x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hv_pos x hx).ne'
      dsimp [f] at heq ⊢
      rw [← heq, div_mul_cancel₀ _ hvc_ne]
    · refine ⟨0, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  · rintro ⟨c, hc⟩ x hx
    have hvd := (hv.differentiableOn one_ne_zero x hx).differentiableAt (hΩ.mem_nhds hx)
    have huc : ∀ᶠ y in 𝓝 x, u y = c * (v y : ℂ) := Filter.eventually_of_mem (hΩ.mem_nhds hx) hc
    have huc_re : (fun y ↦ (u y).re) =ᶠ[𝓝 x] fun y ↦ c.re * v y := huc.mono fun y hy ↦ by simp [hy]
    have huc_im : (fun y ↦ (u y).im) =ᶠ[𝓝 x] fun y ↦ c.im * v y := huc.mono fun y hy ↦ by simp [hy]
    have hgrad_re : gradient (fun y ↦ (u y).re) x = c.re • gradient v x := by
      rw [gradient, huc_re.fderiv_eq, (hvd.hasFDerivAt.const_mul c.re).fderiv, map_smul]; rfl
    have hgrad_im : gradient (fun y ↦ (u y).im) x = c.im • gradient v x := by
      rw [gradient, huc_im.fderiv_eq, (hvd.hasFDerivAt.const_mul c.im).fderiv, map_smul]; rfl
    have hAx_psd : (A x).PosSemidef := (hA x hx).posSemidef
    have hgsq : matrixGradNormSq A u x = ‖c‖ ^ 2 * matrixGradNormSqReal A v x := by
      rw [matrixGradNormSq_apply, matrixGradNormSqReal_apply, matrixGradNormSqReal_apply,
        matrixGradInner_apply, matrixGradInner_apply, hgrad_re, hgrad_im]
      simp only [map_smul, smul_apply, smul_eq_mul]
      have hnsq : ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hnsq]
      change c.re * (c.re * matrixGradNormSqReal A v x) +
          c.im * (c.im * matrixGradNormSqReal A v x) = _
      ring
    have hg : matrixGradNorm A u x = ‖c‖ * matrixGradNormReal A v x := by
      rw [matrixGradNorm_apply, matrixGradNormReal_apply, hgsq, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (norm_nonneg _)]
    have hquot : (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) =ᶠ[𝓝 x] fun y ↦ ‖c‖ ^ p * v y := by
      filter_upwards [Filter.eventually_mem_set.mpr (hΩ.mem_nhds hx)] with y hy
      have hvy_pos : 0 < v y := hv_pos y hy
      rw [hc y hy, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvy_pos.le,
        Real.mul_rpow (norm_nonneg _) hvy_pos.le]
      have hvp : v y ^ p / v y ^ (p - 1) = v y := by
        rw [← Real.rpow_sub hvy_pos, sub_sub_cancel, Real.rpow_one]
      rw [mul_div_assoc, hvp]
    have hgrad_quot : gradient (fun y ↦ ‖u y‖ ^ p / v y ^ (p - 1)) x = ‖c‖ ^ p • gradient v x := by
      rw [gradient, hquot.fderiv_eq, (hvd.hasFDerivAt.const_mul (‖c‖ ^ p)).fderiv, map_smul]; rfl
    have hvv : matrixGradNormSqReal A v x * matrixGradNormReal A v x ^ (p - 2) =
        matrixGradNormReal A v x ^ p := by
      rw [matrixGradNormReal_apply]
      exact rpow_sq_mul_rpow_sub_two (matrixGradNormSqReal_nonneg hAx_psd v) hp
    rw [piconeFirstR_apply, hg, Real.mul_rpow (norm_nonneg c) (matrixGradNormReal_nonneg A v x),
      matrixGradInner_apply, hgrad_quot, map_smul, smul_apply, smul_eq_mul]
    change ‖c‖ ^ p * matrixGradNormReal A v x ^ p -
        (‖c‖ ^ p * matrixGradNormSqReal A v x) * matrixGradNormReal A v x ^ (p - 2) = 0
    rw [mul_assoc, hvv, sub_self]

end FirstOrderPicone

section Witness

private theorem posDef_one_three : (1 : Matrix (Fin 3) (Fin 3) ℝ).PosDef := by
  refine ⟨Matrix.isHermitian_one, fun z hz ↦ ?_⟩
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hz
  have hsum : (z.sum fun r xr ↦ z.sum fun c xc ↦
      star xr * (1 : Matrix (Fin 3) (Fin 3) ℝ) r c * xc) = ∑ r ∈ z.support, z r * z r := by
    simp only [Finsupp.sum, star_trivial, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      zero_mul]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    simp [hr]
  rw [hsum]
  exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (z j))
    ⟨i, Finsupp.mem_support_iff.mpr hi, mul_self_pos.mpr hi⟩

/-- Concrete non-vacuity witness for the first-order Picone identity on
`EuclideanSpace ℝ (Fin 3)` with `A(x) = I_3`, `p = 3`, `v(x) = 1 + ‖x‖ ^ 2`, and
`u(x) = (2 + Complex.I) * (1 + ‖x‖ ^ 2)`. -/
theorem piconeFirst_witness_three :
    let A : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ 1
    let v : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ 1 + ‖x‖ ^ 2
    let u : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ (2 + Complex.I) * ((v x : ℝ) : ℂ)
    let u₁ : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ ((1 + x 0 : ℝ) : ℂ)
    let p : ℝ := 3
    (∀ x, (A x).PosDef ∧ 0 < v x ∧ piconeFirstR A p u v x = 0) ∧
      (∀ x, 0 ≤ piconeFirstR A p u₁ v x) ∧ 0 < piconeFirstR A p u₁ v 0 := by
  intro A v u u₁ p
  have hp : (1 : ℝ) < p := by norm_num [p]
  have hv_c1 : ContDiffOn ℝ 1 v Set.univ := (contDiff_const.add (contDiff_norm_sq ℝ)).contDiffOn
  have hv_pos : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), 0 < v x := fun x _ ↦ by
    dsimp [v]; positivity
  have hu_c1 : ContDiffOn ℝ 1 u Set.univ :=
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (contDiff_norm_sq ℝ)))).contDiffOn
  have hpic0 : ∀ x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))), piconeFirstR A p u v x = 0 :=
    (piconeFirstR_eq_zero_iff hp isOpen_univ isPreconnected_univ hu_c1 hv_c1
      (fun _ _ ↦ posDef_one_three) hv_pos).mpr ⟨2 + Complex.I, fun _ _ ↦ rfl⟩
  have hu₁_c1 : ContDiffOn ℝ 1 u₁ Set.univ :=
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff)).contDiffOn
  refine ⟨fun x ↦ ⟨posDef_one_three, hv_pos x (Set.mem_univ x), hpic0 x (Set.mem_univ x)⟩,
    fun x ↦ piconeFirstR_nonneg hp isOpen_univ hu₁_c1
      ((hv_c1.differentiableOn one_ne_zero x (Set.mem_univ x)).differentiableAt Filter.univ_mem)
      (Set.mem_univ x) posDef_one_three.posSemidef (hv_pos x (Set.mem_univ x)), ?_⟩
  have hgrad_v0 : gradient v 0 = 0 := by
    have h0 : HasFDerivAt v (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) 0 := by
      simpa [v] using (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).fun_add
        (hasStrictFDerivAt_norm_sq (0 : EuclideanSpace ℝ (Fin 3))).hasFDerivAt
    rw [(hasGradientAt_of_hasFDerivAt h0).gradient, map_zero]
  have hgrad_u₁_re0 : gradient (fun y ↦ (u₁ y).re) 0 = EuclideanSpace.single 0 (1 : ℝ) := by
    have hre : (fun y ↦ (u₁ y).re) = fun y ↦ 1 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y := rfl
    have hfd : HasFDerivAt (fun y ↦ 1 + (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) y)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) 0 := by
      simpa using (hasFDerivAt_const (1 : ℝ) (0 : EuclideanSpace ℝ (Fin 3))).fun_add
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt
    rw [hre, (hasGradientAt_of_hasFDerivAt hfd).gradient]
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).injective
    ext w
    rw [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply,
      PiLp.inner_apply]
    simp
  have hgrad_u₁_im0 : gradient (fun y ↦ (u₁ y).im) 0 = 0 := by
    have him : (fun y ↦ (u₁ y).im) = Function.const _ (0 : ℝ) := rfl
    rw [him, gradient_const]
  have hgn0 : matrixGradNorm A u₁ 0 = 1 := by
    rw [matrixGradNorm_apply, matrixGradNormSq_apply, matrixGradNormSqReal_apply,
      matrixGradNormSqReal_apply, matrixGradInner_apply, matrixGradInner_apply,
      hgrad_u₁_re0, hgrad_u₁_im0, map_zero]
    simp only [add_zero, A]
    simp [TauCeti.PDE.matrixBilinearForm_apply, dotProduct, PiLp.single_apply]
  rw [piconeFirstR_apply, matrixGradInner_apply, hgrad_v0, map_zero, zero_mul, sub_zero, hgn0,
    Real.one_rpow]
  norm_num [p]

end Witness
end Papers.arxiv_2101_07008
