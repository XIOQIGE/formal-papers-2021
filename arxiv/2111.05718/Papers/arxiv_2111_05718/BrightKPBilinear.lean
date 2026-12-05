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

public import Papers.arxiv_2111_05718.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Papers.arxiv_2111_05718.Bilinearization
import Papers.arxiv_2111_05718.DeterminantCalculus
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Two-Component KP-Toda Bilinear Equations for Multi-Bright Solitons

This module formalizes the first part of Section 2.2 of Chen and Feng (`arXiv:2111.05718v1`),
proving the differential/difference rules, bordered determinant representations, and Lemma 1
(`\label{before-kp-1}`--`\label{before-kp-4}`) for the two-component KP-Toda tau functions
`brightTauF`, `brightTauG`, and `brightTauGB`.

## Main declarations

* `Papers.arxiv_2111_05718.det_fromBlocks_finOne_neg_bot`: bordered determinant row-negation
  helper.
* `Papers.arxiv_2111_05718.lemma1_bright_kp_bilinear`: Lemma 1
  (`\label{before-kp-1}`--`\label{before-kp-4}`).

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Lines 236--259 -> differential and difference rules for `brightPhi`, `brightPhiBar`,
    `brightMatA`, `brightMatAPrime`, `brightMatB`
  - Lines 260--398 -> bordered determinant identities
  - Lemma 1 (`\label{before-kp-1}`--`\label{before-kp-4}`, lines 213--224, 399--409) ->
    `lemma1_bright_kp_bilinear`

## Formalization notes

* Intermediate proof typo at `MTDarkBright20211108.tex:345`: the expression for `g_{n+1,m+1}`
  prints `\bar{\Phi}_n` instead of `\mu \bar{\Phi}_n` in the fourth row; the four equations
  `\label{before-kp-1}`--`\label{before-kp-4}` of Lemma 1 hold verbatim.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Bordered-determinant, derivative, and Jacobi plumbing helpers -/

section Helpers

/-- A matrix path with differentiable entries has differentiable determinant. -/
lemma differentiableAt_det_path {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {t : ℝ} (hM : ∀ r c, DifferentiableAt ℝ (fun s ↦ M s r c) t) :
    DifferentiableAt ℝ (fun s ↦ (M s).det) t :=
  ((Matrix.differentiable_det (𝕜 := ℂ) (n := n) (M t)).restrictScalars ℝ).comp t
    (differentiableAt_pi.mpr fun r ↦ differentiableAt_pi.mpr fun c ↦ hM r c)

/-- Constant-zero `1 × 1` matrix equals `0`. -/
lemma of_zero_finOne {R : Type*} [Zero R] :
    (of fun (_ _ : Fin 1) ↦ (0 : R)) = (0 : Matrix (Fin 1) (Fin 1) R) := by ext _ _; rfl

private lemma submatrix_of {α β α' β' R : Type*} (f : α → β → R) (e₁ : α' → α) (e₂ : β' → β) :
    (of f).submatrix e₁ e₂ = of fun r c ↦ f (e₁ r) (e₂ c) := rfl

private lemma det_fromBlocks_equiv {R : Type*} [CommRing R] {n m : Type*} [Fintype n]
    [DecidableEq n] [Fintype m] [DecidableEq m] (e : Fin (Fintype.card n) ≃ n)
    (M : Matrix n n R) (B : Matrix n m R) (C : Matrix m n R) (D : Matrix m m R) :
    (fromBlocks M B C D).det =
      (fromBlocks (M.submatrix e e) (B.submatrix e id) (C.submatrix id e) D).det := by
  symm; rw [← det_submatrix_equiv_self (e.sumCongr (Equiv.refl m)) _]
  congr 1; ext (r | r) (c | c) <;> rfl

private lemma det_fromBlocks_finOne_zero_type {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (u v : n → R) :
    (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
      (0 : Matrix (Fin 1) (Fin 1) R)).det = -(v ⬝ᵥ (M.adjugate *ᵥ u)) := by
  let e := Fintype.equivFin n
  rw [det_fromBlocks_equiv e.symm, submatrix_of, submatrix_of, det_fromBlocks_finOne_zero,
    adjugate_submatrix_equiv_self]
  simp only [dotProduct, mulVec, submatrix_apply, ← e.sum_comp, Equiv.symm_apply_apply]

private lemma det_sub_vecMulVec_eq_border_type {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (u v : n → R) :
    (M - vecMulVec u v).det = (fromBlocks M (of fun r (_ : Fin 1) ↦ u r)
      (of fun (_ : Fin 1) s ↦ v s) (of fun (_ _ : Fin 1) ↦ (1 : R))).det := by
  let e := (Fintype.equivFin n).symm
  rw [← det_submatrix_equiv_self e, show (M - vecMulVec u v).submatrix e e =
      M.submatrix e e - vecMulVec (u ∘ e) (v ∘ e) by ext r c; simp [vecMulVec_apply],
    det_sub_vecMulVec_eq_border, det_fromBlocks_equiv e]; rfl

/-- Adding a multiple of the bottom border row preserves a zero-corner bordered determinant. -/
lemma det_fromBlocks_add_rowMul_finOne_zero {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (u v w : n → R) :
    (fromBlocks (M + vecMulVec w v) (of fun r (_ : Fin 1) ↦ u r)
      (of fun (_ : Fin 1) s ↦ v s) (0 : Matrix (Fin 1) (Fin 1) R)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s) 0).det := by
  let e := (Fintype.equivFin n).symm
  rw [det_fromBlocks_equiv e, det_fromBlocks_equiv e M, ← of_zero_finOne,
    show (M + vecMulVec w v).submatrix e e = M.submatrix e e + vecMulVec (w ∘ e) (v ∘ e) by
      ext r c; simp [vecMulVec_apply]]
  simpa [submatrix_of] using
    det_fromBlocks_add_rowMul_finOne (M.submatrix e e) (u ∘ e) (v ∘ e) (w ∘ e) 0

private lemma det_fromBlocks_add_colMul_finOne_zero {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (u v z : n → R) :
    (fromBlocks (M + vecMulVec u z) (of fun r (_ : Fin 1) ↦ u r)
      (of fun (_ : Fin 1) s ↦ v s) (0 : Matrix (Fin 1) (Fin 1) R)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s) 0).det := by
  let e := (Fintype.equivFin n).symm
  rw [det_fromBlocks_equiv e, det_fromBlocks_equiv e M, ← of_zero_finOne,
    show (M + vecMulVec u z).submatrix e e = M.submatrix e e + vecMulVec (u ∘ e) (z ∘ e) by
      ext r c; simp [vecMulVec_apply]]
  simpa [submatrix_of] using
    det_fromBlocks_add_colMul_finOne (M.submatrix e e) (u ∘ e) (v ∘ e) (z ∘ e) 0

private lemma det_jacobi_twoBorder_zeroCorner_type {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (u₁ u₂ v₁ v₂ : n → R) (d₁₂ d₂₁ d₂₂ : R) :
    M.det * (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => d₁₂ | 1, 0 => d₂₁ | 1, 1 => d₂₂)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s) 0).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₂)).det -
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₁)).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (of fun (_ _ : Fin 1) ↦ d₁₂)).det := by
  let e := (Fintype.equivFin n).symm
  rw [← det_submatrix_equiv_self e M, det_fromBlocks_equiv e, det_fromBlocks_equiv e M _ _ 0,
    det_fromBlocks_equiv e M _ _ (of fun _ _ ↦ d₂₂), det_fromBlocks_equiv e M _ _
    (of fun _ _ ↦ d₂₁), det_fromBlocks_equiv e M _ _ (of fun _ _ ↦ d₁₂)]
  simp only [submatrix_of, id_eq]; exact det_jacobi_twoBorder_zeroCorner (M.submatrix e e)
    (u₁ ∘ e) (u₂ ∘ e) (v₁ ∘ e) (v₂ ∘ e) d₁₂ d₂₁ d₂₂

private lemma det_fromBlocks_finOne_smul_bot {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (c : R) (M : Matrix n n R) (u v : n → R) :
    (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ c * v s)
      (0 : Matrix (Fin 1) (Fin 1) R)).det =
      c * (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s) 0).det := by
  simp only [det_fromBlocks_finOne_zero_type, dotProduct, Finset.mul_sum, mul_assoc, mul_neg]

/-- Scaling the right border column scales a zero-corner bordered determinant. -/
lemma det_fromBlocks_finOne_smul_col {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (c : R) (M : Matrix n n R) (u v : n → R) :
    (fromBlocks M (of fun r (_ : Fin 1) ↦ c * u r) (of fun (_ : Fin 1) s ↦ v s)
      (0 : Matrix (Fin 1) (Fin 1) R)).det =
      c * (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s) 0).det := by
  simp only [det_fromBlocks_finOne_zero_type, dotProduct, mulVec, Finset.mul_sum, mul_neg]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Negating the bottom border row negates a zero-corner bordered determinant. -/
lemma det_fromBlocks_finOne_neg_bot {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n R) (u v : n → R) :
    (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ -v s)
      (0 : Matrix (Fin 1) (Fin 1) R)).det =
      -(fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s) 0).det := by
  simpa using det_fromBlocks_finOne_smul_bot (-1) M u v

private lemma deriv_det_of_rankOne_type {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {t : ℝ} (u v : n → ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t)
    (hderiv : ∀ i j, deriv (fun s ↦ M s i j) t = u i * v j) :
    deriv (fun s ↦ (M s).det) t = -(fromBlocks (M t)
      (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s) 0).det := by
  rw [deriv_det_eq_trace_adjugate_mul hM, det_fromBlocks_finOne_zero_type, neg_neg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, dotProduct,
    mulVec, hderiv, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma deriv_det_of_rankOne_neg_type {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {t : ℝ} (u v : n → ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t)
    (hderiv : ∀ i j, deriv (fun s ↦ M s i j) t = u i * v j) :
    deriv (fun s ↦ (M s).det) t = (fromBlocks (M t)
      (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ -v s) 0).det := by
  rw [deriv_det_of_rankOne_type u v hM hderiv, det_fromBlocks_finOne_neg_bot]

private lemma deriv_det_col_replace {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {t : ℝ} (k : n) (v₁ u₂ : n → ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t) (hv₁ : v₁ k = 0)
    (hderiv : ∀ i j, deriv (fun s ↦ M s i j) t =
      M t i k * v₁ j + u₂ i * (if j = k then 1 else 0)) :
    deriv (fun s ↦ (M s).det) t = ((M t).updateCol k u₂).det := by
  rw [deriv_det_eq_trace_adjugate_mul hM]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply, hderiv, mul_add,
    Finset.sum_add_distrib]
  have h1 : ∑ i, ∑ j, (M t).adjugate i j * (M t j k * v₁ i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [show ∑ j, (M t).adjugate i j * (M t j k * v₁ i) = ((M t).adjugate * M t) i k * v₁ i by
      simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc], Matrix.adjugate_mul]
    by_cases hik : i = k <;> simp [hik, hv₁]
  have h2 : ∑ i, ∑ j, (M t).adjugate i j * (u₂ j * if i = k then (1 : ℂ) else 0) =
      ((M t).updateCol k u₂).det := by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec]
    trans ∑ i, (if i = k then ∑ j, (M t).adjugate i j * u₂ j else 0)
    · refine Finset.sum_congr rfl fun i _ ↦ ?_; by_cases hik : i = k <;> simp [hik]
    · simp [mulVec, dotProduct]
  rw [h1, zero_add, h2]

private lemma fromBlocks_sub_vecMulVec_left {R : Type*} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (u v : Fin N → R) :
    fromBlocks (A - vecMulVec u v) (1 : Matrix (Fin N) (Fin N) R) (-1) B =
      fromBlocks A 1 (-1) B - vecMulVec (Sum.elim u 0) (Sum.elim v 0) := by
  ext (i | i) (j | j) <;> simp [vecMulVec_apply]

private lemma fromBlocks_add_vecMulVec_left {R : Type*} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (u v : Fin N → R) :
    fromBlocks (A + vecMulVec u v) (1 : Matrix (Fin N) (Fin N) R) (-1) B =
      fromBlocks A 1 (-1) B + vecMulVec (Sum.elim u 0) (Sum.elim v 0) := by
  ext (i | i) (j | j) <;> simp [vecMulVec_apply]

/-- Rank-one update in the lower-right block of `fromBlocks`. -/
lemma fromBlocks_add_vecMulVec_right {R : Type*} [CommRing R] {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) R) (u v : Fin N → R) :
    fromBlocks A (1 : Matrix (Fin N) (Fin N) R) (-1) (B + vecMulVec u v) =
      fromBlocks A 1 (-1) B + vecMulVec (Sum.elim 0 u) (Sum.elim 0 v) := by
  ext (i | i) (j | j) <;> simp [vecMulVec_apply]

private lemma det_fromBlocks_twoBorder_equiv {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (u₁ u₂ v₁ v₂ : n → R) (d₁₁ d₁₂ d₂₁ d₂₂ : R) :
    (fromBlocks (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (of fun (_ _ : Fin 1) ↦ d₁₁))
      (of fun (r : n ⊕ Fin 1) (_ : Fin 1) ↦ Sum.elim u₂ (fun _ ↦ d₁₂) r)
      (of fun (_ : Fin 1) (s : n ⊕ Fin 1) ↦ Sum.elim v₂ (fun _ ↦ d₂₁) s)
      (of fun (_ _ : Fin 1) ↦ d₂₂)).det =
      (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => d₁₁ | 0, 1 => d₁₂ | 1, 0 => d₂₁ | 1, 1 => d₂₂)).det := by
  let e := (Equiv.sumAssoc n (Fin 1) (Fin 1)).trans (Equiv.sumCongr (Equiv.refl n) finSumFinEquiv)
  symm; rw [← det_submatrix_equiv_self e _]; congr 1
  ext ((r | r) | r) ((c | c) | c) <;> simp [e, Fin.eq_zero,
    show finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) = 0 by decide,
    show finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) = 1 by decide]

private lemma det_fromBlocks_twoBorder_swap_equiv {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n R) (u₁ u₂ v₁ v₂ : n → R) (d₁₁ d₁₂ d₂₁ d₂₂ : R) :
    (fromBlocks (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ d₂₂))
      (of fun (r : n ⊕ Fin 1) (_ : Fin 1) ↦ Sum.elim u₁ (fun _ ↦ d₂₁) r)
      (of fun (_ : Fin 1) (s : n ⊕ Fin 1) ↦ Sum.elim v₁ (fun _ ↦ d₁₂) s)
      (of fun (_ _ : Fin 1) ↦ d₁₁)).det =
      (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => d₁₁ | 0, 1 => d₁₂ | 1, 0 => d₂₁ | 1, 1 => d₂₂)).det := by
  let e := (Equiv.sumAssoc n (Fin 1) (Fin 1)).trans
    (Equiv.sumCongr (Equiv.refl n) ((Equiv.sumComm (Fin 1) (Fin 1)).trans finSumFinEquiv))
  symm; rw [← det_submatrix_equiv_self e _]; congr 1
  ext ((r | r) | r) ((c | c) | c) <;> simp [e, Fin.eq_zero,
    show finSumFinEquiv (Sum.inl 0 : Fin 1 ⊕ Fin 1) = 0 by decide,
    show finSumFinEquiv (Sum.inr 0 : Fin 1 ⊕ Fin 1) = 1 by decide]

end Helpers

/-! ### 2. Differential and difference rules for two-component KP-Toda entries -/

section DiffAndDifferenceRules

private lemma brightXi_hasDerivAt_x1 (p ξ₀ : ℂ) (x₁ xm₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ brightXi p ξ₀ s xm₁) p x₁ := by
  simpa [brightXi_apply] using
    (((hasDerivAt_id x₁).ofReal_comp.const_mul p).const_add ((1 / p) * (xm₁ : ℂ))).add_const ξ₀

private lemma brightXi_hasDerivAt_xm1 (p ξ₀ : ℂ) (x₁ xm₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ brightXi p ξ₀ x₁ s) (1 / p) xm₁ := by
  simpa [brightXi_apply] using
    (((hasDerivAt_id xm₁).ofReal_comp.const_mul (1 / p)).add_const (p * (x₁ : ℂ))).add_const ξ₀

private lemma neg_div_zpow_eq (a b : ℂ) (n : ℤ) : (-a / b) ^ n = a ^ n * (-b) ^ (-n) := by
  rw [show -a / b = a / (-b) by ring, div_zpow, div_eq_mul_inv, ← _root_.zpow_neg]

/-- Derivative of `φ_i(n)` with respect to `x₁`: `∂_{x₁} φ_i(n) = φ_i(n + 1)`. -/
theorem brightPhi_hasDerivAt_x1 {p ξ₀ : ℂ} (hp : p ≠ 0) (n : ℤ) (x₁ xm₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ brightPhi p ξ₀ n s xm₁) (brightPhi p ξ₀ (n + 1) x₁ xm₁) x₁ :=
  (((brightXi_hasDerivAt_x1 p ξ₀ x₁ xm₁).cexp).const_mul (p ^ n)).congr_deriv
    (by rw [brightPhi_apply, zpow_add_one₀ hp]; ring)

/-- Derivative of `φ_i(n)` with respect to `x₋₁`: `∂_{x₋₁} φ_i(n) = φ_i(n - 1)`. -/
theorem brightPhi_hasDerivAt_xm1 {p ξ₀ : ℂ} (hp : p ≠ 0) (n : ℤ) (x₁ xm₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ brightPhi p ξ₀ n x₁ s) (brightPhi p ξ₀ (n - 1) x₁ xm₁) xm₁ :=
  (((brightXi_hasDerivAt_xm1 p ξ₀ x₁ xm₁).cexp).const_mul (p ^ n)).congr_deriv
    (by rw [brightPhi_apply, zpow_sub_one₀ hp, one_div]; ring)

/-- Derivative of `φ̄_j(n)` with respect to `x₁`: `∂_{x₁} φ̄_j(n) = -φ̄_j(n - 1)`. -/
theorem brightPhiBar_hasDerivAt_x1 {pBar ξBar₀ : ℂ} (hpBar : pBar ≠ 0) (n : ℤ) (x₁ xm₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ brightPhiBar pBar ξBar₀ n s xm₁)
      (-brightPhiBar pBar ξBar₀ (n - 1) x₁ xm₁) x₁ :=
  (((brightXi_hasDerivAt_x1 pBar ξBar₀ x₁ xm₁).cexp).const_mul ((-pBar) ^ (-n))).congr_deriv (by
    rw [brightPhiBar_apply, show -(n - 1) = -n + 1 by ring, zpow_add_one₀ (neg_ne_zero.mpr hpBar)]
    ring)

/-- Derivative of `φ̄_j(n)` with respect to `x₋₁`: `∂_{x₋₁} φ̄_j(n) = -φ̄_j(n + 1)`. -/
theorem brightPhiBar_hasDerivAt_xm1 {pBar ξBar₀ : ℂ} (hpBar : pBar ≠ 0) (n : ℤ) (x₁ xm₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ brightPhiBar pBar ξBar₀ n x₁ s)
      (-brightPhiBar pBar ξBar₀ (n + 1) x₁ xm₁) xm₁ :=
  (((brightXi_hasDerivAt_xm1 pBar ξBar₀ x₁ xm₁).cexp).const_mul ((-pBar) ^ (-n))).congr_deriv (by
    rw [brightPhiBar_apply, show -(n + 1) = -n - 1 by ring, zpow_sub_one₀ (neg_ne_zero.mpr hpBar),
      one_div, inv_neg]; ring)

/-- Difference rule `a_{ij}(n + 1) = a_{ij}(n) - μ φ_i(n) φ̄_j(n)`. -/
theorem brightMatA_shift {N : ℕ} (μ : ℂ) {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) (i j : Fin N)
    (hp : p i ≠ 0) (hpBar : pBar j ≠ 0) (hpp : p i + pBar j ≠ 0) :
    brightMatA N μ p pBar ξ₀ ξBar₀ (n + 1) x₁ xm₁ i j =
      brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁ i j -
        μ * brightPhi (p i) (ξ₀ i) n x₁ xm₁ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁ := by
  simp only [brightMatA_apply, brightPhi_apply, brightPhiBar_apply]
  rw [zpow_add_one₀ (div_ne_zero (neg_ne_zero.mpr hp) hpBar), exp_add, neg_div_zpow_eq]
  field_simp; ring

/-- Identification `a'_{ij}(n) = a_{ij}(n + 1)`. -/
theorem brightMatAPrime_eq_brightMatA_succ {N : ℕ} (μ : ℂ) {p pBar : Fin N → ℂ}
    (ξ₀ ξBar₀ : Fin N → ℂ) (n : ℤ) (x₁ xm₁ : ℝ) (i j : Fin N)
    (hp : p i ≠ 0) (hpBar : pBar j ≠ 0) :
    brightMatAPrime N μ p pBar ξ₀ ξBar₀ n x₁ xm₁ i j =
      brightMatA N μ p pBar ξ₀ ξBar₀ (n + 1) x₁ xm₁ i j := by
  simp only [brightMatAPrime_apply, brightMatA_apply]
  rw [zpow_add_one₀ (div_ne_zero (neg_ne_zero.mpr hp) hpBar)]; field_simp

/-- Derivative rule `∂_{x₁} a_{ij}(n) = -μ φ_i(n) φ̄_j(n - 1)`. -/
theorem brightMatA_hasDerivAt_x1 {N : ℕ} (μ : ℂ) {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) (i j : Fin N)
    (hpBar : pBar j ≠ 0) (hpp : p i + pBar j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ brightMatA N μ p pBar ξ₀ ξBar₀ n s xm₁ i j)
      (-μ * brightPhi (p i) (ξ₀ i) n x₁ xm₁ *
        brightPhiBar (pBar j) (ξBar₀ j) (n - 1) x₁ xm₁) x₁ :=
  (((brightXi_hasDerivAt_x1 (p i) (ξ₀ i) x₁ xm₁).add
      (brightXi_hasDerivAt_x1 (pBar j) (ξBar₀ j) x₁ xm₁)).cexp.const_mul
    ((μ * pBar j / (p i + pBar j)) * (-p i / pBar j) ^ n)).congr_deriv (by
      simp only [Pi.add_apply, brightPhi_apply, brightPhiBar_apply, exp_add]
      rw [show -(n - 1) = -n + 1 by ring, zpow_add_one₀ (neg_ne_zero.mpr hpBar), neg_div_zpow_eq]
      field_simp)

/-- Derivative rule `∂_{x₋₁} a_{ij}(n) = μ φ_i(n - 1) φ̄_j(n)`. -/
theorem brightMatA_hasDerivAt_xm1 {N : ℕ} (μ : ℂ) {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) (i j : Fin N)
    (hp : p i ≠ 0) (hpBar : pBar j ≠ 0) (hpp : p i + pBar j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ s i j)
      (μ * brightPhi (p i) (ξ₀ i) (n - 1) x₁ xm₁ *
        brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) xm₁ :=
  (((brightXi_hasDerivAt_xm1 (p i) (ξ₀ i) x₁ xm₁).add
      (brightXi_hasDerivAt_xm1 (pBar j) (ξBar₀ j) x₁ xm₁)).cexp.const_mul
    ((μ * pBar j / (p i + pBar j)) * (-p i / pBar j) ^ n)).congr_deriv (by
      simp only [Pi.add_apply, brightPhi_apply, brightPhiBar_apply, exp_add]
      rw [zpow_sub_one₀ hp, neg_div_zpow_eq]; field_simp; ring)

/-- Difference rule `b_{ij}(m + 1) = b_{ij}(m) + ν ψ_i(m) ψ̄_j(m + 1)`. -/
theorem brightMatB_shift {N : ℕ} (ν : ℂ) {q qBar : Fin N → ℂ} (η₀ ηBar₀ : Fin N → ℂ)
    (m : ℤ) (y₁ ym₁ : ℝ) (i j : Fin N)
    (hq : q i ≠ 0) (hqBar : qBar j ≠ 0) (hqq : q i + qBar j ≠ 0) :
    brightMatB N ν q qBar η₀ ηBar₀ (m + 1) y₁ ym₁ i j =
      brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁ i j +
        ν * brightPhi (q i) (η₀ i) m y₁ ym₁ * brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁ := by
  simp only [brightMatB_apply, brightPhi_apply, brightPhiBar_apply]
  rw [zpow_add_one₀ (div_ne_zero (neg_ne_zero.mpr hq) hqBar), show -(m + 1) = -m - 1 by ring,
    zpow_sub_one₀ (neg_ne_zero.mpr hqBar), exp_add, neg_div_zpow_eq]
  field_simp; ring

/-- Derivative rule `∂_{y₁} b_{ij}(m) = ν ψ_i(m) ψ̄_j(m)`. -/
theorem brightMatB_hasDerivAt_y1 {N : ℕ} (ν : ℂ) {q qBar : Fin N → ℂ} (η₀ ηBar₀ : Fin N → ℂ)
    (m : ℤ) (y₁ ym₁ : ℝ) (i j : Fin N) (hqq : q i + qBar j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ brightMatB N ν q qBar η₀ ηBar₀ m s ym₁ i j)
      (ν * brightPhi (q i) (η₀ i) m y₁ ym₁ * brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) y₁ :=
  (((brightXi_hasDerivAt_x1 (q i) (η₀ i) y₁ ym₁).add
      (brightXi_hasDerivAt_x1 (qBar j) (ηBar₀ j) y₁ ym₁)).cexp.const_mul
    ((ν / (q i + qBar j)) * (-q i / qBar j) ^ m)).congr_deriv (by
      simp only [Pi.add_apply, brightPhi_apply, brightPhiBar_apply, exp_add]
      rw [neg_div_zpow_eq]; field_simp)

/-- Derivative rule `∂_{y₋₁} b_{ij}(m) = -ν ψ_i(m - 1) ψ̄_j(m + 1)`. -/
theorem brightMatB_hasDerivAt_ym1 {N : ℕ} (ν : ℂ) {q qBar : Fin N → ℂ} (η₀ ηBar₀ : Fin N → ℂ)
    (m : ℤ) (y₁ ym₁ : ℝ) (i j : Fin N)
    (hq : q i ≠ 0) (hqBar : qBar j ≠ 0) (hqq : q i + qBar j ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ brightMatB N ν q qBar η₀ ηBar₀ m y₁ s i j)
      (-ν * brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁ *
        brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) ym₁ :=
  (((brightXi_hasDerivAt_xm1 (q i) (η₀ i) y₁ ym₁).add
      (brightXi_hasDerivAt_xm1 (qBar j) (ηBar₀ j) y₁ ym₁)).cexp.const_mul
    ((ν / (q i + qBar j)) * (-q i / qBar j) ^ m)).congr_deriv (by
      simp only [Pi.add_apply, brightPhi_apply, brightPhiBar_apply, exp_add]
      rw [zpow_sub_one₀ hq, show -(m + 1) = -m - 1 by ring,
        zpow_sub_one₀ (neg_ne_zero.mpr hqBar), neg_div_zpow_eq]; field_simp; ring)

end DiffAndDifferenceRules

/-! ### 3. Bordered determinant identities and Lemma 1 -/

section Lemma1

private lemma brightMatA_add_vecMulVec {N : ℕ} (μ : ℂ) {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ : Fin N → ℂ)
    (n : ℤ) (x₁ xm₁ : ℝ) (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0)
    (hpp : ∀ i j, p i + pBar j ≠ 0) :
    brightMatA N μ p pBar ξ₀ ξBar₀ (n + 1) x₁ xm₁ +
      vecMulVec (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁)
        (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) =
      brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁ := by
  ext i j
  simp [vecMulVec_apply, brightMatA_shift μ ξ₀ ξBar₀ n x₁ xm₁ i j (hp i) (hpBar j) (hpp i j)]
  ring

private lemma brightBlockM_succ_left {N : ℕ} (μ ν : ℂ) {p pBar : Fin N → ℂ}
    (ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ) (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) :
    fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ (n + 1) x₁ xm₁) 1 (-1)
        (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁) =
      fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁) -
        vecMulVec (Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0)
          (Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0) := by
  rw [← fromBlocks_sub_vecMulVec_left]
  congr 1
  rw [← brightMatA_add_vecMulVec μ ξ₀ ξBar₀ n x₁ xm₁ hp hpBar hpp, add_sub_cancel_right]

private lemma brightBlockM_succ_right {N : ℕ} (μ ν : ℂ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ)
    {q qBar : Fin N → ℂ} (η₀ ηBar₀ : Fin N → ℂ) (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
        (brightMatB N ν q qBar η₀ ηBar₀ (m + 1) y₁ ym₁) =
      fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁) +
        vecMulVec (Sum.elim 0 (fun i ↦ -ν * brightPhi (q i) (η₀ i) m y₁ ym₁))
          (Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁)) := by
  rw [← fromBlocks_add_vecMulVec_right]; congr 1; ext i j
  simp only [Matrix.add_apply, vecMulVec_apply,
    brightMatB_shift ν η₀ ηBar₀ m y₁ ym₁ i j (hq i) (hqBar j) (hqq i j)]; ring

private lemma deriv_fromBlocks_left {N : ℕ} {A : ℝ → Matrix (Fin N) (Fin N) ℂ}
    (B : Matrix (Fin N) (Fin N) ℂ) {s₀ : ℝ} (u v : Fin N → ℂ)
    (hA : ∀ i j, HasDerivAt (fun s ↦ A s i j) (u i * v j) s₀) :
    deriv (fun s ↦ (fromBlocks (A s) 1 (-1) B).det) s₀ = (fromBlocks (fromBlocks (A s₀) 1 (-1) B)
      (of fun r (_ : Fin 1) ↦ Sum.elim u 0 r)
      (of fun (_ : Fin 1) c ↦ Sum.elim (fun j ↦ -v j) 0 c) 0).det := by
  refine (deriv_det_of_rankOne_neg_type (M := fun s ↦ fromBlocks (A s) 1 (-1) B)
    (Sum.elim u 0) (Sum.elim v 0)
    (fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (hA i j).differentiableAt | simp)
    (fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (hA i j).deriv | simp)).trans ?_
  congr 1; congr 1; ext _ c; rcases c with j | j <;> simp

private lemma deriv_fromBlocks_right {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {B : ℝ → Matrix (Fin N) (Fin N) ℂ} {s₀ : ℝ} (u v : Fin N → ℂ)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (u i * v j) s₀) :
    deriv (fun s ↦ (fromBlocks A 1 (-1) (B s)).det) s₀ = (fromBlocks (fromBlocks A 1 (-1) (B s₀))
      (of fun r (_ : Fin 1) ↦ Sum.elim 0 u r)
      (of fun (_ : Fin 1) c ↦ Sum.elim 0 (fun j ↦ -v j) c) 0).det := by
  refine (deriv_det_of_rankOne_neg_type (M := fun s ↦ fromBlocks A 1 (-1) (B s))
    (Sum.elim 0 u) (Sum.elim 0 v)
    (fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (hB i j).differentiableAt | simp)
    (fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (hB i j).deriv | simp)).trans ?_
  congr 1; congr 1; ext _ c; rcases c with j | j <;> simp

private lemma deriv_det_border_one_eq_twoBorder {n : Type*} [Fintype n] [DecidableEq n]
    {M : ℝ → Matrix n n ℂ} {s₀ : ℝ} (u v a b : n → ℂ)
    (hM : ∀ r c, HasDerivAt (fun s ↦ M s r c) (a r * b c) s₀) :
    deriv (fun s ↦ (fromBlocks (M s) (of fun r (_ : Fin 1) ↦ u r)
        (of fun (_ : Fin 1) c ↦ v c) (of fun (_ _ : Fin 1) ↦ (1 : ℂ))).det) s₀ =
      (fromBlocks (M s₀) (of fun r c ↦ if c = 0 then a r else u r)
        (of fun r c ↦ if r = 0 then -b c else v c) (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 : ℂ))).det := by
  let K : ℝ → Matrix (n ⊕ Fin 1) (n ⊕ Fin 1) ℂ := fun s ↦ fromBlocks (M s)
    (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) c ↦ v c) (of fun (_ _ : Fin 1) ↦ 1)
  have hd := deriv_det_of_rankOne_neg_type (M := K) (Sum.elim a 0) (Sum.elim b 0)
    (fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (hM i j).differentiableAt | simp [K])
    (fun r c ↦ by rcases r with i | i <;> rcases c with j | j <;>
      first | exact (hM i j).deriv | simp [K])
  refine hd.trans (Eq.trans (congrArg Matrix.det ?_)
    (det_fromBlocks_twoBorder_swap_equiv (M s₀) a u (fun j ↦ -b j) v 0 0 0 1))
  congr 1; ext _ s; rcases s with s | s <;> simp

private lemma deriv_fromBlocks_right_border_one {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    {B : ℝ → Matrix (Fin N) (Fin N) ℂ} {s₀ : ℝ} (u₁ v₁ a b : Fin N → ℂ)
    (hB : ∀ i j, HasDerivAt (fun s ↦ B s i j) (a i * b j) s₀) :
    deriv (fun s ↦ (fromBlocks (fromBlocks A 1 (-1) (B s))
        (of fun r (_ : Fin 1) ↦ Sum.elim u₁ 0 r)
        (of fun (_ : Fin 1) c ↦ Sum.elim v₁ 0 c) (of fun (_ _ : Fin 1) ↦ (1 : ℂ))).det) s₀ =
      (fromBlocks (fromBlocks A 1 (-1) (B s₀))
        (of fun r c ↦ if c = 0 then Sum.elim 0 a r else Sum.elim u₁ 0 r)
        (of fun r c ↦ if r = 0 then Sum.elim 0 (fun j ↦ -b j) c else Sum.elim v₁ 0 c)
        (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 : ℂ))).det := by
  rw [deriv_det_border_one_eq_twoBorder _ _ (Sum.elim 0 a) (Sum.elim 0 b) fun r c ↦ by
    rcases r with i | i <;> rcases c with j | j <;>
      first | simpa using hB i j | simpa using hasDerivAt_const s₀ _]
  congr 1; congr 1; ext r c; fin_cases r <;> rcases c with c | c <;> simp

/-- Bordered determinant representation of `f_{n+1, m}` in terms of `(A_n, B_m)`. -/
theorem brightTauF_succ_left_eq_border {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) :
    brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 s)
        (of fun (_ _ : Fin 1) ↦ (1 : ℂ))).det := by
  rw [brightTauF_def, brightBlockM_succ_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hpBar hpp,
    det_sub_vecMulVec_eq_border_type]

/-- Bordered determinant representation of `∂_{x₋₁} f_{n, m}`. -/
theorem brightTauF_deriv_xm1_eq_border {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) :
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ s y₁ ym₁) xm₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n - 1) x₁ xm₁) 0 r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim (fun j ↦ -μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  simpa only [brightTauF_def, neg_mul] using deriv_fromBlocks_left _
    (fun i ↦ brightPhi (p i) (ξ₀ i) (n - 1) x₁ xm₁)
    (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) fun i j ↦
      (brightMatA_hasDerivAt_xm1 _ _ _ _ _ _ _ _ (hp i) (hpBar j) (hpp i j)).congr_deriv (by ring)

/-- Bordered determinant representation of `∂_{x₁} f_{n+1, m}` in terms of `(A_n, B_m)`. -/
theorem brightTauF_succ_deriv_x1_eq_border {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) :
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m s xm₁ y₁ ym₁) x₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n + 1) x₁ xm₁) 0 r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  have hd := deriv_fromBlocks_left (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁)
    (fun i ↦ brightPhi (p i) (ξ₀ i) (n + 1) x₁ xm₁)
    (fun j ↦ -μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) fun i j ↦
      (brightMatA_hasDerivAt_x1 μ ξ₀ ξBar₀ (n + 1) x₁ xm₁ i j (hpBar j) (hpp i j)).congr_deriv
        (by rw [add_sub_cancel_right]; ring)
  have hrow := det_fromBlocks_add_rowMul_finOne_zero (fromBlocks
      (brightMatA N μ p pBar ξ₀ ξBar₀ (n + 1) x₁ xm₁) 1 (-1)
      (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
    (Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n + 1) x₁ xm₁) 0)
    (Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0)
    (Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0)
  rw [← fromBlocks_add_vecMulVec_left, brightMatA_add_vecMulVec _ _ _ _ _ _ hp hpBar hpp] at hrow
  simp only [neg_mul, neg_neg] at hd; simp only [brightTauF_def]; rw [hd, ← hrow]

/-- Bordered determinant representation of `∂_{y₁} f_{n, m}`. -/
theorem brightTauF_deriv_y1_eq_border {N : ℕ} (μ ν : ℂ)
    (p pBar ξ₀ ξBar₀ : Fin N → ℂ) {q qBar : Fin N → ℂ} (η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ s ym₁) y₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) m y₁ ym₁) r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim 0 (fun j ↦ -ν * brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  simpa only [brightTauF_def, neg_mul] using deriv_fromBlocks_right _
    (fun i ↦ brightPhi (q i) (η₀ i) m y₁ ym₁) (fun j ↦ ν * brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁)
    fun i j ↦ (brightMatB_hasDerivAt_y1 _ _ _ _ _ _ _ _ (hqq i j)).congr_deriv (by ring)

/-- Bordered determinant representation of `∂_{y₋₁} f_{n, m}`. -/
theorem brightTauF_deriv_ym1_eq_border {N : ℕ} (μ ν : ℂ)
    (p pBar ξ₀ ξBar₀ : Fin N → ℂ) {q qBar : Fin N → ℂ} (η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ s) ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁) r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim 0 (fun j ↦ ν * brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  simpa only [brightTauF_def, neg_mul, neg_neg] using deriv_fromBlocks_right _
    (fun i ↦ brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁)
    (fun j ↦ -ν * brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) fun i j ↦
      (brightMatB_hasDerivAt_ym1 _ _ _ _ _ _ _ _ (hq i) (hqBar j) (hqq i j)).congr_deriv (by ring)

/-- Doubly-bordered determinant representation of `∂_{y₁} f_{n+1, m}` in `(A_n, B_m)`. -/
theorem brightTauF_succ_deriv_y1_eq_twoBorder {N : ℕ} (μ ν : ℂ)
    {p pBar q qBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hqq : ∀ i j, q i + qBar j ≠ 0) :
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ s ym₁) y₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r c ↦ if c = 0
          then Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) m y₁ ym₁) r
          else Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 r)
        (of fun r c ↦ if r = 0
          then Sum.elim 0 (fun j ↦ -ν * brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) c
          else Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 c)
        (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 : ℂ))).det := by
  rw [show (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ s ym₁) = _
      from funext fun s ↦ brightTauF_succ_left_eq_border _ _ _ _ _ _ _ _ _ _ _ _ s _ hp hpBar hpp,
    deriv_fromBlocks_right_border_one _ (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁)
      (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁)
      (fun i ↦ brightPhi (q i) (η₀ i) m y₁ ym₁)
      (fun j ↦ ν * brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) fun i j ↦
      (brightMatB_hasDerivAt_y1 _ _ _ _ _ _ _ _ (hqq i j)).congr_deriv (by ring)]
  congr 1; congr 1; ext r c; fin_cases r <;> rcases c with c | c <;> simp

/-- Doubly-bordered determinant representation of `∂_{y₋₁} f_{n+1, m}` in `(A_n, B_m)`. -/
theorem brightTauF_succ_deriv_ym1_eq_twoBorder {N : ℕ} (μ ν : ℂ)
    {p pBar q qBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    deriv (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ y₁ s) ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r c ↦ if c = 0
          then Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁) r
          else Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 r)
        (of fun r c ↦ if r = 0
          then Sum.elim 0 (fun j ↦ ν * brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) c
          else Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 c)
        (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 : ℂ))).det := by
  rw [show (fun s ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ y₁ s) = _
      from funext fun s ↦ brightTauF_succ_left_eq_border _ _ _ _ _ _ _ _ _ _ _ _ _ s hp hpBar hpp,
    deriv_fromBlocks_right_border_one _ (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁)
      (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁)
      (fun i ↦ brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁)
      (fun j ↦ -ν * brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) fun i j ↦
      (brightMatB_hasDerivAt_ym1 _ _ _ _ _ _ _ _ (hq i) (hqBar j) (hqq i j)).congr_deriv (by ring)]
  congr 1; congr 1; ext r c; fin_cases r <;> rcases c with c | c <;> simp

/-- Bordered determinant representation of `g_{n-1, m}` in terms of `(A_n, B_m)`. -/
theorem brightTauG_pred_left_eq_border {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) :
    brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n - 1) m x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n - 1) x₁ xm₁) 0 r)
        (of fun (_ : Fin 1) s ↦ Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  have hcol := det_fromBlocks_add_colMul_finOne_zero (fromBlocks
      (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1) (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
    (Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n - 1) x₁ xm₁) 0)
    (Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁))
    (Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) (n - 1) x₁ xm₁) 0)
  have hA := brightMatA_add_vecMulVec μ ξ₀ ξBar₀ (n - 1) x₁ xm₁ hp hpBar hpp
  rw [sub_add_cancel] at hA; rw [← fromBlocks_add_vecMulVec_left, hA] at hcol
  rw [← hcol, brightTauG_def]; congr 1; ext ((r | r) | r) ((c | c) | c) <;> rfl

/-- Bordered determinant representation of `g_{n, m+1}` in terms of `(A_n, B_m)`. -/
theorem brightTauG_succ_right_eq_border {N : ℕ} (μ ν : ℂ)
    (p pBar ξ₀ ξBar₀ : Fin N → ℂ) {q qBar : Fin N → ℂ} (η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m + 1) x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  have hrow := det_fromBlocks_add_rowMul_finOne_zero (fromBlocks
      (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1) (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
    (Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0)
    (Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁))
    (Sum.elim 0 (fun i ↦ -ν * brightPhi (q i) (η₀ i) m y₁ ym₁))
  rw [← brightBlockM_succ_right _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hqBar hqq] at hrow
  rw [← hrow, brightTauG_def]; congr 1; ext ((r | r) | r) ((c | c) | c) <;> rfl

/-- Doubly-bordered determinant representation of `g_{n+1, m+1}` in `(A_n, B_m)`.
Note: the fourth row contains `μ * φ̄_n` (correcting the missing `μ` at
`MTDarkBright20211108.tex:345`). -/
theorem brightTauG_succ_succ_eq_twoBorder {N : ℕ} (μ ν : ℂ)
    {p pBar q qBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) (m + 1) x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r c ↦ if c = 0
          then Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n + 1) x₁ xm₁) 0 r
          else Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 r)
        (of fun r c ↦ if r = 0
          then Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) c
          else Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 c)
        (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 0 | 1, 1 => (1 : ℂ))).det := by
  rw [brightTauG_succ_right_eq_border _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hqBar hqq]
  let M := fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
    (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁)
  let u₁ := Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n + 1) x₁ xm₁) (0 : Fin N → ℂ)
  let v₁ := Sum.elim (0 : Fin N → ℂ) (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁)
  let u₂ := Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) (0 : Fin N → ℂ)
  let v₂ := Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) (0 : Fin N → ℂ)
  rw [show fromBlocks (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ (n + 1) x₁ xm₁) 1 (-1)
        (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁)) (of fun r (_ : Fin 1) ↦ u₁ r)
        (of fun (_ : Fin 1) s ↦ v₁ s) 0 = fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r)
        (of fun (_ : Fin 1) s ↦ v₁ s) (of fun (_ _ : Fin 1) ↦ (0 : ℂ)) -
        vecMulVec (Sum.elim u₂ 0) (Sum.elim v₂ 0) by
      rw [brightBlockM_succ_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hpBar hpp]
      ext (r | r) (c | c) <;> simp [M, u₁, v₁, u₂, v₂, vecMulVec_apply],
    det_sub_vecMulVec_eq_border_type]
  exact det_fromBlocks_twoBorder_equiv M u₁ u₂ v₁ v₂ 0 0 0 1

/-- Doubly-bordered determinant representation of `∂_{x₋₁} g_{n, m}` in `(A_n, B_m)`. -/
theorem brightTauG_deriv_xm1_eq_twoBorder {N : ℕ} (μ ν : ℂ)
    {p pBar q qBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) :
    deriv (fun s ↦ brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ s y₁ ym₁) xm₁ =
      -(fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r c ↦ if c = 0
          then Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0 r
          else Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n - 1) x₁ xm₁) 0 r)
        (of fun r c ↦ if r = 0
          then Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) c
          else Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 c)
        (of fun r c : Fin 2 ↦ match r, c with
          | 0, 0 => 0 | 0, 1 => 0 | 1, 0 => 1 | 1, 1 => (0 : ℂ))).det := by
  let M := fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
    (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁)
  let G : ℝ → Matrix ((Fin N ⊕ Fin N) ⊕ Fin 1) ((Fin N ⊕ Fin N) ⊕ Fin 1) ℂ := fun s ↦
    fromBlocks (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ s) 1 (-1)
        (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
      (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ s) 0 r)
      (of fun (_ : Fin 1) c ↦ Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) c) 0
  have hA := fun i j ↦ brightMatA_hasDerivAt_xm1 μ ξ₀ ξBar₀ n x₁ xm₁ i j (hp i) (hpBar j)
    (hpp i j)
  let u₁ := Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n x₁ xm₁) (0 : Fin N → ℂ)
  let u₂ := Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n - 1) x₁ xm₁) (0 : Fin N → ℂ)
  let v₁ := Sum.elim (0 : Fin N → ℂ) (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁)
  let v₂ := Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) (0 : Fin N → ℂ)
  rw [show (fun s ↦ brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ s y₁ ym₁) =
        fun s ↦ (G s).det from funext fun s ↦ by
      rw [brightTauG_def]; congr 1; ext ((r | r) | r) ((c | c) | c) <;> rfl,
    deriv_det_of_rankOne_type (M := G) (Sum.elim u₂ 0) (Sum.elim v₂ 1)
      (fun r c ↦ by rcases r with (i | i) | r <;> rcases c with (j | j) | c <;> first
        | exact (hA i j).differentiableAt
        | exact (brightPhi_hasDerivAt_xm1 (hp i) n x₁ xm₁).differentiableAt | simp [G])
      (fun r c ↦ by
        rcases r with (i | i) | r <;> rcases c with (j | j) | c
        · dsimp only [G, u₂, v₂]; simp only [fromBlocks_apply₁₁, Sum.elim_inl, (hA i j).deriv]
          ring
        · dsimp only [G, u₂, v₂]; simp
        · dsimp only [G, u₂, v₂]
          simp [(brightPhi_hasDerivAt_xm1 (hp i) n x₁ xm₁).deriv]
        all_goals dsimp only [G, u₂, v₂]; simp)]
  congr 1; exact det_fromBlocks_twoBorder_equiv M u₁ u₂ v₁ v₂ 0 0 1 0

/-- Derivative representation `∂_{x₁} g_{n, m+1}` in terms of `(A_n, B_m)`. -/
theorem brightTauG_succ_right_deriv_x1_eq_border {N : ℕ} (μ ν : ℂ)
    {p pBar q qBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    deriv (fun s ↦ brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m + 1) s xm₁ y₁ ym₁) x₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n + 1) x₁ xm₁) 0 r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  let G : ℝ → Matrix ((Fin N ⊕ Fin N) ⊕ Fin 1) ((Fin N ⊕ Fin N) ⊕ Fin 1) ℂ := fun s ↦
    fromBlocks (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n s xm₁) 1 (-1)
        (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
      (of fun r (_ : Fin 1) ↦ Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) n s xm₁) 0 r)
      (of fun (_ : Fin 1) c ↦
        Sum.elim 0 (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) (m + 1) y₁ ym₁) c) 0
  have hA := fun i j ↦ brightMatA_hasDerivAt_x1 μ ξ₀ ξBar₀ n x₁ xm₁ i j (hpBar j) (hpp i j)
  let k : (Fin N ⊕ Fin N) ⊕ Fin 1 := Sum.inr 0
  let v₁ := Sum.elim (Sum.elim (fun j ↦ -μ * brightPhiBar (pBar j) (ξBar₀ j) (n - 1) x₁ xm₁)
    (0 : Fin N → ℂ)) (0 : Fin 1 → ℂ)
  let u₂ := Sum.elim (Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) (n + 1) x₁ xm₁)
    (0 : Fin N → ℂ)) (0 : Fin 1 → ℂ)
  rw [show (fun s ↦ brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m + 1) s xm₁ y₁ ym₁) =
        fun s ↦ (G s).det from funext fun s ↦
      brightTauG_succ_right_eq_border μ ν p pBar ξ₀ ξBar₀ η₀ ηBar₀ n m s xm₁ y₁ ym₁ hq hqBar hqq,
    deriv_det_col_replace (M := G) k v₁ u₂
      (fun r c ↦ by rcases r with (i | i) | r <;> rcases c with (j | j) | c <;> first
        | exact (hA i j).differentiableAt
        | exact (brightPhi_hasDerivAt_x1 (hp i) n x₁ xm₁).differentiableAt | simp [G])
      (by simp [k, v₁])
      (fun r c ↦ by
        rcases r with (i | i) | r <;> rcases c with (j | j) | c
        · dsimp only [G, k, v₁, u₂]; simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂,
            of_apply, Sum.elim_inl, Sum.inl_ne_inr, ↓reduceIte, mul_zero, add_zero,
            (hA i j).deriv]; ring
        · simp [G, k, v₁, u₂]
        · fin_cases c; simp [G, k, v₁, u₂, (brightPhi_hasDerivAt_x1 (hp i) n x₁ xm₁).deriv]
        all_goals dsimp only [G, k, v₁, u₂]; simp)]
  congr 1; ext r (c | c); · rcases r with (i | i) | r <;> simp [G, k]
  · fin_cases c; rcases r with (i | i) | r <;> simp [G, k, u₂]

/-- Bordered determinant representation of `ḡ_{n, m}` in terms of `(A_n, B_m)`. -/
theorem brightTauGB_eq_border {N : ℕ} (μ ν : ℂ)
    {p pBar : Fin N → ℂ} (ξ₀ ξBar₀ q qBar η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0) :
    brightTauGB N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) m y₁ ym₁) r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim (fun j ↦ -brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  have hrow := det_fromBlocks_add_rowMul_finOne_zero
    (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
      (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
    (Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) m y₁ ym₁))
    (Sum.elim (fun j ↦ -brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0)
    (Sum.elim (fun i ↦ μ * brightPhi (p i) (ξ₀ i) n x₁ xm₁) 0)
  rw [← fromBlocks_add_vecMulVec_left,
    show brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁ +
        vecMulVec (fun i ↦ μ * brightPhi (p i) (ξ₀ i) n x₁ xm₁)
          (fun j ↦ -brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) =
        brightMatAPrime N μ p pBar ξ₀ ξBar₀ n x₁ xm₁ by
      ext i j; simp only [Matrix.add_apply, vecMulVec_apply,
        brightMatAPrime_eq_brightMatA_succ μ ξ₀ ξBar₀ n x₁ xm₁ i j (hp i) (hpBar j),
        brightMatA_shift μ ξ₀ ξBar₀ n x₁ xm₁ i j (hp i) (hpBar j) (hpp i j)]; ring] at hrow
  rw [← hrow, brightTauGB_def]; congr 1; ext ((r | r) | r) ((c | c) | c) <;> rfl

/-- Bordered determinant representation of `ḡ_{n, m-1}` in terms of `(A_n, B_m)`. -/
theorem brightTauGB_pred_right_eq_border {N : ℕ} (μ ν : ℂ)
    {p pBar q qBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    brightTauGB N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m - 1) x₁ xm₁ y₁ ym₁ =
      (fromBlocks
        (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
          (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
        (of fun r (_ : Fin 1) ↦ Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁) r)
        (of fun (_ : Fin 1) s ↦
          Sum.elim (fun j ↦ -brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0 s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  have hcol := det_fromBlocks_add_colMul_finOne_zero
    (fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
      (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁))
    (Sum.elim 0 (fun i ↦ brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁))
    (Sum.elim (fun j ↦ -brightPhiBar (pBar j) (ξBar₀ j) n x₁ xm₁) 0)
    (Sum.elim 0 (fun j ↦ -ν * brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁))
  rw [← fromBlocks_add_vecMulVec_right,
    show brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁ +
        vecMulVec (fun i ↦ brightPhi (q i) (η₀ i) (m - 1) y₁ ym₁)
          (fun j ↦ -ν * brightPhiBar (qBar j) (ηBar₀ j) m y₁ ym₁) =
        brightMatB N ν q qBar η₀ ηBar₀ (m - 1) y₁ ym₁ by
      ext i j; have hs := brightMatB_shift ν η₀ ηBar₀ (m - 1) y₁ ym₁ i j (hq i) (hqBar j)
        (hqq i j); rw [sub_add_cancel] at hs
      simp only [Matrix.add_apply, vecMulVec_apply, hs]; ring] at hcol
  rw [← hcol, brightTauGB_eq_border μ ν ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m - 1) x₁ xm₁ y₁ ym₁
    hp hpBar hpp]

/-- **Lemma 1** (`\label{before-kp-1}`--`\label{before-kp-4}`):
Under nonvanishing spectral denominators, the two-component KP-Toda tau functions
`brightTauF`, `brightTauG`, and `brightTauGB` satisfy the four bilinear differential equations. -/
theorem lemma1_bright_kp_bilinear {N : ℕ} (μ ν : ℂ)
    {p pBar q qBar : Fin N → ℂ} (ξ₀ ξBar₀ η₀ ηBar₀ : Fin N → ℂ)
    (n m : ℤ) (x₁ xm₁ y₁ ym₁ : ℝ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hq : ∀ i, q i ≠ 0) (hqBar : ∀ j, qBar j ≠ 0) (hqq : ∀ i j, q i + qBar j ≠ 0) :
    bilinearD₂
        (fun s r ↦ brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m s r y₁ ym₁)
        (fun s r ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m s r y₁ ym₁) x₁ xm₁ =
      brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n - 1) m x₁ xm₁ y₁ ym₁ *
        brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ y₁ ym₁ ∧
    bilinearD₁
        (fun s r ↦ brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m + 1) s r y₁ ym₁)
        (fun s r ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m s r y₁ ym₁)
        x₁ xm₁ =
      brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) (m + 1) x₁ xm₁ y₁ ym₁ *
        brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ ∧
    bilinearD₁
        (fun s r ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ s r)
        (fun s r ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ s r) y₁ ym₁ =
      μ * ν * brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ *
        brightTauGB N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ ∧
    bilinearD₂
        (fun s r ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ (n + 1) m x₁ xm₁ s r)
        (fun s r ↦ brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ s r) y₁ ym₁ =
      -(μ * ν) * brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m + 1) x₁ xm₁ y₁ ym₁ *
        brightTauGB N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀ n (m - 1) x₁ xm₁ y₁ ym₁ := by
  let F := brightTauF N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀
  let G := brightTauG N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀
  let GB := brightTauGB N μ ν p pBar ξ₀ ξBar₀ q qBar η₀ ηBar₀
  let M := fromBlocks (brightMatA N μ p pBar ξ₀ ξBar₀ n x₁ xm₁) 1 (-1)
    (brightMatB N ν q qBar η₀ ηBar₀ m y₁ ym₁)
  let Φ (k : ℤ) := Sum.elim (fun i ↦ brightPhi (p i) (ξ₀ i) k x₁ xm₁) (0 : Fin N → ℂ)
  let ΦBar (k : ℤ) :=
    Sum.elim (fun j ↦ μ * brightPhiBar (pBar j) (ξBar₀ j) k x₁ xm₁) (0 : Fin N → ℂ)
  let Ψ (k : ℤ) := Sum.elim (0 : Fin N → ℂ) (fun i ↦ brightPhi (q i) (η₀ i) k y₁ ym₁)
  let ΨBar (k : ℤ) := Sum.elim (0 : Fin N → ℂ) (fun j ↦ -brightPhiBar (qBar j) (ηBar₀ j) k y₁ ym₁)
  let B0 (u v : Fin N ⊕ Fin N → ℂ) :=
    (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s) 0).det
  let B (u v : Fin N ⊕ Fin N → ℂ) (d : ℂ) := (fromBlocks M (of fun r (_ : Fin 1) ↦ u r)
    (of fun (_ : Fin 1) s ↦ v s) (of fun (_ _ : Fin 1) ↦ d)).det
  let T (u₁ u₂ v₁ v₂ : Fin N ⊕ Fin N → ℂ) (d₁₂ d₂₁ d₂₂ : ℂ) :=
    (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
      (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (of fun r c : Fin 2 ↦ match r, c with
        | 0, 0 => 0 | 0, 1 => d₁₂ | 1, 0 => d₂₁ | 1, 1 => d₂₂)).det
  have hJ := det_jacobi_twoBorder_zeroCorner_type M
  have hf1 : B (Φ n) (ΦBar n) 1 = F (n + 1) m x₁ xm₁ y₁ ym₁ :=
    (brightTauF_succ_left_eq_border μ ν ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁
      hp hpBar hpp).symm
  have hgnm : B0 (Φ n) (ΨBar m) = G n m x₁ xm₁ y₁ ym₁ := by
    dsimp only [B0, G, M]; rw [brightTauG_def]; congr 1; ext ((r | r) | r) ((c | c) | c) <;> rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hjac := hJ (Φ n) (Φ (n - 1)) (ΨBar m) (ΦBar n) 0 1 0
    have hdxm1 : B0 (Φ (n - 1)) (ΦBar n) = -deriv (fun s ↦ F n m x₁ s y₁ ym₁) xm₁ := by
      dsimp only [B0, M, F]; rw [brightTauF_deriv_xm1_eq_border μ ν ξ₀ ξBar₀ q qBar η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hp hpBar hpp, ← det_fromBlocks_finOne_neg_bot]
      congr 2; ext _ c; rcases c with j | j <;> simp [ΦBar]
    have hgm1 : B0 (Φ (n - 1)) (ΨBar m) = G (n - 1) m x₁ xm₁ y₁ ym₁ :=
      (brightTauG_pred_left_eq_border μ ν ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁
        hp hpBar hpp).symm
    have hdgm : T (Φ n) (Φ (n - 1)) (ΨBar m) (ΦBar n) 0 1 0 =
        -deriv (fun s ↦ G n m x₁ s y₁ ym₁) xm₁ := by
      dsimp only [T, G, M, Φ, ΦBar, ΨBar]; rw [brightTauG_deriv_xm1_eq_twoBorder μ ν ξ₀ ξBar₀
        η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁ hp hpBar hpp, neg_neg]; congr 2
    simp only [of_zero_finOne] at hjac
    change F n m x₁ xm₁ y₁ ym₁ * T (Φ n) (Φ (n - 1)) (ΨBar m) (ΦBar n) 0 1 0 =
      B0 (Φ n) (ΨBar m) * B0 (Φ (n - 1)) (ΦBar n) -
      B (Φ n) (ΦBar n) 1 * B0 (Φ (n - 1)) (ΨBar m) at hjac
    rw [hdgm, hgnm, hdxm1, hf1, hgm1] at hjac
    simp only [bilinearD₂_apply]; linear_combination -hjac
  · have hjac := hJ (Φ (n + 1)) (Φ n) (ΨBar (m + 1)) (ΦBar n) 0 0 1
    have hgg : T (Φ (n + 1)) (Φ n) (ΨBar (m + 1)) (ΦBar n) 0 0 1 =
        G (n + 1) (m + 1) x₁ xm₁ y₁ ym₁ :=
      (brightTauG_succ_succ_eq_twoBorder μ ν ξ₀ ξBar₀ η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁
        hp hpBar hpp hq hqBar hqq).symm
    have hdx1g : B0 (Φ (n + 1)) (ΨBar (m + 1)) = deriv (fun s ↦ G n (m + 1) s xm₁ y₁ ym₁) x₁ :=
      (brightTauG_succ_right_deriv_x1_eq_border μ ν ξ₀ ξBar₀ η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁
        hp hpBar hpp hq hqBar hqq).symm
    have hdx1f : B0 (Φ (n + 1)) (ΦBar n) = deriv (fun s ↦ F (n + 1) m s xm₁ y₁ ym₁) x₁ :=
      (brightTauF_succ_deriv_x1_eq_border μ ν ξ₀ ξBar₀ q qBar η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁
        hp hpBar hpp).symm
    have hgm1 : B0 (Φ n) (ΨBar (m + 1)) = G n (m + 1) x₁ xm₁ y₁ ym₁ :=
      (brightTauG_succ_right_eq_border μ ν p pBar ξ₀ ξBar₀ η₀ ηBar₀ n m x₁ xm₁ y₁ ym₁
        hq hqBar hqq).symm
    simp only [of_zero_finOne] at hjac
    change F n m x₁ xm₁ y₁ ym₁ * T (Φ (n + 1)) (Φ n) (ΨBar (m + 1)) (ΦBar n) 0 0 1 =
      B0 (Φ (n + 1)) (ΨBar (m + 1)) * B (Φ n) (ΦBar n) 1 -
      B0 (Φ (n + 1)) (ΦBar n) * B0 (Φ n) (ΨBar (m + 1)) at hjac
    rw [hgg, hdx1g, hf1, hdx1f, hgm1] at hjac
    simp only [bilinearD₁_apply]; linear_combination -hjac
  · have hjac := hJ (Ψ m) (Φ n) (fun j ↦ ν * ΨBar m j) (ΦBar n) 0 0 1
    have hdyf : B0 (Ψ m) (fun j ↦ ν * ΨBar m j) = deriv (fun s ↦ F n m x₁ xm₁ s ym₁) y₁ := by
      dsimp only [B0, M, F]; rw [brightTauF_deriv_y1_eq_border μ ν p pBar ξ₀ ξBar₀ η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hqq]; congr 2; ext _ c; rcases c with j | j <;> simp [ΨBar]
    have hgb : B0 (Ψ m) (ΦBar n) = -μ * GB n m x₁ xm₁ y₁ ym₁ := by
      dsimp only [B0, M, GB]; rw [brightTauGB_eq_border μ ν ξ₀ ξBar₀ q qBar η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hp hpBar hpp, ← det_fromBlocks_finOne_smul_bot (-μ)]
      congr 2; ext _ c; rcases c with j | j <;> simp [ΦBar]
    have hg : B0 (Φ n) (fun j ↦ ν * ΨBar m j) = ν * G n m x₁ xm₁ y₁ ym₁ := by
      rw [← hgnm]; exact det_fromBlocks_finOne_smul_bot ν M (Φ n) (ΨBar m)
    have hdyf1 : T (Ψ m) (Φ n) (fun j ↦ ν * ΨBar m j) (ΦBar n) 0 0 1 =
        deriv (fun s ↦ F (n + 1) m x₁ xm₁ s ym₁) y₁ := by
      dsimp only [T, M, F]; rw [brightTauF_succ_deriv_y1_eq_twoBorder μ ν ξ₀ ξBar₀ η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hp hpBar hpp hqq]
      congr 2; ext r c; fin_cases r <;> rcases c with c | c <;> simp [ΨBar, ΦBar]
    simp only [of_zero_finOne] at hjac
    change F n m x₁ xm₁ y₁ ym₁ * T (Ψ m) (Φ n) (fun j ↦ ν * ΨBar m j) (ΦBar n) 0 0 1 =
      B0 (Ψ m) (fun j ↦ ν * ΨBar m j) * B (Φ n) (ΦBar n) 1 -
      B0 (Ψ m) (ΦBar n) * B0 (Φ n) (fun j ↦ ν * ΨBar m j) at hjac
    rw [hdyf1, hdyf, hf1, hgb, hg] at hjac
    simp only [bilinearD₁_apply]; linear_combination hjac
  · have hjac := hJ (Ψ (m - 1)) (Φ n) (fun j ↦ -ν * ΨBar (m + 1) j) (ΦBar n) 0 0 1
    have hdyf : B0 (Ψ (m - 1)) (fun j ↦ -ν * ΨBar (m + 1) j) =
        deriv (fun s ↦ F n m x₁ xm₁ y₁ s) ym₁ := by
      dsimp only [B0, M, F]; rw [brightTauF_deriv_ym1_eq_border μ ν p pBar ξ₀ ξBar₀ η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hq hqBar hqq]; congr 2; ext _ c; rcases c with j | j <;> simp [ΨBar]
    have hgb : B0 (Ψ (m - 1)) (ΦBar n) = -μ * GB n (m - 1) x₁ xm₁ y₁ ym₁ := by
      dsimp only [B0, M, GB]; rw [brightTauGB_pred_right_eq_border μ ν ξ₀ ξBar₀ η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hp hpBar hpp hq hqBar hqq, ← det_fromBlocks_finOne_smul_bot (-μ)]
      congr 2; ext _ c; rcases c with j | j <;> simp [ΦBar]
    have hg : B0 (Φ n) (fun j ↦ -ν * ΨBar (m + 1) j) = -ν * G n (m + 1) x₁ xm₁ y₁ ym₁ := by
      dsimp only [G]; rw [brightTauG_succ_right_eq_border μ ν p pBar ξ₀ ξBar₀ η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hq hqBar hqq]
      exact det_fromBlocks_finOne_smul_bot (-ν) M (Φ n) (ΨBar (m + 1))
    have hdyf1 : T (Ψ (m - 1)) (Φ n) (fun j ↦ -ν * ΨBar (m + 1) j) (ΦBar n) 0 0 1 =
        deriv (fun s ↦ F (n + 1) m x₁ xm₁ y₁ s) ym₁ := by
      dsimp only [T, M, F]; rw [brightTauF_succ_deriv_ym1_eq_twoBorder μ ν ξ₀ ξBar₀ η₀ ηBar₀
        n m x₁ xm₁ y₁ ym₁ hp hpBar hpp hq hqBar hqq]
      congr 2; ext r c; fin_cases r <;> rcases c with c | c <;> simp [ΨBar, ΦBar]
    simp only [of_zero_finOne] at hjac
    change F n m x₁ xm₁ y₁ ym₁ * T (Ψ (m - 1)) (Φ n) (fun j ↦ -ν * ΨBar (m + 1) j) (ΦBar n) 0 0 1 =
      B0 (Ψ (m - 1)) (fun j ↦ -ν * ΨBar (m + 1) j) * B (Φ n) (ΦBar n) 1 -
      B0 (Ψ (m - 1)) (ΦBar n) * B0 (Φ n) (fun j ↦ -ν * ΨBar (m + 1) j) at hjac
    rw [hdyf1, hdyf, hf1, hgb, hg] at hjac
    simp only [bilinearD₂_apply]; linear_combination hjac

end Lemma1

end Papers.arxiv_2111_05718
