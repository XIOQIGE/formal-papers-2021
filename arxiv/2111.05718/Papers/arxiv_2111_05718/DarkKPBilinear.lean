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
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Extended KP Hierarchy Bilinear Identities (Lemma 3)

This module formalizes Section 3.2 of Chen and Feng (`arXiv:2111.05718v1`): the four extended KP
bilinear identities (`\label{KPbilinear1}`--`\label{KPbilinear4}`, Lemma 3) proved directly via
the Jacobi/Desnanot--Jacobi determinant identity and rank-one determinant derivatives without
dividing by `a` or `b` (Remark 3). The dimension reduction, complex conjugate reduction, and
Theorem 2 (Section 3.3) are formalized in `DarkReduction.lean`.

## Main declarations

* `Papers.arxiv_2111_05718.kpTau_swap_ab`
* `Papers.arxiv_2111_05718.kpTau_bilinear1`, `Papers.arxiv_2111_05718.kpTau_bilinear2`,
  `Papers.arxiv_2111_05718.kpTau_bilinear3`, `Papers.arxiv_2111_05718.kpTau_bilinear4`,
  `Papers.arxiv_2111_05718.lemma3_kp_bilinear`

## Source correspondence

* `MTDarkBright20211108.tex` (`arXiv:2111.05718v1`):
  - Section 3.2, Lemma 3 (`\label{KPbilinear1}`--`\label{KPbilinear4}`, lines 634--752) ->
    `lemma3_kp_bilinear`, `kpTau_swap_ab`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_05718

open Complex Matrix

/-! ### 1. Abstract determinant-shift and rank-one derivative identities -/

section AbstractDeterminant

open scoped Matrix.Norms.Frobenius

private abbrev corner2x2 {R : Type*} (d₁₁ d₁₂ d₂₁ d₂₂ : R) : Matrix (Fin 2) (Fin 2) R :=
  of fun r c ↦ if r = 0 then (if c = 0 then d₁₁ else d₁₂) else (if c = 0 then d₂₁ else d₂₂)

private lemma scalar_mul_deriv_det_of_rankOne {m : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin m) ℂ} {t : ℝ} (c : ℂ) (u v : Fin m → ℂ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t)
    (hderiv : ∀ i j, c * deriv (fun s ↦ M s i j) t = u i * v j) :
    c * deriv (fun s ↦ (M s).det) t =
      -(fromBlocks (M t) (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
  rw [deriv_det_eq_trace_adjugate_mul hM, det_fromBlocks_finOne_zero, neg_neg]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hd := hderiv j i
  calc c * ((M t).adjugate i j * deriv (fun s ↦ M s j i) t)
      = (M t).adjugate i j * (c * deriv (fun s ↦ M s j i) t) := by ring
    _ = (M t).adjugate i j * (u j * v i) := by rw [hd]
    _ = v i * ((M t).adjugate i j * u j) := by ring

/-- A square matrix path with differentiable entries has differentiable determinant. -/
lemma differentiableAt_det_of_entries {m : ℕ}
    {M : ℝ → Matrix (Fin m) (Fin m) ℂ} {t : ℝ}
    (hM : ∀ i j, DifferentiableAt ℝ (fun s ↦ M s i j) t) :
    DifferentiableAt ℝ (fun s ↦ (M s).det) t := by
  have hdetC := (Matrix.differentiable_det (𝕜 := ℂ) (n := Fin m) (M t)).hasFDerivAt
  have hM_hd : HasDerivAt M (Matrix.of fun i j ↦ deriv (fun s ↦ M s i j) t) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ (hM i j).hasDerivAt
  exact ((hdetC.restrictScalars ℝ).comp_hasDerivAt t hM_hd).differentiableAt

private def equivSumFinOne (m : ℕ) : (Fin m ⊕ Fin 1) ⊕ Fin 1 ≃ Fin m ⊕ Fin 2 where
  toFun
    | Sum.inl (Sum.inl i) => Sum.inl i
    | Sum.inl (Sum.inr _) => Sum.inr 0
    | Sum.inr _ => Sum.inr 1
  invFun
    | Sum.inl i => Sum.inl (Sum.inl i)
    | Sum.inr 0 => Sum.inl (Sum.inr 0)
    | Sum.inr 1 => Sum.inr 0
  left_inv
    | Sum.inl (Sum.inl _) => rfl
    | Sum.inl (Sum.inr j) => by fin_cases j; rfl
    | Sum.inr j => by fin_cases j; rfl
  right_inv
    | Sum.inl _ => rfl
    | Sum.inr j => by fin_cases j <;> rfl

private lemma det_submatrix_swap_col {R : Type*} [CommRing R]
    {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n R) {i j : n} (hij : i ≠ j) :
    (A.submatrix id (Equiv.swap i j)).det = -A.det := by
  have hT : (A.submatrix id (Equiv.swap i j))ᵀ = Aᵀ.submatrix (Equiv.swap i j) id := rfl
  rw [← det_transpose (A.submatrix id (Equiv.swap i j)), hT,
    Matrix.det_permute, Equiv.Perm.sign_swap hij, det_transpose]
  simp

private lemma det_add_vecMulVec_eq_border_negOne {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (u v : Fin m → R) :
    (M + vecMulVec u v).det =
      -(fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (of fun (_ _ : Fin 1) ↦ (-1 : R))).det := by
  rw [det_add_vecMulVec_eq_border, det_fromBlocks_finOne, det_fromBlocks_finOne]
  have hneg : (fun s ↦ -v s) ⬝ᵥ (M.adjugate *ᵥ u) = -(v ⬝ᵥ (M.adjugate *ᵥ u)) := by
    simp [dotProduct]
  rw [hneg]; ring

private lemma det_sub_smul_vecMulVec_eq {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (c : R) (u v : Fin m → R) :
    (M - vecMulVec (c • u) v).det =
      M.det + c * (fromBlocks M (of fun r (_ : Fin 1) ↦ u r) (of fun (_ : Fin 1) s ↦ v s)
        (0 : Matrix (Fin 1) (Fin 1) R)).det := by
  rw [det_sub_vecMulVec_eq_border, det_fromBlocks_finOne, det_fromBlocks_finOne_zero,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]; ring

private lemma det_sub_rankOne_shift_left {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (u₁ u₂ v₁ v₂ : Fin m → R) (a : R) :
    -(fromBlocks (M - vecMulVec (a • u₂) v₂) (of fun r (_ : Fin 1) ↦ u₁ r + a * u₂ r)
      (of fun (_ : Fin 1) s ↦ v₁ s - a * v₂ s) (0 : Matrix (Fin 1) (Fin 1) R)).det =
      -(fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (0 : Matrix (Fin 1) (Fin 1) R)).det +
      a * (M - vecMulVec (a • u₂) v₂).det -
      a * (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (corner2x2 0 1 (-1) 0)).det := by
  let M' := M - vecMulVec (a • u₂) v₂
  let B : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
    fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
      (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (corner2x2 0 1 (-1) 0)
  let L₁ : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
    fromBlocks 1 (of fun r c ↦ if c = 0 then 0 else -(a * u₂ r)) 0 (corner2x2 1 (-a) 0 1)
  let R₁ : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R := fromBlocks 1 0 0 (corner2x2 1 (-1) 0 a)
  let K : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
    fromBlocks M' (of fun r c ↦ if c = 0 then u₁ r + a * u₂ r else -u₁ r)
      (of fun r c ↦ if r = 0 then v₁ c - a * v₂ c else v₂ c) (corner2x2 a 0 (-1) 1)
  have hK : L₁ * B * R₁ = K := by
    simp only [L₁, B, R₁, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
      Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    ext (r | r) (c | c)
    · simp [K, M', Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, sub_eq_add_neg]; ring
    · (fin_cases c <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]); ring
    · (fin_cases r <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]); ring
    · fin_cases r <;> fin_cases c <;> simp [K, Matrix.mul_apply, Fin.sum_univ_two]
  have haB : a * B.det = K.det := by
    rw [← hK, det_mul, det_mul, show L₁.det = 1 by simp [L₁, Matrix.det_fin_two],
      show R₁.det = a by simp [R₁, Matrix.det_fin_two], one_mul, mul_comm]
  let colA : Fin m ⊕ Fin 2 → R := Sum.elim (fun _ ↦ 0) (fun r ↦ if r = 0 then 0 else 1)
  let colB : Fin m ⊕ Fin 2 → R := Sum.elim (fun r ↦ -u₁ r) (fun _ ↦ 0)
  have hsplit : K.det = (K.updateCol (Sum.inr 1) colA).det +
      (K.updateCol (Sum.inr 1) colB).det := by
    rw [← Matrix.det_updateCol_add]; congr 1
    ext (r | r) (c | c) <;> (try fin_cases r) <;> (try fin_cases c) <;> simp [K, colA, colB]
  let e := equivSumFinOne m
  have hA : (K.updateCol (Sum.inr 1) colA).det = M'.det * a +
      (fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + a * u₂ r)
        (of fun (_ : Fin 1) s ↦ v₁ s - a * v₂ s) (0 : Matrix (Fin 1) (Fin 1) R)).det := by
    have hsub : (K.updateCol (Sum.inr 1) colA).submatrix e e =
        fromBlocks
          (fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + a * u₂ r)
            (of fun (_ : Fin 1) s ↦ v₁ s - a * v₂ s) (of fun _ _ ↦ a))
          0 (of fun (_ : Fin 1) s ↦ Sum.elim v₂ (fun _ ↦ (-1 : R)) s)
          (1 : Matrix (Fin 1) (Fin 1) R) := by
      ext ((r | r) | r) ((c | c) | c) <;> (try fin_cases r) <;> (try fin_cases c) <;>
        simp [K, colA, e, equivSumFinOne]
    have hdet := congrArg Matrix.det hsub
    rw [Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one,
      mul_one, det_fromBlocks_finOne] at hdet
    rw [det_fromBlocks_finOne_zero, hdet]; ring
  have hB : (K.updateCol (Sum.inr 1) colB).det =
      -(fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
        (0 : Matrix (Fin 1) (Fin 1) R)).det := by
    let K_B : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
      fromBlocks M' (of fun r c ↦ if c = 0 then u₁ r + a * u₂ r else -u₁ r)
        (of fun r c ↦ if r = 0 then v₁ c - a * v₂ c else v₂ c) (corner2x2 a 0 (-1) 0)
    have hKB : K.updateCol (Sum.inr 1) colB = K_B := by
      ext (r | r) (c | c) <;> (try fin_cases r) <;> (try fin_cases c) <;> simp [K, K_B, colB]
    let L₂ : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
      fromBlocks 1 (of fun r c ↦ if c = 0 then 0 else a * u₂ r) 0 (corner2x2 1 a 0 1)
    let R₂ : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R := fromBlocks 1 0 0 (corner2x2 1 0 1 1)
    let W : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
      fromBlocks M (of fun r c ↦ if c = 0 then 0 else -u₁ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (corner2x2 0 0 (-1) 0)
    have hW : L₂ * K_B * R₂ = W := by
      simp only [L₂, K_B, R₂, fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul,
        Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
      ext (r | r) (c | c)
      · simp [M', W, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply, sub_eq_add_neg]; ring
      · fin_cases c <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases r <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
      · fin_cases r <;> fin_cases c <;> simp [W, Matrix.mul_apply, Fin.sum_univ_two]
    have hsw := det_submatrix_swap_col W (i := Sum.inr (0 : Fin 2)) (j := Sum.inr (1 : Fin 2))
      (by simp)
    let sw := Equiv.swap (Sum.inr (0 : Fin 2) : Fin m ⊕ Fin 2) (Sum.inr (1 : Fin 2))
    have hsub : (W.submatrix id sw).submatrix e e =
        fromBlocks
          (fromBlocks M (of fun r (_ : Fin 1) ↦ -u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s) 0)
          0 (of fun (_ : Fin 1) s ↦ Sum.elim v₂ (fun _ ↦ 0) s) (of fun _ _ ↦ (-1 : R)) := by
      ext ((r | r) | r) ((c | c) | c) <;> (try fin_cases r) <;> (try fin_cases c) <;>
        simp [W, e, sw, equivSumFinOne, Equiv.swap_apply_def]
    have hsub_det := congrArg Matrix.det hsub
    rw [Matrix.det_submatrix_equiv_self, hsw, Matrix.det_fromBlocks_zero₁₂,
      Matrix.det_unique (of fun (_ _ : Fin 1) ↦ (-1 : R)), of_apply,
      det_fromBlocks_finOne_zero,
      show (fun r ↦ -u₁ r) = -u₁ from rfl, Matrix.mulVec_neg, dotProduct_neg, neg_neg]
      at hsub_det
    have hW_det := congrArg Matrix.det hW
    rw [det_mul, det_mul, show L₂.det = 1 by simp [L₂, Matrix.det_fin_two],
      show R₂.det = 1 by simp [R₂, Matrix.det_fin_two], one_mul, mul_one] at hW_det
    rw [hKB, hW_det, det_fromBlocks_finOne_zero]
    linear_combination -hsub_det
  linear_combination haB + hsplit + hA + hB

private lemma det_sub_rankOne_shift_right {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (u₁ u₂ v₁ v₂ : Fin m → R) (c : R) :
    (fromBlocks (M - vecMulVec u₂ v₂) (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
        (of fun (_ : Fin 1) s ↦ v₂ s - c * v₁ s) (0 : Matrix (Fin 1) (Fin 1) R)).det -
      (M - vecMulVec u₂ v₂).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ (-1 : R))).det -
      c * (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (corner2x2 0 0 (-1) 1)).det := by
  let M' := M - vecMulVec u₂ v₂
  let A : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) R :=
    fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
      (of fun (_ : Fin 1) s ↦ v₂ s - c * v₁ s) (of fun (_ _ : Fin 1) ↦ (-1 : R))
  have hA_lhs : A.det = (fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
      (of fun (_ : Fin 1) s ↦ v₂ s - c * v₁ s) (0 : Matrix (Fin 1) (Fin 1) R)).det - M'.det := by
    rw [det_fromBlocks_finOne, det_fromBlocks_finOne_zero]; ring
  let row1 : Fin m ⊕ Fin 1 → R := Sum.elim v₂ (fun _ ↦ (-1 : R))
  let row2 : Fin m ⊕ Fin 1 → R := Sum.elim (fun s ↦ -(c * v₁ s)) (fun _ ↦ 0)
  have hsplit : A.det = (A.updateRow (Sum.inr 0) row1).det +
      (A.updateRow (Sum.inr 0) row2).det := by
    rw [← Matrix.det_updateRow_add]; congr 1
    ext (r | r) (s | s) <;> (try fin_cases r) <;> (try fin_cases s) <;>
      simp [A, row1, row2, sub_eq_add_neg]
  have h1 : (A.updateRow (Sum.inr 0) row1).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₂ s)
        (of fun (_ _ : Fin 1) ↦ (-1 : R))).det := by
    convert det_fromBlocks_add_rowMul_finOne M u₁ v₂ (-u₂) (-1) using 2
    ext (r | r) (s | s) <;> (try fin_cases r) <;> (try fin_cases s) <;>
      simp [A, M', row1, vecMulVec_apply, sub_eq_add_neg, Matrix.updateRow_apply]
  have h2 : (A.updateRow (Sum.inr 0) row2).det =
      -c * (fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
        (of fun (_ : Fin 1) s ↦ v₁ s) (0 : Matrix (Fin 1) (Fin 1) R)).det := by
    have heq : A.updateRow (Sum.inr 0) row2 =
        fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
          (of fun (_ : Fin 1) s ↦ -(c * v₁ s)) (0 : Matrix (Fin 1) (Fin 1) R) := by
      ext (r | r) (s | s) <;> (try fin_cases r) <;> (try fin_cases s) <;>
        simp [A, row2, Matrix.updateRow_apply]
    rw [heq, det_fromBlocks_finOne_zero, det_fromBlocks_finOne_zero]
    have hdot : (fun s ↦ -(c * v₁ s)) ⬝ᵥ (M'.adjugate *ᵥ (fun r ↦ u₁ r + u₂ r)) =
        -(c * (v₁ ⬝ᵥ (M'.adjugate *ᵥ (fun r ↦ u₁ r + u₂ r)))) := by
      simp [dotProduct, Finset.mul_sum, mul_assoc]
    rw [hdot]; ring
  let B₂ : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
    fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
      (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (corner2x2 0 0 (-1) 1)
  let L₃ : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) R :=
    fromBlocks 1 (of fun r c ↦ if c = 0 then 0 else -u₂ r) 0 1
  let e := equivSumFinOne m
  have hB₂ : (L₃ * B₂).submatrix e e =
      fromBlocks (fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
        (of fun (_ : Fin 1) s ↦ v₁ s) (0 : Matrix (Fin 1) (Fin 1) R))
        0 (of fun (_ : Fin 1) s ↦ Sum.elim v₂ (fun _ ↦ (-1 : R)) s)
        (1 : Matrix (Fin 1) (Fin 1) R) := by
    simp only [L₃, B₂, fromBlocks_multiply, Matrix.one_mul, Matrix.zero_mul, zero_add]
    ext ((r | r) | r) ((s | s) | s) <;> (try fin_cases r) <;> (try fin_cases s) <;>
      simp [M', e, equivSumFinOne, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply,
        sub_eq_add_neg]
  have hB₂_det : B₂.det = (fromBlocks M' (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
      (of fun (_ : Fin 1) s ↦ v₁ s) (0 : Matrix (Fin 1) (Fin 1) R)).det := by
    have hmul := congrArg Matrix.det hB₂
    rwa [Matrix.det_submatrix_equiv_self, det_mul, show L₃.det = 1 by simp [L₃], one_mul,
      Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one] at hmul
  linear_combination -hA_lhs + hsplit + h1 + h2 + c * hB₂_det

private lemma det_jacobi_corner2x2 {R : Type*} [CommRing R] {m : ℕ}
    (M : Matrix (Fin m) (Fin m) R) (u₁ u₂ v₁ v₂ : Fin m → R) (d₁₂ d₂₁ d₂₂ : R) :
    M.det * (fromBlocks M (of fun r c ↦ if c = 0 then u₁ r else u₂ r)
        (of fun r c ↦ if r = 0 then v₁ c else v₂ c) (corner2x2 0 d₁₂ d₂₁ d₂₂)).det =
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r)
        (of fun (_ : Fin 1) s ↦ v₁ s) (0 : Matrix (Fin 1) (Fin 1) R)).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r)
        (of fun (_ : Fin 1) s ↦ v₂ s) (of fun (_ _ : Fin 1) ↦ d₂₂)).det -
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₁ r)
        (of fun (_ : Fin 1) s ↦ v₂ s) (of fun (_ _ : Fin 1) ↦ d₂₁)).det *
      (fromBlocks M (of fun r (_ : Fin 1) ↦ u₂ r)
        (of fun (_ : Fin 1) s ↦ v₁ s) (of fun (_ _ : Fin 1) ↦ d₁₂)).det := by
  convert det_jacobi_twoBorder_zeroCorner M u₁ u₂ v₁ v₂ d₁₂ d₂₁ d₂₂ using 5
  ext r c; fin_cases r <;> fin_cases c <;> rfl

private lemma bilinear_jacobi_type1 {m : ℕ}
    {M₀ M₁ : ℝ → Matrix (Fin m) (Fin m) ℂ} {t : ℝ}
    (u₁ u₂ v₁ v₂ : Fin m → ℂ) (a : ℂ)
    (hM₀ : ∀ i j, DifferentiableAt ℝ (fun s ↦ M₀ s i j) t)
    (hM₁ : ∀ i j, DifferentiableAt ℝ (fun s ↦ M₁ s i j) t)
    (hM₁_eq : M₁ t = M₀ t - vecMulVec (a • u₂) v₂)
    (hdM₀ : ∀ i j, deriv (fun s ↦ M₀ s i j) t = u₁ i * v₁ j)
    (hdM₁ : ∀ i j, deriv (fun s ↦ M₁ s i j) t = (u₁ i + a * u₂ i) * (v₁ j - a * v₂ j)) :
    bilinearD (fun s ↦ (M₀ s).det) (fun s ↦ (M₁ s).det) t +
      a * (M₀ t).det * (M₁ t).det =
      a * (M₀ t + vecMulVec u₁ v₂).det * (M₀ t - vecMulVec u₂ v₁).det := by
  have hd0 := deriv_det_of_rankOne u₁ v₁ hM₀ hdM₀
  have hd1 := deriv_det_of_rankOne (fun r ↦ u₁ r + a * u₂ r) (fun s ↦ v₁ s - a * v₂ s) hM₁ hdM₁
  rw [hM₁_eq] at hd1
  have hjac := det_jacobi_corner2x2 (M₀ t) u₁ u₂ v₁ v₂ 1 (-1) 0
  rw [show (of fun (_ _ : Fin 1) ↦ (0 : ℂ)) = 0 by ext _ _; rfl] at hjac
  simp only [bilinearD_apply]
  rw [hM₁_eq, hd0, hd1, det_sub_rankOne_shift_left (M₀ t) u₁ u₂ v₁ v₂ a,
    det_add_vecMulVec_eq_border_negOne (M₀ t) u₁ v₂, det_sub_vecMulVec_eq_border (M₀ t) u₂ v₁]
  linear_combination a * hjac -
    (fromBlocks (M₀ t) (of fun r (_ : Fin 1) ↦ u₁ r) (of fun (_ : Fin 1) s ↦ v₁ s)
      (0 : Matrix (Fin 1) (Fin 1) ℂ)).det * det_sub_smul_vecMulVec_eq (M₀ t) a u₂ v₂

private lemma bilinear_jacobi_type2 {m : ℕ}
    {M₀ M₁ : ℝ → Matrix (Fin m) (Fin m) ℂ} {t : ℝ}
    (u₁ u₂ v₁ v₂ : Fin m → ℂ) (c : ℂ)
    (hM₀ : ∀ i j, DifferentiableAt ℝ (fun s ↦ M₀ s i j) t)
    (hM₁ : ∀ i j, DifferentiableAt ℝ (fun s ↦ M₁ s i j) t)
    (hM₁_eq : M₁ t = M₀ t - vecMulVec u₂ v₂)
    (hdM₀ : ∀ i j, deriv (fun s ↦ M₀ s i j) t = u₁ i * v₁ j)
    (hdM₁ : ∀ i j, c * deriv (fun s ↦ M₁ s i j) t = -(u₁ i + u₂ i) * (v₂ j - c * v₁ j)) :
    c * bilinearD (fun s ↦ (M₀ s).det) (fun s ↦ (M₁ s).det) t +
      (M₀ t).det * (M₁ t).det =
      (M₀ t + vecMulVec u₁ v₂).det * (M₀ t - vecMulVec (c • u₂) v₁).det := by
  have hd0 := deriv_det_of_rankOne u₁ v₁ hM₀ hdM₀
  have hd1 := scalar_mul_deriv_det_of_rankOne c (fun r ↦ -(u₁ r + u₂ r))
    (fun s ↦ v₂ s - c * v₁ s) hM₁ hdM₁
  have hflip : -(fromBlocks (M₁ t) (of fun r (_ : Fin 1) ↦ -(u₁ r + u₂ r))
      (of fun (_ : Fin 1) s ↦ v₂ s - c * v₁ s) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det =
      (fromBlocks (M₁ t) (of fun r (_ : Fin 1) ↦ u₁ r + u₂ r)
        (of fun (_ : Fin 1) s ↦ v₂ s - c * v₁ s) (0 : Matrix (Fin 1) (Fin 1) ℂ)).det := by
    rw [det_fromBlocks_finOne_zero, det_fromBlocks_finOne_zero,
      show (fun r ↦ -(u₁ r + u₂ r)) = -(fun r ↦ u₁ r + u₂ r) from rfl,
      Matrix.mulVec_neg, dotProduct_neg]; ring
  rw [hflip, hM₁_eq] at hd1
  have hjac := det_jacobi_corner2x2 (M₀ t) u₁ u₂ v₁ v₂ 0 (-1) 1
  rw [show (of fun (_ _ : Fin 1) ↦ (0 : ℂ)) = 0 by ext _ _; rfl] at hjac
  simp only [bilinearD_apply]
  rw [show c * (deriv (fun s ↦ (M₀ s).det) t * (M₁ t).det -
      (M₀ t).det * deriv (fun s ↦ (M₁ s).det) t) + (M₀ t).det * (M₁ t).det =
      c * deriv (fun s ↦ (M₀ s).det) t * (M₁ t).det -
      (M₀ t).det * (c * deriv (fun s ↦ (M₁ s).det) t - (M₁ t).det) by ring,
    hd0, hd1, hM₁_eq, det_sub_rankOne_shift_right (M₀ t) u₁ u₂ v₁ v₂ c,
    det_add_vecMulVec_eq_border_negOne (M₀ t) u₁ v₂,
    det_sub_smul_vecMulVec_eq (M₀ t) c u₂ v₁, det_sub_vecMulVec_eq_border (M₀ t) u₂ v₂]
  linear_combination c * hjac

end AbstractDeterminant

/-! ### 2. Extended KP Gram matrices, shift rules, and Lemma 3 -/

section ExtendedKPBilinear

/-- Underlying `N × N` Gram matrix for the extended KP tau function `kpTau`. -/
@[expose] noncomputable def kpMat (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j ↦
    (if i = j then (1 : ℂ) else 0) +
      (I * p i / (p i + pBar j)) *
        kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb *
        kpPsi (pBar j) a b (ξBar₀ j) n k l x₁ xm₁ ta tb

/-- Pointwise entry formula for `kpMat`. -/
lemma kpMat_apply (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) (i j : Fin N) :
    kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb i j =
      (if i = j then (1 : ℂ) else 0) +
        (I * p i / (p i + pBar j)) *
          kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb *
          kpPsi (pBar j) a b (ξBar₀ j) n k l x₁ xm₁ ta tb := rfl

/-- Rewrites `kpTau` as the determinant of `kpMat`. -/
lemma kpTau_eq_det_kpMat (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      (kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb).det := by
  rw [kpTau_def]; rfl

/-- Parameter swap symmetry `(a, k, t_a) ↔ (b, l, t_b)` for `kpTau`. -/
theorem kpTau_swap_ab (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpTau N p pBar ξ₀ ξBar₀ b a n l k x₁ xm₁ tb ta =
      kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb := by
  rw [kpTau_def, kpTau_def]
  refine congrArg Matrix.det ?_; ext i j
  simp only [Matrix.of_apply, kpPhi_apply, kpPsi_apply]
  rw [show kpXi (p i) b a (ξ₀ i) x₁ xm₁ tb ta = kpXi (p i) a b (ξ₀ i) x₁ xm₁ ta tb by
      simp only [kpXi_apply]; ring,
    show kpXiBar (pBar j) b a (ξBar₀ j) x₁ xm₁ tb ta =
      kpXiBar (pBar j) a b (ξBar₀ j) x₁ xm₁ ta tb by simp only [kpXiBar_apply]; ring]
  ring

private lemma kpPhi_add_n {p a b ξ₀ : ℂ} (hp : p ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPhi p a b ξ₀ (n + 1) k l x₁ xm₁ ta tb = p * kpPhi p a b ξ₀ n k l x₁ xm₁ ta tb := by
  simp only [kpPhi_apply, zpow_add_one₀ hp]; ring

/-- Backward `n`-shift relation for `kpPhi`. -/
lemma kpPhi_sub_n {p a b ξ₀ : ℂ} (hp : p ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPhi p a b ξ₀ (n - 1) k l x₁ xm₁ ta tb = p⁻¹ * kpPhi p a b ξ₀ n k l x₁ xm₁ ta tb := by
  simp only [kpPhi_apply, zpow_sub_one₀ hp]; ring

/-- Forward `k`-shift relation for `kpPhi`. -/
lemma kpPhi_add_k {p a b ξ₀ : ℂ} (hpa : p - a ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPhi p a b ξ₀ n (k + 1) l x₁ xm₁ ta tb = (p - a) * kpPhi p a b ξ₀ n k l x₁ xm₁ ta tb := by
  simp only [kpPhi_apply, zpow_add_one₀ hpa]; ring

private lemma kpPhi_sub_k {p a b ξ₀ : ℂ} (hpa : p - a ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPhi p a b ξ₀ n (k - 1) l x₁ xm₁ ta tb = (p - a)⁻¹ * kpPhi p a b ξ₀ n k l x₁ xm₁ ta tb := by
  simp only [kpPhi_apply, zpow_sub_one₀ hpa]; ring

/-- Forward `l`-shift relation for `kpPhi`. -/
lemma kpPhi_add_l {p a b ξ₀ : ℂ} (hpb : p - b ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPhi p a b ξ₀ n k (l + 1) x₁ xm₁ ta tb = (p - b) * kpPhi p a b ξ₀ n k l x₁ xm₁ ta tb := by
  simp only [kpPhi_apply, zpow_add_one₀ hpb]; ring

private lemma kpPsi_add_n {pBar a b ξBar₀ : ℂ} (hpBar : pBar ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPsi pBar a b ξBar₀ (n + 1) k l x₁ xm₁ ta tb =
      (-1 / pBar) * kpPsi pBar a b ξBar₀ n k l x₁ xm₁ ta tb := by
  rw [kpPsi_apply, kpPsi_apply, zpow_add_one₀ (div_ne_zero (by norm_num) hpBar)]; ring

/-- Backward `n`-shift relation for `kpPsi`. -/
lemma kpPsi_sub_n {pBar a b ξBar₀ : ℂ} (hpBar : pBar ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpPsi pBar a b ξBar₀ (n - 1) k l x₁ xm₁ ta tb =
      (-pBar) * kpPsi pBar a b ξBar₀ n k l x₁ xm₁ ta tb := by
  rw [kpPsi_apply, kpPsi_apply, zpow_sub_one₀ (div_ne_zero (by norm_num) hpBar)]; field_simp

/-- Forward `k`-shift relation for `kpPsi`. -/
lemma kpPsi_add_k {pBar a b ξBar₀ : ℂ} (hpBa : pBar + a ≠ 0) (n k l : ℤ)
    (x₁ xm₁ ta tb : ℝ) :
    kpPsi pBar a b ξBar₀ n (k + 1) l x₁ xm₁ ta tb =
      (-1 / (pBar + a)) * kpPsi pBar a b ξBar₀ n k l x₁ xm₁ ta tb := by
  rw [kpPsi_apply, kpPsi_apply, zpow_add_one₀ (div_ne_zero (by norm_num) hpBa)]; ring

/-- Forward `l`-shift relation for `kpPsi`. -/
lemma kpPsi_add_l {pBar a b ξBar₀ : ℂ} (hpBb : pBar + b ≠ 0) (n k l : ℤ)
    (x₁ xm₁ ta tb : ℝ) :
    kpPsi pBar a b ξBar₀ n k (l + 1) x₁ xm₁ ta tb =
      (-1 / (pBar + b)) * kpPsi pBar a b ξBar₀ n k l x₁ xm₁ ta tb := by
  rw [kpPsi_apply, kpPsi_apply, zpow_add_one₀ (div_ne_zero (by norm_num) hpBb)]; ring

private lemma hasDerivAt_of_affine_sub {f : ℝ → ℂ} (c : ℂ) (x : ℝ)
    (hf : ∀ s : ℝ, f s - f 0 = c * (s : ℂ)) : HasDerivAt f c x := by
  have heq : f = fun s : ℝ ↦ c * (s : ℂ) + f 0 := funext fun s ↦ eq_add_of_sub_eq (hf s)
  rw [heq]; simpa using (((hasDerivAt_id x).ofReal_comp).const_mul c).add_const (f 0)

/-- Derivative of `kpXi` with respect to `x₁`. -/
lemma kpXi_hasDerivAt_x₁ (p a b ξ₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXi p a b ξ₀ s xm₁ ta tb) p x₁ :=
  hasDerivAt_of_affine_sub p x₁ fun s ↦ by simp only [kpXi_apply, ofReal_zero]; ring

/-- Derivative of `kpXi` with respect to `x_{-1}`. -/
lemma kpXi_hasDerivAt_xm₁ (p a b ξ₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXi p a b ξ₀ x₁ s ta tb) (1 / p) xm₁ :=
  hasDerivAt_of_affine_sub (1 / p) xm₁ fun s ↦ by simp only [kpXi_apply, ofReal_zero]; ring

/-- Derivative of `kpXi` with respect to `t_a`. -/
lemma kpXi_hasDerivAt_ta (p a b ξ₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXi p a b ξ₀ x₁ xm₁ s tb) (1 / (p - a)) ta :=
  hasDerivAt_of_affine_sub (1 / (p - a)) ta fun s ↦ by simp only [kpXi_apply, ofReal_zero]; ring

/-- Derivative of `kpXi` with respect to `t_b`. -/
lemma kpXi_hasDerivAt_tb (p a b ξ₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXi p a b ξ₀ x₁ xm₁ ta s) (1 / (p - b)) tb :=
  hasDerivAt_of_affine_sub (1 / (p - b)) tb fun s ↦ by simp only [kpXi_apply, ofReal_zero]; ring

/-- Derivative of `kpXiBar` with respect to `x₁`. -/
lemma kpXiBar_hasDerivAt_x₁ (pBar a b ξBar₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXiBar pBar a b ξBar₀ s xm₁ ta tb) pBar x₁ :=
  hasDerivAt_of_affine_sub pBar x₁ fun s ↦ by simp only [kpXiBar_apply, ofReal_zero]; ring

/-- Derivative of `kpXiBar` with respect to `x_{-1}`. -/
lemma kpXiBar_hasDerivAt_xm₁ (pBar a b ξBar₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXiBar pBar a b ξBar₀ x₁ s ta tb) (1 / pBar) xm₁ :=
  hasDerivAt_of_affine_sub (1 / pBar) xm₁ fun s ↦ by simp only [kpXiBar_apply, ofReal_zero]; ring

/-- Derivative of `kpXiBar` with respect to `t_a`. -/
lemma kpXiBar_hasDerivAt_ta (pBar a b ξBar₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXiBar pBar a b ξBar₀ x₁ xm₁ s tb) (1 / (pBar + a)) ta :=
  hasDerivAt_of_affine_sub _ ta fun s ↦ by simp only [kpXiBar_apply, ofReal_zero]; ring

/-- Derivative of `kpXiBar` with respect to `t_b`. -/
lemma kpXiBar_hasDerivAt_tb (pBar a b ξBar₀ : ℂ) (x₁ xm₁ ta tb : ℝ) :
    HasDerivAt (fun s ↦ kpXiBar pBar a b ξBar₀ x₁ xm₁ ta s) (1 / (pBar + b)) tb :=
  hasDerivAt_of_affine_sub _ tb fun s ↦ by simp only [kpXiBar_apply, ofReal_zero]; ring

/-- Derivative of an entry of `kpMat` along a differentiable path of flow variables. -/
lemma kpMat_entry_hasDerivAt {δ K p pBar a b ξ₀ ξBar₀ : ℂ} {n k l : ℤ}
    {x₁ xm₁ ta tb : ℝ → ℝ} {d₁ d₂ : ℂ} {t : ℝ}
    (h1 : HasDerivAt (fun r ↦ kpXi p a b ξ₀ (x₁ r) (xm₁ r) (ta r) (tb r)) d₁ t)
    (h2 : HasDerivAt (fun r ↦ kpXiBar pBar a b ξBar₀ (x₁ r) (xm₁ r) (ta r) (tb r)) d₂ t) :
    HasDerivAt
      (fun r ↦ δ + K * kpPhi p a b ξ₀ n k l (x₁ r) (xm₁ r) (ta r) (tb r) *
        kpPsi pBar a b ξBar₀ n k l (x₁ r) (xm₁ r) (ta r) (tb r))
      (K * (d₁ + d₂) * kpPhi p a b ξ₀ n k l (x₁ t) (xm₁ t) (ta t) (tb t) *
        kpPsi pBar a b ξBar₀ n k l (x₁ t) (xm₁ t) (ta t) (tb t)) t := by
  have hf : (fun r ↦ δ + K * kpPhi p a b ξ₀ n k l (x₁ r) (xm₁ r) (ta r) (tb r) *
      kpPsi pBar a b ξBar₀ n k l (x₁ r) (xm₁ r) (ta r) (tb r)) =
      fun r ↦ δ + (K * (p ^ n * (p - a) ^ k * (p - b) ^ l) *
        ((-1 / pBar) ^ n * (-1 / (pBar + a)) ^ k * (-1 / (pBar + b)) ^ l)) *
        (Complex.exp (kpXi p a b ξ₀ (x₁ r) (xm₁ r) (ta r) (tb r)) *
         Complex.exp (kpXiBar pBar a b ξBar₀ (x₁ r) (xm₁ r) (ta r) (tb r))) := by
    ext r; simp only [kpPhi_apply, kpPsi_apply]; ring
  rw [hf]
  convert ((h1.cexp.mul h2.cexp).const_mul _).const_add δ using 1
  simp only [kpPhi_apply, kpPsi_apply]; ring

/-- Derivative of `kpMat` entries with respect to `x₁`. -/
lemma kpMat_hasDerivAt_x₁ {N : ℕ} {p pBar ξ₀ ξBar₀ : Fin N → ℂ} {a b : ℂ}
    (hp : ∀ i, p i ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b n k l s xm₁ ta tb i j)
      ((I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb) *
        kpPsi (pBar j) a b (ξBar₀ j) n k l x₁ xm₁ ta tb) x₁ := by
  simp only [kpMat, Matrix.of_apply]
  refine (kpMat_entry_hasDerivAt (n := n) (k := k) (l := l) (x₁ := fun s ↦ s)
    (xm₁ := fun _ ↦ xm₁) (ta := fun _ ↦ ta) (tb := fun _ ↦ tb)
    (kpXi_hasDerivAt_x₁ _ _ _ _ _ _ _ _) (kpXiBar_hasDerivAt_x₁ _ _ _ _ _ _ _ _)).congr_deriv ?_
  rw [kpPhi_add_n (hp i)]; have := hpp i j; field_simp

/-- Derivative of `kpMat` entries with respect to `x_{-1}`. -/
lemma kpMat_hasDerivAt_xm₁ {N : ℕ} {p pBar ξ₀ ξBar₀ : Fin N → ℂ} {a b : ℂ}
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ s ta tb i j)
      (-(I * kpPhi (p i) a b (ξ₀ i) n k l x₁ xm₁ ta tb) *
        kpPsi (pBar j) a b (ξBar₀ j) (n + 1) k l x₁ xm₁ ta tb) xm₁ := by
  simp only [kpMat, Matrix.of_apply]
  refine (kpMat_entry_hasDerivAt (n := n) (k := k) (l := l) (x₁ := fun _ ↦ x₁)
    (xm₁ := fun s ↦ s) (ta := fun _ ↦ ta) (tb := fun _ ↦ tb)
    (kpXi_hasDerivAt_xm₁ _ _ _ _ _ _ _ _)
    (kpXiBar_hasDerivAt_xm₁ _ _ _ _ _ _ _ _)).congr_deriv ?_
  rw [kpPsi_add_n (hpBar j)]; have := hp i; have := hpBar j; have := hpp i j; field_simp; ring

private lemma kpMat_hasDerivAt_ta {N : ℕ} {p pBar ξ₀ ξBar₀ : Fin N → ℂ} {a b : ℂ}
    (hp : ∀ i, p i ≠ 0) (hpa : ∀ i, p i - a ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (hpp : ∀ i j, p i + pBar j ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ s tb i j)
      (-(I * kpPhi (p i) a b (ξ₀ i) (n + 1) (k - 1) l x₁ xm₁ ta tb) *
        kpPsi (pBar j) a b (ξBar₀ j) n (k + 1) l x₁ xm₁ ta tb) ta := by
  simp only [kpMat, Matrix.of_apply]
  refine (kpMat_entry_hasDerivAt (n := n) (k := k) (l := l) (x₁ := fun _ ↦ x₁)
    (xm₁ := fun _ ↦ xm₁) (ta := fun s ↦ s) (tb := fun _ ↦ tb)
    (kpXi_hasDerivAt_ta _ _ _ _ _ _ _ _) (kpXiBar_hasDerivAt_ta _ _ _ _ _ _ _ _)).congr_deriv ?_
  rw [kpPhi_add_n (hp i), kpPhi_sub_k (hpa i), kpPsi_add_k (hpBa j)]
  have := hpa i; have := hpBa j; have := hpp i j; field_simp; ring

private lemma kpMat_shift_add {N : ℕ} {p pBar ξ₀ ξBar₀ : Fin N → ℂ} {a b : ℂ}
    {n₁ k₁ l₁ n₂ k₂ l₂ : ℤ} {x₁ xm₁ ta tb : ℝ} (u v : Fin N → ℂ)
    (h : ∀ i j, (I * p i / (p i + pBar j)) *
        kpPhi (p i) a b (ξ₀ i) n₁ k₁ l₁ x₁ xm₁ ta tb *
        kpPsi (pBar j) a b (ξBar₀ j) n₁ k₁ l₁ x₁ xm₁ ta tb =
      (I * p i / (p i + pBar j)) *
        kpPhi (p i) a b (ξ₀ i) n₂ k₂ l₂ x₁ xm₁ ta tb *
        kpPsi (pBar j) a b (ξBar₀ j) n₂ k₂ l₂ x₁ xm₁ ta tb + u i * v j) :
    kpMat N p pBar ξ₀ ξBar₀ a b n₁ k₁ l₁ x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b n₂ k₂ l₂ x₁ xm₁ ta tb + vecMulVec u v := by
  ext i j; simp only [kpMat, Matrix.add_apply, Matrix.of_apply, vecMulVec_apply, h i j]; ring

private lemma kpMat_shift_n (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb +
      vecMulVec (fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb)
        (fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) (n + 1) k l x₁ xm₁ ta tb) :=
  kpMat_shift_add _ _ fun i j ↦ by
    rw [kpPhi_add_n (hp i), kpPsi_add_n (hpBar j)]; have := hpBar j; have := hpp i j
    field_simp; ring

private lemma kpMat_shift_k (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpa : ∀ i, p i - a ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (hpp : ∀ i j, p i + pBar j ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpMat N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb +
      vecMulVec (fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb)
        (fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) n (k + 1) l x₁ xm₁ ta tb) :=
  kpMat_shift_add _ _ fun i j ↦ by
    rw [kpPhi_add_n (hp i), kpPhi_add_k (hpa i), kpPsi_add_k (hpBa j)]
    have := hpBa j; have := hpp i j; field_simp; ring

private lemma kpMat_shift_l (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpb : ∀ i, p i - b ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (hpp : ∀ i j, p i + pBar j ≠ 0) (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpMat N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb +
      vecMulVec (fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb)
        (fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) n k (l + 1) x₁ xm₁ ta tb) :=
  kpMat_shift_add _ _ fun i j ↦ by
    rw [kpPhi_add_n (hp i), kpPhi_add_l (hpb i), kpPsi_add_l (hpBb j)]
    have := hpBb j; have := hpp i j; field_simp; ring

private lemma kpMat_shift_n_sub_k (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpa : ∀ i, p i - a ≠ 0)
    (hpBa : ∀ j, pBar j + a ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb -
      vecMulVec (a • fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb)
        (fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) (n + 1) (k + 1) l x₁ xm₁ ta tb) := by
  ext i j
  simp only [kpMat, Matrix.sub_apply, Matrix.of_apply, vecMulVec_apply, Pi.smul_apply]
  rw [smul_eq_mul, kpPhi_add_n (hp i) n k l, kpPhi_add_k (hpa i) n k l,
    kpPsi_add_n (hpBar j) n k l, kpPsi_add_n (hpBar j) n (k + 1) l, kpPsi_add_k (hpBa j) n k l]
  have := hpBar j; have := hpBa j; have := hpp i j; field_simp; ring

private lemma kpMat_shift_n_sub_l (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpb : ∀ i, p i - b ≠ 0)
    (hpBb : ∀ j, pBar j + b ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ xm₁ ta tb -
      vecMulVec (b • fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb)
        (fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) (n + 1) k (l + 1) x₁ xm₁ ta tb) := by
  ext i j
  simp only [kpMat, Matrix.sub_apply, Matrix.of_apply, vecMulVec_apply, Pi.smul_apply]
  rw [smul_eq_mul, kpPhi_add_n (hp i) n k l, kpPhi_add_l (hpb i) n k l,
    kpPsi_add_n (hpBar j) n k l, kpPsi_add_n (hpBar j) n k (l + 1), kpPsi_add_l (hpBb j) n k l]
  have := hpBar j; have := hpBb j; have := hpp i j; field_simp; ring

/-- First extended KP bilinear equation:
`(D_{x_1} + a) τ_{n, k+1, l} · τ_{n+1, k, l} = a τ_{n+1, k+1, l} τ_{n, k, l}`. -/
theorem kpTau_bilinear1 (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hpa : ∀ i, p i - a ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n (k + 1) l s xm₁ ta tb)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l s xm₁ ta tb) x₁ +
      a * kpTau N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb =
      a * kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) (k + 1) l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb := by
  simp_rw [kpTau_eq_det_kpMat]
  let u₁ := fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) (k + 1) l x₁ xm₁ ta tb
  let u₂ := fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb
  let v₁ := fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) n (k + 1) l x₁ xm₁ ta tb
  let v₂ := fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) (n + 1) (k + 1) l x₁ xm₁ ta tb
  have hdM₁ : ∀ i j, deriv
      (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) k l s xm₁ ta tb i j) x₁ =
      (u₁ i + a * u₂ i) * (v₁ j - a * v₂ j) := fun i j ↦ by
    rw [(kpMat_hasDerivAt_x₁ hp hpp (n + 1) k l x₁ xm₁ ta tb i j).deriv]
    simp only [u₁, u₂, v₁, v₂]
    rw [kpPhi_add_n (hp i) (n + 1) k l, kpPhi_add_k (hpa i) (n + 1) k l,
      kpPsi_add_n (hpBar j) n k l, kpPsi_add_n (hpBar j) n (k + 1) l, kpPsi_add_k (hpBa j) n k l]
    have := hpBar j; have := hpBa j; field_simp; ring
  rw [kpMat_shift_n N p pBar ξ₀ ξBar₀ a b hp hpBar hpp n (k + 1) l x₁ xm₁ ta tb,
    eq_sub_of_add_eq (kpMat_shift_k N p pBar ξ₀ ξBar₀ a b hp hpa hpBa hpp n k l x₁
      xm₁ ta tb).symm]
  exact bilinear_jacobi_type1 u₁ u₂ v₁ v₂ a
    (fun i j ↦ (kpMat_hasDerivAt_x₁ hp hpp n (k + 1) l x₁ xm₁ ta tb i j).differentiableAt)
    (fun i j ↦ (kpMat_hasDerivAt_x₁ hp hpp (n + 1) k l x₁ xm₁ ta tb i j).differentiableAt)
    (kpMat_shift_n_sub_k N p pBar ξ₀ ξBar₀ a b hp hpBar hpa hpBa hpp n k l x₁ xm₁ ta tb)
    (fun i j ↦ (kpMat_hasDerivAt_x₁ hp hpp n (k + 1) l x₁ xm₁ ta tb i j).deriv) hdM₁

/-- Second extended KP bilinear equation:
`(b D_{x_{-1}} + 1) τ_{n, k, l+1} · τ_{n, k, l} = τ_{n-1, k, l+1} τ_{n+1, k, l}`. -/
theorem kpTau_bilinear2 (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hpb : ∀ i, p i - b ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    b * bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ s ta tb)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ s ta tb) xm₁ +
      kpTau N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      kpTau N p pBar ξ₀ ξBar₀ a b (n - 1) k (l + 1) x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb := by
  simp_rw [kpTau_eq_det_kpMat]
  let u₁ := fun i ↦ -I * kpPhi (p i) a b (ξ₀ i) n k (l + 1) x₁ xm₁ ta tb
  let u₂ := fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb
  let v₁ := fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) (n + 1) k (l + 1) x₁ xm₁ ta tb
  let v₂ := fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) n k (l + 1) x₁ xm₁ ta tb
  have hdM₀ : ∀ i j, deriv
      (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ s ta tb i j) xm₁ = u₁ i * v₁ j :=
    fun i j ↦ by
      rw [(kpMat_hasDerivAt_xm₁ hp hpBar hpp n k (l + 1) x₁ xm₁ ta tb i j).deriv]
      simp only [u₁, v₁]; ring
  have hdM₁ : ∀ i j, b * deriv
      (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ s ta tb i j) xm₁ =
      -(u₁ i + u₂ i) * (v₂ j - b * v₁ j) := fun i j ↦ by
    rw [(kpMat_hasDerivAt_xm₁ hp hpBar hpp n k l x₁ xm₁ ta tb i j).deriv]
    simp only [u₁, u₂, v₁, v₂]
    rw [kpPhi_add_l (hpb i) n k l, kpPhi_add_n (hp i) n k l,
      kpPsi_add_n (hpBar j) n k l, kpPsi_add_n (hpBar j) n k (l + 1), kpPsi_add_l (hpBb j) n k l]
    have := hpBar j; have := hpBb j; field_simp; ring
  have hadd : kpMat N p pBar ξ₀ ξBar₀ a b (n - 1) k (l + 1) x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ xm₁ ta tb + vecMulVec u₁ v₂ := by
    have hsh := kpMat_shift_n N p pBar ξ₀ ξBar₀ a b hp hpBar hpp (n - 1) k (l + 1) x₁ xm₁ ta tb
    rw [sub_add_cancel] at hsh
    rw [hsh]; ext i j; simp only [Matrix.add_apply, vecMulVec_apply, u₁, v₂]; ring
  rw [hadd, kpMat_shift_n_sub_l N p pBar ξ₀ ξBar₀ a b hp hpBar hpb hpBb hpp n k l x₁ xm₁ ta tb]
  exact bilinear_jacobi_type2 u₁ u₂ v₁ v₂ b
    (fun i j ↦ (kpMat_hasDerivAt_xm₁ hp hpBar hpp n k (l + 1) x₁ xm₁ ta tb i j).differentiableAt)
    (fun i j ↦ (kpMat_hasDerivAt_xm₁ hp hpBar hpp n k l x₁ xm₁ ta tb i j).differentiableAt)
    (eq_sub_of_add_eq (kpMat_shift_l N p pBar ξ₀ ξBar₀ a b hp hpb hpBb hpp n k l x₁
      xm₁ ta tb).symm) hdM₀ hdM₁

/-- Third extended KP bilinear equation:
`(a D_{t_a} - 1) τ_{n+1, k, l} · τ_{n, k, l} = - τ_{n+1, k-1, l} τ_{n, k+1, l}`. -/
theorem kpTau_bilinear3 (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hpa : ∀ i, p i - a ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    a * bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ s tb)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ s tb) ta -
      kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      -kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) (k - 1) l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb := by
  simp_rw [kpTau_eq_det_kpMat]
  let u₁ := fun i ↦ -I * kpPhi (p i) a b (ξ₀ i) (n + 2) (k - 1) l x₁ xm₁ ta tb
  let u₂ := fun i ↦ I * kpPhi (p i) a b (ξ₀ i) (n + 1) k l x₁ xm₁ ta tb
  let v₁ := fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) (n + 1) (k + 1) l x₁ xm₁ ta tb
  let v₂ := fun j ↦ kpPsi (pBar j) a b (ξBar₀ j) (n + 1) k l x₁ xm₁ ta tb
  have hdM₀ : ∀ i j, deriv
      (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ s tb i j) ta = u₁ i * v₁ j :=
    fun i j ↦ by
      rw [(kpMat_hasDerivAt_ta hp hpa hpBa hpp (n + 1) k l x₁ xm₁ ta tb i j).deriv]
      simp only [u₁, v₁]; rw [show (n + 1 : ℤ) + 1 = n + 2 by ring]; ring
  have hdM₁ : ∀ i j, (-a) * deriv
      (fun s ↦ kpMat N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ s tb i j) ta =
      -(u₁ i + u₂ i) * (v₂ j - (-a) * v₁ j) := fun i j ↦ by
    rw [(kpMat_hasDerivAt_ta hp hpa hpBa hpp n k l x₁ xm₁ ta tb i j).deriv]
    simp only [u₁, u₂, v₁, v₂]
    rw [show (n + 2 : ℤ) = (n + 1) + 1 by ring, kpPhi_add_n (hp i) (n + 1) (k - 1) l,
      kpPhi_add_n (hp i) n (k - 1) l, kpPhi_sub_k (hpa i) n k l, kpPhi_add_n (hp i) n k l,
      kpPsi_add_n (hpBar j) n (k + 1) l, kpPsi_add_n (hpBar j) n k l, kpPsi_add_k (hpBa j) n k l]
    have := hpBar j; have := hpa i; have := hpBa j; field_simp; ring
  have hadd : kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) (k - 1) l x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb + vecMulVec u₁ v₂ := by
    have hsh := kpMat_shift_k N p pBar ξ₀ ξBar₀ a b hp hpa hpBa hpp (n + 1) (k - 1) l x₁ xm₁ ta tb
    rw [sub_add_cancel, show (n + 1 : ℤ) + 1 = n + 2 by ring] at hsh
    rw [hsh]; ext i j; simp only [Matrix.add_apply, vecMulVec_apply, u₁, v₂]; ring
  have hsub : kpMat N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb =
      kpMat N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb - vecMulVec ((-a) • u₂) v₁ := by
    rw [kpMat_shift_n_sub_k N p pBar ξ₀ ξBar₀ a b hp hpBar hpa hpBa hpp n k l x₁ xm₁ ta tb]
    ext i j; simp only [Matrix.sub_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, u₂, v₁]
    ring
  rw [hadd, hsub]
  linear_combination -(bilinear_jacobi_type2 u₁ u₂ v₁ v₂ (-a)
    (fun i j ↦
      (kpMat_hasDerivAt_ta hp hpa hpBa hpp (n + 1) k l x₁ xm₁ ta tb i j).differentiableAt)
    (fun i j ↦ (kpMat_hasDerivAt_ta hp hpa hpBa hpp n k l x₁ xm₁ ta tb i j).differentiableAt)
    (eq_sub_of_add_eq (kpMat_shift_n N p pBar ξ₀ ξBar₀ a b hp hpBar hpp n k l x₁
      xm₁ ta tb).symm) hdM₀ hdM₁)

/-- Fourth extended KP bilinear equation, obtained from `kpTau_bilinear3`
by the swap symmetry `(a, k, t_a) ↔ (b, l, t_b)`. -/
theorem kpTau_bilinear4 (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hpb : ∀ i, p i - b ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    b * bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta s)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta s) tb -
      kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      -kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k (l - 1) x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ xm₁ ta tb := by
  have h3 := kpTau_bilinear3 N p pBar ξ₀ ξBar₀ b a hp hpBar hpp hpb hpBb n l k x₁ xm₁ tb ta
  simp_rw [kpTau_swap_ab N p pBar ξ₀ ξBar₀ a b] at h3; exact h3

/-- **Lemma 3** (`\label{KPbilinear1}`--`\label{KPbilinear4}`):
Under nonvanishing spectral denominators, the extended KP Gram determinant `kpTau` satisfies
all four Hirota bilinear equations in `x_1`, `x_{-1}`, `t_a`, and `t_b`. -/
theorem lemma3_kp_bilinear (N : ℕ) (p pBar ξ₀ ξBar₀ : Fin N → ℂ) (a b : ℂ)
    (hp : ∀ i, p i ≠ 0) (hpBar : ∀ j, pBar j ≠ 0) (hpp : ∀ i j, p i + pBar j ≠ 0)
    (hpa : ∀ i, p i - a ≠ 0) (hpBa : ∀ j, pBar j + a ≠ 0)
    (hpb : ∀ i, p i - b ≠ 0) (hpBb : ∀ j, pBar j + b ≠ 0)
    (n k l : ℤ) (x₁ xm₁ ta tb : ℝ) :
    (bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n (k + 1) l s xm₁ ta tb)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l s xm₁ ta tb) x₁ +
      a * kpTau N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb =
      a * kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) (k + 1) l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb) ∧
    (b * bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ s ta tb)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ s ta tb) xm₁ +
      kpTau N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      kpTau N p pBar ξ₀ ξBar₀ a b (n - 1) k (l + 1) x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb) ∧
    (a * bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ s tb)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ s tb) ta -
      kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      -kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) (k - 1) l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n (k + 1) l x₁ xm₁ ta tb) ∧
    (b * bilinearD
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta s)
      (fun s ↦ kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta s) tb -
      kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k l x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k l x₁ xm₁ ta tb =
      -kpTau N p pBar ξ₀ ξBar₀ a b (n + 1) k (l - 1) x₁ xm₁ ta tb *
        kpTau N p pBar ξ₀ ξBar₀ a b n k (l + 1) x₁ xm₁ ta tb) :=
  ⟨kpTau_bilinear1 N p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpa hpBa n k l x₁ xm₁ ta tb,
   kpTau_bilinear2 N p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpb hpBb n k l x₁ xm₁ ta tb,
   kpTau_bilinear3 N p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpa hpBa n k l x₁ xm₁ ta tb,
   kpTau_bilinear4 N p pBar ξ₀ ξBar₀ a b hp hpBar hpp hpb hpBb n k l x₁ xm₁ ta tb⟩

end ExtendedKPBilinear

end Papers.arxiv_2111_05718
