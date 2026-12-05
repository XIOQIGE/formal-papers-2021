module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcos Caso-Huerta, Antonio Degasperis,
   Sara Lombardo, Matteo Sommacal, "A new integrable model of long wave-short wave interaction
   and linear stability spectra", arXiv:2109.04296 (v1), https://arxiv.org/abs/2109.04296, DOI:
   https://doi.org/10.1098/rspa.2021.0408. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2109_04296.CubicSpectrum
public import Papers.arxiv_2109_04296.LaxLinearization
public import Papers.arxiv_2109_04296.SpectralClassification
public import Papers.arxiv_2109_04296.YONModel
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Continuous Wave Solution, Fundamental Lax Matrix, and Exponential Instability

Formalization of Section 3.2 (`\label{CW}`–`\label{Pw}`) and the algebraic-analytic linear
instability bridge of Caso-Huerta, Degasperis, Lombardo, and Sommacal (`arXiv:2109.04296v1`,
CC BY 4.0) under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2109_04296

noncomputable section

open scoped Matrix Topology
open Polynomial

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  simp only [Fin.ext_iff]; omega

/-! ### Continuous Wave Solution `(26)` -/

/-- Continuous wave frequency `ν = q^2 - α^2 b^2 + β b + 2 α a^2`. -/
def cwNu (α β a b q : ℝ) : ℝ := q ^ 2 - α ^ 2 * b ^ 2 + β * b + 2 * α * a ^ 2
theorem cwNu_def :
    cwNu = fun α β a b q : ℝ ↦ q ^ 2 - α ^ 2 * b ^ 2 + β * b + 2 * α * a ^ 2 := by rfl
@[simp] theorem cwNu_apply (α β a b q : ℝ) :
    cwNu α β a b q = q ^ 2 - α ^ 2 * b ^ 2 + β * b + 2 * α * a ^ 2 := by rfl

/-- Continuous wave phase `θ(x, t) = q x - ν t`. -/
def cwTheta (α β a b q x t : ℝ) : ℝ := q * x - cwNu α β a b q * t
theorem cwTheta_def : cwTheta = fun α β a b q x t : ℝ ↦ q * x - cwNu α β a b q * t := by rfl
@[simp] theorem cwTheta_apply (α β a b q x t : ℝ) :
    cwTheta α β a b q x t = q * x - cwNu α β a b q * t := by rfl

/-- Continuous wave short-wave amplitude `S(x, t) = a exp(i θ(x, t))`. -/
def cwS (α β a b q x t : ℝ) : ℂ :=
  (a : ℂ) * Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ))
theorem cwS_def : cwS = fun α β a b q x t : ℝ ↦
    (a : ℂ) * Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ)) := by rfl
@[simp] theorem cwS_apply (α β a b q x t : ℝ) : cwS α β a b q x t =
    (a : ℂ) * Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ)) := by rfl

/-- First `x`-derivative `S_x = i q S` of the continuous wave solution. -/
def cwSx (α β a b q x t : ℝ) : ℂ := Complex.I * (q : ℂ) * cwS α β a b q x t
theorem cwSx_def :
    cwSx = fun α β a b q x t : ℝ ↦ Complex.I * (q : ℂ) * cwS α β a b q x t := by rfl
@[simp] theorem cwSx_apply (α β a b q x t : ℝ) :
    cwSx α β a b q x t = Complex.I * (q : ℂ) * cwS α β a b q x t := by rfl

/-- Second `x`-derivative `S_{xx} = -q^2 S` of the continuous wave solution. -/
def cwSxx (α β a b q x t : ℝ) : ℂ := -((q : ℂ) ^ 2) * cwS α β a b q x t
theorem cwSxx_def :
    cwSxx = fun α β a b q x t : ℝ ↦ -((q : ℂ) ^ 2) * cwS α β a b q x t := by rfl
@[simp] theorem cwSxx_apply (α β a b q x t : ℝ) :
    cwSxx α β a b q x t = -((q : ℂ) ^ 2) * cwS α β a b q x t := by rfl

/-- Time derivative `S_t = -i ν S` of the continuous wave solution. -/
def cwSt (α β a b q x t : ℝ) : ℂ := -Complex.I * (cwNu α β a b q : ℂ) * cwS α β a b q x t
theorem cwSt_def : cwSt = fun α β a b q x t : ℝ ↦
    -Complex.I * (cwNu α β a b q : ℂ) * cwS α β a b q x t := by rfl
@[simp] theorem cwSt_apply (α β a b q x t : ℝ) :
    cwSt α β a b q x t = -Complex.I * (cwNu α β a b q : ℂ) * cwS α β a b q x t := by rfl

/-- Constant continuous-wave long-wave amplitude `L(x, t) = b`. -/
def cwL (b _ _ : ℝ) : ℝ := b
theorem cwL_def : cwL = fun b (_ _ : ℝ) ↦ b := by rfl
@[simp] theorem cwL_apply (b x t : ℝ) : cwL b x t = b := by rfl

private lemma hasDerivAt_cwTheta_x (α β a b q x t : ℝ) :
    HasDerivAt (fun s ↦ cwTheta α β a b q s t) q x :=
  (((hasDerivAt_id' x).const_mul q).sub_const _).congr_deriv (by ring)
private lemma hasDerivAt_cwTheta_t (α β a b q x t : ℝ) :
    HasDerivAt (fun s ↦ cwTheta α β a b q x s) (-cwNu α β a b q) t :=
  (((hasDerivAt_id' t).const_mul _).const_sub _).congr_deriv (by ring)
private lemma hasDerivAt_cwS_x (α β a b q x t : ℝ) :
    HasDerivAt (fun s ↦ cwS α β a b q s t) (cwSx α β a b q x t) x :=
  ((((hasDerivAt_cwTheta_x α β a b q x t).ofReal_comp.const_mul Complex.I).cexp).const_mul
    (a : ℂ)).congr_deriv (by rw [cwSx_apply, cwS_apply]; ring)
private lemma hasDerivAt_cwS_t (α β a b q x t : ℝ) :
    HasDerivAt (fun s ↦ cwS α β a b q x s) (cwSt α β a b q x t) t :=
  ((((hasDerivAt_cwTheta_t α β a b q x t).ofReal_comp.const_mul Complex.I).cexp).const_mul
    (a : ℂ)).congr_deriv (by rw [cwSt_apply, cwS_apply]; push_cast; ring)
private lemma normSq_cwS (α β a b q x t : ℝ) : Complex.normSq (cwS α β a b q x t) = a ^ 2 := by
  rw [cwS_apply, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
    mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]; ring
private lemma star_cwS (α β a b q x t : ℝ) : star (cwS α β a b q x t) =
    (a : ℂ) * Complex.exp (-Complex.I * (cwTheta α β a b q x t : ℂ)) := by
  rw [cwS_apply, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, mul_comm]
private lemma star_cwSx (α β a b q x t : ℝ) :
    star (cwSx α β a b q x t) = -Complex.I * (q : ℂ) * star (cwS α β a b q x t) := by
  rw [cwSx_apply, star_mul, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
    ← Complex.star_def]; ring

/-- The continuous wave `(cwS, cwL)` solves the YON system everywhere. -/
theorem cw_isYONSolution (α β a b q x t : ℝ) :
    IsYONSolutionAt α β (cwS α β a b q) (cwSx α β a b q) (cwSxx α β a b q)
      (cwSt α β a b q) (cwL b) (fun _ _ ↦ 0) (fun _ _ ↦ 0) x t := by
  refine ⟨hasDerivAt_cwS_x α β a b q x t, ((hasDerivAt_cwS_x α β a b q x t).const_mul
    (Complex.I * (q : ℂ))).congr_deriv (by
      rw [cwSxx_apply, cwSx_apply]; ring_nf; rw [Complex.I_sq]; ring),
    hasDerivAt_cwS_t α β a b q x t, hasDerivAt_const x b, hasDerivAt_const t b,
    by rw [cwSt_apply, cwSxx_apply, cwL_apply, normSq_cwS, cwNu_apply]
       push_cast; ring_nf; rw [Complex.I_sq]; ring,
    by rw [star_cwSx, cwSx_apply]; push_cast; ring⟩

/-- Frequency-shift relation `p = ν - q^2`. -/
theorem cwP_eq_cwNu_sub_q_sq (α β a b q : ℝ) : cwP α β a b = cwNu α β a b q - q ^ 2 := by
  simp only [cwP_apply, cwNu_apply]; ring

/-! ### CW Lax Fundamental Solution `\hat{Ψ}` `(27)`–`(30)` and `(38)` -/

/-- Spectral phase shift `ρ(λ) = (2/3) λ^2 + α^2 b^2 - 2 α a^2 - β b`. -/
def cwRho (α β a b : ℝ) (lam : ℂ) : ℂ :=
  (2 / 3 : ℂ) * lam ^ 2 + ((α ^ 2 * b ^ 2 - 2 * α * a ^ 2 - β * b : ℝ) : ℂ)
theorem cwRho_def : cwRho = fun (α β a b : ℝ) (lam : ℂ) ↦
    (2 / 3 : ℂ) * lam ^ 2 + ((α ^ 2 * b ^ 2 - 2 * α * a ^ 2 - β * b : ℝ) : ℂ) := by rfl
@[simp] theorem cwRho_apply (α β a b : ℝ) (lam : ℂ) : cwRho α β a b lam =
    (2 / 3 : ℂ) * lam ^ 2 + ((α ^ 2 * b ^ 2 - 2 * α * a ^ 2 - β * b : ℝ) : ℂ) := by rfl

/-- Gauge matrix `R(x, t) = diag(1, e^{-i θ(x, t)}, 1)`. -/
def cwRMat (α β a b q x t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![1, Complex.exp (-Complex.I * (cwTheta α β a b q x t : ℂ)), 1]
theorem cwRMat_def : cwRMat = fun α β a b q x t : ℝ ↦
    Matrix.diagonal ![1, Complex.exp (-Complex.I * (cwTheta α β a b q x t : ℂ)), 1] := by rfl
@[simp] theorem cwRMat_apply (α β a b q x t : ℝ) (i j : Fin 3) :
    cwRMat α β a b q x t i j = if i = j then
      ![1, Complex.exp (-Complex.I * (cwTheta α β a b q x t : ℂ)), 1] i else 0 := by rfl

/-- Constant `(x, t)`-independent matrix `W(λ)`. -/
def cwWMat (α β a b q : ℝ) (lam : ℂ) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of
  ![![lam, -Complex.I * (a : ℂ), (b : ℂ)],
    ![-Complex.I * (α : ℂ) * (a : ℂ), (q : ℂ), -Complex.I * (a : ℂ)],
    ![((α : ℂ) ^ 2 * (b : ℂ) - (β : ℂ)), -Complex.I * (α : ℂ) * (a : ℂ), -lam]]
theorem cwWMat_def : cwWMat = fun (α β a b q : ℝ) (lam : ℂ) ↦ Matrix.of
    ![![lam, -Complex.I * (a : ℂ), (b : ℂ)],
      ![-Complex.I * (α : ℂ) * (a : ℂ), (q : ℂ), -Complex.I * (a : ℂ)],
      ![((α : ℂ) ^ 2 * (b : ℂ) - (β : ℂ)), -Complex.I * (α : ℂ) * (a : ℂ), -lam]] := by rfl
@[simp] theorem cwWMat_apply (α β a b q : ℝ) (lam : ℂ) (i j : Fin 3) : cwWMat α β a b q lam i j =
    ![![lam, -Complex.I * (a : ℂ), (b : ℂ)],
      ![-Complex.I * (α : ℂ) * (a : ℂ), (q : ℂ), -Complex.I * (a : ℂ)],
      ![((α : ℂ) ^ 2 * (b : ℂ) - (β : ℂ)), -Complex.I * (α : ℂ) * (a : ℂ), -lam]] i j := by rfl

/-- Fundamental Lax matrix `\hat{Ψ}(x, t, λ)`. -/
def cwPsiHat (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.exp (Complex.I * cwRho α β a b lam * (t : ℂ)) • cwRMat α β a b q x t *
    NormedSpace.exp (Complex.I • ((x : ℂ) • cwWMat α β a b q lam -
      (t : ℂ) • cwWMat α β a b q lam ^ 2))
theorem cwPsiHat_def : cwPsiHat = fun (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) ↦
    Complex.exp (Complex.I * cwRho α β a b lam * (t : ℂ)) • cwRMat α β a b q x t *
      NormedSpace.exp (Complex.I • ((x : ℂ) • cwWMat α β a b q lam -
        (t : ℂ) • cwWMat α β a b q lam ^ 2)) := by rfl
@[simp] theorem cwPsiHat_apply (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) :
    cwPsiHat α β a b q lam x t =
      Complex.exp (Complex.I * cwRho α β a b lam * (t : ℂ)) • cwRMat α β a b q x t *
        NormedSpace.exp (Complex.I • ((x : ℂ) • cwWMat α β a b q lam -
          (t : ℂ) • cwWMat α β a b q lam ^ 2)) := by rfl

/-- First trace identity `tr(W) = q`. -/
theorem trace_cwWMat (α β a b q : ℝ) (lam : ℂ) : (cwWMat α β a b q lam).trace = (q : ℂ) := by
  simp [Matrix.trace, Fin.sum_univ_three]

/-- Second trace identity `tr(W^2) = ν + 3 ρ`. -/
theorem trace_cwWMat_sq (α β a b q : ℝ) (lam : ℂ) :
    (cwWMat α β a b q lam ^ 2).trace = (cwNu α β a b q : ℂ) + 3 * cwRho α β a b lam := by
  simp only [sq, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, Matrix.mul_apply,
    cwWMat_apply, cwNu_apply, cwRho_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring_nf; rw [Complex.I_sq]; ring

private lemma inv_cwRMat (α β a b q x t : ℝ) : (cwRMat α β a b q x t)⁻¹ =
    Matrix.diagonal ![1, Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ)), 1] := by
  refine Matrix.inv_eq_right_inv ?_; rw [cwRMat_def]; dsimp only
  rw [Matrix.diagonal_mul_diagonal]; ext i j; rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;> simp [← Complex.exp_add]
private lemma cwRMat_eq_diag_inv (α β a b q x t : ℝ) : cwRMat α β a b q x t =
    Matrix.diagonal ![1, (Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ)))⁻¹, 1] := by
  rw [cwRMat_def]; dsimp only; rw [neg_mul, Complex.exp_neg]

/-- Unit-determinant property `det(\hat{Ψ}) = 1`. -/
theorem det_cwPsiHat (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) :
    (cwPsiHat α β a b q lam x t).det = 1 := by
  have hdetR : (cwRMat α β a b q x t).det =
      Complex.exp (-Complex.I * (cwTheta α β a b q x t : ℂ)) := by
    simp [cwRMat_def, Matrix.det_diagonal, Fin.prod_univ_three]
  rw [cwPsiHat_apply, Matrix.det_mul, Matrix.det_smul, Fintype.card_fin, hdetR, Matrix.det_exp,
    ← Complex.exp_eq_exp_ℂ, ← Complex.exp_nat_mul, Matrix.trace_smul, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, trace_cwWMat, trace_cwWMat_sq, smul_eq_mul, smul_eq_mul,
    smul_eq_mul, ← Complex.exp_add, ← Complex.exp_add, show ((3 : ℕ) : ℂ) * (Complex.I *
      cwRho α β a b lam * (t : ℂ)) + -Complex.I * (cwTheta α β a b q x t : ℂ) + Complex.I *
      ((x : ℂ) * (q : ℂ) - (t : ℂ) * ((cwNu α β a b q : ℂ) + 3 * cwRho α β a b lam)) = 0 by
    rw [cwTheta_apply]; push_cast; ring, Complex.exp_zero]

private lemma hasEntryDerivAt_exp_real_smul (A : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :
    Matrix.HasEntryDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
      (A * NormedSpace.exp (t • A)) t := by
  open scoped Matrix.Norms.Operator in
  exact Matrix.hasEntryDerivAt_iff.mpr fun i j ↦ ((Matrix.entryLinearMap ℝ ℂ i j).mkContinuous 1
    fun M ↦ (Matrix.norm_apply_le_linfty_opNorm M i j).trans_eq (one_mul _).symm
    ).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_exp_smul_const' A t)
private lemma hasEntryDerivAt_complex_smul {c : ℝ → ℂ} {c' : ℂ} {A : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {A' : Matrix (Fin 3) (Fin 3) ℂ} {x : ℝ} (hc : HasDerivAt c c' x)
    (hA : Matrix.HasEntryDerivAt A A' x) :
    Matrix.HasEntryDerivAt (fun s ↦ c s • A s) (c' • A x + c x • A') x :=
  Matrix.hasEntryDerivAt_iff.mpr fun i j ↦ (hc.mul (hA.apply i j)).congr_deriv rfl
private lemma hasEntryDerivAt_cwRMat_of {θ : ℝ → ℝ} {θ' s₀ : ℝ} (hθ : HasDerivAt θ θ' s₀) :
    Matrix.HasEntryDerivAt (fun s ↦ Matrix.diagonal ![1, Complex.exp (-Complex.I * (θ s : ℂ)), 1])
      (Matrix.diagonal ![1, Complex.exp (-Complex.I * (θ s₀ : ℂ)), 1] *
        Matrix.diagonal ![0, -Complex.I * (θ' : ℂ), 0]) s₀ := by
  rw [Matrix.diagonal_mul_diagonal, Matrix.hasEntryDerivAt_iff]; intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, mul_zero]
  all_goals first | exact hasDerivAt_const s₀ _ |
    exact (((hθ.ofReal_comp.const_mul (-Complex.I)).cexp).congr_deriv (by ring))
private lemma cwPsiHat_eq_factor (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) :
    let W := cwWMat α β a b q lam
    cwPsiHat α β a b q lam x t = Complex.exp (Complex.I * cwRho α β a b lam * (t : ℂ)) •
      cwRMat α β a b q x t * (NormedSpace.exp ((x : ℝ) • (Complex.I • W)) *
        NormedSpace.exp ((t : ℝ) • (-(Complex.I • W ^ 2)))) := by
  intro W; rw [cwPsiHat_apply, show Complex.I • ((x : ℂ) • W - (t : ℂ) • W ^ 2) = (x : ℝ) •
      (Complex.I • W) + (t : ℝ) • (-(Complex.I • W ^ 2)) by ext i j; simp only [Matrix.add_apply,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]; ring,
    Matrix.exp_add_of_commute _ _ ((((((Commute.refl W).pow_right 2).smul_left
      Complex.I).smul_right Complex.I).neg_right.smul_left x).smul_right t)]

private lemma laxX_mul_cwRMat (α β a b q x t : ℝ) (lam : ℂ) :
    laxX (yonQ α β (cwS α β a b q x t) (cwL b x t)) lam * cwRMat α β a b q x t =
      cwRMat α β a b q x t * (Matrix.diagonal ![0, -Complex.I * (q : ℂ), 0] +
        Complex.I • cwWMat α β a b q lam) := by
  have hsS : star (cwS α β a b q x t) =
      (a : ℂ) * (Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ)))⁻¹ := by
    rw [star_cwS, neg_mul, Complex.exp_neg]
  have hexp := Complex.exp_ne_zero (Complex.I * (cwTheta α β a b q x t : ℂ))
  ext i j; rw [cwRMat_eq_diag_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, laxX_apply, yonQ_apply,
      cwWMat_apply, cwL_apply, sigmaDiag_def, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]; (try rw [hsS]); (try rw [cwS_apply])
     field_simp)
  all_goals first | ring1 | (simp only [Complex.I_sq]; ring1)

private lemma laxT_mul_cwRMat (α β a b q x t : ℝ) (lam : ℂ) :
    laxT yonA (yonB α (cwS α β a b q x t)) (yonC α β (cwS α β a b q x t)
        (cwSx α β a b q x t) (cwL b x t)) lam * cwRMat α β a b q x t =
      cwRMat α β a b q x t * ((Complex.I * cwRho α β a b lam) • (1 : Matrix (Fin 3) (Fin 3) ℂ) +
        Matrix.diagonal ![0, Complex.I * (cwNu α β a b q : ℂ), 0] -
        Complex.I • cwWMat α β a b q lam ^ 2) := by
  have hsS : star (cwS α β a b q x t) =
      (a : ℂ) * (Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ)))⁻¹ := by
    rw [star_cwS, neg_mul, Complex.exp_neg]
  have hexp := Complex.exp_ne_zero (Complex.I * (cwTheta α β a b q x t : ℂ))
  have hI3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring
  ext i j; rw [cwRMat_eq_diag_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, laxT_apply,
      yonA_apply, yonB_apply, yonC_apply, cwWMat_apply, cwL_apply, cwRho_apply, cwNu_apply, sq,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.diagonal_apply, Matrix.one_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, ↓reduceIte, Fin.reduceEq]; (try rw [normSq_cwS]); (try rw [star_cwSx])
     (try rw [cwSx_apply]); (try rw [hsS]); (try rw [cwS_apply]); push_cast; field_simp; ring_nf
     simp only [Complex.I_sq, hI3]; ring)

/-- `\hat{Ψ}` solves the YON Lax pair `(Ψ_x = X Ψ, Ψ_t = T Ψ)` at every `(x, t)`. -/
theorem cwPsiHat_solves_laxPair (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) :
    Matrix.HasEntryDerivAt (fun s ↦ cwPsiHat α β a b q lam s t)
      (laxX (yonQ α β (cwS α β a b q x t) (cwL b x t)) lam * cwPsiHat α β a b q lam x t) x ∧
    Matrix.HasEntryDerivAt (fun s ↦ cwPsiHat α β a b q lam x s) (laxT yonA (yonB α
      (cwS α β a b q x t)) (yonC α β (cwS α β a b q x t) (cwSx α β a b q x t) (cwL b x t)) lam *
        cwPsiHat α β a b q lam x t) t := by
  let W := cwWMat α β a b q lam; let c (s : ℝ) := Complex.exp (Complex.I * cwRho α β a b lam * s)
  let Ex (s : ℝ) := NormedSpace.exp (s • (Complex.I • W))
  let Et (s : ℝ) := NormedSpace.exp (s • (-(Complex.I • W ^ 2)))
  have hfac (s u : ℝ) : cwPsiHat α β a b q lam s u =
      c u • (cwRMat α β a b q s u * (Ex s * Et u)) := by rw [cwPsiHat_eq_factor, Matrix.smul_mul]
  refine ⟨?_, ?_⟩
  · have hRx : Matrix.HasEntryDerivAt (fun s ↦ cwRMat α β a b q s t) (cwRMat α β a b q x t *
        Matrix.diagonal ![0, -Complex.I * (q : ℂ), 0]) x :=
      hasEntryDerivAt_cwRMat_of (hasDerivAt_cwTheta_x α β a b q x t)
    have hEx : Matrix.HasEntryDerivAt (fun s ↦ Ex s * Et t) ((Complex.I • W) * (Ex x * Et t)) x :=
      ((hasEntryDerivAt_exp_real_smul _ x).mul (.const (Et t) x)).congr_deriv
        (by rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc])
    simp_rw [hfac _ t]
    refine (hasEntryDerivAt_complex_smul (hasDerivAt_const x (c t)) (hRx.mul hEx)).congr_deriv ?_
    rw [zero_smul, zero_add, Matrix.mul_smul]; congr 1; dsimp only [Ex, Et, W]
    rw [← Matrix.mul_assoc (laxX _ _), laxX_mul_cwRMat]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
  · have hRt : Matrix.HasEntryDerivAt (fun s ↦ cwRMat α β a b q x s) (cwRMat α β a b q x t *
        Matrix.diagonal ![0, Complex.I * (cwNu α β a b q : ℂ), 0]) t :=
      (hasEntryDerivAt_cwRMat_of (hasDerivAt_cwTheta_t α β a b q x t)).congr_deriv (by
        congr 2; ext i; rcases fin3_cases i with rfl | rfl | rfl <;> simp only [Fin.isValue,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, Complex.ofReal_neg, neg_mul_neg])
    have hEt : Matrix.HasEntryDerivAt (fun s ↦ Ex x * Et s) ((-(Complex.I • W ^ 2)) *
        (Ex x * Et t)) t := ((Matrix.HasEntryDerivAt.const (Ex x) t).mul
      (hasEntryDerivAt_exp_real_smul _ t)).congr_deriv (by
        rw [Matrix.zero_mul, zero_add, ← Matrix.mul_assoc, (((((Commute.refl W).pow_right
          2).symm.smul_left Complex.I).neg_left.smul_right Complex.I).smul_right
            (x : ℝ)).exp_right.eq.symm, Matrix.mul_assoc])
    have hc_t : HasDerivAt c (Complex.I * cwRho α β a b lam * c t) t := (((hasDerivAt_id t
      ).ofReal_comp.const_mul _).cexp).congr_deriv (by dsimp [c]; ring)
    simp_rw [hfac x _]
    refine (hasEntryDerivAt_complex_smul hc_t (hRt.mul hEt)).congr_deriv ?_
    rw [mul_comm _ (c t), ← smul_smul, ← smul_add, Matrix.mul_smul]; congr 1
    dsimp only [Ex, Et, W]; rw [← Matrix.mul_assoc (laxT _ _ _ _), laxT_mul_cwRMat]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]; abel

/-- Characteristic polynomial of `W(λ)` equals `cwCharPoly α β a b q lam`. -/
theorem cwWMat_charpoly (α β a b q : ℝ) (lam : ℂ) :
    (cwWMat α β a b q lam).charpoly = cwCharPoly α β a b q lam := by
  have hI2 : C Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
  rw [Matrix.charpoly, Matrix.det_fin_three, cwCharPoly_apply, charPolyLambda_apply, cwP_apply,
    cwR_apply]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, cwWMat_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  push_cast; simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
  ring_nf; simp only [hI2]; ring

/-! ### Eigenvector Columns, Matrix Conjugation Identity, and `CWeigenFF` `(31)`–`(40)` -/

/-- Phase function `η(w, x, t) = w x - w^2 t`. -/
def cwEta (w : ℂ) (x t : ℝ) : ℂ := w * (x : ℂ) - w ^ 2 * (t : ℂ)
theorem cwEta_def : cwEta = fun (w : ℂ) (x t : ℝ) ↦ w * (x : ℂ) - w ^ 2 * (t : ℂ) := by rfl
@[simp] theorem cwEta_apply (w : ℂ) (x t : ℝ) :
    cwEta w x t = w * (x : ℂ) - w ^ 2 * (t : ℂ) := by rfl

/-- Column solution `ψ = \hat{Ψ} f`. -/
def cwPsiCol (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) (f : Fin 3 → ℂ) : Fin 3 → ℂ :=
  cwPsiHat α β a b q lam x t *ᵥ f
theorem cwPsiCol_def : cwPsiCol = fun (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) (f : Fin 3 → ℂ) ↦
    cwPsiHat α β a b q lam x t *ᵥ f := by rfl
@[simp] theorem cwPsiCol_apply (α β a b q : ℝ) (lam : ℂ) (x t : ℝ) (f : Fin 3 → ℂ) :
    cwPsiCol α β a b q lam x t f = cwPsiHat α β a b q lam x t *ᵥ f := by rfl

private lemma pow_mulVec_of_mulVec {A : Matrix (Fin 3) (Fin 3) ℂ} {f : Fin 3 → ℂ} {c : ℂ}
    (hf : A *ᵥ f = c • f) (k : ℕ) : A ^ k *ᵥ f = c ^ k • f := by
  induction k with | zero => simp | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hf, smul_smul, ← pow_succ]

private lemma exp_mulVec_of_mulVec {A : Matrix (Fin 3) (Fin 3) ℂ} {f : Fin 3 → ℂ} {c : ℂ}
    (hf : A *ᵥ f = c • f) : NormedSpace.exp A *ᵥ f = Complex.exp c • f := by
  ext i; have hj (j : Fin 3) := (Matrix.exp_series_hasSum_exp_apply A i j).mul_right (f j)
  have h1 : HasSum (fun k : ℕ ↦ ∑ j : Fin 3, ((k.factorial⁻¹ : ℚ) • (A ^ k) i j) * f j)
      ((NormedSpace.exp A *ᵥ f) i) := by
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using ((hj 0).add (hj 1)).add (hj 2)
  simp_rw [show ∀ k : ℕ, (∑ j : Fin 3, ((k.factorial⁻¹ : ℚ) • (A ^ k) i j) * f j) =
      ((k.factorial⁻¹ : ℚ) • c ^ k) * f i from fun k ↦ by
    have hk := congrFun (pow_mulVec_of_mulVec hf k) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
    simp only [Rat.smul_def, mul_assoc, ← Finset.mul_sum, hk]] at h1
  rw [Complex.exp_eq_exp_ℂ]
  exact h1.unique ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) c).mul_right _)

/-- Eigenvector column evolution `ψ = e^{i(η + ρ t)} R f`. -/
theorem cwPsiCol_of_eigenvector {α β a b q : ℝ} {lam w : ℂ} {f : Fin 3 → ℂ} (x t : ℝ)
    (hf : cwWMat α β a b q lam *ᵥ f = w • f) : cwPsiCol α β a b q lam x t f =
      Complex.exp (Complex.I * (cwEta w x t + cwRho α β a b lam * (t : ℂ))) •
        (cwRMat α β a b q x t *ᵥ f) := by
  have hA : (Complex.I • ((x : ℂ) • cwWMat α β a b q lam - (t : ℂ) • cwWMat α β a b q lam ^ 2))
      *ᵥ f = (Complex.I * cwEta w x t) • f := by
    rw [Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, hf,
      pow_mulVec_of_mulVec hf 2]
    ext i; simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, cwEta_apply]; ring
  rw [cwPsiCol_apply, cwPsiHat_apply, ← Matrix.mulVec_mulVec, exp_mulVec_of_mulVec hA,
    Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, ← Complex.exp_add]; congr 2; ring

private lemma vieta_of_isRootTriple_charPolyLambda {q r : ℝ} {Λ : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (charPolyLambda q r Λ) w) :
    w 0 + w 1 + w 2 = (q : ℂ) ∧ w 0 * w 1 + w 0 * w 2 + w 1 * w 2 = -Λ := by
  rw [isRootTriple_iff, show charPolyLambda q r Λ = (⟨1, -(q : ℂ), -Λ, (q : ℂ) * Λ + r⟩ :
      Cubic ℂ).toPoly by simp only [charPolyLambda_apply, Cubic.toPoly, map_one, map_neg,
        map_add, map_mul]; ring, Fin.prod_univ_three, Cubic.prod_X_sub_C_eq,
    Cubic.toPoly_injective] at hw
  exact ⟨by linear_combination congrArg Cubic.b hw, (congrArg Cubic.c hw).symm⟩

private lemma isRootTriple_of_eigenbasis {α β a b q : ℝ} {lam : ℂ} {w : Fin 3 → ℂ}
    {f : Fin 3 → Fin 3 → ℂ} (hf : ∀ k, cwWMat α β a b q lam *ᵥ f k = w k • f k)
    (hdet : f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1) : IsRootTriple (cwCharPoly α β a b q lam) w := by
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k ↦ f k i
  have hMdet : M.det = 1 := by
    have hcol (k) : colVec M k = f k := funext fun _ ↦ colVec_apply ..
    rw [det_eq_dotProduct_crossProduct, hcol 0, hcol 1, hcol 2]; exact hdet
  have hWM : cwWMat α β a b q lam * M = M * Matrix.diagonal w := by
    ext i k; rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simpa [M, Matrix.mulVec, dotProduct, mul_comm] using congrFun (hf k) i
  have hcp := Matrix.charpoly_eq_of_mul_eq_mul (hMdet ▸ one_ne_zero) hWM
  rw [cwWMat_charpoly, Matrix.charpoly_diagonal] at hcp; exact (isRootTriple_iff _ _).mpr hcp

/-- Sum of phases `η_0 + η_1 + η_2 = θ - 3 ρ t`. -/
theorem cwEta_sum {α β a b q : ℝ} {lam : ℂ} {w : Fin 3 → ℂ}
    (hw : IsRootTriple (cwCharPoly α β a b q lam) w) (x t : ℝ) :
    ∑ i : Fin 3, cwEta (w i) x t =
      (cwTheta α β a b q x t : ℂ) - 3 * cwRho α β a b lam * (t : ℂ) := by
  obtain ⟨h1, h2⟩ := vieta_of_isRootTriple_charPolyLambda (cwCharPoly_apply α β a b q lam ▸ hw)
  have hsq : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = (cwNu α β a b q : ℂ) + 3 * cwRho α β a b lam := by
    rw [show w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = (w 0 + w 1 + w 2) ^ 2 - 2 *
      (w 0 * w 1 + w 0 * w 2 + w 1 * w 2) by ring, h1, h2, cwNu_apply, cwRho_apply, cwP_apply]
    push_cast; ring
  rw [Fin.sum_univ_three, cwEta_apply, cwEta_apply, cwEta_apply, cwTheta_apply]; push_cast
  linear_combination (x : ℂ) * h1 - (t : ℂ) * hsq

/-- Phase difference identity `η_{n+1} - η_{n+2} = k_n x - ω_n t`. -/
theorem cwEta_sub_eq (w : Fin 3 → ℂ) (n : Fin 3) (x t : ℝ) :
    cwEta (w (n + 1)) x t - cwEta (w (n + 2)) x t =
      kDiff w n * (x : ℂ) - omegaDiff w n * (t : ℂ) := by
  simp only [cwEta_apply, kDiff_apply, omegaDiff_apply]; ring

/-- Diagonal-conjugation cross-product identity. -/
theorem diag_conj_cross_identity (α β a b q x t : ℝ) (u v : Fin 3 → ℂ) :
    let R := cwRMat α β a b q x t
    Complex.exp (Complex.I * (cwTheta α β a b q x t : ℂ)) •
        Matrix.vecMulVec (R *ᵥ u) ((R *ᵥ u) ⨯₃ (R *ᵥ v)) =
      R * Matrix.vecMulVec u (u ⨯₃ v) * R⁻¹ := by
  intro R; have hexp := Complex.exp_ne_zero (Complex.I * (cwTheta α β a b q x t : ℂ))
  ext i j; dsimp only [R]; rw [Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, inv_cwRMat,
    cwRMat_eq_diag_inv, Matrix.mul_diagonal, Matrix.diagonal_mul]
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [Matrix.mulVec, dotProduct, cross_apply, Matrix.vecMulVec_apply,
      Fin.sum_univ_three, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      Fin.reduceEq]; field_simp; ring)

private lemma adCommutator_sigmaMat_conj_cwRMat (α β a b q x t : ℝ)
    (M : Matrix (Fin 3) (Fin 3) ℂ) : let R := cwRMat α β a b q x t
    Matrix.adCommutator sigmaMat (R * M * R⁻¹) = R * Matrix.adCommutator sigmaMat M * R⁻¹ := by
  intro R; have hcomm (d : Fin 3 → ℂ) : sigmaMat * Matrix.diagonal d =
      Matrix.diagonal d * sigmaMat := by
    rw [sigmaMat_def, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1; ext; ring
  have hSR : sigmaMat * R = R * sigmaMat := hcomm _
  have hSRi : sigmaMat * R⁻¹ = R⁻¹ * sigmaMat := by dsimp only [R]; rw [inv_cwRMat]; exact hcomm _
  simp only [Matrix.adCommutator_apply, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc sigmaMat R, hSR, Matrix.mul_assoc R sigmaMat,
    ← Matrix.mul_assoc R M (R⁻¹ * sigmaMat), ← hSRi]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]

/-- Explicit continuous-wave basis eigenmode formula `F^{(jm)}`. -/
theorem cwEigenmodeF_eq {α β a b q : ℝ} {lam : ℂ} {w : Fin 3 → ℂ} {f : Fin 3 → Fin 3 → ℂ}
    (hf : ∀ k, cwWMat α β a b q lam *ᵥ f k = w k • f k)
    (hdet : f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1) (x t : ℝ) {j n m : Fin 3}
    (hjm : j ≠ m) (hnj : n ≠ j) (hnm : n ≠ m) :
    let Psi := cwPsiHat α β a b q lam x t * Matrix.of fun i k ↦ f k i
    eigenmodeF Psi (basisMat j m) =
      (Complex.exp (Complex.I * (cwEta (w j) x t - cwEta (w m) x t)) * permParity j n m) •
        (cwRMat α β a b q x t *
          Matrix.adCommutator sigmaMat (Matrix.vecMulVec (f j) (f j ⨯₃ f n)) *
          (cwRMat α β a b q x t)⁻¹) := by
  intro Psi
  have hPsi_det : Psi.det = 1 := by
    have hcol (k) : colVec (Matrix.of fun i r ↦ f r i) k = f k := funext fun _ ↦ colVec_apply ..
    dsimp [Psi]; rw [Matrix.det_mul, det_cwPsiHat, one_mul, det_eq_dotProduct_crossProduct,
      hcol 0, hcol 1, hcol 2]; exact hdet
  have hcol (k) : colVec Psi k = cwPsiCol α β a b q lam x t (f k) := by
    ext i; simp only [Psi, colVec_apply, cwPsiCol_apply, Matrix.mul_apply, Matrix.mulVec,
      dotProduct, Matrix.of_apply]
  rw [eigenmodeF_basisMat_eq hPsi_det hjm hnj hnm]
  simp_rw [hcol, cwPsiCol_of_eigenvector x t (hf _), map_smul, LinearMap.smul_apply,
    Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_smul, map_smul, smul_smul]
  have heta : Complex.I * (cwEta (w j) x t + cwRho α β a b lam * (t : ℂ)) +
      (Complex.I * (cwEta (w n) x t + cwRho α β a b lam * (t : ℂ)) + Complex.I *
        (cwEta (w j) x t + cwRho α β a b lam * (t : ℂ))) = Complex.I * (cwEta (w j) x t -
          cwEta (w m) x t) + Complex.I * (cwTheta α β a b q x t : ℂ) := by
    have hjmn : cwEta (w j) x t + cwEta (w m) x t + cwEta (w n) x t =
        ∑ i : Fin 3, cwEta (w i) x t := by
      rw [Fin.sum_univ_three]; rcases fin3_cases j with rfl | rfl | rfl <;>
        rcases fin3_cases m with rfl | rfl | rfl <;> rcases fin3_cases n with rfl | rfl | rfl
      all_goals first | exact absurd rfl hjm | exact absurd rfl hnj.symm |
        exact absurd rfl hnm.symm | ring
    linear_combination Complex.I * (hjmn + cwEta_sum (isRootTriple_of_eigenbasis hf hdet) x t)
  rw [← Complex.exp_add, ← Complex.exp_add, heta, Complex.exp_add,
    mul_left_comm (permParity j n m), ← mul_assoc, ← smul_smul,
    ← map_smul (Matrix.adCommutator sigmaMat), diag_conj_cross_identity,
    adCommutator_sigmaMat_conj_cwRMat]

/-! ### Algebraic-Analytic Linear Instability Bridge -/

private lemma triple_product_pm_one {f : Fin 3 → Fin 3 → ℂ} (hdet : f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1)
    {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : f a ⬝ᵥ (f b ⨯₃ f c) ≠ 0 := by
  intro h0; have hsq : (f 0 ⬝ᵥ (f 1 ⨯₃ f 2)) ^ 2 = (f a ⬝ᵥ (f b ⨯₃ f c)) ^ 2 := by
    rcases fin3_cases a with rfl | rfl | rfl <;> rcases fin3_cases b with rfl | rfl | rfl <;>
      rcases fin3_cases c with rfl | rfl | rfl
    all_goals first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
      (simp only [dotProduct, cross_apply, Fin.sum_univ_three, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons]; first | done | ring)
  rw [hdet, h0, one_pow, zero_pow two_ne_zero] at hsq; exact one_ne_zero hsq

/-- Non-vanishing of `[Σ, f_j (f_j × f_n)^T]` for any normalized triple `(f_0, f_1, f_2)`. -/
theorem adCommutator_sigmaMat_basis_cross_ne_zero {f : Fin 3 → Fin 3 → ℂ}
    (hdet : f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1) {j n : Fin 3} (hjn : j ≠ n) :
    Matrix.adCommutator sigmaMat (Matrix.vecMulVec (f j) (f j ⨯₃ f n)) ≠ 0 := by
  let u := f j; let z := f j ⨯₃ f n
  obtain ⟨m, hmj, hmn⟩ : ∃ m : Fin 3, m ≠ j ∧ m ≠ n := by
    rcases fin3_cases j with rfl | rfl | rfl <;> rcases fin3_cases n with rfl | rfl | rfl
    all_goals first | exact absurd rfl hjn | exact ⟨0, by decide, by decide⟩ |
      exact ⟨1, by decide, by decide⟩ | exact ⟨2, by decide, by decide⟩
  have hfz : f m ⬝ᵥ z ≠ 0 := triple_product_pm_one hdet hmj hmn hjn
  have huf : u ⬝ᵥ (f n ⨯₃ f m) ≠ 0 := triple_product_pm_one hdet hjn hmj.symm hmn.symm
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin 3, u a₀ ≠ 0 := by
    by_contra h; push Not at h; exact huf (by simp [show u = 0 from funext h])
  intro hzero; have hz_supp (b : Fin 3) (hba : b ≠ a₀) : z b = 0 := by
    have hc := congrFun (congrFun hzero a₀) b
    simp only [Matrix.zero_apply, Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply,
      sigmaMat_apply, ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.vecMulVec_apply] at hc
    exact ((mul_eq_zero.mp (by linear_combination hc : (sigmaDiag a₀ - sigmaDiag b) *
      (u a₀ * z b) = 0)).resolve_left (sigmaDiag_sub_ne_zero hba.symm) |>
        mul_eq_zero.mp).resolve_left ha₀
  have hza₀ : z a₀ ≠ 0 := fun h0 ↦ hfz (by
    simp [show z = 0 from funext fun b ↦ by_cases (fun h : b = a₀ ↦ h ▸ h0) (hz_supp b)])
  exact (by
    rw [dotProduct, Finset.sum_eq_single a₀ (fun b _ hba ↦ by rw [hz_supp b hba, mul_zero])
      (by simp)]
    exact mul_ne_zero ha₀ hza₀ : u ⬝ᵥ z ≠ 0) (dot_self_cross _ _)

private lemma adjugate_trace_eq_eval_derivative_charpoly (W : Matrix (Fin 3) (Fin 3) ℂ) (t : ℂ) :
    (t • (1 : Matrix (Fin 3) (Fin 3) ℂ) - W).adjugate.trace = W.charpoly.derivative.eval t := by
  rw [Matrix.charpoly, Matrix.det_fin_three, Matrix.trace, Matrix.adjugate_fin_three,
    Fin.sum_univ_three]
  simp only [Matrix.diag_apply, Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq,
    Fin.reduceEq, not_false_eq_true, Fin.isValue, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, derivative_add,
    derivative_sub, derivative_neg, derivative_mul, derivative_C, derivative_X, eval_add,
    eval_sub, eval_neg, eval_mul, eval_C, eval_X, eval_zero, eval_one]; ring

/-- Existence of a normalized eigenbasis whenever `w` has three pairwise-distinct roots. -/
theorem exists_normalized_eigenbasis_of_injective {α β a b q : ℝ} {lam : ℂ} {w : Fin 3 → ℂ}
    (hinj : Function.Injective w) (hw : IsRootTriple (cwCharPoly α β a b q lam) w) :
    ∃ f : Fin 3 → Fin 3 → ℂ,
      (∀ k, cwWMat α β a b q lam *ᵥ f k = w k • f k) ∧ f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1 := by
  let W := cwWMat α β a b q lam; have hne (a b : Fin 3) (h : a ≠ b) := sub_ne_zero.mpr (hinj.ne h)
  have hcp : W.charpoly = (X - C (w 0)) * (X - C (w 1)) * (X - C (w 2)) := by
    rw [cwWMat_charpoly, (isRootTriple_iff _ _).mp hw, Fin.prod_univ_three, mul_assoc]
  have hsingle (k : Fin 3) : ∃ g : Fin 3 → ℂ, g ≠ 0 ∧ W *ᵥ g = w k • g := by
    let A : Matrix (Fin 3) (Fin 3) ℂ := w k • 1 - W
    have hAdet : A.det = 0 := by
      rw [show A = Matrix.scalar (Fin 3) (w k) - W from by ext i j; by_cases h : i = j <;>
        simp [A, h], ← Matrix.eval_charpoly W (w k), hcp]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp
    have htr_ne : A.adjugate.trace ≠ 0 := by
      rw [adjugate_trace_eq_eval_derivative_charpoly W (w k), hcp]
      simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul,
        mul_one, eval_add, eval_mul, eval_sub, eval_X, eval_C]
      rcases fin3_cases k with rfl | rfl | rfl <;> simp only [sub_self, mul_zero, zero_mul,
        zero_add, add_zero]
      all_goals exact mul_ne_zero (hne _ _ (by decide)) (hne _ _ (by decide))
    obtain ⟨c₀, hc₀⟩ : ∃ c₀ : Fin 3, A.adjugate c₀ c₀ ≠ 0 := by
      by_contra h; push Not at h; exact htr_ne (by simp [Matrix.trace, h])
    refine ⟨colVec A.adjugate c₀, fun h0 ↦ hc₀ (by simpa [colVec_apply] using congrFun h0 c₀), ?_⟩
    have hAg : A *ᵥ colVec A.adjugate c₀ = 0 := by
      ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, colVec_apply] using congrFun
        (congrFun (by rw [Matrix.mul_adjugate, hAdet, zero_smul] : A * A.adjugate = 0) i) c₀
    rwa [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero, eq_comm] at hAg
  choose g hg_ne hg_eig using hsingle
  let M : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k ↦ g k i
  have hM_inj : Function.Injective (M *ᵥ ·) := by
    rw [show (M *ᵥ ·) = (Matrix.mulVecLin M : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 3 → ℂ)) from rfl,
      ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']; intro c hc
    have hsum : c 0 • g 0 + c 1 • g 1 + c 2 • g 2 = 0 := by
      ext i; simpa [M, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mul_comm] using
        congrFun hc i
    have hact (j r : Fin 3) (a : ℂ) :
        (W - w j • 1) *ᵥ (a • g r) = (a * (w r - w j)) • g r := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_smul, hg_eig r,
        smul_smul, smul_smul, ← sub_smul]; congr 1; ring
    ext k; rcases fin3_cases k with rfl | rfl | rfl <;>
      [have hr := congrArg (fun v ↦ (W - w 1 • 1) *ᵥ ((W - w 2 • 1) *ᵥ v)) hsum;
       have hr := congrArg (fun v ↦ (W - w 0 • 1) *ᵥ ((W - w 2 • 1) *ᵥ v)) hsum;
       have hr := congrArg (fun v ↦ (W - w 0 • 1) *ᵥ ((W - w 1 • 1) *ᵥ v)) hsum] <;>
      (simp only [Matrix.mulVec_zero, Matrix.mulVec_add, hact, sub_self, mul_zero,
        zero_smul, add_zero, zero_add] at hr
       exact mul_eq_zero.mp ((mul_eq_zero.mp ((smul_eq_zero.mp hr).resolve_right (hg_ne _))
         ).resolve_right (hne _ _ (by decide))) |>.resolve_right (hne _ _ (by decide)))
  have hd_ne : g 0 ⬝ᵥ (g 1 ⨯₃ g 2) ≠ 0 := by
    have hcol (k) : colVec M k = g k := funext fun _ ↦ colVec_apply ..
    rw [← show M.det = g 0 ⬝ᵥ (g 1 ⨯₃ g 2) from by
      rw [det_eq_dotProduct_crossProduct, hcol 0, hcol 1, hcol 2]]
    exact ((Matrix.isUnit_iff_isUnit_det M).mp (Matrix.mulVec_injective_iff_isUnit.mp hM_inj)
      ).ne_zero
  refine ⟨![(g 0 ⬝ᵥ (g 1 ⨯₃ g 2))⁻¹ • g 0, g 1, g 2], fun k ↦ ?_, ?_⟩
  · rcases fin3_cases k with rfl | rfl | rfl
    exacts [by rw [Matrix.cons_val_zero, Matrix.mulVec_smul, hg_eig 0, smul_comm], hg_eig 1,
      hg_eig 2]
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hd_ne

private lemma hasEntryDerivAt_cwQ (α β a b q x t : ℝ) :
    Matrix.HasEntryDerivAt (fun s ↦ yonQ α β (cwS α β a b q s t) (cwL b s t))
      (yonQVar α (cwSx α β a b q x t) 0) x := by
  have hS := hasDerivAt_cwS_x α β a b q x t; rw [Matrix.hasEntryDerivAt_iff]; intro i j
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl <;>
    simp only [yonQ_apply, yonQVar_apply, cwL_apply, Complex.ofReal_zero, mul_zero, sub_zero,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  all_goals first | exact hasDerivAt_const x _ | exact hS | exact hS.star |
    exact hS.const_mul _ | exact hS.star.const_mul _

/-- Any CW fundamental solution `Ψ(x, t) = \hat{Ψ}(x, t, λ) F₀` (`det F₀ = 1`) solves the CW Lax
pair and yields solutions of the linearized YON operator via `theorem_one_F_solves_linearized`. -/
theorem cw_eigenmodeF_solves_linearized (α β a b q : ℝ) (lam : ℂ) {F₀ : Matrix (Fin 3) (Fin 3) ℂ}
    (hF₀ : F₀.det = 1) (M : Matrix (Fin 3) (Fin 3) ℂ) (x t : ℝ) :
    let Psi : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s u ↦ cwPsiHat α β a b q lam s u * F₀
    let F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s u ↦ eigenmodeF (Psi s u) M
    (Psi x t).det = 1 ∧ Matrix.HasEntryDerivAt (fun s ↦ Psi s t)
      (laxX (yonQ α β (cwS α β a b q x t) (cwL b x t)) lam * Psi x t) x ∧
    Matrix.HasEntryDerivAt (fun u ↦ Psi x u) (laxT yonA (yonB α (cwS α β a b q x t))
      (yonC α β (cwS α β a b q x t) (cwSx α β a b q x t) (cwL b x t)) lam * Psi x t) t ∧
    IsOffDiag (F x t) ∧
    ∃ (Fx : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (dCx Ft : Matrix (Fin 3) (Fin 3) ℂ),
      (∀ᶠ s in 𝓝 x, Matrix.HasEntryDerivAt (fun u ↦ F u t) (Fx s) s) ∧
      Matrix.HasEntryDerivAt (fun s ↦ linearizedC yonA
        (yonQ α β (cwS α β a b q s t) (cwL b s t)) (F s t) (Fx s)) dCx x ∧
      Matrix.HasEntryDerivAt (fun u ↦ F x u) Ft t ∧ Ft = linearizedOp
        (yonQ α β (cwS α β a b q x t) (cwL b x t)) (yonC α β (cwS α β a b q x t)
          (cwSx α β a b q x t) (cwL b x t)) (F x t) (linearizedC yonA (yonQ α β
          (cwS α β a b q x t) (cwL b x t)) (F x t) (Fx x)) dCx := by
  intro Psi F
  have hdet (s u : ℝ) : (Psi s u).det = 1 := by
    simp only [Psi, Matrix.det_mul, det_cwPsiHat, one_mul, hF₀]
  have hPsix (s : ℝ) : Matrix.HasEntryDerivAt (fun u ↦ Psi u t) (laxX (yonQ α β
      (cwS α β a b q s t) (cwL b s t)) lam * Psi s t) s :=
    ((cwPsiHat_solves_laxPair α β a b q lam s t).1.mul (.const F₀ s)).congr_deriv
      (by rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc])
  have hPsit : Matrix.HasEntryDerivAt (fun u ↦ Psi x u) (laxT yonA (yonB α (cwS α β a b q x t))
      (yonC α β (cwS α β a b q x t) (cwSx α β a b q x t) (cwL b x t)) lam * Psi x t) t :=
    ((cwPsiHat_solves_laxPair α β a b q lam x t).2.mul (.const F₀ t)).congr_deriv
      (by rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc])
  have hlin := theorem_one_F_solves_linearized isDiagMatrix_yonA
    (Q := fun s u ↦ yonQ α β (cwS α β a b q s u) (cwL b s u))
    (Qx := fun s u ↦ yonQVar α (cwSx α β a b q s u) 0) (Psi := Psi) M lam x t
    (hasEntryDerivAt_cwQ α β a b q x t) (Filter.Eventually.of_forall hPsix)
    (by rwa [← yonB_eq_laxB, ← yonC_eq_laxC]) (by rw [hdet x t]; exact one_ne_zero)
  rw [← yonC_eq_laxC] at hlin; exact ⟨hdet x t, hPsix x, hPsit, hlin⟩

private lemma exists_unstable_spectral_triple {q r : ℝ} (hr : r ≠ 0) :
    ∃ (Λ : ℂ) (w : Fin 3 → ℂ) (n : Fin 3),
      Λ ∈ stabilitySpectrumLambda q r ∧ IsRootTriple (charPolyLambda q r Λ) w ∧
      Function.Injective w ∧ (kDiff w n).im = 0 ∧ 0 < gainMode w n := by
  obtain ⟨hstr, -, -⟩ := spectrum_classification q r
  obtain ⟨htr, -, -⟩ := spectrum_trichotomy q r
  rw [isSpectrumLGType_def_iff, isSpectrumBType_def_iff] at htr
  obtain ⟨ζ, hζ, hQ₂⟩ : ∃ ζ : ℝ, 0 < ζ ∧ polyQ₂ q r ζ < 0 := by
    rcases htr with h | ⟨-, ζ₂, ζ₃, _, _, hs⟩ | ⟨-, ζ₃, hζ₃, hs⟩
    · exact absurd h (fun ht ↦ hr (hstr.mp ht))
    · exact ⟨(ζ₂ + ζ₃) / 2, by linarith,
        ((mem_complexSliceSet_iff q r _).mp (by rw [hs]; constructor <;> linarith)).2⟩
    · exact ⟨ζ₃ / 2, half_pos hζ₃,
        ((mem_complexSliceSet_iff q r _).mp (by rw [hs]; exact ⟨by linarith, by linarith⟩)).2⟩
  obtain ⟨Λ, hΛim, hP⟩ := (exists_complex_Lambda_at_zeta_iff hζ.le).mpr hQ₂
  obtain ⟨w, hw⟩ := exists_isRootTriple_charPolyLambda q r Λ
  obtain ⟨n, -, hn⟩ := Finset.prod_eq_zero_iff.mp (polyPcal_eq_prod_kDiff_sq hw ▸ hP)
  have hkn2 : kDiff w n ^ 2 = (ζ : ℂ) := (sub_eq_zero.mp hn).symm
  have hkn_ne : kDiff w n ≠ 0 :=
    fun h0 ↦ hζ.ne' (Complex.ofReal_injective (by rw [← hkn2, h0]; norm_num))
  have hkn_im : (kDiff w n).im = 0 := by
    have he := Complex.ext_iff.mp hkn2
    simp only [sq, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] at he
    exact (mul_eq_zero.mp (by linarith [he.2] : (kDiff w n).re * (kDiff w n).im = 0)).elim
      (fun _ ↦ by_contra fun hnz ↦ by nlinarith [he.1, sq_pos_of_ne_zero hnz]) id
  obtain ⟨hvieta1, hvieta2⟩ := vieta_of_isRootTriple_charPolyLambda hw
  have hsum_im : (w 0).im + (w 1).im + (w 2).im = 0 := by
    simpa [Complex.add_im] using congrArg Complex.im hvieta1
  have hsub_im : (w (n + 1)).im - (w (n + 2)).im = 0 := by simpa [kDiff_apply] using hkn_im
  have hcontra : (w n).im = (w (n + 1)).im ∨ (w (n + 1)).im + (w (n + 2)).im = 0 → False :=
    fun h ↦ hΛim (by
      have him (j : Fin 3) : (w j).im = 0 := by
        rcases h with h | h <;> rcases fin3_cases n with rfl | rfl | rfl <;>
          rcases fin3_cases j with rfl | rfl | rfl <;>
          (simp only [Fin.reduceAdd] at hsub_im h; linarith)
      rw [show Λ = -(w 0 * w 1 + w 0 * w 2 + w 1 * w 2) by linear_combination hvieta2]
      simp [Complex.add_im, Complex.mul_im, him 0, him 1, him 2])
  have hinj : Function.Injective w := fun a b hab ↦ by_contra fun hne ↦ by
    have h12 : w (n + 1) ≠ w (n + 2) := fun e ↦ hkn_ne (by rw [kDiff_apply, sub_eq_zero.mpr e])
    refine hcontra (.inl ?_)
    rcases fin3_cases n with rfl | rfl | rfl <;> rcases fin3_cases a with rfl | rfl | rfl <;>
      rcases fin3_cases b with rfl | rfl | rfl
    all_goals first | exact absurd rfl hne | exact absurd hab h12 | exact absurd hab.symm h12 |
      (have := congrArg Complex.im hab; simp only [Fin.reduceAdd] at hsub_im ⊢; linarith)
  have hom_im : (omegaDiff w n).im ≠ 0 := fun ho ↦ by
    rw [show omegaDiff w n = kDiff w n * (w (n + 1) + w (n + 2)) by
      simp only [omegaDiff_apply, kDiff_apply]; ring,
      Complex.mul_im, hkn_im, zero_mul, add_zero] at ho
    exact hcontra (.inr (by
      simpa using (mul_eq_zero.mp ho).resolve_left fun hzr ↦ hkn_ne (Complex.ext hzr hkn_im)))
  exact ⟨Λ, w, n, (mem_stabilitySpectrumLambda_iff_exists_polyPcal q r Λ).mpr ⟨ζ, hζ.le, hP⟩,
    hw, hinj, hkn_im, by rw [gainMode_apply]; exact abs_pos.mpr hom_im⟩

/-- Exponential instability bridge: whenever `r = a^2 (2 α (q + α b) - β) ≠ 0`, there exist a
spectral point `λ ∈ S`, distinct eigenvalues `w`, normalized eigenbasis `f`, basis eigenmode
`F = F^{(jm)}`, and matrix entry `(a₀, b₀)` such that `F` solves the linearized CW system at
every `(x, t)` and satisfies `‖F(x, t)_{a₀, b₀}‖ = c e^{γ t}` (`c > 0`, `γ = Γ_n > 0`),
constant in `x` and diverging exponentially as `t → +∞`. -/
theorem cw_instability_exponential_growth {α β a b q : ℝ} (hr : cwR α β a b q ≠ 0) :
    ∃ (lam : ℂ) (w : Fin 3 → ℂ) (f : Fin 3 → Fin 3 → ℂ) (j m n a₀ b₀ : Fin 3) (c : ℝ),
      lam ∈ stabilitySpectrum α β a b q ∧ IsRootTriple (cwCharPoly α β a b q lam) w ∧
      (∀ k, cwWMat α β a b q lam *ᵥ f k = w k • f k) ∧ f 0 ⬝ᵥ (f 1 ⨯₃ f 2) = 1 ∧
      j ≠ m ∧ n ≠ j ∧ n ≠ m ∧ 0 < gainMode w n ∧ 0 < c ∧
      let Psi : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ :=
        fun s u ↦ cwPsiHat α β a b q lam s u * Matrix.of fun i k ↦ f k i
      let F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s u ↦ eigenmodeF (Psi s u) (basisMat j m)
      (∀ x t : ℝ, (Psi x t).det = 1) ∧ (∀ x t : ℝ, Matrix.HasEntryDerivAt (fun s ↦ Psi s t)
          (laxX (yonQ α β (cwS α β a b q x t) (cwL b x t)) lam * Psi x t) x ∧
        Matrix.HasEntryDerivAt (fun u ↦ Psi x u) (laxT yonA (yonB α (cwS α β a b q x t))
          (yonC α β (cwS α β a b q x t) (cwSx α β a b q x t) (cwL b x t)) lam * Psi x t) t) ∧
      (∀ x t : ℝ, IsOffDiag (F x t) ∧
        ∃ (Fx : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (dCx Ft : Matrix (Fin 3) (Fin 3) ℂ),
          (∀ᶠ s in 𝓝 x, Matrix.HasEntryDerivAt (fun u ↦ F u t) (Fx s) s) ∧
          Matrix.HasEntryDerivAt (fun s ↦ linearizedC yonA
            (yonQ α β (cwS α β a b q s t) (cwL b s t)) (F s t) (Fx s)) dCx x ∧
          Matrix.HasEntryDerivAt (fun u ↦ F x u) Ft t ∧ Ft = linearizedOp
            (yonQ α β (cwS α β a b q x t) (cwL b x t)) (yonC α β (cwS α β a b q x t)
              (cwSx α β a b q x t) (cwL b x t)) (F x t) (linearizedC yonA (yonQ α β
              (cwS α β a b q x t) (cwL b x t)) (F x t) (Fx x)) dCx) ∧
      (∀ x t : ℝ, ‖F x t a₀ b₀‖ = c * Real.exp (gainMode w n * t)) ∧
      (∀ x : ℝ, Filter.Tendsto (fun t ↦ ‖F x t a₀ b₀‖) Filter.atTop Filter.atTop) := by
  obtain ⟨Λ, w, n, hΛ_spec, hwΛ, hinj, hkn_im, hgain⟩ := exists_unstable_spectral_triple hr
  obtain ⟨lam, hlam_sq⟩ := IsAlgClosed.exists_root (X ^ 2 - C (Λ + (cwP α β a b : ℂ)))
    (by rw [degree_X_pow_sub_C (by norm_num) _]; decide)
  have hlamΛ : lam ^ 2 - (cwP α β a b : ℂ) = Λ := by
    linear_combination
      (by simpa [sub_eq_zero] using hlam_sq : lam ^ 2 - (Λ + (cwP α β a b : ℂ)) = 0)
  have hw_cw : IsRootTriple (cwCharPoly α β a b q lam) w := by
    rw [cwCharPoly_apply, hlamΛ]; exact hwΛ
  obtain ⟨f, hfeig, hfdet⟩ := exists_normalized_eigenbasis_of_injective hinj hw_cw
  let j : Fin 3 := if 0 < (omegaDiff w n).im then n + 1 else n + 2
  let m : Fin 3 := if 0 < (omegaDiff w n).im then n + 2 else n + 1
  have hfin : n ≠ n + 1 ∧ n ≠ n + 2 ∧ n + 1 ≠ n + 2 := by
    rcases fin3_cases n with rfl | rfl | rfl <;> decide
  have hjm : j ≠ m := by dsimp [j, m]; split_ifs <;> [exact hfin.2.2; exact hfin.2.2.symm]
  have hnj : n ≠ j := by dsimp [j]; split_ifs <;> [exact hfin.1; exact hfin.2.1]
  have hnm : n ≠ m := by dsimp [m]; split_ifs <;> [exact hfin.2.1; exact hfin.1]
  let K := Matrix.adCommutator sigmaMat (Matrix.vecMulVec (f j) (f j ⨯₃ f n))
  obtain ⟨a₀, b₀, ha₀b₀⟩ : ∃ a₀ b₀ : Fin 3, K a₀ b₀ ≠ 0 := by
    by_contra h; push Not at h
    exact adCommutator_sigmaMat_basis_cross_ne_zero hfdet hnj.symm (Matrix.ext h)
  let F₀ : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i k ↦ f k i
  have hF₀_det : F₀.det = 1 := by
    have hcol (k) : colVec F₀ k = f k := funext fun _ ↦ colVec_apply ..
    rw [det_eq_dotProduct_crossProduct, hcol 0, hcol 1, hcol 2]; exact hfdet
  have hnorm (x t : ℝ) : ‖eigenmodeF (cwPsiHat α β a b q lam x t * F₀) (basisMat j m) a₀ b₀‖ =
      ‖K a₀ b₀‖ * Real.exp (gainMode w n * t) := by
    dsimp only [F₀]; rw [cwEigenmodeF_eq hfeig hfdet x t hjm hnj hnm]
    have hRK : ‖(cwRMat α β a b q x t * K * (cwRMat α β a b q x t)⁻¹) a₀ b₀‖ = ‖K a₀ b₀‖ := by
      have hdn (φ : ℂ) (i : Fin 3) (hre : φ.re = 0) :
          ‖(![1, Complex.exp φ, 1] : Fin 3 → ℂ) i‖ = 1 := by
        rcases fin3_cases i with rfl | rfl | rfl <;> simp [Complex.norm_exp, hre]
      rw [Matrix.mul_assoc, inv_cwRMat, cwRMat_def]; dsimp only
      rw [Matrix.diagonal_mul, Matrix.mul_diagonal, norm_mul, norm_mul,
        hdn _ a₀ (by simp [-cwTheta_apply]), hdn _ b₀ (by simp [-cwTheta_apply]), one_mul, mul_one]
    have hpar : ‖permParity j n m‖ = 1 := by
      dsimp [j, m]; split_ifs <;> rcases fin3_cases n with rfl | rfl | rfl <;>
        simp [permParity_def]
    have him_d : (cwEta (w (n + 1)) x t - cwEta (w (n + 2)) x t).im =
        -(omegaDiff w n).im * t := by
      rw [cwEta_sub_eq]; simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, hkn_im]; ring
    have hexp_norm : ‖Complex.exp (Complex.I * (cwEta (w j) x t - cwEta (w m) x t))‖ =
        Real.exp (gainMode w n * t) := by
      rw [Complex.norm_exp, gainMode_apply, Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul,
        one_mul, zero_sub]; congr 1
      by_cases hp : 0 < (omegaDiff w n).im <;> simp only [j, m, hp, ↓reduceIte]
      · rw [him_d, abs_of_pos hp]; ring
      · rw [← neg_sub (cwEta (w (n + 1)) x t), Complex.neg_im, him_d,
          abs_of_nonpos (not_lt.mp hp)]; ring
    dsimp only [K] at hRK
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul, hpar, mul_one, hexp_norm, hRK]; ring
  have hsol (x t : ℝ) := cw_eigenmodeF_solves_linearized α β a b q lam hF₀_det (basisMat j m) x t
  refine ⟨lam, w, f, j, m, n, a₀, b₀, ‖K a₀ b₀‖,
    (mem_stabilitySpectrum_iff_mem_stabilitySpectrumLambda _ _ _ _ _ _).mpr (hlamΛ ▸ hΛ_spec),
    hw_cw, hfeig, hfdet, hjm, hnj, hnm, hgain, norm_pos_iff.mpr ha₀b₀, fun x t ↦ (hsol x t).1,
    fun x t ↦ ⟨(hsol x t).2.1, (hsol x t).2.2.1⟩, fun x t ↦ (hsol x t).2.2.2, hnorm, fun x ↦
      ((Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop hgain)).const_mul_atTop
        (norm_pos_iff.mpr ha₀b₀)).congr fun t ↦ (hnorm x t).symm⟩

end

end Papers.arxiv_2109_04296
