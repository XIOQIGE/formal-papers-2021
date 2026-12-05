module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Miguel Arrazola, Olivia Di Matteo,
   Nicolás Quesada, Soran Jahangiri, Alain Delgado, Nathan Killoran, "Universal quantum circuits
   for quantum chemistry", arXiv:2106.13839, https://arxiv.org/abs/2106.13839, DOI:
   https://doi.org/10.22331/q-2022-06-20-742. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_13839.Gates
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Analytical gradients and parameter-shift rules for Givens rotations

This module formalizes Section 5.3 ("Analytical gradients", `main.tex:461-499`) of Arrazola et al.,
*Universal quantum circuits for quantum chemistry* (`arXiv:2106.13839`).

## Main definitions

* `Papers.arxiv_2106_13839.blockGenerator`, `Papers.arxiv_2106_13839.blockGeneratorPlus`,
  `Papers.arxiv_2106_13839.blockGeneratorMinus`: the block-diagonal generator `H = 0 ⊕ H̃` and
  its self-inverse decomposition `H_± = (±1) ⊕ H̃` (`main.tex:462-466`).
* `Papers.arxiv_2106_13839.expectationCost`: the expectation value cost function
  `C(θ) = ⟨ψ | U†(θ) K U(θ) | ψ⟩` (`main.tex:485`).
* `Papers.arxiv_2106_13839.givensPlus`, `Papers.arxiv_2106_13839.givensMinus`: the
  self-inverse-generated unitaries `G_±(θ)` for the two-qubit Givens rotation `G(θ)`
  (`main.tex:490-497`).

## Main results

* `Papers.arxiv_2106_13839.blockGenerator_eq_half_sum`,
  `Papers.arxiv_2106_13839.blockGeneratorPlus_mul_self`,
  `Papers.arxiv_2106_13839.blockGeneratorMinus_mul_self`,
  `Papers.arxiv_2106_13839.commute_blockGeneratorPlus_blockGeneratorMinus`: algebraic identities
  for `H_±` (`main.tex:464-479`).
* `Papers.arxiv_2106_13839.exp_I_smul_of_mul_self_eq_one`: Euler's formula
  `exp(i θ A) = cos(θ) · 1 + i sin(θ) · A` whenever `A² = 1`.
* `Papers.arxiv_2106_13839.exp_blockGenerator_eq_mul_half`:
  `exp(i θ H) = exp(i (θ/2) H₊) * exp(i (θ/2) H₋) = 1 ⊕ exp(i θ H̃)` (`main.tex:469-473`).
* `Papers.arxiv_2106_13839.parameterShift_literal_counterexample`: Formalization Note
  counterexample showing that for `U(θ) = exp(i θ A)` with `A² = 1` (without the half-angle
  factor `1/2`), the literal denominator `2 sin(s)` in `main.tex:483` fails at `A = X, K = Z,
  |ψ⟩ = |0⟩, θ = π/4, s = π/2`.
* `Papers.arxiv_2106_13839.parameterShift_selfInverse` and
  `Papers.arxiv_2106_13839.parameterShift_halfAngle`: sharp parameter-shift rules with
  denominator `sin(2s)` for `exp(i θ A)` and denominator `2 sin(s)` for `exp(i (θ/2) A)`.
* `Papers.arxiv_2106_13839.parameterShift_blockGivens`: four-term analytical gradient formula
  with denominator `2 sin(s)` for `U(θ) = U₊(θ/2) U₋(θ/2)`.
* `Papers.arxiv_2106_13839.givensGate_eq_givensPlus_mul_givensMinus` and
  `Papers.arxiv_2106_13839.parameterShift_givensGate`: concrete factorization
  `G(θ) = G₊(θ/2) G₋(θ/2)` and its analytical gradient rule (`main.tex:488-498`).
-/

public section

namespace Papers.arxiv_2106_13839

open Matrix Finset Cslib.Quantum NormedSpace

/-! ### Block-diagonal generator decomposition (`main.tex:462-479`) -/

/-- The block generator `H = 0 ⊕ H̃` generating `U(θ) = 1 ⊕ exp(i θ H̃)`. -/
def blockGenerator (α : Type*) {β : Type*} (Htilde : Matrix β β ℂ) :
    Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks 0 0 0 Htilde

/-- The self-inverse generator `H₊ = (+1) ⊕ H̃` (`main.tex:465`). -/
def blockGeneratorPlus (α : Type*) [DecidableEq α] {β : Type*} (Htilde : Matrix β β ℂ) :
    Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks 1 0 0 Htilde

/-- The self-inverse generator `H₋ = (-1) ⊕ H̃` (`main.tex:465`). -/
def blockGeneratorMinus (α : Type*) [DecidableEq α] {β : Type*} (Htilde : Matrix β β ℂ) :
    Matrix (α ⊕ β) (α ⊕ β) ℂ :=
  Matrix.fromBlocks (-1) 0 0 Htilde

/-- `H = (1/2) (H₊ + H₋)` (`main.tex:464`). -/
theorem blockGenerator_eq_half_sum (α : Type*) [DecidableEq α] {β : Type*}
    (Htilde : Matrix β β ℂ) :
    blockGenerator α Htilde =
      ((1 : ℂ) / 2) • (blockGeneratorPlus α Htilde + blockGeneratorMinus α Htilde) := by
  ext i j
  rcases i with a | b <;> rcases j with c | d
  · simp [blockGenerator, blockGeneratorPlus, blockGeneratorMinus]
  · simp [blockGenerator, blockGeneratorPlus, blockGeneratorMinus]
  · simp [blockGenerator, blockGeneratorPlus, blockGeneratorMinus]
  · simp [blockGenerator, blockGeneratorPlus, blockGeneratorMinus]; ring

/-- If `H̃² = 1`, then `H₊² = 1` (`main.tex:477`). -/
theorem blockGeneratorPlus_mul_self (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] {Htilde : Matrix β β ℂ} (hsq : Htilde * Htilde = 1) :
    blockGeneratorPlus α Htilde * blockGeneratorPlus α Htilde = 1 := by
  rw [blockGeneratorPlus, Matrix.fromBlocks_multiply]
  simp [hsq, Matrix.fromBlocks_one]

/-- If `H̃² = 1`, then `H₋² = 1` (`main.tex:477`). -/
theorem blockGeneratorMinus_mul_self (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] {Htilde : Matrix β β ℂ} (hsq : Htilde * Htilde = 1) :
    blockGeneratorMinus α Htilde * blockGeneratorMinus α Htilde = 1 := by
  rw [blockGeneratorMinus, Matrix.fromBlocks_multiply]
  simp [hsq, Matrix.fromBlocks_one]

/-- `H₊` and `H₋` commute: `[H₊, H₋] = 0` (`main.tex:478`). -/
theorem commute_blockGeneratorPlus_blockGeneratorMinus (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] (Htilde : Matrix β β ℂ) :
    Commute (blockGeneratorPlus α Htilde) (blockGeneratorMinus α Htilde) := by
  rw [Commute, SemiconjBy, blockGeneratorPlus, blockGeneratorMinus,
    Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
  simp

/-- If `H̃` is Hermitian, then `H₊` is Hermitian. -/
theorem blockGeneratorPlus_isHermitian (α : Type*) [DecidableEq α] {β : Type*}
    {Htilde : Matrix β β ℂ} (hH : Htilde.IsHermitian) :
    (blockGeneratorPlus α Htilde).IsHermitian := by
  simp only [Matrix.IsHermitian, blockGeneratorPlus, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_one, Matrix.conjTranspose_zero, hH.eq]

/-- If `H̃` is Hermitian, then `H₋` is Hermitian. -/
theorem blockGeneratorMinus_isHermitian (α : Type*) [DecidableEq α] {β : Type*}
    {Htilde : Matrix β β ℂ} (hH : Htilde.IsHermitian) :
    (blockGeneratorMinus α Htilde).IsHermitian := by
  simp only [Matrix.IsHermitian, blockGeneratorMinus, Matrix.fromBlocks_conjTranspose,
    Matrix.conjTranspose_neg, Matrix.conjTranspose_one, Matrix.conjTranspose_zero, hH.eq]

/-! ### Matrix exponential of Hermitian and self-inverse generators -/

/-- For any Hermitian matrix `A`, `exp(i θ A)` is unitary. -/
theorem exp_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (θ : ℝ) :
    exp ((Complex.I * (θ : ℂ)) • A) ∈ unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_eq_conjTranspose, ← Matrix.exp_conjTranspose,
    Matrix.conjTranspose_smul, hA, Complex.star_def, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  have hcomm : Commute ((Complex.I * (θ : ℂ)) • A) ((-Complex.I * (θ : ℂ)) • A) :=
    (Commute.refl A).smul_left _ |>.smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  have hzero : Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 := by ring
  rw [hzero, zero_smul, exp_zero]

/-- **Euler formula for self-inverse matrices**: if `A² = 1`, then
`exp(i θ A) = cos(θ) · 1 + i sin(θ) · A`. -/
theorem exp_I_smul_of_mul_self_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A * A = 1) (θ : ℝ) :
    exp ((Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin θ : ℂ)) • A := by
  -- Use the standard operator norm on `Matrix ι ι ℂ` via `Matrix.linftyOpNormedRing` so `exp` and
  -- `HasDerivAt` share the exact same topology and normed-algebra instances.
  let _ : NormedAddCommGroup (Matrix ι ι ℂ) := Matrix.linftyOpNormedAddCommGroup
  let _ : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedSpace ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedSpace
  let _ : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : NormedAlgebra ℝ (Matrix ι ι ℂ) := NormedAlgebra.restrictScalars ℝ ℂ (Matrix ι ι ℂ)
  let B : Matrix ι ι ℂ := (-Complex.I) • A
  let g : ℝ → Matrix ι ι ℂ := fun t ↦
    (Real.cos t : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin t : ℂ)) • A
  let f : ℝ → Matrix ι ι ℂ := fun t ↦ exp (t • B) * g t
  have hderiv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ ↦ exp (u • B)) (exp (t • B) * B) t :=
      hasDerivAt_exp_smul_const B t
    have hcos : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ)) (-(Real.sin t : ℂ)) t := by
      simpa using (Real.hasDerivAt_cos t).ofReal_comp
    have hsin : HasDerivAt (fun u : ℝ ↦ Complex.I * (Real.sin u : ℂ))
        (Complex.I * (Real.cos t : ℂ)) t := by
      simpa using ((Real.hasDerivAt_sin t).ofReal_comp).const_mul Complex.I
    have h2 : HasDerivAt g
        ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.cos t : ℂ)) • A) t := by
      have hc : HasDerivAt (fun u : ℝ ↦ (Real.cos u : ℂ) • (1 : Matrix ι ι ℂ))
          ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ)) t :=
        hcos.smul_const (1 : Matrix ι ι ℂ)
      have hs : HasDerivAt (fun u : ℝ ↦ (Complex.I * (Real.sin u : ℂ)) • A)
          ((Complex.I * (Real.cos t : ℂ)) • A) t :=
        hsin.smul_const A
      exact hc.add hs
    have hprod := h1.mul h2
    have hzero : exp (t • B) * B * g t +
        exp (t • B) * ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) +
          (Complex.I * (Real.cos t : ℂ)) • A) = 0 := by
      have hinner : B * g t +
          ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) +
            (Complex.I * (Real.cos t : ℂ)) • A) = 0 := by
        simp only [B, g, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hA,
          smul_smul]
        ext i j
        simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul]
        linear_combination -(Real.sin t : ℂ) * (1 : Matrix ι ι ℂ) i j * Complex.I_sq
      calc exp (t • B) * B * g t +
            exp (t • B) * ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) +
              (Complex.I * (Real.cos t : ℂ)) • A)
          = exp (t • B) * (B * g t + ((-(Real.sin t : ℂ)) • (1 : Matrix ι ι ℂ) +
              (Complex.I * (Real.cos t : ℂ)) • A)) := by rw [mul_assoc, ← mul_add]
        _ = 0 := by rw [hinner, mul_zero]
    rwa [hzero] at hprod
  have hconst : f θ = f 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
      (fun t ↦ (hderiv t).deriv) θ 0
  have hf0 : f 0 = 1 := by
    simp [f, g, exp_zero]
  have hfθ : exp (-(Complex.I * (θ : ℂ)) • A) * g θ = 1 := by
    have hsmul : θ • B = -(Complex.I * (θ : ℂ)) • A := by
      ext i j
      simp only [B, Algebra.smul_def, Matrix.algebraMap_eq_diagonal, Matrix.mul_apply,
        Matrix.diagonal_apply, Matrix.smul_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.algebraMap_apply,
        Complex.coe_algebraMap, Algebra.algebraMap_self, RingHom.id_apply]
      ring
    rw [← hsmul]
    exact hconst.trans hf0
  have hcomm : Commute ((Complex.I * (θ : ℂ)) • A) (-(Complex.I * (θ : ℂ)) • A) :=
    (Commute.refl A).smul_left _ |>.smul_right _
  have hcancel : exp ((Complex.I * (θ : ℂ)) • A) * exp (-(Complex.I * (θ : ℂ)) • A) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_neg_cancel, zero_smul, exp_zero]
  calc exp ((Complex.I * (θ : ℂ)) • A)
      = exp ((Complex.I * (θ : ℂ)) • A) * 1 := (mul_one _).symm
    _ = exp ((Complex.I * (θ : ℂ)) • A) * (exp (-(Complex.I * (θ : ℂ)) • A) * g θ) := by
          rw [hfθ]
    _ = (exp ((Complex.I * (θ : ℂ)) • A) * exp (-(Complex.I * (θ : ℂ)) • A)) * g θ := by
          rw [mul_assoc]
    _ = g θ := by rw [hcancel, one_mul]

/-- **Factorization of block-Givens exponentials** (`main.tex:469-473`):
`exp(i θ (0 ⊕ H̃)) = exp(i (θ/2) H₊) * exp(i (θ/2) H₋)`. -/
theorem exp_blockGenerator_eq_mul_half (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] (Htilde : Matrix β β ℂ) (θ : ℝ) :
    exp ((Complex.I * (θ : ℂ)) • blockGenerator α Htilde) =
      exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • blockGeneratorPlus α Htilde) *
        exp ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • blockGeneratorMinus α Htilde) := by
  have hcomm : Commute
      ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • blockGeneratorPlus α Htilde)
      ((Complex.I * ((θ / 2 : ℝ) : ℂ)) • blockGeneratorMinus α Htilde) :=
    ((commute_blockGeneratorPlus_blockGeneratorMinus α Htilde).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, blockGenerator_eq_half_sum, smul_smul, smul_add]
  have hcoeff : Complex.I * (θ : ℂ) * ((1 : ℂ) / 2) = Complex.I * ((θ / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hcoeff]

/-- Block-diagonal evaluation `exp(i θ (0 ⊕ H̃)) = 1 ⊕ exp(i θ H̃)` whenever `H̃² = 1`. -/
theorem exp_blockGenerator_eq_fromBlocks (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] {Htilde : Matrix β β ℂ}
    (hsq : Htilde * Htilde = 1) (θ : ℝ) :
    exp ((Complex.I * (θ : ℂ)) • blockGenerator α Htilde) =
      Matrix.fromBlocks 1 0 0 (exp ((Complex.I * (θ : ℂ)) • Htilde)) := by
  rw [exp_blockGenerator_eq_mul_half α Htilde θ,
    exp_I_smul_of_mul_self_eq_one (blockGeneratorPlus_mul_self α hsq),
    exp_I_smul_of_mul_self_eq_one (blockGeneratorMinus_mul_self α hsq),
    exp_I_smul_of_mul_self_eq_one hsq]
  have hcos_sin : ((Real.cos (θ / 2) : ℂ) + Complex.I * (Real.sin (θ / 2) : ℂ)) *
      ((Real.cos (θ / 2) : ℂ) - Complex.I * (Real.sin (θ / 2) : ℂ)) = 1 := by
    have h1 : (Real.cos (θ / 2) : ℂ) ^ 2 + (Real.sin (θ / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
    linear_combination h1 - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  have hcos2 : (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hcast : ((Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = Real.cos θ := by
      rw [h]
      have hs := Real.cos_sq_add_sin_sq (θ / 2)
      congr 1; linarith
    simpa [Complex.ofReal_sub, Complex.ofReal_pow] using hcast
  have hsin2 : 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hcast : ((2 * Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) = Real.sin θ := by
      rw [← h]
    simpa [Complex.ofReal_mul] using hcast
  ext i j
  rcases i with a | b <;> rcases j with c | d
  · simp only [blockGeneratorPlus, blockGeneratorMinus, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply, Matrix.zero_apply,
      smul_eq_mul, mul_zero, add_zero, Sum.inl.injEq, reduceCtorEq, ↓reduceIte,
      Finset.sum_const_zero]
    rw [Finset.sum_eq_single a]
    · by_cases hac : a = c
      · subst hac; simp only [↓reduceIte, mul_one, mul_neg]
        linear_combination hcos_sin
      · simp [hac]
    · intro x _ hxa; simp [Ne.symm hxa]
    · intro h; exact absurd (Finset.mem_univ a) h
  · simp [blockGeneratorPlus, blockGeneratorMinus, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp [blockGeneratorPlus, blockGeneratorMinus, Matrix.mul_apply, Fintype.sum_sum_type]
  · simp only [blockGeneratorPlus, blockGeneratorMinus, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, smul_eq_mul,
      mul_zero, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, Finset.sum_const_zero, zero_add]
    have hsq_bd : ∑ x : β, Htilde b x * Htilde x d = (1 : Matrix β β ℂ) b d := by
      simpa [Matrix.mul_apply] using congrFun (congrFun hsq b) d
    have h1 : ∑ x : β,
        ((Real.cos (θ / 2) : ℂ) * (if b = x then 1 else 0) +
          Complex.I * (Real.sin (θ / 2) : ℂ) * Htilde b x) *
        ((Real.cos (θ / 2) : ℂ) * (if x = d then 1 else 0) +
          Complex.I * (Real.sin (θ / 2) : ℂ) * Htilde x d) =
        ((Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2) * (if b = d then 1 else 0) +
          Complex.I * (2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) * Htilde b d := by
      have hexpand : ∀ x : β,
          ((Real.cos (θ / 2) : ℂ) * (if b = x then 1 else 0) +
            Complex.I * (Real.sin (θ / 2) : ℂ) * Htilde b x) *
          ((Real.cos (θ / 2) : ℂ) * (if x = d then 1 else 0) +
            Complex.I * (Real.sin (θ / 2) : ℂ) * Htilde x d) =
          (Real.cos (θ / 2) : ℂ) ^ 2 * ((if b = x then 1 else 0) * (if x = d then 1 else 0)) +
            (Complex.I * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ)) *
              ((if b = x then 1 else 0) * Htilde x d + Htilde b x * (if x = d then 1 else 0)) +
            (-(Real.sin (θ / 2) : ℂ) ^ 2) * (Htilde b x * Htilde x d) := by
        intro x
        linear_combination (Real.sin (θ / 2) : ℂ) ^ 2 * Htilde b x * Htilde x d * Complex.I_sq
      simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hs1 : ∑ x : β, (if b = x then (1 : ℂ) else 0) * (if x = d then 1 else 0) =
          if b = d then 1 else 0 := by
        rw [Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [Ne.symm hxb]
        · intro h; exact absurd (Finset.mem_univ b) h
      have hs2 : ∑ x : β, ((if b = x then (1 : ℂ) else 0) * Htilde x d +
          Htilde b x * (if x = d then 1 else 0)) = 2 * Htilde b d := by
        rw [Finset.sum_add_distrib, Finset.sum_eq_single b, Finset.sum_eq_single d]
        · simp [two_mul]
        · intro x _ hxd; simp [hxd]
        · intro h; exact absurd (Finset.mem_univ d) h
        · intro x _ hxb; simp [Ne.symm hxb]
        · intro h; exact absurd (Finset.mem_univ b) h
      rw [hs1, hs2, hsq_bd, Matrix.one_apply]
      ring
    rw [h1, hcos2, hsin2]

/-! ### Expectation cost function and parameter-shift rules (`main.tex:481-487`) -/

/-- The quantum expectation-value cost function `C(θ) = ⟨ψ | U†(θ) K U(θ) | ψ⟩`
(`main.tex:485`). -/
noncomputable def expectationCost {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ℝ → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (θ : ℝ) : ℂ :=
  inner ℂ (toEuclideanCLM (n := ι) (𝕜 := ℂ) (U θ) ψ)
    (toEuclideanCLM (n := ι) (𝕜 := ℂ) K (toEuclideanCLM (n := ι) (𝕜 := ℂ) (U θ) ψ))

/-- Explicit bilinear-form expansion `expectationCost U K ψ θ = ⟨ψ, (U† K U) ψ⟩`. -/
theorem expectationCost_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : ℝ → Matrix ι ι ℂ) (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (θ : ℝ) :
    expectationCost U K ψ θ =
      ∑ a : ι, ∑ b : ι,
        (starRingEnd ℂ) (ψ.ofLp a) * (((U θ)ᴴ * K * U θ) a b * ψ.ofLp b) := by
  have hadj : expectationCost U K ψ θ =
      inner ℂ ψ (toEuclideanCLM (n := ι) (𝕜 := ℂ) ((U θ)ᴴ * K * U θ) ψ) := by
    rw [expectationCost]
    have h1 : (toEuclideanCLM (n := ι) (𝕜 := ℂ) (U θ)).adjoint =
        toEuclideanCLM (n := ι) (𝕜 := ℂ) (U θ)ᴴ := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, Matrix.star_eq_conjTranspose]
    rw [← ContinuousLinearMap.adjoint_inner_right, h1, map_mul, map_mul]
    rfl
  rw [hadj, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [RCLike.inner_apply]
  change (((U θ)ᴴ * K * U θ) *ᵥ ψ.ofLp) a * (starRingEnd ℂ) (ψ.ofLp a) = _
  rw [mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Trigonometric expansion of `expectationCost` for `V(θ) = exp(i θ A)` with `A` Hermitian and
self-inverse (`A² = 1`): `C(θ) = c₀ + c₁ cos(2θ) + c₂ sin(2θ)`. -/
private theorem expectationCost_selfInverse_trig {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian) (hsq : A * A = 1)
    (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    ∃ c₀ c₁ c₂ : ℂ, ∀ θ : ℝ,
      expectationCost (fun t ↦ exp ((Complex.I * (t : ℂ)) • A)) K ψ θ =
        c₀ + c₁ * (Real.cos (2 * θ) : ℂ) + c₂ * (Real.sin (2 * θ) : ℂ) := by
  let q (M : Matrix ι ι ℂ) : ℂ :=
    ∑ a : ι, ∑ b : ι, (starRingEnd ℂ) (ψ.ofLp a) * (M a b * ψ.ofLp b)
  have hq_add (M N : Matrix ι ι ℂ) : q (M + N) = q M + q N := by
    simp only [q, Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  have hq_smul (z : ℂ) (M : Matrix ι ι ℂ) : q (z • M) = z * q M := by
    simp only [q, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  refine ⟨((1 : ℂ) / 2) * (q K + q (A * K * A)),
    ((1 : ℂ) / 2) * (q K - q (A * K * A)),
    (Complex.I / 2) * (q (K * A) - q (A * K)), ?_⟩
  intro θ
  rw [expectationCost_eq_sum]
  have hU : exp ((Complex.I * (θ : ℂ)) • A) =
      (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) + (Complex.I * (Real.sin θ : ℂ)) • A :=
    exp_I_smul_of_mul_self_eq_one hsq θ
  have hUdag : (exp ((Complex.I * (θ : ℂ)) • A))ᴴ =
      (Real.cos θ : ℂ) • (1 : Matrix ι ι ℂ) + (-(Complex.I * (Real.sin θ : ℂ))) • A := by
    rw [hU, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hHerm, Complex.star_def, Complex.conj_ofReal,
      map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 2; ring
  have hconj : (exp ((Complex.I * (θ : ℂ)) • A))ᴴ * K * exp ((Complex.I * (θ : ℂ)) • A) =
      ((Real.cos θ : ℂ) ^ 2) • K + ((Real.sin θ : ℂ) ^ 2) • (A * K * A) +
        (Complex.I * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) • (K * A) +
        (-(Complex.I * (Real.sin θ : ℂ) * (Real.cos θ : ℂ))) • (A * K) := by
    rw [hUdag, hU]
    ext a b
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -(Real.sin θ : ℂ) ^ 2 * (A * K * A) a b * Complex.I_sq
  change q ((exp ((Complex.I * (θ : ℂ)) • A))ᴴ * K * exp ((Complex.I * (θ : ℂ)) • A)) = _
  rw [hconj, hq_add, hq_add, hq_add, hq_smul, hq_smul, hq_smul, hq_smul]
  have hcos_sq : (Real.cos θ : ℂ) ^ 2 = (1 + (Real.cos (2 * θ) : ℂ)) / 2 := by
    have h := Real.cos_two_mul θ
    have hcast : ((Real.cos θ ^ 2 : ℝ) : ℂ) = (((1 + Real.cos (2 * θ)) / 2 : ℝ) : ℂ) := by
      congr 1; linarith
    simpa [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add] using hcast
  have hsin_sq : (Real.sin θ : ℂ) ^ 2 = (1 - (Real.cos (2 * θ) : ℂ)) / 2 := by
    have h1 := Real.cos_sq_add_sin_sq θ
    have h2 := Real.cos_two_mul θ
    have hcast : ((Real.sin θ ^ 2 : ℝ) : ℂ) = (((1 - Real.cos (2 * θ)) / 2 : ℝ) : ℂ) := by
      congr 1; linarith
    simpa [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub] using hcast
  have hsin_cos : (Real.sin θ : ℂ) * (Real.cos θ : ℂ) = (Real.sin (2 * θ) : ℂ) / 2 := by
    have h := Real.sin_two_mul θ
    have hcast : ((Real.sin θ * Real.cos θ : ℝ) : ℂ) = ((Real.sin (2 * θ) / 2 : ℝ) : ℂ) := by
      congr 1; linarith
    simpa [Complex.ofReal_mul, Complex.ofReal_div] using hcast
  rw [hcos_sq, hsin_sq, mul_assoc Complex.I, hsin_cos]
  ring

/-- Derivative of any frequency-`ω` trigonometric polynomial `c₀ + c₁ cos(ω θ) + c₂ sin(ω θ)`
satisfies the exact parameter-shift identity. -/
private theorem hasDerivAt_trig_poly (c₀ c₁ c₂ : ℂ) (ω θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + c₁ * (Real.cos (ω * t) : ℂ) + c₂ * (Real.sin (ω * t) : ℂ))
      (-(ω : ℂ) * c₁ * (Real.sin (ω * θ) : ℂ) + (ω : ℂ) * c₂ * (Real.cos (ω * θ) : ℂ)) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ ω * t) ω θ := by
    simpa using (hasDerivAt_id θ).const_mul ω
  have hcos : HasDerivAt (fun t : ℝ ↦ (Real.cos (ω * t) : ℂ))
      ((-(Real.sin (ω * θ) * ω) : ℝ) : ℂ) θ := by
    have h := (Real.hasDerivAt_cos (ω * θ)).comp θ hlin
    simpa using h.ofReal_comp
  have hsin : HasDerivAt (fun t : ℝ ↦ (Real.sin (ω * t) : ℂ))
      ((Real.cos (ω * θ) * ω : ℝ) : ℂ) θ := by
    have h := (Real.hasDerivAt_sin (ω * θ)).comp θ hlin
    simpa using h.ofReal_comp
  have htot := ((hasDerivAt_const θ c₀).add (hcos.const_mul c₁)).add (hsin.const_mul c₂)
  convert htot using 1
  push_cast
  ring

/-- **Sharp parameter-shift rule for `V(θ) = exp(i θ A)`** (repaired form of `main.tex:483` for
the full-angle convention `main.tex:462, 473`): when `A` is Hermitian and self-inverse (`A² = 1`)
and `sin(2s) ≠ 0`, `C'(θ) = (C(θ + s) - C(θ - s)) / sin(2s)`. -/
theorem parameterShift_selfInverse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian) (hsq : A * A = 1)
    (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (θ s : ℝ) (hs : Real.sin (2 * s) ≠ 0) :
    deriv (expectationCost (fun t ↦ exp ((Complex.I * (t : ℂ)) • A)) K ψ) θ =
      (expectationCost (fun t ↦ exp ((Complex.I * (t : ℂ)) • A)) K ψ (θ + s) -
        expectationCost (fun t ↦ exp ((Complex.I * (t : ℂ)) • A)) K ψ (θ - s)) /
        (Real.sin (2 * s) : ℂ) := by
  obtain ⟨c₀, c₁, c₂, htrig⟩ := expectationCost_selfInverse_trig hHerm hsq K ψ
  have hfun : expectationCost (fun t ↦ exp ((Complex.I * (t : ℂ)) • A)) K ψ =
      fun t ↦ c₀ + c₁ * (Real.cos (2 * t) : ℂ) + c₂ * (Real.sin (2 * t) : ℂ) :=
    funext htrig
  rw [hfun, (hasDerivAt_trig_poly c₀ c₁ c₂ 2 θ).deriv]
  have hs' : (Real.sin (2 * s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
  have hcdiff : (Real.cos (2 * (θ + s)) : ℂ) - (Real.cos (2 * (θ - s)) : ℂ) =
      -2 * (Real.sin (2 * θ) : ℂ) * (Real.sin (2 * s) : ℂ) := by
    have h1 : 2 * (θ + s) = 2 * θ + 2 * s := by ring
    have h2 : 2 * (θ - s) = 2 * θ - 2 * s := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    push_cast; ring
  have hsdiff : (Real.sin (2 * (θ + s)) : ℂ) - (Real.sin (2 * (θ - s)) : ℂ) =
      2 * (Real.cos (2 * θ) : ℂ) * (Real.sin (2 * s) : ℂ) := by
    have h1 : 2 * (θ + s) = 2 * θ + 2 * s := by ring
    have h2 : 2 * (θ - s) = 2 * θ - 2 * s := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    push_cast; ring
  rw [eq_div_iff hs']
  calc (-(2 : ℂ) * c₁ * (Real.sin (2 * θ) : ℂ) + (2 : ℂ) * c₂ * (Real.cos (2 * θ) : ℂ)) *
        (Real.sin (2 * s) : ℂ)
      = c₁ * (-2 * (Real.sin (2 * θ) : ℂ) * (Real.sin (2 * s) : ℂ)) +
          c₂ * (2 * (Real.cos (2 * θ) : ℂ) * (Real.sin (2 * s) : ℂ)) := by ring
    _ = c₁ * ((Real.cos (2 * (θ + s)) : ℂ) - (Real.cos (2 * (θ - s)) : ℂ)) +
          c₂ * ((Real.sin (2 * (θ + s)) : ℂ) - (Real.sin (2 * (θ - s)) : ℂ)) := by
            rw [hcdiff, hsdiff]
    _ = _ := by ring

/-- **Parameter-shift rule for half-angle unitaries `V(θ) = exp(i (θ/2) A)`** (Mari et al. 2021,
matching the `2 sin(s)` formula of `main.tex:483` and the halved factors `U_±(θ/2)` of
`main.tex:488`): when `A` is Hermitian, `A² = 1`, and `sin(s) ≠ 0`,
`C'(θ) = (C(θ + s) - C(θ - s)) / (2 sin(s))`. -/
theorem parameterShift_halfAngle {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hHerm : A.IsHermitian) (hsq : A * A = 1)
    (K : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (θ s : ℝ) (hs : Real.sin s ≠ 0) :
    deriv (expectationCost (fun t ↦ exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • A)) K ψ) θ =
      (expectationCost (fun t ↦ exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • A)) K ψ (θ + s) -
        expectationCost (fun t ↦ exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • A)) K ψ (θ - s)) /
        (2 * (Real.sin s : ℂ)) := by
  obtain ⟨c₀, c₁, c₂, htrig⟩ := expectationCost_selfInverse_trig hHerm hsq K ψ
  have hfun : expectationCost (fun t ↦ exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • A)) K ψ =
      fun t ↦ c₀ + c₁ * (Real.cos (1 * t) : ℂ) + c₂ * (Real.sin (1 * t) : ℂ) := by
    funext t
    have ht := htrig (t / 2)
    have h2t : 2 * (t / 2) = 1 * t := by ring
    rw [h2t] at ht
    exact ht
  rw [hfun, (hasDerivAt_trig_poly c₀ c₁ c₂ 1 θ).deriv]
  have hs' : 2 * (Real.sin s : ℂ) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hs)
  have hcdiff : (Real.cos (1 * (θ + s)) : ℂ) - (Real.cos (1 * (θ - s)) : ℂ) =
      -2 * (Real.sin θ : ℂ) * (Real.sin s : ℂ) := by
    rw [one_mul, one_mul, Real.cos_add, Real.cos_sub]; push_cast; ring
  have hsdiff : (Real.sin (1 * (θ + s)) : ℂ) - (Real.sin (1 * (θ - s)) : ℂ) =
      2 * (Real.cos θ : ℂ) * (Real.sin s : ℂ) := by
    rw [one_mul, one_mul, Real.sin_add, Real.sin_sub]; push_cast; ring
  rw [eq_div_iff hs']
  have hcast1 : ((1 : ℝ) : ℂ) = 1 := Complex.ofReal_one
  rw [hcast1, one_mul, one_mul]
  calc (-(1 : ℂ) * c₁ * (Real.sin θ : ℂ) + c₂ * (Real.cos θ : ℂ)) * (2 * (Real.sin s : ℂ))
      = c₁ * (-2 * (Real.sin θ : ℂ) * (Real.sin s : ℂ)) +
          c₂ * (2 * (Real.cos θ : ℂ) * (Real.sin s : ℂ)) := by ring
    _ = c₁ * ((Real.cos (1 * (θ + s)) : ℂ) - (Real.cos (1 * (θ - s)) : ℂ)) +
          c₂ * ((Real.sin (1 * (θ + s)) : ℂ) - (Real.sin (1 * (θ - s)) : ℂ)) := by
            rw [hcdiff, hsdiff]
    _ = _ := by ring

/-- **Formalization Note counterexample (`main.tex:462, 473, 481-485`)**: for `U(θ) = exp(i θ X)`
with self-inverse Hermitian generator `X` (`X² = 1`), `K = Z`, `|ψ⟩ = |0⟩`, `θ = π/4`, `s = π/2`,
the derivative `C'(π/4) = -2`, whereas the literal `2 sin(s)` formula yields `0 ≠ -2`. -/
theorem parameterShift_literal_counterexample :
    let U : ℝ → Matrix Bool Bool ℂ := fun t ↦ exp ((Complex.I * (t : ℂ)) • pauliX)
    let C : ℝ → ℂ := expectationCost U pauliZ (ket false)
    deriv C (Real.pi / 4) ≠
      (C (Real.pi / 4 + Real.pi / 2) - C (Real.pi / 4 - Real.pi / 2)) /
        (2 * (Real.sin (Real.pi / 2) : ℂ)) := by
  intro U C
  have hC : ∀ t : ℝ, C t = (Real.cos (2 * t) : ℂ) := by
    intro t
    have hU : U t = (Real.cos t : ℂ) • (1 : Matrix Bool Bool ℂ) +
        (Complex.I * (Real.sin t : ℂ)) • pauliX :=
      exp_I_smul_of_mul_self_eq_one pauliX_mul_self t
    rw [show C t = expectationCost U pauliZ (ket false) t from rfl, expectationCost_eq_sum]
    simp only [Fintype.sum_bool, ket_apply, Bool.true_eq_false, ↓reduceIte, map_zero, map_one,
      zero_mul, mul_zero, one_mul, mul_one, zero_add]
    rw [hU]
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply, pauliX_apply, pauliZ_apply, smul_eq_mul,
      Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, ↓reduceIte,
      mul_one, mul_zero, add_zero, zero_add, Complex.star_def, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    have hcos2 : (Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2 = Real.cos (2 * t) := by
      have h := Real.cos_two_mul t
      have h1 := Real.cos_sq_add_sin_sq t
      have hcast : ((Real.cos t ^ 2 - Real.sin t ^ 2 : ℝ) : ℂ) = Real.cos (2 * t) := by
        congr 1; linarith
      simpa [Complex.ofReal_sub, Complex.ofReal_pow] using hcast
    linear_combination hcos2 + (Real.sin t : ℂ) ^ 2 * Complex.I_sq
  have hCfun : C = fun t : ℝ ↦ (0 : ℂ) + (1 : ℂ) * (Real.cos (2 * t) : ℂ) +
      (0 : ℂ) * (Real.sin (2 * t) : ℂ) := by
    funext t; simp [hC t]
  have hd : deriv C (Real.pi / 4) = -2 := by
    rw [hCfun, (hasDerivAt_trig_poly 0 1 0 2 (Real.pi / 4)).deriv]
    have hpi : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    simp [hpi]
  have hrhs : (C (Real.pi / 4 + Real.pi / 2) - C (Real.pi / 4 - Real.pi / 2)) /
      (2 * (Real.sin (Real.pi / 2) : ℂ)) = 0 := by
    rw [hC, hC]
    have h1 : 2 * (Real.pi / 4 + Real.pi / 2) = 3 * Real.pi / 2 := by ring
    have h2 : 2 * (Real.pi / 4 - Real.pi / 2) = -(Real.pi / 2) := by ring
    rw [h1, h2, Real.cos_neg, Real.cos_pi_div_two]
    have h3 : Real.cos (3 * Real.pi / 2) = 0 := by
      rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
        Real.cos_pi_div_two, neg_zero]
    rw [h3]
    simp
  rw [hd, hrhs]
  norm_num

/-- **Four-term analytical gradient rule for block-Givens unitaries** (`main.tex:487-488`):
for `U(θ) = exp(i θ (0 ⊕ H̃)) = U₊(θ/2) U₋(θ/2)` with `H̃` Hermitian and `H̃² = 1`, defining
`C₂(θ₊, θ₋) = ⟨ψ | U₋†(θ₋/2) U₊†(θ₊/2) K U₊(θ₊/2) U₋(θ₋/2) | ψ⟩`, we have
`d/dθ C₂(θ, θ) = ((C₂(θ + s, θ) - C₂(θ - s, θ)) + (C₂(θ, θ + s) - C₂(θ, θ - s))) / (2 sin(s))`. -/
theorem parameterShift_blockGivens (α : Type*) [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] {Htilde : Matrix β β ℂ}
    (hHerm : Htilde.IsHermitian) (hsq : Htilde * Htilde = 1)
    (K : Matrix (α ⊕ β) (α ⊕ β) ℂ) (ψ : EuclideanSpace ℂ (α ⊕ β))
    (θ s : ℝ) (hs : Real.sin s ≠ 0) :
    let U : ℝ → Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      fun t ↦ exp ((Complex.I * (t : ℂ)) • blockGenerator α Htilde)
    let Uplus : ℝ → Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      fun t ↦ exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • blockGeneratorPlus α Htilde)
    let Uminus : ℝ → Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      fun t ↦ exp ((Complex.I * ((t / 2 : ℝ) : ℂ)) • blockGeneratorMinus α Htilde)
    let C₂ : ℝ → ℝ → ℂ := fun t₁ t₂ ↦ expectationCost (fun _ ↦ Uplus t₁ * Uminus t₂) K ψ 0
    deriv (expectationCost U K ψ) θ =
      ((C₂ (θ + s) θ - C₂ (θ - s) θ) + (C₂ θ (θ + s) - C₂ θ (θ - s))) /
        (2 * (Real.sin s : ℂ)) := by
  intro U Uplus Uminus C₂
  have hU_eq : ∀ t : ℝ, U t = Uplus t * Uminus t := fun t ↦
    exp_blockGenerator_eq_mul_half α Htilde t
  have h1 : ∀ t₂ : ℝ, HasDerivAt (fun t₁ ↦ C₂ t₁ t₂)
      ((C₂ (θ + s) t₂ - C₂ (θ - s) t₂) / (2 * (Real.sin s : ℂ))) θ := by
    intro t₂
    let ψ₂ : EuclideanSpace ℂ (α ⊕ β) :=
      toEuclideanCLM (n := α ⊕ β) (𝕜 := ℂ) (Uminus t₂) ψ
    have hfun : ∀ t₁ : ℝ, C₂ t₁ t₂ = expectationCost Uplus K ψ₂ t₁ := by
      intro t₁
      simp only [C₂, expectationCost, ψ₂, map_mul]
      rfl
    have hfun' : (fun t₁ ↦ C₂ t₁ t₂) = expectationCost Uplus K ψ₂ := funext hfun
    rw [hfun', hfun (θ + s), hfun (θ - s)]
    have hps := parameterShift_halfAngle (blockGeneratorPlus_isHermitian α hHerm)
      (blockGeneratorPlus_mul_self α hsq) K ψ₂ θ s hs
    obtain ⟨c₀, c₁, c₂, htrig⟩ := expectationCost_selfInverse_trig
      (blockGeneratorPlus_isHermitian α hHerm) (blockGeneratorPlus_mul_self α hsq) K ψ₂
    have hdiff : DifferentiableAt ℝ (expectationCost Uplus K ψ₂) θ := by
      have hf : expectationCost Uplus K ψ₂ =
          fun t ↦ c₀ + c₁ * (Real.cos (1 * t) : ℂ) + c₂ * (Real.sin (1 * t) : ℂ) := by
        funext t
        have ht := htrig (t / 2)
        have h2t : 2 * (t / 2) = 1 * t := by ring
        rw [h2t] at ht
        exact ht
      rw [hf]
      exact (hasDerivAt_trig_poly c₀ c₁ c₂ 1 θ).differentiableAt
    rw [← hps]
    exact hdiff.hasDerivAt
  have h2 : ∀ t₁ : ℝ, HasDerivAt (fun t₂ ↦ C₂ t₁ t₂)
      ((C₂ t₁ (θ + s) - C₂ t₁ (θ - s)) / (2 * (Real.sin s : ℂ))) θ := by
    intro t₁
    let K₁ : Matrix (α ⊕ β) (α ⊕ β) ℂ := (Uplus t₁)ᴴ * K * Uplus t₁
    have hfun : ∀ t₂ : ℝ, C₂ t₁ t₂ = expectationCost Uminus K₁ ψ t₂ := by
      intro t₂
      simp only [C₂, expectationCost_eq_sum, K₁, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hfun' : (fun t₂ ↦ C₂ t₁ t₂) = expectationCost Uminus K₁ ψ := funext hfun
    rw [hfun', hfun (θ + s), hfun (θ - s)]
    have hps := parameterShift_halfAngle (blockGeneratorMinus_isHermitian α hHerm)
      (blockGeneratorMinus_mul_self α hsq) K₁ ψ θ s hs
    obtain ⟨c₀, c₁, c₂, htrig⟩ := expectationCost_selfInverse_trig
      (blockGeneratorMinus_isHermitian α hHerm) (blockGeneratorMinus_mul_self α hsq) K₁ ψ
    have hdiff : DifferentiableAt ℝ (expectationCost Uminus K₁ ψ) θ := by
      have hf : expectationCost Uminus K₁ ψ =
          fun t ↦ c₀ + c₁ * (Real.cos (1 * t) : ℂ) + c₂ * (Real.sin (1 * t) : ℂ) := by
        funext t
        have ht := htrig (t / 2)
        have h2t : 2 * (t / 2) = 1 * t := by ring
        rw [h2t] at ht
        exact ht
      rw [hf]
      exact (hasDerivAt_trig_poly c₀ c₁ c₂ 1 θ).differentiableAt
    rw [← hps]
    exact hdiff.hasDerivAt
  have hdiag : expectationCost U K ψ = fun t ↦ C₂ t t := by
    funext t
    simp only [C₂, expectationCost, hU_eq]
  have htrig_joint : HasDerivAt (fun t ↦ C₂ t t)
      ((C₂ (θ + s) θ - C₂ (θ - s) θ) / (2 * (Real.sin s : ℂ)) +
        (C₂ θ (θ + s) - C₂ θ (θ - s)) / (2 * (Real.sin s : ℂ))) θ := by
    let Hplus := blockGeneratorPlus α Htilde
    let Hminus := blockGeneratorMinus α Htilde
    have hUp (t : ℝ) : Uplus t = (Real.cos (t / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
        (Complex.I * (Real.sin (t / 2) : ℂ)) • Hplus :=
      exp_I_smul_of_mul_self_eq_one (blockGeneratorPlus_mul_self α hsq) (t / 2)
    have hUm (t : ℝ) : Uminus t = (Real.cos (t / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
        (Complex.I * (Real.sin (t / 2) : ℂ)) • Hminus :=
      exp_I_smul_of_mul_self_eq_one (blockGeneratorMinus_mul_self α hsq) (t / 2)
    have hUp_dag (t : ℝ) : (Uplus t)ᴴ = (Real.cos (t / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
        (-(Complex.I * (Real.sin (t / 2) : ℂ))) • Hplus := by
      rw [hUp, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, blockGeneratorPlus_isHermitian α hHerm,
        Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
    have hUm_dag (t : ℝ) : (Uminus t)ᴴ = (Real.cos (t / 2) : ℂ) • (1 : Matrix _ _ ℂ) +
        (-(Complex.I * (Real.sin (t / 2) : ℂ))) • Hminus := by
      rw [hUm, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, blockGeneratorMinus_isHermitian α hHerm,
        Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, Complex.conj_ofReal]
      congr 2; ring
    have hF_deriv (M : ℝ → Matrix (α ⊕ β) (α ⊕ β) ℂ) (M' : Matrix (α ⊕ β) (α ⊕ β) ℂ)
        (hM : ∀ a b, HasDerivAt (fun t ↦ M t a b) (M' a b) θ) :
        HasDerivAt
          (fun t ↦ ∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) * (M t a b * ψ.ofLp b))
          (∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) * (M' a b * ψ.ofLp b)) θ := by
      refine HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦ ?_
      exact ((hM a b).mul_const (ψ.ofLp b)).const_mul ((starRingEnd ℂ) (ψ.ofLp a))
    have hcos_d : HasDerivAt (fun t : ℝ ↦ (Real.cos (t / 2) : ℂ))
        ((-(Real.sin (θ / 2) * (1 / 2)) : ℝ) : ℂ) θ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).div_const 2
      simpa using ((Real.hasDerivAt_cos (θ / 2)).comp θ hlin).ofReal_comp
    have hsin_d : HasDerivAt (fun t : ℝ ↦ (Real.sin (t / 2) : ℂ))
        ((Real.cos (θ / 2) * (1 / 2) : ℝ) : ℂ) θ := by
      have hlin : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) θ := by
        simpa using (hasDerivAt_id θ).div_const 2
      simpa using ((Real.hasDerivAt_sin (θ / 2)).comp θ hlin).ofReal_comp
    let dUp : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      (-(Real.sin (θ / 2) / 2 : ℂ)) • (1 : Matrix _ _ ℂ) +
        (Complex.I * (Real.cos (θ / 2) / 2 : ℂ)) • Hplus
    let dUm : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      (-(Real.sin (θ / 2) / 2 : ℂ)) • (1 : Matrix _ _ ℂ) +
        (Complex.I * (Real.cos (θ / 2) / 2 : ℂ)) • Hminus
    let dUp_dag : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      (-(Real.sin (θ / 2) / 2 : ℂ)) • (1 : Matrix _ _ ℂ) +
        (-(Complex.I * (Real.cos (θ / 2) / 2 : ℂ))) • Hplus
    let dUm_dag : Matrix (α ⊕ β) (α ⊕ β) ℂ :=
      (-(Real.sin (θ / 2) / 2 : ℂ)) • (1 : Matrix _ _ ℂ) +
        (-(Complex.I * (Real.cos (θ / 2) / 2 : ℂ))) • Hminus
    have hdUp (a b : α ⊕ β) : HasDerivAt (fun t ↦ Uplus t a b) (dUp a b) θ := by
      simp only [hUp, dUp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have ha := hcos_d.mul_const ((1 : Matrix _ _ ℂ) a b)
      have hb := (hsin_d.const_mul Complex.I).mul_const (Hplus a b)
      convert ha.add hb using 1; push_cast; ring
    have hdUm (a b : α ⊕ β) : HasDerivAt (fun t ↦ Uminus t a b) (dUm a b) θ := by
      simp only [hUm, dUm, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have ha := hcos_d.mul_const ((1 : Matrix _ _ ℂ) a b)
      have hb := (hsin_d.const_mul Complex.I).mul_const (Hminus a b)
      convert ha.add hb using 1; push_cast; ring
    have hdUp_dag (a b : α ⊕ β) : HasDerivAt (fun t ↦ (Uplus t)ᴴ a b) (dUp_dag a b) θ := by
      simp only [hUp_dag, dUp_dag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have ha := hcos_d.mul_const ((1 : Matrix _ _ ℂ) a b)
      have hb := ((hsin_d.const_mul Complex.I).neg).mul_const (Hplus a b)
      convert ha.add hb using 1; push_cast; ring
    have hdUm_dag (a b : α ⊕ β) : HasDerivAt (fun t ↦ (Uminus t)ᴴ a b) (dUm_dag a b) θ := by
      simp only [hUm_dag, dUm_dag, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      have ha := hcos_d.mul_const ((1 : Matrix _ _ ℂ) a b)
      have hb := ((hsin_d.const_mul Complex.I).neg).mul_const (Hminus a b)
      convert ha.add hb using 1; push_cast; ring
    have hmul_d : ∀ (M₁ M₂ : ℝ → Matrix (α ⊕ β) (α ⊕ β) ℂ)
        (M₁' M₂' : Matrix (α ⊕ β) (α ⊕ β) ℂ),
        (∀ a b, HasDerivAt (fun t ↦ M₁ t a b) (M₁' a b) θ) →
        (∀ a b, HasDerivAt (fun t ↦ M₂ t a b) (M₂' a b) θ) →
        ∀ a b, HasDerivAt (fun t ↦ (M₁ t * M₂ t) a b) ((M₁' * M₂ θ + M₁ θ * M₂') a b) θ := by
      intro M₁ M₂ M₁' M₂' h₁ h₂ a b
      simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun x _ ↦ (h₁ a x).mul (h₂ x b)
    -- Product rule for `M(t₁, t₂) = (Uminus t₂)ᴴ * (Uplus t₁)ᴴ * K * Uplus t₁ * Uminus t₂`
    have hM_t1 : ∀ a b, HasDerivAt
        (fun t₁ ↦ (((Uplus t₁ * Uminus θ)ᴴ * K * (Uplus t₁ * Uminus θ))) a b)
        (((Uminus θ)ᴴ * dUp_dag * K * Uplus θ * Uminus θ +
          (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * dUp * Uminus θ) a b) θ := by
      intro a b
      have hconst_l : ∀ x y, HasDerivAt (fun _ : ℝ ↦ (Uminus θ)ᴴ x y)
          ((0 : Matrix (α ⊕ β) (α ⊕ β) ℂ) x y) θ :=
        fun _ _ ↦ hasDerivAt_const _ _
      have hconst_K : ∀ x y, HasDerivAt (fun _ : ℝ ↦ K x y)
          ((0 : Matrix (α ⊕ β) (α ⊕ β) ℂ) x y) θ :=
        fun _ _ ↦ hasDerivAt_const _ _
      have hconst_r : ∀ x y, HasDerivAt (fun _ : ℝ ↦ Uminus θ x y)
          ((0 : Matrix (α ⊕ β) (α ⊕ β) ℂ) x y) θ :=
        fun _ _ ↦ hasDerivAt_const _ _
      have ha1 := hmul_d _ _ 0 dUp_dag hconst_l hdUp_dag
      have ha2 := hmul_d _ _ _ 0 ha1 hconst_K
      have ha3 := hmul_d _ _ _ dUp ha2 hdUp
      have ha4 := hmul_d _ _ _ 0 ha3 hconst_r
      have heq_f : (fun t₁ ↦ ((Uplus t₁ * Uminus θ)ᴴ * K * (Uplus t₁ * Uminus θ)) a b) =
          fun t₁ ↦ (((Uminus θ)ᴴ * (Uplus t₁)ᴴ * K * Uplus t₁ * Uminus θ) a b) := by
        funext t₁; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [heq_f]
      convert ha4 a b using 1
      simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.add_mul,
        Matrix.mul_assoc]
    have hM_t2 : ∀ a b, HasDerivAt
        (fun t₂ ↦ (((Uplus θ * Uminus t₂)ᴴ * K * (Uplus θ * Uminus t₂))) a b)
        ((dUm_dag * (Uplus θ)ᴴ * K * Uplus θ * Uminus θ +
          (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * Uplus θ * dUm) a b) θ := by
      intro a b
      have hconst_p : ∀ x y, HasDerivAt (fun _ : ℝ ↦ ((Uplus θ)ᴴ * K * Uplus θ) x y)
          ((0 : Matrix (α ⊕ β) (α ⊕ β) ℂ) x y) θ :=
        fun _ _ ↦ hasDerivAt_const _ _
      have ha1 := hmul_d _ _ dUm_dag 0 hdUm_dag hconst_p
      have ha2 := hmul_d _ _ _ dUm ha1 hdUm
      have heq_f : (fun t₂ ↦ ((Uplus θ * Uminus t₂)ᴴ * K * (Uplus θ * Uminus t₂)) a b) =
          fun t₂ ↦ (((Uminus t₂)ᴴ * ((Uplus θ)ᴴ * K * Uplus θ) * Uminus t₂) a b) := by
        funext t₂; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [heq_f]
      convert ha2 a b using 1
      simp only [Matrix.mul_zero, add_zero, Matrix.mul_assoc]
    have hM_diag : ∀ a b, HasDerivAt
        (fun t ↦ (((Uplus t * Uminus t)ᴴ * K * (Uplus t * Uminus t))) a b)
        (((Uminus θ)ᴴ * dUp_dag * K * Uplus θ * Uminus θ +
          (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * dUp * Uminus θ +
          (dUm_dag * (Uplus θ)ᴴ * K * Uplus θ * Uminus θ +
          (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * Uplus θ * dUm)) a b) θ := by
      intro a b
      have hconst_K : ∀ x y, HasDerivAt (fun _ : ℝ ↦ K x y)
          ((0 : Matrix (α ⊕ β) (α ⊕ β) ℂ) x y) θ :=
        fun _ _ ↦ hasDerivAt_const _ _
      have ha1 := hmul_d _ _ dUm_dag dUp_dag hdUm_dag hdUp_dag
      have ha2 := hmul_d _ _ _ 0 ha1 hconst_K
      have ha3 := hmul_d _ _ _ dUp ha2 hdUp
      have ha4 := hmul_d _ _ _ dUm ha3 hdUm
      have heq_f : (fun t ↦ ((Uplus t * Uminus t)ᴴ * K * (Uplus t * Uminus t)) a b) =
          fun t ↦ (((Uminus t)ᴴ * (Uplus t)ᴴ * K * Uplus t * Uminus t) a b) := by
        funext t; simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [heq_f]
      convert ha4 a b using 1
      simp only [Matrix.mul_zero, add_zero, Matrix.add_mul, Matrix.add_apply, Matrix.mul_assoc]
      ring
    have h1' : HasDerivAt (fun t₁ ↦ C₂ t₁ θ)
        (∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) *
          (((Uminus θ)ᴴ * dUp_dag * K * Uplus θ * Uminus θ +
            (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * dUp * Uminus θ) a b * ψ.ofLp b)) θ := by
      have hf : (fun t₁ ↦ C₂ t₁ θ) = fun t₁ ↦
          ∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) *
            (((Uplus t₁ * Uminus θ)ᴴ * K * (Uplus t₁ * Uminus θ)) a b * ψ.ofLp b) :=
        funext fun t₁ ↦ expectationCost_eq_sum _ K ψ 0
      rw [hf]
      exact hF_deriv _ _ hM_t1
    have h2' : HasDerivAt (fun t₂ ↦ C₂ θ t₂)
        (∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) *
          ((dUm_dag * (Uplus θ)ᴴ * K * Uplus θ * Uminus θ +
            (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * Uplus θ * dUm) a b * ψ.ofLp b)) θ := by
      have hf : (fun t₂ ↦ C₂ θ t₂) = fun t₂ ↦
          ∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) *
            (((Uplus θ * Uminus t₂)ᴴ * K * (Uplus θ * Uminus t₂)) a b * ψ.ofLp b) :=
        funext fun t₂ ↦ expectationCost_eq_sum _ K ψ 0
      rw [hf]
      exact hF_deriv _ _ hM_t2
    have hdiag' : HasDerivAt (fun t ↦ C₂ t t)
        (∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) *
          (((Uminus θ)ᴴ * dUp_dag * K * Uplus θ * Uminus θ +
            (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * dUp * Uminus θ +
            (dUm_dag * (Uplus θ)ᴴ * K * Uplus θ * Uminus θ +
            (Uminus θ)ᴴ * (Uplus θ)ᴴ * K * Uplus θ * dUm)) a b * ψ.ofLp b)) θ := by
      have hf : (fun t ↦ C₂ t t) = fun t ↦
          ∑ a, ∑ b, (starRingEnd ℂ) (ψ.ofLp a) *
            (((Uplus t * Uminus t)ᴴ * K * (Uplus t * Uminus t)) a b * ψ.ofLp b) :=
        funext fun t ↦ expectationCost_eq_sum _ K ψ 0
      rw [hf]
      exact hF_deriv _ _ hM_diag
    have heq1 := (h1 θ).unique h1'
    have heq2 := (h2 θ).unique h2'
    convert hdiag' using 1
    rw [heq1, heq2]
    simp only [Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib]
  rw [hdiag, htrig_joint.deriv, add_div]

/-! ### Concrete Givens rotation decomposition `G(θ) = G₊(θ/2) G₋(θ/2)` (`main.tex:488-498`) -/

private def ket00 : Fin 2 → Bool := fun _ ↦ false
private def ket11 : Fin 2 → Bool := fun _ ↦ true

private theorem ket00_ne_ket01 : ket00 ≠ ket01 := by decide
private theorem ket00_ne_ket10 : ket00 ≠ ket10 := by decide
private theorem ket00_ne_ket11 : ket00 ≠ ket11 := by decide
private theorem ket01_ne_ket11 : ket01 ≠ ket11 := by decide
private theorem ket10_ne_ket11 : ket10 ≠ ket11 := by decide

private theorem fin2_bool_cases (z : Fin 2 → Bool) :
    z = ket00 ∨ z = ket01 ∨ z = ket10 ∨ z = ket11 := by
  cases h0 : z 0 <;> cases h1 : z 1
  · left; funext i; fin_cases i <;> simp [ket00, h0, h1]
  · right; left; funext i; fin_cases i <;> simp [ket01_apply, h0, h1]
  · right; right; left; funext i; fin_cases i <;> simp [ket10_apply, h0, h1]
  · right; right; right; funext i; fin_cases i <;> simp [ket11, h0, h1]

private theorem sum_fin2_bool {M : Type*} [AddCommMonoid M] (f : (Fin 2 → Bool) → M) :
    ∑ z : Fin 2 → Bool, f z = f ket00 + f ket01 + f ket10 + f ket11 := by
  let eqv : (Fin 2 → Bool) ≃ Fin 4 :=
    { toFun := fun z ↦
        match z 0, z 1 with
        | false, false => 0
        | false, true => 1
        | true, false => 2
        | true, true => 3
      invFun := fun k ↦
        match k with
        | 0 => ket00
        | 1 => ket01
        | 2 => ket10
        | 3 => ket11
      left_inv := fun z ↦ by
        rcases fin2_bool_cases z with rfl | rfl | rfl | rfl <;> rfl
      right_inv := fun k ↦ by
        fin_cases k <;> rfl }
  rw [Fintype.sum_equiv eqv _ (fun k ↦ f (eqv.symm k)) (fun z ↦ by simp)]
  rw [Fin.sum_univ_four]
  rfl

/-- The `G₊(θ)` unitary matrix from `main.tex:490-496`: `e^{iθ}` on `|00⟩, |11⟩` and the
real Givens rotation `[[cos θ, -sin θ], [sin θ, cos θ]]` on `|01⟩, |10⟩`. -/
noncomputable def givensPlus (θ : ℝ) : Gate 2 :=
  ⟨Matrix.of fun y x ↦
      if y = ket01 then
        if x = ket01 then (Real.cos θ : ℂ)
        else if x = ket10 then -(Real.sin θ : ℂ)
        else 0
      else if y = ket10 then
        if x = ket01 then (Real.sin θ : ℂ)
        else if x = ket10 then (Real.cos θ : ℂ)
        else 0
      else if y = x then Complex.exp (Complex.I * (θ : ℂ)) else 0, by
    have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hexp : Complex.exp (Complex.I * (θ : ℂ)) *
        (starRingEnd ℂ) (Complex.exp (Complex.I * (θ : ℂ))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : Complex.I * (θ : ℂ) + (starRingEnd ℂ) (Complex.I * (θ : ℂ)) = 0 := by
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin2_bool]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
      rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
      simp only [ket00_ne_ket01, ket00_ne_ket10, ket00_ne_ket11, ket01_ne_ket10, ket01_ne_ket11,
        ket10_ne_ket11, ket00_ne_ket01.symm, ket00_ne_ket10.symm, ket00_ne_ket11.symm,
        ket01_ne_ket10.symm, ket01_ne_ket11.symm, ket10_ne_ket11.symm, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, star_zero, Complex.star_def, map_neg,
        Complex.conj_ofReal]
    all_goals first | exact hexp | (linear_combination htrig) | ring⟩

/-- The `G₋(θ)` unitary matrix from `main.tex:490-496`: `e^{-iθ}` on `|00⟩, |11⟩` and the
real Givens rotation `[[cos θ, -sin θ], [sin θ, cos θ]]` on `|01⟩, |10⟩`. -/
noncomputable def givensMinus (θ : ℝ) : Gate 2 :=
  ⟨Matrix.of fun y x ↦
      if y = ket01 then
        if x = ket01 then (Real.cos θ : ℂ)
        else if x = ket10 then -(Real.sin θ : ℂ)
        else 0
      else if y = ket10 then
        if x = ket01 then (Real.sin θ : ℂ)
        else if x = ket10 then (Real.cos θ : ℂ)
        else 0
      else if y = x then Complex.exp (-(Complex.I * (θ : ℂ))) else 0, by
    have htrig : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have hexp : Complex.exp (-(Complex.I * (θ : ℂ))) *
        (starRingEnd ℂ) (Complex.exp (-(Complex.I * (θ : ℂ)))) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]
      have h0 : -(Complex.I * (θ : ℂ)) + (starRingEnd ℂ) (-(Complex.I * (θ : ℂ))) = 0 := by
        simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring
      rw [h0, Complex.exp_zero]
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply, sum_fin2_bool]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
      rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
      simp only [ket00_ne_ket01, ket00_ne_ket10, ket00_ne_ket11, ket01_ne_ket10, ket01_ne_ket11,
        ket10_ne_ket11, ket00_ne_ket01.symm, ket00_ne_ket10.symm, ket00_ne_ket11.symm,
        ket01_ne_ket10.symm, ket01_ne_ket11.symm, ket10_ne_ket11.symm, ↓reduceIte,
        zero_mul, mul_zero, add_zero, zero_add, star_zero, Complex.star_def, map_neg,
        Complex.conj_ofReal]
    all_goals first | exact hexp | (linear_combination htrig) | ring⟩

/-- Matrix entries of `givensPlus θ`. -/
theorem givensPlus_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (givensPlus θ : Matrix _ _ ℂ) y x =
      if y = ket01 then
        if x = ket01 then (Real.cos θ : ℂ)
        else if x = ket10 then -(Real.sin θ : ℂ)
        else 0
      else if y = ket10 then
        if x = ket01 then (Real.sin θ : ℂ)
        else if x = ket10 then (Real.cos θ : ℂ)
        else 0
      else if y = x then Complex.exp (Complex.I * (θ : ℂ)) else 0 := by
  rfl

/-- Matrix entries of `givensMinus θ`. -/
theorem givensMinus_apply (θ : ℝ) (y x : Fin 2 → Bool) :
    (givensMinus θ : Matrix _ _ ℂ) y x =
      if y = ket01 then
        if x = ket01 then (Real.cos θ : ℂ)
        else if x = ket10 then -(Real.sin θ : ℂ)
        else 0
      else if y = ket10 then
        if x = ket01 then (Real.sin θ : ℂ)
        else if x = ket10 then (Real.cos θ : ℂ)
        else 0
      else if y = x then Complex.exp (-(Complex.I * (θ : ℂ))) else 0 := by
  rfl

/-- **Exact factorization of the two-qubit Givens rotation** (`main.tex:488-498`):
`G(θ) = G₊(θ/2) * G₋(θ/2)`. -/
theorem givensGate_eq_givensPlus_mul_givensMinus (θ : ℝ) :
    givensGate θ = givensPlus (θ / 2) * givensMinus (θ / 2) := by
  have hcos2 : (Real.cos (θ / 2) : ℂ) ^ 2 - (Real.sin (θ / 2) : ℂ) ^ 2 = Real.cos θ := by
    have h := Real.cos_two_mul (θ / 2)
    have h1 := Real.cos_sq_add_sin_sq (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hcast : ((Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = Real.cos θ := by
      congr 1; linarith
    simpa [Complex.ofReal_sub, Complex.ofReal_pow] using hcast
  have hsin2 : 2 * (Real.sin (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) = Real.sin θ := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    have hcast : ((2 * Real.sin (θ / 2) * Real.cos (θ / 2) : ℝ) : ℂ) = Real.sin θ := by
      rw [← h]
    simpa [Complex.ofReal_mul] using hcast
  have hexp1 : Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ)) *
      Complex.exp (-(Complex.I * ((θ / 2 : ℝ) : ℂ))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply, sum_fin2_bool]
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp only [givensGate_apply, twoLevelUnitary_apply, givensMat2_apply,
      givensPlus_apply, givensMinus_apply, ket00_ne_ket01, ket00_ne_ket10, ket00_ne_ket11,
      ket00_ne_ket11.symm, ket01_ne_ket10.symm, ket01_ne_ket11.symm, ket10_ne_ket11.symm,
      ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add]
  all_goals first | exact hexp1.symm | (linear_combination -hcos2) | (linear_combination hsin2) |
    (linear_combination -hsin2)

/-- The Hermitian self-inverse generator of `givensPlus θ`: `(+1)` on `{|00⟩, |11⟩}` and `-Y` on
`{|01⟩, |10⟩}`. -/
noncomputable def givensGenPlus : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y = ket01 then if x = ket10 then Complex.I else 0
    else if y = ket10 then if x = ket01 then -Complex.I else 0
    else if y = x then 1 else 0

/-- The Hermitian self-inverse generator of `givensMinus θ`: `(-1)` on `{|00⟩, |11⟩}` and `-Y` on
`{|01⟩, |10⟩}`. -/
noncomputable def givensGenMinus : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  Matrix.of fun y x ↦
    if y = ket01 then if x = ket10 then Complex.I else 0
    else if y = ket10 then if x = ket01 then -Complex.I else 0
    else if y = x then -1 else 0

/-- `givensGenPlus` is Hermitian. -/
theorem givensGenPlus_isHermitian : givensGenPlus.IsHermitian := by
  ext y x
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp [Matrix.conjTranspose_apply, givensGenPlus, ket00_ne_ket01, ket00_ne_ket10,
      ket00_ne_ket11, ket01_ne_ket10, ket01_ne_ket11.symm, ket10_ne_ket11.symm,
      ket01_ne_ket10.symm, ket00_ne_ket11.symm]

/-- `givensGenMinus` is Hermitian. -/
theorem givensGenMinus_isHermitian : givensGenMinus.IsHermitian := by
  ext y x
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp [Matrix.conjTranspose_apply, givensGenMinus, ket00_ne_ket01, ket00_ne_ket10,
      ket00_ne_ket11, ket01_ne_ket10, ket01_ne_ket11.symm, ket10_ne_ket11.symm,
      ket01_ne_ket10.symm, ket00_ne_ket11.symm]

/-- `givensGenPlus` is self-inverse (`givensGenPlus² = 1`). -/
theorem givensGenPlus_mul_self : givensGenPlus * givensGenPlus = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin2_bool]
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp [givensGenPlus, ket00_ne_ket01, ket00_ne_ket10, ket00_ne_ket11, ket01_ne_ket10,
      ket01_ne_ket11, ket10_ne_ket11, ket00_ne_ket01.symm, ket00_ne_ket10.symm,
      ket00_ne_ket11.symm, ket01_ne_ket10.symm, ket01_ne_ket11.symm, ket10_ne_ket11.symm]

/-- `givensGenMinus` is self-inverse (`givensGenMinus² = 1`). -/
theorem givensGenMinus_mul_self : givensGenMinus * givensGenMinus = 1 := by
  ext y x
  rw [Matrix.mul_apply, Matrix.one_apply, sum_fin2_bool]
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp [givensGenMinus, ket00_ne_ket01, ket00_ne_ket10, ket00_ne_ket11, ket01_ne_ket10,
      ket01_ne_ket11, ket10_ne_ket11, ket00_ne_ket01.symm, ket00_ne_ket10.symm,
      ket00_ne_ket11.symm, ket01_ne_ket10.symm, ket01_ne_ket11.symm, ket10_ne_ket11.symm]

/-- `givensPlus θ = exp(i θ givensGenPlus)`. -/
theorem givensPlus_eq_exp (θ : ℝ) :
    (givensPlus θ : Matrix _ _ ℂ) = exp ((Complex.I * (θ : ℂ)) • givensGenPlus) := by
  rw [exp_I_smul_of_mul_self_eq_one givensGenPlus_mul_self]
  ext y x
  have heul : Complex.exp (Complex.I * (θ : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp only [givensPlus_apply, givensGenPlus, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, ket00_ne_ket01, ket00_ne_ket10,
      ket00_ne_ket11, ket01_ne_ket10, ket01_ne_ket11, ket10_ne_ket11, ket00_ne_ket01.symm,
      ket00_ne_ket10.symm, ket00_ne_ket11.symm, ket01_ne_ket10.symm, ket01_ne_ket11.symm,
      ket10_ne_ket11.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, mul_neg]
  all_goals first | exact heul | (linear_combination (Real.sin θ : ℂ) * Complex.I_sq) |
    (linear_combination -(Real.sin θ : ℂ) * Complex.I_sq)

/-- `givensMinus θ = exp(i θ givensGenMinus)`. -/
theorem givensMinus_eq_exp (θ : ℝ) :
    (givensMinus θ : Matrix _ _ ℂ) = exp ((Complex.I * (θ : ℂ)) • givensGenMinus) := by
  rw [exp_I_smul_of_mul_self_eq_one givensGenMinus_mul_self]
  ext y x
  have heul : Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) + -(Complex.I * (Real.sin θ : ℂ)) := by
    have h := Complex.exp_mul_I (-(θ : ℂ))
    rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
    have h1 : -(Complex.I * (θ : ℂ)) = -(θ : ℂ) * Complex.I := by ring
    rw [h1, h]; ring
  rcases fin2_bool_cases y with rfl | rfl | rfl | rfl <;>
    rcases fin2_bool_cases x with rfl | rfl | rfl | rfl <;>
    simp only [givensMinus_apply, givensGenMinus, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.of_apply, smul_eq_mul, ket00_ne_ket01, ket00_ne_ket10,
      ket00_ne_ket11, ket01_ne_ket10, ket01_ne_ket11, ket10_ne_ket11, ket00_ne_ket01.symm,
      ket00_ne_ket10.symm, ket00_ne_ket11.symm, ket01_ne_ket10.symm, ket01_ne_ket11.symm,
      ket10_ne_ket11.symm, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, mul_neg]
  all_goals first | exact heul | (linear_combination (Real.sin θ : ℂ) * Complex.I_sq) |
    (linear_combination -(Real.sin θ : ℂ) * Complex.I_sq)

/-- **Parameter-shift rule for the two-qubit Givens rotation `G(θ)`** (`main.tex:487-498`):
using `G(θ) = G₊(θ/2) G₋(θ/2)`, the derivative of `C(θ) = ⟨ψ | G(θ)† K G(θ) | ψ⟩` equals the
four-term parameter-shift expression over `G₊(θ₊/2) G₋(θ₋/2)` with denominator `2 sin(s)`. -/
theorem parameterShift_givensGate (K : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
    (ψ : Qubits 2) (θ s : ℝ) (hs : Real.sin s ≠ 0) :
    let C₂ : ℝ → ℝ → ℂ := fun t₁ t₂ ↦
      expectationCost (fun _ ↦ ((givensPlus (t₁ / 2) * givensMinus (t₂ / 2) : Gate 2) :
        Matrix _ _ ℂ)) K ψ 0
    deriv (expectationCost (fun t ↦ (givensGate t : Matrix _ _ ℂ)) K ψ) θ =
      ((C₂ (θ + s) θ - C₂ (θ - s) θ) + (C₂ θ (θ + s) - C₂ θ (θ - s))) /
        (2 * (Real.sin s : ℂ)) := by
  intro C₂
  -- Conjugate `givensGate` to `blockGenerator Bool (-pauliY)` via the canonical partition
  -- `Bool ⊕ Bool ≃ (Fin 2 → Bool)` sending `inl` to `{|00⟩, |11⟩}` and `inr` to `{|01⟩, |10⟩}`.
  let e : Bool ⊕ Bool ≃ (Fin 2 → Bool) :=
    { toFun := Sum.elim (fun b ↦ if b then ket11 else ket00) (fun b ↦ if b then ket10 else ket01)
      invFun := fun z ↦
        if z 0 = z 1 then Sum.inl (z 0) else Sum.inr (z 0)
      left_inv := fun w ↦ by
        rcases w with b | b <;> cases b <;> decide
      right_inv := fun z ↦ by
        rcases fin2_bool_cases z with rfl | rfl | rfl | rfl <;> decide }
  let K' : Matrix (Bool ⊕ Bool) (Bool ⊕ Bool) ℂ := K.submatrix e e
  let ψ' : EuclideanSpace ℂ (Bool ⊕ Bool) := WithLp.toLp 2 (ψ.ofLp ∘ e)
  have hHtilde_herm : (-pauliY).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, pauliY_isHermitian]
  have hHtilde_sq : (-pauliY) * (-pauliY) = 1 := by
    simp [pauliY_mul_self]
  have hsub_plus (t : ℝ) : (givensPlus t : Matrix _ _ ℂ).submatrix e e =
      exp ((Complex.I * (t : ℂ)) • blockGeneratorPlus Bool (-pauliY)) := by
    rw [exp_I_smul_of_mul_self_eq_one (blockGeneratorPlus_mul_self Bool hHtilde_sq)]
    ext a b
    have heul : Complex.exp (Complex.I * (t : ℂ)) =
        (Real.cos t : ℂ) + Complex.I * (Real.sin t : ℂ) := by
      rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    rcases a with a | a <;> rcases b with b | b <;> cases a <;> cases b <;>
      simp only [Matrix.submatrix_apply, givensPlus_apply, blockGeneratorPlus, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.zero_apply,
        pauliY_apply, smul_eq_mul, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, ket00_ne_ket01,
        ket00_ne_ket10, ket00_ne_ket11, ket01_ne_ket10.symm, ket01_ne_ket11.symm,
        ket10_ne_ket11.symm, ket00_ne_ket11.symm, Bool.false_eq_true, Bool.true_eq_false,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_one, mul_zero, add_zero,
        zero_add, mul_neg, neg_neg, neg_zero]
    all_goals first | exact heul | (linear_combination (Real.sin t : ℂ) * Complex.I_sq) |
      (linear_combination -(Real.sin t : ℂ) * Complex.I_sq)
  have hsub_minus (t : ℝ) : (givensMinus t : Matrix _ _ ℂ).submatrix e e =
      exp ((Complex.I * (t : ℂ)) • blockGeneratorMinus Bool (-pauliY)) := by
    rw [exp_I_smul_of_mul_self_eq_one (blockGeneratorMinus_mul_self Bool hHtilde_sq)]
    ext a b
    have heul : Complex.exp (-(Complex.I * (t : ℂ))) =
        (Real.cos t : ℂ) + -(Complex.I * (Real.sin t : ℂ)) := by
      have h := Complex.exp_mul_I (-(t : ℂ))
      rw [Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin] at h
      have h1 : -(Complex.I * (t : ℂ)) = -(t : ℂ) * Complex.I := by ring
      rw [h1, h]; ring
    rcases a with a | a <;> rcases b with b | b <;> cases a <;> cases b <;>
      simp only [Matrix.submatrix_apply, givensMinus_apply, blockGeneratorMinus, Matrix.add_apply,
        Matrix.smul_apply, Matrix.one_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.zero_apply,
        pauliY_apply, smul_eq_mul, e, Equiv.coe_fn_mk, Sum.elim_inl, Sum.elim_inr, ket00_ne_ket01,
        ket00_ne_ket10, ket00_ne_ket11, ket01_ne_ket10.symm, ket01_ne_ket11.symm,
        ket10_ne_ket11.symm, ket00_ne_ket11.symm, Bool.false_eq_true, Bool.true_eq_false,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, mul_one, mul_zero, add_zero,
        zero_add, mul_neg, neg_neg, neg_zero]
    all_goals first | exact heul | (linear_combination (Real.sin t : ℂ) * Complex.I_sq) |
      (linear_combination -(Real.sin t : ℂ) * Complex.I_sq)
  have hcost_eq (M : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
      expectationCost (fun _ ↦ M) K ψ 0 =
        expectationCost (fun _ ↦ M.submatrix e e) K' ψ' 0 := by
    rw [expectationCost_eq_sum, expectationCost_eq_sum]
    have hconj : (M.submatrix e e)ᴴ * K' * M.submatrix e e = (Mᴴ * K * M).submatrix e e := by
      rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    rw [hconj]
    symm
    refine Fintype.sum_equiv e _ _ fun a ↦ Fintype.sum_equiv e _ _ fun b ↦ ?_
    simp [ψ']
  have hC₂_eq (t₁ t₂ : ℝ) : C₂ t₁ t₂ =
      expectationCost (fun _ ↦
        exp ((Complex.I * ((t₁ / 2 : ℝ) : ℂ)) • blockGeneratorPlus Bool (-pauliY)) *
          exp ((Complex.I * ((t₂ / 2 : ℝ) : ℂ)) • blockGeneratorMinus Bool (-pauliY))) K' ψ' 0 := by
    simp only [C₂, Submonoid.coe_mul]
    rw [hcost_eq, ← Matrix.submatrix_mul_equiv (givensPlus (t₁ / 2)).1 (givensMinus (t₂ / 2)).1
      e e e, hsub_plus, hsub_minus]
  have hG_eq : expectationCost (fun t ↦ (givensGate t : Matrix _ _ ℂ)) K ψ =
      expectationCost
        (fun t ↦ exp ((Complex.I * (t : ℂ)) • blockGenerator Bool (-pauliY))) K' ψ' := by
    funext t
    have hg : (givensGate t : Matrix _ _ ℂ) =
        (givensPlus (t / 2)).1 * (givensMinus (t / 2)).1 := by
      simpa [Submonoid.coe_mul] using
        congrArg Subtype.val (givensGate_eq_givensPlus_mul_givensMinus t)
    have h1 : expectationCost (fun t ↦ (givensGate t : Matrix _ _ ℂ)) K ψ t = C₂ t t := by
      simp [C₂, expectationCost, hg]
    rw [h1, hC₂_eq, ← exp_blockGenerator_eq_mul_half Bool (-pauliY) t]
    rfl
  rw [hG_eq]
  simpa [hC₂_eq] using parameterShift_blockGivens Bool hHtilde_herm hHtilde_sq K' ψ' θ s hs

end Papers.arxiv_2106_13839
