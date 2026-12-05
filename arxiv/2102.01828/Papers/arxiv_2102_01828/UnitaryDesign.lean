module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chen Zhao, Xiao-Shan Gao, "Analyzing the
   barren plateau phenomenon in training quantum neural networks with the ZX-calculus",
   arXiv:2102.01828, https://arxiv.org/abs/2102.01828, DOI:
   https://doi.org/10.22331/q-2021-06-04-466. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01828.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary `t`-Designs and Barren Plateaus (Theorem 1, McClean et al. 2018)

Formalization of Section 2.2 (Theorem 1, `main.tex:118-120`) of Chen Zhao and Xiao-Shan Gao,
*Analyzing the barren plateau phenomenon in training quantum neural networks with the ZX-calculus*
(`arXiv:2102.01828`), proving the vanishing gradient expectation for unitary `1`-designs and the
exact Weingarten variance formula (exponential decay in qubit count `n`) for unitary `2`-designs,
along with a concrete `n`-qubit Pauli-group `1`-design witness.

## Main definitions

* `UnitaryEnsemble`, `IsUnitaryOneDesign`, `IsUnitaryTwoDesign`: finite unitary `1`- and
  `2`-design ensembles on `n` qubits.
* `genUnitary`: parameterized rotation `e^{-i θ H_j / 2}` for an involutive Hermitian `H_j`.
* `pauliEnsemble`: uniform ensemble over all `4^n` Pauli strings (a concrete unitary `1`-design).

## Main results

* `deriv_costExpectation_genUnitary`: exact derivative of `⟨H⟩` wrt `θ`.
* `mcclean_expectation_zero_of_one_design_V`, `mcclean_expectation_zero_of_one_design_W`:
  Theorem 1 (expectation of gradient is `0` under `1`-design).
* `mcclean_variance_of_two_design_V`, `mcclean_variance_of_two_design_W`:
  Theorem 1 (exact `2`-design Weingarten variance decaying as `(4^n - 1)⁻¹`).
* `pauliEnsemble_isUnitaryOneDesign`: non-vacuity witness for `IsUnitaryOneDesign` for every `n`.
-/

public section

namespace Papers.arxiv_2102_01828

open Complex Matrix Finset Cslib.Quantum

/-- A finite weighted ensemble of `n`-qubit unitaries. -/
structure UnitaryEnsemble (n : ℕ) where
  /-- Index type of the ensemble. -/
  Index : Type
  /-- Finiteness of the index type. -/
  [fintype : Fintype Index]
  /-- Probability weights. -/
  weight : Index → ℝ
  /-- Unitary operators in the ensemble. -/
  unitary : Index → Matrix.unitaryGroup (Fin n → Bool) ℂ
  /-- Nonnegativity of weights. -/
  weight_nonneg : ∀ a, 0 ≤ weight a
  /-- Weights sum to `1`. -/
  sum_weight : ∑ a : Index, weight a = 1

attribute [scoped instance] UnitaryEnsemble.fintype

/-- A finite unitary ensemble forms a **unitary `1`-design** if its twirl channel matches the
Haar `1`-moment: `∑ w_a U_a A U_a† = (Tr(A) / 2^n) I`. -/
def IsUnitaryOneDesign {n : ℕ} (E : UnitaryEnsemble n) : Prop :=
  ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
    ∑ a : E.Index, (E.weight a : ℂ) •
        ((E.unitary a : Matrix _ _ ℂ) * A * (E.unitary a : Matrix _ _ ℂ)ᴴ) =
      (A.trace / ((2 : ℂ) ^ n)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)

/-- A finite unitary ensemble forms a **unitary `2`-design** if its second-moment twirl matches
the exact Haar Weingarten formula on `U(2^n)` (`n ≥ 1`). -/
def IsUnitaryTwoDesign {n : ℕ} (E : UnitaryEnsemble n) : Prop :=
  1 ≤ n ∧
  IsUnitaryOneDesign E ∧
  ∀ A B C D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
    ∑ a : E.Index, (E.weight a : ℂ) *
        (A * (E.unitary a : Matrix _ _ ℂ) * B * (E.unitary a : Matrix _ _ ℂ)ᴴ).trace *
        (C * (E.unitary a : Matrix _ _ ℂ) * D * (E.unitary a : Matrix _ _ ℂ)ᴴ).trace =
      ((((4 : ℂ) ^ n - 1)⁻¹) *
        (A.trace * C.trace * B.trace * D.trace +
          (A * C).trace * (B * D).trace -
          ((2 : ℂ) ^ n)⁻¹ * A.trace * C.trace * (B * D).trace -
          ((2 : ℂ) ^ n)⁻¹ * (A * C).trace * B.trace * D.trace))

/-- Characterizing `IsUnitaryOneDesign` by its first-moment twirl identity. -/
theorem isUnitaryOneDesign_iff {n : ℕ} (E : UnitaryEnsemble n) :
    IsUnitaryOneDesign E ↔
      ∀ A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        ∑ a : E.Index, (E.weight a : ℂ) •
            ((E.unitary a : Matrix _ _ ℂ) * A * (E.unitary a : Matrix _ _ ℂ)ᴴ) =
          (A.trace / ((2 : ℂ) ^ n)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :=
  Iff.rfl

/-- Characterizing `IsUnitaryTwoDesign` by `1 ≤ n`, `1`-design, and Haar Weingarten 2-moment. -/
theorem isUnitaryTwoDesign_iff {n : ℕ} (E : UnitaryEnsemble n) :
    IsUnitaryTwoDesign E ↔
      1 ≤ n ∧
      IsUnitaryOneDesign E ∧
      ∀ A B C D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
        ∑ a : E.Index, (E.weight a : ℂ) *
            (A * (E.unitary a : Matrix _ _ ℂ) * B * (E.unitary a : Matrix _ _ ℂ)ᴴ).trace *
            (C * (E.unitary a : Matrix _ _ ℂ) * D * (E.unitary a : Matrix _ _ ℂ)ᴴ).trace =
          ((((4 : ℂ) ^ n - 1)⁻¹) *
            (A.trace * C.trace * B.trace * D.trace +
              (A * C).trace * (B * D).trace -
              ((2 : ℂ) ^ n)⁻¹ * A.trace * C.trace * (B * D).trace -
              ((2 : ℂ) ^ n)⁻¹ * (A * C).trace * B.trace * D.trace)) :=
  Iff.rfl

/-- Dual twirl for a unitary `1`-design: `∑ w_a U_a† A U_a = (Tr(A) / 2^n) I`. -/
theorem IsUnitaryOneDesign.dual {n : ℕ} {E : UnitaryEnsemble n} (hE : IsUnitaryOneDesign E)
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ a : E.Index, (E.weight a : ℂ) •
        ((E.unitary a : Matrix _ _ ℂ)ᴴ * A * (E.unitary a : Matrix _ _ ℂ)) =
      (A.trace / ((2 : ℂ) ^ n)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  let E_xy : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := Matrix.single x y 1
  have htr : ∀ M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, (E_xy * M).trace = M y x := by
    intro M
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, E_xy, Matrix.single_apply]
    rw [Finset.sum_eq_single x]
    · rw [Finset.sum_eq_single y]
      · simp
      · intro b _ hb; simp [hb.symm]
      · intro hy; exact absurd (Finset.mem_univ y) hy
    · intro a _ ha
      apply Finset.sum_eq_zero; intro b _
      simp [ha.symm]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  set L : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    ∑ a : E.Index, (E.weight a : ℂ) •
      ((E.unitary a : Matrix _ _ ℂ)ᴴ * A * (E.unitary a : Matrix _ _ ℂ))
  set R : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
    (A.trace / ((2 : ℂ) ^ n)) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
  rw [← htr L, ← htr R]
  have hswap : ∀ a : E.Index,
      (E_xy * ((E.unitary a : Matrix _ _ ℂ)ᴴ * A * (E.unitary a : Matrix _ _ ℂ))).trace =
        (A * ((E.unitary a : Matrix _ _ ℂ) * E_xy * (E.unitary a : Matrix _ _ ℂ)ᴴ)).trace := by
    intro a
    calc (E_xy * ((E.unitary a : Matrix _ _ ℂ)ᴴ * A * (E.unitary a : Matrix _ _ ℂ))).trace
        = ((E.unitary a : Matrix _ _ ℂ) *
            (E_xy * ((E.unitary a : Matrix _ _ ℂ)ᴴ * A))).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (((E.unitary a : Matrix _ _ ℂ) * E_xy * (E.unitary a : Matrix _ _ ℂ)ᴴ) * A).trace := by
          simp only [Matrix.mul_assoc]
      _ = (A * ((E.unitary a : Matrix _ _ ℂ) * E_xy * (E.unitary a : Matrix _ _ ℂ)ᴴ)).trace :=
          Matrix.trace_mul_comm _ _
  calc (E_xy * L).trace
      = ∑ a : E.Index, (E.weight a : ℂ) *
          (E_xy * ((E.unitary a : Matrix _ _ ℂ)ᴴ * A * (E.unitary a : Matrix _ _ ℂ))).trace := by
        simp only [L, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]
    _ = ∑ a : E.Index, (E.weight a : ℂ) *
          (A * ((E.unitary a : Matrix _ _ ℂ) * E_xy * (E.unitary a : Matrix _ _ ℂ)ᴴ)).trace := by
        simp_rw [hswap]
    _ = (A * (∑ a : E.Index, (E.weight a : ℂ) •
          ((E.unitary a : Matrix _ _ ℂ) * E_xy * (E.unitary a : Matrix _ _ ℂ)ᴴ))).trace := by
        simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul]
    _ = (A * ((E_xy.trace / ((2 : ℂ) ^ n)) • (1 : Matrix _ _ ℂ))).trace := by rw [hE E_xy]
    _ = (E_xy * R).trace := by
        simp only [R, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, smul_eq_mul]
        ring

/-- Dual second-moment formula for a unitary `2`-design (replacing `U` by `U†`). -/
theorem IsUnitaryTwoDesign.dual {n : ℕ} {E : UnitaryEnsemble n} (hE : IsUnitaryTwoDesign E)
    (A B C D : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    ∑ a : E.Index, (E.weight a : ℂ) *
        (A * (E.unitary a : Matrix _ _ ℂ)ᴴ * B * (E.unitary a : Matrix _ _ ℂ)).trace *
        (C * (E.unitary a : Matrix _ _ ℂ)ᴴ * D * (E.unitary a : Matrix _ _ ℂ)).trace =
      ((((4 : ℂ) ^ n - 1)⁻¹) *
        (A.trace * C.trace * B.trace * D.trace +
          (A * C).trace * (B * D).trace -
          ((2 : ℂ) ^ n)⁻¹ * A.trace * C.trace * (B * D).trace -
          ((2 : ℂ) ^ n)⁻¹ * (A * C).trace * B.trace * D.trace)) := by
  have hcyc : ∀ (X Y U : Matrix (Fin n → Bool) (Fin n → Bool) ℂ),
      (X * Uᴴ * Y * U).trace = (Y * U * X * Uᴴ).trace := by
    intro X Y U
    calc (X * Uᴴ * Y * U).trace
        = (U * (X * Uᴴ * Y)).trace := Matrix.trace_mul_comm _ _
      _ = ((U * X * Uᴴ) * Y).trace := by simp only [Matrix.mul_assoc]
      _ = (Y * (U * X * Uᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (Y * U * X * Uᴴ).trace := by simp only [Matrix.mul_assoc]
  simp_rw [hcyc]
  rw [hE.2.2 B A D C]
  ring

/-- Parameterized single-generator unitary `U_j(θ) = cos(θ/2) I - i sin(θ/2) H_j` for an
involutive Hermitian generator `H_j` (`H_j^2 = I`, `main.tex:113`). -/
noncomputable def genUnitary {n : ℕ}
    (Hj : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : ℝ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • Hj

/-- Formula for `genUnitary`. -/
theorem genUnitary_eq {n : ℕ} (Hj : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (θ : ℝ) :
    genUnitary Hj θ =
      ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix _ _ ℂ) -
        (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • Hj := by
  unfold genUnitary; rfl

/-- Conjugate transpose of `genUnitary Hj t` for Hermitian `Hj` is `genUnitary Hj (-t)`. -/
theorem conjTranspose_genUnitary {n : ℕ}
    {Hj : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hHj : Hj.IsHermitian) (t : ℝ) :
    (genUnitary Hj t)ᴴ = genUnitary Hj (-t) := by
  unfold genUnitary
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hHj.eq]
  simp only [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_I, neg_div,
    Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ext y x; simp [Matrix.sub_apply, Matrix.smul_apply]

private theorem genUnitary_mul_conjTranspose {n : ℕ}
    {Hj : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hHj : Hj.IsHermitian) (hsq : Hj * Hj = 1)
    (θ : ℝ) :
    genUnitary Hj θ * (genUnitary Hj θ)ᴴ = 1 := by
  rw [conjTranspose_genUnitary hHj]
  unfold genUnitary
  have hcos : Real.cos (-θ / 2) = Real.cos (θ / 2) := by rw [neg_div, Real.cos_neg]
  have hsin : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by rw [neg_div, Real.sin_neg]
  rw [hcos, hsin, Complex.ofReal_neg]
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  set c : ℂ := ((Real.cos (θ / 2) : ℝ) : ℂ)
  set s : ℂ := ((Real.sin (θ / 2) : ℝ) : ℂ)
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hexp :
      (c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • Hj) *
        (c • (1 : Matrix _ _ ℂ) - (Complex.I * -s) • Hj) =
      (c * c - Complex.I * s * (Complex.I * s)) • (1 : Matrix _ _ ℂ) := by
    ext y x
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hsq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp]
  have hcoef : c * c - Complex.I * s * (Complex.I * s) = 1 := by
    linear_combination hcs - s ^ 2 * hI
  rw [hcoef, one_smul]

private theorem trace_conj_genUnitary {n : ℕ}
    (Hj R K : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (c s : ℂ) :
    ((c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • Hj) * R *
        (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • Hj) * K).trace =
      c ^ 2 * (R * K).trace + s ^ 2 * (Hj * R * Hj * K).trace +
        Complex.I * c * s * ((R * Hj - Hj * R) * K).trace := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hmul :
      (c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • Hj) * R *
          (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • Hj) =
        (c * c) • R + (Complex.I * c * s) • (R * Hj - Hj * R) -
          (Complex.I * Complex.I * s * s) • (Hj * R * Hj) := by
    ext y x
    simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hmul, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]
  linear_combination -s ^ 2 * (Hj * R * Hj * K).trace * hI

private theorem trace_comm_genUnitary {n : ℕ}
    {Hj : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} (hsq : Hj * Hj = 1)
    (R K : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (c s : ℂ) :
    (Complex.I / 2) *
      (((c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • Hj) * (R * Hj - Hj * R) *
          (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • Hj) * K).trace) =
      (-c * s) * (R * K).trace + (c * s) * (Hj * R * Hj * K).trace +
        Complex.I * ((c ^ 2 - s ^ 2) / 2) * ((R * Hj - Hj * R) * K).trace := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have h1 : (R * Hj - Hj * R) * Hj = R - Hj * R * Hj := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hsq, Matrix.mul_one]
  have h2 : Hj * (R * Hj - Hj * R) = Hj * R * Hj - R := by
    rw [Matrix.mul_sub, ← Matrix.mul_assoc Hj Hj, hsq, Matrix.one_mul, Matrix.mul_assoc]
  have h3 : Hj * (R * Hj - Hj * R) * Hj = -(R * Hj - Hj * R) := by
    rw [h2, Matrix.sub_mul, Matrix.mul_assoc, hsq, Matrix.mul_one]
    ext y x; simp [Matrix.sub_apply]
  have hmul :
      (c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • Hj) * (R * Hj - Hj * R) *
          (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • Hj) =
        (c * c + Complex.I * Complex.I * s * s) • (R * Hj - Hj * R) +
          (2 * Complex.I * c * s) • (R - Hj * R * Hj) := by
    set D := R * Hj - Hj * R
    have hstep :
        (c • (1 : Matrix _ _ ℂ) - (Complex.I * s) • Hj) * D *
            (c • (1 : Matrix _ _ ℂ) + (Complex.I * s) • Hj) =
          (c * c) • D + (Complex.I * c * s) • (D * Hj) - (Complex.I * c * s) • (Hj * D) -
            (Complex.I * Complex.I * s * s) • (Hj * D * Hj) := by
      ext y x
      simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply,
        Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hstep]
    change (c * c) • D + (Complex.I * c * s) • ((R * Hj - Hj * R) * Hj) -
        (Complex.I * c * s) • (Hj * (R * Hj - Hj * R)) -
        (Complex.I * Complex.I * s * s) • (Hj * (R * Hj - Hj * R) * Hj) = _
    rw [h3, h1, h2]
    ext y x
    simp only [D, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.neg_apply,
      smul_eq_mul]
    ring
  have hsub : ((R - Hj * R * Hj) * K).trace = (R * K).trace - (Hj * R * Hj * K).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
  rw [hmul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, hsub]
  linear_combination
    (c * s * ((R * K).trace - (Hj * R * Hj * K).trace)) * hI +
    (Complex.I * s ^ 2 / 2 * ((R * Hj - Hj * R) * K).trace) * hI

private theorem trace_conj_cyc {n : ℕ}
    (ρ H U V W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) :
    (ρ * (V * U * W)ᴴ * H * (V * U * W)).trace =
      (U * (W * ρ * Wᴴ) * Uᴴ * (Vᴴ * H * V)).trace := by
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc (ρ * (Wᴴ * (Uᴴ * Vᴴ)) * H * (V * U * W)).trace
      = ((V * U * W) * (ρ * (Wᴴ * (Uᴴ * Vᴴ)) * H)).trace := Matrix.trace_mul_comm _ _
    _ = (V * (U * (W * ρ * Wᴴ) * Uᴴ * Vᴴ * H)).trace := by simp only [Matrix.mul_assoc]
    _ = ((U * (W * ρ * Wᴴ) * Uᴴ * Vᴴ * H) * V).trace := Matrix.trace_mul_comm _ _
    _ = (U * (W * ρ * Wᴴ) * Uᴴ * (Vᴴ * H * V)).trace := by simp only [Matrix.mul_assoc]

/-- Exact derivative of `θ ↦ Tr(ρ W† U_j(θ)† V† H V U_j(θ) W)` with respect to `θ`:
`∂⟨H⟩ / ∂θ = (i / 2) Tr([ρ', H_j] · V† H V)` where `ρ' = U_j(θ) W ρ W† U_j(θ)†`
(`main.tex:118-120`). -/
theorem deriv_costExpectation_genUnitary {n : ℕ}
    (ρ H Hj V W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hHj_herm : Hj.IsHermitian) (hHj_sq : Hj * Hj = 1) (θ : ℝ) :
    deriv (fun t => costExpectation ρ H (V * genUnitary Hj t * W)) θ =
      (Complex.I / 2) *
        (((genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ * Hj -
            Hj * (genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ)) *
          (Vᴴ * H * V)).trace) := by
  set R := W * ρ * Wᴴ
  set K := Vᴴ * H * V
  have hfun : ∀ t : ℝ,
      costExpectation ρ H (V * genUnitary Hj t * W) =
        ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 * (R * K).trace +
        ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 * (Hj * R * Hj * K).trace +
        Complex.I * (((Real.cos (t / 2) : ℝ) : ℂ) * ((Real.sin (t / 2) : ℝ) : ℂ)) *
          ((R * Hj - Hj * R) * K).trace := by
    intro t
    rw [costExpectation_eq, trace_conj_cyc, conjTranspose_genUnitary hHj_herm]
    unfold genUnitary
    have hcos : Real.cos (-t / 2) = Real.cos (t / 2) := by rw [neg_div, Real.cos_neg]
    have hsin : Real.sin (-t / 2) = -Real.sin (t / 2) := by rw [neg_div, Real.sin_neg]
    rw [hcos, hsin, Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add]
    rw [trace_conj_genUnitary Hj R K ((Real.cos (t / 2) : ℝ) : ℂ) ((Real.sin (t / 2) : ℝ) : ℂ)]
    ring
  have hd_cos : HasDerivAt (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ))
      (-(((Real.sin (θ / 2) / 2 : ℝ) : ℂ))) θ := by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t / 2)) (-Real.sin (θ / 2) * (1 / 2)) θ :=
      h1.cos
    convert h2.ofReal_comp using 1
    push_cast; ring
  have hd_sin : HasDerivAt (fun t : ℝ => ((Real.sin (t / 2) : ℝ) : ℂ))
      (((Real.cos (θ / 2) / 2 : ℝ) : ℂ)) θ := by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (t / 2)) (Real.cos (θ / 2) * (1 / 2)) θ :=
      h1.sin
    convert h2.ofReal_comp using 1
    push_cast; ring
  have hd_cos2 : HasDerivAt (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2)
      (-((Real.cos (θ / 2) : ℝ) : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ)) θ := by
    have hsq2 : (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2) =
        fun t => ((Real.cos (t / 2) : ℝ) : ℂ) * ((Real.cos (t / 2) : ℝ) : ℂ) := by
      funext t; ring
    rw [hsq2]
    convert hd_cos.mul hd_cos using 1
    push_cast; ring
  have hd_sin2 : HasDerivAt (fun t : ℝ => ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2)
      (((Real.cos (θ / 2) : ℝ) : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ)) θ := by
    have hsq2 : (fun t : ℝ => ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2) =
        fun t => ((Real.sin (t / 2) : ℝ) : ℂ) * ((Real.sin (t / 2) : ℝ) : ℂ) := by
      funext t; ring
    rw [hsq2]
    convert hd_sin.mul hd_sin using 1
    push_cast; ring
  have hd_cs : HasDerivAt
      (fun t : ℝ => ((Real.cos (t / 2) : ℝ) : ℂ) * ((Real.sin (t / 2) : ℝ) : ℂ))
      ((((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) / 2) θ := by
    convert hd_cos.mul hd_sin using 1
    push_cast; ring
  have hderiv_at : HasDerivAt (fun t => costExpectation ρ H (V * genUnitary Hj t * W))
      ((-((Real.cos (θ / 2) : ℝ) : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ)) * (R * K).trace +
        (((Real.cos (θ / 2) : ℝ) : ℂ) * ((Real.sin (θ / 2) : ℝ) : ℂ)) * (Hj * R * Hj * K).trace +
        Complex.I * ((((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2) / 2) *
          ((R * Hj - Hj * R) * K).trace) θ := by
    have hEq : (fun t => costExpectation ρ H (V * genUnitary Hj t * W)) =
        fun t =>
          ((Real.cos (t / 2) : ℝ) : ℂ) ^ 2 * (R * K).trace +
          ((Real.sin (t / 2) : ℝ) : ℂ) ^ 2 * (Hj * R * Hj * K).trace +
          Complex.I * (((Real.cos (t / 2) : ℝ) : ℂ) * ((Real.sin (t / 2) : ℝ) : ℂ)) *
            ((R * Hj - Hj * R) * K).trace := funext hfun
    rw [hEq]
    exact ((hd_cos2.mul_const _).add (hd_sin2.mul_const _)).add
      ((hd_cs.const_mul Complex.I).mul_const _)
  rw [hderiv_at.deriv, conjTranspose_genUnitary hHj_herm]
  have hcomm_U : ∀ s : ℝ, genUnitary Hj s * Hj = Hj * genUnitary Hj s := by
    intro s; unfold genUnitary
    simp [Matrix.sub_mul, Matrix.mul_sub]
  have hrhs_expand :
      genUnitary Hj θ * W * ρ * Wᴴ * genUnitary Hj (-θ) * Hj -
        Hj * (genUnitary Hj θ * W * ρ * Wᴴ * genUnitary Hj (-θ)) =
      genUnitary Hj θ * (R * Hj - Hj * R) * genUnitary Hj (-θ) := by
    have h1 : genUnitary Hj θ * W * ρ * Wᴴ = genUnitary Hj θ * R := by
      simp only [R, Matrix.mul_assoc]
    rw [h1]
    have h2 : Hj * (genUnitary Hj θ * R * genUnitary Hj (-θ)) =
        genUnitary Hj θ * Hj * R * genUnitary Hj (-θ) := by
      calc Hj * (genUnitary Hj θ * R * genUnitary Hj (-θ))
          = (Hj * genUnitary Hj θ) * R * genUnitary Hj (-θ) := by simp only [Matrix.mul_assoc]
        _ = genUnitary Hj θ * Hj * R * genUnitary Hj (-θ) := by rw [← hcomm_U θ]
    calc genUnitary Hj θ * R * genUnitary Hj (-θ) * Hj -
          Hj * (genUnitary Hj θ * R * genUnitary Hj (-θ))
        = genUnitary Hj θ * R * (Hj * genUnitary Hj (-θ)) -
          genUnitary Hj θ * Hj * R * genUnitary Hj (-θ) := by
            rw [Matrix.mul_assoc (genUnitary Hj θ * R), hcomm_U (-θ), h2]
      _ = genUnitary Hj θ * (R * Hj - Hj * R) * genUnitary Hj (-θ) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  rw [hrhs_expand]
  unfold genUnitary
  have hcos : Real.cos (-θ / 2) = Real.cos (θ / 2) := by rw [neg_div, Real.cos_neg]
  have hsin : Real.sin (-θ / 2) = -Real.sin (θ / 2) := by rw [neg_div, Real.sin_neg]
  rw [hcos, hsin, Complex.ofReal_neg, mul_neg, neg_smul, sub_neg_eq_add]
  exact (trace_comm_genUnitary hHj_sq R K
    ((Real.cos (θ / 2) : ℝ) : ℂ) ((Real.sin (θ / 2) : ℝ) : ℂ)).symm

/-- **Theorem 1 (Part 1 — McClean et al. 2018, `main.tex:118-120`)**:
If `V` is a unitary `1`-design (for any fixed `W`), then the expected gradient
`E_V[∂⟨H⟩/∂θ_j] = 0`. -/
theorem mcclean_expectation_zero_of_one_design_V {n : ℕ}
    (E : UnitaryEnsemble n) (hE : IsUnitaryOneDesign E)
    (ρ H Hj W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hHj_herm : Hj.IsHermitian) (hHj_sq : Hj * Hj = 1) (θ : ℝ) :
    ∑ a : E.Index, (E.weight a : ℂ) *
      deriv (fun t => costExpectation ρ H ((E.unitary a : Matrix _ _ ℂ) * genUnitary Hj t * W))
        θ = 0 := by
  simp_rw [deriv_costExpectation_genUnitary ρ H Hj _ W hHj_herm hHj_sq θ]
  set A := genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ * Hj -
    Hj * (genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ)
  have htrA : A.trace = 0 := by
    simp only [A, Matrix.trace_sub, Matrix.trace_mul_comm _ Hj, sub_self]
  have hsum :
      (∑ a : E.Index, (E.weight a : ℂ) * (Complex.I / 2 *
        (A * ((E.unitary a : Matrix _ _ ℂ)ᴴ * H * (E.unitary a : Matrix _ _ ℂ))).trace)) =
      (Complex.I / 2) *
        (A * (∑ a : E.Index, (E.weight a : ℂ) •
          ((E.unitary a : Matrix _ _ ℂ)ᴴ * H * (E.unitary a : Matrix _ _ ℂ)))).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [hsum, hE.dual H, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, htrA, smul_zero,
    mul_zero]

/-- **Theorem 1 (Part 1b — McClean et al. 2018, `main.tex:118-120`)**:
If `W` is a unitary `1`-design (for any fixed `V`), then `E_W[∂⟨H⟩/∂θ_j] = 0`. -/
theorem mcclean_expectation_zero_of_one_design_W {n : ℕ}
    (E : UnitaryEnsemble n) (hE : IsUnitaryOneDesign E)
    (ρ H Hj V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hHj_herm : Hj.IsHermitian) (hHj_sq : Hj * Hj = 1) (θ : ℝ) :
    ∑ a : E.Index, (E.weight a : ℂ) *
      deriv (fun t => costExpectation ρ H (V * genUnitary Hj t * (E.unitary a : Matrix _ _ ℂ)))
        θ = 0 := by
  simp_rw [deriv_costExpectation_genUnitary ρ H Hj V _ hHj_herm hHj_sq θ]
  set K := (genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj) * genUnitary Hj θ
  have htrK : K.trace = 0 := by
    calc ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj) * genUnitary Hj θ).trace
        = (genUnitary Hj θ * ((genUnitary Hj θ)ᴴ *
            (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj))).trace := Matrix.trace_mul_comm _ _
      _ = ((genUnitary Hj θ * (genUnitary Hj θ)ᴴ) *
            (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj)).trace := by simp only [Matrix.mul_assoc]
      _ = (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj).trace := by
            rw [genUnitary_mul_conjTranspose hHj_herm hHj_sq, Matrix.one_mul]
      _ = 0 := by rw [Matrix.trace_sub, Matrix.trace_mul_comm Hj, sub_self]
  have hterm : ∀ W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ,
      ((genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ * Hj -
          Hj * (genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ)) *
        (Vᴴ * H * V)).trace =
      (K * (W * ρ * Wᴴ)).trace := by
    intro W
    set R := W * ρ * Wᴴ
    have hR : genUnitary Hj θ * W * ρ * Wᴴ = genUnitary Hj θ * R := by
      simp only [R, Matrix.mul_assoc]
    rw [hR, Matrix.sub_mul, Matrix.trace_sub]
    have h1 : (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ * Hj * (Vᴴ * H * V)).trace =
        ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V)) * genUnitary Hj θ * R).trace := by
      calc (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ * Hj * (Vᴴ * H * V)).trace
          = ((genUnitary Hj θ * R) * ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V))) * (genUnitary Hj θ * R)).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V)) * genUnitary Hj θ * R).trace := by
              simp only [Matrix.mul_assoc]
    have h2 : (Hj * (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ) * (Vᴴ * H * V)).trace =
        ((genUnitary Hj θ)ᴴ * ((Vᴴ * H * V) * Hj) * genUnitary Hj θ * R).trace := by
      calc (Hj * (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ) * (Vᴴ * H * V)).trace
          = ((genUnitary Hj θ * R) * ((genUnitary Hj θ)ᴴ * (Vᴴ * H * V) * Hj)).trace := by
              have hc := Matrix.trace_mul_comm Hj
                (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ * (Vᴴ * H * V))
              simp only [Matrix.mul_assoc] at hc ⊢
              rw [hc]
        _ = (((genUnitary Hj θ)ᴴ * ((Vᴴ * H * V) * Hj)) * (genUnitary Hj θ * R)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((genUnitary Hj θ)ᴴ * ((Vᴴ * H * V) * Hj) * genUnitary Hj θ * R).trace := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.trace_sub]
    simp only [K, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
  simp_rw [hterm]
  have hsum :
      (∑ a : E.Index, (E.weight a : ℂ) * (Complex.I / 2 *
        (K * ((E.unitary a : Matrix _ _ ℂ) * ρ * (E.unitary a : Matrix _ _ ℂ)ᴴ)).trace)) =
      (Complex.I / 2) *
        (K * (∑ a : E.Index, (E.weight a : ℂ) •
          ((E.unitary a : Matrix _ _ ℂ) * ρ * (E.unitary a : Matrix _ _ ℂ)ᴴ))).trace := by
    rw [Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; ring
  rw [hsum, hE ρ, Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_one, htrK, smul_zero, mul_zero]

/-- **Theorem 1 (Part 2 — McClean et al. 2018, `main.tex:118-120`)**:
Exact Weingarten variance formula when `V` is a unitary `2`-design:
`Var_V[∂⟨H⟩/∂θ_j] = (4^n - 1)⁻¹ · Tr(A²) · (Tr(H²) - (Tr H)² / 2^n)`
where `A = (i/2) [ρ', H_j]`. -/
theorem mcclean_variance_of_two_design_V {n : ℕ}
    (E : UnitaryEnsemble n) (hE : IsUnitaryTwoDesign E)
    (ρ H Hj W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hHj_herm : Hj.IsHermitian) (hHj_sq : Hj * Hj = 1) (θ : ℝ) :
    let A := (Complex.I / 2) •
      (genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ * Hj -
        Hj * (genUnitary Hj θ * W * ρ * Wᴴ * (genUnitary Hj θ)ᴴ))
    ∑ a : E.Index, (E.weight a : ℂ) *
      (deriv (fun t => costExpectation ρ H ((E.unitary a : Matrix _ _ ℂ) * genUnitary Hj t * W))
        θ) ^ 2 =
      (((4 : ℂ) ^ n - 1)⁻¹) * (A * A).trace *
        ((H * H).trace - ((2 : ℂ) ^ n)⁻¹ * H.trace * H.trace) := by
  intro A
  have htrA : A.trace = 0 := by
    simp only [A, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm _ Hj, sub_self,
      smul_zero]
  have hderiv : ∀ a : E.Index,
      deriv (fun t => costExpectation ρ H ((E.unitary a : Matrix _ _ ℂ) * genUnitary Hj t * W)) θ =
        (A * (E.unitary a : Matrix _ _ ℂ)ᴴ * H * (E.unitary a : Matrix _ _ ℂ)).trace := by
    intro a
    rw [deriv_costExpectation_genUnitary ρ H Hj _ W hHj_herm hHj_sq θ]
    simp only [A, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  simp_rw [hderiv, sq, ← mul_assoc]
  rw [hE.dual A H A H, htrA]
  ring

/-- **Theorem 1 (Part 2b — McClean et al. 2018, `main.tex:118-120`)**:
Exact Weingarten variance formula when `W` is a unitary `2`-design:
`Var_W[∂⟨H⟩/∂θ_j] = (4^n - 1)⁻¹ · Tr(K²) · (Tr(ρ²) - (Tr ρ)² / 2^n)`
where `K = (i/2) U_j(θ)† [H_j, V† H V] U_j(θ)`. -/
theorem mcclean_variance_of_two_design_W {n : ℕ}
    (E : UnitaryEnsemble n) (hE : IsUnitaryTwoDesign E)
    (ρ H Hj V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (hHj_herm : Hj.IsHermitian) (hHj_sq : Hj * Hj = 1) (θ : ℝ) :
    let K := (Complex.I / 2) •
      ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj) * genUnitary Hj θ)
    ∑ a : E.Index, (E.weight a : ℂ) *
      (deriv (fun t => costExpectation ρ H (V * genUnitary Hj t * (E.unitary a : Matrix _ _ ℂ)))
        θ) ^ 2 =
      (((4 : ℂ) ^ n - 1)⁻¹) * (K * K).trace *
        ((ρ * ρ).trace - ((2 : ℂ) ^ n)⁻¹ * ρ.trace * ρ.trace) := by
  intro K
  have htrK : K.trace = 0 := by
    simp only [K, Matrix.trace_smul]
    have h0 : ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj) *
        genUnitary Hj θ).trace = 0 := by
      calc ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj) *
              genUnitary Hj θ).trace
          = (genUnitary Hj θ * ((genUnitary Hj θ)ᴴ *
              (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj))).trace := Matrix.trace_mul_comm _ _
        _ = ((genUnitary Hj θ * (genUnitary Hj θ)ᴴ) *
              (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj)).trace := by simp only [Matrix.mul_assoc]
        _ = (Hj * (Vᴴ * H * V) - (Vᴴ * H * V) * Hj).trace := by
              rw [genUnitary_mul_conjTranspose hHj_herm hHj_sq, Matrix.one_mul]
        _ = 0 := by rw [Matrix.trace_sub, Matrix.trace_mul_comm Hj, sub_self]
    rw [h0, smul_zero]
  have hderiv : ∀ a : E.Index,
      deriv (fun t => costExpectation ρ H (V * genUnitary Hj t * (E.unitary a : Matrix _ _ ℂ))) θ =
        (K * (E.unitary a : Matrix _ _ ℂ) * ρ * (E.unitary a : Matrix _ _ ℂ)ᴴ).trace := by
    intro a
    rw [deriv_costExpectation_genUnitary ρ H Hj V
      (E.unitary a : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) hHj_herm hHj_sq θ]
    set W : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := (E.unitary a).1
    set R := W * ρ * Wᴴ
    have hR : genUnitary Hj θ * W * ρ * Wᴴ = genUnitary Hj θ * R := by
      simp only [R, Matrix.mul_assoc]
    rw [hR, Matrix.sub_mul, Matrix.trace_sub]
    have h1 : (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ * Hj * (Vᴴ * H * V)).trace =
        ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V)) * genUnitary Hj θ * R).trace := by
      calc (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ * Hj * (Vᴴ * H * V)).trace
          = ((genUnitary Hj θ * R) * ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V)))).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V))) * (genUnitary Hj θ * R)).trace :=
              Matrix.trace_mul_comm _ _
        _ = ((genUnitary Hj θ)ᴴ * (Hj * (Vᴴ * H * V)) * genUnitary Hj θ * R).trace := by
              simp only [Matrix.mul_assoc]
    have h2 : (Hj * (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ) * (Vᴴ * H * V)).trace =
        ((genUnitary Hj θ)ᴴ * ((Vᴴ * H * V) * Hj) * genUnitary Hj θ * R).trace := by
      calc (Hj * (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ) * (Vᴴ * H * V)).trace
          = ((genUnitary Hj θ * R) * ((genUnitary Hj θ)ᴴ * (Vᴴ * H * V) * Hj)).trace := by
              have hc := Matrix.trace_mul_comm Hj
                (genUnitary Hj θ * R * (genUnitary Hj θ)ᴴ * (Vᴴ * H * V))
              simp only [Matrix.mul_assoc] at hc ⊢
              rw [hc]
        _ = (((genUnitary Hj θ)ᴴ * ((Vᴴ * H * V) * Hj)) * (genUnitary Hj θ * R)).trace := by
              rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = ((genUnitary Hj θ)ᴴ * ((Vᴴ * H * V) * Hj) * genUnitary Hj θ * R).trace := by
              simp only [Matrix.mul_assoc]
    rw [h1, h2, ← Matrix.trace_sub]
    simp only [K, R, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.mul_assoc]
  simp_rw [hderiv, sq, ← mul_assoc]
  rw [hE.2.2 K ρ K ρ, htrK]
  ring

/-- Uniform ensemble over all `4^n` `n`-qubit Pauli strings. -/
noncomputable def pauliEnsemble (n : ℕ) : UnitaryEnsemble n where
  Index := Fin n → Fin 4
  weight := fun _ => ((4 : ℝ) ^ n)⁻¹
  unitary := fun p => ⟨pauliString p, pauliString_mem_unitaryGroup p⟩
  weight_nonneg := fun _ => by positivity
  sum_weight := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)

/-- Concrete non-vacuity witness: `pauliEnsemble n` is a unitary `1`-design for every `n`. -/
theorem pauliEnsemble_isUnitaryOneDesign (n : ℕ) :
    IsUnitaryOneDesign (pauliEnsemble n) := by
  intro A
  ext y x
  simp only [pauliEnsemble, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have h1q : ∀ (a b c d : Bool),
      (∑ p : Fin 4, pauliOp p a b * star (pauliOp p d c)) =
        if a = d ∧ b = c then (2 : ℂ) else 0 := by
    intro a b c d
    rw [Fin.sum_univ_four]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [Fin.isValue, pauliOp_zero, pauliOp_one, pauliOp_two, pauliOp_three,
        Matrix.one_apply, pauliX_apply, pauliY_apply, pauliZ_apply,
        Bool.not_false, Bool.not_true, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        star_zero, star_one, star_neg, RCLike.star_def, Complex.conj_I,
        mul_zero, zero_mul, mul_one, add_zero, zero_add, neg_mul, mul_neg, neg_neg,
        and_self, and_false, false_and]
    all_goals first | linear_combination -hI | linear_combination hI | ring
  have hsum :
      (∑ p : Fin n → Fin 4,
        ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) *
          ∑ z : Fin n → Bool,
            (∑ w : Fin n → Bool, pauliString p y w * A w z) * star (pauliString p x z)) =
      ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) *
        ∑ z : Fin n → Bool, ∑ w : Fin n → Bool,
          A w z * ∑ p : Fin n → Fin 4, pauliString p y w * star (pauliString p x z) := by
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    refine Finset.sum_congr rfl fun p _ => by ring
  have huniv : @Finset.univ (Fin n → Fin 4) (pauliEnsemble n).fintype =
      @Finset.univ (Fin n → Fin 4) inferInstance := by
    congr 1
  rw [huniv, hsum]
  have hinner : ∀ (w z : Fin n → Bool),
      (∑ p : Fin n → Fin 4, pauliString p y w * star (pauliString p x z)) =
        if y = x ∧ w = z then (2 : ℂ) ^ n else 0 := by
    intro w z
    simp only [pauliString_apply, star_prod]
    have hprod :
        (∑ p : Fin n → Fin 4,
          (∏ i : Fin n, pauliOp (p i) (y i) (w i)) *
            (∏ i : Fin n, star (pauliOp (p i) (x i) (z i)))) =
        ∏ i : Fin n, ∑ q : Fin 4, pauliOp q (y i) (w i) * star (pauliOp q (x i) (z i)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_mul_distrib]
    rw [hprod]
    simp_rw [h1q]
    by_cases h : y = x ∧ w = z
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp only [h, ↓reduceIte]
      have hex : ∃ i : Fin n, ¬(y i = x i ∧ w i = z i) := by
        by_contra hall
        push Not at hall
        exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
      rcases hex with ⟨i, hi⟩
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  simp_rw [hinner]
  by_cases hyx : y = x
  · subst hyx
    simp only [true_and, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]
    rw [← Finset.sum_mul]
    have htr : A.trace = ∑ z : Fin n → Bool, A z z := rfl
    rw [← htr]
    have h42 : ((((4 : ℝ) ^ n)⁻¹ : ℝ) : ℂ) * (2 : ℂ) ^ n = ((2 : ℂ) ^ n)⁻¹ := by
      have h4 : ((4 : ℂ) ^ n) = (2 : ℂ) ^ n * (2 : ℂ) ^ n := by
        rw [← mul_pow]; norm_num
      have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      push_cast
      rw [h4, mul_inv, mul_assoc, inv_mul_cancel₀ h2ne, mul_one]
    rw [div_eq_mul_inv, ← h42]
    ring
  · simp [hyx]

end Papers.arxiv_2102_01828
