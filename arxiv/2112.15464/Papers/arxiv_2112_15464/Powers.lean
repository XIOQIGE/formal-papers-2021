module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Genki Shibukawa, "An explicit formula of powers of the 2x2 quantum matrices and its applications",
arXiv:2112.15464 (v1), https://arxiv.org/abs/2112.15464. Original paper copyright (c) 2021 Genki
Shibukawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2112_15464.Chebyshev
public import Papers.arxiv_2112_15464.QuantumMatrix

/-!
# Explicit Power Formulas for $2 \times 2$ $q$-Quantum Matrices

Formalizes explicit Chebyshev power formulas for $2 \times 2$ $q$-quantum matrices, entrywise
specializations, the classical $q = 1$ limit, higher twisted traces, and power formulas for the
quantum adjoint matrix from Genki Shibukawa, *An explicit formula of powers of the $2\times 2$
quantum matrices and its applications* (`arXiv:2112.15464v1`, Sections 1–3), over a commutative ring
`R` and a not-necessarily-commutative `R`-algebra `A` with `v : Rˣ` ($q = v^2$).

## Main declarations

* `Matrix.IsQuantumMatrix.sq_eq_mul_quantumWeightPow_sub`,
  `Matrix.IsQuantumMatrix.sq_eq_quantumTraceLeft_mul_sub`, `Matrix.IsQuantumMatrix.pow_eq_right`,
  `Matrix.IsQuantumMatrix.pow_eq_left`: quantum Cayley–Hamilton and Chebyshev formulas for $M^n$.
* `Matrix.IsQuantumMatrix.pow_apply_00_eq_right`–`Matrix.IsQuantumMatrix.pow_apply_11_eq_left`,
  `Matrix.isQuantumMatrix_one_left`, `Matrix.pow_eq_right_one_left`, `Matrix.pow_eq_left_one_left`:
  entrywise formulas for $M^n$ and classical $v = 1$ specialization.
* `Matrix.IsQuantumMatrix.pow_apply_00_eq_chebyshev_sub_right`–
  `Matrix.IsQuantumMatrix.pow_apply_11_eq_chebyshev_sub_left`,
  `Matrix.pow_zero_apply_00_eq_of_unit_quantumDet`,
  `QuantumMatrixTwo.not_exists_pow_zero_apply_00_eq_sub_qDet_mul`: alternative diagonal formulas for
  all $n \in \mathbb{N}$ and analysis of the $n = 0$ boundary case.
* `Matrix.quantumTraceRightPow`, `Matrix.quantumTraceLeftPow`,
  `Matrix.IsQuantumMatrix.quantumTraceRightPow_add_one`,
  `Matrix.IsQuantumMatrix.quantumTraceLeftPow_add_one`,
  `Matrix.IsQuantumMatrix.quantumTraceRightPow_eq_bivariateChebyshev_sub`,
  `Matrix.IsQuantumMatrix.quantumTraceLeftPow_eq_bivariateChebyshev_sub`: higher twisted traces.
* `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_00_eq_right`–
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_11_eq_left`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_00`–
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_11`: Chebyshev and square-root-free power
  formulas for `Matrix.quantumAdjoint`.

## Source correspondence

* `\label{eq:qCH}` (`main.tex` lines 349–359):
  `Matrix.IsQuantumMatrix.sq_eq_mul_quantumWeightPow_sub`,
  `Matrix.IsQuantumMatrix.sq_eq_quantumTraceLeft_mul_sub`.
* `\label{thm:main theorem1}`, `\label{eq:power CH1}`, `\label{eq:power CH2}` (`main.tex` lines
  153–177, 361–392): `Matrix.IsQuantumMatrix.pow_eq_right`, `Matrix.IsQuantumMatrix.pow_eq_left`.
* `\label{thm:main theorem2}`, `\label{eq:explicit a}`–`\label{eq:explicit d}` (`main.tex` lines
  194–239): `Matrix.IsQuantumMatrix.pow_apply_00_eq_right`,
  `Matrix.IsQuantumMatrix.pow_apply_00_eq_left`, `Matrix.IsQuantumMatrix.pow_apply_01_eq_right`,
  `Matrix.IsQuantumMatrix.pow_apply_01_eq_left`, `Matrix.IsQuantumMatrix.pow_apply_10_eq_right`,
  `Matrix.IsQuantumMatrix.pow_apply_10_eq_left`, `Matrix.IsQuantumMatrix.pow_apply_11_eq_right`,
  `Matrix.IsQuantumMatrix.pow_apply_11_eq_left`.
* Remark 2.2 (1)–(3), `\label{eq:explicit a2}`, `\label{eq:explicit d2}`, `\label{eq:rec of tau}`
  (`main.tex` lines 397–440): `Matrix.isQuantumMatrix_one_left`, `Matrix.quantumDet_one_left`,
  `Matrix.quantumTraceRight_one_left`, `Matrix.quantumTraceLeft_one_left`,
  `Matrix.pow_eq_right_one_left`, `Matrix.pow_eq_left_one_left`,
  `Matrix.IsQuantumMatrix.pow_apply_00_eq_chebyshev_sub_right`,
  `Matrix.IsQuantumMatrix.pow_apply_00_eq_chebyshev_sub_left`,
  `Matrix.IsQuantumMatrix.pow_apply_11_eq_chebyshev_sub_right`,
  `Matrix.IsQuantumMatrix.pow_apply_11_eq_chebyshev_sub_left`,
  `Matrix.pow_zero_apply_00_eq_of_unit_quantumDet`,
  `QuantumMatrixTwo.not_exists_pow_zero_apply_00_eq_sub_qDet_mul`,
  `Matrix.quantumTraceRightPow`, `Matrix.quantumTraceLeftPow`,
  `Matrix.IsQuantumMatrix.quantumTraceRightPow_add_one`,
  `Matrix.IsQuantumMatrix.quantumTraceLeftPow_add_one`,
  `Matrix.IsQuantumMatrix.quantumTraceRightPow_eq_bivariateChebyshev_sub`,
  `Matrix.IsQuantumMatrix.quantumTraceLeftPow_eq_bivariateChebyshev_sub`.
* `\label{thm:main theorem2-2}`, `\label{eq:explicit hat a}`–`\label{eq:explicit hat d}` (`main.tex`
  lines 241–294, 443–449): `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_00_eq_right`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_00_eq_left`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_01_eq_right`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_01_eq_left`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_10_eq_right`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_10_eq_left`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_11_eq_right`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_11_eq_left`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_00`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_01`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_10`,
  `Matrix.IsQuantumMatrix.quantumAdjoint_pow_apply_11`.
-/

@[expose] public section

namespace Papers.arxiv_2112_15464

open _root_.Papers.arxiv_2112_15464.Polynomial.Chebyshev

namespace Matrix

private lemma ext_fin_two {α : Type*} {M N : Matrix (Fin 2) (Fin 2) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-! ### 1. Quantum Cayley–Hamilton identities and matrix Chebyshev power formulas -/

section QuantumPowers

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma mul_scalar_apply (N : Matrix (Fin 2) (Fin 2) A) (z : A) (i j : Fin 2) :
    (N * Matrix.scalar (Fin 2) z) i j = N i j * z := by
  fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma scalar_mul_apply (z : A) (N : Matrix (Fin 2) (Fin 2) A) (i j : Fin 2) :
    (Matrix.scalar (Fin 2) z * N) i j = z * N i j := by
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mul_quantumWeightPow_00 (N : Matrix (Fin 2) (Fin 2) A) (v : Rˣ) (k : ℤ) :
    (N * quantumWeightPow A v k) 0 0 = ((v ^ k : Rˣ) : R) • N 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mul_quantumWeightPow_01 (N : Matrix (Fin 2) (Fin 2) A) (v : Rˣ) (k : ℤ) :
    (N * quantumWeightPow A v k) 0 1 = ((v ^ (-k) : Rˣ) : R) • N 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mul_quantumWeightPow_10 (N : Matrix (Fin 2) (Fin 2) A) (v : Rˣ) (k : ℤ) :
    (N * quantumWeightPow A v k) 1 0 = ((v ^ k : Rˣ) : R) • N 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma mul_quantumWeightPow_11 (N : Matrix (Fin 2) (Fin 2) A) (v : Rˣ) (k : ℤ) :
    (N * quantumWeightPow A v k) 1 1 = ((v ^ (-k) : Rˣ) : R) • N 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma quantumWeightPow_mul_00 (v : Rˣ) (k : ℤ) (N : Matrix (Fin 2) (Fin 2) A) :
    (quantumWeightPow A v k * N) 0 0 = ((v ^ k : Rˣ) : R) • N 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma quantumWeightPow_mul_01 (v : Rˣ) (k : ℤ) (N : Matrix (Fin 2) (Fin 2) A) :
    (quantumWeightPow A v k * N) 0 1 = ((v ^ k : Rˣ) : R) • N 0 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma quantumWeightPow_mul_10 (v : Rˣ) (k : ℤ) (N : Matrix (Fin 2) (Fin 2) A) :
    (quantumWeightPow A v k * N) 1 0 = ((v ^ (-k) : Rˣ) : R) • N 1 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
private lemma quantumWeightPow_mul_11 (v : Rˣ) (k : ℤ) (N : Matrix (Fin 2) (Fin 2) A) :
    (quantumWeightPow A v k * N) 1 1 = ((v ^ (-k) : Rˣ) : R) • N 1 1 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma val_mul_self_eq_sq (v : Rˣ) : (v : R) * (v : R) = ((v ^ 2 : Rˣ) : R) := by
  rw [← Units.val_mul, ← sq]
private lemma val_inv_mul_self_eq_inv_sq (v : Rˣ) :
    ((v⁻¹ : Rˣ) : R) * ((v⁻¹ : Rˣ) : R) = (((v ^ 2)⁻¹ : Rˣ) : R) := by
  rw [← Units.val_mul, ← sq, inv_pow]
private lemma val_zpow_neg_two (v : Rˣ) : ((v ^ (-2 : ℤ) : Rˣ) : R) = (((v ^ 2)⁻¹ : Rˣ) : R) := by
  rw [zpow_neg]; rfl

namespace IsQuantumMatrix

variable {v : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}

/-- Right quantum Cayley–Hamilton identity $M^2 = M C^{-1} \tau - C^{-2} \delta$ for a
$v^2$-quantum matrix `M`. -/
theorem sq_eq_mul_quantumWeightPow_sub (hM : IsQuantumMatrix (v ^ 2) M) :
    M ^ 2 = M * quantumWeightPow A v (-1) * Matrix.scalar (Fin 2) (quantumTraceRight v M) -
      quantumWeightPow A v (-2) * Matrix.scalar (Fin 2) (quantumDet (v ^ 2) M) := by
  have hv_pos : ((v ^ (2 : ℤ) : Rˣ) : R) = ((v ^ 2 : Rˣ) : R) := rfl
  refine ext_fin_two ?_ ?_ ?_ ?_
  · rw [sq, Matrix.sub_apply, mul_scalar_apply, mul_scalar_apply, Matrix.mul_apply,
      Fin.sum_univ_two, mul_quantumWeightPow_00, quantumWeightPow_apply_00,
      quantumTraceRight_apply, quantumDet_def]
    simp only [zpow_neg_one, smul_mul_assoc, mul_add, mul_smul_comm, smul_sub, smul_smul, one_mul,
      val_zpow_neg_two, Units.mul_inv, val_inv_mul_self_eq_inv_sq, Units.inv_mul]; module
  · rw [sq, Matrix.sub_apply, mul_scalar_apply, mul_scalar_apply, Matrix.mul_apply,
      Fin.sum_univ_two, mul_quantumWeightPow_01, quantumWeightPow_apply_01,
      quantumTraceRight_apply, hM.mul_00_01]
    simp only [neg_neg, zpow_one, zero_mul, sub_zero, smul_mul_assoc, mul_add, mul_smul_comm,
      smul_smul, Units.inv_mul, val_mul_self_eq_sq]; module
  · rw [sq, Matrix.sub_apply, mul_scalar_apply, mul_scalar_apply, Matrix.mul_apply,
      Fin.sum_univ_two, mul_quantumWeightPow_10, quantumWeightPow_apply_10,
      quantumTraceRight_apply, hM.mul_11_10]
    simp only [zpow_neg_one, zero_mul, sub_zero, smul_mul_assoc, mul_add, mul_smul_comm, smul_smul,
      Units.mul_inv, val_inv_mul_self_eq_inv_sq]; module
  · rw [sq, Matrix.sub_apply, mul_scalar_apply, mul_scalar_apply, Matrix.mul_apply,
      Fin.sum_univ_two, mul_quantumWeightPow_11, quantumWeightPow_apply_11,
      quantumTraceRight_apply, hM.quantumDet_eq_d_mul_a_sub, ← hM.mul_01_10]
    simp only [neg_neg, zpow_one, smul_mul_assoc, mul_add, mul_smul_comm, smul_sub, smul_smul,
      one_mul, hv_pos, Units.inv_mul, val_mul_self_eq_sq, Units.mul_inv]; module

/-- Left quantum Cayley–Hamilton identity $M^2 = \tau' C M - \delta C^2$ for a $v^2$-quantum matrix
`M`. -/
theorem sq_eq_quantumTraceLeft_mul_sub (hM : IsQuantumMatrix (v ^ 2) M) :
    M ^ 2 = Matrix.scalar (Fin 2) (quantumTraceLeft v M) * (quantumWeight A v * M) -
      Matrix.scalar (Fin 2) (quantumDet (v ^ 2) M) * quantumWeightPow A v 2 := by
  have hv_pos : ((v ^ (2 : ℤ) : Rˣ) : R) = ((v ^ 2 : Rˣ) : R) := rfl
  refine ext_fin_two ?_ ?_ ?_ ?_
  · rw [sq, Matrix.sub_apply, scalar_mul_apply, scalar_mul_apply, quantumWeight_def,
      Matrix.mul_apply, Fin.sum_univ_two, quantumWeightPow_mul_00, quantumWeightPow_apply_00,
      quantumTraceLeft_apply, hM.quantumDet_eq_d_mul_a_sub]
    simp only [zpow_one, mul_smul_comm, add_mul, smul_mul_assoc, smul_add, smul_sub, smul_smul,
      mul_one, hv_pos, Units.mul_inv, val_mul_self_eq_sq]; module
  · rw [sq, Matrix.sub_apply, scalar_mul_apply, scalar_mul_apply, quantumWeight_def,
      Matrix.mul_apply, Fin.sum_univ_two, quantumWeightPow_mul_01, quantumWeightPow_apply_01,
      quantumTraceLeft_apply, hM.mul_01_11]
    simp only [zpow_one, mul_zero, sub_zero, mul_smul_comm, add_mul, smul_mul_assoc, smul_add,
      smul_smul, Units.mul_inv, val_mul_self_eq_sq]; module
  · rw [sq, Matrix.sub_apply, scalar_mul_apply, scalar_mul_apply, quantumWeight_def,
      Matrix.mul_apply, Fin.sum_univ_two, quantumWeightPow_mul_10, quantumWeightPow_apply_10,
      quantumTraceLeft_apply, hM.mul_10_00]
    simp only [zpow_neg_one, mul_zero, sub_zero, mul_smul_comm, add_mul, smul_mul_assoc, smul_add,
      smul_smul, Units.inv_mul, val_inv_mul_self_eq_inv_sq]; module
  · rw [sq, Matrix.sub_apply, scalar_mul_apply, scalar_mul_apply, quantumWeight_def,
      Matrix.mul_apply, Fin.sum_univ_two, quantumWeightPow_mul_11, quantumWeightPow_apply_11,
      quantumTraceLeft_apply, quantumDet_def, ← hM.mul_01_10]
    simp only [zpow_neg_one, mul_smul_comm, add_mul, smul_mul_assoc, smul_add, smul_sub, smul_smul,
      mul_one, val_zpow_neg_two, Units.inv_mul, val_inv_mul_self_eq_inv_sq]; module

private lemma pow_succ_eq_right (hM : IsQuantumMatrix (v ^ 2) M) (m : ℕ) :
    M ^ (m + 1) = M * quantumWeightPow A v (-(m : ℤ)) * Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) m) -
      quantumWeightPow A v (-(m : ℤ) - 1) * Matrix.scalar (Fin 2)
        (quantumDet (v ^ 2) M *
          bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set τ := quantumTraceRight v M; set δ := quantumDet (v ^ 2) M
    set fm := bivariateChebyshev τ δ m
    rw [pow_succ', ih, mul_sub]
    have h1 : M * (M * quantumWeightPow A v (-(m : ℤ)) * Matrix.scalar (Fin 2) fm) =
        M * quantumWeightPow A v (-((m + 1 : ℕ) : ℤ)) * Matrix.scalar (Fin 2) (τ * fm) -
          quantumWeightPow A v (-((m + 1 : ℕ) : ℤ) - 1) * Matrix.scalar (Fin 2) (δ * fm) := by
      rw [← mul_assoc M, ← mul_assoc M M, ← sq, hM.sq_eq_mul_quantumWeightPow_sub, sub_mul, sub_mul]
      simp only [mul_assoc]
      rw [← mul_assoc (Matrix.scalar (Fin 2) τ),
        (commute_quantumWeightPow_scalar v (-(m : ℤ)) τ).symm.eq,
        ← mul_assoc (Matrix.scalar (Fin 2) δ),
        (commute_quantumWeightPow_scalar v (-(m : ℤ)) δ).symm.eq]
      simp only [← mul_assoc (quantumWeightPow A v _), quantumWeightPow_add, mul_assoc,
        ← map_mul (Matrix.scalar (Fin 2))]
      rw [show (-1 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
        show (-2 : ℤ) + -(m : ℤ) = -((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring]
    rw [h1, show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl,
      bivariateChebyshev_add_one_left hM.commute_quantumDet_quantumTraceRight.symm m,
      map_sub (Matrix.scalar (Fin 2)), mul_sub]
    simp only [mul_assoc]; abel

/-- Right Chebyshev power formula for a $2 \times 2$ $v^2$-quantum matrix `M`: for $n \ge 1$,
$M^n = M C^{-n+1} f_{n-1}(\tau, \delta) - C^{-n} \delta f_{n-2}(\tau, \delta)$. -/
theorem pow_eq_right (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    M ^ n = M * quantumWeightPow A v (-(n : ℤ) + 1) * Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) -
      quantumWeightPow A v (-(n : ℤ)) * Matrix.scalar (Fin 2)
        (quantumDet (v ^ 2) M *
          bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) by push_cast; ring,
    show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
    show -((m + 1 : ℕ) : ℤ) = -(m : ℤ) - 1 by push_cast; ring,
    show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring]
  exact hM.pow_succ_eq_right m

private lemma pow_succ_eq_left (hM : IsQuantumMatrix (v ^ 2) M) (m : ℕ) :
    M ^ (m + 1) = Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) m) *
        (quantumWeightPow A v m * M) -
      Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1) *
          quantumDet (v ^ 2) M) * quantumWeightPow A v ((m : ℤ) + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set τ' := quantumTraceLeft v M; set δ := quantumDet (v ^ 2) M
    set fm := bivariateChebyshev τ' δ m
    rw [pow_succ, ih, sub_mul]
    have h1 : Matrix.scalar (Fin 2) fm * (quantumWeightPow A v m * M) * M =
        Matrix.scalar (Fin 2) (fm * τ') * (quantumWeightPow A v ((m + 1 : ℕ) : ℤ) * M) -
          Matrix.scalar (Fin 2) (fm * δ) * quantumWeightPow A v (((m + 1 : ℕ) : ℤ) + 1) := by
      rw [mul_assoc (Matrix.scalar (Fin 2) fm), mul_assoc (quantumWeightPow A v m), ← sq,
        hM.sq_eq_quantumTraceLeft_mul_sub, quantumWeight_def, mul_sub, mul_sub,
        ← mul_assoc (quantumWeightPow A v m) (Matrix.scalar (Fin 2) τ'),
        (commute_quantumWeightPow_scalar v m τ').eq,
        ← mul_assoc (quantumWeightPow A v m) (Matrix.scalar (Fin 2) δ),
        (commute_quantumWeightPow_scalar v m δ).eq,
        mul_assoc (Matrix.scalar (Fin 2) τ'), ← mul_assoc (quantumWeightPow A v m),
        quantumWeightPow_add, mul_assoc (Matrix.scalar (Fin 2) δ), quantumWeightPow_add,
        ← mul_assoc (Matrix.scalar (Fin 2) fm), ← mul_assoc (Matrix.scalar (Fin 2) fm),
        ← map_mul (Matrix.scalar (Fin 2)), ← map_mul (Matrix.scalar (Fin 2)),
        show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl,
        show (m : ℤ) + 2 = ((m + 1 : ℕ) : ℤ) + 1 by push_cast; ring]
    rw [h1, show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      ← (show (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) by push_cast; rfl),
      bivariateChebyshev_add_one_right hM.commute_quantumDet_quantumTraceLeft.symm m,
      map_sub (Matrix.scalar (Fin 2)), sub_mul]
    simp only [mul_assoc]; abel

/-- Left Chebyshev power formula for a $2 \times 2$ $v^2$-quantum matrix `M`: for $n \ge 1$,
$M^n = f_{n-1}(\tau', \delta) C^{n-1} M - f_{n-2}(\tau', \delta) \delta C^n$. -/
theorem pow_eq_left (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    M ^ n = Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) *
        (quantumWeightPow A v ((n : ℤ) - 1) * M) -
      Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2) *
          quantumDet (v ^ 2) M) * quantumWeightPow A v (n : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
    show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring,
    show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl]
  exact hM.pow_succ_eq_left m

/-! ### 2. Explicit entrywise Chebyshev formulas for $M^n$ -/

/-- Right Chebyshev formula for $(M^n)_{0,0}$ ($n \ge 1$) for a $v^2$-quantum matrix `M`. -/
theorem pow_apply_00_eq_right (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 0 0 = ((v ^ (-((n : ℤ) - 1)) : Rˣ) : R) •
        (M 0 0 * bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) -
      ((v ^ (-(n : ℤ)) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2)) := by
  rw [hM.pow_eq_right hn, Matrix.sub_apply, mul_scalar_apply, mul_scalar_apply,
    mul_quantumWeightPow_00, quantumWeightPow_apply_00, show -(n : ℤ) + 1 = -((n : ℤ) - 1) by ring,
    smul_mul_assoc, smul_mul_assoc, one_mul]
/-- Left Chebyshev formula for $(M^n)_{0,0}$ ($n \ge 1$) for a $v^2$-quantum matrix `M`. -/
theorem pow_apply_00_eq_left (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 0 0 = ((v ^ ((n : ℤ) - 1) : Rˣ) : R) •
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 0 0) -
      ((v ^ (n : ℤ) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2)) := by
  rw [hM.pow_eq_left hn, Matrix.sub_apply, scalar_mul_apply, scalar_mul_apply,
    quantumWeightPow_mul_00, quantumWeightPow_apply_00, mul_smul_comm, mul_smul_comm, mul_one,
    (Papers.arxiv_2112_15464.Commute.bivariateChebyshev_right
      hM.commute_quantumDet_quantumTraceLeft (Commute.refl _) ((n : ℤ) - 2)).eq]
/-- Right Chebyshev formula for $(M^n)_{0,1}$ for all $n \in \mathbb{N}$. -/
theorem pow_apply_01_eq_right (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 0 1 = ((v ^ ((n : ℤ) - 1) : Rˣ) : R) • (M 0 1 *
      bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_eq_right (Nat.succ_le_succ (Nat.zero_le m)), Matrix.sub_apply, mul_scalar_apply,
      mul_scalar_apply, mul_quantumWeightPow_01, quantumWeightPow_apply_01, zero_mul, sub_zero,
      show -(-(((m + 1 : ℕ) : ℤ)) + 1) = ((m + 1 : ℕ) : ℤ) - 1 by ring, smul_mul_assoc]
/-- Left Chebyshev formula for $(M^n)_{0,1}$ for all $n \in \mathbb{N}$. -/
theorem pow_apply_01_eq_left (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 0 1 = ((v ^ ((n : ℤ) - 1) : Rˣ) : R) •
      (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 0 1) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_eq_left (Nat.succ_le_succ (Nat.zero_le m)), Matrix.sub_apply, scalar_mul_apply,
      scalar_mul_apply, quantumWeightPow_mul_01, quantumWeightPow_apply_01, mul_zero, sub_zero,
      mul_smul_comm]
/-- Right Chebyshev formula for $(M^n)_{1,0}$ for all $n \in \mathbb{N}$. -/
theorem pow_apply_10_eq_right (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 1 0 = ((v ^ (-((n : ℤ) - 1)) : Rˣ) : R) • (M 1 0 *
      bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_eq_right (Nat.succ_le_succ (Nat.zero_le m)), Matrix.sub_apply, mul_scalar_apply,
      mul_scalar_apply, mul_quantumWeightPow_10, quantumWeightPow_apply_10, zero_mul, sub_zero,
      show -(((m + 1 : ℕ) : ℤ)) + 1 = -(((m + 1 : ℕ) : ℤ) - 1) by ring, smul_mul_assoc]
/-- Left Chebyshev formula for $(M^n)_{1,0}$ for all $n \in \mathbb{N}$. -/
theorem pow_apply_10_eq_left (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 1 0 = ((v ^ (-((n : ℤ) - 1)) : Rˣ) : R) •
      (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 1 0) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_eq_left (Nat.succ_le_succ (Nat.zero_le m)), Matrix.sub_apply, scalar_mul_apply,
      scalar_mul_apply, quantumWeightPow_mul_10, quantumWeightPow_apply_10, mul_zero, sub_zero,
      mul_smul_comm]
/-- Right Chebyshev formula for $(M^n)_{1,1}$ ($n \ge 1$) for a $v^2$-quantum matrix `M`. -/
theorem pow_apply_11_eq_right (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 1 1 = ((v ^ ((n : ℤ) - 1) : Rˣ) : R) •
        (M 1 1 * bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) -
      ((v ^ (n : ℤ) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2)) := by
  rw [hM.pow_eq_right hn, Matrix.sub_apply, mul_scalar_apply, mul_scalar_apply,
    mul_quantumWeightPow_11, quantumWeightPow_apply_11,
    show -(-(n : ℤ) + 1) = (n : ℤ) - 1 by ring, neg_neg, smul_mul_assoc, smul_mul_assoc, one_mul]
/-- Left Chebyshev formula for $(M^n)_{1,1}$ ($n \ge 1$) for a $v^2$-quantum matrix `M`. -/
theorem pow_apply_11_eq_left (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    (M ^ n) 1 1 = ((v ^ (-((n : ℤ) - 1)) : Rˣ) : R) •
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 1 1) -
      ((v ^ (-(n : ℤ)) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2)) := by
  rw [hM.pow_eq_left hn, Matrix.sub_apply, scalar_mul_apply, scalar_mul_apply,
    quantumWeightPow_mul_11, quantumWeightPow_apply_11, mul_smul_comm, mul_smul_comm, mul_one,
    (Papers.arxiv_2112_15464.Commute.bivariateChebyshev_right
      hM.commute_quantumDet_quantumTraceLeft (Commute.refl _) ((n : ℤ) - 2)).eq]

end IsQuantumMatrix

end QuantumPowers

/-! ### 3. Classical limit $v = 1$ over a commutative ring -/

section ClassicalLimit

variable {R : Type*} [CommRing R]

/-- At `v = 1`, every integer power of the weight matrix equals the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem quantumWeightPow_one_left (A : Type*) [Ring A] [Algebra R A] (k : ℤ) :
    quantumWeightPow A (1 : Rˣ) k = 1 :=
  ext_fin_two (by simp) (by simp) (by simp) (by simp)
/-- At `v = 1`, `quantumWeight A (1 : Rˣ)` equals the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem quantumWeight_one_left (A : Type*) [Ring A] [Algebra R A] :
    quantumWeight A (1 : Rˣ) = 1 := by rw [quantumWeight_def, quantumWeightPow_one_left]
/-- Every $2 \times 2$ matrix over a commutative ring `R` is a $1$-quantum matrix. -/
theorem isQuantumMatrix_one_left (M : Matrix (Fin 2) (Fin 2) R) : IsQuantumMatrix (1 : Rˣ) M := by
  rw [isQuantumMatrix_iff]; simp [mul_comm]
/-- At `q = 1` over a commutative ring `R`, `quantumDet (1 : Rˣ) M` equals `M.det`. -/
@[simp, grind =] theorem quantumDet_one_left (M : Matrix (Fin 2) (Fin 2) R) :
    quantumDet (1 : Rˣ) M = M.det := by rw [quantumDet_def, Matrix.det_fin_two]; simp
/-- At `v = 1` over a commutative ring `R`, `quantumTraceRight (1 : Rˣ) M` equals `M.trace`. -/
theorem quantumTraceRight_one_left (M : Matrix (Fin 2) (Fin 2) R) :
    quantumTraceRight (1 : Rˣ) M = M.trace := by
  rw [quantumTraceRight_apply]; simp [Matrix.trace, Fin.sum_univ_two]
/-- At `v = 1` over a commutative ring `R`, `quantumTraceLeft (1 : Rˣ) M` equals `M.trace`. -/
theorem quantumTraceLeft_one_left (M : Matrix (Fin 2) (Fin 2) R) :
    quantumTraceLeft (1 : Rˣ) M = M.trace := by
  rw [quantumTraceLeft_apply]; simp [Matrix.trace, Fin.sum_univ_two]

/-- Specializing `IsQuantumMatrix.pow_eq_right` to `v = 1` over a commutative ring `R` recovers the
classical Chebyshev formula of `Matrix.pow_fin_two_eq_smul_sub_smul_one`. -/
theorem pow_eq_right_one_left (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    M * quantumWeightPow R (1 : Rˣ) (-(n : ℤ) + 1) * Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceRight (1 : Rˣ) M)
          (quantumDet ((1 : Rˣ) ^ 2) M) ((n : ℤ) - 1)) -
      quantumWeightPow R (1 : Rˣ) (-(n : ℤ)) * Matrix.scalar (Fin 2)
        (quantumDet ((1 : Rˣ) ^ 2) M * bivariateChebyshev (quantumTraceRight (1 : Rˣ) M)
          (quantumDet ((1 : Rˣ) ^ 2) M) ((n : ℤ) - 2)) =
      bivariateChebyshev M.trace M.det ((n : ℤ) - 1) • M -
        (M.det * bivariateChebyshev M.trace M.det ((n : ℤ) - 2)) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hM1 : IsQuantumMatrix ((1 : Rˣ) ^ 2) M := by
    simpa only [one_pow] using isQuantumMatrix_one_left M
  rw [← hM1.pow_eq_right hn, pow_fin_two_eq_smul_sub_smul_one M hn]

/-- Specializing `IsQuantumMatrix.pow_eq_left` to `v = 1` over a commutative ring `R` recovers the
classical Chebyshev formula of `Matrix.pow_fin_two_eq_smul_sub_smul_one`. -/
theorem pow_eq_left_one_left (M : Matrix (Fin 2) (Fin 2) R) {n : ℕ} (hn : 1 ≤ n) :
    Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceLeft (1 : Rˣ) M)
          (quantumDet ((1 : Rˣ) ^ 2) M) ((n : ℤ) - 1)) *
        (quantumWeightPow R (1 : Rˣ) ((n : ℤ) - 1) * M) -
      Matrix.scalar (Fin 2)
        (bivariateChebyshev (quantumTraceLeft (1 : Rˣ) M)
          (quantumDet ((1 : Rˣ) ^ 2) M) ((n : ℤ) - 2) * quantumDet ((1 : Rˣ) ^ 2) M) *
        quantumWeightPow R (1 : Rˣ) (n : ℤ) =
      bivariateChebyshev M.trace M.det ((n : ℤ) - 1) • M -
        (M.det * bivariateChebyshev M.trace M.det ((n : ℤ) - 2)) •
          (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hM1 : IsQuantumMatrix ((1 : Rˣ) ^ 2) M := by
    simpa only [one_pow] using isQuantumMatrix_one_left M
  rw [← hM1.pow_eq_left hn, pow_fin_two_eq_smul_sub_smul_one M hn]

end ClassicalLimit

/-! ### 4. Alternative diagonal Chebyshev-difference formulas and $n = 0$ analysis -/

section AlternativeDiagonal

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma val_zpow_mul_val (v : Rˣ) (k : ℤ) :
    ((v ^ k : Rˣ) : R) * (v : R) = ((v ^ (k + 1) : Rˣ) : R) := by
  calc ((v ^ k : Rˣ) : R) * (v : R) = ((v ^ k * v ^ (1 : ℤ) : Rˣ) : R) := by simp
    _ = ((v ^ (k + 1) : Rˣ) : R) := by rw [← zpow_add]
private lemma val_zpow_mul_val_inv (v : Rˣ) (k : ℤ) :
    ((v ^ k : Rˣ) : R) * ((v⁻¹ : Rˣ) : R) = ((v ^ (k - 1) : Rˣ) : R) := by
  calc ((v ^ k : Rˣ) : R) * ((v⁻¹ : Rˣ) : R) = ((v ^ k * v ^ (-1 : ℤ) : Rˣ) : R) := by simp
    _ = ((v ^ (k - 1) : Rˣ) : R) := by rw [← zpow_add, sub_eq_add_neg]

namespace IsQuantumMatrix

variable {v : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}

/-- Right Chebyshev-difference formula for $(M^n)_{0,0}$ valid for all $n \in \mathbb{N}$. -/
theorem pow_apply_00_eq_chebyshev_sub_right (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 0 0 = ((v ^ (-(n : ℤ)) : Rˣ) : R) •
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) n -
      ((v ^ (-((n : ℤ) + 1)) : Rˣ) : R) • (M 1 1 *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_apply_00_eq_right (Nat.succ_le_succ (Nat.zero_le m)),
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl,
      bivariateChebyshev_add_one_left hM.commute_quantumDet_quantumTraceRight.symm m,
      quantumTraceRight_apply, add_mul, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_add,
      smul_smul, smul_smul, val_zpow_mul_val, val_zpow_mul_val_inv,
      show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring,
      show -((m : ℤ) + 1) - 1 = -((m : ℤ) + 1 + 1) by ring]; abel
/-- Left Chebyshev-difference formula for $(M^n)_{0,0}$ valid for all $n \in \mathbb{N}$. -/
theorem pow_apply_00_eq_chebyshev_sub_left (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 0 0 = ((v ^ (n : ℤ) : Rˣ) : R) •
        bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) n -
      ((v ^ ((n : ℤ) + 1) : Rˣ) : R) • (bivariateChebyshev (quantumTraceLeft v M)
        (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 1 1) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_apply_00_eq_left (Nat.succ_le_succ (Nat.zero_le m)),
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl,
      bivariateChebyshev_add_one_right hM.commute_quantumDet_quantumTraceLeft.symm m,
      ← (Papers.arxiv_2112_15464.Commute.bivariateChebyshev_right
        hM.commute_quantumDet_quantumTraceLeft (Commute.refl _) ((m : ℤ) - 1)).eq,
      quantumTraceLeft_apply, mul_add, mul_smul_comm, mul_smul_comm, smul_sub, smul_add, smul_smul,
      smul_smul, val_zpow_mul_val_inv, val_zpow_mul_val, show (m : ℤ) + 1 - 1 = (m : ℤ) by ring]
    abel
/-- Right Chebyshev-difference formula for $(M^n)_{1,1}$ valid for all $n \in \mathbb{N}$. -/
theorem pow_apply_11_eq_chebyshev_sub_right (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 1 1 = ((v ^ (n : ℤ) : Rˣ) : R) •
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) n -
      ((v ^ ((n : ℤ) + 1) : Rˣ) : R) • (M 0 0 *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 1)) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_apply_11_eq_right (Nat.succ_le_succ (Nat.zero_le m)),
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl,
      bivariateChebyshev_add_one_left hM.commute_quantumDet_quantumTraceRight.symm m,
      quantumTraceRight_apply, add_mul, smul_mul_assoc, smul_mul_assoc, smul_sub, smul_add,
      smul_smul, smul_smul, val_zpow_mul_val, val_zpow_mul_val_inv,
      show (m : ℤ) + 1 - 1 = (m : ℤ) by ring]; abel
/-- Left Chebyshev-difference formula for $(M^n)_{1,1}$ valid for all $n \in \mathbb{N}$. -/
theorem pow_apply_11_eq_chebyshev_sub_left (hM : IsQuantumMatrix (v ^ 2) M) (n : ℕ) :
    (M ^ n) 1 1 = ((v ^ (-(n : ℤ)) : Rˣ) : R) •
        bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) n -
      ((v ^ (-((n : ℤ) + 1)) : Rˣ) : R) • (bivariateChebyshev (quantumTraceLeft v M)
        (quantumDet (v ^ 2) M) ((n : ℤ) - 1) * M 0 0) := by
  rcases n with _ | m
  · simp
  · rw [hM.pow_apply_11_eq_left (Nat.succ_le_succ (Nat.zero_le m)),
      show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by push_cast; ring,
      show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; rfl,
      bivariateChebyshev_add_one_right hM.commute_quantumDet_quantumTraceLeft.symm m,
      ← (Papers.arxiv_2112_15464.Commute.bivariateChebyshev_right
        hM.commute_quantumDet_quantumTraceLeft (Commute.refl _) ((m : ℤ) - 1)).eq,
      quantumTraceLeft_apply, mul_add, mul_smul_comm, mul_smul_comm, smul_sub, smul_add, smul_smul,
      smul_smul, val_zpow_mul_val_inv, val_zpow_mul_val,
      show -((m : ℤ) + 1) - 1 = -((m : ℤ) + 1 + 1) by ring,
      show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring]; abel

end IsQuantumMatrix

/-- When `quantumDet (v ^ 2) M` is represented by a two-sided unit `u : Aˣ`, setting $f_{-2}$ to
$-u^{-1}$ via backward recurrence makes the $n = 0$ diagonal Chebyshev formula hold. -/
theorem pow_zero_apply_00_eq_of_unit_quantumDet (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) (u : Aˣ)
    (hu : (u : A) = quantumDet (v ^ 2) M) :
    (M ^ 0) 0 0 =
      (v : R) • (M 0 0 * bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) (-1)) -
        quantumDet (v ^ 2) M * (-((u⁻¹ : Aˣ) : A)) := by
  rw [← hu]; simp

end AlternativeDiagonal

/-! ### 5. Higher twisted traces $\tau_n$ and $\tau'_n$ -/

section HigherTwistedTraces

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Higher right twisted trace $\tau_n = \mathrm{tr}(M^n C^n)$ of a $2 \times 2$ matrix `M`. -/
def quantumTraceRightPow (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) (n : ℕ) : A :=
  (M ^ n * quantumWeightPow A v n).trace
/-- Equational definition of `Matrix.quantumTraceRightPow`. -/
theorem quantumTraceRightPow_def (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) (n : ℕ) :
    quantumTraceRightPow v M n = (M ^ n * quantumWeightPow A v n).trace := rfl
/-- Higher left twisted trace $\tau'_n = \mathrm{tr}(C^{-n} M^n)$ of a $2 \times 2$ matrix `M`. -/
def quantumTraceLeftPow (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) (n : ℕ) : A :=
  (quantumWeightPow A v (-(n : ℤ)) * M ^ n).trace
/-- Equational definition of `Matrix.quantumTraceLeftPow`. -/
theorem quantumTraceLeftPow_def (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) (n : ℕ) :
    quantumTraceLeftPow v M n = (quantumWeightPow A v (-(n : ℤ)) * M ^ n).trace := rfl
/-- Explicit diagonal expansion $\tau_n = v^n (M^n)_{0,0} + v^{-n} (M^n)_{1,1}$. -/
@[simp, grind =] theorem quantumTraceRightPow_apply (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A)
    (n : ℕ) : quantumTraceRightPow v M n =
      ((v ^ (n : ℤ) : Rˣ) : R) • (M ^ n) 0 0 + ((v ^ (-(n : ℤ)) : Rˣ) : R) • (M ^ n) 1 1 := by
  rw [quantumTraceRightPow_def]; simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
/-- Explicit diagonal expansion $\tau'_n = v^{-n} (M^n)_{0,0} + v^n (M^n)_{1,1}$. -/
@[simp, grind =] theorem quantumTraceLeftPow_apply (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A)
    (n : ℕ) : quantumTraceLeftPow v M n =
      ((v ^ (-(n : ℤ)) : Rˣ) : R) • (M ^ n) 0 0 + ((v ^ (n : ℤ) : Rˣ) : R) • (M ^ n) 1 1 := by
  rw [quantumTraceLeftPow_def]; simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]
/-- Evaluation of `Matrix.quantumTraceRightPow` at $n = 0$. -/
@[simp high, grind =] theorem quantumTraceRightPow_zero (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceRightPow v M 0 = 2 := by rw [quantumTraceRightPow_apply]; simp [one_add_one_eq_two]
/-- Evaluation of `Matrix.quantumTraceRightPow` at $n = 1$. -/
@[simp high, grind =] theorem quantumTraceRightPow_one (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceRightPow v M 1 = quantumTraceRight v M := by
  rw [quantumTraceRightPow_def, quantumTraceRight_def, pow_one, Nat.cast_one, quantumWeightPow_one]
/-- Evaluation of `Matrix.quantumTraceLeftPow` at $n = 0$. -/
@[simp high, grind =] theorem quantumTraceLeftPow_zero (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceLeftPow v M 0 = 2 := by rw [quantumTraceLeftPow_apply]; simp [one_add_one_eq_two]
/-- Evaluation of `Matrix.quantumTraceLeftPow` at $n = 1$. -/
@[simp high, grind =] theorem quantumTraceLeftPow_one (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceLeftPow v M 1 = quantumTraceLeft v M := by
  rw [quantumTraceLeftPow_def, quantumTraceLeft_def, pow_one, Nat.cast_one]

private lemma trace_mul_scalar (N : Matrix (Fin 2) (Fin 2) A) (z : A) :
    (N * Matrix.scalar (Fin 2) z).trace = N.trace * z := by
  simp [Matrix.trace, Fin.sum_univ_two, add_mul]

namespace IsQuantumMatrix

variable {v : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}

/-- Exact Chebyshev closed form $\tau_n = f_n(\tau, \delta) - \delta f_{n-2}(\tau, \delta)$ for
$n \ge 1$. -/
theorem quantumTraceRightPow_eq_bivariateChebyshev_sub (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ}
    (hn : 1 ≤ n) : quantumTraceRightPow v M n =
      bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) n -
        quantumDet (v ^ 2) M *
          bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2) := by
  rw [quantumTraceRightPow_apply, hM.pow_apply_00_eq_chebyshev_sub_right n,
    hM.pow_apply_11_eq_right hn, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    ← zpow_add, ← zpow_add, show (n : ℤ) + -(n : ℤ) = 0 by ring,
    show (n : ℤ) + -((n : ℤ) + 1) = -1 by ring, show -(n : ℤ) + ((n : ℤ) - 1) = -1 by ring,
    show -(n : ℤ) + (n : ℤ) = 0 by ring, zpow_zero, Units.val_one, one_smul, one_smul]; abel

/-- Exact Chebyshev closed form $\tau'_n = f_n(\tau', \delta) - \delta f_{n-2}(\tau', \delta)$ for
$n \ge 1$. -/
theorem quantumTraceLeftPow_eq_bivariateChebyshev_sub (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ}
    (hn : 1 ≤ n) : quantumTraceLeftPow v M n =
      bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) n -
        quantumDet (v ^ 2) M *
          bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((n : ℤ) - 2) := by
  rw [quantumTraceLeftPow_apply, hM.pow_apply_00_eq_chebyshev_sub_left n,
    hM.pow_apply_11_eq_left hn, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul,
    ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
    ← zpow_add, ← zpow_add, show -(n : ℤ) + (n : ℤ) = 0 by ring,
    show -(n : ℤ) + ((n : ℤ) + 1) = 1 by ring, show (n : ℤ) + -((n : ℤ) - 1) = 1 by ring,
    show (n : ℤ) + -(n : ℤ) = 0 by ring, zpow_zero, Units.val_one, one_smul, one_smul]; abel

/-- Three-term recurrence $\tau_{n+1} = \tau_n \tau - \tau_{n-1} \delta$ ($n \ge 1$). -/
theorem quantumTraceRightPow_add_one (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    quantumTraceRightPow v M (n + 1) =
      quantumTraceRightPow v M n * quantumTraceRight v M -
        quantumTraceRightPow v M (n - 1) * quantumDet (v ^ 2) M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel m 1, quantumTraceRightPow_def, quantumTraceRightPow_def,
    quantumTraceRightPow_def]
  have hmat : M ^ (m + 1 + 1) * quantumWeightPow A v (m + 1 + 1 : ℕ) =
      M ^ (m + 1) * quantumWeightPow A v (m + 1 : ℕ) *
        Matrix.scalar (Fin 2) (quantumTraceRight v M) -
      M ^ m * quantumWeightPow A v m * Matrix.scalar (Fin 2) (quantumDet (v ^ 2) M) := by
    rw [show M ^ (m + 1 + 1) = M ^ m * M ^ 2 by rw [add_assoc, pow_add],
      hM.sq_eq_mul_quantumWeightPow_sub, mul_sub, sub_mul]
    simp only [mul_assoc]
    rw [(commute_quantumWeightPow_scalar v (m + 1 + 1 : ℕ) (quantumTraceRight v M)).symm.eq,
      (commute_quantumWeightPow_scalar v (m + 1 + 1 : ℕ) (quantumDet (v ^ 2) M)).symm.eq,
      ← mul_assoc (quantumWeightPow A v (-1)), ← mul_assoc (quantumWeightPow A v (-2)),
      quantumWeightPow_add, quantumWeightPow_add, ← mul_assoc (M ^ m) M, ← pow_succ,
      show (-1 : ℤ) + ((m + 1 + 1 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring,
      show (-2 : ℤ) + ((m + 1 + 1 : ℕ) : ℤ) = (m : ℤ) by push_cast; ring]
  rw [hmat, Matrix.trace_sub, trace_mul_scalar, trace_mul_scalar]

/-- Three-term recurrence $\tau'_{n+1} = \tau'_n \tau' - \tau'_{n-1} \delta$ ($n \ge 1$). -/
theorem quantumTraceLeftPow_add_one (hM : IsQuantumMatrix (v ^ 2) M) {n : ℕ} (hn : 1 ≤ n) :
    quantumTraceLeftPow v M (n + 1) =
      quantumTraceLeftPow v M n * quantumTraceLeft v M -
        quantumTraceLeftPow v M (n - 1) * quantumDet (v ^ 2) M := by
  rcases eq_or_lt_of_le hn with rfl | hgt
  · rw [hM.quantumTraceLeftPow_eq_bivariateChebyshev_sub (by decide : 1 ≤ 2),
      quantumTraceLeftPow_one, Nat.sub_self, quantumTraceLeftPow_zero,
      show ((2 : ℕ) : ℤ) - 2 = 0 by decide, Nat.cast_ofNat, bivariateChebyshev_two,
      bivariateChebyshev_zero, mul_one, sq, two_mul, sub_sub]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hgt)
    have hsub : k + 2 - 1 = k + 1 := rfl
    rw [hsub, hM.quantumTraceLeftPow_eq_bivariateChebyshev_sub (by omega : 1 ≤ k + 2 + 1),
      hM.quantumTraceLeftPow_eq_bivariateChebyshev_sub (by omega : 1 ≤ k + 2),
      hM.quantumTraceLeftPow_eq_bivariateChebyshev_sub (by omega : 1 ≤ k + 1)]
    set τ' := quantumTraceLeft v M; set δ := quantumDet (v ^ 2) M
    have hc : Commute τ' δ := hM.commute_quantumDet_quantumTraceLeft.symm
    rw [show ((k + 2 + 1 : ℕ) : ℤ) - 2 = (k : ℤ) + 1 by push_cast; ring,
      Nat.cast_succ (k + 2), show ((k + 2 : ℕ) : ℤ) - 2 = (k : ℤ) by push_cast; ring,
      show ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 by push_cast; ring,
      bivariateChebyshev_add_one_right hc (k + 2), bivariateChebyshev_add_one_right hc k,
      show ((k + 2 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      mul_sub, sub_mul, sub_mul, mul_assoc, mul_assoc]; abel

end IsQuantumMatrix

end HigherTwistedTraces

/-! ### 6. Explicit Chebyshev and square-root-free power formulas for `quantumAdjoint` -/

section QuantumAdjointPowers

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

namespace IsQuantumMatrix

section WithSqrt

variable {v : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}

private lemma quantumAdjoint_v_sq (hM : IsQuantumMatrix (v ^ 2) M) :
    IsQuantumMatrix (v⁻¹ ^ 2) (Matrix.quantumAdjoint (v ^ 2) M) := by
  rw [inv_pow]; exact hM.quantumAdjoint
private lemma quantumDet_quantumAdjoint_v_sq (hM : IsQuantumMatrix (v ^ 2) M) :
    quantumDet (v⁻¹ ^ 2) (Matrix.quantumAdjoint (v ^ 2) M) = quantumDet (v ^ 2) M := by
  rw [inv_pow]; exact hM.quantumDet_quantumAdjoint

/-- Right Chebyshev formula for $(\hat{M}^m)_{0,0}$ ($m \ge 1$) for a $v^2$-quantum matrix `M`. -/
theorem quantumAdjoint_pow_apply_00_eq_right (hM : IsQuantumMatrix (v ^ 2) M) {m : ℕ}
    (hm : 1 ≤ m) : (Matrix.quantumAdjoint (v ^ 2) M ^ m) 0 0 =
      ((v ^ ((m : ℤ) - 1) : Rˣ) : R) • (Matrix.quantumAdjoint (v ^ 2) M 0 0 *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) -
      ((v ^ (m : ℤ) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 2)) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_00_eq_right hm, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceRight_quantumAdjoint, inv_zpow', inv_zpow', neg_neg, neg_neg]
/-- Left Chebyshev formula for $(\hat{M}^m)_{0,0}$ ($m \ge 1$) for a $v^2$-quantum matrix `M`. -/
theorem quantumAdjoint_pow_apply_00_eq_left (hM : IsQuantumMatrix (v ^ 2) M) {m : ℕ}
    (hm : 1 ≤ m) : (Matrix.quantumAdjoint (v ^ 2) M ^ m) 0 0 =
      ((v ^ (-((m : ℤ) - 1)) : Rˣ) : R) •
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1) *
          Matrix.quantumAdjoint (v ^ 2) M 0 0) -
      ((v ^ (-(m : ℤ)) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 2)) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_00_eq_left hm, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceLeft_quantumAdjoint, inv_zpow', inv_zpow']
/-- Right Chebyshev formula for $(\hat{M}^m)_{0,1}$ valid for all $m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_01_eq_right (hM : IsQuantumMatrix (v ^ 2) M) (m : ℕ) :
    (Matrix.quantumAdjoint (v ^ 2) M ^ m) 0 1 = ((v ^ (-((m : ℤ) - 1)) : Rˣ) : R) •
      (Matrix.quantumAdjoint (v ^ 2) M 0 1 *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_01_eq_right m, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceRight_quantumAdjoint, inv_zpow']
/-- Left Chebyshev formula for $(\hat{M}^m)_{0,1}$ valid for all $m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_01_eq_left (hM : IsQuantumMatrix (v ^ 2) M) (m : ℕ) :
    (Matrix.quantumAdjoint (v ^ 2) M ^ m) 0 1 = ((v ^ (-((m : ℤ) - 1)) : Rˣ) : R) •
      (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1) *
        Matrix.quantumAdjoint (v ^ 2) M 0 1) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_01_eq_left m, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceLeft_quantumAdjoint, inv_zpow']
/-- Right Chebyshev formula for $(\hat{M}^m)_{1,0}$ valid for all $m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_10_eq_right (hM : IsQuantumMatrix (v ^ 2) M) (m : ℕ) :
    (Matrix.quantumAdjoint (v ^ 2) M ^ m) 1 0 = ((v ^ ((m : ℤ) - 1) : Rˣ) : R) •
      (Matrix.quantumAdjoint (v ^ 2) M 1 0 *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_10_eq_right m, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceRight_quantumAdjoint, inv_zpow', neg_neg]
/-- Left Chebyshev formula for $(\hat{M}^m)_{1,0}$ valid for all $m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_10_eq_left (hM : IsQuantumMatrix (v ^ 2) M) (m : ℕ) :
    (Matrix.quantumAdjoint (v ^ 2) M ^ m) 1 0 = ((v ^ ((m : ℤ) - 1) : Rˣ) : R) •
      (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1) *
        Matrix.quantumAdjoint (v ^ 2) M 1 0) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_10_eq_left m, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceLeft_quantumAdjoint, inv_zpow', neg_neg]
/-- Right Chebyshev formula for $(\hat{M}^m)_{1,1}$ ($m \ge 1$) for a $v^2$-quantum matrix `M`. -/
theorem quantumAdjoint_pow_apply_11_eq_right (hM : IsQuantumMatrix (v ^ 2) M) {m : ℕ}
    (hm : 1 ≤ m) : (Matrix.quantumAdjoint (v ^ 2) M ^ m) 1 1 =
      ((v ^ (-((m : ℤ) - 1)) : Rˣ) : R) • (Matrix.quantumAdjoint (v ^ 2) M 1 1 *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1)) -
      ((v ^ (-(m : ℤ)) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceRight v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 2)) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_11_eq_right hm, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceRight_quantumAdjoint, inv_zpow', inv_zpow']
/-- Left Chebyshev formula for $(\hat{M}^m)_{1,1}$ ($m \ge 1$) for a $v^2$-quantum matrix `M`, with
positive exponents $v^{m-1}$ and $v^m$ obtained from $v \mapsto v^{-1}$. -/
theorem quantumAdjoint_pow_apply_11_eq_left (hM : IsQuantumMatrix (v ^ 2) M) {m : ℕ}
    (hm : 1 ≤ m) : (Matrix.quantumAdjoint (v ^ 2) M ^ m) 1 1 =
      ((v ^ ((m : ℤ) - 1) : Rˣ) : R) •
        (bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 1) *
          Matrix.quantumAdjoint (v ^ 2) M 1 1) -
      ((v ^ (m : ℤ) : Rˣ) : R) • (quantumDet (v ^ 2) M *
        bivariateChebyshev (quantumTraceLeft v M) (quantumDet (v ^ 2) M) ((m : ℤ) - 2)) := by
  rw [hM.quantumAdjoint_v_sq.pow_apply_11_eq_left hm, hM.quantumDet_quantumAdjoint_v_sq,
    quantumTraceLeft_quantumAdjoint, inv_zpow', inv_zpow', neg_neg, neg_neg]

private lemma quantumAdjoint_pow_v_sq (hM : IsQuantumMatrix (v ^ 2) M) (m : ℕ) :
    Matrix.quantumAdjoint (v ^ 2) M ^ m = Matrix.quantumAdjoint ((v ^ 2) ^ m) (M ^ m) := by
  rcases m with _ | k
  · simp
  · have hm : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    refine ext_fin_two ?_ ?_ ?_ ?_
    · rw [hM.quantumAdjoint_pow_apply_00_eq_right hm, quantumAdjoint_apply_00,
        quantumAdjoint_apply_00, hM.pow_apply_11_eq_right hm]
    · rw [hM.quantumAdjoint_pow_apply_01_eq_right (k + 1), quantumAdjoint_apply_01,
        quantumAdjoint_apply_01, hM.pow_apply_01_eq_right (k + 1), neg_mul, smul_mul_assoc,
        smul_neg, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
      have hu : v ^ (-(((k + 1 : ℕ) : ℤ) - 1)) * (v ^ 2)⁻¹ =
          ((v ^ 2) ^ (k + 1))⁻¹ * v ^ (((k + 1 : ℕ) : ℤ) - 1) := by
        rw [← pow_mul, ← zpow_natCast v 2, ← zpow_natCast v (2 * (k + 1)), ← zpow_neg_one,
          ← zpow_neg_one, ← zpow_mul, ← zpow_mul, ← zpow_add, ← zpow_add]
        congr 1; push_cast; ring
      rw [hu]
    · rw [hM.quantumAdjoint_pow_apply_10_eq_right (k + 1), quantumAdjoint_apply_10,
        quantumAdjoint_apply_10, hM.pow_apply_10_eq_right (k + 1), neg_mul, smul_mul_assoc,
        smul_neg, smul_smul, smul_smul, ← Units.val_mul, ← Units.val_mul]
      have hu : v ^ (((k + 1 : ℕ) : ℤ) - 1) * v ^ 2 =
          (v ^ 2) ^ (k + 1) * v ^ (-(((k + 1 : ℕ) : ℤ) - 1)) := by
        rw [← pow_mul, ← zpow_natCast v 2, ← zpow_natCast v (2 * (k + 1)), ← zpow_add, ← zpow_add]
        congr 1; push_cast; ring
      rw [hu]
    · rw [hM.quantumAdjoint_pow_apply_11_eq_right hm, quantumAdjoint_apply_11,
        quantumAdjoint_apply_11, hM.pow_apply_00_eq_right hm]

end WithSqrt

private lemma map_pow_ringHom {B : Type*} [Ring B] (f : A →+* B) (N : Matrix (Fin 2) (Fin 2) A)
    (m : ℕ) : (N.map f) ^ m = (N ^ m).map f := by
  induction m with
  | zero => exact ext_fin_two (by simp) (by simp) (by simp) (by simp)
  | succ m ih => rw [pow_succ, ih, pow_succ]; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma quantumAdjoint_pow_map_inlRingHom (q : Rˣ) (N : Matrix (Fin 2) (Fin 2) A) (m : ℕ) :
    Matrix.quantumAdjoint (QuantumSqrtExt.inlUnit q ^ m) (N.map (QuantumSqrtExt.inlRingHom q A)) =
      (Matrix.quantumAdjoint (q ^ m) N).map (QuantumSqrtExt.inlRingHom q A) := by
  refine ext_fin_two (by simp) ?_ ?_ (by simp)
  · rw [quantumAdjoint_apply_01, Matrix.map_apply, Matrix.map_apply, quantumAdjoint_apply_01,
      map_neg, show ((q ^ m)⁻¹ : Rˣ) = q ^ (-(m : ℤ)) by rw [zpow_neg, zpow_natCast],
      show ((QuantumSqrtExt.inlUnit q ^ m)⁻¹ : (QuantumSqrtExt q R)ˣ) =
        QuantumSqrtExt.inlUnit q ^ (-(m : ℤ)) by rw [zpow_neg, zpow_natCast],
      QuantumSqrtExt.inlRingHom_zpow_smul]
  · rw [quantumAdjoint_apply_10, Matrix.map_apply, Matrix.map_apply, quantumAdjoint_apply_10,
      map_neg, (zpow_natCast q m).symm, (zpow_natCast (QuantumSqrtExt.inlUnit q) m).symm,
      QuantumSqrtExt.inlRingHom_zpow_smul]

/-- Square-root-free power identity for `Matrix.quantumAdjoint`: for every unit `q : Rˣ`, every
$q$-quantum matrix `M`, and every $m \in \mathbb{N}$, $(\hat{M}_q)^m = \widehat{(M^m)}_{q^m}$. -/
theorem quantumAdjoint_pow {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A} (hM : IsQuantumMatrix q M)
    (m : ℕ) : Matrix.quantumAdjoint q M ^ m = Matrix.quantumAdjoint (q ^ m) (M ^ m) := by
  have hExt := hM.map_quantumSqrtExt.quantumAdjoint_pow_v_sq m
  rw [Matrix.quantumAdjoint_map_quantumSqrtExt, map_pow_ringHom, map_pow_ringHom,
    QuantumSqrtExt.sqrtUnit_sq, quantumAdjoint_pow_map_inlRingHom] at hExt
  ext i j
  exact QuantumSqrtExt.inlRingHom_injective (q := q) (by simpa using congrArg (fun N ↦ N i j) hExt)
/-- Entry `(0, 0)` of `quantumAdjoint q M ^ m` equals `(M ^ m) 1 1` for all $m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_00 {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsQuantumMatrix q M) (m : ℕ) : (Matrix.quantumAdjoint q M ^ m) 0 0 = (M ^ m) 1 1 := by
  rw [hM.quantumAdjoint_pow m, quantumAdjoint_apply_00]
/-- Entry `(0, 1)` of `quantumAdjoint q M ^ m` equals $-q^{-m} (M^m)_{0,1}$ for all
$m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_01 {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsQuantumMatrix q M) (m : ℕ) :
    (Matrix.quantumAdjoint q M ^ m) 0 1 = -(((q ^ (-(m : ℤ)) : Rˣ) : R) • (M ^ m) 0 1) := by
  rw [hM.quantumAdjoint_pow m, quantumAdjoint_apply_01, zpow_neg, zpow_natCast]
/-- Entry `(1, 0)` of `quantumAdjoint q M ^ m` equals $-q^m (M^m)_{1,0}$ for all
$m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_10 {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsQuantumMatrix q M) (m : ℕ) :
    (Matrix.quantumAdjoint q M ^ m) 1 0 = -(((q ^ (m : ℤ) : Rˣ) : R) • (M ^ m) 1 0) := by
  rw [hM.quantumAdjoint_pow m, quantumAdjoint_apply_10, zpow_natCast]
/-- Entry `(1, 1)` of `quantumAdjoint q M ^ m` equals `(M ^ m) 0 0` for all $m \in \mathbb{N}$. -/
theorem quantumAdjoint_pow_apply_11 {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsQuantumMatrix q M) (m : ℕ) : (Matrix.quantumAdjoint q M ^ m) 1 1 = (M ^ m) 0 0 := by
  rw [hM.quantumAdjoint_pow m, quantumAdjoint_apply_11]

end IsQuantumMatrix

end QuantumAdjointPowers

end Matrix

/-! ### 7. Concrete counterexamples on `QuantumMatrixTwo` and `QuantumTorus` -/

namespace QuantumMatrixTwo

open _root_.QuantumMatrixTwo

/-- Over `QuantumMatrixTwo ℚ (QuantumTorus.twoUnit ^ 2)` at $q = 4$ ($v = 2$), there exists no
element `z` satisfying $(M^0)_{0,0} = v M_{0,0} f_{-1}(\tau, \delta) - \delta z$ for
`M = QuantumMatrixTwo.genMatrix (QuantumTorus.twoUnit ^ 2)`. -/
theorem not_exists_pow_zero_apply_00_eq_sub_qDet_mul :
    ¬ ∃ z : QuantumMatrixTwo ℚ (QuantumTorus.twoUnit ^ 2),
        (genMatrix (QuantumTorus.twoUnit ^ 2) ^ 0) 0 0 =
          (QuantumTorus.twoUnit : ℚ) • (genMatrix (QuantumTorus.twoUnit ^ 2) 0 0 *
            bivariateChebyshev (Matrix.quantumTraceRight QuantumTorus.twoUnit
              (genMatrix (QuantumTorus.twoUnit ^ 2)))
              (Matrix.quantumDet (QuantumTorus.twoUnit ^ 2)
                (genMatrix (QuantumTorus.twoUnit ^ 2))) (-1)) -
            Matrix.quantumDet (QuantumTorus.twoUnit ^ 2)
              (genMatrix (QuantumTorus.twoUnit ^ 2)) * z := by
  rintro ⟨z, hz⟩
  simp only [pow_zero, Matrix.one_apply_eq, bivariateChebyshev_neg_one, mul_zero, smul_zero,
    zero_sub, quantumDet_genMatrix] at hz
  have h0 : IsQuantumMatrixQuadruple (QuantumTorus.twoUnit ^ 2) (0 : ℚ) 0 0 0 :=
    ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
  have hφ := congrArg (lift (0 : ℚ) 0 0 0 h0) hz
  rw [map_one, map_neg, map_mul, lift_qDet h0] at hφ
  norm_num at hφ

end QuantumMatrixTwo

namespace QuantumTorus

open _root_.QuantumTorus

/-- At $n = 2$ on `QuantumTorus.witnessQuantumMatrix` ($k = \mathbb{Q}$, $q = 4$, $v = 2$,
$\delta = 1$), $\tau_2 = \mathrm{tr}(M^2 C^2)$ does not equal $f_2(\tau, \delta)$. -/
theorem quantumTraceRightPow_two_ne_bivariateChebyshev :
    Matrix.quantumTraceRightPow twoUnit witnessQuantumMatrix 2 ≠
      bivariateChebyshev (Matrix.quantumTraceRight twoUnit witnessQuantumMatrix)
        (Matrix.quantumDet (twoUnit ^ 2) witnessQuantumMatrix) 2 := by
  rw [isQuantumMatrix_witnessQuantumMatrix.quantumTraceRightPow_eq_bivariateChebyshev_sub
    (by decide : 1 ≤ 2), show ((2 : ℕ) : ℤ) - 2 = 0 by decide, bivariateChebyshev_zero,
    quantumDet_witnessQuantumMatrix, mul_one]
  exact fun h ↦ one_ne_zero (sub_eq_self.mp h)

/-- At $n = 2$ on `QuantumTorus.witnessQuantumMatrix` ($k = \mathbb{Q}$, $q = 4$, $v = 2$,
$\delta = 1$), $\tau'_2 = \mathrm{tr}(C^{-2} M^2)$ does not equal $f_2(\tau', \delta)$. -/
theorem quantumTraceLeftPow_two_ne_bivariateChebyshev :
    Matrix.quantumTraceLeftPow twoUnit witnessQuantumMatrix 2 ≠
      bivariateChebyshev (Matrix.quantumTraceLeft twoUnit witnessQuantumMatrix)
        (Matrix.quantumDet (twoUnit ^ 2) witnessQuantumMatrix) 2 := by
  rw [isQuantumMatrix_witnessQuantumMatrix.quantumTraceLeftPow_eq_bivariateChebyshev_sub
    (by decide : 1 ≤ 2), show ((2 : ℕ) : ℤ) - 2 = 0 by decide, bivariateChebyshev_zero,
    quantumDet_witnessQuantumMatrix, mul_one]
  exact fun h ↦ one_ne_zero (sub_eq_self.mp h)

/-- At $n = 1$ on `QuantumTorus.witnessQuantumMatrix`, `Matrix.quantumTraceRightPow` does not equal
$v (M^1)_{0,0} + v^{-1} (M^1)_{0,1}$ (with off-diagonal $(0, 1)$ replacing diagonal $(1, 1)$). -/
theorem quantumTraceRightPow_one_ne_offDiag_sum :
    Matrix.quantumTraceRightPow twoUnit witnessQuantumMatrix 1 ≠
      (twoUnit : ℚ) • (witnessQuantumMatrix ^ 1) 0 0 +
        ((twoUnit⁻¹ : ℚˣ) : ℚ) • (witnessQuantumMatrix ^ 1) 0 1 := by
  intro h
  have hc := congrArg (coeff 0 (-2)) h
  have hinv : ((twoUnit⁻¹ : ℚˣ) : ℚ) = (2 : ℚ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, val_twoUnit]
  simp only [Matrix.quantumTraceRightPow_one, Matrix.quantumTraceRight_apply, pow_one,
    witnessQuantumMatrix_00, witnessQuantumMatrix_01, witnessQuantumMatrix_11, val_twoUnit, hinv,
    smul_zero, add_zero, map_add, map_smul, coeff_basis, smul_eq_mul] at hc
  norm_num at hc

/-- At $m = 2$ on `QuantumTorus.witnessQuantumMatrix` ($k = \mathbb{Q}$, $q = 4$, $v = 2$,
$\delta = 1$), $(\hat{M}^2)_{1,1}$ does not equal the unflipped negative-exponent expression
$v^{-(2-1)} f_1(\tau', \delta) \hat{M}_{1,1} - v^{-2} \delta f_0(\tau', \delta)$. -/
theorem quantumAdjoint_pow_two_apply_11_ne_neg_exp_left :
    (Matrix.quantumAdjoint (twoUnit ^ 2) witnessQuantumMatrix ^ 2) 1 1 ≠
      ((twoUnit ^ (-((2 : ℤ) - 1)) : ℚˣ) : ℚ) •
          (bivariateChebyshev (Matrix.quantumTraceLeft twoUnit witnessQuantumMatrix)
            (Matrix.quantumDet (twoUnit ^ 2) witnessQuantumMatrix) ((2 : ℤ) - 1) *
            Matrix.quantumAdjoint (twoUnit ^ 2) witnessQuantumMatrix 1 1) -
        ((twoUnit ^ (-(2 : ℤ)) : ℚˣ) : ℚ) •
          (Matrix.quantumDet (twoUnit ^ 2) witnessQuantumMatrix *
            bivariateChebyshev (Matrix.quantumTraceLeft twoUnit witnessQuantumMatrix)
              (Matrix.quantumDet (twoUnit ^ 2) witnessQuantumMatrix) ((2 : ℤ) - 2)) := by
  intro h
  rw [isQuantumMatrix_witnessQuantumMatrix.quantumAdjoint_pow_apply_11 2, sq,
    show (witnessQuantumMatrix * witnessQuantumMatrix) 0 0 = basis 0 4 by
      simp [Matrix.mul_apply, Fin.sum_univ_two],
    show (2 : ℤ) - 1 = 1 by decide, show (2 : ℤ) - 2 = 0 by decide,
    bivariateChebyshev_one, bivariateChebyshev_zero, quantumDet_witnessQuantumMatrix, mul_one,
    Matrix.quantumAdjoint_apply_11, Matrix.quantumTraceLeft_apply, witnessQuantumMatrix_00,
    witnessQuantumMatrix_11,
    show ((twoUnit ^ (-1 : ℤ) : ℚˣ) : ℚ) = (2 : ℚ)⁻¹ by
      rw [zpow_neg_one, Units.val_inv_eq_inv_val, val_twoUnit],
    show ((twoUnit ^ (-2 : ℤ) : ℚˣ) : ℚ) = (4 : ℚ)⁻¹ by
      rw [zpow_neg, zpow_two, Units.val_inv_eq_inv_val, Units.val_mul, val_twoUnit]; norm_num,
    val_twoUnit] at h
  have hc := congrArg (coeff 0 4) h
  have hinv : ((twoUnit⁻¹ : ℚˣ) : ℚ) = (2 : ℚ)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, val_twoUnit]
  simp only [hinv, add_mul, smul_mul_assoc, basis_mul_basis, smul_add, map_sub, map_add, map_smul,
    coeff_basis, coeff_one, smul_eq_mul] at hc
  norm_num at hc

end QuantumTorus

end Papers.arxiv_2112_15464

end

