module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Genki Shibukawa, "An explicit formula of powers of the 2x2 quantum matrices and its applications",
arXiv:2112.15464 (v1), https://arxiv.org/abs/2112.15464. Original paper copyright (c) 2021 Genki
Shibukawa, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import PaperLib.Algebra.QuantumGroup.QuantumMatrix
public import PaperLib.Algebra.QuantumGroup.QuantumTorus.Basic

/-!
# $2 \times 2$ $q$-Quantum Matrices, Quantum Adjoints, Twisted Traces, and Square-Root Extensions

Formalizes the foundational algebraic structures of Section 1 and Section 3 of Genki Shibukawa,
*An explicit formula of powers of the $2\times 2$ quantum matrices and its applications*
(`arXiv:2112.15464v1`), over an arbitrary commutative base ring `R` and a not-necessarily
commutative `R`-algebra `A`:

1. $2 \times 2$ $q$-quantum matrices (`Matrix.IsQuantumMatrix`), quantum adjoint matrices
   (`Matrix.quantumAdjoint`), quantum determinants (`Matrix.quantumDet`), the $q^{-1}$-duality of
   the quantum adjoint, the Laplace cofactor equivalence $M \hat{M} = \hat{M} M = \delta I_2$
   together with $M_{0,1} M_{1,0} = M_{1,0} M_{0,1}$, and centrality of $\delta$ with the entries
   of $M$.
2. Diagonal weight matrices $C^k = \mathrm{diag}(v^k, v^{-k})$ (`Matrix.quantumWeightPow`,
   `Matrix.quantumWeight`, `Matrix.quantumWeightUnit`) for $v = q^{1/2} \in R^\times$ and the
   twisted traces $\tau = \mathrm{tr}(M C)$ (`Matrix.quantumTraceRight`) and
   $\tau' = \mathrm{tr}(C^{-1} M)$ (`Matrix.quantumTraceLeft`), together with their determinant
   commutation and quantum-adjoint invariance laws.
3. The universal quadratic square-root algebra extension $A[t]/(t^2 - q)$ (`QuantumSqrtExt q A`)
   adjoining a formal invertible square root `QuantumSqrtExt.sqrtUnit q` of an arbitrary unit
   `q : Rˣ` without assuming `q` admits a square root in `R`.
4. Bridges to Manin's coordinate algebra `QuantumMatrixTwo R q`, the quantum special linear group
   `QuantumSL2 R q`, and a concrete noncommutative determinant-$1$ quantum matrix over the rational
   quantum torus `QuantumTorus QuantumTorus.twoUnit`.

## Main declarations

- `Matrix.IsQuantumMatrix`, `Matrix.isQuantumMatrix_iff`,
  `Matrix.isQuantumMatrix_iff_mul_quantumAdjoint`: $2 \times 2$ $q$-quantum matrix predicate and
  characterizations via the six FRT-Manin relations and via Laplace cofactor products.
- `Matrix.quantumAdjoint`, `Matrix.quantumDet`, `Matrix.IsQuantumMatrix.quantumAdjoint`,
  `Matrix.IsQuantumMatrix.quantumDet_quantumAdjoint`,
  `Matrix.IsQuantumMatrix.commute_quantumDet_entry`,
  `Matrix.IsQuantumMatrix.commute_scalar_quantumDet`: quantum adjoint, quantum determinant,
  $q^{-1}$-duality, and entrywise centrality.
- `Matrix.quantumWeightPow`, `Matrix.quantumWeight`, `Matrix.quantumWeightUnit`,
  `Matrix.quantumTraceRight`, `Matrix.quantumTraceLeft`,
  `Matrix.quantumTraceRight_quantumAdjoint`, `Matrix.quantumTraceLeft_quantumAdjoint`:
  diagonal weight matrices and twisted traces $\tau, \tau'$.
- `QuantumSqrtExt`, `QuantumSqrtExt.inlRingHom`, `QuantumSqrtExt.inlRingHom_injective`,
  `QuantumSqrtExt.inlUnit`, `QuantumSqrtExt.sqrtUnit`, `QuantumSqrtExt.sqrtUnit_sq`,
  `QuantumSqrtExt.inlRingHom_zpow_smul`, `Matrix.IsQuantumMatrix.map_quantumSqrtExt`,
  `Matrix.quantumDet_map_quantumSqrtExt`: universal quadratic square-root extension.
- `QuantumMatrixTwo.isQuantumMatrix_genMatrix`, `QuantumMatrixTwo.quantumAdjoint_genMatrix`,
  `QuantumMatrixTwo.quantumDet_genMatrix`, `QuantumSL2.genMatrix`,
  `QuantumSL2.isQuantumMatrix_genMatrix`, `QuantumSL2.quantumDet_genMatrix`,
  `QuantumTorus.witnessQuantumMatrix`, `QuantumTorus.isQuantumMatrix_witnessQuantumMatrix`,
  `QuantumTorus.quantumDet_witnessQuantumMatrix`,
  `QuantumTorus.witnessQuantumMatrix_00_mul_10_ne_10_mul_00`: canonical algebraic bridges and
  concrete noncommutative instantiations.

## Source correspondence

- `\label{eq:quantum rel}` (`(R_q)`, Section 1): `Matrix.IsQuantumMatrix`,
  `Matrix.isQuantumMatrix_def`, `Matrix.isQuantumMatrix_iff`, `Matrix.IsQuantumMatrix.mul_00_01`,
  `Matrix.IsQuantumMatrix.mul_00_10`, `Matrix.IsQuantumMatrix.mul_01_11`,
  `Matrix.IsQuantumMatrix.mul_10_11`, `Matrix.IsQuantumMatrix.mul_01_10`,
  `Matrix.IsQuantumMatrix.sub_00_11`, `Matrix.IsQuantumMatrix.mul_11_01`,
  `Matrix.IsQuantumMatrix.mul_11_10`, `Matrix.IsQuantumMatrix.mul_11_00`,
  `Matrix.IsQuantumMatrix.one`, `Matrix.IsQuantumMatrix.map_algHom`.
- Quantum adjoint $\hat{A}$ and `(R_{q^{-1}})` (Section 1 & Section 3):
  `Matrix.quantumAdjoint`, `Matrix.quantumAdjoint_def`, `Matrix.quantumAdjoint_quantumAdjoint`,
  `Matrix.IsQuantumMatrix.quantumAdjoint`, `Matrix.IsQuantumMatrix.quantumDet_quantumAdjoint`.
- `\label{eq:AhatA}` and quantum determinant $\delta = a d - q b c = d a - q^{-1} b c$
  (Section 1): `Matrix.quantumDet`, `Matrix.quantumDet_def`,
  `Matrix.IsQuantumMatrix.quantumDet_eq_d_mul_a_sub`, `Matrix.quantumDet_one`,
  `Matrix.IsQuantumMatrix.mul_quantumAdjoint`, `Matrix.IsQuantumMatrix.quantumAdjoint_mul`,
  `Matrix.isQuantumMatrix_iff_mul_quantumAdjoint`,
  `Matrix.IsQuantumMatrix.commute_quantumDet_entry`,
  `Matrix.IsQuantumMatrix.commute_scalar_quantumDet`.
- Weight matrix $C$ and twisted traces $\tau = \mathrm{tr}(A C)$, $\tau' = \mathrm{tr}(C^{-1} A)$
  (Section 1 & Section 3): `Matrix.quantumWeightPow`, `Matrix.quantumWeight`,
  `Matrix.quantumWeightUnit`, `Matrix.commute_quantumWeightPow_scalar`,
  `Matrix.quantumTraceRight`, `Matrix.quantumTraceLeft`,
  `Matrix.IsQuantumMatrix.commute_quantumDet_quantumTraceRight`,
  `Matrix.IsQuantumMatrix.commute_quantumDet_quantumTraceLeft`,
  `Matrix.quantumTraceRight_quantumAdjoint`, `Matrix.quantumTraceLeft_quantumAdjoint`.
-/

@[expose] public section

namespace Papers.arxiv_2112_15464

namespace Matrix

/-! ### 1. $2 \times 2$ $q$-quantum matrices, quantum adjoint, and quantum determinant -/

section QuantumMatrix

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Predicate asserting that a $2 \times 2$ matrix `M` over an `R`-algebra `A` is a $q$-quantum
matrix, meaning `(M 0 0, M 0 1, M 1 0, M 1 1)` satisfies the six FRT-Manin relations `(R_q)`. -/
def IsQuantumMatrix (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) : Prop :=
  IsQuantumMatrixQuadruple q (M 0 0) (M 0 1) (M 1 0) (M 1 1)

/-- Equational definition of `Matrix.IsQuantumMatrix` in terms of `IsQuantumMatrixQuadruple`. -/
theorem isQuantumMatrix_def (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    IsQuantumMatrix q M = IsQuantumMatrixQuadruple q (M 0 0) (M 0 1) (M 1 0) (M 1 1) := rfl

/-- Characterization of `Matrix.IsQuantumMatrix` by the six FRT-Manin relations `(R_q)`. -/
@[simp, grind =]
theorem isQuantumMatrix_iff (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    IsQuantumMatrix q M ↔
      M 0 0 * M 0 1 = (q : R) • (M 0 1 * M 0 0) ∧
        M 0 0 * M 1 0 = (q : R) • (M 1 0 * M 0 0) ∧
        M 0 1 * M 1 1 = (q : R) • (M 1 1 * M 0 1) ∧
        M 1 0 * M 1 1 = (q : R) • (M 1 1 * M 1 0) ∧
        M 0 1 * M 1 0 = M 1 0 * M 0 1 ∧
        M 0 0 * M 1 1 - M 1 1 * M 0 0 = ((q : R) - ((q⁻¹ : Rˣ) : R)) • (M 0 1 * M 1 0) :=
  isQuantumMatrixQuadruple_iff q (M 0 0) (M 0 1) (M 1 0) (M 1 1)

namespace IsQuantumMatrix
section Projections
variable {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}

/-- First row commutation law `M 0 0 * M 0 1 = q • (M 0 1 * M 0 0)`. -/
theorem mul_00_01 (hM : IsQuantumMatrix q M) : M 0 0 * M 0 1 = (q : R) • (M 0 1 * M 0 0) :=
  ((isQuantumMatrix_iff q M).mp hM).1
/-- First column commutation law `M 0 0 * M 1 0 = q • (M 1 0 * M 0 0)`. -/
theorem mul_00_10 (hM : IsQuantumMatrix q M) : M 0 0 * M 1 0 = (q : R) • (M 1 0 * M 0 0) :=
  ((isQuantumMatrix_iff q M).mp hM).2.1
/-- Second column commutation law `M 0 1 * M 1 1 = q • (M 1 1 * M 0 1)`. -/
theorem mul_01_11 (hM : IsQuantumMatrix q M) : M 0 1 * M 1 1 = (q : R) • (M 1 1 * M 0 1) :=
  ((isQuantumMatrix_iff q M).mp hM).2.2.1
/-- Second row commutation law `M 1 0 * M 1 1 = q • (M 1 1 * M 1 0)`. -/
theorem mul_10_11 (hM : IsQuantumMatrix q M) : M 1 0 * M 1 1 = (q : R) • (M 1 1 * M 1 0) :=
  ((isQuantumMatrix_iff q M).mp hM).2.2.2.1
/-- Off-diagonal commutation law `M 0 1 * M 1 0 = M 1 0 * M 0 1`. -/
theorem mul_01_10 (hM : IsQuantumMatrix q M) : M 0 1 * M 1 0 = M 1 0 * M 0 1 :=
  ((isQuantumMatrix_iff q M).mp hM).2.2.2.2.1
/-- Diagonal commutator law `M 0 0 * M 1 1 - M 1 1 * M 0 0 = (q - q⁻¹) • (M 0 1 * M 1 0)`. -/
theorem sub_00_11 (hM : IsQuantumMatrix q M) :
    M 0 0 * M 1 1 - M 1 1 * M 0 0 = ((q : R) - ((q⁻¹ : Rˣ) : R)) • (M 0 1 * M 1 0) :=
  ((isQuantumMatrix_iff q M).mp hM).2.2.2.2.2
/-- Reversed first row commutation law `M 0 1 * M 0 0 = q⁻¹ • (M 0 0 * M 0 1)`. -/
theorem mul_01_00 (hM : IsQuantumMatrix q M) :
    M 0 1 * M 0 0 = ((q⁻¹ : Rˣ) : R) • (M 0 0 * M 0 1) := by
  rw [hM.mul_00_01, smul_smul, Units.inv_mul, one_smul]
/-- Reversed first column commutation law `M 1 0 * M 0 0 = q⁻¹ • (M 0 0 * M 1 0)`. -/
theorem mul_10_00 (hM : IsQuantumMatrix q M) :
    M 1 0 * M 0 0 = ((q⁻¹ : Rˣ) : R) • (M 0 0 * M 1 0) := by
  rw [hM.mul_00_10, smul_smul, Units.inv_mul, one_smul]
/-- Reversed second column commutation law `M 1 1 * M 0 1 = q⁻¹ • (M 0 1 * M 1 1)`. -/
theorem mul_11_01 (hM : IsQuantumMatrix q M) :
    M 1 1 * M 0 1 = ((q⁻¹ : Rˣ) : R) • (M 0 1 * M 1 1) := IsQuantumMatrixQuadruple.mul_db hM
/-- Reversed second row commutation law `M 1 1 * M 1 0 = q⁻¹ • (M 1 0 * M 1 1)`. -/
theorem mul_11_10 (hM : IsQuantumMatrix q M) :
    M 1 1 * M 1 0 = ((q⁻¹ : Rˣ) : R) • (M 1 0 * M 1 1) := IsQuantumMatrixQuadruple.mul_dc hM
/-- Reordered diagonal product formula
`M 1 1 * M 0 0 = M 0 0 * M 1 1 - (q - q⁻¹) • (M 0 1 * M 1 0)`. -/
theorem mul_11_00 (hM : IsQuantumMatrix q M) :
    M 1 1 * M 0 0 = M 0 0 * M 1 1 - ((q : R) - ((q⁻¹ : Rˣ) : R)) • (M 0 1 * M 1 0) :=
  IsQuantumMatrixQuadruple.mul_da hM
/-- Reordered diagonal product formula
`M 0 0 * M 1 1 = M 1 1 * M 0 0 + (q - q⁻¹) • (M 0 1 * M 1 0)`. -/
theorem mul_00_11 (hM : IsQuantumMatrix q M) :
    M 0 0 * M 1 1 = M 1 1 * M 0 0 + ((q : R) - ((q⁻¹ : Rˣ) : R)) • (M 0 1 * M 1 0) :=
  eq_add_of_sub_eq' hM.sub_00_11
end Projections

/-- The $2 \times 2$ identity matrix is a $q$-quantum matrix for every `q : Rˣ`. -/
theorem one (q : Rˣ) : IsQuantumMatrix q (1 : Matrix (Fin 2) (Fin 2) A) :=
  IsQuantumMatrixQuadruple.one_zero_zero_one q
/-- Entrywise application of an `R`-algebra homomorphism preserves `Matrix.IsQuantumMatrix`. -/
theorem map_algHom {B : Type*} [Ring B] [Algebra R B] {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsQuantumMatrix q M) (f : A →ₐ[R] B) : IsQuantumMatrix q (M.map f) :=
  IsQuantumMatrixQuadruple.map hM f
end IsQuantumMatrix

/-- The quantum adjoint matrix $\hat{M} = \begin{pmatrix} M_{1,1} & -q^{-1} M_{0,1} \\
-q M_{1,0} & M_{0,0} \end{pmatrix}$ of a $2 \times 2$ matrix `M`. -/
def quantumAdjoint (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) : Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then M 1 1 else -(((q⁻¹ : Rˣ) : R) • M 0 1))
    else (if j = 0 then -((q : R) • M 1 0) else M 0 0)

/-- Equational definition of `Matrix.quantumAdjoint`. -/
theorem quantumAdjoint_def (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumAdjoint q M =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then M 1 1 else -(((q⁻¹ : Rˣ) : R) • M 0 1))
        else (if j = 0 then -((q : R) • M 1 0) else M 0 0) := rfl

@[simp, grind =] theorem quantumAdjoint_apply_00 (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumAdjoint q M 0 0 = M 1 1 := rfl
@[simp, grind =] theorem quantumAdjoint_apply_01 (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumAdjoint q M 0 1 = -(((q⁻¹ : Rˣ) : R) • M 0 1) := rfl
@[simp, grind =] theorem quantumAdjoint_apply_10 (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumAdjoint q M 1 0 = -((q : R) • M 1 0) := rfl
@[simp, grind =] theorem quantumAdjoint_apply_11 (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumAdjoint q M 1 1 = M 0 0 := rfl

/-- Applying `quantumAdjoint q⁻¹` after `quantumAdjoint q` recovers the original matrix `M`. -/
@[simp, grind =]
theorem quantumAdjoint_quantumAdjoint (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumAdjoint q⁻¹ (quantumAdjoint q M) = M := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [smul_smul]

/-- The quantum adjoint of the $2 \times 2$ identity matrix is the identity matrix. -/
@[simp, grind =]
theorem quantumAdjoint_one (q : Rˣ) : quantumAdjoint q (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- The quantum determinant $\delta = M_{0,0} M_{1,1} - q M_{0,1} M_{1,0}$ of a $2 \times 2$
matrix `M`. -/
def quantumDet (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) : A :=
  M 0 0 * M 1 1 - (q : R) • (M 0 1 * M 1 0)

/-- Equational definition of `Matrix.quantumDet`. -/
theorem quantumDet_def (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumDet q M = M 0 0 * M 1 1 - (q : R) • (M 0 1 * M 1 0) := rfl

/-- The quantum determinant of the $2 \times 2$ identity matrix is `1`. -/
@[simp, grind =]
theorem quantumDet_one (q : Rˣ) : quantumDet q (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  simp [quantumDet_def]

namespace IsQuantumMatrix

variable {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}

/-- Alternative formula `quantumDet q M = M 1 1 * M 0 0 - q⁻¹ • (M 0 1 * M 1 0)` for a $q$-quantum
matrix `M`. -/
theorem quantumDet_eq_d_mul_a_sub (hM : IsQuantumMatrix q M) :
    quantumDet q M = M 1 1 * M 0 0 - ((q⁻¹ : Rˣ) : R) • (M 0 1 * M 1 0) := by
  rw [quantumDet_def, hM.mul_00_11, sub_smul]
  abel

/-- If `M` is a $q$-quantum matrix, then `Matrix.quantumAdjoint q M` is a $q^{-1}$-quantum
matrix. -/
theorem quantumAdjoint (hM : IsQuantumMatrix q M) :
    IsQuantumMatrix q⁻¹ (Matrix.quantumAdjoint q M) := by
  rw [isQuantumMatrix_iff]
  simp only [quantumAdjoint_apply_00, quantumAdjoint_apply_01, quantumAdjoint_apply_10,
    quantumAdjoint_apply_11, inv_inv, neg_mul, mul_neg, smul_neg, neg_neg, smul_mul_assoc,
    mul_smul_comm, smul_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM.mul_11_01, smul_smul]
  · rw [hM.mul_11_10, smul_smul, Units.mul_inv, Units.inv_mul]
  · rw [hM.mul_00_01, smul_smul, mul_assoc, Units.inv_mul, mul_one]
  · rw [hM.mul_00_10, smul_smul, Units.inv_mul, one_mul]
  · rw [Units.inv_mul, Units.mul_inv, one_smul, one_smul, hM.mul_01_10]
  · rw [Units.mul_inv, mul_one, ← neg_sub (M 0 0 * M 1 1), hM.sub_00_11, ← neg_smul]
    congr 1
    abel

/-- The $q^{-1}$-quantum determinant of `Matrix.quantumAdjoint q M` equals `quantumDet q M`. -/
theorem quantumDet_quantumAdjoint (hM : IsQuantumMatrix q M) :
    quantumDet q⁻¹ (Matrix.quantumAdjoint q M) = quantumDet q M := by
  rw [quantumDet_def, quantumAdjoint_apply_00, quantumAdjoint_apply_01, quantumAdjoint_apply_10,
    quantumAdjoint_apply_11, neg_mul, mul_neg, neg_neg, smul_mul_assoc, mul_smul_comm, smul_smul,
    smul_smul, mul_assoc, Units.inv_mul, mul_one, ← hM.quantumDet_eq_d_mul_a_sub]

/-- Right quantum Laplace cofactor identity `M * quantumAdjoint q M = quantumDet q M • 1`. -/
theorem mul_quantumAdjoint (hM : IsQuantumMatrix q M) :
    M * Matrix.quantumAdjoint q M = quantumDet q M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, Fin.one_eq_zero_iff, ↓reduceIte,
      quantumAdjoint_apply_00, quantumAdjoint_apply_01, quantumAdjoint_apply_10,
      quantumAdjoint_apply_11, smul_eq_mul, mul_one, mul_zero, mul_neg, mul_smul_comm]
  · rw [← sub_eq_add_neg, ← quantumDet_def]
  · rw [hM.mul_00_01, smul_smul, Units.inv_mul, one_smul, neg_add_cancel]
  · rw [hM.mul_10_11, add_neg_cancel]; simp
  · rw [← hM.mul_01_10, add_comm, ← sub_eq_add_neg, ← hM.quantumDet_eq_d_mul_a_sub]

/-- Right quantum Laplace cofactor identity written with `Matrix.diagonal`. -/
theorem mul_quantumAdjoint_eq_diagonal (hM : IsQuantumMatrix q M) :
    M * Matrix.quantumAdjoint q M = Matrix.diagonal fun _ ↦ quantumDet q M := by
  rw [hM.mul_quantumAdjoint]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Right quantum Laplace cofactor identity written with `Matrix.scalar`. -/
theorem mul_quantumAdjoint_eq_scalar (hM : IsQuantumMatrix q M) :
    M * Matrix.quantumAdjoint q M = Matrix.scalar (Fin 2) (quantumDet q M) :=
  hM.mul_quantumAdjoint_eq_diagonal

/-- Left quantum Laplace cofactor identity `quantumAdjoint q M * M = quantumDet q M • 1`. -/
theorem quantumAdjoint_mul (hM : IsQuantumMatrix q M) :
    Matrix.quantumAdjoint q M * M = quantumDet q M • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
      Fin.zero_eta, Fin.mk_one, Fin.zero_ne_one, Fin.one_eq_zero_iff, ↓reduceIte,
      quantumAdjoint_apply_00, quantumAdjoint_apply_01, quantumAdjoint_apply_10,
      quantumAdjoint_apply_11, smul_eq_mul, mul_one, mul_zero, neg_mul, smul_mul_assoc]
  · rw [← sub_eq_add_neg, ← hM.quantumDet_eq_d_mul_a_sub]
  · rw [hM.mul_11_01, add_neg_cancel]
  · rw [hM.mul_00_10, neg_add_cancel]; simp
  · rw [← hM.mul_01_10, add_comm, ← sub_eq_add_neg, ← quantumDet_def]

/-- Left quantum Laplace cofactor identity written with `Matrix.diagonal`. -/
theorem quantumAdjoint_mul_eq_diagonal (hM : IsQuantumMatrix q M) :
    Matrix.quantumAdjoint q M * M = Matrix.diagonal fun _ ↦ quantumDet q M := by
  rw [hM.quantumAdjoint_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Left quantum Laplace cofactor identity written with `Matrix.scalar`. -/
theorem quantumAdjoint_mul_eq_scalar (hM : IsQuantumMatrix q M) :
    Matrix.quantumAdjoint q M * M = Matrix.scalar (Fin 2) (quantumDet q M) :=
  hM.quantumAdjoint_mul_eq_diagonal

/-- The quantum determinant `quantumDet q M` commutes with every entry of a $q$-quantum matrix
`M`. -/
theorem commute_quantumDet_entry (hM : IsQuantumMatrix q M) (i j : Fin 2) :
    Commute (quantumDet q M) (M i j) := by
  have hassoc : (M * Matrix.quantumAdjoint q M) * M = M * (Matrix.quantumAdjoint q M * M) :=
    Matrix.mul_assoc _ _ _
  rw [hM.mul_quantumAdjoint, hM.quantumAdjoint_mul, smul_mul_assoc, one_mul] at hassoc
  have hlhs := congrArg (fun N ↦ N i j) hassoc
  rw [Commute, SemiconjBy]
  refine (show quantumDet q M * M i j = (quantumDet q M • M) i j from rfl).trans (hlhs.trans ?_)
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The scalar matrix `Matrix.scalar (Fin 2) (quantumDet q M)` commutes with a $q$-quantum matrix
`M`. -/
theorem commute_scalar_quantumDet (hM : IsQuantumMatrix q M) :
    Commute (Matrix.scalar (Fin 2) (quantumDet q M)) M := by
  rw [Commute, SemiconjBy]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, (hM.commute_quantumDet_entry _ _).eq]

end IsQuantumMatrix

/-- Full equivalence between the six FRT-Manin relations `(R_q)` and off-diagonal commutativity
`M 0 1 * M 1 0 = M 1 0 * M 0 1` together with the two-sided Laplace cofactor identities
`M * quantumAdjoint q M = quantumDet q M • 1` and `quantumAdjoint q M * M = quantumDet q M • 1`. -/
theorem isQuantumMatrix_iff_mul_quantumAdjoint (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    IsQuantumMatrix q M ↔
      M 0 1 * M 1 0 = M 1 0 * M 0 1 ∧
        M * quantumAdjoint q M = quantumDet q M • 1 ∧
        quantumAdjoint q M * M = quantumDet q M • 1 := by
  refine ⟨fun hM ↦ ⟨hM.mul_01_10, hM.mul_quantumAdjoint, hM.quantumAdjoint_mul⟩, ?_⟩
  rintro ⟨hbc, hR, hL⟩
  have hR01 : -(((q⁻¹ : Rˣ) : R) • (M 0 0 * M 0 1)) + M 0 1 * M 0 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_smul_comm] using congrArg (fun N ↦ N 0 1) hR
  have hR10 : M 1 0 * M 1 1 + -((q : R) • (M 1 1 * M 1 0)) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_smul_comm] using congrArg (fun N ↦ N 1 0) hR
  have hR11 : -(((q⁻¹ : Rˣ) : R) • (M 1 0 * M 0 1)) + M 1 1 * M 0 0 = quantumDet q M := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, mul_smul_comm] using congrArg (fun N ↦ N 1 1) hR
  have hL01 : M 1 1 * M 0 1 + -(((q⁻¹ : Rˣ) : R) • (M 0 1 * M 1 1)) = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, smul_mul_assoc] using congrArg (fun N ↦ N 0 1) hL
  have hL10 : -((q : R) • (M 1 0 * M 0 0)) + M 0 0 * M 1 0 = 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, smul_mul_assoc] using congrArg (fun N ↦ N 1 0) hL
  rw [isQuantumMatrix_iff]
  refine ⟨?_, ?_, ?_, ?_, hbc, ?_⟩
  · simpa [smul_smul] using congrArg ((q : R) • ·) (neg_add_eq_zero.mp hR01)
  · exact (neg_add_eq_zero.mp hL10).symm
  · have h1 : M 1 1 * M 0 1 = ((q⁻¹ : Rˣ) : R) • (M 0 1 * M 1 1) :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hL01)
    simpa [smul_smul] using (congrArg ((q : R) • ·) h1).symm
  · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hR10)
  · rw [← hbc, quantumDet_def] at hR11
    rw [sub_smul]
    calc M 0 0 * M 1 1 - M 1 1 * M 0 0
        = (M 0 0 * M 1 1 - (q : R) • (M 0 1 * M 1 0)) + (q : R) • (M 0 1 * M 1 0) -
            M 1 1 * M 0 0 := by abel
      _ = (-(((q⁻¹ : Rˣ) : R) • (M 0 1 * M 1 0)) + M 1 1 * M 0 0) + (q : R) • (M 0 1 * M 1 0) -
            M 1 1 * M 0 0 := by rw [hR11]
      _ = (q : R) • (M 0 1 * M 1 0) - ((q⁻¹ : Rˣ) : R) • (M 0 1 * M 1 0) := by abel

end QuantumMatrix

/-! ### 2. Weight matrix $C$ and twisted traces $\tau, \tau'$ -/

section WeightAndTrace

variable {R : Type*} [CommRing R]

/-- Integer power $C^k = \mathrm{diag}(v^k, v^{-k})$ of the diagonal weight matrix over an
`R`-algebra `A`, parameterized by $v = q^{1/2} \in R^\times$ and $k \in \mathbb{Z}$. -/
def quantumWeightPow (A : Type*) [Ring A] [Algebra R A] (v : Rˣ) (k : ℤ) :
    Matrix (Fin 2) (Fin 2) A :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then ((v ^ k : Rˣ) : R) • (1 : A) else 0)
    else (if j = 0 then 0 else ((v ^ (-k) : Rˣ) : R) • (1 : A))

/-- Equational definition of `Matrix.quantumWeightPow`. -/
theorem quantumWeightPow_def (A : Type*) [Ring A] [Algebra R A] (v : Rˣ) (k : ℤ) :
    quantumWeightPow A v k =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then ((v ^ k : Rˣ) : R) • (1 : A) else 0)
        else (if j = 0 then 0 else ((v ^ (-k) : Rˣ) : R) • (1 : A)) := rfl

/-- The diagonal weight matrix $C = \mathrm{diag}(v, v^{-1})$ over an `R`-algebra `A`. -/
def quantumWeight (A : Type*) [Ring A] [Algebra R A] (v : Rˣ) : Matrix (Fin 2) (Fin 2) A :=
  quantumWeightPow A v 1

/-- Equational definition of `Matrix.quantumWeight`. -/
theorem quantumWeight_def (A : Type*) [Ring A] [Algebra R A] (v : Rˣ) :
    quantumWeight A v = quantumWeightPow A v 1 := rfl

section WeightAlgebra

variable {A : Type*} [Ring A] [Algebra R A]

@[simp, grind =] theorem quantumWeightPow_apply_00 (v : Rˣ) (k : ℤ) :
    quantumWeightPow A v k 0 0 = ((v ^ k : Rˣ) : R) • (1 : A) := rfl
@[simp, grind =] theorem quantumWeightPow_apply_01 (v : Rˣ) (k : ℤ) :
    quantumWeightPow A v k 0 1 = 0 := rfl
@[simp, grind =] theorem quantumWeightPow_apply_10 (v : Rˣ) (k : ℤ) :
    quantumWeightPow A v k 1 0 = 0 := rfl
@[simp, grind =] theorem quantumWeightPow_apply_11 (v : Rˣ) (k : ℤ) :
    quantumWeightPow A v k 1 1 = ((v ^ (-k) : Rˣ) : R) • (1 : A) := rfl
@[simp, grind =] theorem quantumWeight_apply_00 (v : Rˣ) :
    quantumWeight A v 0 0 = (v : R) • (1 : A) := by simp [quantumWeight_def]
@[simp, grind =] theorem quantumWeight_apply_01 (v : Rˣ) : quantumWeight A v 0 1 = 0 := rfl
@[simp, grind =] theorem quantumWeight_apply_10 (v : Rˣ) : quantumWeight A v 1 0 = 0 := rfl
@[simp, grind =] theorem quantumWeight_apply_11 (v : Rˣ) :
    quantumWeight A v 1 1 = ((v⁻¹ : Rˣ) : R) • (1 : A) := by simp [quantumWeight_def]

/-- Zeroth power of the weight matrix is the $2 \times 2$ identity matrix. -/
@[simp, grind =]
theorem quantumWeightPow_zero (v : Rˣ) : quantumWeightPow A v 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- First integer power of the weight matrix equals `Matrix.quantumWeight A v`. -/
theorem quantumWeightPow_one (v : Rˣ) : quantumWeightPow A v 1 = quantumWeight A v := rfl

/-- Addition law $C^k C^l = C^{k + l}$ for integer powers of the weight matrix. -/
@[simp, grind =]
theorem quantumWeightPow_add (v : Rˣ) (k l : ℤ) :
    quantumWeightPow A v k * quantumWeightPow A v l = quantumWeightPow A v (k + l) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, zpow_add, smul_smul, neg_add_rev, add_comm, mul_comm]

/-- Natural-number powers of `Matrix.quantumWeight A v` agree with `Matrix.quantumWeightPow`. -/
@[simp, grind =]
theorem quantumWeight_pow (v : Rˣ) (n : ℕ) : quantumWeight A v ^ n = quantumWeightPow A v n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, quantumWeight_def, quantumWeightPow_add]
    push_cast
    rfl

/-- Inverting the base unit `v` negates the exponent in `Matrix.quantumWeightPow`. -/
@[simp, grind =]
theorem quantumWeightPow_inv_base (v : Rˣ) (k : ℤ) :
    quantumWeightPow A v⁻¹ k = quantumWeightPow A v (-k) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [inv_zpow']

end WeightAlgebra

/-- The diagonal weight matrix $C$ bundled as a unit of `Matrix (Fin 2) (Fin 2) A`. -/
def quantumWeightUnit (A : Type*) [Ring A] [Algebra R A] (v : Rˣ) :
    (Matrix (Fin 2) (Fin 2) A)ˣ where
  val := quantumWeight A v
  inv := quantumWeightPow A v (-1)
  val_inv := by rw [quantumWeight_def, quantumWeightPow_add, add_neg_cancel, quantumWeightPow_zero]
  inv_val := by rw [quantumWeight_def, quantumWeightPow_add, neg_add_cancel, quantumWeightPow_zero]

section WeightUnitAndTraces

variable {A : Type*} [Ring A] [Algebra R A]

@[simp, grind =] theorem val_quantumWeightUnit (v : Rˣ) :
    ((quantumWeightUnit A v : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix (Fin 2) (Fin 2) A) =
      quantumWeight A v := rfl
@[simp, grind =] theorem val_inv_quantumWeightUnit (v : Rˣ) :
    (((quantumWeightUnit A v)⁻¹ : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix (Fin 2) (Fin 2) A) =
      quantumWeightPow A v (-1) := rfl

/-- Integer powers of the bundled unit `quantumWeightUnit A v` coerce to `quantumWeightPow A v k`.
-/
@[simp, grind =]
theorem val_quantumWeightUnit_zpow (v : Rˣ) (k : ℤ) :
    ((quantumWeightUnit A v ^ k : (Matrix (Fin 2) (Fin 2) A)ˣ) : Matrix (Fin 2) (Fin 2) A) =
      quantumWeightPow A v k := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_quantumWeightUnit,
      quantumWeight_pow]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_quantumWeightUnit]
    have hinv (m : ℕ) : quantumWeightPow A v (-1) ^ m = quantumWeightPow A v (-↑m) := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ, ih, quantumWeightPow_add]; congr 1; push_cast; abel
    simpa [Int.negSucc_eq] using hinv (n + 1)

/-- Every diagonal weight power `quantumWeightPow A v k` commutes with any scalar matrix
`Matrix.scalar (Fin 2) z` (`z : A`), even when `z` is not central in `A`. -/
theorem commute_quantumWeightPow_scalar (v : Rˣ) (k : ℤ) (z : A) :
    Commute (quantumWeightPow A v k) (Matrix.scalar (Fin 2) z) := by
  rw [Commute, SemiconjBy]; ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right twisted trace $\tau = \mathrm{tr}(M C) = v M_{0,0} + v^{-1} M_{1,1}$ of a $2 \times 2$
matrix `M`. -/
def quantumTraceRight (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) : A := (M * quantumWeight A v).trace
/-- Equational definition of `Matrix.quantumTraceRight`. -/
theorem quantumTraceRight_def (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceRight v M = (M * quantumWeight A v).trace := rfl
/-- Left twisted trace $\tau' = \mathrm{tr}(C^{-1} M) = v^{-1} M_{0,0} + v M_{1,1}$ of a
$2 \times 2$ matrix `M`. -/
def quantumTraceLeft (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) : A :=
  (quantumWeightPow A v (-1) * M).trace
/-- Equational definition of `Matrix.quantumTraceLeft`. -/
theorem quantumTraceLeft_def (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceLeft v M = (quantumWeightPow A v (-1) * M).trace := rfl

/-- Explicit diagonal expansion of `Matrix.quantumTraceRight`. -/
@[simp, grind =]
theorem quantumTraceRight_apply (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceRight v M = (v : R) • M 0 0 + ((v⁻¹ : Rˣ) : R) • M 1 1 := by
  simp [quantumTraceRight_def, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]

/-- Explicit diagonal expansion of `Matrix.quantumTraceLeft`. -/
@[simp, grind =]
theorem quantumTraceLeft_apply (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceLeft v M = ((v⁻¹ : Rˣ) : R) • M 0 0 + (v : R) • M 1 1 := by
  simp [quantumTraceLeft_def, Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply]

/-- The quantum determinant `quantumDet (v ^ 2) M` commutes with `quantumTraceRight v M`. -/
theorem IsQuantumMatrix.commute_quantumDet_quantumTraceRight {v : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsQuantumMatrix (v ^ 2) M) : Commute (quantumDet (v ^ 2) M) (quantumTraceRight v M) := by
  rw [quantumTraceRight_apply]
  exact ((hM.commute_quantumDet_entry 0 0).smul_right (v : R)).add_right
    ((hM.commute_quantumDet_entry 1 1).smul_right ((v⁻¹ : Rˣ) : R))

/-- The quantum determinant `quantumDet (v ^ 2) M` commutes with `quantumTraceLeft v M`. -/
theorem IsQuantumMatrix.commute_quantumDet_quantumTraceLeft {v : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : IsQuantumMatrix (v ^ 2) M) : Commute (quantumDet (v ^ 2) M) (quantumTraceLeft v M) := by
  rw [quantumTraceLeft_apply]
  exact ((hM.commute_quantumDet_entry 0 0).smul_right ((v⁻¹ : Rˣ) : R)).add_right
    ((hM.commute_quantumDet_entry 1 1).smul_right (v : R))

/-- Right twisted trace of `quantumAdjoint (v ^ 2) M` at `v⁻¹` equals `quantumTraceRight v M`. -/
@[simp high, grind =]
theorem quantumTraceRight_quantumAdjoint (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceRight v⁻¹ (quantumAdjoint (v ^ 2) M) = quantumTraceRight v M := by
  rw [quantumTraceRight_apply, quantumTraceRight_apply, quantumAdjoint_apply_00,
    quantumAdjoint_apply_11, inv_inv, add_comm]

/-- Left twisted trace of `quantumAdjoint (v ^ 2) M` at `v⁻¹` equals `quantumTraceLeft v M`. -/
@[simp high, grind =]
theorem quantumTraceLeft_quantumAdjoint (v : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    quantumTraceLeft v⁻¹ (quantumAdjoint (v ^ 2) M) = quantumTraceLeft v M := by
  rw [quantumTraceLeft_apply, quantumTraceLeft_apply, quantumAdjoint_apply_00,
    quantumAdjoint_apply_11, inv_inv, add_comm]

end WeightUnitAndTraces

end WeightAndTrace

end Matrix

/-! ### 3. Universal quadratic square-root extension `QuantumSqrtExt` -/

/-- Universal quadratic algebra extension $A[t]/(t^2 - q) \cong A \oplus A t$ over a commutative
ring `R` at `q : Rˣ`, adjoining a formal square root $t = (0, 1)$ of `q` to an `R`-algebra `A`. -/
@[ext]
structure QuantumSqrtExt {R : Type*} [CommRing R] (q : Rˣ) (A : Type*) where
  /-- Degree-$0$ component in `A`. -/
  fst : A
  /-- Degree-$1$ component (coefficient of $\sqrt{q}$) in `A`. -/
  snd : A

namespace QuantumSqrtExt

section AdditiveStructure

variable {R A : Type*} [CommRing R] [Ring A] {q : Rˣ}

/-- Zero element `(0, 0)` of `QuantumSqrtExt q A`. -/
instance instZero : Zero (QuantumSqrtExt q A) := ⟨⟨0, 0⟩⟩
/-- Multiplicative identity `(1, 0)` of `QuantumSqrtExt q A`. -/
instance instOne : One (QuantumSqrtExt q A) := ⟨⟨1, 0⟩⟩
/-- Componentwise addition on `QuantumSqrtExt q A`. -/
instance instAdd : Add (QuantumSqrtExt q A) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
/-- Componentwise negation on `QuantumSqrtExt q A`. -/
instance instNeg : Neg (QuantumSqrtExt q A) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
/-- Componentwise subtraction on `QuantumSqrtExt q A`. -/
instance instSub : Sub (QuantumSqrtExt q A) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
/-- Componentwise `ℕ`-scalar multiplication on `QuantumSqrtExt q A`. -/
instance instSMulNat : SMul ℕ (QuantumSqrtExt q A) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
/-- Componentwise `ℤ`-scalar multiplication on `QuantumSqrtExt q A`. -/
instance instSMulInt : SMul ℤ (QuantumSqrtExt q A) := ⟨fun z x ↦ ⟨z • x.fst, z • x.snd⟩⟩
/-- Canonical `ℕ`-cast `n ↦ (n, 0)` into `QuantumSqrtExt q A`. -/
instance instNatCast : NatCast (QuantumSqrtExt q A) := ⟨fun n ↦ ⟨n, 0⟩⟩
/-- Canonical `ℤ`-cast `z ↦ (z, 0)` into `QuantumSqrtExt q A`. -/
instance instIntCast : IntCast (QuantumSqrtExt q A) := ⟨fun z ↦ ⟨z, 0⟩⟩

@[simp, grind =] theorem fst_zero : (0 : QuantumSqrtExt q A).fst = 0 := rfl
@[simp, grind =] theorem snd_zero : (0 : QuantumSqrtExt q A).snd = 0 := rfl
@[simp, grind =] theorem fst_one : (1 : QuantumSqrtExt q A).fst = 1 := rfl
@[simp, grind =] theorem snd_one : (1 : QuantumSqrtExt q A).snd = 0 := rfl
@[simp, grind =] theorem fst_add (x y : QuantumSqrtExt q A) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem snd_add (x y : QuantumSqrtExt q A) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem fst_neg (x : QuantumSqrtExt q A) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem snd_neg (x : QuantumSqrtExt q A) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem fst_sub (x y : QuantumSqrtExt q A) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem snd_sub (x y : QuantumSqrtExt q A) : (x - y).snd = x.snd - y.snd := rfl

end AdditiveStructure

section RingStructure

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] {q : Rˣ}

/-- Quadratic extension multiplication $(x_1 + x_2 t)(y_1 + y_2 t) =
(x_1 y_1 + q \cdot x_2 y_2) + (x_1 y_2 + x_2 y_1) t$ on `QuantumSqrtExt q A`. -/
instance instMul : Mul (QuantumSqrtExt q A) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + (q : R) • (x.snd * y.snd), x.fst * y.snd + x.snd * y.fst⟩⟩

@[simp, grind =]
theorem fst_mul (x y : QuantumSqrtExt q A) :
    (x * y).fst = x.fst * y.fst + (q : R) • (x.snd * y.snd) := rfl
@[simp, grind =]
theorem snd_mul (x y : QuantumSqrtExt q A) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

/-- Unital associative ring structure on `QuantumSqrtExt q A` for any (not necessarily commutative)
`R`-algebra `A`. -/
instance instRing : Ring (QuantumSqrtExt q A) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul n x := n • x
  nsmul_zero x := by ext <;> exact zero_nsmul _
  nsmul_succ n x := by ext <;> exact succ_nsmul _ n
  zsmul z x := z • x
  zsmul_zero' x := by ext <;> exact zero_zsmul _
  zsmul_succ' n x := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n x := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  left_distrib x y z := by
    ext
    · simp only [fst_mul, fst_add, snd_add, mul_add, smul_add]
      abel
    · simp only [snd_mul, fst_add, snd_add, mul_add]
      abel
  right_distrib x y z := by
    ext
    · simp only [fst_mul, fst_add, snd_add, add_mul, smul_add]
      abel
    · simp only [snd_mul, fst_add, snd_add, add_mul]
      abel
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  mul_assoc x y z := by
    ext
    · simp only [fst_mul, snd_mul, add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm,
        mul_assoc]
      abel
    · simp only [fst_mul, snd_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  natCast_zero := QuantumSqrtExt.ext Nat.cast_zero rfl
  natCast_succ n := QuantumSqrtExt.ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := QuantumSqrtExt.ext (Int.cast_natCast n) rfl
  intCast_negSucc n := QuantumSqrtExt.ext (Int.cast_negSucc n) neg_zero.symm

end RingStructure

section AlgebraAndUnits

variable {R : Type*} [CommRing R]

/-- Commutative ring structure on the quadratic extension `QuantumSqrtExt q R` of the base ring
`R`. -/
instance instCommRing {q : Rˣ} : CommRing (QuantumSqrtExt q R) where
  mul_comm x y := by ext <;> simp [mul_comm, add_comm]

/-- Scalar action of `QuantumSqrtExt q R` on `QuantumSqrtExt q A` given by
`r • x = (r.fst • x.fst + q • (r.snd • x.snd), r.fst • x.snd + r.snd • x.fst)`. -/
instance instSMul {A : Type*} [Ring A] [Algebra R A] {q : Rˣ} :
    SMul (QuantumSqrtExt q R) (QuantumSqrtExt q A) where
  smul r x := ⟨r.fst • x.fst + (q : R) • (r.snd • x.snd), r.fst • x.snd + r.snd • x.fst⟩

@[simp, grind =]
theorem fst_smul {A : Type*} [Ring A] [Algebra R A] {q : Rˣ}
    (r : QuantumSqrtExt q R) (x : QuantumSqrtExt q A) :
    (r • x).fst = r.fst • x.fst + (q : R) • (r.snd • x.snd) := rfl

@[simp, grind =]
theorem snd_smul {A : Type*} [Ring A] [Algebra R A] {q : Rˣ}
    (r : QuantumSqrtExt q R) (x : QuantumSqrtExt q A) :
    (r • x).snd = r.fst • x.snd + r.snd • x.fst := rfl

/-- `QuantumSqrtExt q R`-module structure on `QuantumSqrtExt q A`. -/
instance instModule {A : Type*} [Ring A] [Algebra R A] {q : Rˣ} :
    Module (QuantumSqrtExt q R) (QuantumSqrtExt q A) where
  one_smul x := by ext <;> simp
  mul_smul r s x := by
    ext
    · simp only [fst_smul, snd_smul, fst_mul, snd_mul, add_smul, smul_add, smul_eq_mul, smul_smul]
      rw [mul_comm (q : R) (r.snd * s.snd), mul_left_comm (q : R) r.fst s.snd]
      abel
    · simp only [fst_smul, snd_smul, fst_mul, snd_mul, add_smul, smul_add, smul_eq_mul, smul_smul]
      rw [mul_left_comm (q : R) r.snd s.snd]
      abel
  smul_zero r := by ext <;> simp
  smul_add r x y := by
    ext
    · simp only [fst_smul, fst_add, snd_add, smul_add]
      abel
    · simp only [snd_smul, fst_add, snd_add, smul_add]
      abel
  add_smul r s x := by
    ext
    · simp only [fst_smul, fst_add, snd_add, add_smul, smul_add]
      abel
    · simp only [snd_smul, fst_add, snd_add, add_smul]
      abel
  zero_smul x := by ext <;> simp

/-- `QuantumSqrtExt q R`-algebra structure on `QuantumSqrtExt q A`. -/
instance instAlgebra {A : Type*} [Ring A] [Algebra R A] {q : Rˣ} :
    Algebra (QuantumSqrtExt q R) (QuantumSqrtExt q A) where
  algebraMap :=
    { toFun := fun r ↦ ⟨algebraMap R A r.fst, algebraMap R A r.snd⟩
      map_one' := by ext <;> simp
      map_mul' := fun r s ↦ by ext <;> simp [Algebra.smul_def]
      map_zero' := by ext <;> simp
      map_add' := fun r s ↦ by ext <;> simp }
  commutes' r x := by
    ext
    · simp [Algebra.commutes]
    · simp [Algebra.commutes, add_comm]
  smul_def' r x := by ext <;> simp [Algebra.smul_def]

/-- Canonical injective ring homomorphism `x ↦ (x, 0)` embedding `A` into `QuantumSqrtExt q A`. -/
def inlRingHom (q : Rˣ) (A : Type*) [Ring A] [Algebra R A] : A →+* QuantumSqrtExt q A where
  toFun x := ⟨x, 0⟩
  map_one' := rfl
  map_mul' x y := by ext <;> simp
  map_zero' := rfl
  map_add' x y := by ext <;> simp

/-- Equational evaluation of `QuantumSqrtExt.inlRingHom`. -/
theorem inlRingHom_apply (q : Rˣ) (A : Type*) [Ring A] [Algebra R A] (x : A) :
    inlRingHom q A x = ⟨x, 0⟩ := rfl
@[simp, grind =] theorem fst_inlRingHom (q : Rˣ) {A : Type*} [Ring A] [Algebra R A] (x : A) :
    (inlRingHom q A x).fst = x := rfl
@[simp, grind =] theorem snd_inlRingHom (q : Rˣ) {A : Type*} [Ring A] [Algebra R A] (x : A) :
    (inlRingHom q A x).snd = 0 := rfl

/-- The canonical embedding `QuantumSqrtExt.inlRingHom q A` is injective. -/
theorem inlRingHom_injective {q : Rˣ} {A : Type*} [Ring A] [Algebra R A] :
    Function.Injective (inlRingHom q A) := fun _ _ h ↦ congrArg fst h

/-- Image of the unit `q : Rˣ` in `(QuantumSqrtExt q R)ˣ`. -/
def inlUnit (q : Rˣ) : (QuantumSqrtExt q R)ˣ where
  val := ⟨(q : R), 0⟩
  inv := ⟨((q⁻¹ : Rˣ) : R), 0⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

@[simp, grind =] theorem val_inlUnit (q : Rˣ) :
    ((inlUnit q : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R) = inlRingHom q R (q : R) := rfl
@[simp, grind =] theorem val_inv_inlUnit (q : Rˣ) :
    (((inlUnit q)⁻¹ : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R) =
      inlRingHom q R ((q⁻¹ : Rˣ) : R) := rfl

/-- `QuantumSqrtExt.inlUnit q` coincides with `Units.map (inlRingHom q R).toMonoidHom q`. -/
theorem inlUnit_eq_map (q : Rˣ) : inlUnit q = Units.map (inlRingHom q R).toMonoidHom q :=
  Units.ext rfl

/-- Integer powers of `inlUnit q` coerce to `inlRingHom q R ((q ^ k : Rˣ) : R)`. -/
@[simp, grind =]
theorem val_inlUnit_zpow (q : Rˣ) (k : ℤ) :
    ((inlUnit q ^ k : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R) =
      inlRingHom q R ((q ^ k : Rˣ) : R) := by
  rw [inlUnit_eq_map, ← map_zpow]; rfl

/-- Formal invertible square root $t = (0, 1)$ of `inlUnit q` in `(QuantumSqrtExt q R)ˣ`. -/
def sqrtUnit (q : Rˣ) : (QuantumSqrtExt q R)ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, ((q⁻¹ : Rˣ) : R)⟩
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

@[simp, grind =] theorem fst_val_sqrtUnit (q : Rˣ) :
    ((sqrtUnit q : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R).fst = 0 := rfl
@[simp, grind =] theorem snd_val_sqrtUnit (q : Rˣ) :
    ((sqrtUnit q : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R).snd = 1 := rfl

/-- Squaring `QuantumSqrtExt.sqrtUnit q` yields `QuantumSqrtExt.inlUnit q`. -/
theorem sqrtUnit_sq (q : Rˣ) : sqrtUnit q ^ 2 = inlUnit q := by ext <;> simp [sq]

/-- Equivariance of `QuantumSqrtExt.inlRingHom q A` under integer powers of `q` acting by scalars.
-/
theorem inlRingHom_zpow_smul {A : Type*} [Ring A] [Algebra R A] (q : Rˣ) (k : ℤ) (x : A) :
    inlRingHom q A (((q ^ k : Rˣ) : R) • x) =
      ((inlUnit q ^ k : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R) • inlRingHom q A x := by
  rw [val_inlUnit_zpow]; ext <;> simp
end AlgebraAndUnits

end QuantumSqrtExt

section SqrtExtMatrixBridge

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

private lemma sqrtUnit_sq_smul_inlRingHom (q : Rˣ) (z : A) :
    ((QuantumSqrtExt.sqrtUnit q ^ 2 : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R) •
      QuantumSqrtExt.inlRingHom q A z = QuantumSqrtExt.inlRingHom q A ((q : R) • z) := by
  simpa [QuantumSqrtExt.sqrtUnit_sq] using (QuantumSqrtExt.inlRingHom_zpow_smul q 1 z).symm

private lemma inv_sqrtUnit_sq_smul_inlRingHom (q : Rˣ) (z : A) :
    (((QuantumSqrtExt.sqrtUnit q ^ 2)⁻¹ : (QuantumSqrtExt q R)ˣ) : QuantumSqrtExt q R) •
      QuantumSqrtExt.inlRingHom q A z = QuantumSqrtExt.inlRingHom q A (((q⁻¹ : Rˣ) : R) • z) := by
  simpa [QuantumSqrtExt.sqrtUnit_sq] using (QuantumSqrtExt.inlRingHom_zpow_smul q (-1) z).symm

/-- Mapping a $q$-quantum matrix `M` along `QuantumSqrtExt.inlRingHom q A` yields a
`(QuantumSqrtExt.sqrtUnit q ^ 2)`-quantum matrix over `QuantumSqrtExt q A`. -/
theorem Matrix.IsQuantumMatrix.map_quantumSqrtExt {q : Rˣ} {M : Matrix (Fin 2) (Fin 2) A}
    (hM : Matrix.IsQuantumMatrix q M) :
    Matrix.IsQuantumMatrix (QuantumSqrtExt.sqrtUnit q ^ 2)
      (M.map (QuantumSqrtExt.inlRingHom q A)) := by
  rw [Matrix.isQuantumMatrix_iff]
  simp only [Matrix.map_apply, ← map_mul (QuantumSqrtExt.inlRingHom q A),
    ← map_sub (QuantumSqrtExt.inlRingHom q A), sub_smul, sqrtUnit_sq_smul_inlRingHom,
    inv_sqrtUnit_sq_smul_inlRingHom]
  exact ⟨congrArg (QuantumSqrtExt.inlRingHom q A) hM.mul_00_01,
    congrArg (QuantumSqrtExt.inlRingHom q A) hM.mul_00_10,
    congrArg (QuantumSqrtExt.inlRingHom q A) hM.mul_01_11,
    congrArg (QuantumSqrtExt.inlRingHom q A) hM.mul_10_11,
    congrArg (QuantumSqrtExt.inlRingHom q A) hM.mul_01_10,
    by rw [← sub_smul, hM.sub_00_11]⟩

/-- Compatibility of `Matrix.quantumDet` with `QuantumSqrtExt.inlRingHom q A`. -/
theorem Matrix.quantumDet_map_quantumSqrtExt (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    Matrix.quantumDet (QuantumSqrtExt.sqrtUnit q ^ 2) (M.map (QuantumSqrtExt.inlRingHom q A)) =
      QuantumSqrtExt.inlRingHom q A (Matrix.quantumDet q M) := by
  rw [Matrix.quantumDet_def, Matrix.quantumDet_def, Matrix.map_apply, Matrix.map_apply,
    Matrix.map_apply, Matrix.map_apply, ← map_mul, ← map_mul, sqrtUnit_sq_smul_inlRingHom,
    ← map_sub]

/-- Compatibility of `Matrix.quantumAdjoint` with `QuantumSqrtExt.inlRingHom q A`. -/
theorem Matrix.quantumAdjoint_map_quantumSqrtExt (q : Rˣ) (M : Matrix (Fin 2) (Fin 2) A) :
    Matrix.quantumAdjoint (QuantumSqrtExt.sqrtUnit q ^ 2) (M.map (QuantumSqrtExt.inlRingHom q A)) =
      (Matrix.quantumAdjoint q M).map (QuantumSqrtExt.inlRingHom q A) := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [QuantumSqrtExt.sqrtUnit_sq]

end SqrtExtMatrixBridge

/-! ### 4. Canonical algebraic bridges and concrete noncommutative instantiations -/

namespace QuantumMatrixTwo

open _root_.QuantumMatrixTwo

variable {R : Type*} [CommRing R]

/-- The canonical $2 \times 2$ generator matrix `QuantumMatrixTwo.genMatrix q` over Manin's
coordinate algebra `QuantumMatrixTwo R q` satisfies `Matrix.IsQuantumMatrix q`. -/
theorem isQuantumMatrix_genMatrix (q : Rˣ) :
    Matrix.IsQuantumMatrix q (QuantumMatrixTwo.genMatrix (R := R) q) := by
  rw [Matrix.isQuantumMatrix_def, genMatrix_00, genMatrix_01, genMatrix_10, genMatrix_11]
  exact isQuantumMatrixQuadruple_generators q

/-- `Matrix.quantumAdjoint q` on `QuantumMatrixTwo.genMatrix q` agrees with
`QuantumMatrixTwo.adjugateMatrix q`. -/
@[simp, grind =]
theorem quantumAdjoint_genMatrix (q : Rˣ) :
    Matrix.quantumAdjoint q (QuantumMatrixTwo.genMatrix (R := R) q) =
      QuantumMatrixTwo.adjugateMatrix q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `Matrix.quantumDet q` on `QuantumMatrixTwo.genMatrix q` agrees with `QuantumMatrixTwo.qDet q`.
-/
@[simp, grind =]
theorem quantumDet_genMatrix (q : Rˣ) :
    Matrix.quantumDet q (QuantumMatrixTwo.genMatrix (R := R) q) = QuantumMatrixTwo.qDet q := by
  rw [Matrix.quantumDet_def, genMatrix_00, genMatrix_01, genMatrix_10, genMatrix_11, qDet_def]

end QuantumMatrixTwo

namespace QuantumSL2

open _root_.QuantumSL2

variable {R : Type*} [CommRing R]

/-- Canonical $2 \times 2$ generator matrix `((a q, b q), (c q, d q))` over `QuantumSL2 R q`. -/
noncomputable def genMatrix (q : Rˣ) : Matrix (Fin 2) (Fin 2) (QuantumSL2 R q) :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a q else b q) else (if j = 0 then c q else d q)

/-- Equational definition of `QuantumSL2.genMatrix`. -/
theorem genMatrix_def (q : Rˣ) :
    genMatrix (R := R) q = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then a q else b q) else (if j = 0 then c q else d q) := rfl

@[simp, grind =] theorem genMatrix_00 (q : Rˣ) : genMatrix (R := R) q 0 0 = a q := rfl
@[simp, grind =] theorem genMatrix_01 (q : Rˣ) : genMatrix (R := R) q 0 1 = b q := rfl
@[simp, grind =] theorem genMatrix_10 (q : Rˣ) : genMatrix (R := R) q 1 0 = c q := rfl
@[simp, grind =] theorem genMatrix_11 (q : Rˣ) : genMatrix (R := R) q 1 1 = d q := rfl

/-- The canonical $2 \times 2$ generator matrix `QuantumSL2.genMatrix q` satisfies
`Matrix.IsQuantumMatrix q`. -/
theorem isQuantumMatrix_genMatrix (q : Rˣ) :
    Matrix.IsQuantumMatrix q (QuantumSL2.genMatrix (R := R) q) := by
  rw [Matrix.isQuantumMatrix_def, genMatrix_00, genMatrix_01, genMatrix_10, genMatrix_11]
  exact isQuantumMatrixQuadruple_generators q

/-- The quantum determinant of `QuantumSL2.genMatrix q` is `1`. -/
@[simp, grind =]
theorem quantumDet_genMatrix (q : Rˣ) :
    Matrix.quantumDet q (QuantumSL2.genMatrix (R := R) q) = 1 := by
  rw [Matrix.quantumDet_def, genMatrix_00, genMatrix_01, genMatrix_10, genMatrix_11,
    a_mul_d_sub_q_b_mul_c]

end QuantumSL2

namespace QuantumTorus

open _root_.QuantumTorus

/-- The invertible rational parameter `2 ∈ ℚˣ` used for concrete quantum-torus witnesses. -/
def twoUnit : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)

/-- Equational definition of `QuantumTorus.twoUnit`. -/
theorem twoUnit_def : twoUnit = Units.mk0 (2 : ℚ) (by norm_num) := rfl

@[simp, grind =] theorem val_twoUnit : (twoUnit : ℚ) = 2 := rfl

/-- Concrete lower-triangular $2 \times 2$ matrix $\begin{pmatrix} y^2 & 0 \\ x & y^{-2}
\end{pmatrix}$ over `QuantumTorus twoUnit`. -/
noncomputable def witnessQuantumMatrix : Matrix (Fin 2) (Fin 2) (QuantumTorus twoUnit) :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then basis 0 2 else 0)
    else (if j = 0 then basis 1 0 else basis 0 (-2))

/-- Equational definition of `QuantumTorus.witnessQuantumMatrix`. -/
theorem witnessQuantumMatrix_def :
    witnessQuantumMatrix = Matrix.of fun i j ↦
      if i = 0 then (if j = 0 then basis 0 2 else 0)
      else (if j = 0 then basis 1 0 else basis 0 (-2)) := rfl

@[simp, grind =] theorem witnessQuantumMatrix_00 : witnessQuantumMatrix 0 0 = basis 0 2 := rfl
@[simp, grind =] theorem witnessQuantumMatrix_01 : witnessQuantumMatrix 0 1 = 0 := rfl
@[simp, grind =] theorem witnessQuantumMatrix_10 : witnessQuantumMatrix 1 0 = basis 1 0 := rfl
@[simp, grind =] theorem witnessQuantumMatrix_11 : witnessQuantumMatrix 1 1 = basis 0 (-2) := rfl

/-- `QuantumTorus.witnessQuantumMatrix` is a `(twoUnit ^ 2)`-quantum matrix over the noncommutative
rational quantum torus `QuantumTorus twoUnit`. -/
theorem isQuantumMatrix_witnessQuantumMatrix :
    Matrix.IsQuantumMatrix (twoUnit ^ 2) witnessQuantumMatrix := by
  rw [Matrix.isQuantumMatrix_iff]
  simp only [witnessQuantumMatrix_00, witnessQuantumMatrix_01, witnessQuantumMatrix_10,
    witnessQuantumMatrix_11, mul_zero, zero_mul, smul_zero, basis_mul_basis, smul_smul]
  refine ⟨trivial, ?_, trivial, ?_, trivial, ?_⟩
  · norm_num
  · norm_num [zpow_neg]
  · simp

/-- `QuantumTorus.witnessQuantumMatrix` has quantum determinant `1`. -/
@[simp, grind =]
theorem quantumDet_witnessQuantumMatrix :
    Matrix.quantumDet (twoUnit ^ 2) witnessQuantumMatrix = 1 := by
  simp [Matrix.quantumDet_def]

/-- Genuine noncommutativity witness: the `(0, 0)` and `(1, 0)` entries of
`QuantumTorus.witnessQuantumMatrix` do not commute. -/
theorem witnessQuantumMatrix_00_mul_10_ne_10_mul_00 :
    witnessQuantumMatrix 0 0 * witnessQuantumMatrix 1 0 ≠
      witnessQuantumMatrix 1 0 * witnessQuantumMatrix 0 0 := by
  intro h
  have hc := congrArg (coeff 1 2) h
  simp only [witnessQuantumMatrix_00, witnessQuantumMatrix_10, basis_mul_basis, Int.zero_add,
    Int.add_zero, Int.mul_zero, zpow_zero, Units.val_one, one_smul, map_smul, coeff_basis,
    and_self, ↓reduceIte, smul_eq_mul, mul_one] at hc
  norm_num at hc

end QuantumTorus

end Papers.arxiv_2112_15464

end
