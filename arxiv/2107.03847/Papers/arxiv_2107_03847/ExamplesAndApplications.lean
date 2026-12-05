module
/-
Source paper attribution (adapted work):
Bo Yu, Ning Dong, and Qiong Tang, "Existence of The Solution to The Quadratic Bilinear Equation
Arising from A Class of Quadratic Dynamical Systems", arXiv:2107.03847 (v1, 2021),
https://arxiv.org/abs/2107.03847.
Copyright (c) 2021 Bo Yu, Ning Dong, and Qiong Tang. Licensed under Creative Commons Attribution
4.0 International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5,
Disclaimer of Warranties and Limitation of Liability).
Modifications: This file is an AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2107_03847.FixedPointExistence
public import Papers.arxiv_2107_03847.HadamardOrder
public import Papers.arxiv_2107_03847.Preliminaries

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Block-Matrix Diode Transmission-Line Structure, Zero Lower Bound, and Convergence Witness

This module formalizes the block-matrix application from Section 1, the zero lower-bound
specialization of Section 3 Remark (2), and a concrete non-degenerate `Fin 2` intended-domain
joint-satisfiability witness for Theorems 3.1 and 3.2 of Bo Yu, Ning Dong, and Qiong Tang,
*"Existence of The Solution to The Quadratic Bilinear Equation Arising from A Class of Quadratic
Dynamical Systems"* (`arXiv:2107.03847v1`), strictly inside `Papers.arxiv_2107_03847`:

1. **Diode transmission-line block-matrix structure (`\eqref{qb}`, `\eqref{qbs}`)**:
   `circuitStateMatrix` and `circuitQuadraticMatrix` on `n ⊕ n`, proving that taking
   `G = 1` and `F = circuitQuadraticMatrix A₃ A₄` realizes the Kronecker-product quadratic
   term as `(G *ᵥ x) * (F *ᵥ x)`, vanishing on the first `n` coordinates and equal to
   `(x ∘ Sum.inr) * (A₃ *ᵥ (x ∘ Sum.inl) + A₄ *ᵥ (x ∘ Sum.inr))` on the second `n` coordinates.
2. **Section 3 Remark (2) zero lower-bound specialization**:
   `tendsto_qbehIterSeq_solves_qbeh_of_zero_lower` and
   `tendsto_qbehIterSeq_solves_qbeh_vecMulVec_of_zero_lower`, showing that when `0 ≤ D` (in
   particular `D = vecMulVec b b`), setting `Z = 0` automatically satisfies `0 ≤ Z` and
   `0 ≤ Q(Z) = D`, yielding monotone convergence of `qbehIterSeq` to a positive semidefinite
   solution `XStar ≤ X₀`.
3. **Non-degenerate `Fin 2` joint-satisfiability witness for Theorems 3.1 and 3.2**:
   `exists_nondegenerate_fin_two_qbeh_convergence`, exhibiting explicit non-diagonal `2 × 2`
   system matrices `(A, G, F, M, b)` and upper bound `X₀` satisfying Hurwitz stability of `A`,
   non-degeneracy (`A 0 1 ≠ 0`, `G ≠ 0`, `F ≠ 0`, `M ≠ 0`, `b ≠ 0`), Loewner sandwich
   `0 ≤ Q(0)`, `0 ≤ X₀`, `Q(X₀) ≤ 0`, monotone convergence `X_k → XStar` with `Q(XStar) = 0`,
   and the spectral-radius contraction bound `gelfandRadius (L⁻¹ ∘ M_{XStar}) < 1`.

## Main declarations

- `Papers.arxiv_2107_03847.circuitStateMatrix`,
  `Papers.arxiv_2107_03847.circuitQuadraticMatrix`,
  `Papers.arxiv_2107_03847.hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec`,
  `Papers.arxiv_2107_03847.qbshDrift_circuit_inl`,
  `Papers.arxiv_2107_03847.qbshDrift_circuit_inr`.
- `Papers.arxiv_2107_03847.tendsto_qbehIterSeq_solves_qbeh_of_zero_lower`,
  `Papers.arxiv_2107_03847.tendsto_qbehIterSeq_solves_qbeh_vecMulVec_of_zero_lower`.
- `Papers.arxiv_2107_03847.exists_nondegenerate_fin_two_qbeh_convergence`.

## Source correspondence

- Section 1, `\eqref{qb}` and `\eqref{qbs}` (lines 113–150): `circuitStateMatrix`,
  `circuitQuadraticMatrix`, `hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec`,
  `hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec_inl`,
  `hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec_inr`,
  `qbshDrift_circuit_inl`, `qbshDrift_circuit_inr`.
- Section 3, Remark (2) (line 402): `tendsto_qbehIterSeq_solves_qbeh_of_zero_lower`,
  `tendsto_qbehIterSeq_solves_qbeh_vecMulVec_of_zero_lower`.
- Section 3, Theorems 3.1–3.2 (``, ``, lines 328–386):
  `exists_nondegenerate_fin_two_qbeh_convergence`.

## Formalization notes

- None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2107_03847

open Filter Matrix MeasureTheory Topology
open scoped Matrix MatrixOrder

/-! ### 1. Section 1 Block-Matrix Diode Transmission-Line QBSH Structure -/

section CircuitBlockStructure

/-- Block state matrix `[[A₁, A₂], [A₃, A₄]]` on `n ⊕ n` arising in the diode transmission-line
quadratic bilinear system (Section 1, `\eqref{qb}`). -/
@[expose] def circuitStateMatrix {R n : Type*} (A₁ A₂ A₃ A₄ : Matrix n n R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks A₁ A₂ A₃ A₄

@[simp, grind =]
theorem circuitStateMatrix_apply_inl_inl {R n : Type*} (A₁ A₂ A₃ A₄ : Matrix n n R) (i j : n) :
    circuitStateMatrix A₁ A₂ A₃ A₄ (Sum.inl i) (Sum.inl j) = A₁ i j := rfl

@[simp, grind =]
theorem circuitStateMatrix_apply_inl_inr {R n : Type*} (A₁ A₂ A₃ A₄ : Matrix n n R) (i j : n) :
    circuitStateMatrix A₁ A₂ A₃ A₄ (Sum.inl i) (Sum.inr j) = A₂ i j := rfl

@[simp, grind =]
theorem circuitStateMatrix_apply_inr_inl {R n : Type*} (A₁ A₂ A₃ A₄ : Matrix n n R) (i j : n) :
    circuitStateMatrix A₁ A₂ A₃ A₄ (Sum.inr i) (Sum.inl j) = A₃ i j := rfl

@[simp, grind =]
theorem circuitStateMatrix_apply_inr_inr {R n : Type*} (A₁ A₂ A₃ A₄ : Matrix n n R) (i j : n) :
    circuitStateMatrix A₁ A₂ A₃ A₄ (Sum.inr i) (Sum.inr j) = A₄ i j := rfl

/-- Block quadratic factor matrix `[[0, 0], [A₃, A₄]]` on `n ⊕ n` in the Hadamard-product
reformulation of the diode transmission-line system (Section 1, `\eqref{qbs}`). -/
@[expose] def circuitQuadraticMatrix {R n : Type*} [Zero R] (A₃ A₄ : Matrix n n R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  Matrix.fromBlocks 0 0 A₃ A₄

@[simp, grind =]
theorem circuitQuadraticMatrix_apply_inl_inl {R n : Type*} [Zero R] (A₃ A₄ : Matrix n n R)
    (i j : n) :
    circuitQuadraticMatrix A₃ A₄ (Sum.inl i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem circuitQuadraticMatrix_apply_inl_inr {R n : Type*} [Zero R] (A₃ A₄ : Matrix n n R)
    (i j : n) :
    circuitQuadraticMatrix A₃ A₄ (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem circuitQuadraticMatrix_apply_inr_inl {R n : Type*} [Zero R] (A₃ A₄ : Matrix n n R)
    (i j : n) :
    circuitQuadraticMatrix A₃ A₄ (Sum.inr i) (Sum.inl j) = A₃ i j := rfl

@[simp, grind =]
theorem circuitQuadraticMatrix_apply_inr_inr {R n : Type*} [Zero R] (A₃ A₄ : Matrix n n R)
    (i j : n) :
    circuitQuadraticMatrix A₃ A₄ (Sum.inr i) (Sum.inr j) = A₄ i j := rfl

/-- Taking `G = 1` and `F = circuitQuadraticMatrix A₃ A₄` realizes the Kronecker-product
quadratic vector `H *ᵥ (x ⊗ x)` on `n ⊕ n` as the Hadamard product
`x * (circuitQuadraticMatrix A₃ A₄ *ᵥ x)`. -/
theorem hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec
    {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A₃ A₄ : Matrix n n R) (x : n ⊕ n → R) :
    hadamardKroneckerMatrix (1 : Matrix (n ⊕ n) (n ⊕ n) R) (circuitQuadraticMatrix A₃ A₄) *ᵥ
        (fun ij : (n ⊕ n) × (n ⊕ n) ↦ x ij.1 * x ij.2) =
      x * (circuitQuadraticMatrix A₃ A₄ *ᵥ x) := by
  rw [hadamardKroneckerMatrix_mulVec, one_mulVec]

/-- On the first `n` coordinates (`Sum.inl i`), the block quadratic term
`hadamardKroneckerMatrix 1 (circuitQuadraticMatrix A₃ A₄) *ᵥ (x ⊗ x)` vanishes identically. -/
@[simp]
theorem hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec_inl
    {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A₃ A₄ : Matrix n n R) (x : n ⊕ n → R) (i : n) :
    (hadamardKroneckerMatrix (1 : Matrix (n ⊕ n) (n ⊕ n) R) (circuitQuadraticMatrix A₃ A₄) *ᵥ
        (fun ij : (n ⊕ n) × (n ⊕ n) ↦ x ij.1 * x ij.2)) (Sum.inl i) = 0 := by
  rw [hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec]
  simp [mulVec, dotProduct]

/-- On the second `n` coordinates (`Sum.inr i`), the block quadratic term
`hadamardKroneckerMatrix 1 (circuitQuadraticMatrix A₃ A₄) *ᵥ (x ⊗ x)` evaluates to
`x (Sum.inr i) * ((A₃ *ᵥ (x ∘ Sum.inl)) i + (A₄ *ᵥ (x ∘ Sum.inr)) i)`. -/
theorem hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec_inr
    {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]
    (A₃ A₄ : Matrix n n R) (x : n ⊕ n → R) (i : n) :
    (hadamardKroneckerMatrix (1 : Matrix (n ⊕ n) (n ⊕ n) R) (circuitQuadraticMatrix A₃ A₄) *ᵥ
        (fun ij : (n ⊕ n) × (n ⊕ n) ↦ x ij.1 * x ij.2)) (Sum.inr i) =
      x (Sum.inr i) * ((A₃ *ᵥ (x ∘ Sum.inl)) i + (A₄ *ᵥ (x ∘ Sum.inr)) i) := by
  rw [hadamardKroneckerMatrix_one_circuitQuadraticMatrix_mulVec]
  simp [mulVec, dotProduct]

/-- On the first `n` state coordinates (`Sum.inl i`), the diode transmission-line QBSH drift has
no quadratic contribution. -/
theorem qbshDrift_circuit_inl {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ A₃ A₄ : Matrix n n ℝ) (M : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (b x : n ⊕ n → ℝ) (u : ℝ) (i : n) :
    qbshDrift (circuitStateMatrix A₁ A₂ A₃ A₄) 1 (circuitQuadraticMatrix A₃ A₄) M b x u
        (Sum.inl i) =
      (A₁ *ᵥ (x ∘ Sum.inl)) i + (A₂ *ᵥ (x ∘ Sum.inr)) i +
        u * (M *ᵥ x) (Sum.inl i) + u * b (Sum.inl i) := by
  simp [qbshDrift_apply, mulVec, dotProduct]

/-- On the second `n` state coordinates (`Sum.inr i`), the diode transmission-line QBSH drift
reduces to the Hadamard product of `x ∘ Sum.inr` with
`A₃ *ᵥ (x ∘ Sum.inl) + A₄ *ᵥ (x ∘ Sum.inr)`. -/
theorem qbshDrift_circuit_inr {n : Type*} [Fintype n] [DecidableEq n]
    (A₁ A₂ A₃ A₄ : Matrix n n ℝ) (M : Matrix (n ⊕ n) (n ⊕ n) ℝ)
    (b x : n ⊕ n → ℝ) (u : ℝ) (i : n) :
    qbshDrift (circuitStateMatrix A₁ A₂ A₃ A₄) 1 (circuitQuadraticMatrix A₃ A₄) M b x u
        (Sum.inr i) =
      (A₃ *ᵥ (x ∘ Sum.inl)) i + (A₄ *ᵥ (x ∘ Sum.inr)) i +
        x (Sum.inr i) * ((A₃ *ᵥ (x ∘ Sum.inl)) i + (A₄ *ᵥ (x ∘ Sum.inr)) i) +
        u * (M *ᵥ x) (Sum.inr i) + u * b (Sum.inr i) := by
  simp [qbshDrift_apply, mulVec, dotProduct, Matrix.one_apply]

end CircuitBlockStructure

/-! ### 2. Section 3 Remark (2): Zero Lower-Bound Specialization -/

section ZeroLowerBound

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Section 3 Remark (2) zero lower-bound specialization**: when `A` is Hurwitz stable, `0 ≤ D`,
`0 ≤ X₀`, and `qbehResidual A G F M D X₀ ≤ 0`, choosing `Z = 0` automatically satisfies `0 ≤ Z` and
`0 ≤ qbehResidual A G F M D Z = D`, so `qbehIterSeq hA G F M D X₀` converges monotonically to a
positive semidefinite solution `XStar ≤ X₀` of `qbehResidual A G F M D XStar = 0`. -/
theorem tendsto_qbehIterSeq_solves_qbeh_of_zero_lower {A G F M D X₀ : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (hD : 0 ≤ D) (hX₀ : 0 ≤ X₀)
    (hQX₀ : qbehResidual A G F M D X₀ ≤ 0) :
    ∃ XStar : Matrix n n ℝ,
      Tendsto (qbehIterSeq hA G F M D X₀) atTop (𝓝 XStar) ∧
        0 ≤ XStar ∧ XStar ≤ X₀ ∧ qbehResidual A G F M D XStar = 0 := by
  have hQZ : 0 ≤ qbehResidual A G F M D 0 := by
    rwa [qbehResidual_zero]
  rcases tendsto_qbehIterSeq_solves_qbeh hA le_rfl hQZ hX₀ hQX₀ with
    ⟨XStar, htend, hXStar, -, hQStar⟩
  have hXStar_le_X₀ : XStar ≤ X₀ := by
    refine loewner_ge_of_tendsto htend (Filter.Eventually.of_forall fun k ↦ ?_)
    induction k with
    | zero => exact (qbehIterSeq_zero hA G F M D X₀).le
    | succ k ih =>
      exact ((qbehIterSeq_monotone_invariants hA le_rfl hQZ hX₀ hQX₀ k).1).trans ih
  exact ⟨XStar, htend, hXStar, hXStar_le_X₀, hQStar⟩

/-- **Single-input `D = vecMulVec b b` specialization of Remark (2)**: since `0 ≤ vecMulVec b b`
holds unconditionally, any `0 ≤ X₀` with `qbehResidual A G F M (vecMulVec b b) X₀ ≤ 0` yields
monotone convergence of `qbehIterSeq` to a positive semidefinite solution `XStar ≤ X₀`. -/
theorem tendsto_qbehIterSeq_solves_qbeh_vecMulVec_of_zero_lower {A G F M : Matrix n n ℝ}
    (b : n → ℝ) (hA : A.IsHurwitzStable) {X₀ : Matrix n n ℝ} (hX₀ : 0 ≤ X₀)
    (hQX₀ : qbehResidual A G F M (vecMulVec b b) X₀ ≤ 0) :
    ∃ XStar : Matrix n n ℝ,
      Tendsto (qbehIterSeq hA G F M (vecMulVec b b) X₀) atTop (𝓝 XStar) ∧
        0 ≤ XStar ∧ XStar ≤ X₀ ∧ qbehResidual A G F M (vecMulVec b b) XStar = 0 := by
  have hD : 0 ≤ vecMulVec b b := by
    rw [Matrix.nonneg_iff_posSemidef]
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star b
  exact tendsto_qbehIterSeq_solves_qbeh_of_zero_lower hA hD hX₀ hQX₀

end ZeroLowerBound

/-! ### 3. Concrete Non-Degenerate `Fin 2` Joint-Satisfiability Witness -/

section FinTwoJointWitness

open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal

private lemma l2_opNorm_fin_two_bottom_right_le (Y : Matrix (Fin 2) (Fin 2) ℝ)
    (h00 : Y 0 0 = 0) (h01 : Y 0 1 = 0) (h10 : Y 1 0 = 0) :
    ‖Y‖ ≤ |Y 1 1| := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) Y).opNorm_le_bound (abs_nonneg _) fun x ↦ ?_
  change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (Y *ᵥ x)‖ ≤ |Y 1 1| * ‖x‖
  have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs]
  have hy_sq :
      ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (Y *ᵥ x)‖ ^ 2 ≤ (|Y 1 1| * ‖x‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (Y *ᵥ x.ofLp) 0 ^ 2 + (Y *ᵥ x.ofLp) 1 ^ 2 ≤ (|Y 1 1| * ‖x‖) ^ 2
    simp only [mulVec, dotProduct, Fin.sum_univ_two, h00, h01, h10, zero_mul, add_zero, zero_add,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have h0 : (0 : ℝ) ≤ |Y 1 1| ^ 2 * x.ofLp 0 ^ 2 := by positivity
    calc
      (Y 1 1 * x.ofLp 1) ^ 2 = |Y 1 1| ^ 2 * x.ofLp 1 ^ 2 := by rw [mul_pow, sq_abs]
      _ ≤ |Y 1 1| ^ 2 * x.ofLp 0 ^ 2 + |Y 1 1| ^ 2 * x.ofLp 1 ^ 2 := le_add_of_nonneg_left h0
      _ = |Y 1 1| ^ 2 * ‖x‖ ^ 2 := by rw [hnorm_sq]; ring
      _ = (|Y 1 1| * ‖x‖) ^ 2 := by ring
  nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Y *ᵥ x)),
    mul_nonneg (abs_nonneg (Y 1 1)) (norm_nonneg x)]

private lemma l2_opNorm_exp_witness_le {v : ℝ} (hv : 0 ≤ v) :
    ‖NormedSpace.exp (v • (Matrix.of ![![(-4 : ℝ), 1], ![1, -4]]))‖ ≤ Real.exp (-3 * v) := by
  let : NormedAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-4 : ℝ), 1], ![1, -4]]
  let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 1], ![1, 0]]
  have hA_eq : A = (-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) + E := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, E]
  have hE_norm : ‖E‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) E).opNorm_le_bound zero_le_one fun x ↦ ?_
    change ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (E *ᵥ x)‖ ≤ 1 * ‖x‖
    have hnorm_sq : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two, Real.norm_eq_abs]
    have he_sq : ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (E *ᵥ x)‖ ^ 2 ≤ (1 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs, sq_abs]
      change (E *ᵥ x.ofLp) 0 ^ 2 + (E *ᵥ x.ofLp) 1 ^ 2 ≤ (1 * ‖x‖) ^ 2
      simp only [E, mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero]
      rw [hnorm_sq]
      linarith
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 2) ℝ).symm (E *ᵥ x)), norm_nonneg x]
  have hcomm : Commute (v • ((-4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) (v • E) := by
    simp [Commute, SemiconjBy, smul_smul, mul_comm]
  have hexp :
      NormedSpace.exp (v • A) =
        NormedSpace.exp ((-4 * v) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * NormedSpace.exp (v • E) := by
    rw [hA_eq, smul_add, NormedSpace.exp_add_of_commute hcomm, smul_smul, mul_comm v (-4)]
  calc
    ‖NormedSpace.exp (v • A)‖
      ≤ ‖NormedSpace.exp ((-4 * v) • (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ *
          ‖NormedSpace.exp (v • E)‖ := by
        rw [hexp]
        exact l2_opNorm_mul _ _
    _ ≤ Real.exp (-4 * v) * Real.exp ‖v • E‖ := by
      refine mul_le_mul
        (TauCeti.norm_exp_smul_one_le Matrix.l2_opNorm_one_le (-4 * v))
        (TauCeti.norm_exp_le_exp_norm Matrix.l2_opNorm_one_le (v • E))
        (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ Real.exp (-4 * v) * Real.exp v := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_nonneg _)
      rw [norm_smul, Real.norm_of_nonneg hv]
      exact mul_le_of_le_one_right hv hE_norm
    _ = Real.exp (-3 * v) := by
      rw [← Real.exp_add]
      ring_nf

private lemma l2_opNorm_inv_lyapunov_witness_le
    (hA : (Matrix.of ![![(-4 : ℝ), 1], ![1, -4]]).IsHurwitzStable) :
    ‖(continuousLyapunovCLE hA).symm.toContinuousLinearMap‖ ≤ 1 / 6 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-4 : ℝ), 1], ![1, -4]]
  have hAT : Aᵀ = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun B ↦ ?_
  change ‖(continuousLyapunovCLE hA).symm B‖ ≤ 1 / 6 * ‖B‖
  rw [continuousLyapunovCLE_symm_apply, norm_neg, infiniteLyapunovIntegral_def]
  have hdom : ∀ v ∈ Set.Ici (0 : ℝ),
      ‖NormedSpace.exp (v • A) * B * NormedSpace.exp (v • Aᵀ)‖ ≤
        ‖B‖ * Real.exp (-6 * v) := by
    intro v hv
    rw [hAT]
    calc
      ‖NormedSpace.exp (v • A) * B * NormedSpace.exp (v • A)‖
        ≤ ‖NormedSpace.exp (v • A) * B‖ * ‖NormedSpace.exp (v • A)‖ := l2_opNorm_mul _ _
      _ ≤ ‖NormedSpace.exp (v • A)‖ * ‖B‖ * ‖NormedSpace.exp (v • A)‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _)
      _ ≤ Real.exp (-3 * v) * ‖B‖ * Real.exp (-3 * v) := by
        refine mul_le_mul
          (mul_le_mul_of_nonneg_right (l2_opNorm_exp_witness_le hv) (norm_nonneg B))
          (l2_opNorm_exp_witness_le hv) (norm_nonneg _) (by positivity)
      _ = ‖B‖ * (Real.exp (-3 * v) * Real.exp (-3 * v)) := by ring
      _ = ‖B‖ * Real.exp (-6 * v) := by
        rw [← Real.exp_add]
        ring_nf
  have hderiv : ∀ v : ℝ, HasDerivAt (fun t : ℝ ↦ -1 / 6 * Real.exp (-6 * t))
      (Real.exp (-6 * v)) v := fun v ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-6 * t)) (Real.exp (-6 * v) * (-6 * 1)) v :=
      (Real.hasDerivAt_exp (-6 * v)).comp v ((hasDerivAt_id v).const_mul (-6))
    exact (h1.const_mul (-1 / 6 : ℝ)).congr_deriv (by ring)
  have htend_zero : Tendsto (fun t : ℝ ↦ -1 / 6 * Real.exp (-6 * t)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun t : ℝ ↦ -6 * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by norm_num : (-6 : ℝ) < 0) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp hlim).const_mul (-1 / 6 : ℝ)
  have hint_ioi : IntegrableOn (fun v : ℝ ↦ Real.exp (-6 * v)) (Set.Ioi (0 : ℝ)) :=
    MeasureTheory.integrableOn_Ioi_deriv_of_nonneg
      (by fun_prop) (fun v _ ↦ hderiv v) (fun v _ ↦ Real.exp_nonneg _) htend_zero
  have hint_exp : IntegrableOn (fun v : ℝ ↦ ‖B‖ * Real.exp (-6 * v)) (Set.Ici (0 : ℝ)) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    exact hint_ioi.const_mul _
  have hint_val :
      (∫ v in Set.Ici (0 : ℝ), ‖B‖ * Real.exp (-6 * v)) = 1 / 6 * ‖B‖ := by
    rw [integral_Ici_eq_integral_Ioi, MeasureTheory.integral_const_mul]
    have hftc :
        (∫ v in Set.Ioi (0 : ℝ), Real.exp (-6 * v)) = 0 - (-1 / 6 * Real.exp (-6 * 0)) :=
      integral_Ioi_of_hasDerivAt_of_tendsto
        (by fun_prop) (fun v _ ↦ hderiv v) hint_ioi htend_zero
    rw [hftc]
    norm_num
    ring
  calc
    ‖∫ v in Set.Ici (0 : ℝ), NormedSpace.exp (v • A) * B * NormedSpace.exp (v • Aᵀ)‖
      ≤ ∫ v in Set.Ici (0 : ℝ), ‖NormedSpace.exp (v • A) * B * NormedSpace.exp (v • Aᵀ)‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ v in Set.Ici (0 : ℝ), ‖B‖ * Real.exp (-6 * v) :=
      MeasureTheory.setIntegral_mono_on
        (hA.integrableOn_exp_smul_mul_exp_smul_transpose B).norm hint_exp measurableSet_Ici hdom
    _ = 1 / 6 * ‖B‖ := hint_val

private lemma sum_entries_fin_two_abs_le (Δ : Matrix (Fin 2) (Fin 2) ℝ) :
    |Δ 0 0 + Δ 0 1 + Δ 1 0 + Δ 1 1| ≤ 2 * ‖Δ‖ := by
  let v : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 1]
  have hv_sq : ‖v‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [v, Fin.sum_univ_two, Real.norm_eq_abs]
    norm_num
  have hinner :
      @inner ℝ _ _ v ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Δ *ᵥ v)) =
        Δ 0 0 + Δ 0 1 + Δ 1 0 + Δ 1 1 := by
    simp [v, PiLp.inner_apply, Fin.sum_univ_two, mulVec, dotProduct]
    ring
  calc
    |Δ 0 0 + Δ 0 1 + Δ 1 0 + Δ 1 1|
      = |@inner ℝ _ _ v ((EuclideanSpace.equiv (Fin 2) ℝ).symm (Δ *ᵥ v))| := by rw [hinner]
    _ ≤ ‖v‖ * ‖(EuclideanSpace.equiv (Fin 2) ℝ).symm (Δ *ᵥ v)‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Δ‖ * ‖v‖) :=
      mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec Δ v) (norm_nonneg v)
    _ = ‖Δ‖ * ‖v‖ ^ 2 := by ring
    _ = 2 * ‖Δ‖ := by rw [hv_sq]; ring

private lemma l2_opNorm_frechet_witness_le {XStar : Matrix (Fin 2) (Fin 2) ℝ}
    (hXStar0 : 0 ≤ XStar)
    (hXStar_le : XStar ≤ Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]]) :
    ‖frechetQBEHOperator
      (Matrix.of ![![(1 : ℝ), 0], ![1, 1]])
      (Matrix.of ![![(0 : ℝ), 0], ![1, 1]])
      (Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]])
      XStar‖ ≤ 17 / 4 := by
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 1]]
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]]
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]]
  have hquad_nonneg : ∀ v : Fin 2 → ℝ, 0 ≤ v ⬝ᵥ (XStar *ᵥ v) := fun v ↦ by
    simpa only [star_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp hXStar0).dotProduct_mulVec_nonneg v
  have hquad_le : ∀ v : Fin 2 → ℝ, v ⬝ᵥ (XStar *ᵥ v) ≤ v ⬝ᵥ (X₀ *ᵥ v) := fun v ↦ by
    have hq :=
      (Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr hXStar_le)).dotProduct_mulVec_nonneg v
    simp only [star_trivial, sub_mulVec, dotProduct_sub] at hq
    linarith
  have hF_11_nonneg : 0 ≤ (F * XStar * Fᵀ) 1 1 := by
    have h := hquad_nonneg ![1, 1]
    have heq : (F * XStar * Fᵀ) 1 1 = ![1, 1] ⬝ᵥ (XStar *ᵥ ![1, 1]) := by
      simp [F, Matrix.mul_apply, vecMul, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    linarith
  have hF_11_le : (F * XStar * Fᵀ) 1 1 ≤ 1 := by
    have h := hquad_le ![1, 1]
    have heq1 : (F * XStar * Fᵀ) 1 1 = ![1, 1] ⬝ᵥ (XStar *ᵥ ![1, 1]) := by
      simp [F, Matrix.mul_apply, vecMul, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    have heq0 : ![1, 1] ⬝ᵥ (X₀ *ᵥ ![1, 1]) = 1 := by
      simp [X₀, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    linarith
  have hG_11_abs : |(G * XStar * Gᵀ) 1 1| ≤ 1 := by
    have h0 := hquad_nonneg ![1, 1]
    have h1 := hquad_le ![1, 1]
    have heq1 : (G * XStar * Gᵀ) 1 1 = ![1, 1] ⬝ᵥ (XStar *ᵥ ![1, 1]) := by
      simp [G, Matrix.mul_apply, vecMul, dotProduct, mulVec, Fin.sum_univ_two]
      ring
    have heq0 : ![1, 1] ⬝ᵥ (X₀ *ᵥ ![1, 1]) = 1 := by
      simp [X₀, dotProduct, mulVec, Fin.sum_univ_two]
      norm_num
    rw [abs_le]
    constructor <;> linarith
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun Δ ↦ ?_
  rw [frechetQBEHOperator_apply]
  have hM_term : ‖M * Δ * Mᵀ‖ ≤ 1 / 4 * ‖Δ‖ := by
    have heq : M * Δ * Mᵀ = ((1 : ℝ) / 4) • Δ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [M, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two] <;>
        ring
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hT1 : ‖(G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ)‖ ≤ 2 * ‖Δ‖ := by
    have hle := l2_opNorm_fin_two_bottom_right_le ((G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ))
      (by simp [F, Matrix.mul_apply, transpose_apply, vecMul, dotProduct, Fin.sum_univ_two])
      (by simp [F, Matrix.mul_apply, transpose_apply, vecMul, dotProduct, Fin.sum_univ_two])
      (by simp [F, Matrix.mul_apply, transpose_apply, vecMul, dotProduct, Fin.sum_univ_two])
    have hent : |((G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ)) 1 1| ≤ 2 * ‖Δ‖ := by
      rw [hadamard_apply, abs_mul]
      have hFΔ : |(F * Δ * Fᵀ) 1 1| ≤ 2 * ‖Δ‖ := by
        have heq : (F * Δ * Fᵀ) 1 1 = Δ 0 0 + Δ 0 1 + Δ 1 0 + Δ 1 1 := by
          simp [F, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
          ring
        rw [heq]
        exact sum_entries_fin_two_abs_le Δ
      calc
        |(G * XStar * Gᵀ) 1 1| * |(F * Δ * Fᵀ) 1 1| ≤ 1 * (2 * ‖Δ‖) :=
          mul_le_mul hG_11_abs hFΔ (abs_nonneg _) zero_le_one
        _ = 2 * ‖Δ‖ := one_mul _
    exact hle.trans hent
  have hT2 : ‖(G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ)‖ ≤ 2 * ‖Δ‖ := by
    have hle := l2_opNorm_fin_two_bottom_right_le ((G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ))
      (by simp [F, Matrix.mul_apply, transpose_apply, vecMul, dotProduct, Fin.sum_univ_two])
      (by simp [F, Matrix.mul_apply, transpose_apply, vecMul, dotProduct, Fin.sum_univ_two])
      (by simp [F, Matrix.mul_apply, transpose_apply, vecMul, dotProduct, Fin.sum_univ_two])
    have hent : |((G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ)) 1 1| ≤ 2 * ‖Δ‖ := by
      rw [hadamard_apply, abs_mul]
      have hGΔ : |(G * Δ * Gᵀ) 1 1| ≤ 2 * ‖Δ‖ := by
        have heq : (G * Δ * Gᵀ) 1 1 = Δ 0 0 + Δ 0 1 + Δ 1 0 + Δ 1 1 := by
          simp [G, Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
          ring
        rw [heq]
        exact sum_entries_fin_two_abs_le Δ
      have hF_abs : |(F * XStar * Fᵀ) 1 1| ≤ 1 := by
        rwa [abs_of_nonneg hF_11_nonneg]
      calc
        |(G * Δ * Gᵀ) 1 1| * |(F * XStar * Fᵀ) 1 1| ≤ (2 * ‖Δ‖) * 1 :=
          mul_le_mul hGΔ hF_abs (abs_nonneg _) (by positivity)
        _ = 2 * ‖Δ‖ := mul_one _
    exact hle.trans hent
  calc
    ‖M * Δ * Mᵀ + ((G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ)) + ((G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ))‖
      ≤ ‖M * Δ * Mᵀ + ((G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ))‖ +
          ‖(G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ)‖ := norm_add_le _ _
    _ ≤ ‖M * Δ * Mᵀ‖ + ‖(G * XStar * Gᵀ) ⊙ (F * Δ * Fᵀ)‖ +
          ‖(G * Δ * Gᵀ) ⊙ (F * XStar * Fᵀ)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ 1 / 4 * ‖Δ‖ + 2 * ‖Δ‖ + 2 * ‖Δ‖ :=
      add_le_add (add_le_add hM_term hT1) hT2
    _ = 17 / 4 * ‖Δ‖ := by ring

/-- **Intended-domain joint-satisfiability witness for Theorems 3.1 and 3.2**: there exist
genuinely non-diagonal `2 × 2` system matrices `(A, G, F, M, b)` with Hurwitz-stable `A`
(`A 0 1 ≠ 0`), nonzero `G, F, M, b`, lower bound `Z = 0`, and upper bound `X₀ = (1 / 2) • 1` such
that `0 ≤ qbehResidual A G F M (vecMulVec b b) 0`, `0 ≤ X₀`, and
`qbehResidual A G F M (vecMulVec b b) X₀ ≤ 0` hold simultaneously, `qbehIterSeq` converges
monotonically to a positive semidefinite solution `XStar ≤ X₀` of
`qbehResidual A G F M D XStar = 0`, and
`gelfandRadius ((continuousLyapunovCLE hA).symm ∘ frechetQBEHOperator G F M XStar) < 1`. -/
theorem exists_nondegenerate_fin_two_qbeh_convergence :
    ∃ (A G F M X₀ : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ) (hA : A.IsHurwitzStable),
      A 0 1 ≠ 0 ∧ G ≠ 0 ∧ F ≠ 0 ∧ M ≠ 0 ∧ b ≠ 0 ∧
      0 ≤ qbehResidual A G F M (vecMulVec b b) 0 ∧
      0 ≤ X₀ ∧
      qbehResidual A G F M (vecMulVec b b) X₀ ≤ 0 ∧
      ∃ XStar : Matrix (Fin 2) (Fin 2) ℝ,
        Tendsto (qbehIterSeq hA G F M (vecMulVec b b) X₀) atTop (𝓝 XStar) ∧
        0 ≤ XStar ∧
        XStar ≤ X₀ ∧
        qbehResidual A G F M (vecMulVec b b) XStar = 0 ∧
        gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
          (frechetQBEHOperator G F M XStar)) < 1 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(-4 : ℝ), 1], ![1, -4]]
  let G : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 0], ![1, 1]]
  let F : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(0 : ℝ), 0], ![1, 1]]
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]]
  let X₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ) / 2, 0], ![0, 1 / 2]]
  let b : Fin 2 → ℝ := ![1, 1]
  have hA : A.IsHurwitzStable := by
    rw [isHurwitzStable_fin_two_iff]
    simp [A, trace, Fin.sum_univ_two, det_fin_two]
    norm_num
  have hA01 : A 0 1 ≠ 0 := by simp [A]
  have hG : G ≠ 0 := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp [G] at h00
  have hF : F ≠ 0 := fun h ↦ by
    have h10 := congr_fun₂ h 1 0
    simp [F] at h10
  have hM : M ≠ 0 := fun h ↦ by
    have h00 := congr_fun₂ h 0 0
    simp [M] at h00
  have hb : b ≠ 0 := fun h ↦ by
    have hb0 := congrFun h 0
    simp [b] at hb0
  have hQZ : 0 ≤ qbehResidual A G F M (vecMulVec b b) 0 := by
    rw [qbehResidual_zero, Matrix.nonneg_iff_posSemidef]
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star b
  have hX₀ : 0 ≤ X₀ := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hX₀_eq : X₀ = !![(1 : ℝ) / 2, 0; 0, 1 / 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [hX₀_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  have hQX₀ : qbehResidual A G F M (vecMulVec b b) X₀ ≤ 0 := by
    rw [← sub_nonneg, zero_sub, Matrix.nonneg_iff_posSemidef]
    have hnegQ_eq :
        -qbehResidual A G F M (vecMulVec b b) X₀ = !![(23 : ℝ) / 8, -2; -2, 15 / 8] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qbehResidual_def, A, G, F, M, X₀, b, vecMulVec, hadamard_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.vecHead, Matrix.vecTail] <;>
        norm_num
    rw [hnegQ_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_iff_isSymm.mpr (by ext i j; fin_cases i <;> fin_cases j <;> rfl),
      fun x ↦ ?_⟩
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg (16 * x 0 - 15 * x 1), sq_nonneg (x 0)]
  rcases tendsto_qbehIterSeq_solves_qbeh_vecMulVec_of_zero_lower b hA hX₀ hQX₀ with
    ⟨XStar, htend, hXStar0, hXStar_le, hQStar⟩
  have hrho :
      gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
        (frechetQBEHOperator G F M XStar)) < 1 := by
    calc
      gelfandRadius ((continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
          (frechetQBEHOperator G F M XStar))
        ≤ ‖(continuousLyapunovCLE hA).symm.toContinuousLinearMap.comp
            (frechetQBEHOperator G F M XStar)‖ := gelfandRadius_le_norm _
      _ ≤ ‖(continuousLyapunovCLE hA).symm.toContinuousLinearMap‖ *
            ‖frechetQBEHOperator G F M XStar‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (1 / 6) * (17 / 4) :=
        mul_le_mul (l2_opNorm_inv_lyapunov_witness_le hA)
          (l2_opNorm_frechet_witness_le hXStar0 hXStar_le)
          (ContinuousLinearMap.opNorm_nonneg _) (by norm_num)
      _ < 1 := by norm_num
  exact ⟨A, G, F, M, X₀, b, hA, hA01, hG, hF, hM, hb, hQZ, hX₀, hQX₀,
    XStar, htend, hXStar0, hXStar_le, hQStar, hrho⟩

end FinTwoJointWitness

end Papers.arxiv_2107_03847
