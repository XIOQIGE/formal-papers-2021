module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shima Sadat Mousavi, Somayeh Bahrami,
   Anastasios Kouvelas, "Synthesis of Output-Feedback Controllers for Mixed Traffic Systems in
   Presence of Disturbances and Uncertainties", arXiv:2107.13216v1,
   https://arxiv.org/abs/2107.13216. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import PaperLib.Analysis.OperatorSpace.Defs

import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.SchurComplement

/-!
# Matrix Norm Inequalities and Schur Complements

This module formalizes the matrix-analytic prerequisites used in the stability, $H_\infty$
synthesis, and robust $H_\infty$ synthesis of mixed traffic controllers:

1. **Operator and Frobenius norms (`Fact 1` and `Fact 2`)**:
   - The Euclidean operator norm `Matrix.l2OpNorm` is bounded above by the Frobenius norm
     `frobNorm` (`l2OpNorm_le_frobNorm`), repairing the strict inequality `<` stated in the
     source paper (disproved on `0` and rank-one matrices in `not_l2OpNorm_lt_frobNorm_zero`
     and `not_l2OpNorm_lt_frobNorm_rankOne`).
   - Characterization `Matrix.l2OpNorm A ≤ 1 ↔ (1 - Aᵀ * A).PosSemidef` (`l2OpNorm_le_one_iff`).
2. **Matrix Young inequality and Schur complements (`Lemma 2` and `Lemma 3`)**:
   - Young's matrix inequality `D * F * S + (D * F * S)ᵀ ≤ ε⁻¹ • (D * Dᵀ) + ε • (Sᵀ * S)`
     for any `ε > 0` when `(1 - Fᵀ * F).PosSemidef` (`young_matrix_ineq`).
   - Block positive-definiteness Schur complement equivalences (`posDef_fromBlocks₁₁`,
     `posDef_fromBlocks₂₂`, `schur_negDef_iff`) under `W₁ = W₁ᵀ` and `W₂ ≻ 0`, together with the
     counterexample `not_schur_negDef_of_posDef_left` showing that assuming only `W₁ ≻ 0`
     without `W₂ ≻ 0` is insufficient, plus a scaled diagonal-dominance `PosDef` criterion.

## Source correspondence

- `\label{fact}` (Section II, Fact 1): `l2OpNorm_le_frobNorm`, `not_l2OpNorm_lt_frobNorm_zero`,
  `not_l2OpNorm_lt_frobNorm_rankOne`.
- `\label{fact1}` (Section II, Fact 2): `l2OpNorm_le_one_iff`.
- `\label{young}` (Appendix, Lemma 2): `young_matrix_ineq`, `exists_young_matrix_ineq`.
- `\label{schur}` (Appendix, Lemma 3): `schur_negDef_iff`, `not_schur_negDef_of_posDef_left`.

## Formalization Notes

- Fact 1 (`\label{fact}`) asserts strict inequality `‖A‖ < ‖A‖_F` for every `A ∈ ℝ^{n×n}`; this
  fails with equality on `0` and all rank-one matrices (`not_l2OpNorm_lt_frobNorm_zero`,
  `not_l2OpNorm_lt_frobNorm_rankOne`). The sharp bound is `‖A‖ ≤ ‖A‖_F`.
- Lemma 3 (`\label{schur}`) states `W₁ = W₁ᵀ ≻ 0` instead of `W₁ = W₁ᵀ` and `W₂ = W₂ᵀ ≻ 0`
  (`not_schur_negDef_of_posDef_left`).
-/

@[expose] public section

namespace Papers.arxiv_2107_13216

open Matrix Filter
open scoped MatrixOrder Topology

/-! ### 1. Operator and Frobenius Norms (`Fact 1` and `Fact 2`) -/

section NormsAndFacts

/-- The Frobenius norm `‖A‖_F = √(∑ i, ∑ j, (A i j)^2)` of a real matrix `A : Matrix m n ℝ`. -/
noncomputable def frobNorm {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) : ℝ :=
  Real.sqrt (∑ i : m, ∑ j : n, (A i j) ^ 2)

lemma frobNorm_nonneg {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    0 ≤ frobNorm A :=
  Real.sqrt_nonneg _

lemma frobNorm_sq {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℝ) :
    frobNorm A ^ 2 = ∑ i : m, ∑ j : n, (A i j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma euclideanSpace_norm_sq_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : EuclideanSpace ℝ n) :
    ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ^ 2 = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.mulVec, dotProduct]

/-- **Sharp Fact 1**: For any real matrix `A : Matrix m n ℝ`, its Euclidean operator norm is bounded
above by its Frobenius norm: `Matrix.l2OpNorm A ≤ frobNorm A`. -/
theorem l2OpNorm_le_frobNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    Matrix.l2OpNorm A ≤ frobNorm A := by
  rw [Matrix.l2OpNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (frobNorm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (frobNorm_nonneg A) (norm_nonneg x))).mp ?_
  change ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ x)‖ ^ 2 ≤ (frobNorm A * ‖x‖) ^ 2
  rw [euclideanSpace_norm_sq_mulVec, mul_pow, frobNorm_sq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simpa only [Real.norm_eq_abs, sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ x j)

/-- Counterexample to the strict inequality `‖A‖ < ‖A‖_F` in Fact 1 (`\label{fact}`): for `A = 0`,
both norms equal `0`. -/
theorem not_l2OpNorm_lt_frobNorm_zero :
    ¬ (Matrix.l2OpNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) <
        frobNorm (0 : Matrix (Fin 2) (Fin 2) ℝ)) := by
  have hf : frobNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) = 0 := by
    refine sq_eq_zero_iff.mp ?_
    simp [frobNorm_sq]
  rw [Matrix.l2OpNorm_zero, hf]
  exact lt_irrefl 0

/-- Counterexample to the strict inequality `‖A‖ < ‖A‖_F` in Fact 1 (`\label{fact}`): for the
nonzero rank-one matrix `E₀₀`, `‖E₀₀‖ = 1 = ‖E₀₀‖_F`. -/
theorem not_l2OpNorm_lt_frobNorm_rankOne :
    let E : Matrix (Fin 2) (Fin 2) ℝ := Matrix.single 0 0 1
    E ≠ 0 ∧ ¬ (Matrix.l2OpNorm E < frobNorm E) := by
  intro E
  have hne : E ≠ 0 := by
    intro h
    have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [E] at this
  have hge : 1 ≤ Matrix.l2OpNorm E := by
    have h := Matrix.norm_entry_le_l2OpNorm E 0 0
    have h00 : ‖E 0 0‖ = 1 := by simp [E]
    linarith
  have hf : frobNorm E = 1 := by
    refine le_antisymm ?_ ?_
    · refine (sq_le_one_iff₀ (frobNorm_nonneg E)).mp ?_
      simp [E, frobNorm_sq, Fin.sum_univ_two]
    · exact hge.trans (l2OpNorm_le_frobNorm E)
  exact ⟨hne, not_lt_of_ge (hf ▸ hge)⟩

private lemma dotProduct_mulVec_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Aᵀ * A) *ᵥ x) = ∑ i : m, (∑ j : n, A i j * x j) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp [dotProduct, Matrix.mulVec, sq]

/-- **Fact 2** (`\label{fact1}`): For any real matrix `A : Matrix m n ℝ`, `Matrix.l2OpNorm A ≤ 1` if
and only if `1 - Aᵀ * A` is positive semidefinite (i.e., `Aᵀ * A ≤ 1` in Loewner order). -/
theorem l2OpNorm_le_one_iff {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    Matrix.l2OpNorm A ≤ 1 ↔ (1 - Aᵀ * A).PosSemidef := by
  have hsymm : (1 - Aᵀ * A).IsHermitian := by
    ext i j
    simp [Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, mul_comm, eq_comm]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.l2OpNorm_def]
  simp only [star_trivial, hsymm, true_and]
  constructor
  · intro hnorm x
    let xe : EuclideanSpace ℝ n := (EuclideanSpace.equiv n ℝ).symm x
    have h1 : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ xe)‖ ≤ 1 * ‖xe‖ :=
      (ContinuousLinearMap.opNorm_le_iff zero_le_one).mp hnorm xe
    have h2 : ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ xe)‖ ^ 2 ≤ ‖xe‖ ^ 2 := by
      rw [one_mul] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h1
    rw [euclideanSpace_norm_sq_mulVec, EuclideanSpace.norm_sq_eq] at h2
    have hxe : ∀ j : n, xe.ofLp j = x j := fun _ ↦ rfl
    simp only [Real.norm_eq_abs, sq_abs, hxe] at h2
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_mulVec_transpose_mul_self]
    have hxx : x ⬝ᵥ x = ∑ i : n, x i ^ 2 := by simp [dotProduct, sq]
    linarith
  · intro hpsd
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun xe ↦ ?_
    rw [one_mul]
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖(EuclideanSpace.equiv m ℝ).symm (A *ᵥ xe)‖ ^ 2 ≤ ‖xe‖ ^ 2
    rw [euclideanSpace_norm_sq_mulVec, EuclideanSpace.norm_sq_eq]
    have h := hpsd xe.ofLp
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_mulVec_transpose_mul_self] at h
    have hxx : xe.ofLp ⬝ᵥ xe.ofLp = ∑ i : n, ‖xe i‖ ^ 2 := by
      simp [dotProduct, sq]
    linarith

/-- For a square matrix `F : Matrix k k ℝ`, `(1 - Fᵀ * F).PosSemidef` implies
`(1 - F * Fᵀ).PosSemidef`. -/
lemma posSemidef_one_sub_mul_transpose {k : Type*} [Fintype k] [DecidableEq k]
    {F : Matrix k k ℝ} (hF : (1 - Fᵀ * F).PosSemidef) :
    (1 - F * Fᵀ).PosSemidef := by
  have h1 : Matrix.l2OpNorm F ≤ 1 := (l2OpNorm_le_one_iff F).mpr hF
  have h2 : Matrix.l2OpNorm Fᵀ ≤ 1 := by simpa using h1
  simpa using (l2OpNorm_le_one_iff Fᵀ).mp h2

end NormsAndFacts

/-! ### 2. Matrix Young Inequality (`Lemma 2`) and Schur Complements (`Lemma 3`) -/

section YoungAndSchur

private lemma dotProduct_mul_transpose_self {m p : Type*} [Fintype m] [Fintype p]
    (D : Matrix m p ℝ) (x : m → ℝ) :
    x ⬝ᵥ ((D * Dᵀ) *ᵥ x) = (Dᵀ *ᵥ x) ⬝ᵥ (Dᵀ *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

private lemma dotProduct_transpose_mul_self {q m : Type*} [Fintype q] [Fintype m]
    (S : Matrix q m ℝ) (x : m → ℝ) :
    x ⬝ᵥ ((Sᵀ * S) *ᵥ x) = (S *ᵥ x) ⬝ᵥ (S *ᵥ x) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- **Lemma 2** (`\label{young}`, universal parameter form): For real matrices `D : Matrix m p ℝ`,
`F : Matrix p q ℝ`, `S : Matrix q m ℝ` with `(1 - Fᵀ * F).PosSemidef` and any `ε > 0`,
`D * F * S + (D * F * S)ᵀ ≤ ε⁻¹ • (D * Dᵀ) + ε • (Sᵀ * S)` in the Loewner order. -/
theorem young_matrix_ineq {m p q : Type*} [Finite m] [Fintype p] [Fintype q] [DecidableEq q]
    (D : Matrix m p ℝ) (F : Matrix p q ℝ) (S : Matrix q m ℝ)
    (hF : (1 - Fᵀ * F).PosSemidef) {ε : ℝ} (hε : 0 < ε) :
    D * F * S + (D * F * S)ᵀ ≤ ε⁻¹ • (D * Dᵀ) + ε • (Sᵀ * S) := by
  classical
  have : Fintype m := Fintype.ofFinite m
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.sub_apply, Matrix.add_apply,
      Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, Matrix.mul_apply]
    have hD : ∑ x : p, D j x * D i x = ∑ x : p, D i x * D j x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hS : ∑ x : q, S x j * S x i = ∑ x : q, S x i * S x j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hD, hS]
    ring
  · simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
    set u : p → ℝ := Dᵀ *ᵥ x
    set v : q → ℝ := S *ᵥ x
    have hu : x ⬝ᵥ ((D * Dᵀ) *ᵥ x) = u ⬝ᵥ u := dotProduct_mul_transpose_self D x
    have hv : x ⬝ᵥ ((Sᵀ * S) *ᵥ x) = v ⬝ᵥ v := dotProduct_transpose_mul_self S x
    have hDFS : x ⬝ᵥ ((D * F * S) *ᵥ x) = u ⬝ᵥ (F *ᵥ v) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have hDFST : x ⬝ᵥ ((D * F * S)ᵀ *ᵥ x) = u ⬝ᵥ (F *ᵥ v) := by
      rw [Matrix.mulVec_transpose, dotProduct_comm, ← Matrix.dotProduct_mulVec, hDFS]
    have hFv : (F *ᵥ v) ⬝ᵥ (F *ᵥ v) ≤ v ⬝ᵥ v := by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hF).2 v
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_transpose_mul_self, sub_nonneg] at h
      exact h
    set r : ℝ := Real.sqrt ε
    have hr2 : r ^ 2 = ε := Real.sq_sqrt hε.le
    have hrinv2 : (r⁻¹) ^ 2 = ε⁻¹ := by rw [inv_pow, hr2]
    have hsq : 0 ≤ (r⁻¹ • u - r • (F *ᵥ v)) ⬝ᵥ (r⁻¹ • u - r • (F *ᵥ v)) :=
      dotProduct_self_star_nonneg _
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct,
      smul_eq_mul] at hsq
    have hsq' : 0 ≤ ε⁻¹ * (u ⬝ᵥ u) - 2 * (u ⬝ᵥ (F *ᵥ v)) + ε * ((F *ᵥ v) ⬝ᵥ (F *ᵥ v)) := by
      have hrr : r⁻¹ * r = 1 := inv_mul_cancel₀ (Real.sqrt_pos.mpr hε).ne'
      have hsym : (F *ᵥ v) ⬝ᵥ u = u ⬝ᵥ (F *ᵥ v) := dotProduct_comm _ _
      rw [hsym] at hsq
      calc
        0 ≤ r⁻¹ * (r⁻¹ * (u ⬝ᵥ u) - r * (u ⬝ᵥ (F *ᵥ v))) -
              r * (r⁻¹ * (u ⬝ᵥ (F *ᵥ v)) - r * ((F *ᵥ v) ⬝ᵥ (F *ᵥ v))) := hsq
        _ = (r⁻¹) ^ 2 * (u ⬝ᵥ u) - 2 * (r⁻¹ * r) * (u ⬝ᵥ (F *ᵥ v)) +
              r ^ 2 * ((F *ᵥ v) ⬝ᵥ (F *ᵥ v)) := by ring
        _ = ε⁻¹ * (u ⬝ᵥ u) - 2 * (u ⬝ᵥ (F *ᵥ v)) + ε * ((F *ᵥ v) ⬝ᵥ (F *ᵥ v)) := by
              rw [hr2, hrinv2, hrr]; ring
    rw [hu, hv, hDFS, hDFST]
    nlinarith

/-- **Lemma 2** (`\label{young}`, existential parameter form): If `(1 - Fᵀ * F).PosSemidef`, then
there exists `ε > 0` such that `D * F * S + (D * F * S)ᵀ ≤ ε⁻¹ • (D * Dᵀ) + ε • (Sᵀ * S)`. -/
theorem exists_young_matrix_ineq {m p q : Type*} [Finite m] [Fintype p] [Fintype q]
    [DecidableEq q] (D : Matrix m p ℝ) (F : Matrix p q ℝ) (S : Matrix q m ℝ)
    (hF : (1 - Fᵀ * F).PosSemidef) :
    ∃ ε : ℝ, 0 < ε ∧ D * F * S + (D * F * S)ᵀ ≤ ε⁻¹ • (D * Dᵀ) + ε • (Sᵀ * S) :=
  ⟨1, zero_lt_one, young_matrix_ineq D F S hF zero_lt_one⟩

private lemma dotProduct_sum_elim {m n : Type*} [Fintype m] [Fintype n]
    (x u : m → ℝ) (y v : n → ℝ) :
    Sum.elim x y ⬝ᵥ Sum.elim u v = x ⬝ᵥ u + y ⬝ᵥ v := by
  simp [dotProduct, Fintype.sum_sum_type]

private lemma posDef_submatrix_equiv {m n : Type*} [Finite m] [Finite n]
    {M : Matrix n n ℝ} (e : m ≃ n) :
    (M.submatrix e e).PosDef ↔ M.PosDef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix e.injective⟩
  have h' := h.submatrix e.symm.injective
  have heq : (M.submatrix e e).submatrix e.symm e.symm = M := by
    ext i j
    simp
  rwa [heq] at h'

/-- Block-diagonal positive definiteness: `Matrix.fromBlocks A 0 0 D` is positive definite if and
only if both `A` and `D` are positive definite. -/
theorem posDef_fromBlocks_diag {m n : Type*} [Finite m] [Finite n]
    (A : Matrix m m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A 0 0 D).PosDef ↔ A.PosDef ∧ D.PosDef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  have : Fintype n := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec, Matrix.posDef_iff_dotProduct_mulVec,
    Matrix.posDef_iff_dotProduct_mulVec]
  have hsymm : (Matrix.fromBlocks A 0 0 D).IsHermitian ↔ A.IsHermitian ∧ D.IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.fromBlocks_transpose, Matrix.transpose_zero]
    constructor
    · intro h
      exact ⟨congrArg Matrix.toBlocks₁₁ h, congrArg Matrix.toBlocks₂₂ h⟩
    · rintro ⟨hA, hD⟩
      rw [hA, hD]
  constructor
  · rintro ⟨hH, hpos⟩
    obtain ⟨hHA, hHD⟩ := hsymm.mp hH
    refine ⟨⟨hHA, fun x hx ↦ ?_⟩, ⟨hHD, fun y hy ↦ ?_⟩⟩
    · have hne : (Sum.elim x 0 : m ⊕ n → ℝ) ≠ 0 :=
        fun h ↦ hx (funext fun i ↦ congrFun h (Sum.inl i))
      have hp := hpos hne
      simpa [Matrix.fromBlocks_mulVec, dotProduct_sum_elim] using hp
    · have hne : (Sum.elim 0 y : m ⊕ n → ℝ) ≠ 0 :=
        fun h ↦ hy (funext fun j ↦ congrFun h (Sum.inr j))
      have hp := hpos hne
      simpa [Matrix.fromBlocks_mulVec, dotProduct_sum_elim] using hp
  · rintro ⟨⟨hHA, hposA⟩, ⟨hHD, hposD⟩⟩
    refine ⟨hsymm.mpr ⟨hHA, hHD⟩, fun v hv ↦ ?_⟩
    rw [← Sum.elim_comp_inl_inr v] at hv ⊢
    set x : m → ℝ := v ∘ Sum.inl
    set y : n → ℝ := v ∘ Sum.inr
    have hquad : star (Sum.elim x y) ⬝ᵥ Matrix.fromBlocks A 0 0 D *ᵥ Sum.elim x y =
        star x ⬝ᵥ A *ᵥ x + star y ⬝ᵥ D *ᵥ y := by
      simp only [Matrix.fromBlocks_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr,
        Matrix.zero_mulVec, add_zero, zero_add, star_trivial]
      exact dotProduct_sum_elim x (A *ᵥ x) y (D *ᵥ y)
    rw [hquad]
    rcases eq_or_ne x 0 with hx0 | hx
    · have hy : y ≠ 0 := fun hy0 ↦ hv (by simp [hx0, hy0])
      simpa [hx0] using hposD hy
    · rcases eq_or_ne y 0 with hy0 | hy
      · simpa [hy0] using hposA hx
      · exact add_pos (hposA hx) (hposD hy)

/-- Top-left positive-definite Schur complement equivalence: when `A.PosDef`,
`(Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef`. -/
theorem posDef_fromBlocks₁₁ {m n : Type*} [Fintype m] [Finite n] [DecidableEq m]
    {A : Matrix m m ℝ} (B : Matrix m n ℝ) (D : Matrix n n ℝ) (hA : A.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (D - Bᵀ * A⁻¹ * B).PosDef := by
  classical
  have : Fintype n := Fintype.ofFinite n
  let _ : Invertible A := hA.isUnit.invertible
  let U : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 1 (A⁻¹ * B) 0 1
  have hU : IsUnit U := by
    rw [Matrix.isUnit_fromBlocks_zero₂₁]
    exact ⟨isUnit_one, isUnit_one⟩
  have hAinv_symm : (A⁻¹)ᵀ = A⁻¹ := by
    have h := hA.isHermitian.inv
    simpa [Matrix.IsHermitian] using h
  have hLDU : Matrix.fromBlocks A B Bᵀ D =
      star U * Matrix.fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B) * U := by
    have hstar : star U = Matrix.fromBlocks 1 0 (Bᵀ * A⁻¹) 1 := by
      change (Matrix.fromBlocks 1 (A⁻¹ * B) 0 1)ᵀ = _
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_one,
        Matrix.transpose_zero, Matrix.transpose_mul, hAinv_symm]
    change Matrix.fromBlocks A B Bᵀ D =
      star U * Matrix.fromBlocks A 0 0 (D - Bᵀ * A⁻¹ * B) * Matrix.fromBlocks 1 (A⁻¹ * B) 0 1
    rw [hstar]
    have hschur := Matrix.fromBlocks_eq_of_invertible₁₁ A B Bᵀ D
    simp only [Matrix.invOf_eq_nonsing_inv] at hschur
    exact hschur
  rw [hLDU, Matrix.IsUnit.posDef_star_left_conjugate_iff hU, posDef_fromBlocks_diag]
  exact and_iff_right hA

/-- Bottom-right positive-definite Schur complement equivalence: when `D.PosDef`,
`(Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef`. -/
theorem posDef_fromBlocks₂₂ {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) {D : Matrix n n ℝ} (hD : D.PosDef) :
    (Matrix.fromBlocks A B Bᵀ D).PosDef ↔ (A - B * D⁻¹ * Bᵀ).PosDef := by
  classical
  have : Fintype m := Fintype.ofFinite m
  rw [← posDef_submatrix_equiv (Equiv.sumComm n m), Equiv.sumComm_apply,
    Matrix.fromBlocks_submatrix_sum_swap_sum_swap]
  simpa only [Matrix.transpose_transpose] using posDef_fromBlocks₁₁ Bᵀ A hD

/-- **Sharp Lemma 3** (`\label{schur}`, Schur complement for negative definiteness):
For symmetric `W₁ = W₁ᵀ` and positive definite `W₂ = W₂ᵀ ≻ 0`,
`fromBlocks W₁ W₃ᵀ W₃ (-W₂) ≺ 0 ↔ W₁ + W₃ᵀ * W₂⁻¹ * W₃ ≺ 0`. -/
theorem schur_negDef_iff {m n : Type*} [Finite m] [Fintype n] [DecidableEq n]
    (W₁ : Matrix m m ℝ) (W₂ : Matrix n n ℝ) (W₃ : Matrix n m ℝ) (hW₂ : W₂.PosDef) :
    (-(Matrix.fromBlocks W₁ W₃ᵀ W₃ (-W₂))).PosDef ↔ (-(W₁ + W₃ᵀ * W₂⁻¹ * W₃)).PosDef := by
  have hneg : -(Matrix.fromBlocks W₁ W₃ᵀ W₃ (-W₂)) =
      Matrix.fromBlocks (-W₁) (-W₃ᵀ) (-W₃ᵀ)ᵀ W₂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp
  rw [hneg, posDef_fromBlocks₂₂ (-W₁) (-W₃ᵀ) hW₂]
  have hsub : -W₁ - (-W₃ᵀ) * W₂⁻¹ * (-W₃ᵀ)ᵀ = -(W₁ + W₃ᵀ * W₂⁻¹ * W₃) := by
    simp only [Matrix.transpose_neg, Matrix.transpose_transpose, Matrix.neg_mul,
      Matrix.mul_neg, neg_neg]
    abel
  rw [hsub]

/-- Counterexample to Lemma 3 (`\label{schur}`) as stated in the source paper: assuming only
`W₁ = W₁ᵀ ≻ 0` (and `W₂ = W₂ᵀ`, without `W₂ ≻ 0`), for `W₁ = 1`, `W₂ = -1`, `W₃ = 2 • 1` on
`Fin 1`, `W₁ + W₃ᵀ * W₂⁻¹ * W₃ ≺ 0` holds while `fromBlocks W₁ W₃ᵀ W₃ (-W₂) ≺ 0` fails. -/
theorem not_schur_negDef_of_posDef_left :
    let W₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
    let W₂ : Matrix (Fin 1) (Fin 1) ℝ := -1
    let W₃ : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • 1
    W₁.PosDef ∧
      (-(W₁ + W₃ᵀ * W₂⁻¹ * W₃)).PosDef ∧
      ¬ (-(Matrix.fromBlocks W₁ W₃ᵀ W₃ (-W₂))).PosDef := by
  intro W₁ W₂ W₃
  refine ⟨Matrix.PosDef.one, ?_, ?_⟩
  · have hval : -(W₁ + W₃ᵀ * W₂⁻¹ * W₃) = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j
      fin_cases i; fin_cases j
      simp [W₁, W₂, W₃]
      norm_num
    rw [hval]
    exact Matrix.PosDef.one.smul (by norm_num)
  · intro hpd
    have hdiag := hpd.diag_pos (i := Sum.inl 0)
    simp [W₁] at hdiag
    linarith

/-- Scaled strict diagonal-dominance criterion for positive definiteness of a symmetric real
matrix `M`: if `d i ≠ 0` for all `i` and `∑ j ≠ i, |d i * M i j * d j| < d i * M i i * d i`
for all `i`, then `M.PosDef`. -/
theorem posDef_of_scaled_strictDiagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hSymm : M.IsSymm) (d : ι → ℝ) (hd : ∀ i, d i ≠ 0)
    (hDom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j| < d i * M i i * d i) :
    M.PosDef := by
  let D : Matrix ι ι ℝ := Matrix.diagonal d
  have hUD : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (by
    rw [Matrix.det_diagonal]
    exact (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hd i).isUnit)
  have hstarD (a b : ι) : (star D) a b = if a = b then d a else 0 := by
    by_cases h : a = b
    · subst h; simp [D]
    · simp [D, Matrix.star_apply, h, Ne.symm h]
  have hDM_entry (i j : ι) : (star D * M * D) i j = d i * M i j * d j := by
    simp only [Matrix.mul_apply, hstarD, D, Matrix.diagonal_apply]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      mul_ite, mul_zero, Finset.sum_ite_eq]
  have hDM : (star D * M * D).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j
      have hM : M j i = M i j := (congrFun (congrFun hSymm.eq j) i).symm
      simp only [Matrix.conjTranspose_apply, star_trivial, hDM_entry, hM]
      ring
    · have hquad : star x ⬝ᵥ (star D * M * D) *ᵥ x =
          ∑ i : ι, ∑ j : ι, (d i * M i j * d j) * (x i * x j) := by
        simp only [star_trivial, dotProduct, Matrix.mulVec, hDM_entry, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        ring
      have hpair (i j : ι) : -(|d i * M i j * d j| / 2) * (x i ^ 2 + x j ^ 2) ≤
          (d i * M i j * d j) * (x i * x j) := by
        rcases le_total 0 (d i * M i j * d j) with hm | hm
        · rw [abs_of_nonneg hm]
          nlinarith [sq_nonneg (x i + x j)]
        · rw [abs_of_nonpos hm]
          nlinarith [sq_nonneg (x i - x j)]
      have hsplit : ∑ i : ι, ∑ j : ι, (d i * M i j * d j) * (x i * x j) =
          ∑ i : ι, (d i * M i i * d i) * x i ^ 2 +
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (d i * M i j * d j) * (x i * x j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), sq]
      have hoff : -(∑ i : ι, (∑ j ∈ Finset.univ.erase i, |d i * M i j * d j|) * x i ^ 2) ≤
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, (d i * M i j * d j) * (x i * x j) := by
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
          Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) ↦ hpair i j
        have heq : ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
              -(|d i * M i j * d j| / 2) * (x i ^ 2 + x j ^ 2) =
            -(∑ i : ι, (∑ j ∈ Finset.univ.erase i, |d i * M i j * d j|) * x i ^ 2) := by
          have hcomm : ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j| * x j ^ 2 =
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j| * x i ^ 2 := by
            have hite (f : ι → ι → ℝ) :
                (∑ i : ι, ∑ j ∈ Finset.univ.erase i, f i j) =
                  ∑ i : ι, ∑ j : ι, if j = i then 0 else f i j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have h1 := Finset.add_sum_erase Finset.univ
                (fun j ↦ if j = i then 0 else f i j) (Finset.mem_univ i)
              simp only [↓reduceIte, zero_add] at h1
              rw [← h1]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              exact (ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.mem_erase.mp hj).1).symm
            rw [hite, hite, Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            by_cases hij : i = j
            · subst hij; simp
            · have hMij : M j i = M i j := (congrFun (congrFun hSymm.eq j) i).symm
              have h1 : (if i = j then (0 : ℝ) else |d j * M j i * d i| * x i ^ 2) =
                  |d j * M j i * d i| * x i ^ 2 := ite_eq_right_iff.mpr fun h ↦ absurd h hij
              have h2 : (if j = i then (0 : ℝ) else |d i * M i j * d j| * x i ^ 2) =
                  |d i * M i j * d j| * x i ^ 2 := ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij
              have habs : |d j * M i j * d i| = |d i * M i j * d j| := by ring_nf
              rw [h1, h2, hMij, habs]
          have hsplit_sum :
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i,
                  -(|d i * M i j * d j| / 2) * (x i ^ 2 + x j ^ 2) =
                -(1 / 2 : ℝ) *
                  (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j| * x i ^ 2 +
                   ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j| * x j ^ 2) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hsplit_sum, hcomm, ← two_mul, ← mul_assoc]
          simp only [Finset.sum_mul]
          ring
        linarith
      have hlower : ∑ i : ι, (d i * M i i * d i - ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j|) *
          x i ^ 2 ≤ star x ⬝ᵥ (star D * M * D) *ᵥ x := by
        rw [hquad, hsplit]
        have hsub : ∑ i : ι, (d i * M i i * d i - ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j|) *
              x i ^ 2 =
            ∑ i : ι, (d i * M i i * d i) * x i ^ 2 -
              ∑ i : ι, (∑ j ∈ Finset.univ.erase i, |d i * M i j * d j|) * x i ^ 2 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ring
        linarith
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, x i₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext h)
      have hpos : 0 < ∑ i : ι,
          (d i * M i i * d i - ∑ j ∈ Finset.univ.erase i, |d i * M i j * d j|) * x i ^ 2 := by
        refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hDom i).le) (sq_nonneg _))
          ⟨i₀, Finset.mem_univ i₀, mul_pos (sub_pos.mpr (hDom i₀)) (sq_pos_of_ne_zero hi₀)⟩
      exact lt_of_lt_of_le hpos hlower
  exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hUD).mp hDM

end YoungAndSchur

end Papers.arxiv_2107_13216
