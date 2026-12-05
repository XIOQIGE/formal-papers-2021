module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyue Zhang, Bingjie Li, "Exterior Point
   Method for Completely Positive Factorization", arXiv:2102.08048 (v1),
   https://arxiv.org/abs/2102.08048. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2102_08048.Defs
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2102_08048.StationaryOptimality
import TauCeti.LinearAlgebra.Eigenspace.DiagonalBasis

/-!
# Second-Order Optimality Conditions for the Exterior Point Method

Formalization of Theorem 1 (`\label{thm:second order}`, `\label{S}`, lines 362–377) and
Appendix B (`lines 1590–1645`) of Zhenyue Zhang and Bingjie Li, *Exterior Point Method for
Completely Positive Factorization* (`arXiv:2102.08048v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2102.08048».epmHessianOp`: the second-order linear Hessian operator
  $\mathcal{A}(\Delta) = (X X^T - I)\Delta + \Delta X^T X + X \Delta^T X +
  \lambda W^T ((W \Delta) \odot T_-)$.
- `Papers.«arxiv-2102.08048».epmHessianMatrix`, `isHermitian_of_isSymm`,
  `isSymm_epmHessianMatrix`, `epmHessianMatrix_quadForm`: symmetric block Hessian matrix $S$ on
  `rPlus × r` and quadratic-form correspondence $\delta^T S \delta = \langle \mathcal{A}(\Delta),
  \Delta \rangle_F$.
- `Papers.«arxiv-2102.08048».skewTangentSubspace`, `mem_skewTangentSubspace_iff`: the
  skew-tangent subspace $\{\Delta \mid \Delta X^T + X \Delta^T = 0\}$.
- `Papers.«arxiv-2102.08048».IsStationaryPoint.polyPieceObj_negIndicator_add_sub_eq_sum_squares`,
  `IsStationaryPoint.polyPieceObj_negIndicator_add_sub_eq_hessian`: Appendix B exact quartic
  Taylor expansions around a stationary point.
- `Papers.«arxiv-2102.08048».posSemidef_eigenvalues_ge_iff_quadForm_orth`,
  `IsStationaryPoint.isLocalMin_of_epmHessianMatrix_posDef`,
  `IsStationaryPoint.isLocalMin_of_epmHessianMatrix_posSemidef`,
  `IsStationaryPoint.isLocalMin_second_order`: positive-definite and positive-semidefinite branches
  of Theorem 1 (`\label{thm:second order}`).
- `Papers.«arxiv-2102.08048».epmUnscaledBlockMatrix`, `not_isLocalMin_of_unscaled_S_posDef`:
  explicit $2 \times 2$ counterexample at $\lambda = 1 / 72$ refuting the unscaled main-text matrix
  $S$ in eq. (`\label{S}`).

## Formalization Notes

- **Second-order matrix `S` (`\label{thm:second order}`, `\label{S}`)**: Main text writes `t_j` on
  `x_j` and omits `λ` before `W^T diag(t_i) W`, while Appendix B uses `T_- = negIndicator (W * X)`
  and `λ W^T ((W Δ) ⊙ T_-)`. Both are proved in `IsStationaryPoint.isLocalMin_second_order`, and
  omitting `λ` is refuted by `not_isLocalMin_of_unscaled_S_posDef`.
- **Appendix B quartic expansion (`lines 1613–1616`)**: The source display omits the factor `1 / 2`
  before `⟪𝒜(Δ), Δ⟫`; the exact identity is proved in
  `IsStationaryPoint.polyPieceObj_negIndicator_add_sub_eq_hessian`.
-/

public section

namespace Papers.arxiv_2102_08048

open Filter Matrix Set Topology
open scoped Matrix.Norms.Frobenius InnerProductSpace Matrix

section PrivateHelpers

private lemma frob_inner_tr {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪Aᵀ, Bᵀ⟫_ℝ = ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
    Finset.sum_comm]; rfl

private lemma frob_smul_left {m n : Type*} [Fintype m] [Fintype n] (c : ℝ)
    (A B : Matrix m n ℝ) : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simpa using Matrix.frobenius_inner_smul_left c A B

private lemma frob_eq_trace {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma frob_mul_tr_right {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m n ℝ) (B : Matrix m k ℝ) (C : Matrix n k ℝ) : ⟪A, B * Cᵀ⟫_ℝ = ⟪A * C, B⟫_ℝ := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm (Aᵀ * B) Cᵀ, ← Matrix.mul_assoc]

private lemma frob_tr_mul_left {m k n : Type*} [Fintype m] [Fintype k] [Fintype n]
    (A : Matrix m k ℝ) (B : Matrix m n ℝ) (C : Matrix k n ℝ) : ⟪Aᵀ * B, C⟫_ℝ = ⟪B, A * C⟫_ℝ := by
  rw [frob_eq_trace, frob_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private lemma frob_hadamard_right {m n : Type*} [Fintype m] [Fintype n] (A B T : Matrix m n ℝ) :
    ⟪A, B ⊙ T⟫_ℝ = ⟪A ⊙ T, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.hadamard_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

end PrivateHelpers

section SecondOrderOptimality

/-- Second-order linear Hessian operator $\mathcal{A}$ from Appendix B (`\label{eq:calA}`):
$\mathcal{A}(\Delta) = (X X^T - I) \Delta + \Delta X^T X + X \Delta^T X +
\lambda W^T ((W \Delta) \odot T_-)$. -/
noncomputable def epmHessianOp {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (X Δ : Matrix r rPlus ℝ) : Matrix r rPlus ℝ :=
  (X * Xᵀ - 1) * Δ + Δ * Xᵀ * X + X * Δᵀ * X + lam • (Wᵀ * ((W * Δ) ⊙ negIndicator (W * X)))

theorem epmHessianOp_def {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (X Δ : Matrix r rPlus ℝ) :
    epmHessianOp W lam X Δ = (X * Xᵀ - 1) * Δ + Δ * Xᵀ * X + X * Δᵀ * X +
      lam • (Wᵀ * ((W * Δ) ⊙ negIndicator (W * X))) := by rfl

@[simp, grind =]
theorem epmHessianOp_apply {n r rPlus : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    [Fintype rPlus] (W : Matrix n r ℝ) (lam : ℝ) (X Δ : Matrix r rPlus ℝ) (a : r)
    (i : rPlus) : epmHessianOp W lam X Δ a i = (((X * Xᵀ - 1) * Δ + Δ * Xᵀ * X + X * Δᵀ * X +
      lam • (Wᵀ * ((W * Δ) ⊙ negIndicator (W * X))) : Matrix r rPlus ℝ)) a i := by rfl

/-- Symmetric block matrix $S = (S_{i j})$ on `rPlus × r` representing $\mathcal{A}$ (`\label{S}`
with Appendix B's $\lambda$ factor and `T_- = negIndicator (W * X)`). -/
noncomputable def epmHessianMatrix {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ) (lam : ℝ)
    (X : Matrix r rPlus ℝ) : Matrix (rPlus × r) (rPlus × r) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then
    (((∑ c : r, X c p.1 * X c p.1) • (1 : Matrix r r ℝ) +
      Matrix.vecMulVec (fun c ↦ X c p.1) (fun c ↦ X c p.1) +
      lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s p.1) * W) +
      (X * Xᵀ - 1) : Matrix r r ℝ)) p.2 q.2
  else
    (((∑ c : r, X c p.1 * X c q.1) • (1 : Matrix r r ℝ) +
      Matrix.vecMulVec (fun c ↦ X c q.1) (fun c ↦ X c p.1) : Matrix r r ℝ)) p.2 q.2

theorem epmHessianMatrix_def {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ) (lam : ℝ)
    (X : Matrix r rPlus ℝ) : epmHessianMatrix W lam X = Matrix.of fun p q ↦ if p.1 = q.1 then
      (((∑ c : r, X c p.1 * X c p.1) • (1 : Matrix r r ℝ) +
        Matrix.vecMulVec (fun c ↦ X c p.1) (fun c ↦ X c p.1) +
        lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s p.1) * W) +
        (X * Xᵀ - 1) : Matrix r r ℝ)) p.2 q.2
    else
      (((∑ c : r, X c p.1 * X c q.1) • (1 : Matrix r r ℝ) +
        Matrix.vecMulVec (fun c ↦ X c q.1) (fun c ↦ X c p.1) : Matrix r r ℝ)) p.2 q.2 := by rfl

@[simp, grind =]
theorem epmHessianMatrix_apply {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ) (lam : ℝ)
    (X : Matrix r rPlus ℝ) (p q : rPlus × r) :
    epmHessianMatrix W lam X p q = if p.1 = q.1 then
      (((∑ c : r, X c p.1 * X c p.1) • (1 : Matrix r r ℝ) +
        Matrix.vecMulVec (fun c ↦ X c p.1) (fun c ↦ X c p.1) +
        lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s p.1) * W) +
        (X * Xᵀ - 1) : Matrix r r ℝ)) p.2 q.2
    else
      (((∑ c : r, X c p.1 * X c q.1) • (1 : Matrix r r ℝ) +
        Matrix.vecMulVec (fun c ↦ X c q.1) (fun c ↦ X c p.1) : Matrix r r ℝ)) p.2 q.2 := by rfl

/-- Real symmetric matrices are Hermitian (`Matrix.IsHermitian`). -/
theorem isHermitian_of_isSymm {ι : Type*} {A : Matrix ι ι ℝ} (hA : A.IsSymm) :
    A.IsHermitian := by
  ext i j; exact congr_fun (congr_fun hA i) j

/-- Symmetry of the block Hessian matrix `epmHessianMatrix W lam X`. -/
theorem isSymm_epmHessianMatrix {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ) (lam : ℝ)
    (X : Matrix r rPlus ℝ) : (epmHessianMatrix W lam X).IsSymm := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.transpose_apply, epmHessianMatrix_apply]
  by_cases hij : i = j
  · subst hij
    have hW : (∑ x : n, W x b * negIndicator (W * X) x i * W x a) =
        ∑ x : n, W x a * negIndicator (W * X) x i * W x b :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have hX : (∑ x : rPlus, X b x * X a x) = ∑ x : rPlus, X a x * X b x :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [↓reduceIte, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.vecMulVec_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [hab, Ne.symm hab, ↓reduceIte, hW, hX]; ring
  · have hdot : (∑ c : r, X c j * X c i) = ∑ c : r, X c i * X c j :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [hij, Ne.symm hij, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Matrix.vecMulVec_apply]
    by_cases hab : a = b
    · subst hab; simp [add_comm, mul_comm]
    · simp only [hab, Ne.symm hab, ↓reduceIte, hdot]; ring

private lemma sum_tr_diag_mul {n r : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    (W : Matrix n r ℝ) (t : n → ℝ) (v : r → ℝ) (a : r) :
    ∑ b : r, (Wᵀ * Matrix.diagonal t * W) a b * v b =
      ∑ s : n, W s a * (t s * ∑ b : r, W s b * v b) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma epmHessianMatrix_mulVec_eq {n r rPlus : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ)
    (lam : ℝ) (X Δ : Matrix r rPlus ℝ) (i : rPlus) (a : r) :
    (epmHessianMatrix W lam X *ᵥ fun q : rPlus × r ↦ Δ q.2 q.1) (i, a) =
      epmHessianOp W lam X Δ a i := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm1 : (∑ j : rPlus, ∑ b : r, epmHessianMatrix W lam X (i, a) (j, b) * Δ b j) =
      (∑ b : r, ((lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s i) * W) +
          (X * Xᵀ - 1) : Matrix r r ℝ)) a b * Δ b i) +
        ∑ j : rPlus, ∑ b : r,
          ((∑ c : r, X c i * X c j) * (if a = b then 1 else 0) + X a j * X b i) * Δ b j := by
    calc (∑ j : rPlus, ∑ b : r, epmHessianMatrix W lam X (i, a) (j, b) * Δ b j)
        = ∑ j : rPlus, ((∑ b : r, ((∑ c : r, X c i * X c j) * (if a = b then 1 else 0) +
              X a j * X b i) * Δ b j) +
            if i = j then ∑ b : r, ((lam • (Wᵀ * Matrix.diagonal
              (fun s ↦ negIndicator (W * X) s i) * W) + (X * Xᵀ - 1) : Matrix r r ℝ)) a b *
              Δ b j else 0) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [epmHessianMatrix_apply]
          by_cases hj : i = j
          · subst hj
            simp only [↓reduceIte, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
              smul_eq_mul, Matrix.vecMulVec_apply, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun b _ ↦ by ring
          · simp only [hj, ↓reduceIte, add_zero, Matrix.add_apply, Matrix.smul_apply,
              Matrix.one_apply, smul_eq_mul, Matrix.vecMulVec_apply]
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
          ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h, add_comm]
  have h1 : ∑ b : r, ((lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s i) * W) +
      (X * Xᵀ - 1) : Matrix r r ℝ)) a b * Δ b i =
      ((lam • (Wᵀ * ((W * Δ) ⊙ negIndicator (W * X))) + (X * Xᵀ - 1) * Δ :
        Matrix r rPlus ℝ)) a i := by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    simp_rw [mul_assoc, ← Finset.mul_sum]; rw [sum_tr_diag_mul]
    simp [Matrix.mul_apply, Matrix.hadamard_apply, mul_comm]
  have h2 : ∑ j : rPlus, ∑ b : r,
      ((∑ c : r, X c i * X c j) * (if a = b then 1 else 0) + X a j * X b i) * Δ b j =
      ((Δ * Xᵀ * X + X * Δᵀ * X : Matrix r rPlus ℝ)) a i := by
    have hsplit : ∀ j : rPlus, ∑ b : r,
        ((∑ c : r, X c i * X c j) * (if a = b then 1 else 0) + X a j * X b i) * Δ b j =
        (∑ c : r, X c i * X c j) * Δ a j + ∑ b : r, X a j * X b i * Δ b j := fun j ↦ by
      simp_rw [add_mul, Finset.sum_add_distrib]; congr 1
      simp only [mul_assoc, ite_mul, one_mul, zero_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hA : ∑ j : rPlus, (∑ c : r, X c i * X c j) * Δ a j = (Δ * Xᵀ * X) a i := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hB : ∑ j : rPlus, ∑ b : r, X a j * X b i * Δ b j = (X * Δᵀ * X) a i := by
      rw [Finset.sum_comm]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hA, hB, Matrix.add_apply]
  rw [hterm1, h1, h2, epmHessianOp_apply]; simp only [Matrix.add_apply]; ring

/-- Quadratic-form bridge (`Appendix B`, line 1622): for $\delta = v(\Delta)$,
`star δ ⬝ᵥ (epmHessianMatrix W lam X *ᵥ δ) = ⟪epmHessianOp W lam X Δ, Δ⟫_ℝ`. -/
theorem epmHessianMatrix_quadForm {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ) (lam : ℝ)
    (X Δ : Matrix r rPlus ℝ) :
    let δ : rPlus × r → ℝ := fun q ↦ Δ q.2 q.1
    star δ ⬝ᵥ (epmHessianMatrix W lam X *ᵥ δ) = ⟪epmHessianOp W lam X Δ, Δ⟫_ℝ := by
  intro δ; rw [star_trivial, dotProduct, Fintype.sum_prod_type]
  simp_rw [show ∀ i : rPlus, ∀ a : r, δ (i, a) * (epmHessianMatrix W lam X *ᵥ δ) (i, a) =
      epmHessianOp W lam X Δ a i * Δ a i from fun i a ↦ by
    dsimp [δ]; rw [epmHessianMatrix_mulVec_eq, mul_comm]]
  rw [Finset.sum_comm, Matrix.frobenius_real_inner_eq_sum_mul]

/-- The skew-tangent subspace $\{\Delta \mid \Delta X^T + X \Delta^T = 0\}$ from Theorem 1. -/
def skewTangentSubspace {r rPlus : Type*} [Fintype rPlus] (X : Matrix r rPlus ℝ) :
    Submodule ℝ (Matrix r rPlus ℝ) where
  carrier := {Δ : Matrix r rPlus ℝ | Δ * Xᵀ + X * Δᵀ = 0}
  zero_mem' := by simp
  add_mem' := fun {Δ₁ Δ₂} h₁ h₂ ↦ by
    change (Δ₁ + Δ₂) * Xᵀ + X * (Δ₁ + Δ₂)ᵀ = 0
    rw [Matrix.add_mul, Matrix.transpose_add, Matrix.mul_add]
    calc Δ₁ * Xᵀ + Δ₂ * Xᵀ + (X * Δ₁ᵀ + X * Δ₂ᵀ) =
          (Δ₁ * Xᵀ + X * Δ₁ᵀ) + (Δ₂ * Xᵀ + X * Δ₂ᵀ) := by abel
      _ = 0 := by rw [h₁, h₂, add_zero]
  smul_mem' := fun c {Δ} h ↦ by
    change (c • Δ) * Xᵀ + X * (c • Δ)ᵀ = 0
    rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, ← smul_add, h, smul_zero]

@[simp, grind =]
theorem mem_skewTangentSubspace_iff {r rPlus : Type*} [Fintype rPlus] {X Δ : Matrix r rPlus ℝ} :
    Δ ∈ skewTangentSubspace X ↔ Δ * Xᵀ + X * Δᵀ = 0 := by rfl

private lemma polyPieceGrad_negInd_eq_zero {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} {X : Matrix r rPlus ℝ}
    (hX : IsStationaryPoint W lam X) : polyPieceGrad W lam (negIndicator (W * X)) X = 0 := by
  rw [polyPieceGrad_def, Matrix.hadamard_assoc, hadamard_negIndicator_self,
    hadamard_self_negIndicator]
  exact isStationaryPoint_iff.mp hX

/-- Appendix B first quartic expansion (`lines 1609–1612`). -/
theorem IsStationaryPoint.polyPieceObj_negIndicator_add_sub_eq_sum_squares {n r rPlus : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) (Δ : Matrix r rPlus ℝ) :
    polyPieceObj W lam (negIndicator (W * X)) (X + Δ) -
        polyPieceObj W lam (negIndicator (W * X)) X =
      (lam / 2) * ‖(W * Δ) ⊙ negIndicator (W * X)‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪X * Xᵀ - 1, Δ * Δᵀ⟫_ℝ + (1 / 4 : ℝ) * ‖Δ * Xᵀ + X * Δᵀ + Δ * Δᵀ‖ ^ 2 := by
  rw [polyPieceObj_add_sub_eq, polyPieceGrad_negInd_eq_zero hX, inner_zero_left, zero_add]

/-- Appendix B second quartic expansion (`lines 1613–1616`, exact `1/2` before `⟪𝒜(Δ), Δ⟫`). -/
theorem IsStationaryPoint.polyPieceObj_negIndicator_add_sub_eq_hessian {n r rPlus : Type*}
    [Fintype n] [Fintype r] [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X) (Δ : Matrix r rPlus ℝ) :
    polyPieceObj W lam (negIndicator (W * X)) (X + Δ) -
        polyPieceObj W lam (negIndicator (W * X)) X =
      (1 / 2 : ℝ) * ⟪epmHessianOp W lam X Δ, Δ⟫_ℝ +
        (1 / 2 : ℝ) * ⟪Δ * Xᵀ + X * Δᵀ, Δ * Δᵀ⟫_ℝ + (1 / 4 : ℝ) * ‖Δ * Δᵀ‖ ^ 2 := by
  have h1 : ⟪epmHessianOp W lam X Δ, Δ⟫_ℝ = ⟪(X * Xᵀ - 1) * Δ, Δ⟫_ℝ + ⟪Δ * Xᵀ * X, Δ⟫_ℝ +
      ⟪X * Δᵀ * X, Δ⟫_ℝ + lam * ‖(W * Δ) ⊙ negIndicator (W * X)‖ ^ 2 := by
    rw [epmHessianOp_def, inner_add_left, inner_add_left, inner_add_left, frob_smul_left,
      frob_tr_mul_left]
    congr 1; conv_lhs =>
      rw [← hadamard_negIndicator_self (W * X), ← Matrix.hadamard_assoc, ← frob_hadamard_right]
    rw [real_inner_self_eq_norm_sq]
  have h2 : ⟪(X * Xᵀ - 1) * Δ, Δ⟫_ℝ = ⟪X * Xᵀ - 1, Δ * Δᵀ⟫_ℝ :=
    (frob_mul_tr_right (X * Xᵀ - 1) Δ Δ).symm
  have h3 : ⟪Δ * Xᵀ * X, Δ⟫_ℝ = ‖Δ * Xᵀ‖ ^ 2 := by
    rw [← frob_mul_tr_right (Δ * Xᵀ) Δ X, real_inner_self_eq_norm_sq]
  have h4 : ⟪X * Δᵀ * X, Δ⟫_ℝ = ⟪Δ * Xᵀ, X * Δᵀ⟫_ℝ := by
    rw [← frob_mul_tr_right (X * Δᵀ) Δ X, ← frob_inner_tr, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  have h5 : ‖Δ * Xᵀ + X * Δᵀ‖ ^ 2 = 2 * ⟪Δ * Xᵀ, X * Δᵀ⟫_ℝ + ‖Δ * Xᵀ‖ ^ 2 + ‖Δ * Xᵀ‖ ^ 2 := by
    rw [norm_add_sq_real (Δ * Xᵀ) (X * Δᵀ), show ‖X * Δᵀ‖ = ‖Δ * Xᵀ‖ from by
      rw [← Matrix.frobenius_norm_transpose (Δ * Xᵀ), Matrix.transpose_mul,
        Matrix.transpose_transpose]]; ring
  rw [hX.polyPieceObj_negIndicator_add_sub_eq_sum_squares Δ,
    norm_add_sq_real (Δ * Xᵀ + X * Δᵀ) (Δ * Δᵀ), h1, h2, h3, h4, h5]; ring

/-- Spectral equivalence for Theorem 1: for a symmetric matrix `S`, every nonzero eigenvalue of `S`
is `≥ c` iff `c * (δ ⬝ᵥ δ) ≤ δ ⬝ᵥ (S *ᵥ δ)` for all `δ ⊥ ker S`. -/
theorem posSemidef_eigenvalues_ge_iff_quadForm_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS_symm : S.IsSymm) {c : ℝ} :
    (∀ i : ι, (isHermitian_of_isSymm hS_symm).eigenvalues i ≠ 0 →
      c ≤ (isHermitian_of_isSymm hS_symm).eigenvalues i) ↔
      ∀ δ : ι → ℝ, (∀ v : ι → ℝ, S *ᵥ v = 0 → v ⬝ᵥ δ = 0) → c * (δ ⬝ᵥ δ) ≤ δ ⬝ᵥ (S *ᵥ δ) := by
  classical
  set hH := isHermitian_of_isSymm hS_symm; let b := hH.eigenvectorBasis
  have hTeig : ∀ i : ι, S.toEuclideanLin (b i) = hH.eigenvalues i • b i := fun i ↦ by
    ext a; simpa [Matrix.toLpLin_apply] using congr_fun (hH.mulVec_eigenvectorBasis i) a
  have hinner_repr : ∀ x y : EuclideanSpace ℝ ι, ⟪x, y⟫_ℝ = ∑ i : ι, b.repr x i * b.repr y i :=
    fun x y ↦ by rw [← b.repr.inner_map_map x y, PiLp.inner_apply]; simp [mul_comm]
  have hdot_eq : ∀ u v : ι → ℝ, u ⬝ᵥ v = ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ := fun u v ↦ by
    rw [PiLp.inner_apply, dotProduct]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hdot_orth : ∀ δ : ι → ℝ, (∀ v : ι → ℝ, S *ᵥ v = 0 → v ⬝ᵥ δ = 0) ↔
      ∀ i : ι, hH.eigenvalues i = 0 → b.repr (WithLp.toLp 2 δ) i = 0 := fun δ ↦ by
    constructor
    · intro horth i hi; rw [b.repr_apply_apply, PiLp.inner_apply]
      simpa [dotProduct, mul_comm] using
        horth ⇑(b i) (by rw [hH.mulVec_eigenvectorBasis, hi, zero_smul])
    · intro hcoeff v hv
      have hSv0 : ∀ i : ι, hH.eigenvalues i * b.repr (WithLp.toLp 2 v) i = 0 := fun i ↦ by
        have hbi : ⟪b i, S.toEuclideanLin (WithLp.toLp 2 v)⟫_ℝ = 0 := by
          have : S.toEuclideanLin (WithLp.toLp 2 v) = 0 := by
            ext a; simpa [Matrix.toLpLin_apply] using congr_fun hv a
          rw [this, inner_zero_right]
        rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr hS_symm) (b i) (WithLp.toLp 2 v),
          hTeig, inner_smul_left, conj_trivial, ← b.repr_apply_apply] at hbi; exact hbi
      rw [hdot_eq, hinner_repr]; refine Finset.sum_eq_zero fun i _ ↦ ?_
      rcases mul_eq_zero.mp (hSv0 i) with hi | hv0
      · rw [hcoeff i hi, mul_zero]
      · rw [hv0, zero_mul]
  have hnorm : ∀ δ : ι → ℝ, δ ⬝ᵥ δ = ∑ i : ι, (b.repr (WithLp.toLp 2 δ) i) ^ 2 := fun δ ↦ by
    rw [hdot_eq, hinner_repr]; exact Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  have hquad : ∀ δ : ι → ℝ,
      δ ⬝ᵥ (S *ᵥ δ) = ∑ i : ι, hH.eigenvalues i * (b.repr (WithLp.toLp 2 δ) i) ^ 2 := fun δ ↦ by
    have hinner : ⟪WithLp.toLp 2 δ, S.toEuclideanLin (WithLp.toLp 2 δ)⟫_ℝ = δ ⬝ᵥ (S *ᵥ δ) := by
      rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply, dotProduct, mul_comm]
    have hrepr : S.toEuclideanLin (WithLp.toLp 2 δ) =
        ∑ i : ι, (hH.eigenvalues i * b.repr (WithLp.toLp 2 δ) i) • b i := by
      calc S.toEuclideanLin (WithLp.toLp 2 δ) =
            S.toEuclideanLin (∑ i : ι, b.repr (WithLp.toLp 2 δ) i • b i) := by rw [b.sum_repr]
        _ = ∑ i : ι, b.repr (WithLp.toLp 2 δ) i • S.toEuclideanLin (b i) := by
              simp only [map_sum, map_smul]
        _ = ∑ i : ι, (hH.eigenvalues i * b.repr (WithLp.toLp 2 δ) i) • b i :=
              Finset.sum_congr rfl fun i _ ↦ by rw [hTeig, smul_smul, mul_comm]
    rw [← hinner, hrepr, inner_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_smul_right, real_inner_comm, ← b.repr_apply_apply]; ring
  constructor
  · intro heig δ hδ; have hcoeff := (hdot_orth δ).mp hδ; rw [hnorm, hquad, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hi : hH.eigenvalues i = 0
    · rw [hcoeff i hi]; simp
    · exact mul_le_mul_of_nonneg_right (heig i hi) (sq_nonneg _)
  · intro hq i hi; let δ : ι → ℝ := ⇑(b i)
    have hδ : ∀ v : ι → ℝ, S *ᵥ v = 0 → v ⬝ᵥ δ = 0 := (hdot_orth δ).mpr fun j hj ↦ by
      rw [b.repr_apply_apply (b i) j, orthonormal_iff_ite.mp b.orthonormal]
      split_ifs with hji
      · exact absurd (hji ▸ hj) hi
      · rfl
    have hdd : δ ⬝ᵥ δ = 1 := by
      have hsq := EuclideanSpace.norm_sq_eq (b i); rw [b.orthonormal.1 i, one_pow] at hsq
      simpa [δ, Real.norm_eq_abs, sq_abs, dotProduct, sq] using hsq.symm
    have hSdd : δ ⬝ᵥ (S *ᵥ δ) = hH.eigenvalues i := by
      rw [show S *ᵥ δ = hH.eigenvalues i • δ from hH.mulVec_eigenvectorBasis i, dotProduct_smul,
        hdd, smul_eq_mul, mul_one]
    have hle := hq δ hδ; rwa [hdd, hSdd, mul_one] at hle

private lemma epmObj_add_ge_polyPieceObj {n r rPlus : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam)
    {X Δ : Matrix r rPlus ℝ} (hmem : X + Δ ∈ signPreservingSet W X) :
    polyPieceObj W lam (negIndicator (W * X)) (X + Δ) ≤ epmObj W lam (X + Δ) := by
  rw [epmObj_add_eq_on_signPreservingSet W lam hmem]
  have hnn : 0 ≤ (lam / 2) * ‖negPart (W * Δ) ⊙ zeroIndicator (W * X)‖ ^ 2 := by positivity
  linarith

/-- Theorem 1 (`\label{thm:second order}`, positive definite branch). -/
theorem IsStationaryPoint.isLocalMin_of_epmHessianMatrix_posDef {n r rPlus : Type*} [Fintype n]
    [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus]
    {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix r rPlus ℝ}
    (hX : IsStationaryPoint W lam X) (hpd : (epmHessianMatrix W lam X).PosDef) :
    IsLocalMin (epmObj W lam) X := by
  classical
  by_cases hne : IsEmpty (rPlus × r)
  · filter_upwards with Y
    have hYX : Y = X := Matrix.ext fun a i ↦ isEmptyElim (i, a)
    rw [hYX]
  have : Nonempty (rPlus × r) := not_isEmpty_iff.mp hne
  let S := epmHessianMatrix W lam X; have hS_symm : S.IsSymm := isSymm_epmHessianMatrix W lam X
  let hH := isHermitian_of_isSymm hS_symm
  let c₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty hH.eigenvalues
  have hc₀_pos : 0 < c₀ := by
    rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty hH.eigenvalues with ⟨i₀, _, hi₀⟩
    dsimp [c₀]; rw [hi₀]; exact hpd.eigenvalues_pos i₀
  have hc₀_quad : ∀ Δ : Matrix r rPlus ℝ, c₀ * ‖Δ‖ ^ 2 ≤ ⟪epmHessianOp W lam X Δ, Δ⟫_ℝ := by
    intro Δ; let δ : rPlus × r → ℝ := fun q ↦ Δ q.2 q.1
    have hnorm : δ ⬝ᵥ δ = ‖Δ‖ ^ 2 := by
      rw [frobenius_norm_sq_eq_sum_sq, dotProduct, Fintype.sum_prod_type, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ by dsimp [δ]; ring
    have hspec : c₀ * (δ ⬝ᵥ δ) ≤ δ ⬝ᵥ (S *ᵥ δ) :=
      (posSemidef_eigenvalues_ge_iff_quadForm_orth hS_symm (c := c₀)).mp
        (fun i _ ↦ Finset.inf'_le hH.eigenvalues (Finset.mem_univ i)) δ fun v hv ↦ by
          have hv0 : v = 0 := by
            by_contra hne0; have hp := hpd.re_dotProduct_pos hne0
            rw [hv, dotProduct_zero, RCLike.zero_re] at hp; exact lt_irrefl 0 hp
          rw [hv0, zero_dotProduct]
    rw [← hnorm]; rw [← star_trivial δ] at hspec
    exact hspec.trans_eq (epmHessianMatrix_quadForm W lam X Δ)
  let ρ : ℝ := min (c₀ / (4 * (‖X‖ + 1))) (Real.sqrt (c₀ / 4))
  have hρ_pos : 0 < ρ := lt_min (by positivity) (Real.sqrt_pos.mpr (by positivity))
  refine Filter.eventually_of_mem
    (Filter.inter_mem (signPreservingSet_mem_nhds W X) (Metric.ball_mem_nhds X hρ_pos))
    fun Y hY ↦ ?_
  let Δ := Y - X; have hYeq : Y = X + Δ := (add_sub_cancel X Y).symm
  have hΔ_norm : ‖Δ‖ < ρ := by simpa [Metric.mem_ball, dist_eq_norm] using hY.2
  have hΔ1 : ‖Δ‖ ≤ c₀ / (4 * (‖X‖ + 1)) := hΔ_norm.le.trans (min_le_left _ _)
  have hcubic : |⟪Δ * Xᵀ + X * Δᵀ, Δ * Δᵀ⟫_ℝ| ≤ 2 * ‖X‖ * ‖Δ‖ ^ 3 := by
    have h1 := (Matrix.frobenius_norm_mul Δ Xᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
    have h2 := (Matrix.frobenius_norm_mul X Δᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])
    have h3 : ‖Δ * Δᵀ‖ ≤ ‖Δ‖ ^ 2 :=
      (Matrix.frobenius_norm_mul Δ Δᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose, sq])
    calc |⟪Δ * Xᵀ + X * Δᵀ, Δ * Δᵀ⟫_ℝ| ≤ ‖Δ * Xᵀ + X * Δᵀ‖ * ‖Δ * Δᵀ‖ :=
          abs_real_inner_le_norm _ _
      _ ≤ (‖Δ * Xᵀ‖ + ‖X * Δᵀ‖) * ‖Δ * Δᵀ‖ :=
          mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
      _ ≤ (2 * ‖X‖ * ‖Δ‖) * ‖Δ‖ ^ 2 := mul_le_mul (by linarith) h3 (norm_nonneg _) (by positivity)
      _ = 2 * ‖X‖ * ‖Δ‖ ^ 3 := by ring
  have hlin_abs : -(1 / 2 : ℝ) * ⟪Δ * Xᵀ + X * Δᵀ, Δ * Δᵀ⟫_ℝ ≤ (c₀ / 4) * ‖Δ‖ ^ 2 := by
    have hle : ‖X‖ * ‖Δ‖ ≤ c₀ / 4 := calc
      ‖X‖ * ‖Δ‖ ≤ (‖X‖ + 1) * (c₀ / (4 * (‖X‖ + 1))) :=
        mul_le_mul (by linarith) hΔ1 (norm_nonneg _) (by positivity)
      _ = c₀ / 4 := by field_simp
    have h3b : (1 / 2 : ℝ) * (2 * ‖X‖ * ‖Δ‖ ^ 3) ≤ (c₀ / 4) * ‖Δ‖ ^ 2 := by
      nlinarith [sq_nonneg ‖Δ‖]
    exact (le_abs_self _).trans <| by
      rw [neg_mul, abs_neg, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      exact (mul_le_mul_of_nonneg_left hcubic (by positivity)).trans h3b
  have hpoly_nonneg : 0 ≤ polyPieceObj W lam (negIndicator (W * X)) (X + Δ) -
      polyPieceObj W lam (negIndicator (W * X)) X := by
    have h4 : 0 ≤ (1 / 4 : ℝ) * ‖Δ * Δᵀ‖ ^ 2 := by positivity
    nlinarith [hX.polyPieceObj_negIndicator_add_sub_eq_hessian Δ, hc₀_quad Δ, hlin_abs, h4]
  have hXeq : polyPieceObj W lam (negIndicator (W * X)) X = epmObj W lam X := by
    rw [polyPieceObj_def, epmObj_def, hadamard_self_negIndicator]
  rw [hYeq]; linarith [epmObj_add_ge_polyPieceObj hlam (hYeq ▸ hY.1)]

private lemma sum_singleCol_prod {r rPlus : Type*} [Fintype r] [Fintype rPlus] [DecidableEq rPlus]
    (j : rPlus) (f : rPlus × r → ℝ) (u : r → ℝ) :
    ∑ i : rPlus, ∑ a : r, f (i, a) * (if i = j then u a else 0) = ∑ a : r, f (j, a) * u a := by
  have hterm : ∀ i : rPlus, (∑ a : r, f (i, a) * (if i = j then u a else 0)) =
      if i = j then ∑ a : r, f (j, a) * u a else 0 := fun i ↦ by
    split_ifs with hij
    · subst hij; rfl
    · exact Finset.sum_eq_zero fun _ _ ↦ by simp
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

private lemma epmHessianOp_singleCol {n r rPlus : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ)
    (lam : ℝ) (X : Matrix r rPlus ℝ) (j : rPlus) (u : r → ℝ) :
    let E : Matrix r rPlus ℝ := Matrix.of fun a j' ↦ if j' = j then u a else 0
    let xj : r → ℝ := fun a ↦ X a j
    let Bj : Matrix r r ℝ :=
      (X * Xᵀ - 1) + lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W)
    ⟪epmHessianOp W lam X E, E⟫_ℝ = u ⬝ᵥ (Bj *ᵥ u) + (xj ⬝ᵥ xj) * (u ⬝ᵥ u) + (xj ⬝ᵥ u) ^ 2 := by
  intro E xj Bj
  have h1 : ⟪epmHessianOp W lam X E, E⟫_ℝ =
      u ⬝ᵥ ((epmHessianMatrix W lam X).submatrix (fun a ↦ (j, a)) (fun b ↦ (j, b)) *ᵥ u) := by
    let δ : rPlus × r → ℝ := fun q ↦ E q.2 q.1
    have hqf := epmHessianMatrix_quadForm W lam X E; dsimp at hqf; rw [← hqf, star_trivial]
    simp only [dotProduct, Fintype.sum_prod_type]
    have hsum1 : ∑ i : rPlus, ∑ a : r, δ (i, a) * (epmHessianMatrix W lam X *ᵥ δ) (i, a) =
        ∑ a : r, u a * (epmHessianMatrix W lam X *ᵥ δ) (j, a) := by
      have h1 : ∀ i a, δ (i, a) * (epmHessianMatrix W lam X *ᵥ δ) (i, a) =
          (epmHessianMatrix W lam X *ᵥ δ) (i, a) * (if i = j then u a else 0) :=
        fun i a ↦ by dsimp [δ, E]; rw [mul_comm]
      have h2 : ∑ a : r, (epmHessianMatrix W lam X *ᵥ δ) (j, a) * u a =
          ∑ a : r, u a * (epmHessianMatrix W lam X *ᵥ δ) (j, a) :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ h1 i a).trans
        ((sum_singleCol_prod j (fun q ↦ (epmHessianMatrix W lam X *ᵥ δ) q) u).trans h2)
    rw [hsum1]; refine Finset.sum_congr rfl fun a _ ↦ ?_; congr 1
    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.mulVec, dotProduct]
    exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun b _ ↦ rfl).trans
      (sum_singleCol_prod j (fun q ↦ epmHessianMatrix W lam X (j, a) q) u)
  have hsub : (epmHessianMatrix W lam X).submatrix (fun a ↦ (j, a)) (fun b ↦ (j, b)) =
      (xj ⬝ᵥ xj) • (1 : Matrix r r ℝ) + Matrix.vecMulVec xj xj + Bj := by
    ext a b; simp only [Matrix.submatrix_apply, epmHessianMatrix_apply, ↓reduceIte,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, Bj, xj]; ring
  have hvv : u ⬝ᵥ (Matrix.vecMulVec xj xj *ᵥ u) = (xj ⬝ᵥ u) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    have hrow : ∀ a : r, u a * ∑ b : r, xj a * xj b * u b =
        (u a * xj a) * ∑ b : r, xj b * u b := fun a ↦ by
      rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hrow, ← Finset.sum_mul, sq]
    exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _) rfl
  rw [h1, hsub, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hvv]; ring

private lemma dot_xj_le_spec {r rPlus : Type*} [Fintype r] [Fintype rPlus] [DecidableEq rPlus]
    (X : Matrix r rPlus ℝ) (j : rPlus) :
    (fun a ↦ X a j) ⬝ᵥ (fun a ↦ X a j) ≤ Matrix.spectralNorm X ^ 2 := by
  classical
  let ej : EuclideanSpace ℝ rPlus := EuclideanSpace.single j (1 : ℝ)
  have hXej : X.toEuclideanLin ej = WithLp.toLp 2 fun a ↦ X a j := by
    ext a; simp [ej, Matrix.toLpLin_apply]
  have hle := Matrix.norm_toEuclideanLin_le_spectralNorm X ej
  rw [show ‖ej‖ = 1 by simp [ej, PiLp.norm_single], mul_one, hXej] at hle
  have hsq : ‖WithLp.toLp 2 (fun a ↦ X a j)‖ ^ 2 ≤ Matrix.spectralNorm X ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa [Real.norm_eq_abs, sq_abs, dotProduct, sq] using hsq

private lemma posSemidef_of_symm_ker_span {r : Type*} [Fintype r] {B : Matrix r r ℝ}
    (hB : B.IsSymm) (V : Submodule ℝ (EuclideanSpace ℝ r)) (hV : ∀ v ∈ V, B *ᵥ v.ofLp = 0)
    (hperp : ∀ u ∈ Vᗮ, 0 ≤ u.ofLp ⬝ᵥ (B *ᵥ u.ofLp)) : B.PosSemidef := by
  classical
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]; refine ⟨isHermitian_of_isSymm hB, fun x ↦ ?_⟩
  let y : EuclideanSpace ℝ r := WithLp.toLp 2 x
  have hy : y = V.starProjection y + Vᗮ.starProjection y :=
    (Submodule.starProjection_add_starProjection_orthogonal y).symm
  let u : EuclideanSpace ℝ r := Vᗮ.starProjection y
  have hu_mem : u ∈ Vᗮ := by
    have hsub := Submodule.sub_starProjection_mem_orthogonal (K := V) y
    rwa [show y - V.starProjection y = u from sub_eq_of_eq_add' hy] at hsub
  have hv_zero : B *ᵥ (V.starProjection y).ofLp = 0 :=
    hV _ (Submodule.starProjection_apply_mem V y)
  have hyx : x = (V.starProjection y).ofLp + u.ofLp := by
    ext a; exact congrArg (fun z : EuclideanSpace ℝ r ↦ z.ofLp a) hy
  have hBx : B *ᵥ x = B *ᵥ u.ofLp := by rw [hyx, Matrix.mulVec_add, hv_zero, zero_add]
  have hdot : x ⬝ᵥ (B *ᵥ u.ofLp) = u.ofLp ⬝ᵥ (B *ᵥ u.ofLp) := by
    rw [hyx, add_dotProduct]
    have h0 : (V.starProjection y).ofLp ⬝ᵥ (B *ᵥ u.ofLp) = 0 := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose B (V.starProjection y).ofLp,
        hB.eq, hv_zero, zero_dotProduct]
    rw [h0, zero_add]
  rw [star_trivial, hBx, hdot]; exact hperp u hu_mem

private lemma norm_mul_negInd_sq {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [Fintype rPlus] (W : Matrix n r ℝ) (X Δ : Matrix r rPlus ℝ) :
    ‖(W * Δ) ⊙ negIndicator (W * X)‖ ^ 2 = ∑ j : rPlus, (fun a ↦ Δ a j) ⬝ᵥ
      ((Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W) *ᵥ fun a ↦ Δ a j) := by
  rw [frobenius_norm_sq_eq_sum_sq, Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc ∑ s : n, ((W * Δ) ⊙ negIndicator (W * X)) s j ^ 2 = ∑ s : n, ∑ a : r,
        Δ a j * (W s a * (negIndicator (W * X) s j * ∑ b : r, W s b * Δ b j)) :=
        Finset.sum_congr rfl fun s _ ↦ by
          have hni := congr_fun (congr_fun (hadamard_negIndicator_self (W * X)) s) j
          simp only [Matrix.hadamard_apply, Matrix.mul_apply] at hni ⊢
          calc ((∑ a : r, W s a * Δ a j) * negIndicator (W * X) s j) ^ 2 =
                (∑ a : r, W s a * Δ a j) * (negIndicator (W * X) s j *
                  negIndicator (W * X) s j * ∑ b : r, W s b * Δ b j) := by ring
            _ = (∑ a : r, W s a * Δ a j) *
                  (negIndicator (W * X) s j * ∑ b : r, W s b * Δ b j) := by rw [hni]
            _ = ∑ a : r, Δ a j * (W s a * (negIndicator (W * X) s j *
                  ∑ b : r, W s b * Δ b j)) := by
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ by ring
    _ = _ := by
        rw [Finset.sum_comm]; simp only [dotProduct, Matrix.mulVec]
        simp_rw [sum_tr_diag_mul, Finset.mul_sum]

private lemma frob_inner_mul_tr_sum_col {r rPlus : Type*} [Fintype r] [Fintype rPlus]
    (M : Matrix r r ℝ) (Δ : Matrix r rPlus ℝ) :
    ⟪M, Δ * Δᵀ⟫_ℝ = ∑ j : rPlus, (fun a ↦ Δ a j) ⬝ᵥ (M *ᵥ fun a ↦ Δ a j) := by
  calc ⟪M, Δ * Δᵀ⟫_ℝ = ∑ a : r, ∑ b : r, M a b * ∑ j : rPlus, Δ a j * Δ b j := by
        rw [Matrix.frobenius_real_inner_eq_sum_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply]
    _ = ∑ a : r, ∑ j : rPlus, ∑ b : r, Δ a j * (M a b * Δ b j) := Finset.sum_congr rfl fun a _ ↦
        (Finset.sum_congr rfl fun b _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring).trans Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [dotProduct, Matrix.mulVec]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [Finset.mul_sum]

/-- Theorem 1 (`\label{thm:second order}`, positive semidefinite branch). Note that
`S.PosSemidef` follows automatically from `hS_symm` and `heig` (`Matrix.spectralNorm X ^ 2 ≥ 0`),
so `heig` alone suffices alongside `hker`. -/
theorem IsStationaryPoint.isLocalMin_of_epmHessianMatrix_posSemidef {n r rPlus : Type*}
    [Fintype n] [DecidableEq n] [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus]
    {W : Matrix n r ℝ} {lam : ℝ} (hlam : 0 ≤ lam) {X : Matrix r rPlus ℝ}
    (hX : IsStationaryPoint W lam X)
    (hker : ∀ Δ₀ : Matrix r rPlus ℝ, epmHessianOp W lam X Δ₀ = 0 ↔ Δ₀ ∈ skewTangentSubspace X)
    (heig : ∀ i : rPlus × r,
      (isHermitian_of_isSymm (isSymm_epmHessianMatrix W lam X)).eigenvalues i ≠ 0 →
      Matrix.spectralNorm X ^ 2 ≤
        (isHermitian_of_isSymm (isSymm_epmHessianMatrix W lam X)).eigenvalues i) :
    IsLocalMin (epmObj W lam) X := by
  classical
  let S := epmHessianMatrix W lam X; have hS_symm : S.IsSymm := isSymm_epmHessianMatrix W lam X
  have hquad_orth : ∀ δ : rPlus × r → ℝ, (∀ v : rPlus × r → ℝ, S *ᵥ v = 0 → v ⬝ᵥ δ = 0) →
      Matrix.spectralNorm X ^ 2 * (δ ⬝ᵥ δ) ≤ δ ⬝ᵥ (S *ᵥ δ) :=
    (posSemidef_eigenvalues_ge_iff_quadForm_orth hS_symm).mp heig
  have hS_ker : ∀ v : rPlus × r → ℝ, S *ᵥ v = 0 →
      ∀ Δ : Matrix r rPlus ℝ, (∀ a i, Δ a i = v (i, a)) → epmHessianOp W lam X Δ = 0 := by
    intro v hv Δ hΔ; ext a i
    have hδv : (fun q : rPlus × r ↦ Δ q.2 q.1) = v := funext fun q ↦ hΔ q.2 q.1
    rw [← epmHessianMatrix_mulVec_eq W lam X Δ i a, hδv, hv, Pi.zero_apply, Matrix.zero_apply]
  have hBj_psd : ∀ j : rPlus, ((X * Xᵀ - 1) +
      lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W)).PosSemidef := by
    intro j; let xj : EuclideanSpace ℝ r := WithLp.toLp 2 fun a ↦ X a j
    let M : Matrix r r ℝ := X * Xᵀ - 1
    let Bj : Matrix r r ℝ :=
      M + lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W)
    have hBj_symm : Bj.IsSymm := by
      ext a b
      simp only [Bj, M, Matrix.transpose_apply, Matrix.add_apply, Matrix.sub_apply,
        Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hXsym : (∑ x : rPlus, X b x * X a x) = ∑ x : rPlus, X a x * X b x :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      have hWsym : (∑ x : n, W x b * negIndicator (W * X) x j * W x a) =
          ∑ x : n, W x a * negIndicator (W * X) x j * W x b :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      by_cases hab : a = b
      · subst hab; rfl
      · simp only [hab, Ne.symm hab, ↓reduceIte]
        rw [hXsym, hWsym]
    have hBj_xj : Bj *ᵥ xj.ofLp = 0 := by
      ext a; have hj := congr_fun (congr_fun (isStationaryPoint_iff.mp hX) a) j
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at hj
      have h1 : (M *ᵥ xj.ofLp) a = (M * X) a j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, xj]
      have h2 : ((Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W) *ᵥ xj.ofLp) a =
          (Wᵀ * negPart (W * X)) a j := by
        rw [Matrix.mulVec, dotProduct, sum_tr_diag_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, xj]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hns := congr_fun (congr_fun (hadamard_self_negIndicator (W * X)) s) j
        rw [Matrix.hadamard_apply] at hns
        have hmul : ∑ b : r, W s b * X b j = (W * X) s j := rfl
        rw [hmul, mul_comm (negIndicator (W * X) s j), hns]
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h1, h2]; exact hj
    have hBj_col : ∀ Δ₀ ∈ skewTangentSubspace X, Bj *ᵥ (fun a ↦ Δ₀ a j) = 0 := by
      intro Δ₀ hΔ₀
      have hskew : Δ₀ * Xᵀ * X + X * Δ₀ᵀ * X = 0 := by
        rw [← Matrix.add_mul, mem_skewTangentSubspace_iff.mp hΔ₀, Matrix.zero_mul]
      ext a
      have ha : epmHessianOp W lam X Δ₀ a j = 0 := by rw [(hker Δ₀).mpr hΔ₀, Matrix.zero_apply]
      have hs := congr_fun (congr_fun hskew a) j
      simp only [epmHessianOp_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.zero_apply] at ha hs
      have h1 : (M *ᵥ (fun c ↦ Δ₀ c j)) a = (M * Δ₀) a j := by
        simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      have h2 : ((Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W) *ᵥ
          (fun c ↦ Δ₀ c j)) a = (Wᵀ * ((W * Δ₀) ⊙ negIndicator (W * X))) a j := by
        rw [Matrix.mulVec, dotProduct, sum_tr_diag_mul]
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.hadamard_apply]
        exact Finset.sum_congr rfl fun s _ ↦ by ring
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        h1, h2]; dsimp [M] at *; linarith
    let colsSet : Set (EuclideanSpace ℝ r) :=
      {w | ∃ Δ₀ ∈ skewTangentSubspace X, w = WithLp.toLp 2 fun a ↦ Δ₀ a j}
    let V : Submodule ℝ (EuclideanSpace ℝ r) := Submodule.span ℝ (Set.insert xj colsSet)
    refine posSemidef_of_symm_ker_span hBj_symm V (fun v hv ↦ ?_) (fun u hu ↦ ?_)
    · refine Submodule.span_induction (fun w hw ↦ ?_) (by simp)
        (fun x y _ _ hx hy ↦ by simpa [Matrix.mulVec_add] using congrArg₂ (· + ·) hx hy)
        (fun c x _ hx ↦ by simpa [Matrix.mulVec_smul] using congrArg (c • ·) hx) hv
      rcases hw with rfl | ⟨Δ₀, hΔ₀, rfl⟩; exacts [hBj_xj, hBj_col Δ₀ hΔ₀]
    · have hux : xj.ofLp ⬝ᵥ u.ofLp = 0 := by
        simpa [PiLp.inner_apply, dotProduct, mul_comm] using
          (Submodule.mem_orthogonal V u).mp hu xj (Submodule.subset_span (Set.mem_insert _ _))
      let E : Matrix r rPlus ℝ := Matrix.of fun a j' ↦ if j' = j then u.ofLp a else 0
      let δ : rPlus × r → ℝ := fun q ↦ E q.2 q.1
      have hδ_orth : ∀ v : rPlus × r → ℝ, S *ᵥ v = 0 → v ⬝ᵥ δ = 0 := by
        intro v hv; let Δv : Matrix r rPlus ℝ := Matrix.of fun a i ↦ v (i, a)
        have hΔv_skew : Δv ∈ skewTangentSubspace X :=
          (hker Δv).mp (hS_ker v hv Δv (fun _ _ ↦ rfl))
        let w : EuclideanSpace ℝ r := WithLp.toLp 2 fun a ↦ Δv a j
        have hw_u : ⟪w, u⟫_ℝ = 0 := (Submodule.mem_orthogonal V u).mp hu w
          (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨Δv, hΔv_skew, rfl⟩))
        have hw_eq : ∑ a : r, v (j, a) * u.ofLp a = 0 := by
          simpa [PiLp.inner_apply, w, Δv, mul_comm] using hw_u
        rw [dotProduct, Fintype.sum_prod_type]
        exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ rfl).trans
          ((sum_singleCol_prod j v u.ofLp).trans hw_eq)
      have hδ_norm : δ ⬝ᵥ δ = u.ofLp ⬝ᵥ u.ofLp := by
        rw [dotProduct, Fintype.sum_prod_type, dotProduct]
        have h1 : ∀ i a, δ (i, a) * δ (i, a) = δ (i, a) * (if i = j then u.ofLp a else 0) :=
          fun _ _ ↦ rfl
        have h2 : ∑ a : r, δ (j, a) * u.ofLp a = ∑ a : r, u.ofLp a * u.ofLp a :=
          Finset.sum_congr rfl fun a _ ↦ by simp [δ, E]
        exact (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ h1 i a).trans
          ((sum_singleCol_prod j δ u.ofLp).trans h2)
      have hE_quad : Matrix.spectralNorm X ^ 2 * (u.ofLp ⬝ᵥ u.ofLp) ≤
          ⟪epmHessianOp W lam X E, E⟫_ℝ := by
        have hspec := hquad_orth δ hδ_orth; rw [hδ_norm, ← star_trivial δ] at hspec
        exact hspec.trans_eq (epmHessianMatrix_quadForm W lam X E)
      have hcol_eq := epmHessianOp_singleCol W lam X j u.ofLp; dsimp at hcol_eq
      have hprod : xj.ofLp ⬝ᵥ xj.ofLp * (u.ofLp ⬝ᵥ u.ofLp) ≤
          Matrix.spectralNorm X ^ 2 * (u.ofLp ⬝ᵥ u.ofLp) :=
        mul_le_mul_of_nonneg_right (dot_xj_le_spec X j)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
      change ⟪epmHessianOp W lam X E, E⟫_ℝ = u.ofLp ⬝ᵥ (Bj *ᵥ u.ofLp) +
        (xj.ofLp ⬝ᵥ xj.ofLp) * (u.ofLp ⬝ᵥ u.ofLp) + (xj.ofLp ⬝ᵥ u.ofLp) ^ 2 at hcol_eq
      nlinarith [hE_quad, hcol_eq, hux, hprod]
  have hpoly_nonneg : ∀ Δ : Matrix r rPlus ℝ,
      0 ≤ polyPieceObj W lam (negIndicator (W * X)) (X + Δ) -
        polyPieceObj W lam (negIndicator (W * X)) X := by
    intro Δ; have hdiff := hX.polyPieceObj_negIndicator_add_sub_eq_sum_squares Δ
    have hpen_eq : (lam / 2) * ‖(W * Δ) ⊙ negIndicator (W * X)‖ ^ 2 +
        (1 / 2 : ℝ) * ⟪X * Xᵀ - 1, Δ * Δᵀ⟫_ℝ =
        (1 / 2 : ℝ) * ∑ j : rPlus, (fun a ↦ Δ a j) ⬝ᵥ
          (((X * Xᵀ - 1) + lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W))
            *ᵥ fun a ↦ Δ a j) := by
      rw [norm_mul_negInd_sq, frob_inner_mul_tr_sum_col]
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hsum_nn : 0 ≤ ∑ j : rPlus, (fun a ↦ Δ a j) ⬝ᵥ (((X * Xᵀ - 1) +
        lam • (Wᵀ * Matrix.diagonal (fun s ↦ negIndicator (W * X) s j) * W)) *ᵥ
          fun a ↦ Δ a j) :=
      Finset.sum_nonneg fun j _ ↦ by simpa using (hBj_psd j).re_dotProduct_nonneg (fun a ↦ Δ a j)
    have hsq_nn : 0 ≤ (1 / 4 : ℝ) * ‖Δ * Xᵀ + X * Δᵀ + Δ * Δᵀ‖ ^ 2 := by positivity
    nlinarith [hdiff, hpen_eq, hsum_nn, hsq_nn]
  filter_upwards [signPreservingSet_mem_nhds W X] with Y hY
  have hYeq : Y = X + (Y - X) := (add_sub_cancel X Y).symm
  have hXeq : polyPieceObj W lam (negIndicator (W * X)) X = epmObj W lam X := by
    rw [polyPieceObj_def, epmObj_def, hadamard_self_negIndicator]
  rw [hYeq]; linarith [epmObj_add_ge_polyPieceObj hlam (hYeq ▸ hY), hpoly_nonneg (Y - X)]

/-- Theorem 1 (`\label{thm:second order}`, combined statement). -/
theorem IsStationaryPoint.isLocalMin_second_order {n r rPlus : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] {W : Matrix n r ℝ} {lam : ℝ}
    (hlam : 0 ≤ lam) {X : Matrix r rPlus ℝ} (hX : IsStationaryPoint W lam X)
    (hcond : (epmHessianMatrix W lam X).PosDef ∨
      ((epmHessianMatrix W lam X).PosSemidef ∧
        (∀ Δ₀ : Matrix r rPlus ℝ, epmHessianOp W lam X Δ₀ = 0 ↔ Δ₀ ∈ skewTangentSubspace X) ∧
        ∀ i : rPlus × r,
          (isHermitian_of_isSymm (isSymm_epmHessianMatrix W lam X)).eigenvalues i ≠ 0 →
          Matrix.spectralNorm X ^ 2 ≤
            (isHermitian_of_isSymm (isSymm_epmHessianMatrix W lam X)).eigenvalues i)) :
    IsLocalMin (epmObj W lam) X := by
  rcases hcond with hpd | ⟨_, hker, heig⟩
  · exact hX.isLocalMin_of_epmHessianMatrix_posDef hlam hpd
  · exact hX.isLocalMin_of_epmHessianMatrix_posSemidef hlam hker heig

/-- Unscaled block matrix from eq. (`\label{S}`, line 370) where `λ` is omitted (`lam = 1`). -/
noncomputable def epmUnscaledBlockMatrix {n r rPlus : Type*} [Fintype n] [DecidableEq n]
    [Fintype r] [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ)
    (X : Matrix r rPlus ℝ) : Matrix (rPlus × r) (rPlus × r) ℝ := epmHessianMatrix W 1 X

theorem epmUnscaledBlockMatrix_def {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ)
    (X : Matrix r rPlus ℝ) : epmUnscaledBlockMatrix W X = epmHessianMatrix W 1 X := by rfl

@[simp, grind =]
theorem epmUnscaledBlockMatrix_apply {n r rPlus : Type*} [Fintype n] [DecidableEq n] [Fintype r]
    [DecidableEq r] [Fintype rPlus] [DecidableEq rPlus] (W : Matrix n r ℝ)
    (X : Matrix r rPlus ℝ) (p q : rPlus × r) :
    epmUnscaledBlockMatrix W X p q = epmHessianMatrix W 1 X p q := by rfl

/-- Real-carrier counterexample refuting the unscaled matrix `epmUnscaledBlockMatrix` in
eq. (`\label{S}`). -/
theorem not_isLocalMin_of_unscaled_S_posDef :
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 2], ![2, 4]]
    let lam : ℝ := 1 / 72
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      -(1 / (2 * Real.sqrt 2)) • Matrix.of ![![1, 1], ![1, 1]]
    IsStationaryPoint W lam X ∧ (∀ i j : Fin 2, X i j < 0) ∧
      (∀ i j : Fin 2, (W * X) i j < 0) ∧ (epmUnscaledBlockMatrix W X).PosDef ∧
      ¬ IsLocalMin (epmObj W lam) X := by
  intro W lam X; have hs2 : 0 < Real.sqrt 2 := by positivity
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by positivity)
  have hinv_sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by rw [inv_pow, hsq2]; norm_num
  have hXneg : ∀ i j : Fin 2, X i j < 0 := by intro i j; fin_cases i <;> fin_cases j <;> simp [X]
  have hWX_eq : W * X = (-3 / Real.sqrt 2) • Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [W, X, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hWXneg : ∀ i j : Fin 2, (W * X) i j < 0 := by
    intro i j; rw [hWX_eq]; fin_cases i <;> fin_cases j <;>
      simp [Matrix.smul_apply, smul_eq_mul,
        div_neg_of_neg_of_pos (by norm_num : (-3 : ℝ) < 0) hs2]
  have hTneg : negIndicator (W * X) = Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [negIndicator_apply, hWXneg]
  have hXXt : X * Xᵀ = (1 / 4 : ℝ) • Matrix.of ![![1, 1], ![1, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [X, Matrix.mul_apply, Fin.sum_univ_two]; ring_nf; rw [hinv_sq]; norm_num
  have hstat : IsStationaryPoint W lam X := by
    have hhad : (W * X) ⊙ negIndicator (W * X) = W * X := by
      rw [hadamard_self_negIndicator]; ext i j; simp [negPart_apply, min_eq_left (hWXneg i j).le]
    rw [isStationaryPoint_iff, ← hadamard_self_negIndicator (W * X), hhad, hXXt, hWX_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      · simp [W, X, lam, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hpd : (epmUnscaledBlockMatrix W X).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_of_isSymm (isSymm_epmHessianMatrix W 1 X), fun v hv ↦ ?_⟩
    rw [star_trivial]; let d : (Fin 2 × Fin 2) → ℝ := v
    have hnorm : 0 < d (0, 0) ^ 2 + d (0, 1) ^ 2 + d (1, 0) ^ 2 + d (1, 1) ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : d (0, 0) = 0 ∧ d (0, 1) = 0 ∧ d (1, 0) = 0 ∧ d (1, 1) = 0 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (d (0, 0)), sq_nonneg (d (0, 1)),
          sq_nonneg (d (1, 0)), sq_nonneg (d (1, 1))]
      apply hv; ext p; rcases p with ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [d, h0]
    have hqf : v ⬝ᵥ (epmUnscaledBlockMatrix W X *ᵥ v) =
        3 * (d (0, 0) ^ 2 + d (0, 1) ^ 2 + d (1, 0) ^ 2 + d (1, 1) ^ 2) +
        (65 / 4) * ((d (0, 0) + d (0, 1)) ^ 2 + (d (1, 0) + d (1, 1)) ^ 2) +
        (1 / 4) * ((d (0, 0) + d (1, 0)) ^ 2 + (d (0, 1) + d (1, 1)) ^ 2) +
        (1 / 8) * (d (0, 0) + d (0, 1) + d (1, 0) + d (1, 1)) ^ 2 := by
      simp only [epmUnscaledBlockMatrix_apply, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fin.sum_univ_two, epmHessianMatrix_apply, hTneg, hXXt, Fin.reduceEq, ↓reduceIte,
        Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
        smul_eq_mul, Matrix.of_apply]
      simp [W, X, d]; ring_nf; simp [hinv_sq]; ring
    rw [hqf]
    nlinarith [sq_nonneg (d (0, 0) + d (0, 1)), sq_nonneg (d (1, 0) + d (1, 1)),
      sq_nonneg (d (0, 0) + d (1, 0)), sq_nonneg (d (0, 1) + d (1, 1)),
      sq_nonneg (d (0, 0) + d (0, 1) + d (1, 0) + d (1, 1))]
  have hnotmin : ¬ IsLocalMin (epmObj W lam) X := by
    intro hmin; let D : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 1]]
    obtain ⟨ε, hε, hle⟩ := Metric.eventually_nhds_iff.mp hmin
    let t : ℝ := min (ε / (2 * (‖D‖ + 1))) (1 / (4 * Real.sqrt 2))
    have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
    have ht_min : epmObj W lam X ≤ epmObj W lam (X + t • D) := hle <| by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hmul : t * ‖D‖ ≤ (ε / (2 * (‖D‖ + 1))) * (‖D‖ + 1) :=
        mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg D) (by positivity)
      have hdiv : (ε / (2 * (‖D‖ + 1))) * (‖D‖ + 1) = ε / 2 := by field_simp
      linarith
    have hWD : W * D = (2 : ℝ) • D := by
      ext i j; fin_cases i <;> fin_cases j <;>
        · simp [W, D, Matrix.mul_apply, Fin.sum_univ_two]; ring
    have hW_tD : W * (X + t • D) = W * X + t • (W * D) := by
      rw [Matrix.mul_add, Matrix.mul_smul W t D]
    have hWX_tD : ∀ i j : Fin 2, (W * (X + t • D)) i j < 0 := by
      have ht_small : 2 * t < 3 / Real.sqrt 2 := calc
        2 * t ≤ 2 * (1 / (4 * Real.sqrt 2)) := by
          linarith [min_le_right (ε / (2 * (‖D‖ + 1))) (1 / (4 * √2))]
        _ = 1 / (2 * Real.sqrt 2) := by ring
        _ < 3 / Real.sqrt 2 := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
      intro i j; rw [hW_tD, hWX_eq, hWD, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
        smul_eq_mul, smul_eq_mul, neg_div]
      fin_cases i <;> fin_cases j <;> simp [D] <;> linarith
    have hneg_tD : negPart (W * (X + t • D)) = W * (X + t • D) := by
      ext i j; simp [negPart_apply, min_eq_left (hWX_tD i j).le]
    have hneg_X : negPart (W * X) = W * X := by
      ext i j; simp [negPart_apply, min_eq_left (hWXneg i j).le]
    have hdiff : epmObj W lam (X + t • D) - epmObj W lam X = t ^ 2 * (4 * t ^ 2 - 17 / 9) := by
      rw [epmObj_def, epmObj_def, hneg_tD, hneg_X]
      have hnorm_X : ‖X * Xᵀ - 1‖ ^ 2 = (5 / 4 : ℝ) := by
        rw [frobenius_norm_sq_eq_sum_sq, hXXt, Fin.sum_univ_two, Fin.sum_univ_two]; simp; norm_num
      have hnorm_WX : ‖W * X‖ ^ 2 = 18 := by
        rw [hWX_eq, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, div_pow, neg_sq, hsq2,
          frobenius_norm_sq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
      have hDtD : D * Dᵀ = (2 : ℝ) • D := by
        ext i j; fin_cases i <;> fin_cases j <;>
          · simp [D, Matrix.mul_apply, Fin.sum_univ_two]; ring
      have hXD : X * Dᵀ + D * Xᵀ = 0 := by
        ext i j; simp only [X, D, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Fin.sum_univ_two]
        fin_cases i <;> fin_cases j <;> simp
      have hmul_tD : (X + t • D) * (X + t • D)ᵀ - 1 = (X * Xᵀ - 1) + t ^ 2 • (D * Dᵀ) := by
        have hgen : ∀ A B : Matrix (Fin 2) (Fin 2) ℝ, A * Bᵀ + B * Aᵀ = 0 →
            (A + t • B) * (A + t • B)ᵀ - 1 = (A * Aᵀ - 1) + t ^ 2 • (B * Bᵀ) := fun A B hAB ↦ by
          ext i j; have h0 := congr_fun (congr_fun hAB i) j
          simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, Fin.sum_univ_two] at h0 ⊢
          linear_combination t * h0
        exact hgen X D hXD
      have hnorm_X_tD : ‖(X + t • D) * (X + t • D)ᵀ - 1‖ ^ 2 =
          (5 / 4 : ℝ) - 8 * t ^ 2 + 16 * t ^ 4 := by
        rw [hmul_tD, frobenius_norm_sq_eq_sum_sq, hXXt, hDtD, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [D]; ring
      have hnorm_W_tD : ‖W * (X + t • D)‖ ^ 2 = 18 + 16 * t ^ 2 := by
        have hWD_norm : ‖W * D‖ ^ 2 = 16 := by
          rw [frobenius_norm_sq_eq_sum_sq, hWD, Fin.sum_univ_two, Fin.sum_univ_two]
          simp [D]; norm_num
        have hWX_WD : ⟪W * X, W * D⟫_ℝ = 0 := by
          rw [Matrix.frobenius_real_inner_eq_sum_mul, hWX_eq, hWD, Fin.sum_univ_two,
            Fin.sum_univ_two]; simp [D]
        have h0 : ⟪W * X, t • (W * D)⟫_ℝ = 0 := by
          rw [real_inner_comm, frob_smul_left, real_inner_comm, hWX_WD, mul_zero]
        rw [hW_tD, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow, h0,
          hnorm_WX, hWD_norm]; ring
      rw [hnorm_X_tD, hnorm_X, hnorm_W_tD, hnorm_WX]; dsimp [lam]; ring
    have ht_sq_le : t ^ 2 ≤ 1 / 32 :=
      (pow_le_pow_left₀ ht_pos.le (min_le_right _ _) 2).trans_eq
        (by field_simp; rw [hsq2]; norm_num)
    have hneg_diff : epmObj W lam (X + t • D) - epmObj W lam X < 0 := by
      rw [hdiff]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos ht_pos) (by linarith)
    linarith
  exact ⟨hstat, hXneg, hWXneg, hpd, hnotmin⟩

end SecondOrderOptimality

end Papers.arxiv_2102_08048
