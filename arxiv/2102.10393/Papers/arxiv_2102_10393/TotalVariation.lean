module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. H. Bentbib, A. El Hachimi, K. Jbilou, A.
   Ratnani, "On the tensor nuclear norm and the total variation regularization for image and
   video completion", arXiv:2102.10393, https://arxiv.org/abs/2102.10393. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10393.Basic

/-!
# Periodic Total Variation Regularization and Exact ADMM Subproblem Solvers

Formalization of the first- and second-order periodic total variation operators and the exact
closed-form ADMM subproblem solvers in Section 3 of `arXiv:2102.10393`:

- **Periodic finite-difference operators (Sections 3.1–3.2)**: circulant difference matrices
  `diffMat1Right` (`C_m^1`), `diffMat1Left` (`C_p^2`), and `diffMat2` (`C_i`), slice/tensor
  difference operators `tensorD1_1`, `tensorD1_2`, `tensorD2_1`, `tensorD2_2`, their inner-product
  adjoints, and isotropic total variations `tv1` (`\eqref{eq 3.3}`) and `tv2` (`\eqref{eq 3.13}`).
- **2D isotropic shrinkage (`\eqref{eq 3.12}`, `\eqref{eq 3.22}`)**: `shrink2D` and unique
  global proximal optimality (`shrink2D_proximal_unique_min`, `wShrinkUpdate_unique_min`).
- **2D-DFT closed-form Sylvester solvers (`\eqref{mat1}`, `\eqref{eq 477}`, `\eqref{eq A1}`,
  `\eqref{eq A2}`, `\eqref{eq A3}`)**: normal-equation characterizations of the quadratic
  `A`-subproblems (`aSubproblem1_min_iff_normal`, `aSubproblem2_min_iff_normal`), Kronecker-DFT
  diagonalization, invertibility for `β₁ > 0, β₂ ≥ 0`, and unique closed-form formulas
  (`solveASubproblem1_spec`, `solveASubproblem2_spec`), plus the `3 × 3` counterexample
  `diffMat1Left_sq_eigenvalue_counterexample` to unstarred `\Lambda_1^2` at line 552.

## Main declarations

- `diffMat1Right`, `diffMat1Left`, `diffMat2`, `tv1`, `tv2`, `tv1_nonneg`, `tv2_nonneg`.
- `shrink2D`, `shrink2D_proximal_unique_min`, `wShrinkUpdate`, `wShrinkUpdate_unique_min`.
- `aSubproblem1_min_iff_normal`, `aSubproblem2_min_iff_normal`, `solveASubproblem1`,
  `solveASubproblem2`, `solveASubproblem1_spec`, `solveASubproblem2_spec`,
  `diffMat1Left_sq_eigenvalue_counterexample`.

## Source correspondence

Anchored to `Tensor-completion.tex` (Sections 3.1 and 3.2):

- `\eqref{eq 3.3}`: `diffMat1Right`, `diffMat1Left`, `tensorD1_1`, `tensorD1_2`, `tv1`.
- `\eqref{mat1}`, `\eqref{eq 47}`, `\eqref{eq 477}`, `\eqref{eq A1}`:
  `aSubproblem1_min_iff_normal`, `solveASubproblem1`, `solveASubproblem1_spec`.
- `\eqref{eq 3.12}`: `shrink2D`, `shrink2D_proximal_unique_min`, `wShrinkUpdate_unique_min`.
- `\eqref{eq 3.13}`: `diffMat2`, `tensorD2_1`, `tensorD2_2`, `tv2`.
- `\eqref{eq A2}`, `\eqref{eq A3}`: `aSubproblem2_min_iff_normal`, `solveASubproblem2`,
  `solveASubproblem2_spec`.
- `\eqref{eq 3.22}`: `wShrinkUpdate_unique_min`.

## Formalization Notes

- **`Tensor-completion.tex:552` (unstarred `\Lambda_1^2`, `\Lambda_2^2` before `\eqref{eq A1}`)**:
  the paper writes `(C_{n_1}^2)^T C_{n_1}^2 = F_{n_1}^* \Lambda_1^2 F_{n_1}` and
  `(C_{n_2}^1)^T C_{n_2}^1 = F_{n_2}^* \Lambda_2^2 F_{n_2}` where
  `C_{n_1}^2 = F_{n_1}^* \Lambda_1 F_{n_1}` and `C_{n_2}^1 = F_{n_2}^* \Lambda_2 F_{n_2}`. Because
  `C_{n_1}^2` and `C_{n_2}^1` are real non-symmetric circulant matrices with non-real complex
  eigenvalues, `(C_{n_1}^2)^T C_{n_1}^2 = F_{n_1}^* \Lambda_1^* \Lambda_1 F_{n_1} =
  F_{n_1}^* |\Lambda_1|^2 F_{n_1}` (`dft_circulant_transpose_mul_self`); see
  `diffMat1Left_sq_eigenvalue_counterexample` for an explicit `3 × 3` counterexample.
-/

@[expose] public section

namespace Papers.arxiv_2102_10393

open scoped Matrix ComplexOrder Kronecker

/-! ### 1. Periodic Finite-Difference Operators and Total Variation -/

section PeriodicTotalVariation

variable {n₁ n₂ n₃ : ℕ}

/-- First-order horizontal periodic difference matrix `C_m^1 ∈ ℝ^{m × m}` (`\label{sec 3}`):
`-1` on the main diagonal and `+1` on the cyclic subdiagonal `(j + 1, j)`. -/
def diffMat1Right (m : ℕ) [NeZero m] : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.circulant fun i : Fin m ↦
    (if i = 0 then (-1 : ℝ) else 0) + (if i = 1 then 1 else 0)

/-- First-order vertical periodic difference matrix `C_p^2 ∈ ℝ^{p × p}` (`\label{sec 3}`):
`-1` on the main diagonal and `+1` on the cyclic superdiagonal `(i, i + 1)`. -/
def diffMat1Left (p : ℕ) [NeZero p] : Matrix (Fin p) (Fin p) ℝ :=
  (diffMat1Right p)ᵀ

/-- Second-order periodic difference matrix `C_m ∈ ℝ^{m × m}` (`\label{sec 3}`):
`(1 / 2) * circ(-2, 1, 0, ..., 0, 1)`. -/
noncomputable def diffMat2 (m : ℕ) [NeZero m] : Matrix (Fin m) (Fin m) ℝ :=
  (1 / 2 : ℝ) • Matrix.circulant fun i : Fin m ↦
    (if i = 0 then (-2 : ℝ) else 0) + (if i = 1 then 1 else 0) + (if i = -1 then 1 else 0)

/-- Right multiplication by `diffMat1Right` computes periodic horizontal differences
`(M * C_{n₂}^1)_{i,j} = M_{i, j+1} - M_{i, j}`. -/
theorem mul_diffMat1Right_apply [NeZero n₂] (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (i : Fin n₁) (j : Fin n₂) :
    (M * diffMat1Right n₂) i j = M i (j + 1) - M i j := by
  simp only [Matrix.mul_apply, diffMat1Right, Matrix.circulant_apply, mul_add]
  rw [Finset.sum_add_distrib, Finset.sum_eq_single j, Finset.sum_eq_single (j + 1)]
  · simp; ring
  · intro r _ hr
    have hsub : r - j ≠ 1 := fun h ↦ hr (by rw [← h]; abel)
    simp [hsub]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro r _ hr
    have hsub : r - j ≠ 0 := sub_ne_zero.mpr hr
    simp [hsub]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Left multiplication by `diffMat1Left` computes periodic vertical differences
`(C_{n₁}^2 * M)_{i,j} = M_{i+1, j} - M_{i, j}`. -/
theorem diffMat1Left_mul_apply [NeZero n₁] (M : Matrix (Fin n₁) (Fin n₂) ℝ)
    (i : Fin n₁) (j : Fin n₂) :
    (diffMat1Left n₁ * M) i j = M (i + 1) j - M i j := by
  have htr : (diffMat1Left n₁ * M) i j = (Mᵀ * diffMat1Right n₁) j i := by
    rw [← Matrix.transpose_apply (Mᵀ * diffMat1Right n₁) i j, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rfl
  rw [htr, mul_diffMat1Right_apply]
  rfl

/-- Symmetry of `diffMat2`: `(diffMat2 m)ᵀ = diffMat2 m`. -/
theorem transpose_diffMat2 (m : ℕ) [NeZero m] : (diffMat2 m)ᵀ = diffMat2 m := by
  rw [diffMat2, Matrix.transpose_smul, Matrix.transpose_circulant]
  refine congrArg ((1 / 2 : ℝ) • ·) (congrArg Matrix.circulant (funext fun i ↦ ?_))
  have h1 : (-i = (1 : Fin m)) ↔ (i = -1) :=
    ⟨fun h ↦ by simpa using congrArg Neg.neg h, fun h ↦ by simp [h]⟩
  have h2 : (-i = (-1 : Fin m)) ↔ (i = 1) :=
    ⟨fun h ↦ by simpa using congrArg Neg.neg h, fun h ↦ by simp [h]⟩
  simp only [neg_eq_zero, h1, h2]; ring

/-- First-order horizontal tensor derivative `D_1^1(A)` (`\eqref{eq 3.3}`). -/
def tensorD1_1 [NeZero n₂] (A : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ A k * diffMat1Right n₂

/-- First-order vertical tensor derivative `D_1^2(A)` (`\eqref{eq 3.3}`). -/
def tensorD1_2 [NeZero n₁] (A : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ diffMat1Left n₁ * A k

/-- Adjoint operator `(D_1^1)^T` on `Tensor3 n₁ n₂ n₃ ℝ` (`\eqref{mat1}`). -/
def tensorD1_1_adj [NeZero n₂] (Y : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ Y k * (diffMat1Right n₂)ᵀ

/-- Adjoint operator `(D_1^2)^T` on `Tensor3 n₁ n₂ n₃ ℝ` (`\eqref{mat1}`). -/
def tensorD1_2_adj [NeZero n₁] (Y : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ (diffMat1Left n₁)ᵀ * Y k

/-- Second-order horizontal tensor derivative `D_2^1(A)` (`\eqref{eq 3.13}`). -/
noncomputable def tensorD2_1 [NeZero n₂] (A : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ A k * diffMat2 n₂

/-- Second-order vertical tensor derivative `D_2^2(A)` (`\eqref{eq 3.13}`). -/
noncomputable def tensorD2_2 [NeZero n₁] (A : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ diffMat2 n₁ * A k

/-- Adjoint operator `(D_2^1)^T` (`\eqref{eq A2}`). -/
noncomputable def tensorD2_1_adj [NeZero n₂] (Y : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ Y k * (diffMat2 n₂)ᵀ

/-- Adjoint operator `(D_2^2)^T` (`\eqref{eq A2}`). -/
noncomputable def tensorD2_2_adj [NeZero n₁] (Y : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ (diffMat2 n₁)ᵀ * Y k

/-- Inner-product adjoint relation for right matrix multiplication on slices. -/
private lemma tensorInner_mul_right_adj (A Y : Tensor3 n₁ n₂ n₃ ℝ)
    (C : Matrix (Fin n₂) (Fin n₂) ℝ) :
    tensorInner (fun k ↦ A k * C) Y = tensorInner A (fun k ↦ Y k * Cᵀ) := by
  simp only [tensorInner_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Inner-product adjoint relation for left matrix multiplication on slices. -/
private lemma tensorInner_mul_left_adj (A Y : Tensor3 n₁ n₂ n₃ ℝ)
    (C : Matrix (Fin n₁) (Fin n₁) ℝ) :
    tensorInner (fun k ↦ C * A k) Y = tensorInner A (fun k ↦ Cᵀ * Y k) := by
  simp only [tensorInner_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  conv_rhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  conv_lhs => enter [2, x]; rw [Finset.sum_comm]
  exact Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₁)) = Finset.univ) fun x _ ↦
    Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₁)) = Finset.univ) fun y _ ↦
      Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n₂)) = Finset.univ) fun j _ ↦ by ring

/-- Adjoint identity `⟨D_1^1 A, Y⟩ = ⟨A, (D_1^1)^T Y⟩`. -/
theorem tensorInner_tensorD1_1 [NeZero n₂] (A Y : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (tensorD1_1 A) Y = tensorInner A (tensorD1_1_adj Y) :=
  tensorInner_mul_right_adj A Y (diffMat1Right n₂)

/-- Adjoint identity `⟨D_1^2 A, Y⟩ = ⟨A, (D_1^2)^T Y⟩`. -/
theorem tensorInner_tensorD1_2 [NeZero n₁] (A Y : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (tensorD1_2 A) Y = tensorInner A (tensorD1_2_adj Y) :=
  tensorInner_mul_left_adj A Y (diffMat1Left n₁)

/-- Adjoint identity `⟨D_2^1 A, Y⟩ = ⟨A, (D_2^1)^T Y⟩`. -/
theorem tensorInner_tensorD2_1 [NeZero n₂] (A Y : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (tensorD2_1 A) Y = tensorInner A (tensorD2_1_adj Y) :=
  tensorInner_mul_right_adj A Y (diffMat2 n₂)

/-- Adjoint identity `⟨D_2^2 A, Y⟩ = ⟨A, (D_2^2)^T Y⟩`. -/
theorem tensorInner_tensorD2_2 [NeZero n₁] (A Y : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorInner (tensorD2_2 A) Y = tensorInner A (tensorD2_2_adj Y) :=
  tensorInner_mul_left_adj A Y (diffMat2 n₁)

/-- Linearity of `tensorD1_1`. -/
theorem tensorD1_1_add [NeZero n₂] (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorD1_1 (A + B) = tensorD1_1 A + tensorD1_1 B := by
  ext k i j; simp [tensorD1_1, Matrix.add_mul]

/-- Linearity of `tensorD1_2`. -/
theorem tensorD1_2_add [NeZero n₁] (A B : Tensor3 n₁ n₂ n₃ ℝ) :
    tensorD1_2 (A + B) = tensorD1_2 A + tensorD1_2 B := by
  ext k i j; simp [tensorD1_2, Matrix.mul_add]

/-- First-order isotropic total variation `TV_1(A)` (`\eqref{eq 3.3}`):
`∑_{n,i,j} √((D_1^1 A^{(n)})_{i,j}² + (D_1^2 A^{(n)})_{i,j}²)`. -/
noncomputable def tv1 [NeZero n₁] [NeZero n₂] (A : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
    Real.sqrt ((tensorD1_1 A k i j) ^ 2 + (tensorD1_2 A k i j) ^ 2)

/-- Second-order isotropic total variation `TV_2(A)` (`\eqref{eq 3.13}`):
`∑_{n,i,j} √((D_2^1 A^{(n)})_{i,j}² + (D_2^2 A^{(n)})_{i,j}²)`. -/
noncomputable def tv2 [NeZero n₁] [NeZero n₂] (A : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
    Real.sqrt ((tensorD2_1 A k i j) ^ 2 + (tensorD2_2 A k i j) ^ 2)

/-- Nonnegativity of `tv1`. -/
theorem tv1_nonneg [NeZero n₁] [NeZero n₂] (A : Tensor3 n₁ n₂ n₃ ℝ) : 0 ≤ tv1 A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Nonnegativity of `tv2`. -/
theorem tv2_nonneg [NeZero n₁] [NeZero n₂] (A : Tensor3 n₁ n₂ n₃ ℝ) : 0 ≤ tv2 A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _

/-- Split TV objective `G(W₁, W₂) = λ ∑_{n,i,j} ‖(W₁^{(n)}_{i,j}, W₂^{(n)}_{i,j})‖₂`
(`\eqref{eq 3.4}`, `\eqref{eq 3.5}`, `\eqref{eq 3.15}`). -/
noncomputable def tvSplitObj (lam : ℝ) (W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  lam * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
    Real.sqrt ((W₁ k i j) ^ 2 + (W₂ k i j) ^ 2)

/-- Consistency `tvSplitObj lam (tensorD1_1 A) (tensorD1_2 A) = lam * tv1 A`. -/
theorem tvSplitObj_tensorD1 [NeZero n₁] [NeZero n₂] (lam : ℝ) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tvSplitObj lam (tensorD1_1 A) (tensorD1_2 A) = lam * tv1 A := rfl

/-- Consistency `tvSplitObj lam (tensorD2_1 A) (tensorD2_2 A) = lam * tv2 A`. -/
theorem tvSplitObj_tensorD2 [NeZero n₁] [NeZero n₂] (lam : ℝ) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    tvSplitObj lam (tensorD2_1 A) (tensorD2_2 A) = lam * tv2 A := rfl

end PeriodicTotalVariation

/-! ### 2. 2D Isotropic Shrinkage and Exact `W`-Subproblem Solution -/

section Shrinkage2D

/-- Two-dimensional isotropic vector shrinkage operator (`\eqref{eq 3.12}`, `\eqref{eq 3.22}`):
`shrink2D τ s = max(‖s‖₂ - τ, 0) * (s / ‖s‖₂)` with `0 * (0 / 0) = 0`. -/
noncomputable def shrink2D (τ : ℝ) (s : ℝ × ℝ) : ℝ × ℝ :=
  let nrm : ℝ := Real.sqrt (s.1 ^ 2 + s.2 ^ 2)
  if nrm = 0 then (0, 0) else ((max (nrm - τ) 0 / nrm) * s.1, (max (nrm - τ) 0 / nrm) * s.2)

/-- Elementary 2D Cauchy–Schwarz inequality: `y₁ s₁ + y₂ s₂ ≤ √(y₁² + y₂²) * √(s₁² + s₂²)`,
with equality iff `y` and `s` are positively aligned (`y₁ s₂ = y₂ s₁ ∧ 0 ≤ y₁ s₁ + y₂ s₂`). -/
private lemma two_dim_cauchy_schwarz (y s : ℝ × ℝ) :
    y.1 * s.1 + y.2 * s.2 ≤ Real.sqrt (y.1 ^ 2 + y.2 ^ 2) * Real.sqrt (s.1 ^ 2 + s.2 ^ 2) := by
  have hy : 0 ≤ y.1 ^ 2 + y.2 ^ 2 := by positivity
  have hs : 0 ≤ s.1 ^ 2 + s.2 ^ 2 := by positivity
  have hsq : (y.1 * s.1 + y.2 * s.2) ^ 2 ≤
      (Real.sqrt (y.1 ^ 2 + y.2 ^ 2) * Real.sqrt (s.1 ^ 2 + s.2 ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hy, Real.sq_sqrt hs]
    nlinarith [sq_nonneg (y.1 * s.2 - y.2 * s.1)]
  by_cases hdot : y.1 * s.1 + y.2 * s.2 ≤ 0
  · exact hdot.trans (by positivity)
  · push Not at hdot
    exact (sq_le_sq₀ hdot.le (by positivity)).mp hsq

/-- **2D proximal optimality (`\eqref{eq 3.12}`, `\eqref{eq 3.22}`)**:
For any `τ ≥ 0` and `s : ℝ × ℝ`, `y* = shrink2D τ s` is the unique global minimizer of
`y ↦ τ * √(y.1² + y.2²) + (1 / 2) * ((y.1 - s.1)² + (y.2 - s.2)²)`. -/
theorem shrink2D_proximal_unique_min {τ : ℝ} (hτ : 0 ≤ τ) (s y : ℝ × ℝ) :
    let yStar := shrink2D τ s
    τ * Real.sqrt (yStar.1 ^ 2 + yStar.2 ^ 2) +
        (1 / 2 : ℝ) * ((yStar.1 - s.1) ^ 2 + (yStar.2 - s.2) ^ 2) ≤
      τ * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) +
        (1 / 2 : ℝ) * ((y.1 - s.1) ^ 2 + (y.2 - s.2) ^ 2) ∧
    (τ * Real.sqrt (yStar.1 ^ 2 + yStar.2 ^ 2) +
        (1 / 2 : ℝ) * ((yStar.1 - s.1) ^ 2 + (yStar.2 - s.2) ^ 2) =
      τ * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) +
        (1 / 2 : ℝ) * ((y.1 - s.1) ^ 2 + (y.2 - s.2) ^ 2) → y = yStar) := by
  intro yStar
  set nrm : ℝ := Real.sqrt (s.1 ^ 2 + s.2 ^ 2)
  have hnrm_nonneg : 0 ≤ nrm := Real.sqrt_nonneg _
  have hnrm_sq : nrm ^ 2 = s.1 ^ 2 + s.2 ^ 2 := Real.sq_sqrt (by positivity)
  set ny : ℝ := Real.sqrt (y.1 ^ 2 + y.2 ^ 2)
  have hny_nonneg : 0 ≤ ny := Real.sqrt_nonneg _
  have hny_sq : ny ^ 2 = y.1 ^ 2 + y.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hcs : y.1 * s.1 + y.2 * s.2 ≤ ny * nrm := two_dim_cauchy_schwarz y s
  by_cases hnrm0 : nrm = 0
  · have hyStar0 : yStar = (0, 0) := by simp [yStar, shrink2D, nrm, hnrm0]
    have hs1 : s.1 = 0 := by nlinarith [sq_nonneg s.1, sq_nonneg s.2]
    have hs2 : s.2 = 0 := by nlinarith [sq_nonneg s.1, sq_nonneg s.2]
    rw [hyStar0, hs1, hs2]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero, mul_zero, sub_zero]
    refine ⟨by positivity, fun heq ↦ ?_⟩
    have hquad : y.1 ^ 2 + y.2 ^ 2 ≤ 0 := by
      have h1 : 0 ≤ τ * Real.sqrt (y.1 ^ 2 + y.2 ^ 2) := mul_nonneg hτ (Real.sqrt_nonneg _)
      linarith
    have hy1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    have hy2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
    exact Prod.ext hy1 hy2
  · have hnrm_pos : 0 < nrm := lt_of_le_of_ne hnrm_nonneg (Ne.symm hnrm0)
    by_cases hle : nrm ≤ τ
    · have hyStar0 : yStar = (0, 0) := by
        simp [yStar, shrink2D, nrm, hnrm0, max_eq_right (sub_nonpos.mpr hle)]
      rw [hyStar0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.sqrt_zero, mul_zero, zero_sub, even_two, Even.neg_pow, zero_add]
      have hdiff : (1 / 2 : ℝ) * (s.1 ^ 2 + s.2 ^ 2) + (τ - nrm) * ny + (1 / 2 : ℝ) * ny ^ 2 ≤
          τ * ny + (1 / 2 : ℝ) * ((y.1 - s.1) ^ 2 + (y.2 - s.2) ^ 2) := by
        nlinarith
      refine ⟨by nlinarith [mul_nonneg (sub_nonneg.mpr hle) hny_nonneg, sq_nonneg ny], fun heq ↦ ?_⟩
      have hny0 : ny = 0 := by nlinarith [mul_nonneg (sub_nonneg.mpr hle) hny_nonneg, sq_nonneg ny]
      have hysq0 : y.1 ^ 2 + y.2 ^ 2 = 0 := by rw [← hny_sq, hny0]; ring
      have hy1 : y.1 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
      have hy2 : y.2 = 0 := by nlinarith [sq_nonneg y.1, sq_nonneg y.2]
      exact Prod.ext hy1 hy2
    · push Not at hle
      set c : ℝ := (nrm - τ) / nrm
      have hc_pos : 0 < c := div_pos (sub_pos.mpr hle) hnrm_pos
      have hyStar_eq : yStar = (c * s.1, c * s.2) := by
        simp [yStar, shrink2D, nrm, hnrm0, max_eq_left (sub_nonneg.mpr hle.le), c]
      have hnyStar : Real.sqrt (yStar.1 ^ 2 + yStar.2 ^ 2) = nrm - τ := by
        rw [hyStar_eq]
        have hsum : (c * s.1) ^ 2 + (c * s.2) ^ 2 = (nrm - τ) ^ 2 := by
          calc (c * s.1) ^ 2 + (c * s.2) ^ 2 = c ^ 2 * (s.1 ^ 2 + s.2 ^ 2) := by ring
            _ = ((nrm - τ) / nrm) ^ 2 * nrm ^ 2 := by rw [hnrm_sq]
            _ = (nrm - τ) ^ 2 := by field_simp [hnrm0]
        rw [hsum, Real.sqrt_sq (sub_nonneg.mpr hle.le)]
      have hquadStar : (yStar.1 - s.1) ^ 2 + (yStar.2 - s.2) ^ 2 = τ ^ 2 := by
        rw [hyStar_eq]
        have hc1 : c - 1 = -τ / nrm := by
          dsimp only [c]; field_simp [hnrm0]; ring
        calc (c * s.1 - s.1) ^ 2 + (c * s.2 - s.2) ^ 2
            = (c - 1) ^ 2 * (s.1 ^ 2 + s.2 ^ 2) := by ring
          _ = (-τ / nrm) ^ 2 * nrm ^ 2 := by rw [hc1, hnrm_sq]
          _ = τ ^ 2 := by field_simp [hnrm0]
      have hvalStar : τ * Real.sqrt (yStar.1 ^ 2 + yStar.2 ^ 2) +
          (1 / 2 : ℝ) * ((yStar.1 - s.1) ^ 2 + (yStar.2 - s.2) ^ 2) =
          τ * nrm - (1 / 2 : ℝ) * τ ^ 2 := by
        rw [hnyStar, hquadStar]; ring
      have hdecomp' : τ * ny + (1 / 2 : ℝ) * ((y.1 - s.1) ^ 2 + (y.2 - s.2) ^ 2) -
          (τ * nrm - (1 / 2 : ℝ) * τ ^ 2) =
          (1 / 2 : ℝ) * (ny - (nrm - τ)) ^ 2 + (nrm * ny - (y.1 * s.1 + y.2 * s.2)) := by
        have h1 : (y.1 - s.1) ^ 2 + (y.2 - s.2) ^ 2 =
            ny ^ 2 - 2 * (y.1 * s.1 + y.2 * s.2) + nrm ^ 2 := by
          rw [hny_sq, hnrm_sq]; ring
        rw [h1]; ring
      have hsq_nonneg : 0 ≤ (1 / 2 : ℝ) * (ny - (nrm - τ)) ^ 2 := by positivity
      have hcs_nonneg : 0 ≤ nrm * ny - (y.1 * s.1 + y.2 * s.2) := by
        have hcomm : ny * nrm = nrm * ny := mul_comm ny nrm
        linarith
      rw [hvalStar]
      refine ⟨by linarith, fun heq ↦ ?_⟩
      have hsq_zero : (1 / 2 : ℝ) * (ny - (nrm - τ)) ^ 2 = 0 := by linarith
      have hcs_zero : nrm * ny - (y.1 * s.1 + y.2 * s.2) = 0 := by linarith
      have hny_eq : ny = nrm - τ :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have hdot_eq : y.1 * s.1 + y.2 * s.2 = nrm * (nrm - τ) := by
        rw [← hny_eq]; linarith
      have hcross_sq : (y.1 * s.2 - y.2 * s.1) ^ 2 = 0 := by
        have hid : (y.1 * s.1 + y.2 * s.2) ^ 2 + (y.1 * s.2 - y.2 * s.1) ^ 2 =
            ny ^ 2 * nrm ^ 2 := by
          rw [hny_sq, hnrm_sq]; ring
        rw [hdot_eq, hny_eq] at hid
        calc (y.1 * s.2 - y.2 * s.1) ^ 2
            = ((nrm * (nrm - τ)) ^ 2 + (y.1 * s.2 - y.2 * s.1) ^ 2) - (nrm * (nrm - τ)) ^ 2 := by
              ring
          _ = (nrm - τ) ^ 2 * nrm ^ 2 - (nrm * (nrm - τ)) ^ 2 := by rw [hid]
          _ = 0 := by ring
      have hcross : y.1 * s.2 = y.2 * s.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hcross_sq)
      rw [hyStar_eq]
      ext
      · have h1 : nrm ^ 2 * y.1 = nrm ^ 2 * (c * s.1) := by
          have hc_mul : nrm * c = nrm - τ := mul_div_cancel₀ _ hnrm0
          calc nrm ^ 2 * y.1 = (s.1 ^ 2 + s.2 ^ 2) * y.1 := by rw [hnrm_sq]
            _ = s.1 * (y.1 * s.1 + y.2 * s.2) + s.2 * (y.1 * s.2 - y.2 * s.1) := by ring
            _ = s.1 * (nrm * (nrm - τ)) + s.2 * 0 := by rw [hdot_eq, hcross, sub_self]
            _ = nrm * (nrm * c) * s.1 := by rw [hc_mul]; ring
            _ = nrm ^ 2 * (c * s.1) := by ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hnrm0) h1
      · have h2 : nrm ^ 2 * y.2 = nrm ^ 2 * (c * s.2) := by
          have hc_mul : nrm * c = nrm - τ := mul_div_cancel₀ _ hnrm0
          calc nrm ^ 2 * y.2 = (s.1 ^ 2 + s.2 ^ 2) * y.2 := by rw [hnrm_sq]
            _ = s.2 * (y.1 * s.1 + y.2 * s.2) - s.1 * (y.1 * s.2 - y.2 * s.1) := by ring
            _ = s.2 * (nrm * (nrm - τ)) - s.1 * 0 := by rw [hdot_eq, hcross, sub_self]
            _ = nrm * (nrm * c) * s.2 := by rw [hc_mul]; ring
            _ = nrm ^ 2 * (c * s.2) := by ring
        exact mul_left_cancel₀ (pow_ne_zero 2 hnrm0) h2

/-- Exact `W`-subproblem update (`\eqref{eq 3.12}`, `\eqref{eq 3.22}`):
applies `shrink2D (lam / β₂)` to `(S₁ k i j, S₂ k i j)` at every entry `(i, j, k)`. -/
noncomputable def wShrinkUpdate {n₁ n₂ n₃ : ℕ} (lam β₂ : ℝ)
    (S₁ S₂ : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ × Tensor3 n₁ n₂ n₃ ℝ :=
  (fun k ↦ Matrix.of fun i j ↦ (shrink2D (lam / β₂) (S₁ k i j, S₂ k i j)).1,
   fun k ↦ Matrix.of fun i j ↦ (shrink2D (lam / β₂) (S₁ k i j, S₂ k i j)).2)

/-- **Global optimality of `wShrinkUpdate` (`\eqref{eq 3.12}`, `\eqref{eq 3.22}`)**:
For `lam ≥ 0` and `β₂ > 0`, `(W₁*, W₂*) = wShrinkUpdate lam β₂ S₁ S₂` is the unique global
minimizer of `tvSplitObj lam W₁ W₂ + (β₂ / 2) * (‖W₁ - S₁‖_F² + ‖W₂ - S₂‖_F²)`. -/
theorem wShrinkUpdate_unique_min {n₁ n₂ n₃ : ℕ} {lam β₂ : ℝ} (hlam : 0 ≤ lam) (hβ₂ : 0 < β₂)
    (S₁ S₂ W₁ W₂ : Tensor3 n₁ n₂ n₃ ℝ) :
    let WStar := wShrinkUpdate lam β₂ S₁ S₂
    tvSplitObj lam WStar.1 WStar.2 +
        (β₂ / 2) * (tensorFrobNorm (WStar.1 - S₁) ^ 2 + tensorFrobNorm (WStar.2 - S₂) ^ 2) ≤
      tvSplitObj lam W₁ W₂ +
        (β₂ / 2) * (tensorFrobNorm (W₁ - S₁) ^ 2 + tensorFrobNorm (W₂ - S₂) ^ 2) ∧
    (tvSplitObj lam WStar.1 WStar.2 +
        (β₂ / 2) * (tensorFrobNorm (WStar.1 - S₁) ^ 2 + tensorFrobNorm (WStar.2 - S₂) ^ 2) =
      tvSplitObj lam W₁ W₂ +
        (β₂ / 2) * (tensorFrobNorm (W₁ - S₁) ^ 2 + tensorFrobNorm (W₂ - S₂) ^ 2) →
      W₁ = WStar.1 ∧ W₂ = WStar.2) := by
  intro WStar
  have hτ : 0 ≤ lam / β₂ := div_nonneg hlam hβ₂.le
  have hrewrite (X₁ X₂ : Tensor3 n₁ n₂ n₃ ℝ) :
      tvSplitObj lam X₁ X₂ +
        (β₂ / 2) * (tensorFrobNorm (X₁ - S₁) ^ 2 + tensorFrobNorm (X₂ - S₂) ^ 2) =
      β₂ * ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        ((lam / β₂) * Real.sqrt ((X₁ k i j) ^ 2 + (X₂ k i j) ^ 2) +
          (1 / 2 : ℝ) * ((X₁ k i j - S₁ k i j) ^ 2 + (X₂ k i j - S₂ k i j) ^ 2)) := by
    simp only [tvSplitObj, tensorFrobNorm_sq, Pi.sub_apply, Matrix.sub_apply, Real.norm_eq_abs,
      sq_abs, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by
        have hmul : β₂ * (lam / β₂) = lam := mul_div_cancel₀ _ hβ₂.ne'
        calc lam * Real.sqrt (X₁ k i j ^ 2 + X₂ k i j ^ 2) +
              β₂ / 2 * ((X₁ k i j - S₁ k i j) ^ 2 + (X₂ k i j - S₂ k i j) ^ 2)
            = (β₂ * (lam / β₂)) * Real.sqrt (X₁ k i j ^ 2 + X₂ k i j ^ 2) +
                β₂ * ((1 / 2 : ℝ) * ((X₁ k i j - S₁ k i j) ^ 2 + (X₂ k i j - S₂ k i j) ^ 2)) := by
              rw [hmul]; ring
          _ = β₂ * ((lam / β₂) * Real.sqrt (X₁ k i j ^ 2 + X₂ k i j ^ 2) +
                (1 / 2 : ℝ) * ((X₁ k i j - S₁ k i j) ^ 2 + (X₂ k i j - S₂ k i j) ^ 2)) := by ring
  rw [hrewrite WStar.1 WStar.2, hrewrite W₁ W₂]
  have hterm_le (k : Fin n₃) (i : Fin n₁) (j : Fin n₂) :=
    (shrink2D_proximal_unique_min hτ (S₁ k i j, S₂ k i j) (W₁ k i j, W₂ k i j)).1
  have hsum_le :
      ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        ((lam / β₂) * Real.sqrt ((WStar.1 k i j) ^ 2 + (WStar.2 k i j) ^ 2) +
          (1 / 2 : ℝ) * ((WStar.1 k i j - S₁ k i j) ^ 2 + (WStar.2 k i j - S₂ k i j) ^ 2)) ≤
      ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        ((lam / β₂) * Real.sqrt ((W₁ k i j) ^ 2 + (W₂ k i j) ^ 2) +
          (1 / 2 : ℝ) * ((W₁ k i j - S₁ k i j) ^ 2 + (W₂ k i j - S₂ k i j) ^ 2)) :=
    Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      hterm_le k i j
  refine ⟨mul_le_mul_of_nonneg_left hsum_le hβ₂.le, fun heq ↦ ?_⟩
  have hsum_eq := mul_left_cancel₀ hβ₂.ne' heq
  have hdiff_zero :
      ∑ k : Fin n₃, ∑ i : Fin n₁, ∑ j : Fin n₂,
        (((lam / β₂) * Real.sqrt ((W₁ k i j) ^ 2 + (W₂ k i j) ^ 2) +
            (1 / 2 : ℝ) * ((W₁ k i j - S₁ k i j) ^ 2 + (W₂ k i j - S₂ k i j) ^ 2)) -
          ((lam / β₂) * Real.sqrt ((WStar.1 k i j) ^ 2 + (WStar.2 k i j) ^ 2) +
            (1 / 2 : ℝ) *
              ((WStar.1 k i j - S₁ k i j) ^ 2 + (WStar.2 k i j - S₂ k i j) ^ 2))) = 0 := by
    simp only [Finset.sum_sub_distrib, hsum_eq, sub_self]
  have hall_eq : ∀ (k : Fin n₃) (i : Fin n₁) (j : Fin n₂),
      (W₁ k i j, W₂ k i j) = (WStar.1 k i j, WStar.2 k i j) := by
    intro k i j
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k' _ ↦
      Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
        sub_nonneg.mpr (hterm_le k' i' j')).mp hdiff_zero k (Finset.mem_univ k)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ ↦
      Finset.sum_nonneg fun j' _ ↦ sub_nonneg.mpr (hterm_le k i' j')).mp hk i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      sub_nonneg.mpr (hterm_le k i j')).mp hi j (Finset.mem_univ j)
    exact (shrink2D_proximal_unique_min hτ (S₁ k i j, S₂ k i j) (W₁ k i j, W₂ k i j)).2
      (sub_eq_zero.mp hj).symm
  refine ⟨?_, ?_⟩
  · ext k i j; exact congrArg Prod.fst (hall_eq k i j)
  · ext k i j; exact congrArg Prod.snd (hall_eq k i j)

end Shrinkage2D

/-! ### 3. Exact 2D-DFT Closed-Form Solvers for the `A`-Subproblems -/

section ASubproblemSolver

variable {n₁ n₂ n₃ : ℕ}

/-- Normal-equation operator `L_{β₁,β₂}(A) = β₁ A + β₂ (D_1^1)^T D_1^1 A + β₂ (D_1^2)^T D_1^2 A`
(`\eqref{mat1}`). -/
def normalOp1 [NeZero n₁] [NeZero n₂] (β₁ β₂ : ℝ) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    Tensor3 n₁ n₂ n₃ ℝ :=
  β₁ • A + β₂ • tensorD1_1_adj (tensorD1_1 A) + β₂ • tensorD1_2_adj (tensorD1_2 A)

/-- Normal-equation operator
`L^{(2)}_{β₁,β₂}(A) = β₁ A + β₂ (D_2^1)^T D_2^1 A + β₂ (D_2^2)^T D_2^2 A` (`\eqref{eq A2}`). -/
noncomputable def normalOp2 [NeZero n₁] [NeZero n₂] (β₁ β₂ : ℝ) (A : Tensor3 n₁ n₂ n₃ ℝ) :
    Tensor3 n₁ n₂ n₃ ℝ :=
  β₁ • A + β₂ • tensorD2_1_adj (tensorD2_1 A) + β₂ • tensorD2_2_adj (tensorD2_2 A)

/-- Right-hand side `R` of `\eqref{mat1}` for TNN-TV$_1$. -/
def normalRhs1 [NeZero n₁] [NeZero n₂] (β₁ β₂ : ℝ)
    (Z Q W₁ W₂ B₁ B₂ : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  β₁ • Z - Q + β₂ • tensorD1_1_adj W₁ - tensorD1_1_adj B₁ +
    β₂ • tensorD1_2_adj W₂ - tensorD1_2_adj B₂

/-- Right-hand side `R` of `\eqref{eq A2}` for TNN-TV$_2$. -/
noncomputable def normalRhs2 [NeZero n₁] [NeZero n₂] (β₁ β₂ : ℝ)
    (Z Q W₁ W₂ B₁ B₂ : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  β₁ • Z - Q + β₂ • tensorD2_1_adj W₁ - tensorD2_1_adj B₁ +
    β₂ • tensorD2_2_adj W₂ - tensorD2_2_adj B₂

/-- Quadratic objective for the `A`-subproblem (`\label{sec 3}`). -/
noncomputable def aSubproblemQuadObj (β₁ β₂ : ℝ)
    (D₁ D₂ : Tensor3 n₁ n₂ n₃ ℝ → Tensor3 n₁ n₂ n₃ ℝ)
    (Z Q W₁ W₂ B₁ B₂ A : Tensor3 n₁ n₂ n₃ ℝ) : ℝ :=
  (β₁ / 2) * tensorFrobNorm (A - Z + β₁⁻¹ • Q) ^ 2 +
    (β₂ / 2) * tensorFrobNorm (D₁ A - W₁ + β₂⁻¹ • B₁) ^ 2 +
    (β₂ / 2) * tensorFrobNorm (D₂ A - W₂ + β₂⁻¹ • B₂) ^ 2

/-- Right slice multiplication `A ↦ (k ↦ A k * C)` as an `ℝ`-linear map. -/
private def sliceMulRightLM (C : Matrix (Fin n₂) (Fin n₂) ℝ) :
    Tensor3 n₁ n₂ n₃ ℝ →ₗ[ℝ] Tensor3 n₁ n₂ n₃ ℝ where
  toFun A k := A k * C
  map_add' A B := by ext k i j; simp [Matrix.add_mul]
  map_smul' c A := by ext k i j; simp [Matrix.smul_mul]

/-- Left slice multiplication `A ↦ (k ↦ C * A k)` as an `ℝ`-linear map. -/
private def sliceMulLeftLM (C : Matrix (Fin n₁) (Fin n₁) ℝ) :
    Tensor3 n₁ n₂ n₃ ℝ →ₗ[ℝ] Tensor3 n₁ n₂ n₃ ℝ where
  toFun A k := C * A k
  map_add' A B := by ext k i j; simp [Matrix.mul_add]
  map_smul' c A := by ext k i j; simp [Matrix.mul_smul]

/-- Abstract normal-equation optimality characterization for any pair of linear operators
`(D₁, D₂)` with adjoints `(D₁_adj, D₂_adj)` on `Tensor3 n₁ n₂ n₃ ℝ`. -/
private lemma aSubproblem_min_iff_normal_of_adj
    (D₁ D₂ D₁_adj D₂_adj : Tensor3 n₁ n₂ n₃ ℝ →ₗ[ℝ] Tensor3 n₁ n₂ n₃ ℝ)
    (hadj₁ : ∀ X Y, tensorInner (D₁ X) Y = tensorInner X (D₁_adj Y))
    (hadj₂ : ∀ X Y, tensorInner (D₂ X) Y = tensorInner X (D₂_adj Y))
    {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (Z Q W₁ W₂ B₁ B₂ AStar : Tensor3 n₁ n₂ n₃ ℝ) :
    β₁ • AStar + β₂ • D₁_adj (D₁ AStar) + β₂ • D₂_adj (D₂ AStar) =
      β₁ • Z - Q + β₂ • D₁_adj W₁ - D₁_adj B₁ + β₂ • D₂_adj W₂ - D₂_adj B₂ ↔
      ∀ A : Tensor3 n₁ n₂ n₃ ℝ,
        aSubproblemQuadObj β₁ β₂ D₁ D₂ Z Q W₁ W₂ B₁ B₂ AStar ≤
          aSubproblemQuadObj β₁ β₂ D₁ D₂ Z Q W₁ W₂ B₁ B₂ A := by
  let LStar := β₁ • AStar + β₂ • D₁_adj (D₁ AStar) + β₂ • D₂_adj (D₂ AStar)
  let Rhs := β₁ • Z - Q + β₂ • D₁_adj W₁ - D₁_adj B₁ + β₂ • D₂_adj W₂ - D₂_adj B₂
  have hdiff (A : Tensor3 n₁ n₂ n₃ ℝ) :
      aSubproblemQuadObj β₁ β₂ D₁ D₂ Z Q W₁ W₂ B₁ B₂ A -
        aSubproblemQuadObj β₁ β₂ D₁ D₂ Z Q W₁ W₂ B₁ B₂ AStar =
      tensorInner (LStar - Rhs) (A - AStar) +
        ((β₁ / 2) * tensorFrobNorm (A - AStar) ^ 2 +
          (β₂ / 2) * tensorFrobNorm (D₁ (A - AStar)) ^ 2 +
          (β₂ / 2) * tensorFrobNorm (D₂ (A - AStar)) ^ 2) := by
    have h1 : A - Z + β₁⁻¹ • Q = (AStar - Z + β₁⁻¹ • Q) + (A - AStar) := by abel
    have h2 : D₁ A - W₁ + β₂⁻¹ • B₁ = (D₁ AStar - W₁ + β₂⁻¹ • B₁) + D₁ (A - AStar) := by
      rw [map_sub]; abel
    have h3 : D₂ A - W₂ + β₂⁻¹ • B₂ = (D₂ AStar - W₂ + β₂⁻¹ • B₂) + D₂ (A - AStar) := by
      rw [map_sub]; abel
    have hsq (U V : Tensor3 n₁ n₂ n₃ ℝ) :
        tensorFrobNorm (U + V) ^ 2 - tensorFrobNorm U ^ 2 =
          2 * tensorInner U V + tensorFrobNorm V ^ 2 := by
      have hp := tensorFrobNorm_sub_sq U (-V)
      rw [sub_neg_eq_add, show tensorFrobNorm (-V) ^ 2 = tensorFrobNorm V ^ 2 by
        simp [tensorFrobNorm_sq], show tensorInner U (-V) = -tensorInner U V by
        simpa using tensorInner_smul_right (-1 : ℝ) U V] at hp
      linarith
    rw [aSubproblemQuadObj, aSubproblemQuadObj, h1, h2, h3]
    have hs1 := hsq (AStar - Z + β₁⁻¹ • Q) (A - AStar)
    have hs2 := hsq (D₁ AStar - W₁ + β₂⁻¹ • B₁) (D₁ (A - AStar))
    have hs3 := hsq (D₂ AStar - W₂ + β₂⁻¹ • B₂) (D₂ (A - AStar))
    have hadj_term (D D_adj : Tensor3 n₁ n₂ n₃ ℝ →ₗ[ℝ] Tensor3 n₁ n₂ n₃ ℝ)
        (hadj : ∀ X Y, tensorInner (D X) Y = tensorInner X (D_adj Y))
        (W B : Tensor3 n₁ n₂ n₃ ℝ) :
        β₂ * tensorInner (D AStar - W + β₂⁻¹ • B) (D (A - AStar)) =
          tensorInner (β₂ • D_adj (D AStar) - β₂ • D_adj W + D_adj B) (A - AStar) := by
      rw [tensorInner_comm, hadj, tensorInner_comm, ← tensorInner_smul_left]
      congr 1
      rw [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul,
        mul_inv_cancel₀ hβ₂.ne', one_smul]
    have hadj1 := hadj_term D₁ D₁_adj hadj₁ W₁ B₁
    have hadj2 := hadj_term D₂ D₂_adj hadj₂ W₂ B₂
    have hadj0 : β₁ * tensorInner (AStar - Z + β₁⁻¹ • Q) (A - AStar) =
        tensorInner (β₁ • AStar - β₁ • Z + Q) (A - AStar) := by
      rw [← tensorInner_smul_left]
      congr 1
      rw [smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hβ₁.ne', one_smul]
    have hsum_inner :
        tensorInner (LStar - Rhs) (A - AStar) =
        tensorInner (β₁ • AStar - β₁ • Z + Q) (A - AStar) +
          tensorInner (β₂ • D₁_adj (D₁ AStar) - β₂ • D₁_adj W₁ + D₁_adj B₁) (A - AStar) +
          tensorInner (β₂ • D₂_adj (D₂ AStar) - β₂ • D₂_adj W₂ + D₂_adj B₂) (A - AStar) := by
      rw [← tensorInner_add_left, ← tensorInner_add_left]
      congr 1; dsimp only [LStar, Rhs]; abel
    linear_combination (β₁ / 2) * hs1 + (β₂ / 2) * hs2 + (β₂ / 2) * hs3 +
      hadj0 + hadj1 + hadj2 - hsum_inner
  refine ⟨fun heq A ↦ ?_, fun hmin ↦ ?_⟩
  · have h0 : LStar - Rhs = 0 := sub_eq_zero.mpr heq
    have hd := hdiff A
    rw [h0, show tensorInner (0 : Tensor3 n₁ n₂ n₃ ℝ) (A - AStar) = 0 from
      Matrix.tFrobInner_zero_left _] at hd
    have hpos : 0 ≤ (β₁ / 2) * tensorFrobNorm (A - AStar) ^ 2 +
        (β₂ / 2) * tensorFrobNorm (D₁ (A - AStar)) ^ 2 +
        (β₂ / 2) * tensorFrobNorm (D₂ (A - AStar)) ^ 2 := by positivity
    linarith
  · set R := LStar - Rhs
    by_contra hne
    have hfn : tensorFrobNorm R ≠ 0 :=
      fun h ↦ hne (sub_eq_zero.mp ((tensorFrobNorm_eq_zero_iff R).mp h))
    have hR_pos : 0 < tensorInner R R := by
      rw [← tensorFrobNorm_sq_eq_tensorInner]; exact sq_pos_of_ne_zero hfn
    let C : ℝ := (β₁ / 2) * tensorFrobNorm R ^ 2 +
      (β₂ / 2) * tensorFrobNorm (D₁ R) ^ 2 +
      (β₂ / 2) * tensorFrobNorm (D₂ R) ^ 2
    have hC_pos : 0 < C := by
      have h1 : 0 < (β₁ / 2) * tensorFrobNorm R ^ 2 := by positivity
      have h2 : 0 ≤ (β₂ / 2) * tensorFrobNorm (D₁ R) ^ 2 := by positivity
      have h3 : 0 ≤ (β₂ / 2) * tensorFrobNorm (D₂ R) ^ 2 := by positivity
      exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg h1 h2) h3
    set t : ℝ := tensorInner R R / (2 * C)
    have ht_pos : 0 < t := div_pos hR_pos (by linarith)
    have hd := hdiff (AStar - t • R)
    rw [show AStar - t • R - AStar = (-t) • R by ext k i j; simp, tensorInner_smul_right] at hd
    have hscale (U : Tensor3 n₁ n₂ n₃ ℝ) :
        tensorFrobNorm ((-t) • U) ^ 2 = t ^ 2 * tensorFrobNorm U ^ 2 := by
      simp only [tensorFrobNorm_sq, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul,
        Real.norm_eq_abs, sq_abs, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [map_smul, map_smul, hscale R, hscale (D₁ R), hscale (D₂ R)] at hd
    have hquad_val :
        -t * tensorInner R R + ((β₁ / 2) * (t ^ 2 * tensorFrobNorm R ^ 2) +
          (β₂ / 2) * (t ^ 2 * tensorFrobNorm (D₁ R) ^ 2) +
          (β₂ / 2) * (t ^ 2 * tensorFrobNorm (D₂ R) ^ 2)) =
        -(tensorInner R R ^ 2) / (4 * C) := by
      rw [show (β₁ / 2) * (t ^ 2 * tensorFrobNorm R ^ 2) +
          (β₂ / 2) * (t ^ 2 * tensorFrobNorm (D₁ R) ^ 2) +
          (β₂ / 2) * (t ^ 2 * tensorFrobNorm (D₂ R) ^ 2) = t ^ 2 * C by dsimp only [C]; ring]
      dsimp only [t]; field_simp [hC_pos.ne']; ring
    have hneg : -(tensorInner R R ^ 2) / (4 * C) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hR_pos)) (by linarith)
    linarith [hmin (AStar - t • R)]

/-- **Normal-equation optimality for the `A`-subproblem (`\eqref{mat1}`)**:
for `β₁ > 0, β₂ > 0`, `A*` solves `normalOp1 β₁ β₂ A* = normalRhs1 β₁ β₂ Z Q W₁ W₂ B₁ B₂` iff `A*`
is a global minimizer of `aSubproblemQuadObj β₁ β₂ tensorD1_1 tensorD1_2 Z Q W₁ W₂ B₁ B₂`. -/
theorem aSubproblem1_min_iff_normal [NeZero n₁] [NeZero n₂] {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (Z Q W₁ W₂ B₁ B₂ AStar : Tensor3 n₁ n₂ n₃ ℝ) :
    normalOp1 β₁ β₂ AStar = normalRhs1 β₁ β₂ Z Q W₁ W₂ B₁ B₂ ↔
      ∀ A : Tensor3 n₁ n₂ n₃ ℝ,
        aSubproblemQuadObj β₁ β₂ tensorD1_1 tensorD1_2 Z Q W₁ W₂ B₁ B₂ AStar ≤
          aSubproblemQuadObj β₁ β₂ tensorD1_1 tensorD1_2 Z Q W₁ W₂ B₁ B₂ A :=
  aSubproblem_min_iff_normal_of_adj
    (sliceMulRightLM (diffMat1Right n₂)) (sliceMulLeftLM (diffMat1Left n₁))
    (sliceMulRightLM (diffMat1Right n₂)ᵀ) (sliceMulLeftLM (diffMat1Left n₁)ᵀ)
    (fun X Y ↦ tensorInner_mul_right_adj X Y _)
    (fun X Y ↦ tensorInner_mul_left_adj X Y _)
    hβ₁ hβ₂ Z Q W₁ W₂ B₁ B₂ AStar

/-- **Normal-equation optimality for the second-order `A`-subproblem (`\eqref{eq A2}`)**:
for `β₁ > 0, β₂ > 0`, `A*` solves `normalOp2 β₁ β₂ A* = normalRhs2 β₁ β₂ Z Q W₁ W₂ B₁ B₂` iff
`A*` is a global minimizer of `aSubproblemQuadObj β₁ β₂ tensorD2_1 tensorD2_2 Z Q W₁ W₂ B₁ B₂`. -/
theorem aSubproblem2_min_iff_normal [NeZero n₁] [NeZero n₂] {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    (Z Q W₁ W₂ B₁ B₂ AStar : Tensor3 n₁ n₂ n₃ ℝ) :
    normalOp2 β₁ β₂ AStar = normalRhs2 β₁ β₂ Z Q W₁ W₂ B₁ B₂ ↔
      ∀ A : Tensor3 n₁ n₂ n₃ ℝ,
        aSubproblemQuadObj β₁ β₂ tensorD2_1 tensorD2_2 Z Q W₁ W₂ B₁ B₂ AStar ≤
          aSubproblemQuadObj β₁ β₂ tensorD2_1 tensorD2_2 Z Q W₁ W₂ B₁ B₂ A :=
  aSubproblem_min_iff_normal_of_adj
    (sliceMulRightLM (diffMat2 n₂)) (sliceMulLeftLM (diffMat2 n₁))
    (sliceMulRightLM (diffMat2 n₂)ᵀ) (sliceMulLeftLM (diffMat2 n₁)ᵀ)
    (fun X Y ↦ tensorInner_mul_right_adj X Y _)
    (fun X Y ↦ tensorInner_mul_left_adj X Y _)
    hβ₁ hβ₂ Z Q W₁ W₂ B₁ B₂ AStar

/-- Column-major vectorization `vec(M) ∈ 𝕜^{n₂ × n₁}` of a matrix `M ∈ 𝕜^{n₁ × n₂}`
(`\eqref{eq A1}`). -/
def vecMat {𝕜 : Type*} (M : Matrix (Fin n₁) (Fin n₂) 𝕜) : Fin n₂ × Fin n₁ → 𝕜 :=
  fun p ↦ M p.2 p.1

/-- Inverse matricization `mat(v) ∈ 𝕜^{n₁ × n₂}` of `v ∈ 𝕜^{n₂ × n₁}` (`\eqref{eq A1}`). -/
def unvecMat {𝕜 : Type*} (v : Fin n₂ × Fin n₁ → 𝕜) : Matrix (Fin n₁) (Fin n₂) 𝕜 :=
  Matrix.of fun i j ↦ v (j, i)

@[simp, grind =]
theorem vecMat_apply {𝕜 : Type*} (M : Matrix (Fin n₁) (Fin n₂) 𝕜) (j : Fin n₂) (i : Fin n₁) :
    vecMat M (j, i) = M i j := rfl

@[simp, grind =]
theorem unvecMat_apply {𝕜 : Type*} (v : Fin n₂ × Fin n₁ → 𝕜) (i : Fin n₁) (j : Fin n₂) :
    unvecMat v i j = v (j, i) := rfl

@[simp, grind =]
theorem unvecMat_vecMat {𝕜 : Type*} (M : Matrix (Fin n₁) (Fin n₂) 𝕜) :
    unvecMat (vecMat M) = M := rfl

@[simp, grind =]
theorem vecMat_unvecMat {𝕜 : Type*} (v : Fin n₂ × Fin n₁ → 𝕜) :
    vecMat (unvecMat v) = v := rfl

/-- Fundamental Kronecker-vectorization identity: `vec(L * M * R) = (Rᵀ ⊗ L) *ᵥ vec(M)`. -/
theorem vecMat_mul_mul {𝕜 : Type*} [CommSemiring 𝕜]
    (L : Matrix (Fin n₁) (Fin n₁) 𝕜) (M : Matrix (Fin n₁) (Fin n₂) 𝕜)
    (R : Matrix (Fin n₂) (Fin n₂) 𝕜) :
    vecMat (L * M * R) = (Rᵀ ⊗ₖ L) *ᵥ vecMat M := by
  ext ⟨j, i⟩
  simp only [vecMat_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.transpose_apply, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  simp only [mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Eigenvalue spectrum of `Cᵀ * C` for a real circulant matrix `C = circ(v)` under `F_n`:
`F_n * (Cᵀ * C).map ofReal * F_n⁻¹ = diagonal (fun i ↦ ‖(F_n *ᵥ v) i‖² : ℂ)`. -/
theorem dft_circulant_transpose_mul_self {n : ℕ} [NeZero n] (v : Fin n → ℝ) :
    let C : Matrix (Fin n) (Fin n) ℝ := Matrix.circulant v
    let lam : Fin n → ℂ := unnormDftMatrix n *ᵥ fun j ↦ (v j : ℂ)
    unnormDftMatrix n * (Cᵀ * C).map Complex.ofReal * unnormDftInv n =
      Matrix.diagonal fun i : Fin n ↦ ((‖lam i‖ ^ 2 : ℝ) : ℂ) := by
  intro C lam
  have hC_diag := dft_mul_circulant_mul_inv (fun j ↦ (v j : ℂ))
  have hC_map : C.map Complex.ofReal = Matrix.circulant fun j ↦ (v j : ℂ) :=
    Matrix.map_circulant v Complex.ofReal
  have hC_conj : (C.map Complex.ofReal)ᴴ = Cᵀ.map Complex.ofReal := by
    ext i j; simp [Matrix.conjTranspose_apply, Matrix.transpose_apply]
  have hCt_diag : unnormDftMatrix n * (Cᵀ.map Complex.ofReal) * unnormDftInv n =
      Matrix.diagonal fun i : Fin n ↦ star (lam i) := by
    have h1 := congrArg Matrix.conjTranspose hC_diag
    simp only [Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose] at h1
    have hinv_conj : (unnormDftInv n)ᴴ = ((n : ℂ)⁻¹) • unnormDftMatrix n := by
      rw [unnormDftInv_def, Matrix.conjTranspose_smul, RCLike.star_def, map_inv₀,
        Complex.conj_natCast, Matrix.conjTranspose_conjTranspose]
    have hdft_conj : (unnormDftMatrix n)ᴴ = (n : ℂ) • unnormDftInv n := by
      have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
      rw [unnormDftInv_def, smul_smul, mul_inv_cancel₀ hnne, one_smul]
    rw [hinv_conj, hdft_conj, ← hC_map, hC_conj, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.mul_smul, smul_smul] at h1
    have hnne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    rw [inv_mul_cancel₀ hnne, one_smul, ← Matrix.mul_assoc] at h1
    exact h1
  have hmap_mul : (Cᵀ * C).map Complex.ofReal = Cᵀ.map Complex.ofReal * C.map Complex.ofReal := by
    ext i j
    simp [Matrix.mul_apply, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  calc unnormDftMatrix n * (Cᵀ * C).map Complex.ofReal * unnormDftInv n
      = (unnormDftMatrix n * Cᵀ.map Complex.ofReal * unnormDftInv n) *
          (unnormDftMatrix n * C.map Complex.ofReal * unnormDftInv n) := by
        rw [hmap_mul]
        simp only [Matrix.mul_assoc]
        congr 1; congr 1
        rw [← Matrix.mul_assoc (unnormDftInv n), unnormDftInv_mul_self, Matrix.one_mul]
    _ = Matrix.diagonal (fun i ↦ star (lam i)) * Matrix.diagonal lam := by
        rw [hCt_diag, hC_map, hC_diag]
    _ = Matrix.diagonal fun i : Fin n ↦ ((‖lam i‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1; ext i
        rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Closed-form 2D-DFT Sylvester solver (`\eqref{eq A1}`, `\eqref{eq A3}`): solves
`β₁ X + β₂ X * (C₂ᵀ * C₂) + β₂ (C₁ᵀ * C₁) * X = R` for real circulant matrices `C₁, C₂`. -/
noncomputable def solveCirculantSylvester (β₁ β₂ : ℝ)
    (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ) (R : Matrix (Fin n₁) (Fin n₂) ℝ) :
    Matrix (Fin n₁) (Fin n₂) ℝ :=
  let lam₁ : Fin n₁ → ℂ := unnormDftMatrix n₁ *ᵥ fun i ↦ (v₁ i : ℂ)
  let lam₂ : Fin n₂ → ℂ := unnormDftMatrix n₂ *ᵥ fun j ↦ (v₂ j : ℂ)
  let invSpec : Fin n₂ × Fin n₁ → ℂ := fun p ↦
    ((β₁ + β₂ * ‖lam₂ p.1‖ ^ 2 + β₂ * ‖lam₁ p.2‖ ^ 2 : ℝ) : ℂ)⁻¹
  let vSol : Fin n₂ × Fin n₁ → ℂ :=
    ((unnormDftInv n₂ ⊗ₖ unnormDftInv n₁) * Matrix.diagonal invSpec *
      (unnormDftMatrix n₂ ⊗ₖ unnormDftMatrix n₁)) *ᵥ vecMat (R.map Complex.ofReal)
  (unvecMat vSol).map Complex.re

/-- **Exactness and uniqueness of `solveCirculantSylvester` (`\eqref{eq A1}`, `\eqref{eq A3}`)**:
for `β₁ > 0` and `β₂ ≥ 0`, `X* = solveCirculantSylvester β₁ β₂ v₁ v₂ R` satisfies
`β₁ X* + β₂ X* * (circ v₂ᵀ * circ v₂) + β₂ (circ v₁ᵀ * circ v₁) * X* = R` and is its unique
solution. -/
theorem solveCirculantSylvester_spec [NeZero n₁] [NeZero n₂] {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (v₁ : Fin n₁ → ℝ) (v₂ : Fin n₂ → ℝ)
    (R : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let C₁ := Matrix.circulant v₁
    let C₂ := Matrix.circulant v₂
    let XStar := solveCirculantSylvester β₁ β₂ v₁ v₂ R
    β₁ • XStar + β₂ • (XStar * (C₂ᵀ * C₂)) + β₂ • ((C₁ᵀ * C₁) * XStar) = R ∧
      ∀ X : Matrix (Fin n₁) (Fin n₂) ℝ,
        β₁ • X + β₂ • (X * (C₂ᵀ * C₂)) + β₂ • ((C₁ᵀ * C₁) * X) = R → X = XStar := by
  intro C₁ C₂ XStar
  let lam₁ : Fin n₁ → ℂ := unnormDftMatrix n₁ *ᵥ fun i ↦ (v₁ i : ℂ)
  let lam₂ : Fin n₂ → ℂ := unnormDftMatrix n₂ *ᵥ fun j ↦ (v₂ j : ℂ)
  let spec : Fin n₂ × Fin n₁ → ℂ := fun p ↦
    ((β₁ + β₂ * ‖lam₂ p.1‖ ^ 2 + β₂ * ‖lam₁ p.2‖ ^ 2 : ℝ) : ℂ)
  have hspec_ne (p : Fin n₂ × Fin n₁) : spec p ≠ 0 := by
    have hpos : 0 < β₁ + β₂ * ‖lam₂ p.1‖ ^ 2 + β₂ * ‖lam₁ p.2‖ ^ 2 := by positivity
    exact Complex.ofReal_ne_zero.mpr hpos.ne'
  let F : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℂ :=
    unnormDftMatrix n₂ ⊗ₖ unnormDftMatrix n₁
  let Finv : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℂ :=
    unnormDftInv n₂ ⊗ₖ unnormDftInv n₁
  have hFinv_F : Finv * F = 1 := by
    rw [← Matrix.mul_kronecker_mul, unnormDftInv_mul_self, unnormDftInv_mul_self,
      Matrix.one_kronecker_one]
  have hF_Finv : F * Finv = 1 := by
    rw [← Matrix.mul_kronecker_mul, unnormDftMatrix_mul_inv, unnormDftMatrix_mul_inv,
      Matrix.one_kronecker_one]
  -- Complex Kronecker operator `Op = F⁻¹ * diagonal spec * F`.
  let Op : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℂ :=
    Finv * Matrix.diagonal spec * F
  have hOp_vec (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
      Op *ᵥ vecMat (M.map Complex.ofReal) =
        vecMat ((β₁ • M + β₂ • (M * (C₂ᵀ * C₂)) + β₂ • ((C₁ᵀ * C₁) * M)).map Complex.ofReal) := by
    have hC₁ := dft_circulant_transpose_mul_self v₁
    have hC₂ := dft_circulant_transpose_mul_self v₂
    have hC₂t : ((C₂ᵀ * C₂).map Complex.ofReal)ᵀ = (C₂ᵀ * C₂).map Complex.ofReal := by
      ext i j; simp [Matrix.transpose_apply, Matrix.mul_apply, mul_comm]
    have hdiag_split : Matrix.diagonal spec =
        (β₁ : ℂ) • (1 : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℂ) +
        (β₂ : ℂ) • ((Matrix.diagonal fun j : Fin n₂ ↦ ((‖lam₂ j‖ ^ 2 : ℝ) : ℂ)) ⊗ₖ
          (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) +
        (β₂ : ℂ) • ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ
          (Matrix.diagonal fun i : Fin n₁ ↦ ((‖lam₁ i‖ ^ 2 : ℝ) : ℂ))) := by
      ext ⟨j, i⟩ ⟨j', i'⟩
      simp only [spec, Matrix.diagonal_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.kronecker_apply, Prod.mk.injEq, smul_eq_mul, Complex.ofReal_add,
        Complex.ofReal_mul]
      by_cases hj : j = j' <;> by_cases hi : i = i' <;> simp [hj, hi]
    have hOp_eq : Op =
        (β₁ : ℂ) • (1 : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℂ) +
        (β₂ : ℂ) • (((C₂ᵀ * C₂).map Complex.ofReal)ᵀ ⊗ₖ (1 : Matrix (Fin n₁) (Fin n₁) ℂ)) +
        (β₂ : ℂ) • ((1 : Matrix (Fin n₂) (Fin n₂) ℂ) ⊗ₖ ((C₁ᵀ * C₁).map Complex.ofReal)) := by
      dsimp only [Op]
      rw [hdiag_split, Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hFinv_F,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      · congr 1
        · congr 1
          rw [hC₂t]
          dsimp only [C₂, lam₂]
          rw [← dft_circulant_transpose_mul_self v₂]
          dsimp only [Finv, F]
          rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            ← Matrix.mul_assoc (unnormDftInv n₂), ← Matrix.mul_assoc (unnormDftInv n₂),
            unnormDftInv_mul_self, Matrix.one_mul, Matrix.mul_assoc, unnormDftInv_mul_self,
            Matrix.mul_one, Matrix.mul_one, unnormDftInv_mul_self]
      · congr 1
        dsimp only [C₁, lam₁]
        rw [← dft_circulant_transpose_mul_self v₁]
        dsimp only [Finv, F]
        rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
          Matrix.mul_one, unnormDftInv_mul_self,
          ← Matrix.mul_assoc (unnormDftInv n₁), ← Matrix.mul_assoc (unnormDftInv n₁),
          unnormDftInv_mul_self, Matrix.one_mul, Matrix.mul_assoc, unnormDftInv_mul_self,
          Matrix.mul_one]
    rw [hOp_eq, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec]
    have hterm2 := vecMat_mul_mul (1 : Matrix (Fin n₁) (Fin n₁) ℂ)
      (M.map Complex.ofReal) ((C₂ᵀ * C₂).map Complex.ofReal)
    have hterm3 := vecMat_mul_mul ((C₁ᵀ * C₁).map Complex.ofReal)
      (M.map Complex.ofReal) (1 : Matrix (Fin n₂) (Fin n₂) ℂ)
    rw [Matrix.one_mul] at hterm2
    rw [Matrix.mul_one, Matrix.transpose_one] at hterm3
    rw [← hterm2, ← hterm3]
    ext ⟨j, i⟩
    simp [vecMat_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.map_add, Matrix.map_smul,
      Complex.ofReal_sum, Complex.ofReal_mul, smul_eq_mul]
  let vSol : Fin n₂ × Fin n₁ → ℂ :=
    (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) *ᵥ vecMat (R.map Complex.ofReal)
  have hOp_inv : Op * (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) = 1 := by
    dsimp only [Op]
    calc (Finv * Matrix.diagonal spec * F) * (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F)
        = Finv * Matrix.diagonal spec * (F * Finv) * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F := by
          simp only [Matrix.mul_assoc]
      _ = Finv * (Matrix.diagonal spec * Matrix.diagonal (fun p ↦ (spec p)⁻¹)) * F := by
          rw [hF_Finv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Finv * 1 * F := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 1; congr 1; ext p q; simp [Matrix.diagonal_apply, Matrix.one_apply,
            mul_inv_cancel₀ (hspec_ne p)]
      _ = 1 := by rw [Matrix.mul_one, hFinv_F]
  have hvSol_real : ∀ p, (vSol p).im = 0 := by
    have hOp_real : ∀ p q, (Op p q).im = 0 := by
      intro ⟨j, i⟩ ⟨j', i'⟩
      let E : Matrix (Fin n₁) (Fin n₂) ℝ := Matrix.of fun a b ↦ if a = i' ∧ b = j' then 1 else 0
      have hvecE : vecMat (E.map Complex.ofReal) = Pi.single (j', i') (1 : ℂ) := by
        ext ⟨b, a⟩
        simp only [vecMat_apply, Matrix.map_apply, E, Matrix.of_apply, Pi.single_apply,
          Prod.mk.injEq, and_comm]
        split_ifs <;> simp
      have hcol := congrFun (hOp_vec E) (j, i)
      rw [hvecE, Matrix.mulVec_single, MulOpposite.op_one, one_smul] at hcol
      simp only [Matrix.col_apply, vecMat_apply, Matrix.map_apply] at hcol
      rw [hcol]
      simp
    let OpR : Matrix (Fin n₂ × Fin n₁) (Fin n₂ × Fin n₁) ℝ := Op.map Complex.re
    have hOpR_map : OpR.map Complex.ofReal = Op := by
      ext p q; exact Complex.ext rfl (hOp_real p q).symm
    have hOpR_det : IsUnit OpR.det := by
      have h1 : IsUnit (OpR.map Complex.ofReal).det := by
        rw [hOpR_map]
        have hd := congrArg Matrix.det hOp_inv
        rw [Matrix.det_mul, Matrix.det_one] at hd
        exact IsUnit.of_mul_eq_one _ hd
      have hmap_det : (OpR.map Complex.ofReal).det = Complex.ofReal OpR.det :=
        ((algebraMap ℝ ℂ).map_det OpR).symm
      rw [hmap_det] at h1
      exact isUnit_iff_ne_zero.mpr fun h0 ↦ isUnit_iff_ne_zero.mp h1 (by simp [h0])
    let rVec : Fin n₂ × Fin n₁ → ℂ := fun p ↦ ((OpR⁻¹ *ᵥ vecMat R) p : ℂ)
    have hvSol_eq : vSol = rVec := by
      have hmul_Op : Op *ᵥ vSol = Op *ᵥ rVec := by
        have hv1 : Op *ᵥ vSol = vecMat (R.map Complex.ofReal) := by
          dsimp only [vSol]
          rw [Matrix.mulVec_mulVec, hOp_inv, Matrix.one_mulVec]
        have hv2 : Op *ᵥ rVec = vecMat (R.map Complex.ofReal) := by
          rw [← hOpR_map]
          ext p
          have hinvR : (OpR * OpR⁻¹) *ᵥ vecMat R = vecMat R := by
            rw [Matrix.mul_nonsing_inv _ hOpR_det, Matrix.one_mulVec]
          have hp := congrFun hinvR p
          rw [← Matrix.mulVec_mulVec] at hp
          have hpc := congrArg Complex.ofReal hp
          simp only [rVec, Matrix.mulVec, dotProduct, Matrix.map_apply,
            Complex.ofReal_sum, Complex.ofReal_mul] at hpc ⊢
          exact hpc
        rw [hv1, hv2]
      have hinv_Op : (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) * Op = 1 :=
        mul_eq_one_comm.mp hOp_inv
      calc vSol = (1 : Matrix _ _ ℂ) *ᵥ vSol := (Matrix.one_mulVec vSol).symm
        _ = ((Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) * Op) *ᵥ vSol := by rw [hinv_Op]
        _ = (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) *ᵥ (Op *ᵥ vSol) :=
          (Matrix.mulVec_mulVec _ _ _).symm
        _ = (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) *ᵥ (Op *ᵥ rVec) := by rw [hmul_Op]
        _ = ((Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) * Op) *ᵥ rVec :=
          Matrix.mulVec_mulVec _ _ _
        _ = rVec := by rw [hinv_Op, Matrix.one_mulVec]
    intro p
    rw [hvSol_eq]
    simp [rVec]
  have hXStar_map : XStar.map Complex.ofReal = unvecMat vSol := by
    ext i j
    exact Complex.ext rfl (hvSol_real (j, i)).symm
  have hsol : β₁ • XStar + β₂ • (XStar * (C₂ᵀ * C₂)) + β₂ • ((C₁ᵀ * C₁) * XStar) = R := by
    have hvec_eq : vecMat ((β₁ • XStar + β₂ • (XStar * (C₂ᵀ * C₂)) +
        β₂ • ((C₁ᵀ * C₁) * XStar)).map Complex.ofReal) = vecMat (R.map Complex.ofReal) := by
      rw [← hOp_vec XStar, hXStar_map, vecMat_unvecMat]
      dsimp only [vSol]
      rw [Matrix.mulVec_mulVec, hOp_inv, Matrix.one_mulVec]
    ext i j
    have hij := congrFun hvec_eq (j, i)
    simp only [vecMat_apply, Matrix.map_apply, Complex.ofReal_inj] at hij
    exact hij
  refine ⟨hsol, fun X hX ↦ ?_⟩
  have hvecX : Op *ᵥ vecMat (X.map Complex.ofReal) = Op *ᵥ vecMat (XStar.map Complex.ofReal) := by
    rw [hOp_vec X, hOp_vec XStar, hX, hsol]
  have hinv_Op : (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) * Op = 1 :=
    mul_eq_one_comm.mp hOp_inv
  have hvec_eq : vecMat (X.map Complex.ofReal) = vecMat (XStar.map Complex.ofReal) := by
    calc vecMat (X.map Complex.ofReal)
        = (1 : Matrix _ _ ℂ) *ᵥ vecMat (X.map Complex.ofReal) := (Matrix.one_mulVec _).symm
      _ = ((Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) * Op) *ᵥ
            vecMat (X.map Complex.ofReal) := by rw [hinv_Op]
      _ = (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) *ᵥ
            (Op *ᵥ vecMat (X.map Complex.ofReal)) :=
          (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Finv * Matrix.diagonal (fun p ↦ (spec p)⁻¹) * F) *ᵥ
            (Op *ᵥ vecMat (XStar.map Complex.ofReal)) := by rw [hvecX]
      _ = vecMat (XStar.map Complex.ofReal) := by
          rw [Matrix.mulVec_mulVec, hinv_Op, Matrix.one_mulVec]
  ext i j
  have hij := congrFun hvec_eq (j, i)
  simp only [vecMat_apply, Matrix.map_apply, Complex.ofReal_inj] at hij
  exact hij

/-- **Closed-form 2D-DFT solver for the TNN-TV$_1$ `A`-subproblem (`\eqref{eq A1}`)**:
solves `normalOp1 β₁ β₂ A = R` slice-by-slice via `solveCirculantSylvester`. -/
noncomputable def solveASubproblem1 [NeZero n₁] [NeZero n₂] (β₁ β₂ : ℝ)
    (R : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ solveCirculantSylvester β₁ β₂
    (fun i : Fin n₁ ↦ (if i = 0 then (-1 : ℝ) else 0) + (if i = -1 then 1 else 0))
    (fun j : Fin n₂ ↦ (if j = 0 then (-1 : ℝ) else 0) + (if j = 1 then 1 else 0))
    (R k)

/-- **Closed-form 2D-DFT solver for the TNN-TV$_2$ `A`-subproblem (`\eqref{eq A3}`)**:
solves `normalOp2 β₁ β₂ A = R` slice-by-slice via `solveCirculantSylvester`. -/
noncomputable def solveASubproblem2 [NeZero n₁] [NeZero n₂] (β₁ β₂ : ℝ)
    (R : Tensor3 n₁ n₂ n₃ ℝ) : Tensor3 n₁ n₂ n₃ ℝ :=
  fun k ↦ solveCirculantSylvester β₁ β₂
    (fun i : Fin n₁ ↦ (1 / 2 : ℝ) *
      ((if i = 0 then (-2 : ℝ) else 0) + (if i = 1 then 1 else 0) + (if i = -1 then 1 else 0)))
    (fun j : Fin n₂ ↦ (1 / 2 : ℝ) *
      ((if j = 0 then (-2 : ℝ) else 0) + (if j = 1 then 1 else 0) + (if j = -1 then 1 else 0)))
    (R k)

/-- Exactness and uniqueness of `solveASubproblem1` (`\eqref{eq A1}`) for `β₁ > 0, β₂ ≥ 0`. -/
theorem solveASubproblem1_spec [NeZero n₁] [NeZero n₂] {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (R : Tensor3 n₁ n₂ n₃ ℝ) :
    normalOp1 β₁ β₂ (solveASubproblem1 β₁ β₂ R) = R ∧
      ∀ A : Tensor3 n₁ n₂ n₃ ℝ, normalOp1 β₁ β₂ A = R → A = solveASubproblem1 β₁ β₂ R := by
  let v₁ : Fin n₁ → ℝ := fun i ↦ (if i = 0 then (-1 : ℝ) else 0) + (if i = -1 then 1 else 0)
  let v₂ : Fin n₂ → ℝ := fun j ↦ (if j = 0 then (-1 : ℝ) else 0) + (if j = 1 then 1 else 0)
  have hC₁ : diffMat1Left n₁ = Matrix.circulant v₁ := by
    rw [diffMat1Left, diffMat1Right, Matrix.transpose_circulant]
    congr 1; ext i; simp [v₁, neg_eq_iff_eq_neg]
  have hC₂ : diffMat1Right n₂ = Matrix.circulant v₂ := rfl
  have hC₂_comm : diffMat1Right n₂ * (diffMat1Right n₂)ᵀ =
      (diffMat1Right n₂)ᵀ * diffMat1Right n₂ := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, diffMat1Right, Matrix.circulant_apply]
    refine Fintype.sum_equiv (Equiv.subLeft (i + j))
      (fun r ↦ ((if i - r = 0 then (-1 : ℝ) else 0) + if i - r = 1 then 1 else 0) *
        ((if j - r = 0 then (-1 : ℝ) else 0) + if j - r = 1 then 1 else 0))
      (fun r ↦ ((if r - i = 0 then (-1 : ℝ) else 0) + if r - i = 1 then 1 else 0) *
        ((if r - j = 0 then (-1 : ℝ) else 0) + if r - j = 1 then 1 else 0)) fun r ↦ ?_
    have hr1 : i - r = (i + j - r) - j := by abel
    have hr2 : j - r = (i + j - r) - i := by abel
    simp only [Equiv.subLeft_apply, hr1, hr2, mul_comm]
  have hslice_eq (A : Tensor3 n₁ n₂ n₃ ℝ) (k : Fin n₃) :
      normalOp1 β₁ β₂ A k =
        β₁ • A k + β₂ • (A k * ((Matrix.circulant v₂)ᵀ * Matrix.circulant v₂)) +
          β₂ • (((Matrix.circulant v₁)ᵀ * Matrix.circulant v₁) * A k) := by
    simp only [normalOp1, tensorD1_1_adj, tensorD1_1, tensorD1_2_adj, tensorD1_2,
      Pi.add_apply, Pi.smul_apply, Matrix.mul_assoc]
    rw [hC₂_comm, ← hC₁, ← hC₂]
  refine ⟨?_, fun A hA ↦ ?_⟩
  · funext k
    rw [hslice_eq]
    exact (solveCirculantSylvester_spec hβ₁ hβ₂ v₁ v₂ (R k)).1
  · funext k
    have hk := congrFun hA k
    rw [hslice_eq] at hk
    exact (solveCirculantSylvester_spec hβ₁ hβ₂ v₁ v₂ (R k)).2 (A k) hk

/-- Exactness and uniqueness of `solveASubproblem2` (`\eqref{eq A3}`) for `β₁ > 0, β₂ ≥ 0`. -/
theorem solveASubproblem2_spec [NeZero n₁] [NeZero n₂] {β₁ β₂ : ℝ}
    (hβ₁ : 0 < β₁) (hβ₂ : 0 ≤ β₂) (R : Tensor3 n₁ n₂ n₃ ℝ) :
    normalOp2 β₁ β₂ (solveASubproblem2 β₁ β₂ R) = R ∧
      ∀ A : Tensor3 n₁ n₂ n₃ ℝ, normalOp2 β₁ β₂ A = R → A = solveASubproblem2 β₁ β₂ R := by
  let v (m : ℕ) [NeZero m] : Fin m → ℝ := fun i ↦ (1 / 2 : ℝ) *
    ((if i = 0 then (-2 : ℝ) else 0) + (if i = 1 then 1 else 0) + (if i = -1 then 1 else 0))
  have hC (m : ℕ) [NeZero m] : diffMat2 m = Matrix.circulant (v m) := by
    rw [diffMat2, ← Matrix.circulant_smul]
    exact congrArg Matrix.circulant (funext fun i ↦ by simp [v])
  have hslice_eq (A : Tensor3 n₁ n₂ n₃ ℝ) (k : Fin n₃) :
      normalOp2 β₁ β₂ A k =
        β₁ • A k + β₂ • (A k * ((Matrix.circulant (v n₂))ᵀ * Matrix.circulant (v n₂))) +
          β₂ • (((Matrix.circulant (v n₁))ᵀ * Matrix.circulant (v n₁)) * A k) := by
    simp only [normalOp2, tensorD2_1_adj, tensorD2_1, tensorD2_2_adj, tensorD2_2,
      Pi.add_apply, Pi.smul_apply, Matrix.mul_assoc]
    rw [← hC n₁, ← hC n₂, transpose_diffMat2 n₂]
  refine ⟨?_, fun A hA ↦ ?_⟩
  · funext k
    rw [hslice_eq]
    exact (solveCirculantSylvester_spec hβ₁ hβ₂ (v n₁) (v n₂) (R k)).1
  · funext k
    have hk := congrFun hA k
    rw [hslice_eq] at hk
    exact (solveCirculantSylvester_spec hβ₁ hβ₂ (v n₁) (v n₂) (R k)).2 (A k) hk

/-- **Counterexample to unstarred `\Lambda_1^2` in `Tensor-completion.tex:552`**:
for `n₁ = 3`, `C = diffMat1Left 3 = circ(-1, 0, 1)` has non-real complex DFT eigenvalues `lam`,
so `F_3 * (Cᵀ * C) * F_3⁻¹ = diag(|lam i|²)` is strictly different from `diag((lam i)²)`. -/
theorem diffMat1Left_sq_eigenvalue_counterexample :
    let v : Fin 3 → ℝ := fun i ↦ (if i = 0 then (-1 : ℝ) else 0) + (if i = -1 then 1 else 0)
    let lam : Fin 3 → ℂ := unnormDftMatrix 3 *ᵥ fun i ↦ (v i : ℂ)
    unnormDftMatrix 3 * ((diffMat1Left 3)ᵀ * diffMat1Left 3).map Complex.ofReal *
        unnormDftInv 3 ≠
      Matrix.diagonal fun i : Fin 3 ↦ lam i ^ 2 := by
  intro v lam heq
  have hC : diffMat1Left 3 = Matrix.circulant v := by
    rw [diffMat1Left, diffMat1Right, Matrix.transpose_circulant]
    congr 1; ext i; simp [v, neg_eq_iff_eq_neg]
  have hlhs :
      unnormDftMatrix 3 * ((diffMat1Left 3)ᵀ * diffMat1Left 3).map Complex.ofReal *
          unnormDftInv 3 =
        Matrix.diagonal fun i : Fin 3 ↦ ((‖lam i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hC]
    exact dft_circulant_transpose_mul_self v
  rw [hlhs] at heq
  have h11 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ (M 1 1).im) heq
  simp only [Matrix.diagonal_apply_eq, Complex.ofReal_im] at h11
  have hlam1 : lam 1 =
      ((-3 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    dsimp only [lam]
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have hv0 : v 0 = -1 := by
      have h : (0 : Fin 3) ≠ -1 := by decide
      simp [v, h]
    have hv1 : v 1 = 0 := by
      have h1 : (1 : Fin 3) ≠ 0 := by decide
      have h2 : (1 : Fin 3) ≠ -1 := by decide
      simp [v, h1, h2]
    have hv2 : v 2 = 1 := by
      have h2 : (2 : Fin 3) = -1 := by decide
      simp [v, h2]
    rw [hv0, hv1, hv2]
    simp only [Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_zero, mul_zero, add_zero,
      mul_neg, mul_one]
    rw [unnormDftMatrix_apply, unnormDftMatrix_apply]
    have hexp0 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : Fin 3) : ℂ) *
        ((0 : Fin 3) : ℂ) / ((3 : ℕ) : ℂ)) = 1 := by
      simp
    have hexp2 : Complex.exp (-2 * Real.pi * Complex.I * ((1 : Fin 3) : ℂ) *
        ((2 : Fin 3) : ℂ) / ((3 : ℕ) : ℂ)) =
        ((-(1 / 2 : ℝ) : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
      have harg : -2 * Real.pi * Complex.I * ((1 : Fin 3) : ℂ) * ((2 : Fin 3) : ℂ) /
          ((3 : ℕ) : ℂ) = ((-(Real.pi / 3 + Real.pi) : ℝ) : ℂ) * Complex.I := by
        simp only [Fin.val_one, Fin.val_two, Nat.cast_ofNat, Complex.ofReal_neg,
          Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
        ring
      rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.cos_add_pi, Real.cos_pi_div_three,
        Real.sin_neg, Real.sin_add_pi, Real.sin_pi_div_three, neg_neg]
    rw [hexp0, hexp2]
    push_cast
    ring
  have him_sq : (lam 1 ^ 2).im = -3 * Real.sqrt 3 / 2 := by
    rw [hlam1, sq, Complex.mul_im]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [him_sq] at h11
  have hsqrt3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end ASubproblemSolver

end Papers.arxiv_2102_10393
