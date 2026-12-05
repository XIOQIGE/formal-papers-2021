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

public import PaperLib.Analysis.ODE.LaxPair
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Field.Basic

/-!
# 3×3 Lax Pair Linearization and Cross-Product Eigenmodes

Formalization of Section 2 (`\label{sec:integrable}`, equations `\label{laxpair}`–`\label{eigenFF}`
and `\label{th:1}`) of Caso-Huerta, Degasperis, Lombardo, and Sommacal (`arXiv:2109.04296v1`,
CC BY 4.0), *A new integrable model of long wave-short wave interaction and linear stability
spectra*, under standard Lean axioms.

## Main declarations

- `sigmaDiag`, `sigmaMat`, `IsOffDiag`, `IsDiagMatrix`: structural `3×3` matrix predicates
  and the traceless diagonal matrix `Σ = diag(1, 0, -1)`.
- `laxX`, `laxT`, `laxB`, `laxC`, `laxCDiagDeriv`, `IsLaxCompatibleAt`,
  `isLaxCompatibleAt_iff_evolution`, `isLaxCompatibleAt_iff_offDiag_evolution`: polynomial
  `3×3` Lax pair and compatibility condition `X_t - T_x + [X, T] = 0`.
- `linearizedC`, `linearizedOp`, `linearizedC_adCommutator_sigmaMat`,
  `theorem_one_F_solves_linearized`: linearization operator and Theorem 2.1,
  showing `F = [Σ, Ψ M Ψ⁻¹]` solves the linearized evolution equation under standard Lean axioms.
- `colVec`, `basisMat`, `permParity`, `eigenmodeF`, `inv_eq_adjugate_of_det_eq_one`,
  `adjugate_apply_eq_crossProduct`, `mul_basisMat_adjugate_eq`, `eigenmodeF_basisMat_eq`:
  adjugate and cross-product construction of the six basis eigenfunctions `F^{(jm)}`.
-/

public section

namespace Papers.arxiv_2109_04296

open scoped Matrix Topology

/-! ### Structural 3×3 Matrices -/

section Structural

/-- Diagonal entries `(1, 0, -1)` of the constant traceless matrix `Σ`. -/
def sigmaDiag : Fin 3 → ℂ := ![1, 0, -1]

theorem sigmaDiag_def : sigmaDiag = ![1, 0, -1] := by rfl
@[simp] theorem sigmaDiag_zero : sigmaDiag 0 = 1 := by rfl
@[simp] theorem sigmaDiag_one : sigmaDiag 1 = 0 := by rfl
@[simp] theorem sigmaDiag_two : sigmaDiag 2 = -1 := by rfl

theorem sigmaDiag_sub_ne_zero {i j : Fin 3} (hij : i ≠ j) :
    sigmaDiag i - sigmaDiag j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> (try exact absurd rfl hij) <;> norm_num

/-- The constant traceless diagonal matrix `Σ = diag(1, 0, -1)`. -/
def sigmaMat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal sigmaDiag

theorem sigmaMat_def : sigmaMat = Matrix.diagonal sigmaDiag := by rfl

@[simp] theorem sigmaMat_apply (i j : Fin 3) :
    sigmaMat i j = if i = j then sigmaDiag i else 0 := by rw [sigmaMat_def, Matrix.diagonal_apply]

/-- `sigmaMat` is traceless: `tr(Σ) = 0`. -/
theorem sigmaMat_trace : sigmaMat.trace = 0 := by simp [Matrix.trace, Fin.sum_univ_three]

/-- A `3×3` complex matrix is off-diagonal if all its diagonal entries vanish. -/
def IsOffDiag (Q : Matrix (Fin 3) (Fin 3) ℂ) : Prop := ∀ i : Fin 3, Q i i = 0

theorem isOffDiag_def (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    IsOffDiag Q ↔ ∀ i : Fin 3, Q i i = 0 := Iff.rfl

@[simp] theorem isOffDiag_iff {Q : Matrix (Fin 3) (Fin 3) ℂ} :
    IsOffDiag Q ↔ ∀ i : Fin 3, Q i i = 0 := Iff.rfl

theorem IsOffDiag.zero : IsOffDiag (0 : Matrix (Fin 3) (Fin 3) ℂ) := fun _ ↦ rfl
theorem IsOffDiag.add {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsOffDiag P) (hQ : IsOffDiag Q) :
    IsOffDiag (P + Q) := fun i ↦ by simp [hP i, hQ i]
theorem IsOffDiag.sub {P Q : Matrix (Fin 3) (Fin 3) ℂ} (hP : IsOffDiag P) (hQ : IsOffDiag Q) :
    IsOffDiag (P - Q) := fun i ↦ by simp [hP i, hQ i]
theorem IsOffDiag.neg {Q : Matrix (Fin 3) (Fin 3) ℂ} (hQ : IsOffDiag Q) :
    IsOffDiag (-Q) := fun i ↦ by simp [hQ i]
theorem IsOffDiag.smul (c : ℂ) {Q : Matrix (Fin 3) (Fin 3) ℂ} (hQ : IsOffDiag Q) :
    IsOffDiag (c • Q) := fun i ↦ by simp [hQ i]

/-- Any commutator `[Σ, G]` is off-diagonal. -/
theorem isOffDiag_adCommutator_sigmaMat (G : Matrix (Fin 3) (Fin 3) ℂ) :
    IsOffDiag (Matrix.adCommutator sigmaMat G) := by
  intro i; rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [sigmaMat_apply, ite_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq, Finset.sum_ite_eq']; simp [mul_comm]

/-- A `3×3` complex matrix is diagonal if all its off-diagonal entries vanish. -/
def IsDiagMatrix (A : Matrix (Fin 3) (Fin 3) ℂ) : Prop := ∀ i j : Fin 3, i ≠ j → A i j = 0

theorem isDiagMatrix_def (A : Matrix (Fin 3) (Fin 3) ℂ) :
    IsDiagMatrix A ↔ ∀ i j : Fin 3, i ≠ j → A i j = 0 := Iff.rfl

@[simp] theorem isDiagMatrix_iff {A : Matrix (Fin 3) (Fin 3) ℂ} :
    IsDiagMatrix A ↔ ∀ i j : Fin 3, i ≠ j → A i j = 0 := Iff.rfl

theorem isDiagMatrix_diagonal (d : Fin 3 → ℂ) : IsDiagMatrix (Matrix.diagonal d) :=
  fun _ _ hij ↦ Matrix.diagonal_apply_ne d hij

theorem isDiagMatrix_sigmaMat : IsDiagMatrix sigmaMat := by
  rw [sigmaMat_def]; exact isDiagMatrix_diagonal sigmaDiag

theorem IsDiagMatrix.adCommutator_sigmaMat {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) : Matrix.adCommutator sigmaMat A = 0 := by
  ext i j; rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.zero_apply]
  by_cases hij : i = j
  · subst hij; simpa [Matrix.adCommutator_apply] using isOffDiag_adCommutator_sigmaMat A i
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [sigmaMat_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hA i j hij, mul_zero, zero_mul, sub_zero]

theorem IsDiagMatrix.adCommutator_diag {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) (M : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    Matrix.adCommutator A M j j = 0 := by
  rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ k : Fin 3, A j k * M k j = A j j * M j j :=
    Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hA j k hkj.symm, zero_mul]) (by simp)
  have h2 : ∑ k : Fin 3, M j k * A k j = M j j * A j j :=
    Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hA k j hkj, mul_zero]) (by simp)
  rw [h1, h2, mul_comm, sub_self]

end Structural

/-! ### Polynomial Lax Pair, Compatibility, and Canonical Operators -/

section LaxOperators

/-- Polynomial Lax matrix `X(λ) = i λ Σ + Q`. -/
def laxX (Q : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * lam) • sigmaMat + Q

theorem laxX_def (Q : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) :
    laxX Q lam = (Complex.I * lam) • sigmaMat + Q := by rfl

@[simp] theorem laxX_apply (Q : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) (i j : Fin 3) :
    laxX Q lam i j = (if i = j then Complex.I * lam * sigmaDiag i else 0) + Q i j := by
  rw [laxX_def, Matrix.add_apply, Matrix.smul_apply, sigmaMat_apply, smul_eq_mul, mul_ite,
    mul_zero]

/-- Polynomial Lax matrix `T(λ) = (i λ)^2 A + i λ B + C`. -/
def laxT (A B C : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (Complex.I * lam) ^ 2 • A + (Complex.I * lam) • B + C

theorem laxT_def (A B C : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) :
    laxT A B C lam = (Complex.I * lam) ^ 2 • A + (Complex.I * lam) • B + C := by rfl

@[simp] theorem laxT_apply (A B C : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) (i j : Fin 3) :
    laxT A B C lam i j = (Complex.I * lam) ^ 2 * A i j + Complex.I * lam * B i j + C i j := by
  rw [laxT_def, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]

/-- Canonical off-diagonal matrix `B(A, Q)` solving `[Σ, B] + [Q, A] = 0`. -/
noncomputable def laxB (A Q : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j m ↦
    if j = m then 0 else ((A j j - A m m) / (sigmaDiag j - sigmaDiag m)) * Q j m

theorem laxB_def (A Q : Matrix (Fin 3) (Fin 3) ℂ) :
    laxB A Q = Matrix.of fun j m ↦
      if j = m then 0 else ((A j j - A m m) / (sigmaDiag j - sigmaDiag m)) * Q j m := by rfl

@[simp] theorem laxB_apply (A Q : Matrix (Fin 3) (Fin 3) ℂ) (j m : Fin 3) :
    laxB A Q j m =
      if j = m then 0 else ((A j j - A m m) / (sigmaDiag j - sigmaDiag m)) * Q j m := by rfl

theorem laxB_diag (A Q : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) : laxB A Q j j = 0 := by
  simp [laxB_apply]

theorem isOffDiag_laxB (A Q : Matrix (Fin 3) (Fin 3) ℂ) : IsOffDiag (laxB A Q) := laxB_diag A Q

theorem laxB_zero_right (A : Matrix (Fin 3) (Fin 3) ℂ) : laxB A 0 = 0 := by
  ext j m; by_cases hjm : j = m <;> simp [hjm]
theorem laxB_add_right (A P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    laxB A (P + Q) = laxB A P + laxB A Q := by
  ext j m; by_cases hjm : j = m <;> simp [hjm, mul_add]
theorem laxB_sub_right (A P Q : Matrix (Fin 3) (Fin 3) ℂ) :
    laxB A (P - Q) = laxB A P - laxB A Q := by
  ext j m; by_cases hjm : j = m <;> simp [hjm, mul_sub]
theorem laxB_neg_right (A Q : Matrix (Fin 3) (Fin 3) ℂ) : laxB A (-Q) = -laxB A Q := by
  ext j m; by_cases hjm : j = m <;> simp [hjm]
theorem laxB_smul_right (A : Matrix (Fin 3) (Fin 3) ℂ) (c : ℂ) (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    laxB A (c • Q) = c • laxB A Q := by
  ext j m; by_cases hjm : j = m <;> simp [hjm, mul_left_comm]

/-- Canonical matrix `C(A, Q, Q_x)` solving `[Σ, C] + [Q, B] - B_x = 0`. -/
noncomputable def laxC (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j m ↦
    if j = m then -∑ k : Fin 3, (if k = j then 0 else
      ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * Q j k * Q k j)
    else (laxB A Qx j m - Matrix.adCommutator Q (laxB A Q) j m) / (sigmaDiag j - sigmaDiag m)

theorem laxC_def (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    laxC A Q Qx = Matrix.of fun j m ↦
      if j = m then -∑ k : Fin 3, (if k = j then 0 else
        ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * Q j k * Q k j)
      else (laxB A Qx j m - Matrix.adCommutator Q (laxB A Q) j m) /
        (sigmaDiag j - sigmaDiag m) := by rfl

theorem laxC_apply (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) (j m : Fin 3) :
    laxC A Q Qx j m =
      if j = m then -∑ k : Fin 3, (if k = j then 0 else
        ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * Q j k * Q k j)
      else (laxB A Qx j m - Matrix.adCommutator Q (laxB A Q) j m) /
        (sigmaDiag j - sigmaDiag m) := by rfl

@[simp] theorem laxC_diag (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    laxC A Q Qx j j = -∑ k : Fin 3, (if k = j then 0 else
      ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * Q j k * Q k j) := by simp [laxC_apply]

theorem laxC_offDiag (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) {j m : Fin 3} (hjm : j ≠ m) :
    laxC A Q Qx j m = (laxB A Qx j m - Matrix.adCommutator Q (laxB A Q) j m) /
      (sigmaDiag j - sigmaDiag m) := by simp [laxC_apply, hjm]

/-- Expected `x`-derivative of the `j`-th diagonal entry of `laxC A Q Qx`. -/
noncomputable def laxCDiagDeriv (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) : ℂ :=
  -∑ k : Fin 3, (if k = j then 0 else
    ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * (Qx j k * Q k j + Q j k * Qx k j))

theorem laxCDiagDeriv_def (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    laxCDiagDeriv A Q Qx j = -∑ k : Fin 3, (if k = j then 0 else
      ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) *
        (Qx j k * Q k j + Q j k * Qx k j)) := by rfl

private lemma adCommutator_sigmaMat_apply (M : Matrix (Fin 3) (Fin 3) ℂ) (j m : Fin 3) :
    Matrix.adCommutator sigmaMat M j m = (sigmaDiag j - sigmaDiag m) * M j m := by
  rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  simp only [sigmaMat_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring

/-- For diagonal `A`, `laxB A ([Σ, M]) = [A, M]`. -/
theorem laxB_adCommutator_sigmaMat {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsDiagMatrix A)
    (M : Matrix (Fin 3) (Fin 3) ℂ) :
    laxB A (Matrix.adCommutator sigmaMat M) = Matrix.adCommutator A M := by
  ext j m; by_cases hjm : j = m
  · subst hjm; rw [laxB_diag, hA.adCommutator_diag M j]
  · rw [laxB_apply, ite_eq_right_iff.mpr (fun h ↦ (hjm h).elim), adCommutator_sigmaMat_apply]
    have hdiff : sigmaDiag j - sigmaDiag m ≠ 0 := sigmaDiag_sub_ne_zero hjm
    have hAM : Matrix.adCommutator A M j m = (A j j - A m m) * M j m := by
      rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have h1 : ∑ k : Fin 3, A j k * M k m = A j j * M j m :=
        Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hA j k hkj.symm, zero_mul]) (by simp)
      have h2 : ∑ k : Fin 3, M j k * A k m = M j m * A m m :=
        Finset.sum_eq_single m (fun k _ hkm ↦ by rw [hA k m hkm, mul_zero]) (by simp)
      rw [h1, h2]; ring
    rw [hAM]; field_simp [hdiff]

/-- Order-`λ²` compatibility identity: `[Σ, B(A, Q)] + [Q, A] = 0` for diagonal `A`. -/
theorem adCommutator_sigmaMat_laxB_add_adCommutator_self
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsDiagMatrix A) (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.adCommutator sigmaMat (laxB A Q) + Matrix.adCommutator Q A = 0 := by
  ext j m
  rw [Matrix.add_apply, Matrix.zero_apply, adCommutator_sigmaMat_apply,
    Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have hQA1 : ∑ k : Fin 3, Q j k * A k m = Q j m * A m m :=
    Finset.sum_eq_single m (fun k _ hkm ↦ by rw [hA k m hkm, mul_zero]) (by simp)
  have hQA2 : ∑ k : Fin 3, A j k * Q k m = A j j * Q j m :=
    Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hA j k hkj.symm, zero_mul]) (by simp)
  rw [hQA1, hQA2]; by_cases hjm : j = m
  · subst hjm; simp only [laxB_diag, mul_zero, zero_add]; ring
  · have hdiff : sigmaDiag j - sigmaDiag m ≠ 0 := sigmaDiag_sub_ne_zero hjm
    rw [laxB_apply, ite_eq_right_iff.mpr (fun h ↦ (hjm h).elim)]; field_simp [hdiff]; ring

/-- Order-`λ¹` compatibility identity: `[Σ, C(A, Q, Q_x)] + [Q, B(A, Q)] - B(A, Q_x) = 0`. -/
theorem adCommutator_sigmaMat_laxC_add (A Q Qx : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.adCommutator sigmaMat (laxC A Q Qx) +
      Matrix.adCommutator Q (laxB A Q) - laxB A Qx = 0 := by
  ext j m; rw [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply, adCommutator_sigmaMat_apply]
  by_cases hjm : j = m
  · subst hjm
    rw [sub_self, zero_mul, zero_add, laxB_diag, sub_zero, Matrix.adCommutator_apply,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    fin_cases j <;> simp [Fin.sum_univ_three, laxB_apply] <;> ring
  · have hdiff : sigmaDiag j - sigmaDiag m ≠ 0 := sigmaDiag_sub_ne_zero hjm
    rw [laxC_offDiag _ _ _ hjm]; field_simp [hdiff]; ring

/-- Diagonal compatibility identity: `[Q, C(A, Q, Q_x)]_{jj} = laxCDiagDeriv A Q Q_x j`
when `Q` is off-diagonal. -/
theorem adCommutator_Q_laxC_diag {A Q Qx : Matrix (Fin 3) (Fin 3) ℂ} (hQ : IsOffDiag Q)
    (j : Fin 3) :
    Matrix.adCommutator Q (laxC A Q Qx) j j = laxCDiagDeriv A Q Qx j := by
  have hQ0 : Q 0 0 = 0 := hQ 0; have hQ1 : Q 1 1 = 0 := hQ 1; have hQ2 : Q 2 2 = 0 := hQ 2
  rw [Matrix.adCommutator_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  fin_cases j <;>
  · simp [Fin.sum_univ_three, laxC_apply, laxB_apply, laxCDiagDeriv_def,
      Matrix.adCommutator_apply, Matrix.mul_apply, hQ0, hQ1, hQ2]; ring

/-- Lax compatibility condition `Q_t - (i λ B_x + C_x) + [X(Q, λ), T(A, B, C, λ)] = 0`. -/
def IsLaxCompatibleAt (Q Qt A B Bx C Cx : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) : Prop :=
  Qt - ((Complex.I * lam) • Bx + Cx) + Matrix.adCommutator (laxX Q lam) (laxT A B C lam) = 0

theorem isLaxCompatibleAt_def (Q Qt A B Bx C Cx : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) :
    IsLaxCompatibleAt Q Qt A B Bx C Cx lam ↔ Qt - ((Complex.I * lam) • Bx + Cx) +
      Matrix.adCommutator (laxX Q lam) (laxT A B C lam) = 0 := Iff.rfl

@[simp] theorem isLaxCompatibleAt_iff {Q Qt A B Bx C Cx : Matrix (Fin 3) (Fin 3) ℂ} {lam : ℂ} :
    IsLaxCompatibleAt Q Qt A B Bx C Cx lam ↔ Qt - ((Complex.I * lam) • Bx + Cx) +
      Matrix.adCommutator (laxX Q lam) (laxT A B C lam) = 0 := Iff.rfl

private lemma adCommutator_add_left {ι R : Type*} [Fintype ι] [CommRing R] (A B X : Matrix ι ι R) :
    Matrix.adCommutator (A + B) X = Matrix.adCommutator A X + Matrix.adCommutator B X := by
  simp only [Matrix.adCommutator_apply, Matrix.add_mul, Matrix.mul_add]; abel

private lemma adCommutator_sub_left {ι R : Type*} [Fintype ι] [CommRing R] (A B X : Matrix ι ι R) :
    Matrix.adCommutator (A - B) X = Matrix.adCommutator A X - Matrix.adCommutator B X := by
  simp only [Matrix.adCommutator_apply, Matrix.sub_mul, Matrix.mul_sub]; abel

private lemma adCommutator_neg_left {ι R : Type*} [Fintype ι] [CommRing R] (A X : Matrix ι ι R) :
    Matrix.adCommutator (-A) X = -Matrix.adCommutator A X := by
  simp only [Matrix.adCommutator_apply, Matrix.neg_mul, Matrix.mul_neg]; abel

private lemma adCommutator_smul_left {ι R : Type*} [Fintype ι] [CommRing R] (c : R)
    (A X : Matrix ι ι R) : Matrix.adCommutator (c • A) X = c • Matrix.adCommutator A X := by
  simp only [Matrix.adCommutator_apply, Matrix.smul_mul, Matrix.mul_smul, smul_sub]

/-- When `A` is diagonal, `B = laxB A Q`, `B_x = laxB A Q_x`, and `C = laxC A Q Q_x`, the
compatibility residual is independent of `λ` and equals `Q_t - C_x + [Q, C]`. -/
theorem isLaxCompatibleAt_residual_eq {Q Qx Qt A Cx : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) (lam : ℂ) :
    Qt - ((Complex.I * lam) • laxB A Qx + Cx) +
        Matrix.adCommutator (laxX Q lam) (laxT A (laxB A Q) (laxC A Q Qx) lam) =
      Qt - Cx + Matrix.adCommutator Q (laxC A Q Qx) := by
  let B := laxB A Q; let Bx := laxB A Qx; let C := laxC A Q Qx; let z : ℂ := Complex.I * lam
  have hexp : Matrix.adCommutator (laxX Q lam) (laxT A B C lam) =
      z ^ 3 • Matrix.adCommutator sigmaMat A +
      z ^ 2 • (Matrix.adCommutator sigmaMat B + Matrix.adCommutator Q A) +
      z • (Matrix.adCommutator sigmaMat C + Matrix.adCommutator Q B) +
      Matrix.adCommutator Q C := by
    rw [laxX_def, laxT_def, adCommutator_add_left, adCommutator_smul_left, map_add, map_add,
      map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_add, smul_smul]
    have hzz : z * z ^ 2 = z ^ 3 := by ring
    have hz2 : z * z = z ^ 2 := by ring
    dsimp [z] at hzz hz2 ⊢; rw [hzz, hz2]; abel
  have h1 : Matrix.adCommutator sigmaMat C + Matrix.adCommutator Q B = Bx :=
    sub_eq_zero.mp (adCommutator_sigmaMat_laxC_add A Q Qx)
  rw [hexp, hA.adCommutator_sigmaMat, adCommutator_sigmaMat_laxB_add_adCommutator_self hA Q, h1,
    smul_zero, smul_zero, zero_add, zero_add]
  change Qt - (z • Bx + Cx) + (z • Bx + Matrix.adCommutator Q C) =
    Qt - Cx + Matrix.adCommutator Q C; abel

/-- Equivalence between `∀ λ, IsLaxCompatibleAt ...` and `Q_t = C_x - [Q, C]`. -/
theorem isLaxCompatibleAt_iff_evolution {Q Qx Qt A Cx : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) :
    (∀ lam : ℂ, IsLaxCompatibleAt Q Qt A (laxB A Q) (laxB A Qx) (laxC A Q Qx) Cx lam) ↔
      Qt = Cx - Matrix.adCommutator Q (laxC A Q Qx) := by
  simp only [isLaxCompatibleAt_iff, isLaxCompatibleAt_residual_eq hA]
  refine ⟨fun h ↦ ?_, fun h _ ↦ by rw [h]; abel⟩
  ext i j; have hij := congrFun (congrFun (h 0) i) j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply] at hij ⊢
  linear_combination hij

/-- Off-diagonal evolution equivalence: when `Q` and `Q_t` are off-diagonal and `C_x` matches
`laxCDiagDeriv` on the diagonal, compatibility reduces to the six off-diagonal entries. -/
theorem isLaxCompatibleAt_iff_offDiag_evolution {Q Qx Qt A Cx : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) (hQ : IsOffDiag Q) (hQt : IsOffDiag Qt)
    (hCx : ∀ j : Fin 3, Cx j j = laxCDiagDeriv A Q Qx j) :
    (∀ lam : ℂ, IsLaxCompatibleAt Q Qt A (laxB A Q) (laxB A Qx) (laxC A Q Qx) Cx lam) ↔
      ∀ i j : Fin 3, i ≠ j → Qt i j = (Cx - Matrix.adCommutator Q (laxC A Q Qx)) i j := by
  rw [isLaxCompatibleAt_iff_evolution hA]
  refine ⟨fun h i j _ ↦ by rw [h], fun h ↦ ?_⟩
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.sub_apply, hQt i, hCx i, adCommutator_Q_laxC_diag hQ i, sub_self]
  · exact h i j hij

end LaxOperators

/-! ### Linearized Operator and Theorem 2.1 -/

section Linearization

/-- Linearization of `laxC A Q Q_x` around `Q` in direction `(V, V_x)`. -/
noncomputable def linearizedC (A Q V Vx : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun j m ↦
    if j = m then -∑ k : Fin 3, (if k = j then 0 else
      ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * (V j k * Q k j + Q j k * V k j))
    else (laxB A Vx j m -
      (Matrix.adCommutator V (laxB A Q) j m + Matrix.adCommutator Q (laxB A V) j m)) /
      (sigmaDiag j - sigmaDiag m)

theorem linearizedC_def (A Q V Vx : Matrix (Fin 3) (Fin 3) ℂ) :
    linearizedC A Q V Vx = Matrix.of fun j m ↦
      if j = m then -∑ k : Fin 3, (if k = j then 0 else
        ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * (V j k * Q k j + Q j k * V k j))
      else (laxB A Vx j m -
        (Matrix.adCommutator V (laxB A Q) j m + Matrix.adCommutator Q (laxB A V) j m)) /
        (sigmaDiag j - sigmaDiag m) := by rfl

theorem linearizedC_apply (A Q V Vx : Matrix (Fin 3) (Fin 3) ℂ) (j m : Fin 3) :
    linearizedC A Q V Vx j m =
      if j = m then -∑ k : Fin 3, (if k = j then 0 else
        ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * (V j k * Q k j + Q j k * V k j))
      else (laxB A Vx j m -
        (Matrix.adCommutator V (laxB A Q) j m + Matrix.adCommutator Q (laxB A V) j m)) /
        (sigmaDiag j - sigmaDiag m) := by rfl

@[simp] theorem linearizedC_diag (A Q V Vx : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    linearizedC A Q V Vx j j = -∑ k : Fin 3, (if k = j then 0 else
      ((A j j - A k k) / (sigmaDiag j - sigmaDiag k) ^ 2) * (V j k * Q k j + Q j k * V k j)) := by
  simp [linearizedC_apply]

theorem linearizedC_offDiag (A Q V Vx : Matrix (Fin 3) (Fin 3) ℂ) {j m : Fin 3} (hjm : j ≠ m) :
    linearizedC A Q V Vx j m = (laxB A Vx j m -
      (Matrix.adCommutator V (laxB A Q) j m + Matrix.adCommutator Q (laxB A V) j m)) /
      (sigmaDiag j - sigmaDiag m) := by simp [linearizedC_apply, hjm]

/-- Linearized evolution operator `\mathcal{L}` around `(Q, C)`: `dC_x - [V, C] - [Q, dC]`. -/
def linearizedOp (Q C V dC dCx : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  dCx - Matrix.adCommutator V C - Matrix.adCommutator Q dC

theorem linearizedOp_def (Q C V dC dCx : Matrix (Fin 3) (Fin 3) ℂ) :
    linearizedOp Q C V dC dCx = dCx - Matrix.adCommutator V C - Matrix.adCommutator Q dC := by rfl

theorem linearizedOp_apply (Q C V dC dCx : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    linearizedOp Q C V dC dCx i j =
      dCx i j - Matrix.adCommutator V C i j - Matrix.adCommutator Q dC i j := by rfl

private lemma adCommutator_jacobi {ι R : Type*} [Fintype ι] [CommRing R] (A B C : Matrix ι ι R) :
    Matrix.adCommutator A (Matrix.adCommutator B C) =
      Matrix.adCommutator (Matrix.adCommutator A B) C +
        Matrix.adCommutator B (Matrix.adCommutator A C) := by
  simp only [Matrix.adCommutator_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]; abel

private lemma adCommutator_skew {ι R : Type*} [Fintype ι] [CommRing R] (A B : Matrix ι ι R) :
    Matrix.adCommutator A B = -Matrix.adCommutator B A := by
  simp only [Matrix.adCommutator_apply, neg_sub]

private lemma adCommutator_eq_sigmaMat_laxB {A : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) (Q : Matrix (Fin 3) (Fin 3) ℂ) :
    Matrix.adCommutator A Q = Matrix.adCommutator sigmaMat (laxB A Q) := by
  have h0 := adCommutator_sigmaMat_laxB_add_adCommutator_self hA Q
  rw [adCommutator_skew Q A] at h0
  calc Matrix.adCommutator A Q
      = Matrix.adCommutator sigmaMat (laxB A Q) -
          (Matrix.adCommutator sigmaMat (laxB A Q) + (-Matrix.adCommutator A Q)) := by abel
    _ = Matrix.adCommutator sigmaMat (laxB A Q) := by rw [h0, sub_zero]

/-- Algebraic core identity for the linearized `C`-operator on `F = [Σ, G]`,
`F_x = [Σ, [X(Q, λ), G]]`: `linearizedC A Q F F_x = i λ [A, G] + [B(A, Q), G]`. -/
theorem linearizedC_adCommutator_sigmaMat {A Q G : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) (lam : ℂ) :
    linearizedC A Q (Matrix.adCommutator sigmaMat G)
        (Matrix.adCommutator sigmaMat (Matrix.adCommutator (laxX Q lam) G)) =
      (Complex.I * lam) • Matrix.adCommutator A G + Matrix.adCommutator (laxB A Q) G := by
  let F := Matrix.adCommutator sigmaMat G; let Gx := Matrix.adCommutator (laxX Q lam) G
  let Fx := Matrix.adCommutator sigmaMat Gx; let B := laxB A Q
  change linearizedC A Q F Fx =
    (Complex.I * lam) • Matrix.adCommutator A G + Matrix.adCommutator B G
  ext j m; by_cases hjm : j = m
  · subst hjm
    rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hA.adCommutator_diag G j, mul_zero,
      zero_add, linearizedC_diag, Matrix.adCommutator_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.mul_apply]
    fin_cases j <;>
    · simp only [Fin.isValue, Fin.sum_univ_three, F, B, adCommutator_sigmaMat_apply, laxB_apply]
      norm_num; ring
  · have hdiff : sigmaDiag j - sigmaDiag m ≠ 0 := sigmaDiag_sub_ne_zero hjm
    have hRHS_comm : Matrix.adCommutator sigmaMat
        ((Complex.I * lam) • Matrix.adCommutator A G + Matrix.adCommutator B G) =
        laxB A Fx - (Matrix.adCommutator F B + Matrix.adCommutator Q (laxB A F)) := by
      have hGx : Gx = (Complex.I * lam) • F + Matrix.adCommutator Q G := by
        dsimp [Gx, F]; rw [laxX_def, adCommutator_add_left, adCommutator_smul_left]
      rw [laxB_adCommutator_sigmaMat hA G, laxB_adCommutator_sigmaMat hA Gx, hGx,
        map_add, map_smul, map_add, map_smul, adCommutator_jacobi A Q G,
        adCommutator_eq_sigmaMat_laxB hA Q, adCommutator_jacobi sigmaMat A G,
        hA.adCommutator_sigmaMat, Matrix.adCommutator_zero_left, zero_add,
        adCommutator_jacobi sigmaMat B G, adCommutator_skew F B]
      change (Complex.I * lam) • Matrix.adCommutator A F +
          (Matrix.adCommutator (Matrix.adCommutator sigmaMat B) G + Matrix.adCommutator B F) =
        ((Complex.I * lam) • Matrix.adCommutator A F +
          (Matrix.adCommutator (Matrix.adCommutator sigmaMat B) G +
            Matrix.adCommutator Q (Matrix.adCommutator A G))) -
          (-Matrix.adCommutator B F + Matrix.adCommutator Q (Matrix.adCommutator A G))
      abel
    have hentry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M j m) hRHS_comm
    rw [adCommutator_sigmaMat_apply, Matrix.sub_apply, Matrix.add_apply] at hentry
    rw [linearizedC_offDiag _ _ _ _ hjm]
    change (laxB A Fx j m - (F.adCommutator B + Q.adCommutator (laxB A F)) j m) /
        (sigmaDiag j - sigmaDiag m) =
      ((Complex.I * lam) • A.adCommutator G + B.adCommutator G) j m
    rw [← hentry, Matrix.add_apply]; field_simp [hdiff]

/-- Algebraic core of `\label{th:1}`: `[Σ, [T, G]] = linearizedOp Q C F dC dC_x`. -/
theorem theorem_one_algebraic {A Q Qx G : Matrix (Fin 3) (Fin 3) ℂ}
    (hA : IsDiagMatrix A) (lam : ℂ) :
    let B := laxB A Q; let Bx := laxB A Qx; let C := laxC A Q Qx
    let Gx := Matrix.adCommutator (laxX Q lam) G
    let Gt := Matrix.adCommutator (laxT A B C lam) G
    let F := Matrix.adCommutator sigmaMat G
    let Fx := Matrix.adCommutator sigmaMat Gx
    let Ft := Matrix.adCommutator sigmaMat Gt
    let dC := linearizedC A Q F Fx
    let dCx := (Complex.I * lam) • Matrix.adCommutator A Gx +
      Matrix.adCommutator Bx G + Matrix.adCommutator B Gx
    Ft = linearizedOp Q C F dC dCx := by
  intro B Bx C Gx Gt F Fx Ft dC dCx
  have hdC : dC = (Complex.I * lam) • Matrix.adCommutator A G + Matrix.adCommutator B G :=
    linearizedC_adCommutator_sigmaMat hA lam
  have hGx : Gx = (Complex.I * lam) • F + Matrix.adCommutator Q G := by
    dsimp [Gx, F]; rw [laxX_def, adCommutator_add_left, adCommutator_smul_left]
  have hBx : Bx - Matrix.adCommutator Q B = Matrix.adCommutator sigmaMat C := by
    have h0 := adCommutator_sigmaMat_laxC_add A Q Qx
    calc Bx - Matrix.adCommutator Q B
        = Matrix.adCommutator sigmaMat C -
            (Matrix.adCommutator sigmaMat C + Matrix.adCommutator Q B - Bx) := by abel
      _ = Matrix.adCommutator sigmaMat C := by rw [h0, sub_zero]
  have hLHS : Ft = (Complex.I * lam) ^ 2 • Matrix.adCommutator sigmaMat (Matrix.adCommutator A G) +
      (Complex.I * lam) • Matrix.adCommutator sigmaMat (Matrix.adCommutator B G) +
      Matrix.adCommutator sigmaMat (Matrix.adCommutator C G) := by
    dsimp [Ft, Gt]
    rw [laxT_def, adCommutator_add_left, adCommutator_add_left, adCommutator_smul_left,
      adCommutator_smul_left, map_add, map_add, map_smul, map_smul]
  have hSA : Matrix.adCommutator sigmaMat (Matrix.adCommutator A G) = Matrix.adCommutator A F := by
    rw [adCommutator_jacobi sigmaMat A G, hA.adCommutator_sigmaMat, Matrix.adCommutator_zero_left,
      zero_add]
  have hz2 : (Complex.I * lam) * (Complex.I * lam) = (Complex.I * lam) ^ 2 := by ring
  rw [linearizedOp_def, hdC]; dsimp [dCx]; rw [hGx]
  simp only [map_add, map_smul, smul_add, smul_smul, hz2]
  rw [adCommutator_jacobi A Q G, adCommutator_eq_sigmaMat_laxB hA Q,
    adCommutator_jacobi B Q G, adCommutator_skew B Q, adCommutator_neg_left,
    adCommutator_skew F C, hLHS, hSA, adCommutator_jacobi sigmaMat B G,
    adCommutator_jacobi sigmaMat C G, ← hBx, adCommutator_sub_left]
  dsimp [B, F]; simp only [smul_add]; abel

private lemma hasEntryDerivAt_smul_complex {m n : Type*} {A : ℝ → Matrix m n ℂ}
    {A' : Matrix m n ℂ} {x : ℝ} (z : ℂ) (hA : Matrix.HasEntryDerivAt A A' x) :
    Matrix.HasEntryDerivAt (fun s ↦ z • A s) (z • A') x :=
  Matrix.hasEntryDerivAt_iff.mpr fun i j ↦ (hA.apply i j).const_mul z

private lemma hasEntryDerivAt_congr_of_eventuallyEq {m n : Type*} {A B : ℝ → Matrix m n ℂ}
    {A' : Matrix m n ℂ} {x : ℝ} (hA : Matrix.HasEntryDerivAt A A' x)
    (heq : ∀ᶠ s in 𝓝 x, B s = A s) : Matrix.HasEntryDerivAt B A' x :=
  Matrix.hasEntryDerivAt_iff.mpr fun i j ↦
    (hA.apply i j).congr_of_eventuallyEq (heq.mono fun _ hs ↦ congrFun (congrFun hs i) j)

private lemma hasEntryDerivAt_adCommutator {ι : Type*} [Fintype ι]
    {A B : ℝ → Matrix ι ι ℂ} {A' B' : Matrix ι ι ℂ} {x : ℝ}
    (hA : Matrix.HasEntryDerivAt A A' x) (hB : Matrix.HasEntryDerivAt B B' x) :
    Matrix.HasEntryDerivAt (fun s ↦ Matrix.adCommutator (A s) (B s))
      (Matrix.adCommutator A' (B x) + Matrix.adCommutator (A x) B') x := by
  have hmul := (hA.mul hB).sub (hB.mul hA); simp_rw [← Matrix.adCommutator_apply] at hmul
  refine hmul.congr_deriv ?_; simp only [Matrix.adCommutator_apply]; abel

private lemma hasEntryDerivAt_laxB {A : Matrix (Fin 3) (Fin 3) ℂ}
    {Q : ℝ → Matrix (Fin 3) (Fin 3) ℂ} {Q' : Matrix (Fin 3) (Fin 3) ℂ} {x : ℝ}
    (hQ : Matrix.HasEntryDerivAt Q Q' x) :
    Matrix.HasEntryDerivAt (fun s ↦ laxB A (Q s)) (laxB A Q') x := by
  refine Matrix.hasEntryDerivAt_iff.mpr fun j m ↦ ?_
  by_cases hjm : j = m
  · subst hjm; simpa [laxB_diag] using hasDerivAt_const x (0 : ℂ)
  · simp only [laxB_apply, ite_eq_right_iff.mpr (fun h ↦ (hjm h).elim)]
    exact (hQ.apply j m).const_mul ((A j j - A m m) / (sigmaDiag j - sigmaDiag m))

private lemma hasEntryDerivAt_inv_of_det_ne_zero {Psi : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {Psi' : Matrix (Fin 3) (Fin 3) ℂ} {x : ℝ}
    (hPsi : Matrix.HasEntryDerivAt Psi Psi' x) (hdet : (Psi x).det ≠ 0) :
    Matrix.HasEntryDerivAt (fun s ↦ (Psi s)⁻¹) (-(Psi x)⁻¹ * Psi' * (Psi x)⁻¹) x := by
  have hdiff : ∀ i j, DifferentiableAt ℝ (fun s ↦ Psi s i j) x :=
    fun i j ↦ (hPsi.apply i j).differentiableAt
  have hdet_diff : DifferentiableAt ℝ (fun s ↦ (Psi s).det) x := by
    simp_rw [Matrix.det_fin_three]; fun_prop (disch := exact hdiff _ _)
  have hadj_diff : ∀ i j, DifferentiableAt ℝ (fun s ↦ (Psi s).adjugate i j) x := fun i j ↦ by
    have hrow : ∀ r c, DifferentiableAt ℝ
        (fun s ↦ (Psi s).updateRow j (Pi.single i (1 : ℂ)) r c) x := fun r c ↦ by
      by_cases hr : r = j
      · subst hr; simp only [Matrix.updateRow_self]; exact differentiableAt_const _
      · simp only [Matrix.updateRow_ne hr]; exact hdiff r c
    simp_rw [Matrix.adjugate_apply, Matrix.det_fin_three]; fun_prop (disch := exact hrow _ _)
  have hinv_diff : ∀ i j, DifferentiableAt ℝ (fun s ↦ (Psi s)⁻¹ i j) x := fun i j ↦ by
    have hinv_eq : (fun s ↦ (Psi s)⁻¹ i j) =
        (fun s ↦ (Psi s).det⁻¹ * (Psi s).adjugate i j) := by
      ext s; rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [hinv_eq]; exact (hdet_diff.inv hdet).mul (hadj_diff i j)
  let Inv' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ deriv (fun s ↦ (Psi s)⁻¹ i j) x
  have hInv' : Matrix.HasEntryDerivAt (fun s ↦ (Psi s)⁻¹) Inv' x :=
    Matrix.hasEntryDerivAt_iff.mpr fun i j ↦ (hinv_diff i j).hasDerivAt
  have hprod_one : ∀ᶠ s in 𝓝 x, Psi s * (Psi s)⁻¹ = 1 :=
    (hdet_diff.continuousAt.eventually_ne hdet).mono fun s hs ↦
      Matrix.mul_nonsing_inv (Psi s) (IsUnit.mk0 _ hs)
  have hprod_deriv : Matrix.HasEntryDerivAt (fun s ↦ Psi s * (Psi s)⁻¹) 0 x :=
    hasEntryDerivAt_congr_of_eventuallyEq (Matrix.HasEntryDerivAt.const 1 x) hprod_one
  have heq0 : Psi' * (Psi x)⁻¹ + Psi x * Inv' = 0 := by
    ext i j; exact ((hPsi.mul hInv').apply i j).unique (hprod_deriv.apply i j)
  have hInv'_eq : Inv' = -(Psi x)⁻¹ * Psi' * (Psi x)⁻¹ := by
    have h1 : (Psi x)⁻¹ * (Psi' * (Psi x)⁻¹ + Psi x * Inv') = 0 := by rw [heq0, Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc ((Psi x)⁻¹), ← Matrix.mul_assoc ((Psi x)⁻¹),
      Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ hdet), Matrix.one_mul] at h1
    simpa only [Matrix.neg_mul] using add_eq_zero_iff_eq_neg'.mp h1
  exact hInv'.congr_deriv hInv'_eq

private lemma hasEntryDerivAt_conj_of_ode {Psi : ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {C M : Matrix (Fin 3) (Fin 3) ℂ} {x : ℝ}
    (hPsi : Matrix.HasEntryDerivAt Psi (C * Psi x) x) (hdet : (Psi x).det ≠ 0) :
    Matrix.HasEntryDerivAt (fun s ↦ Psi s * M * (Psi s)⁻¹)
      (Matrix.adCommutator C (Psi x * M * (Psi x)⁻¹)) x := by
  have hmul := (hPsi.mul (Matrix.HasEntryDerivAt.const M x)).mul
    (hasEntryDerivAt_inv_of_det_ne_zero hPsi hdet)
  refine hmul.congr_deriv ?_; rw [Matrix.mul_zero, add_zero, Matrix.adCommutator_apply]
  calc C * Psi x * M * (Psi x)⁻¹ + Psi x * M * (-(Psi x)⁻¹ * (C * Psi x) * (Psi x)⁻¹)
      = C * (Psi x * M * (Psi x)⁻¹) -
          (Psi x * M * (Psi x)⁻¹) * C * (Psi x * (Psi x)⁻¹) := by
        simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc, sub_eq_add_neg]
    _ = C * (Psi x * M * (Psi x)⁻¹) - (Psi x * M * (Psi x)⁻¹) * C := by
        rw [Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ hdet), Matrix.mul_one]

/-- The matrix eigenmode `F = [Σ, Ψ M Ψ⁻¹]` associated to a matrix `Ψ` and constant `M`. -/
noncomputable def eigenmodeF (Psi M : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.adCommutator sigmaMat (Psi * M * Psi⁻¹)

theorem eigenmodeF_def (Psi M : Matrix (Fin 3) (Fin 3) ℂ) :
    eigenmodeF Psi M = Matrix.adCommutator sigmaMat (Psi * M * Psi⁻¹) := by rfl

theorem eigenmodeF_apply (Psi M : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    eigenmodeF Psi M i j = Matrix.adCommutator sigmaMat (Psi * M * Psi⁻¹) i j := by rfl

theorem isOffDiag_eigenmodeF (Psi M : Matrix (Fin 3) (Fin 3) ℂ) :
    IsOffDiag (eigenmodeF Psi M) := isOffDiag_adCommutator_sigmaMat _

/-- Linearization eigenmode theorem: if `Ψ(x, t, λ)` is an invertible solution
of `Ψ_x = X(Q, λ) Ψ`, `Ψ_t = T(A, B(Q), C(Q, Q_x), λ) Ψ` with `A` diagonal and `Q` differentiable
in `x`, then `F(x, t, λ) = [Σ, Ψ M Ψ⁻¹]` is off-diagonal and solves the linearized equation
`F_t = \mathcal{L}(F)`. -/
theorem theorem_one_F_solves_linearized
    {A : Matrix (Fin 3) (Fin 3) ℂ} (hA : IsDiagMatrix A)
    {Q Qx : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    {Psi : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ}
    (M : Matrix (Fin 3) (Fin 3) ℂ) (lam : ℂ) (x t : ℝ)
    (hQ_deriv : Matrix.HasEntryDerivAt (fun s ↦ Q s t) (Qx x t) x)
    (hPsi_x : ∀ᶠ s in 𝓝 x,
      Matrix.HasEntryDerivAt (fun u ↦ Psi u t) (laxX (Q s t) lam * Psi s t) s)
    (hPsi_t : Matrix.HasEntryDerivAt (fun u ↦ Psi x u)
      (laxT A (laxB A (Q x t)) (laxC A (Q x t) (Qx x t)) lam * Psi x t) t)
    (hdet : (Psi x t).det ≠ 0) :
    let F : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s u ↦ eigenmodeF (Psi s u) M
    IsOffDiag (F x t) ∧
    ∃ (Fx : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (dCx Ft : Matrix (Fin 3) (Fin 3) ℂ),
      (∀ᶠ s in 𝓝 x, Matrix.HasEntryDerivAt (fun u ↦ F u t) (Fx s) s) ∧
      Matrix.HasEntryDerivAt (fun s ↦ linearizedC A (Q s t) (F s t) (Fx s)) dCx x ∧
      Matrix.HasEntryDerivAt (fun u ↦ F x u) Ft t ∧
      Ft = linearizedOp (Q x t) (laxC A (Q x t) (Qx x t)) (F x t)
        (linearizedC A (Q x t) (F x t) (Fx x)) dCx := by
  intro F
  let G : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s u ↦ Psi s u * M * (Psi s u)⁻¹
  let Gx : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s ↦ Matrix.adCommutator (laxX (Q s t) lam) (G s t)
  let Fx : ℝ → Matrix (Fin 3) (Fin 3) ℂ := fun s ↦ Matrix.adCommutator sigmaMat (Gx s)
  let Gt : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.adCommutator (laxT A (laxB A (Q x t)) (laxC A (Q x t) (Qx x t)) lam) (G x t)
  let Ft : Matrix (Fin 3) (Fin 3) ℂ := Matrix.adCommutator sigmaMat Gt
  let dCx : Matrix (Fin 3) (Fin 3) ℂ := (Complex.I * lam) • Matrix.adCommutator A (Gx x) +
    Matrix.adCommutator (laxB A (Qx x t)) (G x t) + Matrix.adCommutator (laxB A (Q x t)) (Gx x)
  have hdet_nhds : ∀ᶠ s in 𝓝 x, (Psi s t).det ≠ 0 := by
    have hdiff : ∀ i j, DifferentiableAt ℝ (fun s ↦ Psi s t i j) x :=
      fun i j ↦ (hPsi_x.self_of_nhds.apply i j).differentiableAt
    have hdet_diff : DifferentiableAt ℝ (fun s ↦ (Psi s t).det) x := by
      simp_rw [Matrix.det_fin_three]; fun_prop (disch := exact hdiff _ _)
    exact hdet_diff.continuousAt.eventually_ne hdet
  have hGx_nhds : ∀ᶠ s in 𝓝 x, Matrix.HasEntryDerivAt (fun u ↦ G u t) (Gx s) s :=
    (hPsi_x.and hdet_nhds).mono fun s ⟨hs, hsdet⟩ ↦ hasEntryDerivAt_conj_of_ode hs hsdet
  have hFx_nhds : ∀ᶠ s in 𝓝 x, Matrix.HasEntryDerivAt (fun u ↦ F u t) (Fx s) s :=
    hGx_nhds.mono fun s hs ↦
      (hasEntryDerivAt_adCommutator (Matrix.HasEntryDerivAt.const sigmaMat s) hs).congr_deriv
        (by rw [Matrix.adCommutator_zero_left, zero_add])
  have hG_x : Matrix.HasEntryDerivAt (fun s ↦ G s t) (Gx x) x := hGx_nhds.self_of_nhds
  have hdC_rhs_deriv : Matrix.HasEntryDerivAt (fun s ↦ (Complex.I * lam) •
      Matrix.adCommutator A (G s t) + Matrix.adCommutator (laxB A (Q s t)) (G s t)) dCx x := by
    have h1 := hasEntryDerivAt_smul_complex (Complex.I * lam)
      (hasEntryDerivAt_adCommutator (Matrix.HasEntryDerivAt.const A x) hG_x)
    have h2 := hasEntryDerivAt_adCommutator (hasEntryDerivAt_laxB (A := A) hQ_deriv) hG_x
    refine (h1.add h2).congr_deriv ?_; rw [Matrix.adCommutator_zero_left, zero_add]
    dsimp [dCx]; abel
  have hdC_deriv : Matrix.HasEntryDerivAt (fun s ↦ linearizedC A (Q s t) (F s t) (Fx s)) dCx x :=
    hasEntryDerivAt_congr_of_eventuallyEq hdC_rhs_deriv (Filter.Eventually.of_forall fun s ↦ by
      dsimp [F, Fx, Gx, G]; rw [eigenmodeF_def]; exact linearizedC_adCommutator_sigmaMat hA lam)
  have hF_t : Matrix.HasEntryDerivAt (fun u ↦ F x u) Ft t :=
    (hasEntryDerivAt_adCommutator (Matrix.HasEntryDerivAt.const sigmaMat t)
      (hasEntryDerivAt_conj_of_ode hPsi_t hdet)).congr_deriv
        (by rw [Matrix.adCommutator_zero_left, zero_add])
  exact ⟨isOffDiag_eigenmodeF _ _, Fx, dCx, Ft, hFx_nhds, hdC_deriv, hF_t,
    theorem_one_algebraic (Qx := Qx x t) (G := G x t) hA lam⟩

end Linearization

/-! ### Adjugate and Cross-Product Eigenmode Representation `(15)-(18)` -/

section Eigenmodes

/-- The `j`-th column vector `ψ^{(j)}` of a `3×3` matrix `Ψ`. -/
def colVec (Psi : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) : Fin 3 → ℂ := fun i ↦ Psi i j

theorem colVec_def (Psi : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    colVec Psi j = fun i ↦ Psi i j := by rfl

@[simp] theorem colVec_apply (Psi : Matrix (Fin 3) (Fin 3) ℂ) (j i : Fin 3) :
    colVec Psi j i = Psi i j := by rfl

/-- Off-diagonal basis matrix `M^{(jm)}_{ab} = δ_{ja} δ_{mb}`. -/
def basisMat (j m : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ := Matrix.single j m 1

theorem basisMat_def (j m : Fin 3) : basisMat j m = Matrix.single j m 1 := by rfl

@[simp] theorem basisMat_apply (j m a b : Fin 3) :
    basisMat j m a b = if j = a ∧ m = b then 1 else 0 := by rfl

/-- Permutation parity `ε_{jnm}` (`+1` for cyclic permutations of `(0, 1, 2)`, `-1` for odd
permutations, and `0` when indices repeat). -/
def permParity (j n m : Fin 3) : ℂ :=
  if n = j + 1 ∧ m = j + 2 then 1 else if n = j + 2 ∧ m = j + 1 then -1 else 0

theorem permParity_def (j n m : Fin 3) : permParity j n m =
    if n = j + 1 ∧ m = j + 2 then 1 else if n = j + 2 ∧ m = j + 1 then -1 else 0 := by rfl

theorem permParity_cyclic {j n m : Fin 3} (hn : n = j + 1) (hm : m = j + 2) :
    permParity j n m = 1 := by simp [permParity_def, hn, hm]

theorem permParity_anticyclic {j n m : Fin 3} (hn : n = j + 2) (hm : m = j + 1) :
    permParity j n m = -1 := by fin_cases j <;> simp [permParity_def, hn, hm]

/-- Determinant of a `3×3` matrix as the triple product `ψ^{(0)} · (ψ^{(1)} × ψ^{(2)})`. -/
theorem det_eq_dotProduct_crossProduct (Psi : Matrix (Fin 3) (Fin 3) ℂ) :
    Psi.det = colVec Psi 0 ⬝ᵥ (colVec Psi 1 ⨯₃ colVec Psi 2) := by
  rw [Matrix.det_fin_three, cross_apply, dotProduct, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, colVec_apply]; ring

/-- When `det Ψ = 1`, `Ψ⁻¹ = Ψ^A`. -/
theorem inv_eq_adjugate_of_det_eq_one {Psi : Matrix (Fin 3) (Fin 3) ℂ} (hdet : Psi.det = 1) :
    Psi⁻¹ = Psi.adjugate := by rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]

/-- Row `j` of the adjugate matrix `Ψ^A` equals `ψ^{(j+1)} × ψ^{(j+2)}`. -/
theorem adjugate_apply_eq_crossProduct (Psi : Matrix (Fin 3) (Fin 3) ℂ) (j b : Fin 3) :
    Psi.adjugate j b = (colVec Psi (j + 1) ⨯₃ colVec Psi (j + 2)) b := by
  rw [Matrix.adjugate_fin_three, cross_apply]
  fin_cases j <;> fin_cases b <;> simp <;> ring

/-- When `det Ψ = 1`, row `j` of `Ψ⁻¹` equals `ψ^{(j+1)} × ψ^{(j+2)}`. -/
theorem inv_apply_eq_crossProduct {Psi : Matrix (Fin 3) (Fin 3) ℂ} (hdet : Psi.det = 1)
    (j b : Fin 3) : Psi⁻¹ j b = (colVec Psi (j + 1) ⨯₃ colVec Psi (j + 2)) b := by
  rw [inv_eq_adjugate_of_det_eq_one hdet, adjugate_apply_eq_crossProduct]

/-- Basis eigenmode identity `\label{eigenF}`:
`Ψ M^{(jm)} Ψ^A = ε_{jnm} ψ^{(j)} (ψ^{(j)} × ψ^{(n)})^T`. -/
theorem mul_basisMat_adjugate_eq (Psi : Matrix (Fin 3) (Fin 3) ℂ) {j n m : Fin 3}
    (hjm : j ≠ m) (hnj : n ≠ j) (hnm : n ≠ m) :
    Psi * basisMat j m * Psi.adjugate =
      permParity j n m • Matrix.vecMulVec (colVec Psi j) (colVec Psi j ⨯₃ colVec Psi n) := by
  ext a b
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, colVec_apply]
  have hPB : ∀ k : Fin 3, (Psi * basisMat j m) a k = if k = m then Psi a j else 0 := by
    intro k; rw [Matrix.mul_apply]
    by_cases hkm : k = m
    · subst hkm; rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), Finset.sum_eq_single j]
      · simp
      · intro r _ hrj; simp [hrj.symm]
      · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hkm h).elim]
      exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hkm]
  simp_rw [hPB, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_univ m)).elim,
    adjugate_apply_eq_crossProduct]
  fin_cases j <;> fin_cases m <;> fin_cases n <;>
    first | exact absurd rfl hjm | exact absurd rfl hnj | exact absurd rfl hnm |
      (fin_cases b <;> simp [permParity_def, cross_apply] <;> ring)

/-- Six basis eigenfunctions `\label{eigenFF}`:
`F^{(jm)} = ε_{jnm} [Σ, ψ^{(j)} (ψ^{(j)} × ψ^{(n)})^T]` when `det Ψ = 1`. -/
theorem eigenmodeF_basisMat_eq {Psi : Matrix (Fin 3) (Fin 3) ℂ} (hdet : Psi.det = 1)
    {j n m : Fin 3} (hjm : j ≠ m) (hnj : n ≠ j) (hnm : n ≠ m) :
    eigenmodeF Psi (basisMat j m) = permParity j n m • Matrix.adCommutator sigmaMat
        (Matrix.vecMulVec (colVec Psi j) (colVec Psi j ⨯₃ colVec Psi n)) := by
  rw [eigenmodeF_def, inv_eq_adjugate_of_det_eq_one hdet,
    mul_basisMat_adjugate_eq Psi hjm hnj hnm, map_smul]

end Eigenmodes

end Papers.arxiv_2109_04296
