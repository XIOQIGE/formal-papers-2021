module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Sanda Lefteriu, "An
   efficient, memory-saving approach for the Loewner framework", arXiv:2103.07146 (v1),
   https://arxiv.org/abs/2103.07146. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cauchy
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import PaperLib.NumericalAnalysis.ModelReduction.RationalKrylov

/-!
# Core Definitions for the Loewner Framework (`arXiv:2103.07146v1`)

Core definitions and definitional/entrywise API for Palitta and Lefteriu
(*An efficient, memory-saving approach for the Loewner framework*, `arXiv:2103.07146v1`,
`main.tex`), strictly inside `namespace Papers.arxiv_2103_07146`:

* Cauchy difference, Loewner, and shifted Loewner matrices (`cauchyDiffMatrix`, `loewnerMatrix`,
  `shiftedLoewnerMatrix`).
* Complex-conjugate frequency partitions (`pairPerm`, `halfHalfRightFreq`, `halfHalfLeftFreq`,
  `oddEvenRightFreq`, `oddEvenLeftFreq`) and tangential evaluation blocks (`rightTangentialVal`,
  `leftTangentialVal`).
* Full and projected descriptor transfer functions (`loewnerTransfer`, `reducedLoewnerTransfer`).
-/

public section

namespace Papers.arxiv_2103_07146

open scoped Matrix

section Matrices

variable {ι ι' κ_q κ_p K : Type*} [Field K]

/-- The Cauchy difference matrix with `(h, k)`-entry `(mu h - lam k)⁻¹`. -/
def cauchyDiffMatrix (mu : ι → K) (lam : ι' → K) : Matrix ι ι' K :=
  Matrix.of fun h k ↦ (mu h - lam k)⁻¹

/-- Definitional expansion of `cauchyDiffMatrix`. -/
theorem cauchyDiffMatrix_def (mu : ι → K) (lam : ι' → K) :
    cauchyDiffMatrix mu lam = Matrix.of fun h k ↦ (mu h - lam k)⁻¹ := by rfl

@[simp, grind =] theorem cauchyDiffMatrix_apply (mu : ι → K) (lam : ι' → K) (h : ι) (k : ι') :
    cauchyDiffMatrix mu lam h k = (mu h - lam k)⁻¹ := by rfl

variable [Fintype κ_q] [Fintype κ_p]

/-- The Loewner matrix with `(h, k)`-entry `((V * R) h k - (L * W) h k) / (mu h - lam k)`. -/
def loewnerMatrix (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) : Matrix ι ι' K :=
  Matrix.of fun h k ↦ ((V * R) h k - (L * W) h k) / (mu h - lam k)

/-- Definitional expansion of `loewnerMatrix`. -/
theorem loewnerMatrix_def (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    loewnerMatrix mu lam V R L W =
      Matrix.of fun h k ↦ ((V * R) h k - (L * W) h k) / (mu h - lam k) := by rfl

@[simp, grind =] theorem loewnerMatrix_apply (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) (h : ι) (k : ι') :
    loewnerMatrix mu lam V R L W h k = ((V * R) h k - (L * W) h k) / (mu h - lam k) := by rfl

/-- The shifted Loewner matrix with `(h, k)`-entry
`(mu h * (V * R) h k - lam k * (L * W) h k) / (mu h - lam k)`. -/
def shiftedLoewnerMatrix (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K)
    (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) : Matrix ι ι' K :=
  Matrix.of fun h k ↦ (mu h * (V * R) h k - lam k * (L * W) h k) / (mu h - lam k)

/-- Definitional expansion of `shiftedLoewnerMatrix`. -/
theorem shiftedLoewnerMatrix_def (mu : ι → K) (lam : ι' → K) (V : Matrix ι κ_q K)
    (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K) :
    shiftedLoewnerMatrix mu lam V R L W =
      Matrix.of fun h k ↦ (mu h * (V * R) h k - lam k * (L * W) h k) / (mu h - lam k) := by rfl

@[simp, grind =] theorem shiftedLoewnerMatrix_apply (mu : ι → K) (lam : ι' → K)
    (V : Matrix ι κ_q K) (R : Matrix κ_q ι' K) (L : Matrix ι κ_p K) (W : Matrix κ_p ι' K)
    (h : ι) (k : ι') :
    shiftedLoewnerMatrix mu lam V R L W h k =
      (mu h * (V * R) h k - lam k * (L * W) h k) / (mu h - lam k) := by rfl

end Matrices

section FrequencyPartitions

/-- The fixed-point-free conjugate-pair swap permutation on `Fin (2 * m)`, exchanging `2 * r` and
`2 * r + 1` for every `0 ≤ r < m`. -/
def pairPerm (m : ℕ) : Equiv.Perm (Fin (2 * m)) where
  toFun i := ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
  invFun i := ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩
  left_inv i := by ext; dsimp; split_ifs <;> omega
  right_inv i := by ext; dsimp; split_ifs <;> omega

/-- Definitional formula for `pairPerm`. -/
theorem pairPerm_def (m : ℕ) (i : Fin (2 * m)) :
    pairPerm m i = ⟨if i.1 % 2 = 0 then i.1 + 1 else i.1 - 1, by split_ifs <;> omega⟩ := by rfl

@[simp] theorem pairPerm_symm (m : ℕ) : (pairPerm m).symm = pairPerm m := by rfl

/-- Right complex-conjugate sample frequencies `λ` for the `Half&Half` partition on `Fin (2 * m)`,
mapping `2 * r ↦ I * ω r` and `2 * r + 1 ↦ -I * ω r` for `0 ≤ r < m`. -/
noncomputable def halfHalfRightFreq {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) : ℂ :=
  (if k.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨k.1 / 2, by omega⟩

/-- Definitional formula for `halfHalfRightFreq`. -/
theorem halfHalfRightFreq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    halfHalfRightFreq ω k =
      (if k.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨k.1 / 2, by omega⟩ := by rfl

/-- Left complex-conjugate sample frequencies `μ` for the `Half&Half` partition on `Fin (2 * m)`,
mapping `2 * r ↦ I * ω (m + r)` and `2 * r + 1 ↦ -I * ω (m + r)` for `0 ≤ r < m`. -/
noncomputable def halfHalfLeftFreq {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) : ℂ :=
  (if h.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨m + h.1 / 2, by omega⟩

/-- Definitional formula for `halfHalfLeftFreq`. -/
theorem halfHalfLeftFreq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    halfHalfLeftFreq ω h =
      (if h.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨m + h.1 / 2, by omega⟩ := by rfl

/-- Right complex-conjugate sample frequencies `λ` for the `Odd&Even` partition on `Fin (2 * m)`,
mapping `2 * r ↦ I * ω (2 * r)` and `2 * r + 1 ↦ -I * ω (2 * r)` for `0 ≤ r < m`. -/
noncomputable def oddEvenRightFreq {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) : ℂ :=
  (if k.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨2 * (k.1 / 2), by omega⟩

/-- Definitional formula for `oddEvenRightFreq`. -/
theorem oddEvenRightFreq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (k : Fin (2 * m)) :
    oddEvenRightFreq ω k =
      (if k.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨2 * (k.1 / 2), by omega⟩ := by rfl

/-- Left complex-conjugate sample frequencies `μ` for the `Odd&Even` partition on `Fin (2 * m)`,
mapping `2 * r ↦ I * ω (2 * r + 1)` and `2 * r + 1 ↦ -I * ω (2 * r + 1)` for `0 ≤ r < m`. -/
noncomputable def oddEvenLeftFreq {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) : ℂ :=
  (if h.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨2 * (h.1 / 2) + 1, by omega⟩

/-- Definitional formula for `oddEvenLeftFreq`. -/
theorem oddEvenLeftFreq_def {m : ℕ} (ω : Fin (2 * m) → ℝ) (h : Fin (2 * m)) :
    oddEvenLeftFreq ω h =
      (if h.1 % 2 = 0 then Complex.I else -Complex.I) * ω ⟨2 * (h.1 / 2) + 1, by omega⟩ := by rfl

end FrequencyPartitions

section TangentialMeasurements

/-- Right tangential measurement matrix `W` whose `k`-th column is `H (lam k) *ᵥ R.col k`. -/
def rightTangentialVal {ι' κ_p κ_q : Type*} [Fintype κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (lam : ι' → ℂ) (R : Matrix κ_q ι' ℂ) : Matrix κ_p ι' ℂ :=
  Matrix.of fun i k ↦ (H (lam k) *ᵥ R.col k) i

/-- Definitional expansion of `rightTangentialVal`. -/
theorem rightTangentialVal_def {ι' κ_p κ_q : Type*} [Fintype κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (lam : ι' → ℂ) (R : Matrix κ_q ι' ℂ) :
    rightTangentialVal H lam R = Matrix.of fun i k ↦ (H (lam k) *ᵥ R.col k) i := by rfl

@[simp, grind =] theorem rightTangentialVal_apply {ι' κ_p κ_q : Type*} [Fintype κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (lam : ι' → ℂ) (R : Matrix κ_q ι' ℂ) (i : κ_p) (k : ι') :
    rightTangentialVal H lam R i k = (H (lam k) *ᵥ R.col k) i := by rfl

/-- The `k`-th column of `rightTangentialVal H lam R` is `H (lam k) *ᵥ R.col k`. -/
@[simp] theorem col_rightTangentialVal {ι' κ_p κ_q : Type*} [Fintype κ_q]
    (H : ℂ → Matrix κ_p κ_q ℂ) (lam : ι' → ℂ) (R : Matrix κ_q ι' ℂ) (k : ι') :
    (rightTangentialVal H lam R).col k = H (lam k) *ᵥ R.col k := by rfl

/-- Left tangential measurement matrix `V` whose `h`-th row is `L.row h ᵥ* H (mu h)`. -/
def leftTangentialVal {ι κ_p κ_q : Type*} [Fintype κ_p]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (L : Matrix ι κ_p ℂ) : Matrix ι κ_q ℂ :=
  Matrix.of fun h j ↦ (L.row h ᵥ* H (mu h)) j

/-- Definitional expansion of `leftTangentialVal`. -/
theorem leftTangentialVal_def {ι κ_p κ_q : Type*} [Fintype κ_p]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (L : Matrix ι κ_p ℂ) :
    leftTangentialVal H mu L = Matrix.of fun h j ↦ (L.row h ᵥ* H (mu h)) j := by rfl

@[simp, grind =] theorem leftTangentialVal_apply {ι κ_p κ_q : Type*} [Fintype κ_p]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (L : Matrix ι κ_p ℂ) (h : ι) (j : κ_q) :
    leftTangentialVal H mu L h j = (L.row h ᵥ* H (mu h)) j := by rfl

/-- The `h`-th row of `leftTangentialVal H mu L` is `L.row h ᵥ* H (mu h)`. -/
@[simp] theorem row_leftTangentialVal {ι κ_p κ_q : Type*} [Fintype κ_p]
    (H : ℂ → Matrix κ_p κ_q ℂ) (mu : ι → ℂ) (L : Matrix ι κ_p ℂ) (h : ι) :
    (leftTangentialVal H mu L).row h = L.row h ᵥ* H (mu h) := by rfl

end TangentialMeasurements

section TransferFunctions

variable {ι κ_n κ_p κ_q K : Type*} [Field K] [Fintype ι]

/-- Rational transfer function `H(s) = W * (S_mat - s • L_mat)⁻¹ * V` of a Loewner descriptor
pencil `(E, A) = (-L_mat, -S_mat)` with input matrix `V` and output matrix `W`. -/
noncomputable def loewnerTransfer [DecidableEq ι] (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K)
    (W : Matrix κ_p ι K) (s : K) : Matrix κ_p κ_q K :=
  W * (S_mat - s • L_mat)⁻¹ * V

/-- Definitional expansion of `loewnerTransfer`. -/
theorem loewnerTransfer_def [DecidableEq ι] (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K)
    (W : Matrix κ_p ι K) (s : K) :
    loewnerTransfer L_mat S_mat V W s = W * (S_mat - s • L_mat)⁻¹ * V := by rfl

@[simp, grind =] theorem loewnerTransfer_apply [DecidableEq ι] (L_mat S_mat : Matrix ι ι K)
    (V : Matrix ι κ_q K) (W : Matrix κ_p ι K) (s : K) (i : κ_p) (j : κ_q) :
    loewnerTransfer L_mat S_mat V W s i j = (W * (S_mat - s • L_mat)⁻¹ * V) i j := by rfl

/-- Projected reduced-order Loewner transfer function with projection factors `Y_n` and `X_n`,
realizing `(-Y_n * L_mat * X_n, -Y_n * S_mat * X_n, Y_n * V, W * X_n)`. -/
noncomputable def reducedLoewnerTransfer [Fintype κ_n] [DecidableEq κ_n]
    (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K) (W : Matrix κ_p ι K)
    (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K) (s : K) : Matrix κ_p κ_q K :=
  loewnerTransfer (Y_n * L_mat * X_n) (Y_n * S_mat * X_n) (Y_n * V) (W * X_n) s

/-- Definitional expansion of `reducedLoewnerTransfer`. -/
theorem reducedLoewnerTransfer_def [Fintype κ_n] [DecidableEq κ_n]
    (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K) (W : Matrix κ_p ι K)
    (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K) (s : K) :
    reducedLoewnerTransfer L_mat S_mat V W Y_n X_n s =
      loewnerTransfer (Y_n * L_mat * X_n) (Y_n * S_mat * X_n) (Y_n * V) (W * X_n) s := by rfl

@[simp, grind =] theorem reducedLoewnerTransfer_apply [Fintype κ_n] [DecidableEq κ_n]
    (L_mat S_mat : Matrix ι ι K) (V : Matrix ι κ_q K) (W : Matrix κ_p ι K)
    (Y_n : Matrix κ_n ι K) (X_n : Matrix ι κ_n K) (s : K) (i : κ_p) (j : κ_q) :
    reducedLoewnerTransfer L_mat S_mat V W Y_n X_n s i j =
      ((W * X_n) * (Y_n * S_mat * X_n - s • (Y_n * L_mat * X_n))⁻¹ * (Y_n * V)) i j := by rfl

end TransferFunctions

end Papers.arxiv_2103_07146
