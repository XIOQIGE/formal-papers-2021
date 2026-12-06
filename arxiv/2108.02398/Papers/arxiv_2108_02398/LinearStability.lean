module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2108_02398.EquilibriaClassification
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Jacobian, Block-Matrix Characteristic Polynomials, and Index-2 Saddle Stability

This module formalizes the $6 \times 6$ Jacobian matrix `jacobian3D` of the 3-DOF double proton
transfer Hamiltonian vector field, proves that it is the exact Fréchet derivative of
`vectorField3D`, provides reusable block-matrix characteristic polynomial helpers (`companion2`,
`charpoly_companion2`, `charpoly_fromBlocks_zero_one`) for downstream linear stability modules,
and proves `S-S-C` linear stability and `(lam, lam')`-invariance at the index-2 saddle
equilibrium `(0, 0, 0, 0, 0, 0)` together with benchmark frequencies and delay-time cutoff scale.

## Main declarations

- `jacobian3D`, `jacobian3D_def`, `jacobian3D_apply`, `hasFDerivAt_vectorField3D`: exact
  $6 \times 6$ Jacobian matrix and Fréchet derivative proof for `vectorField3D`.
- `companion2`, `companion2_def`, `companion2_apply`, `charpoly_companion2`,
  `charpoly_fromBlocks_zero_one`: public $2 \times 2$ companion and `(0, 1; -H, 0)` block-matrix
  characteristic polynomial API.
- `charpoly_jacobian3D_index2Saddle`, `spectrum_jacobian3D_index2Saddle`,
  `index2Saddle_ssc_stability`, `benchmark_index2Saddle_frequencies`: `S-S-C` stability, full
  complex spectrum, `(lam, lam')`-invariance, and benchmark frequencies at the index-2 saddle.

## Source correspondence

- `manuscript.tex`, Section 2
  (`tab:eqpt_energy_stab_scaledham3dof`), Section 3.3, Section 3.4, and Appendix B (`jacobian_vf`,
  Eqs. `eqn:jacobian_3dof` and (B.11)).
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

/-! ### $6 \times 6$ Jacobian Matrix and Fréchet Derivative -/

/-- The $6 \times 6$ Jacobian matrix `J(X_s, X_a, Y, P_s, P_a, P_y)` of the 3-DOF Hamiltonian
vector field (Appendix B, Eq. `eqn:jacobian_3dof`). -/
def jacobian3D (p : DptParameters) (z : PhasePoint) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 3 => 1
    | 0, 4 => p.massDiff / p.totalMass
    | 1, 3 => p.massDiff / p.totalMass
    | 1, 4 => 1
    | 2, 5 => 1
    | 3, 0 =>
      -4 * (p.alphaBarS * (3 * z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2) +
        2 * p.lam * (z.Y - p.lam / p.ωY ^ 2 * (3 * z.Xs ^ 2) - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)
    | 3, 1 => -4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * z.Xs * z.Xa
    | 3, 2 => 2 * p.lam * z.Xs
    | 4, 0 => -4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * z.Xs * z.Xa
    | 4, 1 =>
      -4 * (p.alphaBarA * (3 * z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2) +
        2 * p.lam' * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * (3 * z.Xa ^ 2))
    | 4, 2 => 2 * p.lam' * z.Xa
    | 5, 0 => 2 * p.lam * z.Xs
    | 5, 1 => 2 * p.lam' * z.Xa
    | 5, 2 => -p.ωY ^ 2
    | _, _ => 0

theorem jacobian3D_def (p : DptParameters) (z : PhasePoint) :
    jacobian3D p z =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 3 => 1
        | 0, 4 => p.massDiff / p.totalMass
        | 1, 3 => p.massDiff / p.totalMass
        | 1, 4 => 1
        | 2, 5 => 1
        | 3, 0 =>
          -4 * (p.alphaBarS * (3 * z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2) +
            2 * p.lam * (z.Y - p.lam / p.ωY ^ 2 * (3 * z.Xs ^ 2) - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)
        | 3, 1 => -4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * z.Xs * z.Xa
        | 3, 2 => 2 * p.lam * z.Xs
        | 4, 0 => -4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * z.Xs * z.Xa
        | 4, 1 =>
          -4 * (p.alphaBarA * (3 * z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2) +
            2 * p.lam' *
              (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * (3 * z.Xa ^ 2))
        | 4, 2 => 2 * p.lam' * z.Xa
        | 5, 0 => 2 * p.lam * z.Xs
        | 5, 1 => 2 * p.lam' * z.Xa
        | 5, 2 => -p.ωY ^ 2
        | _, _ => 0 := by
  cases p; cases z; unfold jacobian3D; rfl

@[simp]
theorem jacobian3D_apply (p : DptParameters) (z : PhasePoint) (i j : Fin 6) :
    jacobian3D p z i j =
      match i, j with
      | 0, 3 => 1
      | 0, 4 => p.massDiff / p.totalMass
      | 1, 3 => p.massDiff / p.totalMass
      | 1, 4 => 1
      | 2, 5 => 1
      | 3, 0 =>
        -4 * (p.alphaBarS * (3 * z.Xs ^ 2 - p.deltaXs ^ 2) + p.rBar * z.Xa ^ 2) +
          2 * p.lam * (z.Y - p.lam / p.ωY ^ 2 * (3 * z.Xs ^ 2) - p.lam' / p.ωY ^ 2 * z.Xa ^ 2)
      | 3, 1 => -4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * z.Xs * z.Xa
      | 3, 2 => 2 * p.lam * z.Xs
      | 4, 0 => -4 * (2 * p.rBar + p.lam * p.lam' / p.ωY ^ 2) * z.Xs * z.Xa
      | 4, 1 =>
        -4 * (p.alphaBarA * (3 * z.Xa ^ 2 - p.deltaXa ^ 2) + p.rBar * z.Xs ^ 2) +
          2 * p.lam' * (z.Y - p.lam / p.ωY ^ 2 * z.Xs ^ 2 - p.lam' / p.ωY ^ 2 * (3 * z.Xa ^ 2))
      | 4, 2 => 2 * p.lam' * z.Xa
      | 5, 0 => 2 * p.lam * z.Xs
      | 5, 1 => 2 * p.lam' * z.Xa
      | 5, 2 => -p.ωY ^ 2
      | _, _ => 0 := by
  cases p; cases z; unfold jacobian3D; rfl

/-- Exact Fréchet derivative of `vectorField3D p` in `Fin 6 → ℝ` coordinates equals the linear
map induced by `jacobian3D p z`. -/
theorem hasFDerivAt_vectorField3D (p : DptParameters) (hω : p.ωY ≠ 0) (z : PhasePoint) :
    HasFDerivAt
      (fun v : Fin 6 → ℝ ↦ phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)))
      (jacobian3D p z).mulVecLin.toContinuousLinearMap (phasePointEquiv z) := by
  let v₀ : Fin 6 → ℝ := phasePointEquiv z
  have hk (k : Fin 6) :
      HasFDerivAt (fun v : Fin 6 → ℝ ↦ v k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k) v₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) k).hasFDerivAt
  have hω2 : p.ωY ^ 2 ≠ 0 := pow_ne_zero 2 hω
  have hq :=
    ((hk 2).sub (((hk 0).pow 2).const_mul (p.lam / p.ωY ^ 2))).sub
      (((hk 1).pow 2).const_mul (p.lam' / p.ωY ^ 2))
  have hXs (v : Fin 6 → ℝ) : (phasePointEquiv.symm v).Xs = v 0 := by
    rw [← phasePointEquiv_apply_zero, phasePointEquiv.apply_symm_apply]
  have hXa (v : Fin 6 → ℝ) : (phasePointEquiv.symm v).Xa = v 1 := by
    rw [← phasePointEquiv_apply_one, phasePointEquiv.apply_symm_apply]
  have hY (v : Fin 6 → ℝ) : (phasePointEquiv.symm v).Y = v 2 := by
    rw [← phasePointEquiv_apply_two, phasePointEquiv.apply_symm_apply]
  have hPs (v : Fin 6 → ℝ) : (phasePointEquiv.symm v).Ps = v 3 := by
    rw [← phasePointEquiv_apply_three, phasePointEquiv.apply_symm_apply]
  have hPa (v : Fin 6 → ℝ) : (phasePointEquiv.symm v).Pa = v 4 := by
    rw [← phasePointEquiv_apply_four, phasePointEquiv.apply_symm_apply]
  have hPy (v : Fin 6 → ℝ) : (phasePointEquiv.symm v).Py = v 5 := by
    rw [← phasePointEquiv_apply_five, phasePointEquiv.apply_symm_apply]
  refine hasFDerivAt_pi'.mpr fun i ↦ ?_
  fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · have h0 : HasFDerivAt (fun v : Fin 6 → ℝ ↦ v 3 + p.massDiff / p.totalMass * v 4) _ v₀ :=
      (hk 3).add ((hk 4).const_mul (p.massDiff / p.totalMass))
    have hfun :
        (fun v : Fin 6 → ℝ ↦ phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)) 0) =
          (fun v : Fin 6 → ℝ ↦ v 3 + p.massDiff / p.totalMass * v 4) := by
      ext v; simp only [phasePointEquiv_apply_zero, vectorField3D_Xs, hPs, hPa]
    rw [hfun]
    convert h0 using 1
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · have h1 : HasFDerivAt (fun v : Fin 6 → ℝ ↦ v 4 + p.massDiff / p.totalMass * v 3) _ v₀ :=
      (hk 4).add ((hk 3).const_mul (p.massDiff / p.totalMass))
    have hfun :
        (fun v : Fin 6 → ℝ ↦ phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)) 1) =
          (fun v : Fin 6 → ℝ ↦ v 4 + p.massDiff / p.totalMass * v 3) := by
      ext v; simp only [phasePointEquiv_apply_one, vectorField3D_Xa, hPa, hPs]
    rw [hfun]
    convert h1 using 1
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]; ring
  · have hfun :
        (fun v : Fin 6 → ℝ ↦ phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)) 2) =
          (fun v : Fin 6 → ℝ ↦ v 5) := by
      ext v; simp only [phasePointEquiv_apply_two, vectorField3D_Y, hPy]
    rw [hfun]
    convert hk 5 using 1
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  · have h3 :
        HasFDerivAt
          (fun v : Fin 6 → ℝ ↦
            -4 * (p.alphaBarS * (v 0 ^ 3 - v 0 * p.deltaXs ^ 2) + p.rBar * (v 0 * v 1 ^ 2)) +
              2 * p.lam * v 0 *
                (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2)) _ v₀ :=
      (((((hk 0).pow 3).sub ((hk 0).mul_const (p.deltaXs ^ 2))).const_mul p.alphaBarS).add
        (((hk 0).mul ((hk 1).pow 2)).const_mul p.rBar)).const_mul (-4) |>.add
          (((hk 0).const_mul (2 * p.lam)).mul hq)
    have hfun :
        (fun v : Fin 6 → ℝ ↦ phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)) 3) =
          (fun v : Fin 6 → ℝ ↦
            -4 * (p.alphaBarS * (v 0 ^ 3 - v 0 * p.deltaXs ^ 2) + p.rBar * (v 0 * v 1 ^ 2)) +
              2 * p.lam * v 0 *
                (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2)) := by
      ext v; simp only [phasePointEquiv_apply_three, vectorField3D_Ps, hXs, hXa, hY]; ring
    rw [hfun]
    convert h3 using 1
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v₀]
    ring
  · have h4 :
        HasFDerivAt
          (fun v : Fin 6 → ℝ ↦
            -4 * (p.alphaBarA * (v 1 ^ 3 - v 1 * p.deltaXa ^ 2) + p.rBar * (v 1 * v 0 ^ 2)) +
              2 * p.lam' * v 1 *
                (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2)) _ v₀ :=
      (((((hk 1).pow 3).sub ((hk 1).mul_const (p.deltaXa ^ 2))).const_mul p.alphaBarA).add
        (((hk 1).mul ((hk 0).pow 2)).const_mul p.rBar)).const_mul (-4) |>.add
          (((hk 1).const_mul (2 * p.lam')).mul hq)
    have hfun :
        (fun v : Fin 6 → ℝ ↦ phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)) 4) =
          (fun v : Fin 6 → ℝ ↦
            -4 * (p.alphaBarA * (v 1 ^ 3 - v 1 * p.deltaXa ^ 2) + p.rBar * (v 1 * v 0 ^ 2)) +
              2 * p.lam' * v 1 *
                (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2)) := by
      ext v; simp only [phasePointEquiv_apply_four, vectorField3D_Pa, hXa, hXs, hY]; ring
    rw [hfun]
    convert h4 using 1
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v₀]
    ring
  · have h5 :
        HasFDerivAt
          (fun v : Fin 6 → ℝ ↦
            -p.ωY ^ 2 * (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2))
          _ v₀ :=
      hq.const_mul (-p.ωY ^ 2)
    have hfun :
        (fun v : Fin 6 → ℝ ↦ phasePointEquiv (vectorField3D p (phasePointEquiv.symm v)) 5) =
          (fun v : Fin 6 → ℝ ↦
            -p.ωY ^ 2 * (v 2 - p.lam / p.ωY ^ 2 * v 0 ^ 2 - p.lam' / p.ωY ^ 2 * v 1 ^ 2)) := by
      ext v; simp only [phasePointEquiv_apply_five, vectorField3D_Py, hY, hXs, hXa]
    rw [hfun]
    convert h5 using 1
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_six, v₀]
    field_simp [hω2]
    ring

/-! ### Block-Matrix Characteristic Polynomial Helpers -/

/-- The $2 \times 2$ companion-like mode matrix with upper-right entry `1`, lower-left entry `c`,
and zero diagonal entries, whose characteristic polynomial is `X^2 - c`. -/
def companion2 (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 1 => 1
    | 1, 0 => c
    | _, _ => 0

theorem companion2_def (c : ℝ) :
    companion2 c =
      Matrix.of fun i j ↦
        match i, j with
        | 0, 1 => 1
        | 1, 0 => c
        | _, _ => 0 := by
  unfold companion2; rfl

@[simp]
theorem companion2_apply (c : ℝ) (i j : Fin 2) :
    companion2 c i j =
      match i, j with
      | 0, 1 => 1
      | 1, 0 => c
      | _, _ => 0 := by
  rw [companion2_def]; rfl

/-- Characteristic polynomial of `companion2 c` equals `X^2 - C c`. -/
theorem charpoly_companion2 (c : ℝ) :
    (companion2 c).charpoly = Polynomial.X ^ 2 - Polynomial.C c := by
  rw [Matrix.charpoly, Matrix.det_fin_two]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ h01,
    Matrix.charmatrix_apply_ne _ _ _ h10, companion2_apply, map_zero, map_one, sub_zero]
  ring

private theorem sign_sumComm_fin2 :
    Equiv.Perm.sign (Equiv.sumComm (Fin 2) (Fin 2)) = 1 := by
  have heq :
      Equiv.sumComm (Fin 2) (Fin 2) =
        Equiv.swap (Sum.inl (0 : Fin 2)) (Sum.inr 0) *
          Equiv.swap (Sum.inl (1 : Fin 2)) (Sum.inr 1) := by
    ext x; rcases x with i | i <;> fin_cases i <;> rfl
  rw [heq, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
  norm_num

/-- Characteristic polynomial of the block matrix `fromBlocks 0 1 (-H) 0` over `ℝ` equals
`det (X^2 I + H)` whenever `Equiv.sumComm n n` has sign `(-1)^|n|`. -/
theorem charpoly_fromBlocks_zero_one {n : Type*} [Fintype n] [DecidableEq n]
    (hsign : Equiv.Perm.sign (Equiv.sumComm n n) = (-1 : ℤˣ) ^ Fintype.card n)
    (H : Matrix n n ℝ) :
    (Matrix.fromBlocks (0 : Matrix n n ℝ) 1 (-H) 0).charpoly =
      (Matrix.diagonal (fun _ : n ↦ Polynomial.X ^ 2) + H.map Polynomial.C).det := by
  let M : Matrix (n ⊕ n) (n ⊕ n) ℝ := Matrix.fromBlocks 0 1 (-H) 0
  let D_X : Matrix n n (Polynomial ℝ) := Matrix.diagonal fun _ ↦ Polynomial.X
  let D_X2 : Matrix n n (Polynomial ℝ) := Matrix.diagonal fun _ ↦ Polynomial.X ^ 2
  have hcharm :
      M.charmatrix = Matrix.fromBlocks D_X (-1) (H.map Polynomial.C) D_X := by
    ext (i | i) (j | j)
    · by_cases hij : i = j <;> simp [M, D_X, Matrix.charmatrix, hij]
    · by_cases hij : i = j <;> simp [M, Matrix.charmatrix, hij]
    · by_cases hij : i = j <;> simp [M, Matrix.charmatrix, hij]
    · by_cases hij : i = j <;> simp [M, D_X, Matrix.charmatrix, hij]
  let L : Matrix (n ⊕ n) (n ⊕ n) (Polynomial ℝ) := Matrix.fromBlocks 1 0 D_X 1
  have hL : L.det = 1 := by
    simp [L]
  let S : Matrix (n ⊕ n) (n ⊕ n) (Polynomial ℝ) := Matrix.fromBlocks 0 1 1 0
  have hS_eq :
      S = (1 : Matrix (n ⊕ n) (n ⊕ n) (Polynomial ℝ)).submatrix (Equiv.sumComm n n) id := by
    ext (i | i) (j | j) <;> simp [S, Matrix.one_apply]
  have hS : S.det = (-1 : Polynomial ℝ) ^ Fintype.card n := by
    rw [hS_eq, Matrix.det_permute (Equiv.sumComm n n) 1, Matrix.det_one, mul_one, hsign]
    simp
  have hprod :
      M.charmatrix * L * S = Matrix.fromBlocks (-1) 0 D_X (D_X2 + H.map Polynomial.C) := by
    rw [hcharm]
    have hML :
        Matrix.fromBlocks D_X (-1) (H.map Polynomial.C) D_X * L =
          Matrix.fromBlocks 0 (-1) (D_X2 + H.map Polynomial.C) D_X := by
      simp only [L, Matrix.fromBlocks_multiply, mul_one, mul_zero, zero_add, neg_mul, one_mul,
        add_neg_cancel]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [D_X, D_X2, hij, sq, add_comm]
    rw [hML]
    simp only [S, Matrix.fromBlocks_multiply, mul_zero, mul_one, zero_add, add_zero]
  have hdet :
      M.charmatrix.det * (-1 : Polynomial ℝ) ^ Fintype.card n =
        (-1 : Polynomial ℝ) ^ Fintype.card n * (D_X2 + H.map Polynomial.C).det := by
    calc
      M.charmatrix.det * (-1 : Polynomial ℝ) ^ Fintype.card n
        = M.charmatrix.det * L.det * S.det := by rw [hL, mul_one, hS]
      _ = (M.charmatrix * L * S).det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = (Matrix.fromBlocks (-1) 0 D_X (D_X2 + H.map Polynomial.C)).det := by rw [hprod]
      _ = (-1 : Matrix n n (Polynomial ℝ)).det * (D_X2 + H.map Polynomial.C).det :=
          Matrix.det_fromBlocks_zero₁₂ (-1) D_X (D_X2 + H.map Polynomial.C)
      _ = (-1 : Polynomial ℝ) ^ Fintype.card n * (D_X2 + H.map Polynomial.C).det := by
          rw [Matrix.det_neg, Matrix.det_one, mul_one]
  have hpow_ne : ((-1 : Polynomial ℝ) ^ Fintype.card n) ≠ 0 :=
    pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [Matrix.charpoly]
  exact mul_right_cancel₀ hpow_ne (by rw [hdet, mul_comm])

/-! ### Index-2 Saddle Linear Stability (`S-S-C` and `(λ, λ')`-Independence) -/

private def modeBlockEquiv : (Fin 2 ⊕ Fin 2) ⊕ Fin 2 ≃ Fin 6 where
  toFun
    | Sum.inl (Sum.inl 0) => 0
    | Sum.inl (Sum.inl 1) => 3
    | Sum.inl (Sum.inr 0) => 1
    | Sum.inl (Sum.inr 1) => 4
    | Sum.inr 0 => 2
    | Sum.inr 1 => 5
  invFun
    | 0 => Sum.inl (Sum.inl 0)
    | 1 => Sum.inl (Sum.inr 0)
    | 2 => Sum.inr 0
    | 3 => Sum.inl (Sum.inl 1)
    | 4 => Sum.inl (Sum.inr 1)
    | 5 => Sum.inr 1
  left_inv := by
    rintro ((i | i) | i) <;> fin_cases i <;> rfl
  right_inv := by
    intro i
    fin_cases i <;> rfl

private theorem charpoly_jacobian3D_index2Saddle_real {p : DptParameters}
    (hs : p.IsSymmetricMass) :
    (jacobian3D p (index2Saddle p)).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (4 * p.alphaBarS * p.deltaXs ^ 2)) *
        (Polynomial.X ^ 2 - Polynomial.C (4 * p.alphaBarA * p.deltaXa ^ 2)) *
        (Polynomial.X ^ 2 + Polynomial.C (p.ωY ^ 2)) := by
  have hdm : p.massDiff = 0 := hs.massDiff_eq_zero
  have hblock :
      Matrix.reindex modeBlockEquiv.symm modeBlockEquiv.symm (jacobian3D p (index2Saddle p)) =
        Matrix.fromBlocks
          (Matrix.fromBlocks
            (companion2 (4 * p.alphaBarS * p.deltaXs ^ 2)) 0 0
            (companion2 (4 * p.alphaBarA * p.deltaXa ^ 2)))
          0 0 (companion2 (-p.ωY ^ 2)) := by
    ext ((i | i) | i) ((j | j) | j) <;>
      fin_cases i <;> fin_cases j <;>
      simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm,
        modeBlockEquiv, Equiv.coe_fn_mk, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, companion2_apply, jacobian3D_apply, index2Saddle_def, hdm,
        zero_div, Fin.zero_eta, Fin.mk_one] <;>
      ring
  rw [← Matrix.charpoly_reindex modeBlockEquiv.symm (jacobian3D p (index2Saddle p)), hblock,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_fromBlocks_zero₁₂,
    charpoly_companion2, charpoly_companion2, charpoly_companion2, map_neg, sub_neg_eq_add]

/-- Exact characteristic polynomial of the $6 \times 6$ Jacobian at the index-2 saddle
`(0, 0, 0, 0, 0, 0)` over `ℂ`, factoring into three decoupled quadratic mode polynomials
independent of `(p.lam, p.lam')` (Eq. (B.11)). -/
theorem charpoly_jacobian3D_index2Saddle {p : DptParameters} (hs : p.IsSymmetricMass) :
    ((jacobian3D p (index2Saddle p)).map (algebraMap ℝ ℂ)).charpoly =
      (Polynomial.X ^ 2 - Polynomial.C (4 * p.alphaBarS * p.deltaXs ^ 2 : ℂ)) *
        (Polynomial.X ^ 2 - Polynomial.C (4 * p.alphaBarA * p.deltaXa ^ 2 : ℂ)) *
        (Polynomial.X ^ 2 + Polynomial.C (p.ωY ^ 2 : ℂ)) := by
  rw [Matrix.charpoly_map, charpoly_jacobian3D_index2Saddle_real hs]
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  push_cast
  rfl

/-- Exact complex spectrum (all six eigenvalues) of the Jacobian at the index-2 saddle
`(0, 0, 0, 0, 0, 0)`: `±2 √ᾱ_s ΔX_s`, `±2 √ᾱ_a ΔX_a`, and `±i ω_Y` (Eq. (B.11)). -/
theorem spectrum_jacobian3D_index2Saddle {p : DptParameters} (ha : p.IsAdmissible)
    (hs : p.IsSymmetricMass) (r : ℂ) :
    r ∈ spectrum ℂ ((jacobian3D p (index2Saddle p)).map (algebraMap ℝ ℂ)) ↔
      r = (2 * Real.sqrt p.alphaBarS * p.deltaXs : ℝ) ∨
        r = -((2 * Real.sqrt p.alphaBarS * p.deltaXs : ℝ) : ℂ) ∨
        r = (2 * Real.sqrt p.alphaBarA * p.deltaXa : ℝ) ∨
        r = -((2 * Real.sqrt p.alphaBarA * p.deltaXa : ℝ) : ℂ) ∨
        r = Complex.I * (p.ωY : ℝ) ∨
        r = -(Complex.I * (p.ωY : ℝ)) := by
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot,
    charpoly_jacobian3D_index2Saddle hs]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  have hs_sq : ((2 * Real.sqrt p.alphaBarS * p.deltaXs : ℝ) : ℂ) ^ 2 =
      (4 * p.alphaBarS * p.deltaXs ^ 2 : ℂ) := by
    have h1 : (2 * Real.sqrt p.alphaBarS * p.deltaXs) ^ 2 = 4 * p.alphaBarS * p.deltaXs ^ 2 := by
      calc
        (2 * Real.sqrt p.alphaBarS * p.deltaXs) ^ 2 =
            4 * Real.sqrt p.alphaBarS ^ 2 * p.deltaXs ^ 2 := by ring
        _ = 4 * p.alphaBarS * p.deltaXs ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt ha.alphaBarS_pos)]
    exact_mod_cast h1
  have ha_sq : ((2 * Real.sqrt p.alphaBarA * p.deltaXa : ℝ) : ℂ) ^ 2 =
      (4 * p.alphaBarA * p.deltaXa ^ 2 : ℂ) := by
    have h1 : (2 * Real.sqrt p.alphaBarA * p.deltaXa) ^ 2 = 4 * p.alphaBarA * p.deltaXa ^ 2 := by
      calc
        (2 * Real.sqrt p.alphaBarA * p.deltaXa) ^ 2 =
            4 * Real.sqrt p.alphaBarA ^ 2 * p.deltaXa ^ 2 := by ring
        _ = 4 * p.alphaBarA * p.deltaXa ^ 2 := by
            rw [Real.sq_sqrt (le_of_lt ha.alphaBarA_pos)]
    exact_mod_cast h1
  have hY_sq : r ^ 2 + (p.ωY : ℂ) ^ 2 = 0 ↔ r ^ 2 = (Complex.I * (p.ωY : ℝ)) ^ 2 := by
    have hi : (Complex.I * (p.ωY : ℝ)) ^ 2 = -((p.ωY : ℂ) ^ 2) := by
      calc
        (Complex.I * (p.ωY : ℝ)) ^ 2 = Complex.I ^ 2 * (p.ωY : ℂ) ^ 2 := by ring
        _ = (-1) * (p.ωY : ℂ) ^ 2 := by rw [Complex.I_sq]
        _ = -((p.ωY : ℂ) ^ 2) := by ring
    rw [hi, add_eq_zero_iff_eq_neg]
  rw [← hs_sq, ← ha_sq, hY_sq, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg,
    sq_eq_sq_iff_eq_or_eq_neg]
  tauto

/-- At the index-2 saddle, the two unstable frequencies `2 √ᾱ_s ΔX_s` and `2 √ᾱ_a ΔX_a` are
strictly positive real numbers (`S-S`) and `±i ω_Y` is a nonzero pure imaginary center pair (`C`),
and the Jacobian, characteristic polynomial, and spectrum are invariant under varying
`(p.lam, p.lam')` (Section 3.2 and 3.3). -/
theorem index2Saddle_ssc_stability {p : DptParameters} (ha : p.IsAdmissible) :
    0 < 2 * Real.sqrt p.alphaBarS * p.deltaXs ∧
      0 < 2 * Real.sqrt p.alphaBarA * p.deltaXa ∧
      (Complex.I * (p.ωY : ℝ)).re = 0 ∧
      0 < (Complex.I * (p.ωY : ℝ)).im ∧
      (∀ lam₁ lam'₁ lam₂ lam'₂ : ℝ,
        let p₁ : DptParameters := { p with lam := lam₁, lam' := lam'₁ }
        let p₂ : DptParameters := { p with lam := lam₂, lam' := lam'₂ }
        jacobian3D p₁ (index2Saddle p₁) = jacobian3D p₂ (index2Saddle p₂) ∧
          ((jacobian3D p₁ (index2Saddle p₁)).map (algebraMap ℝ ℂ)).charpoly =
            ((jacobian3D p₂ (index2Saddle p₂)).map (algebraMap ℝ ℂ)).charpoly ∧
          spectrum ℂ ((jacobian3D p₁ (index2Saddle p₁)).map (algebraMap ℝ ℂ)) =
            spectrum ℂ ((jacobian3D p₂ (index2Saddle p₂)).map (algebraMap ℝ ℂ))) := by
  refine ⟨?_, ?_, by simp, by simpa using ha.ωY_pos, ?_⟩
  · have h1 := Real.sqrt_pos.mpr ha.alphaBarS_pos
    have h2 := ha.deltaXs_pos
    positivity
  · have h1 := Real.sqrt_pos.mpr ha.alphaBarA_pos
    have h2 := ha.deltaXa_pos
    positivity
  · intro lam₁ lam'₁ lam₂ lam'₂ p₁ p₂
    have hJ : jacobian3D p₁ (index2Saddle p₁) = jacobian3D p₂ (index2Saddle p₂) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [p₁, p₂, jacobian3D_apply, index2Saddle_def, DptParameters.massDiff_eq,
          DptParameters.totalMass_eq, DptParameters.alphaBarS_eq, DptParameters.alphaBarA_eq,
          DptParameters.deltaXs_eq, DptParameters.deltaXa_eq]
    refine ⟨hJ, ?_, ?_⟩ <;> rw [hJ]

/-- Benchmark unstable frequencies at the index-2 saddle and associated delay-time cutoff scale
`2 π / Ω_a^* ~ 5` (Section 3.2). -/
theorem benchmark_index2Saddle_frequencies :
    let p := benchmarkParameters
    let Ωs := 2 * Real.sqrt p.alphaBarS * p.deltaXs
    let Ωa := 2 * Real.sqrt p.alphaBarA * p.deltaXa
    Ωs ^ 2 = 12 / 5 ∧ Ωa ^ 2 = 8 / 5 ∧
      (1.54 : ℝ) < Ωs ∧ Ωs < 1.56 ∧
      (1.26 : ℝ) < Ωa ∧ Ωa < 1.27 ∧
      (4.9 : ℝ) < 2 * Real.pi / Ωa ∧ 2 * Real.pi / Ωa < 5.1 := by
  intro p Ωs Ωa
  have ha := benchmarkParameters_isAdmissible
  have hΩs2 : Ωs ^ 2 = 12 / 5 := by
    calc
      Ωs ^ 2 = 4 * Real.sqrt p.alphaBarS ^ 2 * p.deltaXs ^ 2 := by dsimp only [Ωs]; ring
      _ = 4 * p.alphaBarS * p.deltaXs ^ 2 := by rw [Real.sq_sqrt (le_of_lt ha.alphaBarS_pos)]
      _ = 12 / 5 := by
          simp only [p, DptParameters.alphaBarS_eq, ha.deltaXs_sq, DptParameters.totalMass_eq,
            benchmarkParameters_m1, benchmarkParameters_m2, benchmarkParameters_G,
            benchmarkParameters_D]
          norm_num
  have hΩa2 : Ωa ^ 2 = 8 / 5 := by
    calc
      Ωa ^ 2 = 4 * Real.sqrt p.alphaBarA ^ 2 * p.deltaXa ^ 2 := by dsimp only [Ωa]; ring
      _ = 4 * p.alphaBarA * p.deltaXa ^ 2 := by rw [Real.sq_sqrt (le_of_lt ha.alphaBarA_pos)]
      _ = 8 / 5 := by
          simp only [p, DptParameters.alphaBarA_eq, ha.deltaXa_sq, DptParameters.totalMass_eq,
            benchmarkParameters_m1, benchmarkParameters_m2, benchmarkParameters_G,
            benchmarkParameters_D]
          norm_num
  have hΩs_pos : 0 < Ωs := by
    have h1 := Real.sqrt_pos.mpr ha.alphaBarS_pos
    have h2 := ha.deltaXs_pos
    dsimp only [Ωs]; positivity
  have hΩa_pos : 0 < Ωa := by
    have h1 := Real.sqrt_pos.mpr ha.alphaBarA_pos
    have h2 := ha.deltaXa_pos
    dsimp only [Ωa]; positivity
  have hΩs_lo : (1.54 : ℝ) < Ωs := by nlinarith
  have hΩs_hi : Ωs < (1.56 : ℝ) := by nlinarith
  have hΩa_lo : (1.26 : ℝ) < Ωa := by nlinarith
  have hΩa_hi : Ωa < (1.27 : ℝ) := by nlinarith
  have hpi_lo : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi_hi : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  refine ⟨hΩs2, hΩa2, hΩs_lo, hΩs_hi, hΩa_lo, hΩa_hi, ?_, ?_⟩
  · rw [lt_div_iff₀ hΩa_pos]; nlinarith
  · rw [div_lt_iff₀ hΩa_pos]; nlinarith

end

end

end Papers.arxiv_2108_02398
