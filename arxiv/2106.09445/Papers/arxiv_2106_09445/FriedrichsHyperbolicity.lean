module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steffen Schotthöfer, Tianbai Xiao, Martin
   Frank, Cory D. Hauck, "A structure-preserving surrogate model for the closure of the moment
   system of the Boltzmann equation using convex deep neural networks", arXiv:2106.09445 (v1),
   https://arxiv.org/abs/2106.09445. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum

/-!
# Friedrichs Symmetrizability and Real Spectrum for Hyperbolic Moment Systems

This module formalizes under standard Lean axioms the matrix Friedrichs symmetrizability
and real-spectrum theorems shared by the minimal-entropy ($M_N$) closure (`\label{sec_kinEq}`,
line 272) and neural entropy closure of
`main.tex` (`arXiv:2106.09445v1`).

## Main declarations

* **Positive-definite square roots**:
  `Papers.arxiv_2106_09445.posDefSqrt`,
  `Papers.arxiv_2106_09445.posDefSqrt_def`,
  `Papers.arxiv_2106_09445.posDefSqrt_posDef`,
  `Papers.arxiv_2106_09445.posDefSqrt_isSymm`,
  `Papers.arxiv_2106_09445.isUnit_posDefSqrt`,
  `Papers.arxiv_2106_09445.posDefSqrt_mul_self`,
  `Papers.arxiv_2106_09445.posDefSqrt_inv_mul_posDefSqrt_inv`.
* **Friedrichs symmetrization & real diagonalizability**:
  `Papers.arxiv_2106_09445.friedrichsSymmMul`,
  `Papers.arxiv_2106_09445.friedrichsSymmInvMul`,
  `Papers.arxiv_2106_09445.isSymm_friedrichsSymmMul`,
  `Papers.arxiv_2106_09445.posDefSqrt_conj_mul_eq_friedrichsSymmMul`,
  `Papers.arxiv_2106_09445.isSymm_friedrichsSymmInvMul`,
  `Papers.arxiv_2106_09445.posDefSqrt_conj_inv_mul_eq_friedrichsSymmInvMul`,
  `Papers.arxiv_2106_09445.exists_real_diagonalization_mul`,
  `Papers.arxiv_2106_09445.exists_real_diagonalization_inv_mul`,
  `Papers.arxiv_2106_09445.im_eq_zero_of_mem_spectrum_complex_mul`,
  `Papers.arxiv_2106_09445.im_eq_zero_of_eigenvector_complex_mul`,
  `Papers.arxiv_2106_09445.im_eq_zero_of_mem_spectrum_complex_inv_mul`,
  `Papers.arxiv_2106_09445.im_eq_zero_of_eigenvector_complex_inv_mul`.

## Source correspondence

Read against `main.tex` (`arXiv:2106.09445v1`):
* `\label{sec_kinEq}` (line 272) & `\label{sec_neuralEntropyClosure}`: `posDefSqrt`,
  `friedrichsSymmMul`, `friedrichsSymmInvMul`, `exists_real_diagonalization_mul`,
  `exists_real_diagonalization_inv_mul`, `im_eq_zero_of_mem_spectrum_complex_mul`,
  `im_eq_zero_of_eigenvector_complex_mul`, `im_eq_zero_of_mem_spectrum_complex_inv_mul`,
  `im_eq_zero_of_eigenvector_complex_inv_mul`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Papers.arxiv_2106_09445

section FriedrichsSymmetrizability

/-- Symmetric positive-definite square root `H^{1/2}` of a positive-definite real matrix `H`. -/
def posDefSqrt {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    Matrix (Fin n) (Fin n) ℝ :=
  hH.isHermitian.cfc Real.sqrt

/-- Definitional spectral unfolding of `posDefSqrt hH`. -/
theorem posDefSqrt_def {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    posDefSqrt hH =
      Unitary.conjStarAlgAut ℝ (Matrix (Fin n) (Fin n) ℝ) hH.isHermitian.eigenvectorUnitary
        (Matrix.diagonal (Real.sqrt ∘ hH.isHermitian.eigenvalues)) := rfl

/-- `posDefSqrt hH` is positive definite whenever `H` is positive definite. -/
theorem posDefSqrt_posDef {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (posDefSqrt hH).PosDef := by
  rw [posDefSqrt_def, Unitary.conjStarAlgAut_apply]
  have hU : IsUnit (hH.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) :=
    Unitary.isUnit_coe
  rw [hU.posDef_star_right_conjugate_iff, Matrix.posDef_diagonal_iff]
  exact fun i ↦ Real.sqrt_pos.mpr (hH.eigenvalues_pos i)

/-- `posDefSqrt hH` is symmetric. -/
theorem posDefSqrt_isSymm {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (posDefSqrt hH).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (posDefSqrt_posDef hH).isHermitian

/-- `posDefSqrt hH` is invertible (`IsUnit`). -/
theorem isUnit_posDefSqrt {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    IsUnit (posDefSqrt hH) :=
  (posDefSqrt_posDef hH).isUnit

private lemma isUnit_det_posDefSqrt {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    IsUnit (posDefSqrt hH).det :=
  isUnit_iff_ne_zero.mpr (posDefSqrt_posDef hH).det_pos.ne'

/-- Multiplying `posDefSqrt hH` by itself recovers `H`. -/
theorem posDefSqrt_mul_self {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    posDefSqrt hH * posDefSqrt hH = H := by
  rw [posDefSqrt_def, ← map_mul, Matrix.diagonal_mul_diagonal]
  have hdiag : (fun i ↦
      (Real.sqrt ∘ hH.isHermitian.eigenvalues) i *
        (Real.sqrt ∘ hH.isHermitian.eigenvalues) i) = hH.isHermitian.eigenvalues :=
    funext fun i ↦ Real.mul_self_sqrt (hH.posSemidef.eigenvalues_nonneg i)
  rw [hdiag]
  simpa [RCLike.ofReal_real_eq_id] using hH.isHermitian.spectral_theorem.symm

/-- Multiplying `(posDefSqrt hH)⁻¹` by itself recovers `H⁻¹`. -/
theorem posDefSqrt_inv_mul_posDefSqrt_inv {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosDef) :
    (posDefSqrt hH)⁻¹ * (posDefSqrt hH)⁻¹ = H⁻¹ := by
  symm
  refine Matrix.inv_eq_right_inv ?_
  have hdet := isUnit_det_posDefSqrt hH
  have hmul : H * ((posDefSqrt hH)⁻¹ * (posDefSqrt hH)⁻¹) =
      (posDefSqrt hH * posDefSqrt hH) * ((posDefSqrt hH)⁻¹ * (posDefSqrt hH)⁻¹) := by
    rw [posDefSqrt_mul_self hH]
  rw [hmul, Matrix.mul_assoc, ← Matrix.mul_assoc (posDefSqrt hH) (posDefSqrt hH)⁻¹,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]

/-- Friedrichs symmetrized matrix `H^{1/2} J H^{1/2}` similar to `J * H`. -/
def friedrichsSymmMul {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  posDefSqrt hH * J * posDefSqrt hH

/-- Symmetry of `friedrichsSymmMul J hH` when `J` is symmetric. -/
theorem isSymm_friedrichsSymmMul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) : (friedrichsSymmMul J hH).IsSymm := by
  unfold friedrichsSymmMul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hJ.eq,
    (posDefSqrt_isSymm hH).eq, Matrix.mul_assoc]

/-- Similarity conjugacy `H^{1/2} (J * H) H^{-1/2} = H^{1/2} J H^{1/2}`. -/
theorem posDefSqrt_conj_mul_eq_friedrichsSymmMul {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    posDefSqrt hH * (J * H) * (posDefSqrt hH)⁻¹ = friedrichsSymmMul J hH := by
  calc posDefSqrt hH * (J * H) * (posDefSqrt hH)⁻¹
      = posDefSqrt hH * (J * (posDefSqrt hH * posDefSqrt hH)) * (posDefSqrt hH)⁻¹ := by
        rw [posDefSqrt_mul_self hH]
    _ = posDefSqrt hH * J * posDefSqrt hH * (posDefSqrt hH * (posDefSqrt hH)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = friedrichsSymmMul J hH := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_det_posDefSqrt hH), Matrix.mul_one, friedrichsSymmMul]

/-- Friedrichs symmetrized matrix `H^{-1/2} J H^{-1/2}` similar to `H⁻¹ * J`. -/
def friedrichsSymmInvMul {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) : Matrix (Fin n) (Fin n) ℝ :=
  (posDefSqrt hH)⁻¹ * J * (posDefSqrt hH)⁻¹

/-- Symmetry of `friedrichsSymmInvMul J hH` when `J` is symmetric. -/
theorem isSymm_friedrichsSymmInvMul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) : (friedrichsSymmInvMul J hH).IsSymm := by
  have hinv_symm : ((posDefSqrt hH)⁻¹).IsSymm :=
    Matrix.isHermitian_iff_isSymm.mp (posDefSqrt_posDef hH).inv.isHermitian
  unfold friedrichsSymmInvMul
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hJ.eq, hinv_symm.eq,
    Matrix.mul_assoc]

/-- Similarity conjugacy `H^{1/2} (H⁻¹ * J) H^{-1/2} = H^{-1/2} J H^{-1/2}`. -/
theorem posDefSqrt_conj_inv_mul_eq_friedrichsSymmInvMul {n : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    posDefSqrt hH * (H⁻¹ * J) * (posDefSqrt hH)⁻¹ = friedrichsSymmInvMul J hH := by
  calc posDefSqrt hH * (H⁻¹ * J) * (posDefSqrt hH)⁻¹
      = (posDefSqrt hH * (posDefSqrt hH)⁻¹) * (posDefSqrt hH)⁻¹ * J * (posDefSqrt hH)⁻¹ := by
        rw [← posDefSqrt_inv_mul_posDefSqrt_inv hH]; simp only [Matrix.mul_assoc]
    _ = friedrichsSymmInvMul J hH := by
        rw [Matrix.mul_nonsing_inv _ (isUnit_det_posDefSqrt hH), Matrix.one_mul,
          friedrichsSymmInvMul]

private noncomputable def posDefSqrtUnit {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.PosDef) :
    (Matrix (Fin n) (Fin n) ℝ)ˣ :=
  ⟨posDefSqrt hH, (posDefSqrt hH)⁻¹,
    Matrix.mul_nonsing_inv _ (isUnit_det_posDefSqrt hH),
    Matrix.nonsing_inv_mul _ (isUnit_det_posDefSqrt hH)⟩

private lemma exists_real_diagonalization_of_conj_symm {n : ℕ}
    (A S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm)
    (R : (Matrix (Fin n) (Fin n) ℝ)ˣ)
    (hRS : (R : Matrix (Fin n) (Fin n) ℝ) * A * ((R⁻¹ : _) : Matrix (Fin n) (Fin n) ℝ) = S) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (eig : Fin n → ℝ),
      (P : Matrix (Fin n) (Fin n) ℝ)⁻¹ * A * P = Matrix.diagonal eig := by
  have hSherm : S.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hS
  let Q : Matrix (Fin n) (Fin n) ℝ := hSherm.eigenvectorUnitary
  have hQ_diag : star Q * S * Q = Matrix.diagonal hSherm.eigenvalues := by
    simpa [Q, Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] using
      hSherm.conjStarAlgAut_star_eigenvectorUnitary
  have hQ_left : star Q * Q = 1 := Unitary.coe_star_mul_self hSherm.eigenvectorUnitary
  have hQ_right : Q * star Q = 1 := Unitary.coe_mul_star_self hSherm.eigenvectorUnitary
  let P_mat : Matrix (Fin n) (Fin n) ℝ := ((R⁻¹ : _) : Matrix (Fin n) (Fin n) ℝ) * Q
  let P_inv : Matrix (Fin n) (Fin n) ℝ := star Q * (R : Matrix (Fin n) (Fin n) ℝ)
  have hP_left : P_inv * P_mat = 1 := by
    calc P_inv * P_mat
        = star Q * ((R : Matrix (Fin n) (Fin n) ℝ) *
            ((R⁻¹ : _) : Matrix (Fin n) (Fin n) ℝ)) * Q := by
          simp only [P_inv, P_mat, Matrix.mul_assoc]
      _ = star Q * Q := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
      _ = 1 := hQ_left
  have hP_right : P_mat * P_inv = 1 := by
    calc P_mat * P_inv
        = ((R⁻¹ : _) : Matrix (Fin n) (Fin n) ℝ) * (Q * star Q) *
            (R : Matrix (Fin n) (Fin n) ℝ) := by simp only [P_inv, P_mat, Matrix.mul_assoc]
      _ = ((R⁻¹ : _) : Matrix (Fin n) (Fin n) ℝ) * (R : Matrix (Fin n) (Fin n) ℝ) := by
          rw [hQ_right, Matrix.mul_one]
      _ = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨⟨P_mat, P_inv, hP_right, hP_left⟩, hSherm.eigenvalues, ?_⟩
  rw [Matrix.inv_eq_left_inv hP_left]
  calc P_inv * A * P_mat
      = star Q * ((R : Matrix (Fin n) (Fin n) ℝ) * A *
          ((R⁻¹ : _) : Matrix (Fin n) (Fin n) ℝ)) * Q := by
        simp only [P_inv, P_mat, Matrix.mul_assoc]
    _ = star Q * S * Q := by rw [hRS]
    _ = Matrix.diagonal hSherm.eigenvalues := hQ_diag

/-- **Friedrichs hyperbolicity (right-multiplied form `J * H`)**: for any symmetric matrix `J` and
positive-definite matrix `H`, `J * H` is similar over `ℝ` to a real diagonal matrix. -/
theorem exists_real_diagonalization_mul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (eig : Fin n → ℝ),
      (P : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (J * H) * P = Matrix.diagonal eig :=
  exists_real_diagonalization_of_conj_symm (J * H) (friedrichsSymmMul J hH)
    (isSymm_friedrichsSymmMul hJ hH) (posDefSqrtUnit hH)
    (posDefSqrt_conj_mul_eq_friedrichsSymmMul J hH)

/-- **Friedrichs hyperbolicity (left-inverted form `H⁻¹ * J`)**: for any symmetric matrix `J` and
positive-definite matrix `H`, `H⁻¹ * J` is similar over `ℝ` to a real diagonal matrix. -/
theorem exists_real_diagonalization_inv_mul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) :
    ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (eig : Fin n → ℝ),
      (P : Matrix (Fin n) (Fin n) ℝ)⁻¹ * (H⁻¹ * J) * P = Matrix.diagonal eig :=
  exists_real_diagonalization_of_conj_symm (H⁻¹ * J) (friedrichsSymmInvMul J hH)
    (isSymm_friedrichsSymmInvMul hJ hH) (posDefSqrtUnit hH)
    (posDefSqrt_conj_inv_mul_eq_friedrichsSymmInvMul J hH)

private lemma spectrum_complex_eq_range_of_real_diagonalization {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (eig : Fin n → ℝ),
      (P : Matrix (Fin n) (Fin n) ℝ)⁻¹ * A * P = Matrix.diagonal eig) :
    ∃ eig : Fin n → ℝ,
      spectrum ℂ (A.map (algebraMap ℝ ℂ)) = Set.range (fun i ↦ (eig i : ℂ)) := by
  rcases hdiag with ⟨P, eig, hPdiag⟩
  let Pmat : Matrix (Fin n) (Fin n) ℝ := P
  let Qmat : Matrix (Fin n) (Fin n) ℝ := Pmat⁻¹
  have hdetP : IsUnit Pmat.det := Matrix.isUnits_det_units P
  have hPQ_real : Pmat * Qmat = 1 := Matrix.mul_nonsing_inv _ hdetP
  have hQP_real : Qmat * Pmat = 1 := Matrix.nonsing_inv_mul _ hdetP
  let f : Matrix (Fin n) (Fin n) ℝ →+* Matrix (Fin n) (Fin n) ℂ :=
    RingHom.mapMatrix (algebraMap ℝ ℂ)
  let Pℂ : Matrix (Fin n) (Fin n) ℂ := f Pmat
  let Qℂ : Matrix (Fin n) (Fin n) ℂ := f Qmat
  let Aℂ : Matrix (Fin n) (Fin n) ℂ := f A
  have hPQ : Pℂ * Qℂ = 1 := by
    calc Pℂ * Qℂ = f (Pmat * Qmat) := (map_mul f Pmat Qmat).symm
      _ = 1 := by rw [hPQ_real, map_one]
  have hQP : Qℂ * Pℂ = 1 := by
    calc Qℂ * Pℂ = f (Qmat * Pmat) := (map_mul f Qmat Pmat).symm
      _ = 1 := by rw [hQP_real, map_one]
  have hconj : Qℂ * Aℂ * Pℂ = Matrix.diagonal (fun i ↦ (eig i : ℂ)) := by
    calc Qℂ * Aℂ * Pℂ
        = f (Qmat * A * Pmat) := by rw [← map_mul f Qmat A, ← map_mul f (Qmat * A) Pmat]
      _ = f (Matrix.diagonal eig) := by rw [hPdiag]
      _ = Matrix.diagonal (fun i ↦ (eig i : ℂ)) := by
          ext i j; by_cases hij : i = j <;> simp [f, hij]
  have hA_eq : Aℂ = Pℂ * Matrix.diagonal (fun i ↦ (eig i : ℂ)) * Qℂ := by
    calc Aℂ = (Pℂ * Qℂ) * Aℂ * (Pℂ * Qℂ) := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]
      _ = Pℂ * (Qℂ * Aℂ * Pℂ) * Qℂ := by simp only [Matrix.mul_assoc]
      _ = Pℂ * Matrix.diagonal (fun i ↦ (eig i : ℂ)) * Qℂ := by rw [hconj]
  let Uℂ : (Matrix (Fin n) (Fin n) ℂ)ˣ := ⟨Pℂ, Qℂ, hPQ, hQP⟩
  refine ⟨eig, Set.ext fun μ ↦ ?_⟩
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  have hshift : μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Aℂ =
      Pℂ * Matrix.diagonal (fun i ↦ μ - (eig i : ℂ)) * Qℂ := by
    have hdiag_split : Matrix.diagonal (fun k ↦ μ - (eig k : ℂ)) =
        μ • (1 : Matrix (Fin n) (Fin n) ℂ) - Matrix.diagonal (fun k ↦ (eig k : ℂ)) := by
      ext r s; by_cases hrs : r = s <;> simp [hrs]
    rw [hdiag_split, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hPQ, ← hA_eq]
  rw [show A.map (algebraMap ℝ ℂ) = Aℂ from rfl, hshift]
  have hisUnit_iff : IsUnit (Pℂ * Matrix.diagonal (fun i ↦ μ - (eig i : ℂ)) * Qℂ) ↔
      IsUnit (Matrix.diagonal (fun i ↦ μ - (eig i : ℂ))) := by
    refine ⟨fun h ↦ ?_, fun h ↦ (Uℂ.isUnit.mul h).mul (Uℂ⁻¹).isUnit⟩
    have h' := ((Uℂ⁻¹).isUnit.mul h).mul Uℂ.isUnit
    rwa [show ((Uℂ⁻¹ : _) : Matrix (Fin n) (Fin n) ℂ) *
        (Pℂ * Matrix.diagonal (fun i ↦ μ - (eig i : ℂ)) * Qℂ) * Pℂ =
        Matrix.diagonal (fun i ↦ μ - (eig i : ℂ)) from by
      change Qℂ * (Pℂ * Matrix.diagonal (fun i ↦ μ - (eig i : ℂ)) * Qℂ) * Pℂ = _
      simp only [← Matrix.mul_assoc, hQP, Matrix.one_mul]
      simp only [Matrix.mul_assoc, hQP, Matrix.mul_one]] at h'
  rw [hisUnit_iff, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero, ne_eq, sub_eq_zero, not_forall, not_not, Set.mem_range, eq_comm]

private lemma im_eq_zero_of_eigenvector_of_mem_spectrum {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hspec_im : ∀ μ ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)), μ.im = 0)
    {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0) (heig : (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) :
    μ.im = 0 := by
  refine hspec_im μ ?_
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
  intro hunit
  have hker : (μ • (1 : Matrix (Fin n) (Fin n) ℂ) - A.map (algebraMap ℝ ℂ)) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]
  exact hv (Matrix.mulVec_injective_of_isUnit hunit (by rwa [Matrix.mulVec_zero]))

/-- Every element of `spectrum ℂ ((J * H).map (algebraMap ℝ ℂ))` has imaginary part `0`. -/
theorem im_eq_zero_of_mem_spectrum_complex_mul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((J * H).map (algebraMap ℝ ℂ))) : μ.im = 0 := by
  obtain ⟨eig, hspec⟩ := spectrum_complex_eq_range_of_real_diagonalization (J * H)
    (exists_real_diagonalization_mul hJ hH)
  rw [hspec] at hμ; rcases hμ with ⟨i, rfl⟩; simp

/-- Every complex eigenvector equation `((J * H).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v` with
`v ≠ 0` forces `μ.im = 0`. -/
theorem im_eq_zero_of_eigenvector_complex_mul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : ((J * H).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) : μ.im = 0 :=
  im_eq_zero_of_eigenvector_of_mem_spectrum
    (fun _ h ↦ im_eq_zero_of_mem_spectrum_complex_mul hJ hH h) hv heig

/-- Every element of `spectrum ℂ ((H⁻¹ * J).map (algebraMap ℝ ℂ))` has imaginary part `0`. -/
theorem im_eq_zero_of_mem_spectrum_complex_inv_mul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ ((H⁻¹ * J).map (algebraMap ℝ ℂ))) : μ.im = 0 := by
  obtain ⟨eig, hspec⟩ := spectrum_complex_eq_range_of_real_diagonalization (H⁻¹ * J)
    (exists_real_diagonalization_inv_mul hJ hH)
  rw [hspec] at hμ; rcases hμ with ⟨i, rfl⟩; simp

/-- Every complex eigenvector equation `((H⁻¹ * J).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v` with
`v ≠ 0` forces `μ.im = 0`. -/
theorem im_eq_zero_of_eigenvector_complex_inv_mul {n : ℕ} {J H : Matrix (Fin n) (Fin n) ℝ}
    (hJ : J.IsSymm) (hH : H.PosDef) {μ : ℂ} {v : Fin n → ℂ} (hv : v ≠ 0)
    (heig : ((H⁻¹ * J).map (algebraMap ℝ ℂ)) *ᵥ v = μ • v) : μ.im = 0 :=
  im_eq_zero_of_eigenvector_of_mem_spectrum
    (fun _ h ↦ im_eq_zero_of_mem_spectrum_complex_inv_mul hJ hH h) hv heig

end FriedrichsSymmetrizability

end Papers.arxiv_2106_09445

end
