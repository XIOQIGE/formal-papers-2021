module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Yu, Ning Dong, "Large-Scale Algebraic
   Riccati Equations with High-Rank Nonlinear Terms and Constant Terms", arXiv:2107.11708v1,
   https://arxiv.org/abs/2107.11708v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.DiagonalSparsity.Diagonals
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Core Definitions for High-Rank DARE, SDA, and Banded-Plus-Low-Rank FSDA

Canonical definitions and structural predicates for the discrete-time algebraic Riccati equation
(DARE) $\mathcal{D}(X) = -X + A^\top X (I + GX)^{-1} A + H = 0$, its dual equation
$\mathcal{D}_a(Y) = 0$, the structure-preserving doubling algorithm (SDA), banded-plus-low-rank
decompositions (`Matrix.IsBanded` from `PaperLib`), and concrete non-degenerate witnesses inside
`namespace Papers.arxiv_2107_11708`.

## Main declarations

* `dareResidual`, `dualDareResidual`, `dareResidual_def`, `dualDareResidual_def`,
  `IsDareSolution`, `isDareSolution_iff`, `IsDualDareSolution`, `isDualDareSolution_iff`.
* `sdaClosedLoopS`, `sdaClosedLoopT`, `sdaNextG`, `sdaNextH`, `sdaNextA`, `sdaSeq`,
  `sdaSeq_zero`, `sdaSeq_succ`, `isUnit_one_add_mul_of_posSemidef`,
  `posSemidef_mul_inv_one_add_mul`, `posSemidef_inv_one_add_mul_mul`.
* `BandedLRState`, `BandedLRState.symmMatrix`, `BandedLRInit`, `BandedLRInit.toA`,
  `BandedLRInit.toG`, `BandedLRInit.toH`, `fsdaBandedStep`, `fsdaBandedSeq`.
* `finFourWitnessInit`, `finTwoTridiagDareWitness`: non-degenerate intended-domain witnesses with
  nonsymmetric banded-plus-low-rank `A` and non-diagonal symmetric tridiagonal positive definite
  `G` and `H`.

## Source correspondence

Corresponds to `HrGH.tex` (`arXiv:2107.11708`):
* Eq. (1) (line 108): `dareResidual`, `IsDareSolution`.
* Eq. (2), Eq. (3) (lines 121--127): `BandedLRInit`, `BandedLRInit.toA`,
  `BandedLRInit.toG`, `BandedLRInit.toH`.
* Eq. (4) (line 162): `dualDareResidual`, `IsDualDareSolution`.
* Eq. (5) (lines 170--178): `sdaNextG`, `sdaNextH`, `sdaNextA`, `sdaSeq`.
* Eq. (6) (lines 184--187), Eq. (12) (lines 258--265): `BandedLRState`,
  `fsdaBandedStep`, `fsdaBandedSeq`.
* Theorem 2.1 (lines 527--529): `sdaClosedLoopS`, `sdaClosedLoopT`.

## Formalization Notes

None in the definitions modeled in this module; see `README.md#formalization-notes` for
discrepancies in downstream
sections.
-/

open scoped Matrix

@[expose] public section

namespace Papers.arxiv_2107_11708

/-! ### 1. DARE, Dual DARE, and Closed-Loop Matrices -/

section DareDefinitions

variable {N : ℕ}

/-- DARE residual operator $\mathcal{D}(X) = -X + A^\top X (I + G X)^{-1} A + H$. -/
noncomputable def dareResidual (A G H X : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  -X + Aᵀ * X * (1 + G * X)⁻¹ * A + H

/-- Definitional unfolding for `dareResidual`. -/
theorem dareResidual_def (A G H X : Matrix (Fin N) (Fin N) ℝ) :
    dareResidual A G H X = -X + Aᵀ * X * (1 + G * X)⁻¹ * A + H := rfl

/-- Entrywise / operational unfolding of `dareResidual` at matrix arguments. -/
@[simp, grind =]
theorem dareResidual_apply (A G H X : Matrix (Fin N) (Fin N) ℝ) :
    dareResidual A G H X = -X + Aᵀ * X * (1 + G * X)⁻¹ * A + H := rfl

/-- Dual DARE residual operator $\mathcal{D}_a(Y) = -Y + A Y (I + H Y)^{-1} A^\top + G$. -/
noncomputable def dualDareResidual (A G H Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  -Y + A * Y * (1 + H * Y)⁻¹ * Aᵀ + G

/-- Definitional unfolding for `dualDareResidual`. -/
theorem dualDareResidual_def (A G H Y : Matrix (Fin N) (Fin N) ℝ) :
    dualDareResidual A G H Y = -Y + A * Y * (1 + H * Y)⁻¹ * Aᵀ + G := rfl

/-- Evaluation formula for `dualDareResidual`. -/
@[simp, grind =]
theorem dualDareResidual_apply (A G H Y : Matrix (Fin N) (Fin N) ℝ) :
    dualDareResidual A G H Y = -Y + A * Y * (1 + H * Y)⁻¹ * Aᵀ + G := rfl

/-- Predicate stating that `X` is a DARE solution with invertible `1 + G * X` and vanishing
residual `dareResidual A G H X = 0`. -/
def IsDareSolution (A G H X : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsUnit (1 + G * X) ∧ dareResidual A G H X = 0

/-- Definitional unfolding of `IsDareSolution`. -/
theorem isDareSolution_def (A G H X : Matrix (Fin N) (Fin N) ℝ) :
    IsDareSolution A G H X ↔ IsUnit (1 + G * X) ∧ dareResidual A G H X = 0 := Iff.rfl

/-- Characterization of `IsDareSolution`. -/
@[simp, grind =]
theorem isDareSolution_iff {A G H X : Matrix (Fin N) (Fin N) ℝ} :
    IsDareSolution A G H X ↔ IsUnit (1 + G * X) ∧ dareResidual A G H X = 0 := Iff.rfl

/-- Predicate stating that `Y` is a dual DARE solution with invertible `1 + H * Y` and vanishing
residual `dualDareResidual A G H Y = 0`. -/
def IsDualDareSolution (A G H Y : Matrix (Fin N) (Fin N) ℝ) : Prop :=
  IsUnit (1 + H * Y) ∧ dualDareResidual A G H Y = 0

/-- Definitional unfolding of `IsDualDareSolution`. -/
theorem isDualDareSolution_def (A G H Y : Matrix (Fin N) (Fin N) ℝ) :
    IsDualDareSolution A G H Y ↔ IsUnit (1 + H * Y) ∧ dualDareResidual A G H Y = 0 := Iff.rfl

/-- Characterization of `IsDualDareSolution`. -/
@[simp, grind =]
theorem isDualDareSolution_iff {A G H Y : Matrix (Fin N) (Fin N) ℝ} :
    IsDualDareSolution A G H Y ↔ IsUnit (1 + H * Y) ∧ dualDareResidual A G H Y = 0 := Iff.rfl

/-- Closed-loop matrix $S = (I + G X)^{-1} A$ associated to a DARE solution `X`. -/
noncomputable def sdaClosedLoopS (A G X : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 + G * X)⁻¹ * A

/-- Definitional unfolding of `sdaClosedLoopS`. -/
theorem sdaClosedLoopS_def (A G X : Matrix (Fin N) (Fin N) ℝ) :
    sdaClosedLoopS A G X = (1 + G * X)⁻¹ * A := rfl

/-- Evaluation formula for `sdaClosedLoopS`. -/
@[simp, grind =]
theorem sdaClosedLoopS_apply (A G X : Matrix (Fin N) (Fin N) ℝ) :
    sdaClosedLoopS A G X = (1 + G * X)⁻¹ * A := rfl

/-- Dual closed-loop matrix $T = (I + H Y)^{-1} A^\top$ associated to a dual DARE solution `Y`. -/
noncomputable def sdaClosedLoopT (A H Y : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  (1 + H * Y)⁻¹ * Aᵀ

/-- Definitional unfolding of `sdaClosedLoopT`. -/
theorem sdaClosedLoopT_def (A H Y : Matrix (Fin N) (Fin N) ℝ) :
    sdaClosedLoopT A H Y = (1 + H * Y)⁻¹ * Aᵀ := rfl

/-- Evaluation formula for `sdaClosedLoopT`. -/
@[simp, grind =]
theorem sdaClosedLoopT_apply (A H Y : Matrix (Fin N) (Fin N) ℝ) :
    sdaClosedLoopT A H Y = (1 + H * Y)⁻¹ * Aᵀ := rfl

/-- Transpose duality between `dareResidual` and `dualDareResidual`: swapping `A` with `Aᵀ` and
exchanging `(G, H)` turns `dareResidual` into `dualDareResidual`. -/
theorem dareResidual_transpose_eq_dual (A G H Y : Matrix (Fin N) (Fin N) ℝ) :
    dareResidual Aᵀ H G Y = dualDareResidual A G H Y := by
  rfl

/-- Closed-loop transpose relation `sdaClosedLoopT A H Y = sdaClosedLoopS Aᵀ H Y`. -/
theorem sdaClosedLoopT_eq_sdaClosedLoopS_transpose (A H Y : Matrix (Fin N) (Fin N) ℝ) :
    sdaClosedLoopT A H Y = sdaClosedLoopS Aᵀ H Y := rfl

end DareDefinitions

/-! ### 2. PSD Invertibility & Congruence Lemmas for SDA -/

section PosSemidefHelpers

variable {N : ℕ}

private theorem dotProduct_mulVec_posSemidef {M : Matrix (Fin N) (Fin N) ℝ} (hM : M.PosSemidef)
    (v : Fin N → ℝ) : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by
  have hv := hM.dotProduct_mulVec_nonneg v
  simpa only [star_trivial] using hv

private theorem dotProduct_mulVec_eq_zero_iff_posSemidef {M : Matrix (Fin N) (Fin N) ℝ}
    (hM : M.PosSemidef) (v : Fin N → ℝ) : v ⬝ᵥ (M *ᵥ v) = 0 ↔ M *ᵥ v = 0 := by
  constructor
  · intro hv
    have hH := hM.isHermitian
    let U := (hH.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℝ)
    let lam := hH.eigenvalues
    have hdiag : M = U * Matrix.diagonal lam * Uᴴ := hH.spectral_theorem
    have hlam : ∀ i, 0 ≤ lam i := hM.eigenvalues_nonneg
    let w : Fin N → ℝ := Uᴴ *ᵥ v
    have hquad : v ⬝ᵥ (M *ᵥ v) = ∑ i : Fin N, lam i * (w i) ^ 2 := by
      have hU : star w = v ᵥ* U := by
        simp [w, star_trivial, Matrix.mulVec_transpose]
      calc v ⬝ᵥ (M *ᵥ v)
          = v ⬝ᵥ ((U * (Matrix.diagonal lam * Uᴴ)) *ᵥ v) := by
            rw [hdiag, Matrix.mul_assoc]
        _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal lam *ᵥ (Uᴴ *ᵥ v)) := by
            rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
        _ = w ⬝ᵥ (Matrix.diagonal lam *ᵥ w) := by
            rw [← hU, star_trivial]
        _ = ∑ i : Fin N, w i * (lam i * w i) := by
            simp [dotProduct, Matrix.mulVec_diagonal]
        _ = ∑ i : Fin N, lam i * (w i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hquad] at hv
    have hterm : ∀ i ∈ (Finset.univ : Finset (Fin N)), lam i * (w i) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (hlam i) (sq_nonneg (w i))).mp hv
    have hdw : Matrix.diagonal lam *ᵥ w = 0 := by
      ext i
      rw [Matrix.mulVec_diagonal, Pi.zero_apply]
      rcases mul_eq_zero.mp (hterm i (Finset.mem_univ i)) with hli | hwi
      · simp [hli]
      · simp [sq_eq_zero_iff.mp hwi]
    calc M *ᵥ v = (U * (Matrix.diagonal lam * Uᴴ)) *ᵥ v := by rw [hdiag, Matrix.mul_assoc]
      _ = U *ᵥ (Matrix.diagonal lam *ᵥ w) := by
          simp only [w, Matrix.mulVec_mulVec]
      _ = 0 := by rw [hdw, Matrix.mulVec_zero]
  · intro hMv
    rw [hMv, dotProduct_zero]

/-- For real positive semidefinite matrices `G` and `H`, the matrix `1 + G * H` is always
invertible (`IsUnit (1 + G * H)`). -/
theorem isUnit_one_add_mul_of_posSemidef {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) : IsUnit (1 + G * H) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  change Function.Injective (1 + G * H).mulVecLin
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h1 : (1 + G * H) *ᵥ v = 0 := hv
  have hHv : H *ᵥ ((1 + G * H) *ᵥ v) = 0 := by rw [h1, Matrix.mulVec_zero]
  have hquad : v ⬝ᵥ (H *ᵥ ((1 + G * H) *ᵥ v)) = 0 := by rw [hHv, dotProduct_zero]
  have hsplit : v ⬝ᵥ (H *ᵥ ((1 + G * H) *ᵥ v)) =
      v ⬝ᵥ (H *ᵥ v) + (H *ᵥ v) ⬝ᵥ (G *ᵥ (H *ᵥ v)) := by
    have hHsym : Hᵀ = H := hH.isHermitian.eq
    calc v ⬝ᵥ (H *ᵥ ((1 + G * H) *ᵥ v))
        = v ⬝ᵥ (H *ᵥ (v + G *ᵥ (H *ᵥ v))) := by
          rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
      _ = v ⬝ᵥ (H *ᵥ v) + v ⬝ᵥ (H *ᵥ (G *ᵥ (H *ᵥ v))) := by
          rw [Matrix.mulVec_add, dotProduct_add]
      _ = v ⬝ᵥ (H *ᵥ v) + (v ᵥ* H) ⬝ᵥ (G *ᵥ (H *ᵥ v)) := by
          rw [Matrix.dotProduct_mulVec v H (G *ᵥ (H *ᵥ v))]
      _ = v ⬝ᵥ (H *ᵥ v) + (H *ᵥ v) ⬝ᵥ (G *ᵥ (H *ᵥ v)) := by
          rw [← Matrix.mulVec_transpose, hHsym]
  rw [hsplit] at hquad
  have h0_1 : 0 ≤ v ⬝ᵥ (H *ᵥ v) := dotProduct_mulVec_posSemidef hH v
  have h0_2 : 0 ≤ (H *ᵥ v) ⬝ᵥ (G *ᵥ (H *ᵥ v)) := dotProduct_mulVec_posSemidef hG (H *ᵥ v)
  have hHv0 : v ⬝ᵥ (H *ᵥ v) = 0 := by linarith
  have hMv : H *ᵥ v = 0 := (dotProduct_mulVec_eq_zero_iff_posSemidef hH v).mp hHv0
  calc v = (1 + G * H) *ᵥ v - G *ᵥ (H *ᵥ v) := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]; simp
    _ = 0 - G *ᵥ 0 := by rw [h1, hMv]
    _ = 0 := by simp

private theorem mul_inv_one_add_mul_comm {G H : Matrix (Fin N) (Fin N) ℝ}
    (hu : IsUnit (1 + G * H)) (huT : IsUnit (1 + H * G)) :
    (1 + H * G)⁻¹ * H = H * (1 + G * H)⁻¹ := by
  have hcomm : (1 + H * G) * H = H * (1 + G * H) := by
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  calc (1 + H * G)⁻¹ * H
      = (1 + H * G)⁻¹ * (H * ((1 + G * H) * (1 + G * H)⁻¹)) := by
        rw [Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
    _ = (1 + H * G)⁻¹ * ((H * (1 + G * H)) * (1 + G * H)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = (1 + H * G)⁻¹ * (((1 + H * G) * H) * (1 + G * H)⁻¹) := by
        rw [hcomm]
    _ = ((1 + H * G)⁻¹ * (1 + H * G)) * (H * (1 + G * H)⁻¹) := by
        simp only [Matrix.mul_assoc]
    _ = H * (1 + G * H)⁻¹ := by
        rw [Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp huT), Matrix.one_mul]

/-- Symmetry of `(1 + G * H)ᵀ` relation: `H * (1 + G * H)⁻¹` is symmetric and positive
semidefinite whenever `G` and `H` are positive semidefinite. -/
theorem posSemidef_mul_inv_one_add_mul {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) : (H * (1 + G * H)⁻¹).PosSemidef := by
  have hu : IsUnit (1 + G * H) := isUnit_one_add_mul_of_posSemidef hG hH
  have hGsym : Gᵀ = G := hG.isHermitian.eq
  have hHsym : Hᵀ = H := hH.isHermitian.eq
  have huT : IsUnit (1 + H * G) := isUnit_one_add_mul_of_posSemidef hH hG
  have hsym_eq : (1 + H * G)⁻¹ * H = H * (1 + G * H)⁻¹ := mul_inv_one_add_mul_comm hu huT
  have hHerm : (H * (1 + G * H)⁻¹).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
      Matrix.transpose_one, Matrix.transpose_mul, hGsym, hHsym]
    exact hsym_eq
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun v ↦ ?_
  let w : Fin N → ℝ := (1 + G * H)⁻¹ *ᵥ v
  have hw : (1 + G * H) *ᵥ w = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.one_mulVec]
  have h1w : (1 + G * H) *ᵥ w = w + G *ᵥ (H *ᵥ w) := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hquad : v ⬝ᵥ ((H * (1 + G * H)⁻¹) *ᵥ v) =
      w ⬝ᵥ (H *ᵥ w) + (H *ᵥ w) ⬝ᵥ (G *ᵥ (H *ᵥ w)) := by
    calc v ⬝ᵥ ((H * (1 + G * H)⁻¹) *ᵥ v)
        = v ⬝ᵥ (H *ᵥ w) := by rw [Matrix.mulVec_mulVec]
      _ = ((1 + G * H) *ᵥ w) ⬝ᵥ (H *ᵥ w) := by rw [hw]
      _ = (w + G *ᵥ (H *ᵥ w)) ⬝ᵥ (H *ᵥ w) := by rw [h1w]
      _ = w ⬝ᵥ (H *ᵥ w) + (G *ᵥ (H *ᵥ w)) ⬝ᵥ (H *ᵥ w) := by rw [add_dotProduct]
      _ = w ⬝ᵥ (H *ᵥ w) + (H *ᵥ w) ⬝ᵥ (G *ᵥ (H *ᵥ w)) := by
          rw [dotProduct_comm (G *ᵥ (H *ᵥ w)) (H *ᵥ w)]
  rw [star_trivial, hquad]
  exact add_nonneg (dotProduct_mulVec_posSemidef hH w)
    (dotProduct_mulVec_posSemidef hG (H *ᵥ w))

/-- `(1 + G * H)⁻¹ * G` is symmetric and positive semidefinite whenever `G` and `H` are positive
semidefinite. -/
theorem posSemidef_inv_one_add_mul_mul {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) : ((1 + G * H)⁻¹ * G).PosSemidef := by
  have hu : IsUnit (1 + H * G) := isUnit_one_add_mul_of_posSemidef hH hG
  have hu' : IsUnit (1 + G * H) := isUnit_one_add_mul_of_posSemidef hG hH
  have heq : (1 + G * H)⁻¹ * G = G * (1 + H * G)⁻¹ := mul_inv_one_add_mul_comm hu hu'
  rw [heq]
  exact posSemidef_mul_inv_one_add_mul hH hG

end PosSemidefHelpers

/-! ### 3. Structure-Preserving Doubling Algorithm (SDA) -/

section SDADefinitions

variable {N : ℕ}

/-- One SDA update for `G`: `G_{k+1} = G_k + A_k * (1 + G_k * H_k)⁻¹ * G_k * A_kᵀ`. -/
noncomputable def sdaNextG (A G H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  G + A * (1 + G * H)⁻¹ * G * Aᵀ

/-- Definitional unfolding of `sdaNextG`. -/
theorem sdaNextG_def (A G H : Matrix (Fin N) (Fin N) ℝ) :
    sdaNextG A G H = G + A * (1 + G * H)⁻¹ * G * Aᵀ := rfl

/-- Evaluation formula for `sdaNextG`. -/
@[simp, grind =]
theorem sdaNextG_apply (A G H : Matrix (Fin N) (Fin N) ℝ) :
    sdaNextG A G H = G + A * (1 + G * H)⁻¹ * G * Aᵀ := rfl

/-- One SDA update for `H`: `H_{k+1} = H_k + A_kᵀ * H_k * (1 + G_k * H_k)⁻¹ * A_k`. -/
noncomputable def sdaNextH (A G H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  H + Aᵀ * H * (1 + G * H)⁻¹ * A

/-- Definitional unfolding of `sdaNextH`. -/
theorem sdaNextH_def (A G H : Matrix (Fin N) (Fin N) ℝ) :
    sdaNextH A G H = H + Aᵀ * H * (1 + G * H)⁻¹ * A := rfl

/-- Evaluation formula for `sdaNextH`. -/
@[simp, grind =]
theorem sdaNextH_apply (A G H : Matrix (Fin N) (Fin N) ℝ) :
    sdaNextH A G H = H + Aᵀ * H * (1 + G * H)⁻¹ * A := rfl

/-- One SDA update for `A`: `A_{k+1} = A_k * (1 + G_k * H_k)⁻¹ * A_k`. -/
noncomputable def sdaNextA (A G H : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  A * (1 + G * H)⁻¹ * A

/-- Definitional unfolding of `sdaNextA`. -/
theorem sdaNextA_def (A G H : Matrix (Fin N) (Fin N) ℝ) :
    sdaNextA A G H = A * (1 + G * H)⁻¹ * A := rfl

/-- Evaluation formula for `sdaNextA`. -/
@[simp, grind =]
theorem sdaNextA_apply (A G H : Matrix (Fin N) (Fin N) ℝ) :
    sdaNextA A G H = A * (1 + G * H)⁻¹ * A := rfl

/-- Recursive SDA sequence generating `(A_k, G_k, H_k)` starting from `(A_0, G_0, H_0)`. -/
noncomputable def sdaSeq (A₀ G₀ H₀ : Matrix (Fin N) (Fin N) ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ
  | 0 => (A₀, G₀, H₀)
  | k + 1 =>
    let s := sdaSeq A₀ G₀ H₀ k
    (sdaNextA s.1 s.2.1 s.2.2, sdaNextG s.1 s.2.1 s.2.2, sdaNextH s.1 s.2.1 s.2.2)

/-- Base case `k = 0` of `sdaSeq`. -/
@[simp, grind =]
theorem sdaSeq_zero (A₀ G₀ H₀ : Matrix (Fin N) (Fin N) ℝ) :
    sdaSeq A₀ G₀ H₀ 0 = (A₀, G₀, H₀) := rfl

/-- Inductive step of `sdaSeq`. -/
@[simp, grind =]
theorem sdaSeq_succ (A₀ G₀ H₀ : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    sdaSeq A₀ G₀ H₀ (k + 1) =
      let s := sdaSeq A₀ G₀ H₀ k
      (sdaNextA s.1 s.2.1 s.2.2, sdaNextG s.1 s.2.1 s.2.2, sdaNextH s.1 s.2.1 s.2.2) := rfl

/-- `sdaNextG` preserves positive semidefiniteness of `(G, H)`. -/
theorem sdaNextG_posSemidef (A : Matrix (Fin N) (Fin N) ℝ) {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) : (sdaNextG A G H).PosSemidef := by
  rw [sdaNextG_apply, Matrix.mul_assoc A _ G]
  have h1 := (posSemidef_inv_one_add_mul_mul hG hH).mul_mul_conjTranspose_same A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hG.add h1

/-- `sdaNextH` preserves positive semidefiniteness of `(G, H)`. -/
theorem sdaNextH_posSemidef (A : Matrix (Fin N) (Fin N) ℝ) {G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) : (sdaNextH A G H).PosSemidef := by
  rw [sdaNextH_apply, Matrix.mul_assoc Aᵀ H _]
  have h1 := (posSemidef_mul_inv_one_add_mul hG hH).conjTranspose_mul_mul_same A
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc] using hH.add h1

/-- Along any SDA trajectory starting from positive semidefinite `G₀, H₀`, every `(G_k, H_k)`
remains positive semidefinite and `1 + G_k * H_k` remains invertible. -/
theorem sdaSeq_posSemidef (A₀ : Matrix (Fin N) (Fin N) ℝ) {G₀ H₀ : Matrix (Fin N) (Fin N) ℝ}
    (hG₀ : G₀.PosSemidef) (hH₀ : H₀.PosSemidef) (k : ℕ) :
    (sdaSeq A₀ G₀ H₀ k).2.1.PosSemidef ∧
      (sdaSeq A₀ G₀ H₀ k).2.2.PosSemidef ∧
      IsUnit (1 + (sdaSeq A₀ G₀ H₀ k).2.1 * (sdaSeq A₀ G₀ H₀ k).2.2) := by
  induction k with
  | zero => exact ⟨hG₀, hH₀, isUnit_one_add_mul_of_posSemidef hG₀ hH₀⟩
  | succ k ih =>
    rcases ih with ⟨hGk, hHk, _⟩
    have hGk1 := sdaNextG_posSemidef (sdaSeq A₀ G₀ H₀ k).1 hGk hHk
    have hHk1 := sdaNextH_posSemidef (sdaSeq A₀ G₀ H₀ k).1 hGk hHk
    exact ⟨hGk1, hHk1, isUnit_one_add_mul_of_posSemidef hGk1 hHk1⟩

/-- Transpose symmetry of the `G`-update in `sdaNextG`: swapping `(A, G, H) ↔ (Aᵀ, H, G)` maps
`sdaNextG` to `sdaNextH`. -/
theorem sdaNextG_transpose_swap {A G H : Matrix (Fin N) (Fin N) ℝ}
    (hG : G.PosSemidef) (hH : H.PosSemidef) :
    sdaNextG Aᵀ H G = sdaNextH A G H := by
  have hu : IsUnit (1 + G * H) := isUnit_one_add_mul_of_posSemidef hG hH
  have huT : IsUnit (1 + H * G) := isUnit_one_add_mul_of_posSemidef hH hG
  have hinv : (1 + H * G)⁻¹ * H = H * (1 + G * H)⁻¹ := mul_inv_one_add_mul_comm hu huT
  have hmid : Aᵀ * (1 + H * G)⁻¹ * H = Aᵀ * H * (1 + G * H)⁻¹ := by
    rw [Matrix.mul_assoc Aᵀ, hinv, ← Matrix.mul_assoc]
  rw [sdaNextG_apply, sdaNextH_apply, Matrix.transpose_transpose, hmid]

end SDADefinitions

/-! ### 4. Banded-Plus-Low-Rank FSDA Decomposition Types and Banded Iteration -/

section FSDAObjects

/-- Banded-plus-low-rank factored state `(D^A, L₁^A, L₂^A, K^A, D^G, L^G, K^G, D^H, L^H, K^H)`
for an iterate of the factorized structure-preserving doubling algorithm (FSDA). -/
@[ext]
structure BandedLRState (N ma₁ ma₂ mg mh : ℕ) where
  /-- Banded state component `D_k^A`. -/
  dA : Matrix (Fin N) (Fin N) ℝ
  /-- Left low-rank factor `L_{1,k}^A` of `A_k`. -/
  l1A : Matrix (Fin N) (Fin ma₁) ℝ
  /-- Right low-rank factor `L_{2,k}^A` of `A_k`. -/
  l2A : Matrix (Fin N) (Fin ma₂) ℝ
  /-- Kernel matrix `K_k^A` of `A_k`. -/
  kA : Matrix (Fin ma₁) (Fin ma₂) ℝ
  /-- Banded nonlinear component `D_k^G`. -/
  dG : Matrix (Fin N) (Fin N) ℝ
  /-- Low-rank factor `L_k^G` of `G_k`. -/
  lG : Matrix (Fin N) (Fin mg) ℝ
  /-- Kernel matrix `K_k^G` of `G_k`. -/
  kG : Matrix (Fin mg) (Fin mg) ℝ
  /-- Banded constant component `D_k^H`. -/
  dH : Matrix (Fin N) (Fin N) ℝ
  /-- Low-rank factor `L_k^H` of `H_k`. -/
  lH : Matrix (Fin N) (Fin mh) ℝ
  /-- Kernel matrix `K_k^H` of `H_k`. -/
  kH : Matrix (Fin mh) (Fin mh) ℝ

variable {N ma₁ ma₂ mg mh : ℕ}

/-- Reconstructed matrix `A_k = D_k^A + L_{1,k}^A * K_k^A * (L_{2,k}^A)ᵀ`. -/
def BandedLRState.toA (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin N) (Fin N) ℝ :=
  s.dA + s.l1A * s.kA * s.l2Aᵀ

/-- Definitional unfolding of `BandedLRState.toA`. -/
theorem BandedLRState.toA_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.toA = s.dA + s.l1A * s.kA * s.l2Aᵀ := rfl

/-- Evaluation formula for `BandedLRState.toA`. -/
@[simp, grind =]
theorem BandedLRState.toA_apply (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.toA = s.dA + s.l1A * s.kA * s.l2Aᵀ := rfl

/-- Reconstructed matrix `G_k = D_k^G + L_k^G * K_k^G * (L_k^G)ᵀ`. -/
def BandedLRState.toG (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin N) (Fin N) ℝ :=
  s.dG + s.lG * s.kG * s.lGᵀ

/-- Definitional unfolding of `BandedLRState.toG`. -/
theorem BandedLRState.toG_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.toG = s.dG + s.lG * s.kG * s.lGᵀ := rfl

/-- Evaluation formula for `BandedLRState.toG`. -/
@[simp, grind =]
theorem BandedLRState.toG_apply (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.toG = s.dG + s.lG * s.kG * s.lGᵀ := rfl

/-- Reconstructed matrix `H_k = D_k^H + L_k^H * K_k^H * (L_k^H)ᵀ`. -/
def BandedLRState.toH (s : BandedLRState N ma₁ ma₂ mg mh) : Matrix (Fin N) (Fin N) ℝ :=
  s.dH + s.lH * s.kH * s.lHᵀ

/-- Definitional unfolding of `BandedLRState.toH`. -/
theorem BandedLRState.toH_def (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.toH = s.dH + s.lH * s.kH * s.lHᵀ := rfl

/-- Evaluation formula for `BandedLRState.toH`. -/
@[simp, grind =]
theorem BandedLRState.toH_apply (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.toH = s.dH + s.lH * s.kH * s.lHᵀ := rfl

/-- Structural symmetry predicate ensuring the banded parts `D_k^G, D_k^H` and kernels
`K_k^G, K_k^H` are symmetric, as required for the transpose identities in FSDA. -/
def BandedLRState.IsSymmFactors (s : BandedLRState N ma₁ ma₂ mg mh) : Prop :=
  s.dG.IsSymm ∧ s.dH.IsSymm ∧ s.kG.IsSymm ∧ s.kH.IsSymm

/-- Characterization of `BandedLRState.IsSymmFactors`. -/
@[simp, grind =]
theorem BandedLRState.isSymmFactors_iff (s : BandedLRState N ma₁ ma₂ mg mh) :
    s.IsSymmFactors ↔ s.dG.IsSymm ∧ s.dH.IsSymm ∧ s.kG.IsSymm ∧ s.kH.IsSymm := Iff.rfl

/-- Symmetry of `BandedLRState.toG` under `IsSymmFactors`. -/
theorem BandedLRState.isSymm_toG {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors) :
    s.toG.IsSymm := by
  rw [BandedLRState.toG_apply]
  refine hs.1.add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs.2.2.1.eq, Matrix.mul_assoc]

/-- Symmetry of `BandedLRState.toH` under `IsSymmFactors`. -/
theorem BandedLRState.isSymm_toH {s : BandedLRState N ma₁ ma₂ mg mh} (hs : s.IsSymmFactors) :
    s.toH.IsSymm := by
  rw [BandedLRState.toH_apply]
  refine hs.2.1.add ?_
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hs.2.2.2.eq, Matrix.mul_assoc]

/-- Initial banded-plus-low-rank FSDA specification `(D₀^A, L_{10}^A, L_{20}^A, D₀^G, D₀^H)`
matching the paper's normalization `K₀^A = I_{m^a}`, `K₀^G = 0`, `K₀^H = 0`, with lower/upper
bandwidths `lA, uA, lG, uG, lH, uH` attested via `Matrix.IsBanded`. -/
@[ext]
structure BandedLRInit (N ma : ℕ) where
  /-- Initial banded state matrix `D₀^A`. -/
  dA0 : Matrix (Fin N) (Fin N) ℝ
  /-- Initial left low-rank factor `L_{10}^A`. -/
  l10 : Matrix (Fin N) (Fin ma) ℝ
  /-- Initial right low-rank factor `L_{20}^A`. -/
  l20 : Matrix (Fin N) (Fin ma) ℝ
  /-- Initial banded nonlinear matrix `D₀^G`. -/
  dG0 : Matrix (Fin N) (Fin N) ℝ
  /-- Initial banded constant matrix `D₀^H`. -/
  dH0 : Matrix (Fin N) (Fin N) ℝ
  /-- Lower and upper bandwidths of `D₀^A`. -/
  bwA : ℕ × ℕ
  /-- Lower and upper bandwidths of `D₀^G`. -/
  bwG : ℕ × ℕ
  /-- Lower and upper bandwidths of `D₀^H`. -/
  bwH : ℕ × ℕ
  /-- Bandedness certificate for `D₀^A`. -/
  dA0_isBanded : dA0.IsBanded bwA.1 bwA.2
  /-- Bandedness certificate for `D₀^G`. -/
  dG0_isBanded : dG0.IsBanded bwG.1 bwG.2
  /-- Bandedness certificate for `D₀^H`. -/
  dH0_isBanded : dH0.IsBanded bwH.1 bwH.2
  /-- Symmetry of `D₀^G`. -/
  dG0_isSymm : dG0.IsSymm
  /-- Symmetry of `D₀^H`. -/
  dH0_isSymm : dH0.IsSymm

/-- Reconstructed initial `A₀ = D₀^A + L_{10}^A * (L_{20}^A)ᵀ` (`K₀^A = I_{m^a}`). -/
def BandedLRInit.toA {N ma : ℕ} (init : BandedLRInit N ma) : Matrix (Fin N) (Fin N) ℝ :=
  init.dA0 + init.l10 * init.l20ᵀ

/-- Evaluation formula for `BandedLRInit.toA`. -/
@[simp, grind =]
theorem BandedLRInit.toA_apply {N ma : ℕ} (init : BandedLRInit N ma) :
    init.toA = init.dA0 + init.l10 * init.l20ᵀ := rfl

/-- Initial nonlinear matrix `G₀ = D₀^G` (under `K₀^G = 0`). -/
def BandedLRInit.toG {N ma : ℕ} (init : BandedLRInit N ma) : Matrix (Fin N) (Fin N) ℝ :=
  init.dG0

/-- Evaluation formula for `BandedLRInit.toG`. -/
@[simp, grind =]
theorem BandedLRInit.toG_apply {N ma : ℕ} (init : BandedLRInit N ma) :
    init.toG = init.dG0 := rfl

/-- Initial constant matrix `H₀ = D₀^H` (under `K₀^H = 0`). -/
def BandedLRInit.toH {N ma : ℕ} (init : BandedLRInit N ma) : Matrix (Fin N) (Fin N) ℝ :=
  init.dH0

/-- Evaluation formula for `BandedLRInit.toH`. -/
@[simp, grind =]
theorem BandedLRInit.toH_apply {N ma : ℕ} (init : BandedLRInit N ma) :
    init.toH = init.dH0 := rfl

/-- Embed `BandedLRInit` into a `BandedLRState N ma ma 0 0` with empty/zero initial low-rank
factors for `G` and `H`. -/
def BandedLRInit.toState {N ma : ℕ} (init : BandedLRInit N ma) :
    BandedLRState N ma ma 0 0 where
  dA := init.dA0
  l1A := init.l10
  l2A := init.l20
  kA := 1
  dG := init.dG0
  lG := 0
  kG := 0
  dH := init.dH0
  lH := 0
  kH := 0

/-- Coincidence of reconstructed `A₀` on `BandedLRInit.toState`. -/
theorem BandedLRInit.toState_toA {N ma : ℕ} (init : BandedLRInit N ma) :
    init.toState.toA = init.toA := by
  simp [BandedLRInit.toState, BandedLRState.toA_apply, BandedLRInit.toA_apply]

/-- Coincidence of reconstructed `G₀` on `BandedLRInit.toState`. -/
theorem BandedLRInit.toState_toG {N ma : ℕ} (init : BandedLRInit N ma) :
    init.toState.toG = init.toG := by
  simp [BandedLRInit.toState, BandedLRState.toG_apply, BandedLRInit.toG_apply]

/-- Coincidence of reconstructed `H₀` on `BandedLRInit.toState`. -/
theorem BandedLRInit.toState_toH {N ma : ℕ} (init : BandedLRInit N ma) :
    init.toState.toH = init.toH := by
  simp [BandedLRInit.toState, BandedLRState.toH_apply, BandedLRInit.toH_apply]

/-- `BandedLRInit.toState` satisfies `IsSymmFactors`. -/
theorem BandedLRInit.toState_isSymmFactors {N ma : ℕ} (init : BandedLRInit N ma) :
    init.toState.IsSymmFactors :=
  ⟨init.dG0_isSymm, init.dH0_isSymm, by ext i; exact Fin.elim0 i, by ext i; exact Fin.elim0 i⟩

/-- Auxiliary banded FSDA kernel $D^{GH} = (I + D^G D^H)^{-1}$. -/
noncomputable def fsdaDGH (dG dH : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 + dG * dH)⁻¹

/-- Evaluation formula for `fsdaDGH`. -/
@[simp, grind =]
theorem fsdaDGH_apply (dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDGH dG dH = (1 + dG * dH)⁻¹ := rfl

/-- Auxiliary banded FSDA kernel $D^{HG} = (I + D^H D^G)^{-1}$. -/
noncomputable def fsdaDHG (dG dH : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (1 + dH * dG)⁻¹

/-- Evaluation formula for `fsdaDHG`. -/
@[simp, grind =]
theorem fsdaDHG_apply (dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDHG dG dH = (1 + dH * dG)⁻¹ := rfl

/-- Auxiliary banded FSDA kernel $D^{GHG} = (I + D^G D^H)^{-1} D^G$. -/
noncomputable def fsdaDGHG (dG dH : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fsdaDGH dG dH * dG

/-- Evaluation formula for `fsdaDGHG`. -/
@[simp, grind =]
theorem fsdaDGHG_apply (dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDGHG dG dH = (1 + dG * dH)⁻¹ * dG := rfl

/-- Auxiliary banded FSDA kernel $D^{HGH} = (I + D^H D^G)^{-1} D^H$. -/
noncomputable def fsdaDHGH (dG dH : Matrix (Fin N) (Fin N) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fsdaDHG dG dH * dH

/-- Evaluation formula for `fsdaDHGH`. -/
@[simp, grind =]
theorem fsdaDHGH_apply (dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDHGH dG dH = (1 + dH * dG)⁻¹ * dH := rfl

/-- Auxiliary banded FSDA product $D^{AGH} = D^A (I + D^G D^H)^{-1}$. -/
noncomputable def fsdaDAGH (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dA * fsdaDGH dG dH

/-- Evaluation formula for `fsdaDAGH`. -/
@[simp, grind =]
theorem fsdaDAGH_apply (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDAGH dA dG dH = dA * (1 + dG * dH)⁻¹ := rfl

/-- Auxiliary banded FSDA product $D^{AGHG} = D^A (I + D^G D^H)^{-1} D^G$. -/
noncomputable def fsdaDAGHG (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dA * fsdaDGHG dG dH

/-- Evaluation formula for `fsdaDAGHG`. -/
@[simp, grind =]
theorem fsdaDAGHG_apply (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDAGHG dA dG dH = dA * ((1 + dG * dH)⁻¹ * dG) := rfl

/-- Auxiliary banded FSDA product $D^{A^\top HG} = (D^A)^\top (I + D^H D^G)^{-1}$. -/
noncomputable def fsdaDAtHG (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dAᵀ * fsdaDHG dG dH

/-- Evaluation formula for `fsdaDAtHG`. -/
@[simp, grind =]
theorem fsdaDAtHG_apply (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDAtHG dA dG dH = dAᵀ * (1 + dH * dG)⁻¹ := rfl

/-- Auxiliary banded FSDA product $D^{A^\top HGH} = (D^A)^\top (I + D^H D^G)^{-1} D^H$. -/
noncomputable def fsdaDAtHGH (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  dAᵀ * fsdaDHGH dG dH

/-- Evaluation formula for `fsdaDAtHGH`. -/
@[simp, grind =]
theorem fsdaDAtHGH_apply (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaDAtHGH dA dG dH = dAᵀ * ((1 + dH * dG)⁻¹ * dH) := rfl

/-- Independent banded FSDA step `(D_k^A, D_k^G, D_k^H)` coinciding with `sdaNext*` on the
banded sub-triple `(dA, dG, dH)`. -/
noncomputable def fsdaBandedStep (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ :=
  (fsdaDAGH dA dG dH * dA,
   dG + fsdaDAGHG dA dG dH * dAᵀ,
   dH + fsdaDAtHGH dA dG dH * dA)

/-- Definitional unfolding of `fsdaBandedStep`. -/
theorem fsdaBandedStep_def (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaBandedStep dA dG dH =
      (fsdaDAGH dA dG dH * dA,
       dG + fsdaDAGHG dA dG dH * dAᵀ,
       dH + fsdaDAtHGH dA dG dH * dA) := rfl

/-- Equivalence of `fsdaBandedStep` with `sdaNextA`, `sdaNextG`, `sdaNextH`. -/
theorem fsdaBandedStep_eq_sdaNext (dA dG dH : Matrix (Fin N) (Fin N) ℝ) :
    fsdaBandedStep dA dG dH =
      (sdaNextA dA dG dH, sdaNextG dA dG dH,
       dH + dAᵀ * ((1 + dH * dG)⁻¹ * dH) * dA) := by
  simp [fsdaBandedStep, sdaNextA_apply, sdaNextG_apply, Matrix.mul_assoc]

/-- Complete equivalence `fsdaBandedStep = (sdaNextA, sdaNextG, sdaNextH)` when `dG, dH` are
positive semidefinite (in fact whenever `dG, dH` are symmetric and `1 + dG * dH` is invertible). -/
theorem fsdaBandedStep_eq_sda_of_posSemidef (dA : Matrix (Fin N) (Fin N) ℝ)
    {dG dH : Matrix (Fin N) (Fin N) ℝ} (hdG : dG.PosSemidef) (hdH : dH.PosSemidef) :
    fsdaBandedStep dA dG dH =
      (sdaNextA dA dG dH, sdaNextG dA dG dH, sdaNextH dA dG dH) := by
  have hu : IsUnit (1 + dG * dH) := isUnit_one_add_mul_of_posSemidef hdG hdH
  have huT : IsUnit (1 + dH * dG) := isUnit_one_add_mul_of_posSemidef hdH hdG
  have h1 : (1 + dH * dG)⁻¹ * dH = dH * (1 + dG * dH)⁻¹ := mul_inv_one_add_mul_comm hu huT
  simp only [fsdaBandedStep, sdaNextA_apply, sdaNextG_apply, sdaNextH_apply,
    fsdaDAGH_apply, fsdaDAGHG_apply, fsdaDAtHGH_apply, Prod.mk.injEq]
  refine ⟨trivial, ?_, ?_⟩
  · simp only [Matrix.mul_assoc]
  · rw [h1]; simp only [Matrix.mul_assoc]

/-- Alternative symmetric expression $D^A (D^{A^\top HG})^\top = D^{AGH} D^A$ for symmetric
banded factors `dG` and `dH`. -/
theorem fsdaDAGH_mul_eq_mul_transpose_fsdaDAtHG {dA dG dH : Matrix (Fin N) (Fin N) ℝ}
    (hdG : dG.IsSymm) (hdH : dH.IsSymm) :
    fsdaDAGH dA dG dH * dA = dA * (fsdaDAtHG dA dG dH)ᵀ := by
  simp only [fsdaDAGH_apply, fsdaDAtHG_apply, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_nonsing_inv, Matrix.transpose_add, Matrix.transpose_one, hdG.eq, hdH.eq]
  rw [Matrix.mul_assoc]

/-- Independent banded FSDA sequence `k ↦ (D_k^A, D_k^G, D_k^H)` initialized from `(dA0, dG0,
dH0)`. -/
noncomputable def fsdaBandedSeq (dA0 dG0 dH0 : Matrix (Fin N) (Fin N) ℝ) :
    ℕ → Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ × Matrix (Fin N) (Fin N) ℝ
  | 0 => (dA0, dG0, dH0)
  | k + 1 =>
    let s := fsdaBandedSeq dA0 dG0 dH0 k
    fsdaBandedStep s.1 s.2.1 s.2.2

/-- Base case `k = 0` of `fsdaBandedSeq`. -/
@[simp, grind =]
theorem fsdaBandedSeq_zero (dA0 dG0 dH0 : Matrix (Fin N) (Fin N) ℝ) :
    fsdaBandedSeq dA0 dG0 dH0 0 = (dA0, dG0, dH0) := rfl

/-- Inductive step of `fsdaBandedSeq`. -/
@[simp, grind =]
theorem fsdaBandedSeq_succ (dA0 dG0 dH0 : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    fsdaBandedSeq dA0 dG0 dH0 (k + 1) =
      let s := fsdaBandedSeq dA0 dG0 dH0 k
      fsdaBandedStep s.1 s.2.1 s.2.2 := rfl

/-- The independent banded sequence `fsdaBandedSeq` coincides with `sdaSeq dA0 dG0 dH0` when `dG0`
and `dH0` are positive semidefinite. -/
theorem fsdaBandedSeq_eq_sdaSeq (dA0 : Matrix (Fin N) (Fin N) ℝ)
    {dG0 dH0 : Matrix (Fin N) (Fin N) ℝ} (hdG0 : dG0.PosSemidef) (hdH0 : dH0.PosSemidef)
    (k : ℕ) :
    fsdaBandedSeq dA0 dG0 dH0 k = sdaSeq dA0 dG0 dH0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hpsd := sdaSeq_posSemidef dA0 hdG0 hdH0 k
    rw [fsdaBandedSeq_succ, sdaSeq_succ, ih]
    exact fsdaBandedStep_eq_sda_of_posSemidef _ hpsd.1 hpsd.2.1

end FSDAObjects

end Papers.arxiv_2107_11708

end

/-! ### 5. Non-Degenerate Intended-Domain Witnesses -/

public section

namespace Papers.arxiv_2107_11708

section Witnesses

private noncomputable def finFourTridiagA : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then 1 / 2
    else if (i : ℕ) + 1 = (j : ℕ) then 1 / 4
    else if (j : ℕ) + 1 = (i : ℕ) then -(1 / 8)
    else 0

private noncomputable def finFourTridiagG : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then 3
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 / 2
    else 0

private noncomputable def finFourTridiagH : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = (j : ℕ) then 4
    else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -(1 / 2)
    else 0

private theorem finFourTridiagG_posDef : finFourTridiagG.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [finFourTridiagG]
  · have hquad : star x ⬝ᵥ (finFourTridiagG *ᵥ x) =
        2 * x 0 ^ 2 + (5 / 2) * x 1 ^ 2 + x 2 ^ 2 + (11 / 4) * x 3 ^ 2 +
          (x 0 + x 1 / 2) ^ 2 + (x 1 / 2 + x 2) ^ 2 + (x 2 + x 3 / 2) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_four,
        finFourTridiagG, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    have hex : ∃ i : Fin 4, x i ≠ 0 := Function.ne_iff.mp hx
    rcases hex with ⟨i, hi⟩
    fin_cases i
    · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3),
        sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1 / 2 + x 2), sq_nonneg (x 2 + x 3 / 2)]
    · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3),
        sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1 / 2 + x 2), sq_nonneg (x 2 + x 3 / 2)]
    · have hp : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3),
        sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1 / 2 + x 2), sq_nonneg (x 2 + x 3 / 2)]
    · have hp : 0 < x 3 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 0 + x 1 / 2), sq_nonneg (x 1 / 2 + x 2), sq_nonneg (x 2 + x 3 / 2)]

private theorem finFourTridiagH_posDef : finFourTridiagH.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [finFourTridiagH]
  · have hquad : star x ⬝ᵥ (finFourTridiagH *ᵥ x) =
        3 * x 0 ^ 2 + (11 / 4) * x 1 ^ 2 + (11 / 4) * x 2 ^ 2 + (15 / 4) * x 3 ^ 2 +
          (x 0 - x 1 / 2) ^ 2 + (x 1 - x 2 / 2) ^ 2 + (x 2 - x 3 / 2) ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_four,
        finFourTridiagH, Matrix.of_apply]
      norm_num
      ring
    rw [hquad]
    have hex : ∃ i : Fin 4, x i ≠ 0 := Function.ne_iff.mp hx
    rcases hex with ⟨i, hi⟩
    fin_cases i
    · have hp : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3),
        sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - x 2 / 2), sq_nonneg (x 2 - x 3 / 2)]
    · have hp : 0 < x 1 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 2), sq_nonneg (x 3),
        sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - x 2 / 2), sq_nonneg (x 2 - x 3 / 2)]
    · have hp : 0 < x 2 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 3),
        sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - x 2 / 2), sq_nonneg (x 2 - x 3 / 2)]
    · have hp : 0 < x 3 ^ 2 := sq_pos_of_ne_zero hi
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2),
        sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1 - x 2 / 2), sq_nonneg (x 2 - x 3 / 2)]

private noncomputable def finFourL10 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 / 10
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 10
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 0 then 1 / 20
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 1 then -(1 / 20)
    else 0

private noncomputable def finFourL20 : Matrix (Fin 4) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 / 10
    else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 1 / 10
    else if (i : ℕ) = 2 ∧ (j : ℕ) = 1 then 1 / 20
    else if (i : ℕ) = 3 ∧ (j : ℕ) = 0 then 1 / 20
    else 0

/-- Non-degenerate `4 × 4` rank-`2` tridiagonal+low-rank initial state `BandedLRInit 4 2` with
nonsymmetric `D₀^A`, distinct low-rank factors `L_{10}^A ≠ L_{20}^A`, and strictly positive definite
tridiagonal `D₀^G`, `D₀^H`. -/
noncomputable def finFourWitnessInit : BandedLRInit 4 2 where
  dA0 := finFourTridiagA
  l10 := finFourL10
  l20 := finFourL20
  dG0 := finFourTridiagG
  dH0 := finFourTridiagH
  bwA := (1, 1)
  bwG := (1, 1)
  bwH := (1, 1)
  dA0_isBanded := fun i j hgt ↦ by
    simp only [finFourTridiagA, Matrix.of_apply]
    split_ifs with h1 h2 h3
    · rcases hgt with hgt | hgt <;> omega
    · rcases hgt with hgt | hgt <;> omega
    · rcases hgt with hgt | hgt <;> omega
    · rfl
  dG0_isBanded := fun i j hgt ↦ by
    simp only [finFourTridiagG, Matrix.of_apply]
    split_ifs with h1 h2
    · rcases hgt with hgt | hgt <;> omega
    · rcases h2 with h2 | h2 <;> rcases hgt with hgt | hgt <;> omega
    · rfl
  dH0_isBanded := fun i j hgt ↦ by
    simp only [finFourTridiagH, Matrix.of_apply]
    split_ifs with h1 h2
    · rcases hgt with hgt | hgt <;> omega
    · rcases h2 with h2 | h2 <;> rcases hgt with hgt | hgt <;> omega
    · rfl
  dG0_isSymm := finFourTridiagG_posDef.isHermitian
  dH0_isSymm := finFourTridiagH_posDef.isHermitian

/-- Verification that `finFourWitnessInit` is genuinely non-degenerate: `D₀^A` is nonsymmetric,
`D₀^G` and `D₀^H` are positive definite tridiagonal non-diagonal matrices, and `A₀ ≠ D₀^A`. -/
theorem finFourWitnessInit_nondegenerate :
    ¬ finFourWitnessInit.dA0.IsSymm ∧
      finFourWitnessInit.toG.PosDef ∧
      finFourWitnessInit.toH.PosDef ∧
      finFourWitnessInit.toG 0 1 ≠ 0 ∧
      finFourWitnessInit.toH 0 1 ≠ 0 ∧
      finFourWitnessInit.toA ≠ finFourWitnessInit.dA0 := by
  refine ⟨fun hsym ↦ ?_, ?_, ?_, ?_, ?_, fun heq ↦ ?_⟩
  · have h01 := hsym.apply 0 1
    change finFourTridiagA 1 0 = finFourTridiagA 0 1 at h01
    simp only [finFourTridiagA, Matrix.of_apply] at h01
    norm_num at h01
  · exact finFourTridiagG_posDef
  · exact finFourTridiagH_posDef
  · change finFourTridiagG 0 1 ≠ 0
    simp [finFourTridiagG]
  · change finFourTridiagH 0 1 ≠ 0
    simp [finFourTridiagH]
  · have h01 := congrFun (congrFun heq 0) 1
    change (finFourTridiagA + finFourL10 * finFourL20ᵀ) 0 1 = finFourTridiagA 0 1 at h01
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      finFourL10, finFourL20, Matrix.of_apply] at h01
    norm_num at h01

private theorem finTwoSymm_posDef {a b : ℝ} (ha : 0 < a) (hdet : 0 < a ^ 2 - b ^ 2) :
    (Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = (j : ℕ) then a else b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have hquad : star x ⬝ᵥ
        ((Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = (j : ℕ) then a else b) *ᵥ x) =
        a * (x 0 + (b / a) * x 1) ^ 2 + ((a ^ 2 - b ^ 2) / a) * x 1 ^ 2 := by
      simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
      have ha0 : a ≠ 0 := ha.ne'
      simp
      field_simp
      ring
    rw [hquad]
    have hpos2 : 0 < (a ^ 2 - b ^ 2) / a := div_pos hdet ha
    rcases ne_or_eq (x 1) 0 with hx1 | hx1
    · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 + (b / a) * x 1)]
    · have hx0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> simp [h0, hx1]
      have hsum : x 0 + (b / a) * x 1 ≠ 0 := by simp [hx1, hx0]
      nlinarith [sq_pos_of_ne_zero hsum, sq_nonneg (x 1)]

/-- Concrete non-diagonal `2 × 2` DARE & dual DARE solution witness with nonzero nonsymmetric
`A = [[0, 1], [0, 0]]`, non-diagonal positive definite `G = [[1/4, -1/4], [-1/4, 3/4]]`,
non-diagonal positive definite `H = [[3/2, -1/2], [-1/2, 1/2]]`, exact positive definite
solutions `X = [[3/2, -1/2], [-1/2, 3/2]]` and `Y = [[3/4, -1/4], [-1/4, 3/4]]`, and closed-loop
matrices `S = [[0, 3/4], [0, 1/4]]`, `T = [[1/4, 0], [3/4, 0]]`. -/
theorem finTwoTridiagDareWitness :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 1 else 0
    let G : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 / 4
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 3 / 4 else -(1 / 4)
    let H : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦
        if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 3 / 2
        else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 2 else -(1 / 2)
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (3 / 2 : ℝ) else -(1 / 2)
    let Y : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then (3 / 4 : ℝ) else -(1 / 4)
    A ≠ 0 ∧ G.PosDef ∧ H.PosDef ∧ X.PosDef ∧ Y.PosDef ∧
      IsDareSolution A G H X ∧ IsDualDareSolution A G H Y ∧
      sdaClosedLoopS A G X =
        (Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 1 then 3 / 4
          else if (i : ℕ) = 1 ∧ (j : ℕ) = 1 then 1 / 4 else 0) ∧
      sdaClosedLoopT A H Y =
        (Matrix.of fun i j : Fin 2 ↦ if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then 1 / 4
          else if (i : ℕ) = 1 ∧ (j : ℕ) = 0 then 3 / 4 else 0) := by
  intro A G H X Y
  have hXpd : X.PosDef := finTwoSymm_posDef (by norm_num) (by norm_num)
  have hYpd : Y.PosDef := finTwoSymm_posDef (by norm_num) (by norm_num)
  have hGpd : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [G]
    · have hquad : star x ⬝ᵥ (G *ᵥ x) = (1 / 4) * (x 0 - x 1) ^ 2 + (1 / 2) * x 1 ^ 2 := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_two, G, Matrix.of_apply]
        simp
        ring
      rw [hquad]
      rcases ne_or_eq (x 1) 0 with hx1 | hx1
      · nlinarith [sq_pos_of_ne_zero hx1, sq_nonneg (x 0 - x 1)]
      · have hx0 : x 0 ≠ 0 := by
          intro h0; apply hx; ext i; fin_cases i <;> simp [h0, hx1]
        have hsub : x 0 - x 1 ≠ 0 := by simp [hx1, hx0]
        nlinarith [sq_pos_of_ne_zero hsub, sq_nonneg (x 1)]
  have hHpd : H.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [H]
    · have hquad : star x ⬝ᵥ (H *ᵥ x) = (1 / 2) * (x 0 - x 1) ^ 2 + x 0 ^ 2 := by
        simp only [dotProduct, star_trivial, Matrix.mulVec, Fin.sum_univ_two, H, Matrix.of_apply]
        simp
        ring
      rw [hquad]
      rcases ne_or_eq (x 0) 0 with hx0 | hx0
      · nlinarith [sq_pos_of_ne_zero hx0, sq_nonneg (x 0 - x 1)]
      · have hx1 : x 1 ≠ 0 := by
          intro h1; apply hx; ext i; fin_cases i <;> simp [hx0, h1]
        have hsub : x 0 - x 1 ≠ 0 := by simp [hx0, hx1]
        nlinarith [sq_pos_of_ne_zero hsub, sq_nonneg (x 0)]
  let invGX : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 3 / 4 else 1 / 6)
      else (if (j : ℕ) = 0 then 1 / 4 else 1 / 2)
  have hGX_inv : (1 + G * X) * invGX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [G, X, invGX] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hGX_eq : (1 + G * X)⁻¹ = invGX := Matrix.inv_eq_right_inv hGX_inv
  have hGX_unit : IsUnit (1 + G * X) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    have hd : (1 + G * X).det = 3 := by
      dsimp [G, X]
      simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hd]; norm_num
  let invHY : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if (i : ℕ) = 0 then (if (j : ℕ) = 0 then 1 / 2 else 1 / 4)
      else (if (j : ℕ) = 0 then 1 / 6 else 3 / 4)
  have hHY_inv : (1 + H * Y) * invHY = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [H, Y, invHY] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hHY_eq : (1 + H * Y)⁻¹ = invHY := Matrix.inv_eq_right_inv hHY_inv
  have hHY_unit : IsUnit (1 + H * Y) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    refine isUnit_iff_ne_zero.mpr ?_
    have hd : (1 + H * Y).det = 3 := by
      dsimp [H, Y]
      simp [Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
      norm_num
    rw [hd]; norm_num
  refine ⟨fun h0 ↦ ?_, hGpd, hHpd, hXpd, hYpd, ?_, ?_, ?_, ?_⟩
  · have h01 := congrFun (congrFun h0 0) 1
    simp [A] at h01
  · refine ⟨hGX_unit, ?_⟩
    rw [dareResidual_def, hGX_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [A, H, X, invGX] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · refine ⟨hHY_unit, ?_⟩
    rw [dualDareResidual_def, hHY_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      dsimp [A, G, Y, invHY] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · rw [sdaClosedLoopS_def, hGX_eq]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A, invGX, Matrix.mul_apply]
    · simp [A, invGX, Matrix.mul_apply]
    · simp [A, invGX, Matrix.mul_apply]
    · simp [A, invGX, Matrix.mul_apply]
  · rw [sdaClosedLoopT_def, hHY_eq]
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A, invHY, Matrix.mul_apply]
    · simp [A, invHY, Matrix.mul_apply]
    · simp [A, invHY, Matrix.mul_apply]
    · simp [A, invHY, Matrix.mul_apply]

end Witnesses

end Papers.arxiv_2107_11708

end
