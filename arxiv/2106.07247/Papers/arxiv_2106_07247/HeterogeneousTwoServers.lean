module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Javani, Marwen Zorgui, Zhiying
   Wang, "Age of Information for Multiple-Source Multiple-Server Networks", arXiv:2106.07247
   (v1), https://arxiv.org/abs/2106.07247. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import «Papers».arxiv_2106_07247.HeterogeneousStationaryMatrix
import Mathlib.Tactic

/-!
# Heterogeneous Single-Source Networks with Two Servers

This module formalizes the Stochastic Hybrid Systems (SHS) analysis and closed-form average Age of
Information (AoI) for a single-source network with `n = 2` heterogeneous servers (Example 2
`\label{ex_2}`, Table III `\label{table2.1}`, Equations (46)-(50), and the unlabelled `n = 2` AoI
theorem at line 1964) from Section IV-D of Alireza Javani, Marwen Zorgui, and Zhiying Wang,
*Age of Information for Multiple-Source Multiple-Server Networks* (`arXiv:2106.07247v1`), together
with the explicit bridge to the general `n`-server heterogeneous SHS model `heteroSHS 2` and
`IsHeteroGeneralEqSolution 2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_07247.heteroTwoServerPi12`,
  `Papers.arxiv_2106_07247.heteroTwoServerPi21`,
  `Papers.arxiv_2106_07247.heteroStationaryDist_two_refl`, and
  `Papers.arxiv_2106_07247.heteroStationaryDist_two_swap`: stationary probabilities of the two
  permutation states `(1, 2)` and `(2, 1)` and their identification with `heteroStationaryDist`.
* `Papers.arxiv_2106_07247.IsHeteroTwoServerSHSSolution` and
  `Papers.arxiv_2106_07247.heteroTwoServerMatrixT`: the 6-variable SHS linear system and its
  `6 \times 6` coefficient matrix `T`, together with the `2 \times 2` reduced matrix
  `heteroTwoServerMatrixT0`, its eliminated matrix `heteroTwoServerMatrixT1pp`, and the general-`T`
  matching identity `heteroTwoServerMatrixT_eq_submatrix_heteroMatrixT`.
* `Papers.arxiv_2106_07247.heteroTwoServerAoI`,
  `Papers.arxiv_2106_07247.isHeteroTwoServerSHSSolution_unique`, and
  `Papers.arxiv_2106_07247.heteroTwoServer_average_aoi_eq`: uniqueness, strict positivity, and
  closed-form average AoI for `n = 2` heterogeneous servers.
* `Papers.arxiv_2106_07247.isHeteroGeneralEqSolution_two_iff`,
  `Papers.arxiv_2106_07247.heteroGeneral_two_servers_aoi_eq`,
  `Papers.arxiv_2106_07247.heteroSHS_two_servers_aoi_eq`, and
  `Papers.arxiv_2106_07247.heteroTwoServer_trajectory_average_aoi_eq`: equivalence with
  `IsHeteroGeneralEqSolution 2`, closed-form `shsAverageAoI` for any `IsHeteroGeneralEqSolution` or
  `IsYatesSolution` of `heteroSHS 2`, and forward moment-trajectory AoI convergence.

## Source correspondence

* Section IV-D, Example 2, Table III, Equations (46)-(50) (`\label{ex_2}`, lines 1564-1704):
  `heteroTwoServerPi12`, `heteroTwoServerPi21`, `IsHeteroTwoServerSHSSolution`,
  `heteroTwoServerMatrixT`, `heteroTwoServerMatrixT0`, `heteroTwoServerMatrixT1pp`,
  `heteroTwoServerIdx`, `isHeteroGeneralEqSolution_two_iff`,
  `heteroTwoServerMatrixT_eq_submatrix_heteroMatrixT`.
* Section IV-D, unlabelled theorem for `n = 2` heterogeneous servers (lines 1964-2063):
  `heteroTwoServerAoI`, `isHeteroTwoServerSHSSolution_explicit`,
  `isHeteroTwoServerSHSSolution_unique`, `heteroTwoServer_average_aoi_eq`,
  `heteroGeneral_two_servers_aoi_eq`, `heteroSHS_two_servers_aoi_eq`,
  `heteroTwoServer_trajectory_average_aoi_eq`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators
open Filter Topology

namespace Papers.arxiv_2106_07247

/-! ### Stationary Distribution and 6-Variable SHS System (`n = 2`) -/

/-- Stationary probability `\pi_{(1,2)} = \frac{\lambda_1}{\lambda_1 + \lambda_2}` of permutation
state `(1, 2)` in a single-source network with `n = 2` heterogeneous servers. -/
noncomputable def heteroTwoServerPi12 (lam₁ lam₂ : ℝ) : ℝ := lam₁ / (lam₁ + lam₂)

/-- Unfolding lemma for `heteroTwoServerPi12`. -/
theorem heteroTwoServerPi12_def (lam₁ lam₂ : ℝ) :
    heteroTwoServerPi12 lam₁ lam₂ = lam₁ / (lam₁ + lam₂) := by rfl

/-- Stationary probability `\pi_{(2,1)} = \frac{\lambda_2}{\lambda_1 + \lambda_2}` of permutation
state `(2, 1)` in a single-source network with `n = 2` heterogeneous servers. -/
noncomputable def heteroTwoServerPi21 (lam₁ lam₂ : ℝ) : ℝ := lam₂ / (lam₁ + lam₂)

/-- Unfolding lemma for `heteroTwoServerPi21`. -/
theorem heteroTwoServerPi21_def (lam₁ lam₂ : ℝ) :
    heteroTwoServerPi21 lam₁ lam₂ = lam₂ / (lam₁ + lam₂) := by rfl

/-- For `\lambda_1, \lambda_2 > 0`, the stationary probability `\pi_{(1,2)}` is strictly
positive. -/
theorem heteroTwoServerPi12_pos {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < heteroTwoServerPi12 lam₁ lam₂ := by rw [heteroTwoServerPi12_def]; positivity

/-- For `\lambda_1, \lambda_2 > 0`, the stationary probability `\pi_{(2,1)}` is strictly
positive. -/
theorem heteroTwoServerPi21_pos {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < heteroTwoServerPi21 lam₁ lam₂ := by rw [heteroTwoServerPi21_def]; positivity

/-- The stationary probabilities of the two permutation states sum to `1`:
`\pi_{(1,2)} + \pi_{(2,1)} = 1`. -/
theorem heteroTwoServerPi12_add_pi21 {lam₁ lam₂ : ℝ} (hlam : lam₁ + lam₂ ≠ 0) :
    heteroTwoServerPi12 lam₁ lam₂ + heteroTwoServerPi21 lam₁ lam₂ = 1 := by
  rw [heteroTwoServerPi12_def, heteroTwoServerPi21_def]; field_simp

/-- Global balance equation `\pi_{(1,2)} \lambda_2 = \pi_{(2,1)} \lambda_1` between states
`(1, 2)` and `(2, 1)` for `n = 2` heterogeneous servers. -/
theorem heteroTwoServerPi12_balance (lam₁ lam₂ : ℝ) :
    heteroTwoServerPi12 lam₁ lam₂ * lam₂ = heteroTwoServerPi21 lam₁ lam₂ * lam₁ := by
  rw [heteroTwoServerPi12_def, heteroTwoServerPi21_def]; ring

/-- The 6-variable SHS linear system for `n = 2` heterogeneous servers with variables
`\mathbf{v}_{(1,2)} = (v_{(1,2),0}, v_{(1,2),1}, v_{(1,2),2})` and
`\mathbf{v}_{(2,1)} = (v_{(2,1),0}, v_{(2,1),2}, v_{(2,1),1})`. -/
def IsHeteroTwoServerSHSSolution
    (lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 : ℝ) : Prop :=
  (lam₁ + lam₂ + μ₁ + μ₂) * v12_0 =
    heteroTwoServerPi12 lam₁ lam₂ + lam₁ * v12_0 + lam₁ * v21_0 + μ₁ * v12_1 + μ₂ * v12_2 ∧
  (lam₁ + lam₂ + μ₁ + μ₂) * v12_1 =
    heteroTwoServerPi12 lam₁ lam₂ + μ₁ * v12_1 + μ₂ * v12_1 ∧
  (lam₁ + lam₂ + μ₁ + μ₂) * v12_2 =
    heteroTwoServerPi12 lam₁ lam₂ + lam₁ * v12_2 + lam₁ * v21_2 + μ₁ * v12_1 + μ₂ * v12_2 ∧
  (lam₁ + lam₂ + μ₁ + μ₂) * v21_0 =
    heteroTwoServerPi21 lam₁ lam₂ + lam₂ * v12_0 + lam₂ * v21_0 + μ₁ * v21_1 + μ₂ * v21_2 ∧
  (lam₁ + lam₂ + μ₁ + μ₂) * v21_2 =
    heteroTwoServerPi21 lam₁ lam₂ + μ₁ * v21_2 + μ₂ * v21_2 ∧
  (lam₁ + lam₂ + μ₁ + μ₂) * v21_1 =
    heteroTwoServerPi21 lam₁ lam₂ + lam₂ * v12_1 + lam₂ * v21_1 + μ₁ * v21_1 + μ₂ * v21_2

/-- Unfolding lemma for `IsHeteroTwoServerSHSSolution`. -/
theorem isHeteroTwoServerSHSSolution_def
    (lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 : ℝ) :
    IsHeteroTwoServerSHSSolution lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 ↔
      (lam₁ + lam₂ + μ₁ + μ₂) * v12_0 =
        heteroTwoServerPi12 lam₁ lam₂ + lam₁ * v12_0 + lam₁ * v21_0 + μ₁ * v12_1 + μ₂ * v12_2 ∧
      (lam₁ + lam₂ + μ₁ + μ₂) * v12_1 =
        heteroTwoServerPi12 lam₁ lam₂ + μ₁ * v12_1 + μ₂ * v12_1 ∧
      (lam₁ + lam₂ + μ₁ + μ₂) * v12_2 =
        heteroTwoServerPi12 lam₁ lam₂ + lam₁ * v12_2 + lam₁ * v21_2 + μ₁ * v12_1 + μ₂ * v12_2 ∧
      (lam₁ + lam₂ + μ₁ + μ₂) * v21_0 =
        heteroTwoServerPi21 lam₁ lam₂ + lam₂ * v12_0 + lam₂ * v21_0 + μ₁ * v21_1 + μ₂ * v21_2 ∧
      (lam₁ + lam₂ + μ₁ + μ₂) * v21_2 =
        heteroTwoServerPi21 lam₁ lam₂ + μ₁ * v21_2 + μ₂ * v21_2 ∧
      (lam₁ + lam₂ + μ₁ + μ₂) * v21_1 =
        heteroTwoServerPi21 lam₁ lam₂ + lam₂ * v12_1 + lam₂ * v21_1 + μ₁ * v21_1 + μ₂ * v21_2 :=
  Iff.rfl

/-- The `6 \times 6` coefficient matrix `T` of the `n = 2` heterogeneous SHS linear system
`T \mathbf{v} = \boldsymbol{\pi}` ordered by
`((1,2),0), ((1,2),1), ((1,2),2), ((2,1),0), ((2,1),2), ((2,1),1)`. -/
def heteroTwoServerMatrixT (lam₁ lam₂ μ₁ μ₂ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of ![![lam₂ + (μ₁ + μ₂), -μ₁, -μ₂, -lam₁, 0, 0],
    ![0, lam₁ + lam₂, 0, 0, 0, 0],
    ![0, -μ₁, lam₂ + μ₁, 0, -lam₁, 0],
    ![-lam₂, 0, 0, lam₁ + (μ₁ + μ₂), -μ₂, -μ₁],
    ![0, 0, 0, 0, lam₁ + lam₂, 0],
    ![0, -lam₂, 0, 0, -μ₂, lam₁ + μ₂]]

/-- Unfolding lemma for `heteroTwoServerMatrixT`. -/
theorem heteroTwoServerMatrixT_def (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerMatrixT lam₁ lam₂ μ₁ μ₂ =
      Matrix.of ![![lam₂ + (μ₁ + μ₂), -μ₁, -μ₂, -lam₁, 0, 0],
        ![0, lam₁ + lam₂, 0, 0, 0, 0],
        ![0, -μ₁, lam₂ + μ₁, 0, -lam₁, 0],
        ![-lam₂, 0, 0, lam₁ + (μ₁ + μ₂), -μ₂, -μ₁],
        ![0, 0, 0, 0, lam₁ + lam₂, 0],
        ![0, -lam₂, 0, 0, -μ₂, lam₁ + μ₂]] := by rfl

/-- Equivalence between the matrix equation `T \mathbf{v} = \boldsymbol{\pi}` and the 6-equation
SHS system `IsHeteroTwoServerSHSSolution`. -/
theorem heteroTwoServerMatrixT_mulVec_iff
    (lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 : ℝ) :
    Matrix.mulVec (heteroTwoServerMatrixT lam₁ lam₂ μ₁ μ₂)
        ![v12_0, v12_1, v12_2, v21_0, v21_2, v21_1] =
      ![heteroTwoServerPi12 lam₁ lam₂, heteroTwoServerPi12 lam₁ lam₂, heteroTwoServerPi12 lam₁ lam₂,
        heteroTwoServerPi21 lam₁ lam₂, heteroTwoServerPi21 lam₁ lam₂,
        heteroTwoServerPi21 lam₁ lam₂] ↔
      IsHeteroTwoServerSHSSolution lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 := by
  rw [isHeteroTwoServerSHSSolution_def]
  constructor
  · intro h
    have h0 := congr_fun h 0; have h1 := congr_fun h 1; have h2 := congr_fun h 2
    have h3 := congr_fun h 3; have h4 := congr_fun h 4; have h5 := congr_fun h 5
    simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h0 h1 h2
    simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six] at h3 h4 h5
    refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩
    ext i; fin_cases i <;>
      simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> linarith

/-- The `2 \times 2` reduced coefficient matrix `T_0` for `(v_{(1,2),0}, v_{(2,1),0})` after
eliminating the server-age variables. -/
def heteroTwoServerMatrixT0 (lam₁ lam₂ μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![lam₂ + (μ₁ + μ₂), -lam₁], ![-lam₂, lam₁ + (μ₁ + μ₂)]]

/-- Unfolding lemma for `heteroTwoServerMatrixT0`. -/
theorem heteroTwoServerMatrixT0_def (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerMatrixT0 lam₁ lam₂ μ₁ μ₂ =
      Matrix.of ![![lam₂ + (μ₁ + μ₂), -lam₁], ![-lam₂, lam₁ + (μ₁ + μ₂)]] := by rfl

/-- The `2 \times 2` lower-triangular matrix `T_1''` obtained from `T_0` by subtracting the first
column from the second column and adding the second row to the first row. -/
def heteroTwoServerMatrixT1pp (lam₁ lam₂ μ₁ μ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![μ₁ + μ₂, 0], ![-lam₂, (μ₁ + μ₂) + (lam₁ + lam₂)]]

/-- Unfolding lemma for `heteroTwoServerMatrixT1pp`. -/
theorem heteroTwoServerMatrixT1pp_def (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerMatrixT1pp lam₁ lam₂ μ₁ μ₂ =
      Matrix.of ![![μ₁ + μ₂, 0], ![-lam₂, (μ₁ + μ₂) + (lam₁ + lam₂)]] := by rfl

/-- Row and column elimination identity transforming `heteroTwoServerMatrixT0` into
`heteroTwoServerMatrixT1pp`. -/
theorem heteroTwoServerMatrixT0_row_col_elim (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    Matrix.of ![![(1 : ℝ), 1], ![0, 1]] * heteroTwoServerMatrixT0 lam₁ lam₂ μ₁ μ₂ *
      Matrix.of ![![(1 : ℝ), -1], ![0, 1]] =
      heteroTwoServerMatrixT1pp lam₁ lam₂ μ₁ μ₂ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [heteroTwoServerMatrixT0, heteroTwoServerMatrixT1pp, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Determinant of the `2 \times 2` reduced matrix `T_0` for `n = 2` heterogeneous servers. -/
theorem heteroTwoServerMatrixT0_det (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    (heteroTwoServerMatrixT0 lam₁ lam₂ μ₁ μ₂).det = (μ₁ + μ₂) * ((μ₁ + μ₂) + (lam₁ + lam₂)) := by
  simp [heteroTwoServerMatrixT0, Matrix.det_fin_two]; ring

/-- Determinant of the `2 \times 2` eliminated matrix `T_1''` for `n = 2` heterogeneous servers. -/
theorem heteroTwoServerMatrixT1pp_det (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    (heteroTwoServerMatrixT1pp lam₁ lam₂ μ₁ μ₂).det = (μ₁ + μ₂) * ((μ₁ + μ₂) + (lam₁ + lam₂)) := by
  simp [heteroTwoServerMatrixT1pp, Matrix.det_fin_two]

/-! ### Explicit Closed-Form Solution and Average AoI (`n = 2`) -/

/-- Closed-form solution for `v_{(1,2),1} = \frac{\pi_{(1,2)}}{\lambda_1 + \lambda_2}` in the
`n = 2` heterogeneous SHS system. -/
noncomputable def heteroTwoServerV12_1 (lam₁ lam₂ : ℝ) : ℝ :=
  heteroTwoServerPi12 lam₁ lam₂ / (lam₁ + lam₂)

/-- Unfolding lemma for `heteroTwoServerV12_1`. -/
theorem heteroTwoServerV12_1_def (lam₁ lam₂ : ℝ) :
    heteroTwoServerV12_1 lam₁ lam₂ = heteroTwoServerPi12 lam₁ lam₂ / (lam₁ + lam₂) := by rfl

/-- Closed-form solution for `v_{(2,1),2} = \frac{\pi_{(2,1)}}{\lambda_1 + \lambda_2}` in the
`n = 2` heterogeneous SHS system. -/
noncomputable def heteroTwoServerV21_2 (lam₁ lam₂ : ℝ) : ℝ :=
  heteroTwoServerPi21 lam₁ lam₂ / (lam₁ + lam₂)

/-- Unfolding lemma for `heteroTwoServerV21_2`. -/
theorem heteroTwoServerV21_2_def (lam₁ lam₂ : ℝ) :
    heteroTwoServerV21_2 lam₁ lam₂ = heteroTwoServerPi21 lam₁ lam₂ / (lam₁ + lam₂) := by rfl

/-- Closed-form solution for
`v_{(1,2),2} = \pi_{(1,2)} \left(\frac{1}{\lambda_1 + \lambda_2} +
\frac{1}{\lambda_2 + \mu_1}\right)` in the `n = 2` heterogeneous SHS system. -/
noncomputable def heteroTwoServerV12_2 (lam₁ lam₂ μ₁ : ℝ) : ℝ :=
  heteroTwoServerPi12 lam₁ lam₂ * (1 / (lam₁ + lam₂) + 1 / (lam₂ + μ₁))

/-- Unfolding lemma for `heteroTwoServerV12_2`. -/
theorem heteroTwoServerV12_2_def (lam₁ lam₂ μ₁ : ℝ) :
    heteroTwoServerV12_2 lam₁ lam₂ μ₁ =
      heteroTwoServerPi12 lam₁ lam₂ * (1 / (lam₁ + lam₂) + 1 / (lam₂ + μ₁)) := by rfl

/-- Closed-form solution for
`v_{(2,1),1} = \pi_{(2,1)} \left(\frac{1}{\lambda_1 + \lambda_2} +
\frac{1}{\lambda_1 + \mu_2}\right)` in the `n = 2` heterogeneous SHS system. -/
noncomputable def heteroTwoServerV21_1 (lam₁ lam₂ μ₂ : ℝ) : ℝ :=
  heteroTwoServerPi21 lam₁ lam₂ * (1 / (lam₁ + lam₂) + 1 / (lam₁ + μ₂))

/-- Unfolding lemma for `heteroTwoServerV21_1`. -/
theorem heteroTwoServerV21_1_def (lam₁ lam₂ μ₂ : ℝ) :
    heteroTwoServerV21_1 lam₁ lam₂ μ₂ =
      heteroTwoServerPi21 lam₁ lam₂ * (1 / (lam₁ + lam₂) + 1 / (lam₁ + μ₂)) := by rfl

/-- Closed-form average AoI for a single source and `n = 2` heterogeneous servers:
`\Delta = \frac{1}{\mu_1 + \mu_2} + \frac{1}{\lambda_1 + \lambda_2} +
\frac{1}{\mu_1 + \mu_2}\frac{1}{\lambda_1 + \lambda_2}
(\frac{\mu_1 \lambda_2}{\lambda_1 + \mu_2} + \frac{\mu_2 \lambda_1}{\lambda_2 + \mu_1})`. -/
noncomputable def heteroTwoServerAoI (lam₁ lam₂ μ₁ μ₂ : ℝ) : ℝ :=
  1 / (μ₁ + μ₂) + 1 / (lam₁ + lam₂) +
    (1 / (μ₁ + μ₂)) * (1 / (lam₁ + lam₂)) * (μ₁ * lam₂ / (lam₁ + μ₂) + μ₂ * lam₁ / (lam₂ + μ₁))

/-- Unfolding lemma for `heteroTwoServerAoI`. -/
theorem heteroTwoServerAoI_def (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ =
      1 / (μ₁ + μ₂) + 1 / (lam₁ + lam₂) +
        (1 / (μ₁ + μ₂)) * (1 / (lam₁ + lam₂)) *
          (μ₁ * lam₂ / (lam₁ + μ₂) + μ₂ * lam₁ / (lam₂ + μ₁)) := by rfl

/-- Closed-form solution for the monitor-age component `v_{(1,2),0}` in the `n = 2` heterogeneous
SHS system. -/
noncomputable def heteroTwoServerV12_0 (lam₁ lam₂ μ₁ μ₂ : ℝ) : ℝ :=
  (heteroTwoServerPi12 lam₁ lam₂ + μ₁ * heteroTwoServerV12_1 lam₁ lam₂ +
    μ₂ * heteroTwoServerV12_2 lam₁ lam₂ μ₁ + lam₁ * heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂) /
    (lam₁ + lam₂ + μ₁ + μ₂)

/-- Unfolding lemma for `heteroTwoServerV12_0`. -/
theorem heteroTwoServerV12_0_def (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ =
      (heteroTwoServerPi12 lam₁ lam₂ + μ₁ * heteroTwoServerV12_1 lam₁ lam₂ +
        μ₂ * heteroTwoServerV12_2 lam₁ lam₂ μ₁ + lam₁ * heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂) /
        (lam₁ + lam₂ + μ₁ + μ₂) := by rfl

/-- Closed-form solution for the monitor-age component `v_{(2,1),0}` in the `n = 2` heterogeneous
SHS system. -/
noncomputable def heteroTwoServerV21_0 (lam₁ lam₂ μ₁ μ₂ : ℝ) : ℝ :=
  (heteroTwoServerPi21 lam₁ lam₂ + μ₁ * heteroTwoServerV21_1 lam₁ lam₂ μ₂ +
    μ₂ * heteroTwoServerV21_2 lam₁ lam₂ + lam₂ * heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂) /
    (lam₁ + lam₂ + μ₁ + μ₂)

/-- Unfolding lemma for `heteroTwoServerV21_0`. -/
theorem heteroTwoServerV21_0_def (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂ =
      (heteroTwoServerPi21 lam₁ lam₂ + μ₁ * heteroTwoServerV21_1 lam₁ lam₂ μ₂ +
        μ₂ * heteroTwoServerV21_2 lam₁ lam₂ + lam₂ * heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂) /
        (lam₁ + lam₂ + μ₁ + μ₂) := by rfl

/-- Strict positivity of `v_{(1,2),1}` for `\lambda_1, \lambda_2 > 0`. -/
theorem heteroTwoServerV12_1_pos {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < heteroTwoServerV12_1 lam₁ lam₂ := by
  rw [heteroTwoServerV12_1_def]; have := heteroTwoServerPi12_pos hlam₁ hlam₂; positivity

/-- Strict positivity of `v_{(2,1),2}` for `\lambda_1, \lambda_2 > 0`. -/
theorem heteroTwoServerV21_2_pos {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    0 < heteroTwoServerV21_2 lam₁ lam₂ := by
  rw [heteroTwoServerV21_2_def]; have := heteroTwoServerPi21_pos hlam₁ hlam₂; positivity

/-- Strict positivity of `v_{(1,2),2}` for `\lambda_1, \lambda_2, \mu_1 > 0`. -/
theorem heteroTwoServerV12_2_pos {lam₁ lam₂ μ₁ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) :
    0 < heteroTwoServerV12_2 lam₁ lam₂ μ₁ := by
  rw [heteroTwoServerV12_2_def]; have := heteroTwoServerPi12_pos hlam₁ hlam₂; positivity

/-- Strict positivity of `v_{(2,1),1}` for `\lambda_1, \lambda_2, \mu_2 > 0`. -/
theorem heteroTwoServerV21_1_pos {lam₁ lam₂ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₂ : 0 < μ₂) :
    0 < heteroTwoServerV21_1 lam₁ lam₂ μ₂ := by
  rw [heteroTwoServerV21_1_def]; have := heteroTwoServerPi21_pos hlam₁ hlam₂; positivity

/-- Strict positivity of `heteroTwoServerAoI` for `\lambda_1, \lambda_2, \mu_1, \mu_2 > 0`. -/
theorem heteroTwoServerAoI_pos {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 < heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by rw [heteroTwoServerAoI_def]; positivity

/-- Strict positivity of `v_{(1,2),0}` for `\lambda_1, \lambda_2, \mu_1, \mu_2 > 0`. -/
theorem heteroTwoServerV12_0_pos {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 < heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ := by
  rw [heteroTwoServerV12_0_def]
  have := heteroTwoServerPi12_pos hlam₁ hlam₂; have := heteroTwoServerV12_1_pos hlam₁ hlam₂
  have := heteroTwoServerV12_2_pos hlam₁ hlam₂ hμ₁
  have := heteroTwoServerAoI_pos hlam₁ hlam₂ hμ₁ hμ₂; positivity

/-- Strict positivity of `v_{(2,1),0}` for `\lambda_1, \lambda_2, \mu_1, \mu_2 > 0`. -/
theorem heteroTwoServerV21_0_pos {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    0 < heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂ := by
  rw [heteroTwoServerV21_0_def]
  have := heteroTwoServerPi21_pos hlam₁ hlam₂; have := heteroTwoServerV21_1_pos hlam₁ hlam₂ hμ₂
  have := heteroTwoServerV21_2_pos hlam₁ hlam₂
  have := heteroTwoServerAoI_pos hlam₁ hlam₂ hμ₁ hμ₂; positivity

/-- The monitor-age components `v_{(1,2),0}` and `v_{(2,1),0}` sum to `heteroTwoServerAoI`. -/
theorem heteroTwoServerV12_0_add_v21_0 {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ + heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂ =
      heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by
  rw [heteroTwoServerV12_0_def, heteroTwoServerV21_0_def, heteroTwoServerV12_1_def,
    heteroTwoServerV21_2_def, heteroTwoServerV12_2_def, heteroTwoServerV21_1_def,
    heteroTwoServerPi12_def, heteroTwoServerPi21_def, heteroTwoServerAoI_def]
  have : lam₁ + lam₂ ≠ 0 := by linarith
  have : μ₁ + μ₂ ≠ 0 := by linarith
  have : lam₂ + μ₁ ≠ 0 := by linarith
  have : lam₁ + μ₂ ≠ 0 := by linarith
  have : lam₁ + lam₂ + μ₁ + μ₂ ≠ 0 := by linarith
  field_simp; ring

/-- The explicit closed-form 6-tuple satisfies the `n = 2` heterogeneous SHS linear system. -/
theorem isHeteroTwoServerSHSSolution_explicit {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    IsHeteroTwoServerSHSSolution lam₁ lam₂ μ₁ μ₂
      (heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂) (heteroTwoServerV12_1 lam₁ lam₂)
      (heteroTwoServerV12_2 lam₁ lam₂ μ₁) (heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂)
      (heteroTwoServerV21_2 lam₁ lam₂) (heteroTwoServerV21_1 lam₁ lam₂ μ₂) := by
  have hsum := heteroTwoServerV12_0_add_v21_0 hlam₁ hlam₂ hμ₁ hμ₂
  have hlam : lam₁ + lam₂ ≠ 0 := by linarith
  have hlamμ1 : lam₂ + μ₁ ≠ 0 := by linarith
  have hlamμ2 : lam₁ + μ₂ ≠ 0 := by linarith
  have htot : lam₁ + lam₂ + μ₁ + μ₂ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmul : (lam₁ + lam₂ + μ₁ + μ₂) * heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ =
        heteroTwoServerPi12 lam₁ lam₂ + μ₁ * heteroTwoServerV12_1 lam₁ lam₂ +
          μ₂ * heteroTwoServerV12_2 lam₁ lam₂ μ₁ + lam₁ * heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by
      rw [heteroTwoServerV12_0_def]; exact mul_div_cancel₀ _ htot
    rw [← hsum] at hmul; linarith
  · rw [heteroTwoServerV12_1_def]; field_simp
  · rw [heteroTwoServerV12_2_def, heteroTwoServerV12_1_def, heteroTwoServerV21_2_def,
      heteroTwoServerPi12_def, heteroTwoServerPi21_def]; field_simp; ring
  · have hmul : (lam₁ + lam₂ + μ₁ + μ₂) * heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂ =
        heteroTwoServerPi21 lam₁ lam₂ + μ₁ * heteroTwoServerV21_1 lam₁ lam₂ μ₂ +
          μ₂ * heteroTwoServerV21_2 lam₁ lam₂ + lam₂ * heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by
      rw [heteroTwoServerV21_0_def]; exact mul_div_cancel₀ _ htot
    rw [← hsum] at hmul; linarith
  · rw [heteroTwoServerV21_2_def]; field_simp
  · rw [heteroTwoServerV21_1_def, heteroTwoServerV12_1_def, heteroTwoServerV21_2_def,
      heteroTwoServerPi12_def, heteroTwoServerPi21_def]; field_simp; ring

/-- Uniqueness of the solution to the 6-variable SHS system for `n = 2` heterogeneous servers. -/
theorem isHeteroTwoServerSHSSolution_unique
    {lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hsol : IsHeteroTwoServerSHSSolution lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1) :
    v12_0 = heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ ∧ v12_1 = heteroTwoServerV12_1 lam₁ lam₂ ∧
    v12_2 = heteroTwoServerV12_2 lam₁ lam₂ μ₁ ∧ v21_0 = heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂ ∧
    v21_2 = heteroTwoServerV21_2 lam₁ lam₂ ∧ v21_1 = heteroTwoServerV21_1 lam₁ lam₂ μ₂ := by
  rcases hsol with ⟨h0, h1, h2, h3, h4, h5⟩
  rcases isHeteroTwoServerSHSSolution_explicit hlam₁ hlam₂ hμ₁ hμ₂ with
    ⟨he0, he1, he2, he3, he4, he5⟩
  have hcancel : ∀ {a x y : ℝ}, 0 < a → a * (x - y) = 0 → x = y := by
    intro a x y ha hmul; rcases mul_eq_zero.mp hmul with ha0 | hxy <;> linarith
  have hv12_1 : v12_1 = heteroTwoServerV12_1 lam₁ lam₂ :=
    hcancel (by linarith : 0 < lam₁ + lam₂) (by linarith)
  have hv21_2 : v21_2 = heteroTwoServerV21_2 lam₁ lam₂ :=
    hcancel (by linarith : 0 < lam₁ + lam₂) (by linarith)
  rw [hv12_1, hv21_2] at h2 h5
  have hv12_2 : v12_2 = heteroTwoServerV12_2 lam₁ lam₂ μ₁ :=
    hcancel (by linarith : 0 < lam₂ + μ₁) (by linarith)
  have hv21_1 : v21_1 = heteroTwoServerV21_1 lam₁ lam₂ μ₂ :=
    hcancel (by linarith : 0 < lam₁ + μ₂) (by linarith)
  rw [hv12_1, hv12_2] at h0; rw [hv21_1, hv21_2] at h3
  have hsum : v12_0 + v21_0 =
      heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ + heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂ :=
    hcancel (by linarith : 0 < μ₁ + μ₂) (by linarith)
  have hm : lam₁ * (v12_0 + v21_0) =
      lam₁ * (heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ + heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂) :=
    congr_arg (lam₁ * ·) hsum
  have hv12_0 : v12_0 = heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂ :=
    hcancel (by linarith : 0 < lam₁ + lam₂ + μ₁ + μ₂) (by linarith)
  exact ⟨hv12_0, hv12_1, hv12_2, by linarith, hv21_2, hv21_1⟩

/-- Average AoI theorem for `n = 2` heterogeneous servers: for any solution of the 6-variable SHS
system, the average AoI `\Delta = v_{(1,2),0} + v_{(2,1),0}` equals `heteroTwoServerAoI`. -/
theorem heteroTwoServer_average_aoi_eq {lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hsol : IsHeteroTwoServerSHSSolution lam₁ lam₂ μ₁ μ₂ v12_0 v12_1 v12_2 v21_0 v21_2 v21_1) :
    v12_0 + v21_0 = heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by
  have huniq := isHeteroTwoServerSHSSolution_unique hlam₁ hlam₂ hμ₁ hμ₂ hsol
  rw [huniq.1, huniq.2.2.2.1, heteroTwoServerV12_0_add_v21_0 hlam₁ hlam₂ hμ₁ hμ₂]

/-- Homogeneous specialization of `heteroTwoServerAoI`: when `\lambda_1 = \lambda_2 = \lambda` and
`\mu_1 = \mu_2 = \mu`, the heterogeneous `n = 2` average AoI formula reduces to
`\frac{1}{2\mu} \left(1 + \frac{1}{\rho} + \frac{1}{1 + \rho}\right)` where
`\rho = \frac{\lambda}{\mu}`. -/
theorem heteroTwoServerAoI_homogeneous {lam μ : ℝ} (hlam : 0 < lam) (hμ : 0 < μ) :
    heteroTwoServerAoI lam lam μ μ =
      (1 / (2 * μ)) * (1 + 1 / (lam / μ) + 1 / (1 + lam / μ)) := by
  rw [heteroTwoServerAoI_def]
  have : lam ≠ 0 := ne_of_gt hlam
  have : μ ≠ 0 := ne_of_gt hμ
  have : lam + μ ≠ 0 := by linarith
  field_simp; ring

/-! ### Bridge to the General Heterogeneous SHS Formulation (`n = 2`) -/

/-- Bijection indexing the `2! = 2` permutation states of `PermState 2` as
`0 ↦ Equiv.refl (Fin 2)` (state `(1, 2)`) and `1 ↦ Equiv.swap 0 1` (state `(2, 1)`). -/
def heteroTwoPermEquiv : Fin 2 ≃ PermState 2 where
  toFun := ![Equiv.refl (Fin 2), Equiv.swap 0 1]
  invFun q := if q = Equiv.refl (Fin 2) then 0 else 1
  left_inv := by decide
  right_inv := by
    change ∀ q : Equiv.Perm (Fin 2),
      ![Equiv.refl (Fin 2), Equiv.swap 0 1] (if q = Equiv.refl (Fin 2) then 0 else 1) = q
    decide

/-- Every permutation in `PermState 2` is either `Equiv.refl (Fin 2)` or `Equiv.swap 0 1`. -/
theorem permState_two_eq_refl_or_swap (q : PermState 2) :
    q = Equiv.refl (Fin 2) ∨ q = Equiv.swap 0 1 := by
  revert q; change ∀ q : Equiv.Perm (Fin 2), _; decide

/-- For `n = 2` servers with `\lambda_2 \ne 0`, `heteroStationaryDist ![\lambda_1, \lambda_2]` at
the identity permutation `(1, 2)` equals `heteroTwoServerPi12 \lambda_1 \lambda_2`. -/
theorem heteroStationaryDist_two_refl {lam₁ lam₂ : ℝ} (hlam₂ : lam₂ ≠ 0) :
    heteroStationaryDist ![lam₁, lam₂] (Equiv.refl (Fin 2)) = heteroTwoServerPi12 lam₁ lam₂ := by
  rw [heteroStationaryDist_def, heteroTwoServerPi12_def, Fin.prod_univ_two]
  have h0 : Finset.Ici (0 : Fin 2) = Finset.univ := by decide
  have h1 : Finset.Ici (1 : Fin 2) = {1} := by decide
  rw [h0, h1, Fin.sum_univ_two, Finset.sum_singleton]
  simp [hlam₂]

/-- For `n = 2` servers with `\lambda_1 \ne 0`, `heteroStationaryDist ![\lambda_1, \lambda_2]` at
`Equiv.swap 0 1` (state `(2, 1)`) equals `heteroTwoServerPi21 \lambda_1 \lambda_2`. -/
theorem heteroStationaryDist_two_swap {lam₁ lam₂ : ℝ} (hlam₁ : lam₁ ≠ 0) :
    heteroStationaryDist ![lam₁, lam₂] (Equiv.swap 0 1) = heteroTwoServerPi21 lam₁ lam₂ := by
  rw [heteroStationaryDist_def, heteroTwoServerPi21_def, Fin.prod_univ_two]
  have h0 : Finset.Ici (0 : Fin 2) = Finset.univ := by decide
  have h1 : Finset.Ici (1 : Fin 2) = {1} := by decide
  rw [h0, h1, Fin.sum_univ_two, Finset.sum_singleton]
  simp [hlam₁, add_comm]

/-- For `n = 2` servers, `shsAverageAoI v` is the sum of the two monitor-age components
`v 1 0 + v (Equiv.swap 0 1) 0`. -/
theorem shsAverageAoI_two (v : PermState 2 → Fin 3 → ℝ) :
    shsAverageAoI v = v 1 0 + v (Equiv.swap 0 1) 0 := by
  rw [shsAverageAoI_def, ← heteroTwoPermEquiv.sum_comp, Fin.sum_univ_two]; rfl

/-- Construct an age-rank correlation family `v : PermState 2 → Fin 3 → ℝ` from the 6 variables
`(v_{(1,2),0}, v_{(1,2),1}, v_{(1,2),2}, v_{(2,1),0}, v_{(2,1),2}, v_{(2,1),1})`. -/
def heteroTwoServerVec (v12_0 v12_1 v12_2 v21_0 v21_2 v21_1 : ℝ) : PermState 2 → Fin 3 → ℝ :=
  fun q ↦ if q = Equiv.refl (Fin 2) then ![v12_0, v12_1, v12_2] else ![v21_0, v21_2, v21_1]

/-- Ordering bijection of the `6 = (2+1)!` state-coordinate pairs `(q, i) \in PermState 2 × Fin 3`
given by `((1,2),0), ((1,2),1), ((1,2),2), ((2,1),0), ((2,1),2), ((2,1),1)`. -/
def heteroTwoServerIdx : Fin 6 ≃ PermState 2 × Fin 3 where
  toFun := ![(1, 0), (1, 1), (1, 2), (Equiv.swap 0 1, 0), (Equiv.swap 0 1, 1), (Equiv.swap 0 1, 2)]
  invFun p := if p.1 = Equiv.refl (Fin 2) then
      Fin.cases 0 (Fin.cases 1 (fun _ ↦ 2)) p.2
    else
      Fin.cases 3 (Fin.cases 4 (fun _ ↦ 5)) p.2
  left_inv := by decide
  right_inv := by
    rintro ⟨q, i⟩
    rcases permState_two_eq_refl_or_swap q with rfl | rfl <;> fin_cases i <;> decide

/-- The `6 \times 6` two-server coefficient matrix `heteroTwoServerMatrixT` coincides with the
specialized general coefficient matrix `heteroMatrixT 2 ![\lambda_1, \lambda_2] ![\mu_1, \mu_2]`
along `heteroTwoServerIdx`. -/
theorem heteroTwoServerMatrixT_eq_submatrix_heteroMatrixT (lam₁ lam₂ μ₁ μ₂ : ℝ) :
    heteroTwoServerMatrixT lam₁ lam₂ μ₁ μ₂ =
      (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]).submatrix
        heteroTwoServerIdx heteroTwoServerIdx := by
  suffices hmv : ∀ x : Fin 6 → ℝ,
      Matrix.mulVec (heteroTwoServerMatrixT lam₁ lam₂ μ₁ μ₂) x =
        Matrix.mulVec ((heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]).submatrix
          heteroTwoServerIdx heteroTwoServerIdx) x by
    ext r c
    simpa [Matrix.mulVec, dotProduct] using congr_fun (hmv (fun j ↦ if j = c then 1 else 0)) r
  intro x
  let v : PermState 2 → Fin 3 → ℝ := fun q i ↦ x (heteroTwoServerIdx.symm (q, i))
  have hsub : ∀ r : Fin 6,
      Matrix.mulVec ((heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]).submatrix
        heteroTwoServerIdx heteroTwoServerIdx) x r =
      Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) (fun idx ↦ v idx.1 idx.2)
        (heteroTwoServerIdx r) := by
    intro r
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    refine (heteroTwoServerIdx.sum_comp
      (fun idx ↦ heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂] (heteroTwoServerIdx r) idx *
        v idx.1 idx.2)).trans ?_
    exact Finset.sum_congr rfl fun c _ ↦ by simp [v]
  have hf1 : Finset.univ.filter (fun l : Fin 2 ↦ 1 ≤ l.val) = {1} := by decide
  have hl1 : Finset.univ.filter (fun l : Fin 2 ↦ l < (1 : Fin 2)) = {0} := by decide
  have hc0 : (cycleFrontPerm 2 1).symm 0 = 1 := by ext; simp
  have hc1 : (cycleFrontPerm 2 1).symm 1 = 0 := by ext; simp
  have hh1 : permHInv (1 : Fin 2) (1 : PermState 2) = Equiv.swap 0 1 := by
    ext m; rw [permHInv_def]; fin_cases m <;> simp [hc0, hc1]
  have hhs : permHInv (1 : Fin 2) (Equiv.swap 0 1) = 1 := by
    ext m; rw [permHInv_def]; fin_cases m <;> simp [hc0, hc1]
  have hsh : Fin.succ (heteroShiftIndex (1 : Fin 2) 1) = 1 := by ext; simp
  have hv_vals : v 1 0 = x 0 ∧ v 1 1 = x 1 ∧ v 1 2 = x 2 ∧
      v (Equiv.swap 0 1) 0 = x 3 ∧ v (Equiv.swap 0 1) 1 = x 4 ∧ v (Equiv.swap 0 1) 2 = x 5 :=
    ⟨congr_arg x (heteroTwoServerIdx.symm_apply_apply 0),
     congr_arg x (heteroTwoServerIdx.symm_apply_apply 1),
     congr_arg x (heteroTwoServerIdx.symm_apply_apply 2),
     congr_arg x (heteroTwoServerIdx.symm_apply_apply 3),
     congr_arg x (heteroTwoServerIdx.symm_apply_apply 4),
     congr_arg x (heteroTwoServerIdx.symm_apply_apply 5)⟩
  rcases hv_vals with ⟨hv0, hv1, hv2, hv3, hv4, hv5⟩
  ext r; rw [hsub r]
  fin_cases r
  · conv_lhs => simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change _ = Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) _ (1, 0)
    rw [mulVec_heteroMatrixT_zero, hf1]
    simp only [Fin.sum_univ_two, Finset.sum_singleton, heteroFirstRate_eq, hh1,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hv0, hv1, hv2, hv3]
    have h0 : (1 : PermState 2) 0 = 0 := rfl
    have h1 : (1 : PermState 2) 1 = 1 := rfl
    simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · conv_lhs => simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change _ = Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) _ (1, Fin.succ 0)
    rw [mulVec_heteroMatrixT_succ_zero _ _ _ _ _ _ rfl]
    simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, hv1]
    have h0 : (1 : PermState 2) 0 = 0 := rfl
    have h1 : (1 : PermState 2) 1 = 1 := rfl
    simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one]
  · conv_lhs => simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change _ = Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) _ (1, Fin.succ 1)
    rw [mulVec_heteroMatrixT_succ_pos _ _ _ _ _ _ (by decide), hf1, hl1]
    simp only [Finset.sum_singleton, heteroFirstRate_eq, hh1, hsh, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hv1, hv2, hv4]
    have h0 : (1 : PermState 2) 0 = 0 := rfl
    have h1 : (1 : PermState 2) 1 = 1 := rfl
    simp only [h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · conv_lhs => simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change _ = Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) _ (Equiv.swap 0 1, 0)
    rw [mulVec_heteroMatrixT_zero, hf1]
    simp only [Fin.sum_univ_two, Finset.sum_singleton, heteroFirstRate_eq, hhs,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hv0, hv3, hv4, hv5, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · conv_lhs => simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change _ = Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) _
        (Equiv.swap 0 1, Fin.succ 0)
    rw [mulVec_heteroMatrixT_succ_zero _ _ _ _ _ _ rfl]
    simp only [Fin.sum_univ_two, Fin.succ_zero_eq_one, hv4, Equiv.swap_apply_left,
      Equiv.swap_apply_right, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · conv_lhs => simp [heteroTwoServerMatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    change _ = Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) _
        (Equiv.swap 0 1, Fin.succ 1)
    rw [mulVec_heteroMatrixT_succ_pos _ _ _ _ _ _ (by decide), hf1, hl1]
    simp only [Finset.sum_singleton, heteroFirstRate_eq, hhs, hsh, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, hv1, hv4, hv5, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Equivalence between `IsHeteroGeneralEqSolution 2 ![\lambda_1, \lambda_2] ![\mu_1, \mu_2] v` and
the 6-variable `n = 2` SHS system `IsHeteroTwoServerSHSSolution` on `(v 1 0, v 1 1, v 1 2,
v (Equiv.swap 0 1) 0, v (Equiv.swap 0 1) 1, v (Equiv.swap 0 1) 2)`. -/
theorem isHeteroGeneralEqSolution_two_iff {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (v : PermState 2 → Fin 3 → ℝ) :
    IsHeteroGeneralEqSolution 2 ![lam₁, lam₂] ![μ₁, μ₂] v ↔
      IsHeteroTwoServerSHSSolution lam₁ lam₂ μ₁ μ₂
        (v 1 0) (v 1 1) (v 1 2)
        (v (Equiv.swap 0 1) 0) (v (Equiv.swap 0 1) 1) (v (Equiv.swap 0 1) 2) := by
  rw [isHeteroGeneralEqSolution_iff_mulVec_heteroMatrixT, ← heteroTwoServerMatrixT_mulVec_iff,
    heteroTwoServerMatrixT_eq_submatrix_heteroMatrixT, funext_iff, funext_iff,
    heteroTwoServerIdx.symm.forall_congr_left, Equiv.symm_symm]
  let x : Fin 6 → ℝ :=
    ![v 1 0, v 1 1, v 1 2, v (Equiv.swap 0 1) 0, v (Equiv.swap 0 1) 1, v (Equiv.swap 0 1) 2]
  have hx : ∀ idx : PermState 2 × Fin 3, x (heteroTwoServerIdx.symm idx) = v idx.1 idx.2 := by
    rintro ⟨q, i⟩
    rcases permState_two_eq_refl_or_swap q with rfl | rfl <;> fin_cases i
    · exact congr_arg x (heteroTwoServerIdx.symm_apply_apply 0)
    · exact congr_arg x (heteroTwoServerIdx.symm_apply_apply 1)
    · exact congr_arg x (heteroTwoServerIdx.symm_apply_apply 2)
    · exact congr_arg x (heteroTwoServerIdx.symm_apply_apply 3)
    · exact congr_arg x (heteroTwoServerIdx.symm_apply_apply 4)
    · exact congr_arg x (heteroTwoServerIdx.symm_apply_apply 5)
  refine forall_congr' fun r ↦ ?_
  have hmv : Matrix.mulVec ((heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]).submatrix
      heteroTwoServerIdx heteroTwoServerIdx) x r =
      Matrix.mulVec (heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂]) (fun idx ↦ v idx.1 idx.2)
        (heteroTwoServerIdx r) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact (Finset.sum_congr rfl fun c _ ↦ by
      rw [← hx (heteroTwoServerIdx c), Equiv.symm_apply_apply]).trans
      (heteroTwoServerIdx.sum_comp
        (fun idx ↦ heteroMatrixT 2 ![lam₁, lam₂] ![μ₁, μ₂] (heteroTwoServerIdx r) idx *
          v idx.1 idx.2))
  have hpi : heteroPiVec 2 ![lam₁, lam₂] (heteroTwoServerIdx r) =
      ![heteroTwoServerPi12 lam₁ lam₂, heteroTwoServerPi12 lam₁ lam₂,
        heteroTwoServerPi12 lam₁ lam₂, heteroTwoServerPi21 lam₁ lam₂,
        heteroTwoServerPi21 lam₁ lam₂, heteroTwoServerPi21 lam₁ lam₂] r := by
    have h1 : heteroStationaryDist ![lam₁, lam₂] 1 = heteroTwoServerPi12 lam₁ lam₂ :=
      heteroStationaryDist_two_refl (ne_of_gt hlam₂)
    have hs := heteroStationaryDist_two_swap (lam₂ := lam₂) (ne_of_gt hlam₁)
    fin_cases r <;> dsimp [heteroTwoServerIdx] <;> rw [heteroPiVec_apply] <;>
      first | exact h1 | exact hs
  rw [hmv, hpi]

/-- For `n = 2` servers with strictly positive arrival and service rates, every solution `v` of
`IsHeteroGeneralEqSolution 2 ![\lambda_1, \lambda_2] ![\mu_1, \mu_2]` has average AoI
`shsAverageAoI v = heteroTwoServerAoI \lambda_1 \lambda_2 \mu_1 \mu_2`. -/
theorem heteroGeneral_two_servers_aoi_eq {lam₁ lam₂ μ₁ μ₂ : ℝ} {v : PermState 2 → Fin 3 → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hsol : IsHeteroGeneralEqSolution 2 ![lam₁, lam₂] ![μ₁, μ₂] v) :
    shsAverageAoI v = heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by
  rw [shsAverageAoI_two]
  exact heteroTwoServer_average_aoi_eq hlam₁ hlam₂ hμ₁ hμ₂
    ((isHeteroGeneralEqSolution_two_iff hlam₁ hlam₂ v).mp hsol)

/-- Existence of a non-negative Yates SHS solution on `heteroSHS 2 ![\lambda_1, \lambda_2]
![\mu_1, \mu_2]` for all `\lambda_1, \lambda_2, \mu_1, \mu_2 > 0`. -/
theorem exists_isYatesSolution_heteroSHS_two {lam₁ lam₂ μ₁ μ₂ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) :
    ∃ v : PermState 2 → Fin 3 → ℝ,
      (heteroSHS 2 ![lam₁, lam₂] ![μ₁, μ₂]).IsYatesSolution
        (heteroStationaryDist ![lam₁, lam₂]) v := by
  let w := heteroTwoServerVec
    (heteroTwoServerV12_0 lam₁ lam₂ μ₁ μ₂) (heteroTwoServerV12_1 lam₁ lam₂)
    (heteroTwoServerV12_2 lam₁ lam₂ μ₁) (heteroTwoServerV21_0 lam₁ lam₂ μ₁ μ₂)
    (heteroTwoServerV21_2 lam₁ lam₂) (heteroTwoServerV21_1 lam₁ lam₂ μ₂)
  refine ⟨heteroUnreorder w, ?_⟩
  rw [isYatesSolution_heteroSHS_iff, heteroReorder_heteroUnreorder]
  refine ⟨fun q i ↦ ?_, ?_⟩
  · rcases permState_two_eq_refl_or_swap q with rfl | rfl <;> fin_cases i <;>
      dsimp [w, heteroTwoServerVec]
    · exact le_of_lt (heteroTwoServerV12_0_pos hlam₁ hlam₂ hμ₁ hμ₂)
    · exact le_of_lt (heteroTwoServerV12_1_pos hlam₁ hlam₂)
    · exact le_of_lt (heteroTwoServerV12_2_pos hlam₁ hlam₂ hμ₁)
    · exact le_of_lt (heteroTwoServerV21_0_pos hlam₁ hlam₂ hμ₁ hμ₂)
    · exact le_of_lt (heteroTwoServerV21_2_pos hlam₁ hlam₂)
    · exact le_of_lt (heteroTwoServerV21_1_pos hlam₁ hlam₂ hμ₂)
  · rw [isHeteroGeneralEqSolution_two_iff hlam₁ hlam₂]
    have h1 : (1 : PermState 2) = Equiv.refl (Fin 2) := rfl
    have hne : ¬ (Equiv.swap (0 : Fin 2) 1 = Equiv.refl (Fin 2)) := by decide
    simpa [w, heteroTwoServerVec, h1, hne] using
      isHeteroTwoServerSHSSolution_explicit hlam₁ hlam₂ hμ₁ hμ₂

/-- For `n = 2` servers with strictly positive arrival and service rates, every Yates SHS solution
`v` of `heteroSHS 2 ![\lambda_1, \lambda_2] ![\mu_1, \mu_2]` under
`heteroStationaryDist ![\lambda_1, \lambda_2]` has
`shsAverageAoI v = heteroTwoServerAoI \lambda_1 \lambda_2 \mu_1 \mu_2`. -/
theorem heteroSHS_two_servers_aoi_eq {lam₁ lam₂ μ₁ μ₂ : ℝ} {v : PermState 2 → Fin 3 → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hsol : (heteroSHS 2 ![lam₁, lam₂] ![μ₁, μ₂]).IsYatesSolution
      (heteroStationaryDist ![lam₁, lam₂]) v) :
    shsAverageAoI v = heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂ := by
  rw [← shsAverageAoI_heteroReorder]
  exact heteroGeneral_two_servers_aoi_eq hlam₁ hlam₂ hμ₁ hμ₂
    ((isYatesSolution_heteroSHS_iff 2 ![lam₁, lam₂] ![μ₁, μ₂] v).mp hsol).2

/-- Forward moment-trajectory average Age of Information for `n = 2` heterogeneous servers: for
any moment trajectory `(\pi, v_{\mathrm{traj}})` of
`heteroSHS 2 ![\lambda_1, \lambda_2] ![\mu_1, \mu_2]` whose discrete-state probabilities converge
to `heteroStationaryDist ![\lambda_1, \lambda_2]`, the expected monitor age
`t \mapsto \sum_q v_{\mathrm{traj}}(t, q, 0)` has both ensemble-average and time-average Age of
Information equal to `heteroTwoServerAoI \lambda_1 \lambda_2 \mu_1 \mu_2`. -/
theorem heteroTwoServer_trajectory_average_aoi_eq {lam₁ lam₂ μ₁ μ₂ : ℝ}
    {π : ℝ → PermState 2 → ℝ} {v_traj : ℝ → PermState 2 → Fin 3 → ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hODE : (heteroSHS 2 ![lam₁, lam₂] ![μ₁, μ₂]).IsSHSMomentODE π v_traj)
    (hπ_lim : ∀ q, Tendsto (fun t ↦ π t q) atTop
      (nhds (heteroStationaryDist ![lam₁, lam₂] q))) :
    HasEnsembleAverageAoI (fun t ↦ ∑ q : PermState 2, v_traj t q 0)
      (heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂) ∧
    HasTimeAverageAoI (fun t ↦ ∑ q : PermState 2, v_traj t q 0)
      (heteroTwoServerAoI lam₁ lam₂ μ₁ μ₂) := by
  have hlam : ∀ i : Fin 2, 0 < (![lam₁, lam₂] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> [exact hlam₁; exact hlam₂]
  have hμ : ∀ i : Fin 2, 0 ≤ (![μ₁, μ₂] : Fin 2 → ℝ) i := by
    intro i; fin_cases i <;> [exact hμ₁.le; exact hμ₂.le]
  obtain ⟨v, hv_sol⟩ := exists_isYatesSolution_heteroSHS_two hlam₁ hlam₂ hμ₁ hμ₂
  obtain ⟨_, _, _, hens, htime⟩ :=
    (heteroSHS 2 ![lam₁, lam₂] ![μ₁, μ₂]).yates_shs_average_aoi
      (heteroSHS_rate_nonneg (fun i ↦ (hlam i).le) hμ)
      (heteroSHS_A_nonneg 2 ![lam₁, lam₂] ![μ₁, μ₂])
      (fun q i ↦ by rw [heteroSHS_b_apply, one_mul]; exact heteroStationaryDist_pos hlam q)
      (isStationaryDist_heteroSHS hlam) hv_sol hODE hπ_lim
  rw [heteroSHS_two_servers_aoi_eq hlam₁ hlam₂ hμ₁ hμ₂ hv_sol] at hens htime
  exact ⟨hens, htime⟩

end Papers.arxiv_2106_07247
end
