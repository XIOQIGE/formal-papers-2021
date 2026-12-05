module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Ma, Yuanxin Li, Yuejie Chi, "Beyond
   Procrustes: Balancing-Free Gradient Descent for Asymmetric Low-Rank Matrix Sensing",
   arXiv:2101.05113 (v1), https://arxiv.org/abs/2101.05113, DOI:
   https://doi.org/10.1109/TSP.2021.3051425. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_05113.Main
public import PaperLib.Analysis.Matrix.BalancedProcrustes
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Spectral Initialization, Projected Gradient Descent, and Global Convergence (`arXiv:2101.05113`)

This module formalizes the spectral initialization and rank-constrained projected gradient descent
(PGD) analysis from Section 2.3 (`results.tex`), proves the two errata disproofs for the
literal Section 2.3 formulas, establishes the repaired unscaled spectral initialization and hybrid
PGD-to-GD global convergence guarantees, and provides an explicit rectangular rank-`2` joint
non-vacuity witness under standard Lean axioms. Source paper:

- Cong Ma, Yuanxin Li, Yuejie Chi, *"Beyond Procrustes: Balancing-Free Gradient Descent for
  Asymmetric Low-Rank Matrix Sensing"*, `arXiv:2101.05113v1` (2021).

## Main declarations

- `Papers.arxiv_2101_05113.paperPGDFactors`, `Papers.arxiv_2101_05113.paperPGDFactors_zero`,
  `Papers.arxiv_2101_05113.paperPGDFactors_succ`,
  `Papers.arxiv_2101_05113.paperPGDFactors_one_eq_spectralInit`: literal `1/m`-scaled PGD
  iterates from `results.tex` and their coincidence with `spectralInit` at step `τ = 1`.
- `Papers.arxiv_2101_05113.pgd_paper_eq_nine_false_of_scaled_init`: counterexample showing that
  the literal `1/m` factor violates `eq:PGD` for every `τ ≥ 1` and places `spectralInit` outside
  `eq:init_basin` for every `0 < c₀ ≤ 1 / 5`.
- `Papers.arxiv_2101_05113.hybrid_pgd_bound_vacuous_tau_zero`: counterexample showing that for
  `r = 1`, `τ = 0` satisfies the unshifted logarithmic PGD lower bound of `results.tex` while
  leaving unregularized gradient descent trapped at `(0, 0)`.
- `Papers.arxiv_2101_05113.spectralInitUnscaled`,
  `Papers.arxiv_2101_05113.spectralInitUnscaled_def`,
  `Papers.arxiv_2101_05113.pgdFactors`, `Papers.arxiv_2101_05113.pgdFactors_zero`,
  `Papers.arxiv_2101_05113.pgdFactors_succ`,
  `Papers.arxiv_2101_05113.pgdFactors_one_eq_spectralInitUnscaled`: repaired unscaled spectral
  initialization and unit-step PGD factor iterates.
- `Papers.arxiv_2101_05113.pgdFactors_frobenius_contraction`,
  `Papers.arxiv_2101_05113.pgdFactors_orthAlignDist_le`: Frobenius contraction and balanced
  Procrustes orthogonal alignment bound (`eq:PGD` repair).
- `Papers.arxiv_2101_05113.spectralInitUnscaled_global_convergence_of`,
  `Papers.arxiv_2101_05113.spectralInitUnscaled_global_convergence`: global linear convergence
  from one-step unscaled spectral initialization.
- `Papers.arxiv_2101_05113.hybrid_pgd_gd_global_convergence_of`,
  `Papers.arxiv_2101_05113.hybrid_pgd_gd_global_convergence`: repaired hybrid PGD-to-GD global
  convergence with iteration threshold `τ ≥ 1 + c₁ log(κ ^ (3 / 2) * ‖M⋆‖ / σmin) / log(δ_c⁻¹)`.
- `Papers.arxiv_2101_05113.joint_nonvacuity_witness`: explicit rectangular rank-`2` witness
  (`n₁ = 3`, `n₂ = 2`, `r = 2`, `σ = [4, 1]`, `κ = 4`, `δ = 10⁻¹⁰ > 0`) jointly satisfying
  `matrix_sensing_convergence_of`, `spectralInitUnscaled_global_convergence_of`, and
  `hybrid_pgd_gd_global_convergence_of` at `τ = 2`.

## Source correspondence

- `results.tex:94-96,136,159-191`:
  - `alg:matrix_sensing` (`results.tex:94-96`) and `eq:init_basin` (`results.tex:136`):
    `spectralInitUnscaled`, `spectralInitUnscaled_global_convergence_of`,
    `spectralInitUnscaled_global_convergence`, `pgd_paper_eq_nine_false_of_scaled_init`.
  - `thm:matrix_sensing` (`results.tex:129-144`) and `eq:PGD` (`results.tex:165-189`):
    `paperPGDFactors`, `pgdFactors`, `pgdFactors_frobenius_contraction`,
    `pgdFactors_orthAlignDist_le`, `hybrid_pgd_gd_global_convergence_of`,
    `hybrid_pgd_gd_global_convergence`, `hybrid_pgd_bound_vacuous_tau_zero`.

## Formalization Notes

Two literal discrepancies in `arXiv:2101.05113v1` Section 2.3 (`results.tex:96,165,188`) are
formally refuted and repaired:

1. **Extraneous `1/m` factor in `alg:matrix_sensing` (`results.tex:96`) and `eq:PGD`
   (`results.tex:165`)**: Under the paper's RIP normalization
   `(1 - δ) ‖M‖_F² ≤ ‖𝒜(M)‖₂² ≤ (1 + δ) ‖M‖_F²`, `𝒜* 𝒜` approximates the identity rather than
   `m · I`. Retaining `1/m` in `paperPGDFactors` and `spectralInit` causes `M_τ` to converge to a
   strictly biased scalar multiple of `M⋆` when `m ≠ 1` even at `δ = 0`
   (`pgd_paper_eq_nine_false_of_scaled_init`). Omitting `1/m` (`spectralInitUnscaled`,
   `pgdFactors`) restores the contraction bound (`pgdFactors_orthAlignDist_le`) and global
   convergence.
2. **Missing `+ 1` offset in the hybrid PGD iteration lower bound (`results.tex:188`)**: The
   literal bound `τ ≥ c₁ log(κ ^ (3 / 2) * ‖M⋆‖_F / σ_min) / log(δ_c⁻¹)` allows `τ = 0`
   whenever `κ = 1` and `‖M⋆‖_F = σ_min` (e.g., rank `r = 1`), where `Z₀ = (0, 0)` violates
   `eq:init_basin` and unregularized gradient descent stays fixed at `(0, 0)`
   (`hybrid_pgd_bound_vacuous_tau_zero`). Requiring
   `τ ≥ 1 + c₁ log(κ ^ (3 / 2) * ‖M⋆‖_F / σ_min) / log(δ_c⁻¹)` restores global convergence
   (`hybrid_pgd_gd_global_convergence_of`, `hybrid_pgd_gd_global_convergence`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2101_05113

section PaperLiteralPGD

/-- Literal `1/m`-scaled projected gradient descent factor sequence from `results.tex`
(`eq:PGD`), initialized at `0` and applying `Matrix.balancedFactors` at each step. -/
noncomputable def paperPGDFactors {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    ℕ → Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ
  | 0 => Matrix.balancedFactors h₁ h₂ 0
  | τ + 1 =>
    let Z := paperPGDFactors h₁ h₂ A y τ
    let M := Z.1 * Z.2ᵀ
    Matrix.balancedFactors h₁ h₂
      (M - (1 / (m : ℝ)) • Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M - y))

/-- Base case of `paperPGDFactors` at `τ = 0`. -/
@[simp]
theorem paperPGDFactors_zero {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    paperPGDFactors h₁ h₂ A y 0 = Matrix.balancedFactors h₁ h₂ 0 := by
  rfl

/-- Recursive step of `paperPGDFactors`. -/
@[simp]
theorem paperPGDFactors_succ {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) (τ : ℕ) :
    paperPGDFactors h₁ h₂ A y (τ + 1) =
      Matrix.balancedFactors h₁ h₂
        ((paperPGDFactors h₁ h₂ A y τ).1 * (paperPGDFactors h₁ h₂ A y τ).2ᵀ -
          (1 / (m : ℝ)) • Matrix.matrixRIPAdjoint A
            (Matrix.matrixRIPOp A
              ((paperPGDFactors h₁ h₂ A y τ).1 * (paperPGDFactors h₁ h₂ A y τ).2ᵀ) - y)) := by
  rfl

/-- At `τ = 1`, the literal `1/m`-scaled PGD iterate `paperPGDFactors` coincides with the spectral
initialization `spectralInit` from `alg:matrix_sensing`. -/
theorem paperPGDFactors_one_eq_spectralInit {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    paperPGDFactors h₁ h₂ A y 1 = spectralInit h₁ h₂ A y := by
  have hZ0 : (paperPGDFactors h₁ h₂ A y 0).1 * (paperPGDFactors h₁ h₂ A y 0).2ᵀ = 0 := by
    rw [paperPGDFactors_zero]
    exact Matrix.balancedFactors_mul_transpose_eq_of_rank_le h₁ h₂ (by simp)
  have hneg : Matrix.matrixRIPAdjoint A (-y) = -Matrix.matrixRIPAdjoint A y := by
    simpa only [neg_one_smul] using Matrix.matrixRIPAdjoint_smul A (-1 : ℝ) y
  have hsub : (0 : Fin m → ℝ) - y = -y := zero_sub y
  have harg : (0 : Matrix (Fin n₁) (Fin n₂) ℝ) -
      (1 / (m : ℝ)) • Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A 0 - y) =
      (1 / (m : ℝ)) • Matrix.matrixRIPAdjoint A y := by
    rw [Matrix.matrixRIPOp_zero, hsub, hneg, smul_neg, sub_neg_eq_add, zero_add]
  rw [paperPGDFactors_succ, hZ0, harg, Matrix.balancedFactors_def, spectralInit_def]
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
  · simp [Matrix.mul_diagonal]
  · simp [Matrix.mul_diagonal]

end PaperLiteralPGD

section RepairedDefinitions

/-- Repaired unscaled spectral initialization `(X₀, Y₀) = (U_r Σ_r^{1/2}, V_r Σ_r^{1/2})` from
the top-`r` singular triplets of `𝒜*(y)` without the `1/m` normalization factor
(`alg:matrix_sensing` repair). -/
noncomputable def spectralInitUnscaled {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ :=
  Matrix.balancedFactors h₁ h₂ (Matrix.matrixRIPAdjoint A y)

/-- Definitional expansion of `spectralInitUnscaled`. -/
theorem spectralInitUnscaled_def {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    spectralInitUnscaled h₁ h₂ A y =
      Matrix.balancedFactors h₁ h₂ (Matrix.matrixRIPAdjoint A y) := by
  rfl

/-- Repaired unit-step projected gradient descent factor sequence matching the RIP normalization
of `Matrix.IsMatrixRIP`, initialized at `0` (`eq:PGD` repair). -/
noncomputable def pgdFactors {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    ℕ → Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ
  | 0 => Matrix.balancedFactors h₁ h₂ 0
  | τ + 1 =>
    let Z := pgdFactors h₁ h₂ A y τ
    let M := Z.1 * Z.2ᵀ
    Matrix.balancedFactors h₁ h₂
      (M - Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M - y))

/-- Base case of `pgdFactors` at `τ = 0`. -/
@[simp]
theorem pgdFactors_zero {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    pgdFactors h₁ h₂ A y 0 = Matrix.balancedFactors h₁ h₂ 0 := by
  rfl

/-- Recursive step of `pgdFactors`. -/
@[simp]
theorem pgdFactors_succ {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) (τ : ℕ) :
    pgdFactors h₁ h₂ A y (τ + 1) =
      Matrix.balancedFactors h₁ h₂
        ((pgdFactors h₁ h₂ A y τ).1 * (pgdFactors h₁ h₂ A y τ).2ᵀ -
          Matrix.matrixRIPAdjoint A
            (Matrix.matrixRIPOp A
              ((pgdFactors h₁ h₂ A y τ).1 * (pgdFactors h₁ h₂ A y τ).2ᵀ) - y)) := by
  rfl

/-- At `τ = 1`, the repaired unit-step PGD iterate `pgdFactors` coincides with
`spectralInitUnscaled`. -/
theorem pgdFactors_one_eq_spectralInitUnscaled {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ) :
    pgdFactors h₁ h₂ A y 1 = spectralInitUnscaled h₁ h₂ A y := by
  have hZ0 : (pgdFactors h₁ h₂ A y 0).1 * (pgdFactors h₁ h₂ A y 0).2ᵀ = 0 := by
    rw [pgdFactors_zero]
    exact Matrix.balancedFactors_mul_transpose_eq_of_rank_le h₁ h₂ (by simp)
  have hneg : Matrix.matrixRIPAdjoint A (-y) = -Matrix.matrixRIPAdjoint A y := by
    simpa only [neg_one_smul] using Matrix.matrixRIPAdjoint_smul A (-1 : ℝ) y
  have hsub : (0 : Fin m → ℝ) - y = -y := zero_sub y
  have harg : (0 : Matrix (Fin n₁) (Fin n₂) ℝ) -
      Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A 0 - y) =
      Matrix.matrixRIPAdjoint A y := by
    rw [Matrix.matrixRIPOp_zero, hsub, hneg, sub_neg_eq_add, zero_add]
  rw [pgdFactors_succ, hZ0, harg, spectralInitUnscaled_def]

end RepairedDefinitions

section Section23ErrataDisproofs

private lemma balancedFactors_zero_eq {n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) :
    Matrix.balancedFactors h₁ h₂ (0 : Matrix (Fin n₁) (Fin n₂) ℝ) = (0, 0) := by
  have hD := Matrix.isOrderedThinSVD_canonicalThinSVD (0 : Matrix (Fin n₁) (Fin n₂) ℝ)
  have hs_zero : ∀ k : Fin r,
      (Matrix.canonicalThinSVD (0 : Matrix (Fin n₁) (Fin n₂) ℝ)).s
        (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) = 0 := by
    intro k
    have hnonneg : 0 ≤ (Matrix.canonicalThinSVD (0 : Matrix (Fin n₁) (Fin n₂) ℝ)).s
        (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) := hD.1.2.2.1 _
    have hnotpos : ¬ 0 < (Matrix.canonicalThinSVD (0 : Matrix (Fin n₁) (Fin n₂) ℝ)).s
        (Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩) k) := by
      rw [hD.singularValues_pos_iff_lt_rank, Matrix.rank_zero]
      omega
    exact le_antisymm (not_lt.mp hnotpos) hnonneg
  refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_)
  · simp [Matrix.balancedFactors_fst_apply, hs_zero j]
  · simp [Matrix.balancedFactors_snd_apply, hs_zero j]

private lemma frobenius_norm_sq_fin_one (M : Matrix (Fin 1) (Fin 1) ℝ) :
    ‖M‖ ^ 2 = M 0 0 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp [sq]

private lemma frobenius_norm_fin_one_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [frobenius_norm_sq_fin_one]
  simp

private def unitGroundTruthOne : GroundTruthSVD 1 1 1 where
  Mstar := 1
  Ustar := 1
  Vstar := 1
  sigma := fun _ ↦ 1
  hu := by simp
  hv := by simp
  hsigma_pos := fun _ ↦ zero_lt_one
  hsigma_anti := fun _ _ _ ↦ le_rfl
  hMstar := by simp

private lemma unitGroundTruthOne_xstar : unitGroundTruthOne.Xstar = 1 := by
  ext i j
  simp [GroundTruthSVD.xstar_def, unitGroundTruthOne]

private lemma unitGroundTruthOne_ystar : unitGroundTruthOne.Ystar = 1 := by
  ext i j
  simp [GroundTruthSVD.ystar_def, unitGroundTruthOne]

/-- **Erratum counterexample for literal `1/m` PGD (`eq:PGD`) and spectral initialization
(`alg:matrix_sensing`, `eq:init_basin`)**: on `n₁ = 1, n₂ = 1, r = 1, m = 2` with `M⋆ = 1` and
`A_i = (1 / √2) • 1`, `A` satisfies rank-`4r` RIP with `δ = 0`, yet for every `τ ≥ 1` and `c₂`,
`paperPGDFactors` violates the `eq:PGD` alignment bound, and at `τ = 1` `spectralInit` fails
`eq:init_basin` for every `0 < c₀ ≤ 1 / 5`. -/
theorem pgd_paper_eq_nine_false_of_scaled_init :
    ∃ (gt : GroundTruthSVD 1 1 1) (A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ),
      gt.Mstar = 1 ∧
      Matrix.IsMatrixRIP A (4 * 1) 0 ∧
      (∀ τ : ℕ, 1 ≤ τ → ∀ c₂ : ℝ,
        let Z := paperPGDFactors (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar) τ
        c₂ * (2 * (0 : ℝ)) ^ τ * (‖gt.Mstar‖ / Real.sqrt (gt.sigmaMin (le_refl 1))) <
          orthAlignDist (stackFactors Z.1 Z.2) (stackFactors gt.Xstar gt.Ystar)) ∧
      (∀ c₀ : ℝ, 0 < c₀ → c₀ ≤ 1 / 5 →
        let Z₀ := spectralInit (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar)
        c₀ * (gt.kappa (le_refl 1)) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin (le_refl 1)) <
          orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar)) := by
  let gt : GroundTruthSVD 1 1 1 := unitGroundTruthOne
  let A : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ (1 / Real.sqrt 2) • 1
  have hRIP : Matrix.IsMatrixRIP A (4 * 1) 0 := by
    rw [Matrix.isMatrixRIP_iff]
    refine ⟨le_rfl, fun M _ ↦ ?_⟩
    have hnorm : ‖WithLp.toLp 2 (Matrix.matrixRIPOp A M)‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, frobenius_norm_sq_fin_one]
      have hent : ∀ k : Fin 2, ‖(Matrix.matrixRIPOp A M) k‖ ^ 2 = (1 / 2 : ℝ) * M 0 0 ^ 2 := by
        intro k
        rw [Matrix.matrixRIPOp_apply, Matrix.frobenius_real_inner_eq_sum_mul]
        have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        simp only [A, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_one, Matrix.one_apply_eq,
          mul_one, Real.norm_eq_abs, sq_abs, mul_pow, one_div, inv_pow, hsq2]
      rw [hent 0, hent 1]
      ring
    rw [hnorm, sub_zero, add_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hAA_id : ∀ M : Matrix (Fin 1) (Fin 1) ℝ,
      Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M) = M := by
    intro M
    ext i j
    have hi : i = 0 := Subsingleton.elim i 0
    have hj : j = 0 := Subsingleton.elim j 0
    subst hi hj
    rw [Matrix.matrixRIPAdjoint_def]
    simp only [Matrix.sum_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.matrixRIPOp_apply,
      Matrix.frobenius_real_inner_eq_sum_mul, A, Fin.sum_univ_one, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Fin.isValue]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hsq : (1 / Real.sqrt 2) * (M 0 0 * (1 / Real.sqrt 2)) = (1 / 2 : ℝ) * M 0 0 := by
      calc
        (1 / Real.sqrt 2) * (M 0 0 * (1 / Real.sqrt 2)) =
            M 0 0 / (Real.sqrt 2 * Real.sqrt 2) := by ring
        _ = (1 / 2 : ℝ) * M 0 0 := by rw [h2]; ring
    rw [show (1 / Real.sqrt 2) * M 0 0 * (1 / Real.sqrt 2) =
      (1 / Real.sqrt 2) * (M 0 0 * (1 / Real.sqrt 2)) by ring, hsq]
    ring
  have hprod : ∀ τ : ℕ,
      let Z := paperPGDFactors (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar) τ
      Z.1 * Z.2ᵀ = (1 - (1 / 2 : ℝ) ^ τ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro τ
    induction τ with
    | zero =>
      dsimp only
      rw [paperPGDFactors_zero,
        Matrix.balancedFactors_mul_transpose_eq_of_rank_le (le_refl 1) (le_refl 1) (by simp)]
      norm_num
    | succ τ ih =>
      dsimp only at ih ⊢
      rw [paperPGDFactors_succ]
      set Z := paperPGDFactors (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar) τ
      set M := Z.1 * Z.2ᵀ
      have hrank :
          (M - (1 / (2 : ℝ)) •
            Matrix.matrixRIPAdjoint A
              (Matrix.matrixRIPOp A M - Matrix.matrixRIPOp A gt.Mstar)).rank ≤ 1 :=
        (Matrix.rank_le_card_width _).trans (by simp)
      rw [show ((2 : ℕ) : ℝ) = 2 by norm_num,
        Matrix.balancedFactors_mul_transpose_eq_of_rank_le (le_refl 1) (le_refl 1) hrank]
      have hres : Matrix.matrixRIPAdjoint A
          (Matrix.matrixRIPOp A M - Matrix.matrixRIPOp A gt.Mstar) = M - gt.Mstar := by
        rw [← Matrix.matrixRIPOp_sub, hAA_id (M - gt.Mstar)]
      have hM_eq : M = (1 - (1 / 2 : ℝ) ^ τ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := ih
      have hgtM : gt.Mstar = (1 : Matrix (Fin 1) (Fin 1) ℝ) := rfl
      rw [hres, hM_eq, hgtM]
      ext i j
      fin_cases i; fin_cases j
      simp [pow_succ]
      ring
  refine ⟨gt, A, rfl, hRIP, ?_, ?_⟩
  · intro τ hτ c₂
    dsimp only
    set Z := paperPGDFactors (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar) τ
    have hpow0 : (2 * (0 : ℝ)) ^ τ = 0 := by
      rw [mul_zero, zero_pow (by omega : τ ≠ 0)]
    rw [hpow0, mul_zero, zero_mul]
    have hnonneg : 0 ≤ orthAlignDist (stackFactors Z.1 Z.2) (stackFactors gt.Xstar gt.Ystar) :=
      orthAlignDist_nonneg _ _
    refine lt_of_le_of_ne hnonneg (fun heq ↦ ?_)
    obtain ⟨Rhat, hRhat_eq, _⟩ :=
      exists_best_rotation (stackFactors Z.1 Z.2) (stackFactors gt.Xstar gt.Ystar)
    have hnorm0 : ‖stackFactors Z.1 Z.2 * (Rhat : Matrix (Fin 1) (Fin 1) ℝ) -
        stackFactors gt.Xstar gt.Ystar‖ = 0 := hRhat_eq.trans heq.symm
    have hsub0 : stackFactors Z.1 Z.2 * (Rhat : Matrix (Fin 1) (Fin 1) ℝ) -
        stackFactors gt.Xstar gt.Ystar = 0 := norm_eq_zero.mp hnorm0
    rw [stackFactors_mul, stackFactors_sub] at hsub0
    have hX : Z.1 * (Rhat : Matrix (Fin 1) (Fin 1) ℝ) = gt.Xstar := by
      ext i j
      have h0 := congrFun (congrFun hsub0 (Sum.inl i)) j
      simpa [sub_eq_zero] using h0
    have hY : Z.2 * (Rhat : Matrix (Fin 1) (Fin 1) ℝ) = gt.Ystar := by
      ext i j
      have h0 := congrFun (congrFun hsub0 (Sum.inr i)) j
      simpa [sub_eq_zero] using h0
    have hZZ : Z.1 * Z.2ᵀ = gt.Mstar := by
      calc
        Z.1 * Z.2ᵀ = Z.1 * ((Rhat : Matrix (Fin 1) (Fin 1) ℝ) *
            (Rhat : Matrix (Fin 1) (Fin 1) ℝ)ᵀ) * Z.2ᵀ := by
          rw [orthogonal_mul_transpose_self Rhat, Matrix.mul_one]
        _ = (Z.1 * (Rhat : Matrix (Fin 1) (Fin 1) ℝ)) *
            (Z.2 * (Rhat : Matrix (Fin 1) (Fin 1) ℝ))ᵀ := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = gt.Xstar * gt.Ystarᵀ := by rw [hX, hY]
        _ = gt.Mstar := gt.xstar_mul_ystar_transpose
    rw [hprod τ] at hZZ
    have h00 := congrFun (congrFun hZZ 0) 0
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, gt,
      unitGroundTruthOne] at h00
    have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ τ := by positivity
    linarith
  · intro c₀ _ hc₀_le
    dsimp only
    set Z₀ := spectralInit (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar)
    have hZ₀_eq : Z₀ =
        paperPGDFactors (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar) 1 :=
      (paperPGDFactors_one_eq_spectralInit (le_refl 1) (le_refl 1) A
        (Matrix.matrixRIPOp A gt.Mstar)).symm
    have hZ₀_prod : Z₀.1 * Z₀.2ᵀ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      rw [hZ₀_eq, hprod 1]
      norm_num
    obtain ⟨Rhat, hRhat_eq, _⟩ :=
      exists_best_rotation (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar)
    set R0 : Matrix (Fin 1) (Fin 1) ℝ := (Rhat : Matrix (Fin 1) (Fin 1) ℝ)
    set u : ℝ := (Z₀.1 * R0) 0 0
    set v : ℝ := (Z₀.2 * R0) 0 0
    have huv : u * v = 1 / 2 := by
      have hmat : (Z₀.1 * R0) * (Z₀.2 * R0)ᵀ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        calc
          (Z₀.1 * R0) * (Z₀.2 * R0)ᵀ = Z₀.1 * (R0 * R0ᵀ) * Z₀.2ᵀ := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
          _ = Z₀.1 * Z₀.2ᵀ := by
            rw [orthogonal_mul_transpose_self Rhat, Matrix.mul_one]
          _ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := hZ₀_prod
      have h00 := congrFun (congrFun hmat 0) 0
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.univ_unique,
        Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
      change u * v = 1 / 2
      simpa only [u, v, Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton] using by linarith
    have hsq_dist : orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar) ^ 2 =
        (u + v - 1) ^ 2 := by
      rw [← hRhat_eq, stackFactors_mul, stackFactors_sub, norm_sq_stackFactors,
        frobenius_norm_sq_fin_one, frobenius_norm_sq_fin_one]
      have hX0 : (Z₀.1 * R0 - gt.Xstar) 0 0 = u - 1 := by
        simp [u, gt, unitGroundTruthOne_xstar]
      have hY0 : (Z₀.2 * R0 - gt.Ystar) 0 0 = v - 1 := by
        simp [v, gt, unitGroundTruthOne_ystar]
      rw [hX0, hY0]
      nlinarith [huv]
    have hsum_sq : 2 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u - v), huv]
    have hdist_gt : (1 / 5 : ℝ) <
        orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar) := by
      by_contra hle
      push Not at hle
      have hsq_le : orthAlignDist (stackFactors Z₀.1 Z₀.2)
          (stackFactors gt.Xstar gt.Ystar) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (orthAlignDist_nonneg _ _) hle 2
      rw [hsq_dist] at hsq_le
      nlinarith [hsum_sq]
    have hκ : gt.kappa (le_refl 1) = 1 := by
      simp [GroundTruthSVD.kappa_def, GroundTruthSVD.sigmaMax_def, GroundTruthSVD.sigmaMin_def,
        gt, unitGroundTruthOne]
    have hσ : gt.sigmaMin (le_refl 1) = 1 := by
      simp [GroundTruthSVD.sigmaMin_def, gt, unitGroundTruthOne]
    rw [hκ, hσ, Real.one_rpow, Real.sqrt_one, mul_one, mul_one]
    exact lt_of_le_of_lt hc₀_le hdist_gt

/-- **Erratum counterexample for the unshifted hybrid PGD iteration lower bound (`results.tex`)**:
on `n₁ = 1, n₂ = 1, r = 1, m = 1` with `M⋆ = 1` and `A₀ = 1`, `A` satisfies rank-`4r` RIP with
`δ = 0`, yet for every `c₁ > 0` and `0 < δ_c < 1`:
1. `τ = 0` satisfies `(0 : ℝ) ≥ c₁ * log(κ ^ (3 / 2) * ‖M⋆‖ / σmin) / log(δ_c⁻¹)`;
2. `Z₀ = pgdFactors ... 0 = (0, 0)` violates `eq:init_basin` for every `c₀ ≤ 1`;
3. `sensingGDIter` initialized at `Z₀` remains `(0, 0)` for all step sizes `η` and all `t : ℕ`,
   with `invertibleAlignDist 0 gt.Xstar 0 gt.Ystar = √2`. -/
theorem hybrid_pgd_bound_vacuous_tau_zero :
    ∃ (gt : GroundTruthSVD 1 1 1) (A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ),
      gt.Mstar = 1 ∧
      Matrix.IsMatrixRIP A (4 * 1) 0 ∧
      ∀ {c₁ δ_c : ℝ}, 0 < c₁ → 0 < δ_c → δ_c < 1 →
        let Z₀ := pgdFactors (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar) 0
        (c₁ * Real.log (gt.kappa (le_refl 1) ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ /
            gt.sigmaMin (le_refl 1)) / Real.log δ_c⁻¹ ≤ (0 : ℝ)) ∧
        Z₀ = (0, 0) ∧
        (∀ c₀ : ℝ, c₀ ≤ 1 →
          c₀ * (gt.kappa (le_refl 1)) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin (le_refl 1)) <
            orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar)) ∧
        (∀ (η : ℝ) (t : ℕ),
          sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₀.1 Z₀.2 η t = (0, 0) ∧
          Matrix.invertibleAlignDist 0 gt.Xstar 0 gt.Ystar = Real.sqrt 2) := by
  let gt : GroundTruthSVD 1 1 1 := unitGroundTruthOne
  let A : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  have hRIP : Matrix.IsMatrixRIP A (4 * 1) 0 := by
    rw [Matrix.isMatrixRIP_iff]
    refine ⟨le_rfl, fun M _ ↦ ?_⟩
    have hnorm : ‖WithLp.toLp 2 (Matrix.matrixRIPOp A M)‖ ^ 2 = ‖M‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, frobenius_norm_sq_fin_one]
      simp [A, Matrix.matrixRIPOp_apply]
    rw [hnorm, sub_zero, add_zero, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hκ : gt.kappa (le_refl 1) = 1 := by
    simp [GroundTruthSVD.kappa_def, GroundTruthSVD.sigmaMax_def, GroundTruthSVD.sigmaMin_def,
      gt, unitGroundTruthOne]
  have hσ : gt.sigmaMin (le_refl 1) = 1 := by
    simp [GroundTruthSVD.sigmaMin_def, gt, unitGroundTruthOne]
  have hMnorm : ‖gt.Mstar‖ = 1 := frobenius_norm_fin_one_one
  refine ⟨gt, A, rfl, hRIP, fun {c₁ δ_c} _ _ _ ↦ ?_⟩
  have hZ₀_eq :
      pgdFactors (le_refl 1) (le_refl 1) A (Matrix.matrixRIPOp A gt.Mstar) 0 = (0, 0) := by
    rw [pgdFactors_zero]
    exact balancedFactors_zero_eq (le_refl 1) (le_refl 1)
  have horth : orthAlignDist (stackFactors (0 : Matrix (Fin 1) (Fin 1) ℝ) 0)
      (stackFactors gt.Xstar gt.Ystar) = Real.sqrt 2 := by
    obtain ⟨Rhat, hRhat_eq, _⟩ := exists_best_rotation
      (stackFactors (0 : Matrix (Fin 1) (Fin 1) ℝ) 0) (stackFactors gt.Xstar gt.Ystar)
    rw [← hRhat_eq, stackFactors_mul, Matrix.zero_mul, stackFactors_sub, zero_sub, zero_sub]
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
    rw [norm_sq_stackFactors, norm_neg, norm_neg, Real.sq_sqrt (by norm_num),
      unitGroundTruthOne_xstar, unitGroundTruthOne_ystar, frobenius_norm_fin_one_one]
    norm_num
  have hinv : Matrix.invertibleAlignDist 0 gt.Xstar 0 gt.Ystar = Real.sqrt 2 := by
    have hconst : ∀ P : Matrix (Fin 1) (Fin 1) ℝ,
        Real.sqrt (Matrix.invertibleAlignObj 0 gt.Xstar 0 gt.Ystar P) = Real.sqrt 2 := by
      intro P
      rw [Matrix.invertibleAlignObj_def, Matrix.zero_mul, Matrix.zero_mul, zero_sub, zero_sub,
        norm_neg, norm_neg, unitGroundTruthOne_xstar, unitGroundTruthOne_ystar,
        frobenius_norm_fin_one_one]
      norm_num
    rw [Matrix.invertibleAlignDist_def]
    refine le_antisymm ?_ (le_csInf ⟨Real.sqrt 2, 1, by simp, (hconst 1).symm⟩ ?_)
    · exact csInf_le ⟨0, fun _ ⟨_, _, h⟩ ↦ h ▸ Real.sqrt_nonneg _⟩ ⟨1, by simp, (hconst 1).symm⟩
    · rintro d ⟨P, _, rfl⟩
      exact (hconst P).ge
  refine ⟨?_, hZ₀_eq, ?_, ?_⟩
  · rw [hκ, hσ, hMnorm, Real.one_rpow, one_mul, div_one, Real.log_one, mul_zero, zero_div]
  · intro c₀ hc₀
    rw [hZ₀_eq, hκ, hσ, Real.one_rpow, Real.sqrt_one, mul_one, mul_one, horth]
    have h1_lt : (1 : ℝ) < Real.sqrt 2 := by
      refine (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    exact lt_of_le_of_lt hc₀ h1_lt
  · intro η t
    refine ⟨?_, hinv⟩
    induction t with
    | zero => rw [sensingGDIter_zero, hZ₀_eq]
    | succ t ih =>
      rw [sensingGDIter_succ, ih, sensingGDStep_def]
      simp

end Section23ErrataDisproofs

section ContractionAndGlobalConvergence

private lemma balancedFactors_orthAlignDist_le {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) (gt : GroundTruthSVD n₁ n₂ r)
    (K : Matrix (Fin n₁) (Fin n₂) ℝ) :
    let Z := Matrix.balancedFactors h₁ h₂ K
    orthAlignDist (stackFactors Z.1 Z.2) (stackFactors gt.Xstar gt.Ystar) ≤
      2 * Real.sqrt 2 * ‖Z.1 * Z.2ᵀ - gt.Mstar‖ / Real.sqrt (gt.sigmaMin hr) := by
  intro Z
  let D0 := Matrix.canonicalThinSVD K
  have hD0 := Matrix.isOrderedThinSVD_canonicalThinSVD K
  let ι : Fin r → Fin (min n₁ n₂) := Fin.castLE (Nat.le_min.mpr ⟨h₁, h₂⟩)
  let D : Matrix.CompactSVD n₁ n₂ r := ⟨D0.U.submatrix id ι, D0.s ∘ ι, D0.V.submatrix id ι⟩
  have hsub_orth : ∀ {p : ℕ} {Q : Matrix (Fin p) (Fin (min n₁ n₂)) ℝ},
      Q.IsOrthonormalCols → (Q.submatrix id ι).IsOrthonormalCols := by
    intro p Q hQ
    have hQgram := Matrix.isOrthonormalCols_iff.mp hQ
    rw [Matrix.isOrthonormalCols_iff]
    ext a b
    have hab := congrFun (congrFun hQgram (ι a)) (ι b)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply] at hab ⊢
    by_cases h : a = b
    · subst h
      simpa using hab
    · have hι : ι a ≠ ι b := fun h' ↦ h (Fin.castLE_injective (Nat.le_min.mpr ⟨h₁, h₂⟩) h')
      simpa [h, hι] using hab
  have hDs : ∀ k : Fin r, 0 ≤ D.s k := fun k ↦ hD0.1.2.2.1 (ι k)
  have hZ1 : Z.1 = D.U * Matrix.diagonal (Real.sqrt ∘ D.s) := by
    simp only [Z, Matrix.balancedFactors_def, D, D0, ι]
  have hZ2 : Z.2 = D.V * Matrix.diagonal (Real.sqrt ∘ D.s) := by
    simp only [Z, Matrix.balancedFactors_def, D, D0, ι]
  have hD : D.IsCompactSVD (Z.1 * Z.2ᵀ) := by
    refine ⟨hsub_orth hD0.1.1, hsub_orth hD0.1.2.1, hDs, ?_⟩
    rw [hZ1, hZ2, Matrix.CompactSVD.eval_def, Matrix.transpose_mul, Matrix.diagonal_transpose,
      Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal (Real.sqrt ∘ D.s)),
      Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i ↦ (Real.sqrt ∘ D.s) i * (Real.sqrt ∘ D.s) i) =
        Matrix.diagonal D.s := by
      congr 1
      ext k
      exact Real.mul_self_sqrt (hDs k)
    rw [hdiag, ← Matrix.mul_assoc]
  let Dstar : Matrix.CompactSVD n₁ n₂ r := ⟨gt.Ustar, gt.sigma, gt.Vstar⟩
  have hDstar : Dstar.IsCompactSVD gt.Mstar :=
    ⟨Matrix.isOrthonormalCols_iff.mpr gt.hu, Matrix.isOrthonormalCols_iff.mpr gt.hv,
      fun i ↦ (gt.hsigma_pos i).le, gt.hMstar⟩
  have hσ_le : ∀ i : Fin r, gt.sigmaMin hr ≤ Dstar.s i :=
    fun i ↦ (gt.sigmaMin_le_sigma_and_le_sigmaMax hr i).1
  obtain ⟨R, hR⟩ := Matrix.balanced_procrustes_factor_le hr hD hDstar (gt.sigmaMin_pos hr) hσ_le
  have hXstar : Dstar.U * Matrix.diagonal (Real.sqrt ∘ Dstar.s) = gt.Xstar :=
    gt.xstar_def.symm
  have hYstar : Dstar.V * Matrix.diagonal (Real.sqrt ∘ Dstar.s) = gt.Ystar :=
    gt.ystar_def.symm
  rw [← hZ1, ← hZ2, hXstar, hYstar] at hR
  have hnorm_eq :
      Real.sqrt (‖Z.1 * (R : Matrix (Fin r) (Fin r) ℝ) - gt.Xstar‖ ^ 2 +
          ‖Z.2 * (R : Matrix (Fin r) (Fin r) ℝ) - gt.Ystar‖ ^ 2) =
        ‖stackFactors Z.1 Z.2 * (R : Matrix (Fin r) (Fin r) ℝ) -
          stackFactors gt.Xstar gt.Ystar‖ := by
    rw [stackFactors_mul, stackFactors_sub, ← norm_sq_stackFactors,
      Real.sqrt_sq (norm_nonneg _)]
  rw [hnorm_eq] at hR
  exact (orthAlignDist_le _ _ R).trans hR

/-- **Frobenius contraction of repaired unit-step PGD (`eq:PGD`)**: under rank-`4r` RIP with
constant `δ`, the `τ`-th iterate `Z_τ = pgdFactors h₁ h₂ A (𝒜(M⋆)) τ` satisfies
`‖Z_τ.1 * Z_τ.2ᵀ - M⋆‖ ≤ (2 * δ) ^ τ * ‖M⋆‖`. -/
theorem pgdFactors_frobenius_contraction {m n₁ n₂ r : ℕ} (h₁ : r ≤ n₁) (h₂ : r ≤ n₂)
    (gt : GroundTruthSVD n₁ n₂ r) (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ}
    (hRIP : Matrix.IsMatrixRIP A (4 * r) δ) (τ : ℕ) :
    let Z := pgdFactors h₁ h₂ A (Matrix.matrixRIPOp A gt.Mstar) τ
    ‖Z.1 * Z.2ᵀ - gt.Mstar‖ ≤ (2 * δ) ^ τ * ‖gt.Mstar‖ := by
  induction τ with
  | zero =>
    dsimp only
    rw [pgdFactors_zero,
      Matrix.balancedFactors_mul_transpose_eq_of_rank_le h₁ h₂ (by simp)]
    simp
  | succ τ ih =>
    dsimp only at ih ⊢
    rw [pgdFactors_succ]
    set Z := pgdFactors h₁ h₂ A (Matrix.matrixRIPOp A gt.Mstar) τ
    have hZ_rank : (Z.1 * Z.2ᵀ).rank ≤ r := by
      cases τ with
      | zero => exact Matrix.balancedFactors_rank_le h₁ h₂ _
      | succ k => exact Matrix.balancedFactors_rank_le h₁ h₂ _
    have hstep := Matrix.pgd_rip_balancedFactors_contraction h₁ h₂ hRIP hZ_rank gt.mstar_rank_le
    have hδ2 : 0 ≤ 2 * δ := mul_nonneg zero_le_two hRIP.delta_nonneg
    calc
      ‖(Matrix.balancedFactors h₁ h₂
          (Z.1 * Z.2ᵀ - Matrix.matrixRIPAdjoint A
            (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - Matrix.matrixRIPOp A gt.Mstar))).1 *
          (Matrix.balancedFactors h₁ h₂
            (Z.1 * Z.2ᵀ - Matrix.matrixRIPAdjoint A
              (Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ) - Matrix.matrixRIPOp A gt.Mstar))).2ᵀ -
          gt.Mstar‖
        ≤ 2 * δ * ‖Z.1 * Z.2ᵀ - gt.Mstar‖ := hstep
      _ ≤ 2 * δ * ((2 * δ) ^ τ * ‖gt.Mstar‖) := mul_le_mul_of_nonneg_left ih hδ2
      _ = (2 * δ) ^ (τ + 1) * ‖gt.Mstar‖ := by rw [pow_succ']; ring

/-- **Repaired orthogonal alignment bound for unit-step PGD (`eq:PGD`)**: under rank-`4r` RIP with
constant `δ` and `1 ≤ r`, the `τ`-th iterate `Z_τ = pgdFactors h₁ h₂ A (𝒜(M⋆)) τ` satisfies
`orthAlignDist [Z_τ.1; Z_τ.2] [X⋆; Y⋆] ≤ 2 * √2 * ((2 * δ) ^ τ * ‖M⋆‖) / √σmin`. -/
theorem pgdFactors_orthAlignDist_le {m n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (h₁ : r ≤ n₁) (h₂ : r ≤ n₂) (gt : GroundTruthSVD n₁ n₂ r)
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ}
    (hRIP : Matrix.IsMatrixRIP A (4 * r) δ) (τ : ℕ) :
    let Z := pgdFactors h₁ h₂ A (Matrix.matrixRIPOp A gt.Mstar) τ
    orthAlignDist (stackFactors Z.1 Z.2) (stackFactors gt.Xstar gt.Ystar) ≤
      2 * Real.sqrt 2 * ((2 * δ) ^ τ * ‖gt.Mstar‖) / Real.sqrt (gt.sigmaMin hr) := by
  dsimp only
  have halign :
      let Z := pgdFactors h₁ h₂ A (Matrix.matrixRIPOp A gt.Mstar) τ
      orthAlignDist (stackFactors Z.1 Z.2) (stackFactors gt.Xstar gt.Ystar) ≤
        2 * Real.sqrt 2 * ‖Z.1 * Z.2ᵀ - gt.Mstar‖ / Real.sqrt (gt.sigmaMin hr) := by
    cases τ with
    | zero =>
      rw [pgdFactors_zero]
      exact balancedFactors_orthAlignDist_le hr h₁ h₂ gt _
    | succ k =>
      rw [pgdFactors_succ]
      exact balancedFactors_orthAlignDist_le hr h₁ h₂ gt _
  have hfrob := pgdFactors_frobenius_contraction h₁ h₂ gt A hRIP τ
  refine halign.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  exact mul_le_mul_of_nonneg_left hfrob (by positivity)

private lemma four_mul_sqrt_two_le_six : 4 * Real.sqrt 2 ≤ 6 := by
  refine (sq_le_sq₀ (by positivity) (by norm_num)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num

private lemma spectralInitUnscaled_mem_basin {m n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ}
    (hRIP : Matrix.IsMatrixRIP A (4 * r) δ)
    (hδ_le : δ ≤ (1 / 144000000 : ℝ) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) *
      (gt.sigmaMin hr / ‖gt.Mstar‖)) :
    let Z₀ := spectralInitUnscaled gt.rank_le_left gt.rank_le_right A
      (Matrix.matrixRIPOp A gt.Mstar)
    orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar) ≤
      (1 / 24000000 : ℝ) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr) := by
  intro Z₀
  have hZ₀_eq : Z₀ = pgdFactors gt.rank_le_left gt.rank_le_right A
      (Matrix.matrixRIPOp A gt.Mstar) 1 :=
    (pgdFactors_one_eq_spectralInitUnscaled gt.rank_le_left gt.rank_le_right A
      (Matrix.matrixRIPOp A gt.Mstar)).symm
  have hdist := pgdFactors_orthAlignDist_le hr gt.rank_le_left gt.rank_le_right gt A hRIP 1
  rw [← hZ₀_eq, pow_one] at hdist
  have hσmin_pos : 0 < gt.sigmaMin hr := gt.sigmaMin_pos hr
  have hMnorm_pos : 0 < ‖gt.Mstar‖ := hσmin_pos.trans_le (gt.mstar_norm_ge_sigmaMin hr)
  have hκ_rpow_nonneg : 0 ≤ (gt.kappa hr) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_nonneg (gt.kappa_pos hr).le _
  have hsqrt_pos : 0 < Real.sqrt (gt.sigmaMin hr) := Real.sqrt_pos.mpr hσmin_pos
  have hdiv_sqrt : gt.sigmaMin hr / Real.sqrt (gt.sigmaMin hr) = Real.sqrt (gt.sigmaMin hr) := by
    rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hσmin_pos.le]
  calc
    orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar)
      ≤ 2 * Real.sqrt 2 * (2 * δ * ‖gt.Mstar‖) / Real.sqrt (gt.sigmaMin hr) := hdist
    _ = (4 * Real.sqrt 2 * δ) * ‖gt.Mstar‖ / Real.sqrt (gt.sigmaMin hr) := by ring
    _ ≤ (6 * ((1 / 144000000 : ℝ) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) *
          (gt.sigmaMin hr / ‖gt.Mstar‖))) * ‖gt.Mstar‖ / Real.sqrt (gt.sigmaMin hr) := by
        refine div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul four_mul_sqrt_two_le_six hδ_le hRIP.delta_nonneg (by norm_num))
            (norm_nonneg _))
          (Real.sqrt_nonneg _)
    _ = (1 / 24000000 : ℝ) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) *
          (gt.sigmaMin hr / Real.sqrt (gt.sigmaMin hr)) := by
        field_simp [hMnorm_pos.ne']
        ring
    _ = (1 / 24000000 : ℝ) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr) := by
        rw [hdiv_sqrt]

/-- **Parameterized global convergence with repaired unscaled spectral initialization**: under
rank-`4r` RIP with `δ ≤ (1 / 144000000) * κ ^ (-3 / 2) * (σmin / ‖M⋆‖)`, one-step unscaled
spectral initialization enters the local basin and unregularized gradient descent with
`η = 1 / 120` converges linearly (`alg:matrix_sensing` and `thm:matrix_sensing`). -/
theorem spectralInitUnscaled_global_convergence_of {m n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ}
    (hRIP : Matrix.IsMatrixRIP A (4 * r) δ)
    (hδ_le : δ ≤ (1 / 144000000 : ℝ) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) *
      (gt.sigmaMin hr / ‖gt.Mstar‖))
    (t : ℕ) :
    let Z₀ := spectralInitUnscaled gt.rank_le_left gt.rank_le_right A
      (Matrix.matrixRIPOp A gt.Mstar)
    let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₀.1 Z₀.2 (1 / 120 : ℝ) t
    Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
      (1 - (1 / 120 : ℝ) / (50 * gt.kappa hr)) ^ t *
        Matrix.invertibleAlignDist Z₀.1 gt.Xstar Z₀.2 gt.Ystar := by
  have hσmin_pos : 0 < gt.sigmaMin hr := gt.sigmaMin_pos hr
  have hMnorm_pos : 0 < ‖gt.Mstar‖ := hσmin_pos.trans_le (gt.mstar_norm_ge_sigmaMin hr)
  have hκ_rpow_le : (gt.kappa hr) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (gt.one_le_kappa hr) (by norm_num)
  have hσ_div_le : gt.sigmaMin hr / ‖gt.Mstar‖ ≤ 1 :=
    (div_le_one hMnorm_pos).mpr (gt.mstar_norm_ge_sigmaMin hr)
  have hδ_1000 : δ ≤ 1 / 1000 := by
    refine hδ_le.trans ?_
    have hprod_le : (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * (gt.sigmaMin hr / ‖gt.Mstar‖) ≤ 1 := by
      calc
        (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * (gt.sigmaMin hr / ‖gt.Mstar‖)
          ≤ 1 * (gt.sigmaMin hr / ‖gt.Mstar‖) :=
            mul_le_mul_of_nonneg_right hκ_rpow_le (by positivity)
        _ = gt.sigmaMin hr / ‖gt.Mstar‖ := one_mul _
        _ ≤ 1 := hσ_div_le
    nlinarith
  have hbasin := spectralInitUnscaled_mem_basin hr gt A hRIP hδ_le
  exact matrix_sensing_convergence_of hr gt A (hRIP.mono (by omega) le_rfl) hδ_1000
    (by norm_num) le_rfl (by norm_num) (by norm_num) _ _ hbasin t

/-- **Global convergence with repaired unscaled spectral initialization**: there exist universal
constants `c₂ > 0` and `η > 0` such that whenever `A` satisfies rank-`4r` RIP with
`δ ≤ c₂ * κ ^ (-3 / 2) * (σmin / ‖M⋆‖)`, unregularized gradient descent initialized at
`spectralInitUnscaled` converges linearly in `invertibleAlignDist`. -/
theorem spectralInitUnscaled_global_convergence :
    ∃ c₂ > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {m n₁ n₂ r : ℕ} (hr : 1 ≤ r) (gt : GroundTruthSVD n₁ n₂ r)
        (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ},
        Matrix.IsMatrixRIP A (4 * r) δ →
        δ ≤ c₂ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * (gt.sigmaMin hr / ‖gt.Mstar‖) →
        ∀ t : ℕ,
          let Z₀ := spectralInitUnscaled gt.rank_le_left gt.rank_le_right A
            (Matrix.matrixRIPOp A gt.Mstar)
          let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₀.1 Z₀.2 η t
          Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
            (1 - η / (50 * gt.kappa hr)) ^ t *
              Matrix.invertibleAlignDist Z₀.1 gt.Xstar Z₀.2 gt.Ystar :=
  ⟨1 / 144000000, by norm_num, 1 / 120, by norm_num,
    fun {m n₁ n₂ r} hr gt A {δ} hRIP hδ_le t ↦
      spectralInitUnscaled_global_convergence_of hr gt A hRIP hδ_le t⟩

/-- **Parameterized global convergence of repaired hybrid PGD and unregularized GD**: under
rank-`4r` RIP with `δ ≤ 1 / 10 ^ 9`, running
`τ ≥ 1 + 2 * log(κ ^ (3 / 2) * ‖M⋆‖ / σmin) / log((1 / 10 ^ 9)⁻¹)` steps of unit-step PGD
(`pgdFactors`) places the iterate in the local basin, after which `sensingGDIter` with
`η = 1 / 120` converges linearly (`thm:matrix_sensing`, `eq:PGD`). -/
theorem hybrid_pgd_gd_global_convergence_of {m n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ}
    (hRIP : Matrix.IsMatrixRIP A (4 * r) δ) (hδ_le : δ ≤ (1 / 10 ^ 9 : ℝ))
    (τ : ℕ)
    (hτ : 1 + (2 : ℝ) * Real.log
        (gt.kappa hr ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ / gt.sigmaMin hr) /
        Real.log ((1 / 10 ^ 9 : ℝ)⁻¹) ≤ (τ : ℝ))
    (t : ℕ) :
    let Z₀ := pgdFactors gt.rank_le_left gt.rank_le_right A
      (Matrix.matrixRIPOp A gt.Mstar) τ
    let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₀.1 Z₀.2 (1 / 120 : ℝ) t
    Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
      (1 - (1 / 120 : ℝ) / (50 * gt.kappa hr)) ^ t *
        Matrix.invertibleAlignDist Z₀.1 gt.Xstar Z₀.2 gt.Ystar := by
  set Z₀ := pgdFactors gt.rank_le_left gt.rank_le_right A
    (Matrix.matrixRIPOp A gt.Mstar) τ
  set R : ℝ := gt.kappa hr ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ / gt.sigmaMin hr
  have hσmin_pos : 0 < gt.sigmaMin hr := gt.sigmaMin_pos hr
  have hκ_pos : 0 < gt.kappa hr := gt.kappa_pos hr
  have hκ_rpow_ge : 1 ≤ gt.kappa hr ^ (3 / 2 : ℝ) :=
    Real.one_le_rpow (gt.one_le_kappa hr) (by norm_num)
  have hM_div_ge : 1 ≤ ‖gt.Mstar‖ / gt.sigmaMin hr :=
    (one_le_div hσmin_pos).mpr (gt.mstar_norm_ge_sigmaMin hr)
  have hR_ge : 1 ≤ R := by
    rw [show R = gt.kappa hr ^ (3 / 2 : ℝ) * (‖gt.Mstar‖ / gt.sigmaMin hr) by
      dsimp [R]; ring]
    exact one_le_mul_of_one_le_of_one_le hκ_rpow_ge hM_div_ge
  have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge
  have hlogR_nonneg : 0 ≤ Real.log R := Real.log_nonneg hR_ge
  have hlogδc_pos : 0 < Real.log (10 ^ 9 : ℝ) := Real.log_pos (by norm_num)
  have hinv_eq : (1 / 10 ^ 9 : ℝ)⁻¹ = (10 ^ 9 : ℝ) := by norm_num
  rw [hinv_eq] at hτ
  have hτ_ge_one : 1 ≤ τ := by
    have hnonneg : 0 ≤ (2 : ℝ) * Real.log R / Real.log (10 ^ 9 : ℝ) := by positivity
    have hcast : (1 : ℝ) ≤ (τ : ℝ) := by linarith
    exact_mod_cast hcast
  set k : ℕ := τ - 1
  have hτ_eq : τ = k + 1 := (Nat.sub_add_cancel hτ_ge_one).symm
  have hk_cast : (k : ℝ) = (τ : ℝ) - 1 := by
    rw [Nat.cast_sub hτ_ge_one, Nat.cast_one]
  have hk_log : 2 * Real.log R ≤ (k : ℝ) * Real.log (10 ^ 9 : ℝ) := by
    have hdiv : 2 * Real.log R / Real.log (10 ^ 9 : ℝ) ≤ (k : ℝ) := by linarith
    exact (div_le_iff₀ hlogδc_pos).mp hdiv
  have h2δc_sq : 2 * Real.log (2 / 10 ^ 9 : ℝ) ≤ -Real.log (10 ^ 9 : ℝ) := by
    have hlog_sq : Real.log ((2 / 10 ^ 9 : ℝ) ^ 2) ≤ Real.log ((10 ^ 9 : ℝ)⁻¹) :=
      Real.log_le_log (by positivity) (by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat, Real.log_inv] at hlog_sq
  have hk_pow_le : (2 / 10 ^ 9 : ℝ) ^ k ≤ R⁻¹ := by
    have hmul : (k : ℝ) * (2 * Real.log (2 / 10 ^ 9 : ℝ)) ≤
        (k : ℝ) * (-Real.log (10 ^ 9 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2δc_sq (Nat.cast_nonneg k)
    have h1 : 2 * ((k : ℝ) * Real.log (2 / 10 ^ 9 : ℝ)) ≤ -(2 * Real.log R) := by
      calc
        2 * ((k : ℝ) * Real.log (2 / 10 ^ 9 : ℝ))
          = (k : ℝ) * (2 * Real.log (2 / 10 ^ 9 : ℝ)) := by ring
        _ ≤ (k : ℝ) * (-Real.log (10 ^ 9 : ℝ)) := hmul
        _ = -((k : ℝ) * Real.log (10 ^ 9 : ℝ)) := by ring
        _ ≤ -(2 * Real.log R) := neg_le_neg hk_log
    have hlog_le : Real.log ((2 / 10 ^ 9 : ℝ) ^ k) ≤ Real.log R⁻¹ := by
      rw [Real.log_pow, Real.log_inv]
      linarith
    exact (Real.log_le_log_iff (by positivity) (inv_pos.mpr hR_pos)).mp hlog_le
  have h2δ_pow_le : (2 * δ) ^ τ ≤ (2 / 10 ^ 9 : ℝ) * R⁻¹ := by
    have h2δ_nonneg : 0 ≤ 2 * δ := mul_nonneg zero_le_two hRIP.delta_nonneg
    have h2δ_le : 2 * δ ≤ 2 / 10 ^ 9 := by linarith
    calc
      (2 * δ) ^ τ ≤ (2 / 10 ^ 9 : ℝ) ^ τ := pow_le_pow_left₀ h2δ_nonneg h2δ_le τ
      _ = (2 / 10 ^ 9 : ℝ) * (2 / 10 ^ 9 : ℝ) ^ k := by rw [hτ_eq, pow_succ']
      _ ≤ (2 / 10 ^ 9 : ℝ) * R⁻¹ := mul_le_mul_of_nonneg_left hk_pow_le (by norm_num)
  have hsqrt_pos : 0 < Real.sqrt (gt.sigmaMin hr) := Real.sqrt_pos.mpr hσmin_pos
  have hbasin : orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar) ≤
      (1 / 24000000 : ℝ) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr) := by
    have halign := pgdFactors_orthAlignDist_le hr gt.rank_le_left gt.rank_le_right gt A hRIP τ
    have hnum_le : (2 * δ) ^ τ * ‖gt.Mstar‖ ≤ (2 / 10 ^ 9 : ℝ) * R⁻¹ * ‖gt.Mstar‖ :=
      mul_le_mul_of_nonneg_right h2δ_pow_le (norm_nonneg _)
    have hMnorm_pos : 0 < ‖gt.Mstar‖ := hσmin_pos.trans_le (gt.mstar_norm_ge_sigmaMin hr)
    have hκ_rpow_pos : 0 < gt.kappa hr ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hκ_pos _
    have hdiv_sqrt :
        gt.sigmaMin hr / Real.sqrt (gt.sigmaMin hr) = Real.sqrt (gt.sigmaMin hr) := by
      rw [div_eq_iff hsqrt_pos.ne', Real.mul_self_sqrt hσmin_pos.le]
    have hid : 2 * Real.sqrt 2 * ((2 / 10 ^ 9 : ℝ) * R⁻¹ * ‖gt.Mstar‖) /
          Real.sqrt (gt.sigmaMin hr) =
        (4 * Real.sqrt 2 / 10 ^ 9) * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) *
          Real.sqrt (gt.sigmaMin hr) := by
      rw [Real.rpow_neg hκ_pos.le, show R = gt.kappa hr ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ /
        gt.sigmaMin hr from rfl]
      calc
        2 * Real.sqrt 2 * ((2 / 10 ^ 9 : ℝ) *
              (gt.kappa hr ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ / gt.sigmaMin hr)⁻¹ * ‖gt.Mstar‖) /
            Real.sqrt (gt.sigmaMin hr)
          = (4 * Real.sqrt 2 / 10 ^ 9) * (gt.kappa hr ^ (3 / 2 : ℝ))⁻¹ *
              (gt.sigmaMin hr / Real.sqrt (gt.sigmaMin hr)) := by
            field_simp [hσmin_pos.ne', hMnorm_pos.ne', hκ_rpow_pos.ne', hsqrt_pos.ne']
            norm_num
        _ = (4 * Real.sqrt 2 / 10 ^ 9) * (gt.kappa hr ^ (3 / 2 : ℝ))⁻¹ *
              Real.sqrt (gt.sigmaMin hr) := by rw [hdiv_sqrt]
    have hconst : 4 * Real.sqrt 2 / (10 ^ 9 : ℝ) ≤ (1 / 24000000 : ℝ) := by
      have h6 : 4 * Real.sqrt 2 ≤ 6 := four_mul_sqrt_two_le_six
      linarith
    refine halign.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnum_le (by positivity)) hsqrt_pos.le).trans ?_)
    rw [hid]
    have hkr : 0 ≤ (gt.kappa hr) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hκ_pos.le _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst hkr) hsqrt_pos.le
  have hδ_1000 : δ ≤ 1 / 1000 := hδ_le.trans (by norm_num)
  exact matrix_sensing_convergence_of hr gt A (hRIP.mono (by omega) le_rfl) hδ_1000
    (by norm_num) le_rfl (by norm_num) (by norm_num) _ _ hbasin t

/-- **Global convergence of repaired hybrid PGD and unregularized GD**: there exist universal
constants `0 < δ_c < 1`, `c₁ > 0`, and `η > 0` such that whenever `A` satisfies rank-`4r` RIP with
`δ ≤ δ_c` and `τ ≥ 1 + c₁ * log(κ ^ (3 / 2) * ‖M⋆‖ / σmin) / log(δ_c⁻¹)`, unregularized gradient
descent initialized at `pgdFactors ... τ` converges linearly in `invertibleAlignDist`. -/
theorem hybrid_pgd_gd_global_convergence :
    ∃ δ_c > (0 : ℝ), δ_c < 1 ∧ ∃ c₁ > (0 : ℝ), ∃ η > (0 : ℝ),
      ∀ {m n₁ n₂ r : ℕ} (hr : 1 ≤ r) (gt : GroundTruthSVD n₁ n₂ r)
        (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ},
        Matrix.IsMatrixRIP A (4 * r) δ → δ ≤ δ_c →
        ∀ τ : ℕ,
          1 + c₁ * Real.log (gt.kappa hr ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ / gt.sigmaMin hr) /
              Real.log δ_c⁻¹ ≤ (τ : ℝ) →
          let Z₀ := pgdFactors gt.rank_le_left gt.rank_le_right A
            (Matrix.matrixRIPOp A gt.Mstar) τ
          ∀ t : ℕ,
            let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₀.1 Z₀.2 η t
            Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
              (1 - η / (50 * gt.kappa hr)) ^ t *
                Matrix.invertibleAlignDist Z₀.1 gt.Xstar Z₀.2 gt.Ystar :=
  ⟨1 / 10 ^ 9, by norm_num, by norm_num, 2, by norm_num, 1 / 120, by norm_num,
    fun {m n₁ n₂ r} hr gt A {δ} hRIP hδ_le τ hτ t ↦
      hybrid_pgd_gd_global_convergence_of hr gt A hRIP hδ_le τ hτ t⟩

end ContractionAndGlobalConvergence

section JointWitness

private def witnessUstar : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if (i : ℕ) = (j : ℕ) then 1 else 0

private lemma witnessUstar_orth : witnessUstarᵀ * witnessUstar = 1 := by
  ext j₁ j₂
  fin_cases j₁ <;> fin_cases j₂ <;> simp [witnessUstar, Matrix.mul_apply, Fin.sum_univ_three]

private def witnessGroundTruth : GroundTruthSVD 3 2 2 where
  Mstar := witnessUstar * Matrix.diagonal ![4, 1] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ
  Ustar := witnessUstar
  Vstar := 1
  sigma := ![4, 1]
  hu := witnessUstar_orth
  hv := by simp
  hsigma_pos := fun i ↦ by fin_cases i <;> norm_num
  hsigma_anti := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  hMstar := rfl

private lemma witnessGroundTruth_sigmaMin : witnessGroundTruth.sigmaMin (by omega) = 1 := by
  simp [GroundTruthSVD.sigmaMin_def, witnessGroundTruth]

private lemma witnessGroundTruth_sigmaMax : witnessGroundTruth.sigmaMax (by omega) = 4 := by
  simp [GroundTruthSVD.sigmaMax_def, witnessGroundTruth]

private lemma witnessGroundTruth_kappa : witnessGroundTruth.kappa (by omega) = 4 := by
  rw [GroundTruthSVD.kappa_def, witnessGroundTruth_sigmaMax, witnessGroundTruth_sigmaMin]
  norm_num

private lemma witnessGroundTruth_mstar_norm : ‖witnessGroundTruth.Mstar‖ = Real.sqrt 17 := by
  refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [witnessGroundTruth.mstar_norm_sq, Real.sq_sqrt (by norm_num), Fin.sum_univ_two]
  simp [witnessGroundTruth]
  norm_num

private noncomputable def witnessSensing : Fin 6 → Matrix (Fin 3) (Fin 2) ℝ :=
  fun k ↦ Real.sqrt (1 + (1 / 10 ^ 10 : ℝ)) •
    Matrix.of (fun (i : Fin 3) (j : Fin 2) ↦
      if (i : ℕ) * 2 + (j : ℕ) = (k : ℕ) then (1 : ℝ) else 0)

private lemma witnessSensing_rip :
    Matrix.IsMatrixRIP witnessSensing (4 * 2) (1 / 10 ^ 10 : ℝ) := by
  rw [Matrix.isMatrixRIP_iff]
  refine ⟨by norm_num, fun M _ ↦ ?_⟩
  have hnorm : ‖WithLp.toLp 2 (Matrix.matrixRIPOp witnessSensing M)‖ ^ 2 =
      (1 + (1 / 10 ^ 10 : ℝ)) * ‖M‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← real_inner_self_eq_norm_sq M,
      Matrix.frobenius_real_inner_eq_sum_mul]
    have hk : ∀ (k : Fin 6) (i₀ : Fin 3) (j₀ : Fin 2),
        (i₀ : ℕ) * 2 + (j₀ : ℕ) = (k : ℕ) →
        ‖Matrix.matrixRIPOp witnessSensing M k‖ ^ 2 =
          (1 + (1 / 10 ^ 10 : ℝ)) * (M i₀ j₀ * M i₀ j₀) := by
      intro k i₀ j₀ hidx
      rw [Matrix.matrixRIPOp_apply, Matrix.frobenius_real_inner_eq_sum_mul]
      have huniq : ∀ (i : Fin 3) (j : Fin 2),
          ((i : ℕ) * 2 + (j : ℕ) = (k : ℕ)) ↔ i = i₀ ∧ j = j₀ := by
        intro i j
        constructor
        · intro hij
          have hj := j.isLt
          have hj₀ := j₀.isLt
          exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
        · rintro ⟨rfl, rfl⟩
          exact hidx
      have hsum : ∑ i : Fin 3, ∑ j : Fin 2, witnessSensing k i j * M i j =
          Real.sqrt (1 + (1 / 10 ^ 10 : ℝ)) * M i₀ j₀ := by
        calc
          ∑ i : Fin 3, ∑ j : Fin 2, witnessSensing k i j * M i j
            = ∑ i : Fin 3, ∑ j : Fin 2,
                if i = i₀ then
                  (if j = j₀ then Real.sqrt (1 + (1 / 10 ^ 10 : ℝ)) * M i₀ j₀ else 0)
                else 0 := by
              refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
              simp only [witnessSensing, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
                huniq i j]
              split_ifs with h₁ h₂ <;> simp_all [mul_comm]
          _ = Real.sqrt (1 + (1 / 10 ^ 10 : ℝ)) * M i₀ j₀ := by simp
      rw [hsum, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt (by norm_num)]
      ring
    rw [Fin.sum_univ_six, Fin.sum_univ_three]
    simp only [Fin.sum_univ_two, Fin.isValue]
    rw [hk 0 0 0 rfl, hk 1 0 1 rfl, hk 2 1 0 rfl, hk 3 1 1 rfl, hk 4 2 0 rfl, hk 5 2 1 rfl]
    ring
  rw [hnorm]
  exact ⟨mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _), le_rfl⟩

/-- **Joint non-vacuity witness**: an explicit rectangular rank-`2` ground truth (`n₁ = 3`,
`n₂ = 2`, `r = 2`, singular values `[4, 1]`, `κ = 4`) and rank-`8` RIP sensing family
(`δ = 10⁻¹⁰ > 0`) jointly satisfying the local basin entry condition for `spectralInitUnscaled`
(`c₀ = 1 / 24000000`), `matrix_sensing_convergence_of`,
`spectralInitUnscaled_global_convergence_of`, and `hybrid_pgd_gd_global_convergence_of` at
`τ = 2`. -/
theorem joint_nonvacuity_witness :
    ∃ (gt : GroundTruthSVD 3 2 2) (A : Fin 6 → Matrix (Fin 3) (Fin 2) ℝ) (δ : ℝ),
      0 < δ ∧
      gt.kappa (by omega) = 4 ∧
      Matrix.IsMatrixRIP A (4 * 2) δ ∧
      (let Z₀ := spectralInitUnscaled gt.rank_le_left gt.rank_le_right A
        (Matrix.matrixRIPOp A gt.Mstar)
       orthAlignDist (stackFactors Z₀.1 Z₀.2) (stackFactors gt.Xstar gt.Ystar) ≤
         (1 / 24000000 : ℝ) * (gt.kappa (by omega)) ^ (-(3 / 2 : ℝ)) *
           Real.sqrt (gt.sigmaMin (by omega))) ∧
      (∀ (X₀ : Matrix (Fin 3) (Fin 2) ℝ) (Y₀ : Matrix (Fin 2) (Fin 2) ℝ),
        orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
          (1 / 24000000 : ℝ) * (gt.kappa (by omega)) ^ (-(3 / 2 : ℝ)) *
            Real.sqrt (gt.sigmaMin (by omega)) →
        ∀ t : ℕ,
          let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀ (1 / 120 : ℝ) t
          Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
            (1 - (1 / 120 : ℝ) / (50 * gt.kappa (by omega))) ^ t *
              Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar) ∧
      (∀ t : ℕ,
        let Z₀ := spectralInitUnscaled gt.rank_le_left gt.rank_le_right A
          (Matrix.matrixRIPOp A gt.Mstar)
        let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₀.1 Z₀.2 (1 / 120 : ℝ) t
        Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
          (1 - (1 / 120 : ℝ) / (50 * gt.kappa (by omega))) ^ t *
            Matrix.invertibleAlignDist Z₀.1 gt.Xstar Z₀.2 gt.Ystar) ∧
      (1 + (2 : ℝ) * Real.log
          (gt.kappa (by omega) ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ / gt.sigmaMin (by omega)) /
          Real.log ((1 / 10 ^ 9 : ℝ)⁻¹) ≤ ((2 : ℕ) : ℝ)) ∧
      (∀ t : ℕ,
        let Z₂ := pgdFactors gt.rank_le_left gt.rank_le_right A
          (Matrix.matrixRIPOp A gt.Mstar) 2
        let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₂.1 Z₂.2 (1 / 120 : ℝ) t
        Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
          (1 - (1 / 120 : ℝ) / (50 * gt.kappa (by omega))) ^ t *
            Matrix.invertibleAlignDist Z₂.1 gt.Xstar Z₂.2 gt.Ystar) := by
  let gt : GroundTruthSVD 3 2 2 := witnessGroundTruth
  let A : Fin 6 → Matrix (Fin 3) (Fin 2) ℝ := witnessSensing
  let δ : ℝ := 1 / 10 ^ 10
  have hRIP : Matrix.IsMatrixRIP A (4 * 2) δ := witnessSensing_rip
  have hκ : gt.kappa (by omega) = 4 := witnessGroundTruth_kappa
  have hσ : gt.sigmaMin (by omega) = 1 := witnessGroundTruth_sigmaMin
  have hM : ‖gt.Mstar‖ = Real.sqrt 17 := witnessGroundTruth_mstar_norm
  have hδ_spec : δ ≤ (1 / 144000000 : ℝ) * (gt.kappa (by omega)) ^ (-(3 / 2 : ℝ)) *
      (gt.sigmaMin (by omega) / ‖gt.Mstar‖) := by
    have h4pow : (4 : ℝ) ^ (-(3 / 2 : ℝ)) = 1 / 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have hsqrt17_le : Real.sqrt 17 ≤ 5 := by
      refine (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp ?_
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    have hinv_ge : (1 / 5 : ℝ) ≤ 1 / Real.sqrt 17 :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by norm_num)) hsqrt17_le
    rw [hκ, hσ, hM, h4pow]
    nlinarith
  have hbasin := spectralInitUnscaled_mem_basin (by omega) gt A hRIP hδ_spec
  have hlocal : ∀ (X₀ : Matrix (Fin 3) (Fin 2) ℝ) (Y₀ : Matrix (Fin 2) (Fin 2) ℝ),
      orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
        (1 / 24000000 : ℝ) * (gt.kappa (by omega)) ^ (-(3 / 2 : ℝ)) *
          Real.sqrt (gt.sigmaMin (by omega)) →
      ∀ t : ℕ,
        let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀ (1 / 120 : ℝ) t
        Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
          (1 - (1 / 120 : ℝ) / (50 * gt.kappa (by omega))) ^ t *
            Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar :=
    fun X₀ Y₀ hinit t ↦ matrix_sensing_convergence_of (by omega) gt A
      (hRIP.mono (by omega) le_rfl) (by norm_num [δ]) (by norm_num) le_rfl (by norm_num)
      (by norm_num) X₀ Y₀ hinit t
  have hsp : ∀ t : ℕ,
      let Z₀ := spectralInitUnscaled gt.rank_le_left gt.rank_le_right A
        (Matrix.matrixRIPOp A gt.Mstar)
      let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₀.1 Z₀.2 (1 / 120 : ℝ) t
      Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
        (1 - (1 / 120 : ℝ) / (50 * gt.kappa (by omega))) ^ t *
          Matrix.invertibleAlignDist Z₀.1 gt.Xstar Z₀.2 gt.Ystar :=
    fun t ↦ spectralInitUnscaled_global_convergence_of (by omega) gt A hRIP hδ_spec t
  have hτ2 : 1 + (2 : ℝ) * Real.log
      (gt.kappa (by omega) ^ (3 / 2 : ℝ) * ‖gt.Mstar‖ / gt.sigmaMin (by omega)) /
      Real.log ((1 / 10 ^ 9 : ℝ)⁻¹) ≤ ((2 : ℕ) : ℝ) := by
    have h4pow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [hκ, hσ, hM, h4pow, div_one, show (1 / 10 ^ 9 : ℝ)⁻¹ = (10 ^ 9 : ℝ) by norm_num]
    have hlog_sq : 2 * Real.log (8 * Real.sqrt 17) ≤ Real.log (10 ^ 9 : ℝ) := by
      rw [← Nat.cast_ofNat (n := 2), ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hlog_pos : 0 < Real.log (10 ^ 9 : ℝ) := Real.log_pos (by norm_num)
    have hdiv_le : 2 * Real.log (8 * Real.sqrt 17) / Real.log (10 ^ 9 : ℝ) ≤ 1 :=
      (div_le_one hlog_pos).mpr hlog_sq
    norm_num at hdiv_le ⊢
    linarith
  have hhyb : ∀ t : ℕ,
      let Z₂ := pgdFactors gt.rank_le_left gt.rank_le_right A
        (Matrix.matrixRIPOp A gt.Mstar) 2
      let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) Z₂.1 Z₂.2 (1 / 120 : ℝ) t
      Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
        (1 - (1 / 120 : ℝ) / (50 * gt.kappa (by omega))) ^ t *
          Matrix.invertibleAlignDist Z₂.1 gt.Xstar Z₂.2 gt.Ystar :=
    fun t ↦ hybrid_pgd_gd_global_convergence_of (by omega) gt A hRIP (by norm_num [δ]) 2 hτ2 t
  exact ⟨gt, A, δ, by norm_num [δ], hκ, hRIP, hbasin, hlocal, hsp, hτ2, hhyb⟩

end JointWitness

end Papers.arxiv_2101_05113
