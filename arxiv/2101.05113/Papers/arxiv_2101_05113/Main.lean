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

public import Papers.arxiv_2101_05113.Factorization
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Matrix Sensing Local Convergence and Main Results for `arXiv:2101.05113`

This module formalizes low-rank RIP near-orthogonality and operator-product bounds
(`lemma_rip_distance`), the Fréchet derivative and gradient identities for the matrix sensing and
matrix factorization objectives, ground-truth rank and Frobenius-norm helpers, the initial
spectral-norm step-size equivalence (`analysis.tex` footnote) between `‖X₀‖²`, `‖Y₀‖²`, and
`σ_max`, and local linear convergence of unregularized gradient descent for asymmetric low-rank
matrix sensing (`thm:matrix_sensing`) under standard Lean axioms from:

- Cong Ma, Yuanxin Li, Yuejie Chi, *"Beyond Procrustes: Balancing-Free Gradient Descent for
  Asymmetric Low-Rank Matrix Sensing"*, `arXiv:2101.05113v1` (2021).

## Main declarations

- `Papers.arxiv_2101_05113.rip_distance_inner`,
  `Papers.arxiv_2101_05113.rip_distance_trace`,
  `Papers.arxiv_2101_05113.rip_distance_mul`: RIP near-orthogonality bounds
  (`lemma_rip_distance`).
- `Papers.arxiv_2101_05113.frobeniusInnerCLM`,
  `Papers.arxiv_2101_05113.frobeniusInnerCLM_apply`: continuous Frobenius inner-product linear
  functional compatible with `HasFDerivAt`.
- `Papers.arxiv_2101_05113.sensingLoss_hasFDerivAt`,
  `Papers.arxiv_2101_05113.sensingLoss_hasFDerivAt_left`,
  `Papers.arxiv_2101_05113.sensingLoss_hasFDerivAt_right`,
  `Papers.arxiv_2101_05113.sensingLoss_hasGradientAt_left`,
  `Papers.arxiv_2101_05113.sensingLoss_hasGradientAt_right`,
  `Papers.arxiv_2101_05113.mfLoss_hasFDerivAt`,
  `Papers.arxiv_2101_05113.mfLoss_hasFDerivAt_left`,
  `Papers.arxiv_2101_05113.mfLoss_hasFDerivAt_right`,
  `Papers.arxiv_2101_05113.mfLoss_hasGradientAt_left`,
  `Papers.arxiv_2101_05113.mfLoss_hasGradientAt_right`: exact Fréchet derivative and Frobenius
  gradient identities for `sensingLoss` and `mfLoss`.
- `Papers.arxiv_2101_05113.GroundTruthSVD.rank_le_left`,
  `Papers.arxiv_2101_05113.GroundTruthSVD.rank_le_right`,
  `Papers.arxiv_2101_05113.GroundTruthSVD.mstar_norm_sq`,
  `Papers.arxiv_2101_05113.GroundTruthSVD.mstar_norm_ge_sigmaMin`: rank and Frobenius norm
  identities for `GroundTruthSVD`.
- `Papers.arxiv_2101_05113.init_spectralNorm_sq_bounds`,
  `Papers.arxiv_2101_05113.init_stepSize_bounds`: equivalence between initial spectral norms
  `‖X₀‖²`, `‖Y₀‖²` and `σ_max` inside the local basin.
- `Papers.arxiv_2101_05113.matrix_sensing_alignment_stable`,
  `Papers.arxiv_2101_05113.matrix_sensing_convergence_of`,
  `Papers.arxiv_2101_05113.matrix_sensing_convergence`: local linear convergence of unregularized
  gradient descent for asymmetric low-rank matrix sensing (`thm:matrix_sensing`).

## Source correspondence

- `results.tex`:
  - `subeq:gd_sensing` (`results.tex:100-101`): `sensingLoss_hasFDerivAt_left`,
    `sensingLoss_hasFDerivAt_right`, `sensingLoss_hasGradientAt_left`,
    `sensingLoss_hasGradientAt_right`.
  - `thm:matrix_sensing` (`results.tex:129-144`): `matrix_sensing_convergence_of`,
    `matrix_sensing_convergence`.
- `analysis.tex`:
  - `eq:gd-update` (`analysis.tex:80-82`): `mfLoss_hasFDerivAt_left`, `mfLoss_hasFDerivAt_right`,
    `mfLoss_hasGradientAt_left`, `mfLoss_hasGradientAt_right`.
  - Step-size equivalence footnote (`analysis.tex:337`): `init_spectralNorm_sq_bounds`,
    `init_stepSize_bounds`.
  - `lemma_rip_distance` (`analysis.tex:351-366`): `rip_distance_inner`, `rip_distance_trace`,
    `rip_distance_mul`.

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2101_05113

section RIPLemma

/-- **Low-rank RIP near-orthogonality (`lemma_rip_distance`, inner-product form)**: if `A` satisfies
rank-`2r` RIP with constant `δ`, then for all `M₁, M₂` of rank at most `r`,
`|matrixRIPOp A M₁ ⬝ᵥ matrixRIPOp A M₂ - ⟪M₁, M₂⟫_ℝ| ≤ δ * ‖M₁‖ * ‖M₂‖`. -/
theorem rip_distance_inner {m n₁ n₂ r : ℕ} {A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ}
    {δ : ℝ} (hRIP : Matrix.IsMatrixRIP A (2 * r) δ)
    {M₁ M₂ : Matrix (Fin n₁) (Fin n₂) ℝ} (hM₁ : M₁.rank ≤ r) (hM₂ : M₂.rank ≤ r) :
    |Matrix.matrixRIPOp A M₁ ⬝ᵥ Matrix.matrixRIPOp A M₂ - ⟪M₁, M₂⟫_ℝ| ≤
      δ * ‖M₁‖ * ‖M₂‖ :=
  hRIP.abs_inner_sub_le hM₁ hM₂

/-- **Low-rank RIP near-orthogonality (`lemma_rip_distance`, trace form)**: if `A` satisfies
rank-`2r` RIP with constant `δ`, then for all `M₁, M₂` of rank at most `r`,
`|((matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * M₂ᵀ).trace| ≤ δ * ‖M₁‖ * ‖M₂‖`. -/
theorem rip_distance_trace {m n₁ n₂ r : ℕ} {A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ}
    {δ : ℝ} (hRIP : Matrix.IsMatrixRIP A (2 * r) δ)
    {M₁ M₂ : Matrix (Fin n₁) (Fin n₂) ℝ} (hM₁ : M₁.rank ≤ r) (hM₂ : M₂.rank ≤ r) :
    |((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁) - M₁) * M₂ᵀ).trace| ≤
      δ * ‖M₁‖ * ‖M₂‖ :=
  hRIP.abs_trace_sub_le hM₁ hM₂

/-- **Low-rank RIP perturbation (`lemma_rip_distance`, operator-product form)**: if `A` satisfies
rank-`2r` RIP with constant `δ`, `M₁.rank ≤ r`, and `B : Matrix (Fin n₂) (Fin r) ℝ`, then
`‖(matrixRIPAdjoint A (matrixRIPOp A M₁) - M₁) * B‖ ≤ δ * ‖M₁‖ * Matrix.spectralNorm B`. -/
theorem rip_distance_mul {m n₁ n₂ r : ℕ} {A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ}
    {δ : ℝ} (hRIP : Matrix.IsMatrixRIP A (2 * r) δ)
    {M₁ : Matrix (Fin n₁) (Fin n₂) ℝ} (hM₁ : M₁.rank ≤ r)
    (B : Matrix (Fin n₂) (Fin r) ℝ) :
    ‖(Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A M₁) - M₁) * B‖ ≤
      δ * ‖M₁‖ * Matrix.spectralNorm B :=
  hRIP.frobenius_norm_sub_mul_le (by simp) hM₁ B

end RIPLemma

section FrechetGradients

/-- Continuous `ℝ`-linear functional `Δ ↦ ⟪G, Δ⟫_ℝ` on `Matrix (Fin m) (Fin n) ℝ`, using the
canonical `Matrix.module` instance compatible with `HasFDerivAt`. -/
noncomputable def frobeniusInnerCLM {m n : ℕ} (G : Matrix (Fin m) (Fin n) ℝ) :
    @ContinuousLinearMap ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ)
      (Matrix (Fin m) (Fin n) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusSeminormedAddCommGroup.toAddCommMonoid
      ℝ PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      Real.instAddCommMonoid
      Matrix.frobeniusNormedSpace.toModule Semiring.toModule :=
  let : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun Δ ↦ ⟪G, Δ⟫_ℝ
      map_add' := fun Δ₁ Δ₂ ↦ inner_add_right G Δ₁ Δ₂
      map_smul' := fun c Δ ↦ by
        rw [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul,
          smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change G i j * (c * Δ i j) = c * (G i j * Δ i j)
        ring }
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Pointwise evaluation of `frobeniusInnerCLM`. -/
@[simp, grind =]
theorem frobeniusInnerCLM_apply {m n : ℕ} (G Δ : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusInnerCLM G Δ = ⟪G, Δ⟫_ℝ := by
  rfl

private lemma frobenius_inner_mul_transpose_right {n₁ n₂ r : ℕ}
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (H : Matrix (Fin n₁) (Fin r) ℝ)
    (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    ⟪M, H * Yᵀ⟫_ℝ = ⟪M * Y, H⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hM : Mᴴ = Mᵀ := by ext i j; simp
  have hMY : (M * Y)ᴴ = (M * Y)ᵀ := by ext i j; simp
  rw [hM, hMY, Matrix.transpose_mul, Matrix.trace_mul_comm Mᵀ (H * Yᵀ), Matrix.mul_assoc,
    Matrix.trace_mul_comm H (Yᵀ * Mᵀ)]

private lemma frobenius_inner_mul_transpose_left {n₁ n₂ r : ℕ}
    (M : Matrix (Fin n₁) (Fin n₂) ℝ) (X : Matrix (Fin n₁) (Fin r) ℝ)
    (H : Matrix (Fin n₂) (Fin r) ℝ) :
    ⟪M, X * Hᵀ⟫_ℝ = ⟪Mᵀ * X, H⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have hM : Mᴴ = Mᵀ := by ext i j; simp
  have hMX : (Mᵀ * X)ᴴ = (Mᵀ * X)ᵀ := by ext i j; simp
  rw [hM, hMX, ← Matrix.mul_assoc Mᵀ X Hᵀ, ← Matrix.trace_transpose,
    Matrix.transpose_mul (Mᵀ * X) Hᵀ, Matrix.transpose_transpose,
    Matrix.trace_mul_comm H (Mᵀ * X)ᵀ]

private lemma isBoundedBilinearMap_mul_transpose (n₁ n₂ r : ℕ) :
    IsBoundedBilinearMap ℝ
      (fun p : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦ p.1 * p.2ᵀ) where
  add_left X₁ X₂ Y := Matrix.add_mul X₁ X₂ Yᵀ
  smul_left c X Y := Matrix.smul_mul c X Yᵀ
  add_right X Y₁ Y₂ := by rw [Matrix.transpose_add, Matrix.mul_add]
  smul_right c X Y := by rw [Matrix.transpose_smul, Matrix.mul_smul]
  bound := ⟨1, zero_lt_one, fun X Y ↦ by
    have h := Matrix.frobenius_norm_mul_le_mul_spectralNorm X Yᵀ
    rw [Matrix.spectralNorm_transpose] at h
    exact h.trans (by
      simpa [one_mul] using
        mul_le_mul_of_nonneg_left (Matrix.spectralNorm_le_frobenius_norm Y) (norm_nonneg X))⟩

private noncomputable def matrixRIPOpCLM {m n₁ n₂ : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) :
    @ContinuousLinearMap ℝ ℝ Real.semiring Real.semiring (RingHom.id ℝ)
      (Matrix (Fin n₁) (Fin n₂) ℝ)
      Matrix.frobeniusSeminormedAddCommGroup.toUniformSpace.toTopologicalSpace
      Matrix.frobeniusSeminormedAddCommGroup.toAddCommMonoid
      (EuclideanSpace ℝ (Fin m)) inferInstance inferInstance
      Matrix.frobeniusNormedSpace.toModule inferInstance :=
  let : NormedAddCommGroup (Matrix (Fin n₁) (Fin n₂) ℝ) := Matrix.frobeniusNormedAddCommGroup
  let : NormedSpace ℝ (Matrix (Fin n₁) (Fin n₂) ℝ) := Matrix.frobeniusNormedSpace
  let L : Matrix (Fin n₁) (Fin n₂) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun M ↦ WithLp.toLp 2 (Matrix.matrixRIPOp A M)
      map_add' := fun M₁ M₂ ↦ by ext i; simp [Matrix.matrixRIPOp_apply, inner_add_right]
      map_smul' := fun c M ↦ by
        ext i
        change Matrix.matrixRIPOp A (c • M) i = c * Matrix.matrixRIPOp A M i
        rw [Matrix.matrixRIPOp_smul, Pi.smul_apply, smul_eq_mul] }
  ⟨L, L.continuous_of_finiteDimensional⟩

@[simp]
private lemma matrixRIPOpCLM_apply {m n₁ n₂ : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    matrixRIPOpCLM A M = WithLp.toLp 2 (Matrix.matrixRIPOp A M) := by
  rfl

private lemma euclideanSpace_inner_toLp {m : ℕ} (u v : Fin m → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma hasFDerivAt_frobenius_norm_sq {n₁ n₂ : ℕ} (M : Matrix (Fin n₁) (Fin n₂) ℝ) :
    HasFDerivAt (fun A : Matrix (Fin n₁) (Fin n₂) ℝ ↦ ‖A‖ ^ 2)
      ((2 : ℝ) • frobeniusInnerCLM M) M := by
  refine HasFDerivAt.of_isLittleO ?_
  have hrem : (fun A : Matrix (Fin n₁) (Fin n₂) ℝ ↦
      ‖A‖ ^ 2 - ‖M‖ ^ 2 - ((2 : ℝ) • frobeniusInnerCLM M) (A - M)) =
      fun A ↦ ‖A - M‖ ^ 2 := by
    ext A
    have hnorm : ‖A‖ ^ 2 = ‖M‖ ^ 2 + 2 * ⟪M, A - M⟫_ℝ + ‖A - M‖ ^ 2 := by
      have h1 : ‖A‖ ^ 2 = ⟪M + (A - M), M + (A - M)⟫_ℝ := by
        rw [add_sub_cancel, real_inner_self_eq_norm_sq]
      rw [h1, inner_add_left, inner_add_right, inner_add_right, real_inner_comm (A - M) M,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      ring
    rw [hnorm]
    simp only [smul_apply, smul_eq_mul, frobeniusInnerCLM_apply]
    ring
  rw [hrem, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds M hc] with A hA
  rw [Metric.mem_ball, dist_eq_norm] at hA
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right hA.le (norm_nonneg _)

private lemma hasGradientAt_of_frobeniusInner {n₁ n₂ : ℕ}
    {f : Matrix (Fin n₁) (Fin n₂) ℝ → ℝ} {G X : Matrix (Fin n₁) (Fin n₂) ℝ}
    (h : HasFDerivAt f (frobeniusInnerCLM G) X) : HasGradientAt f G X := by
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Asymptotics.isLittleO_iff.mp h.isLittleO hc] with x' hx'
  simpa only [Real.norm_eq_abs, frobeniusInnerCLM_apply] using hx'

/-- Joint Fréchet derivative of `sensingLoss A y` with respect to `(X, Y)`. -/
theorem sensingLoss_hasFDerivAt {m n₁ n₂ r : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    let grad := Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (X * Yᵀ) - y)
    HasFDerivAt
      (fun Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦
        sensingLoss A y Z.1 Z.2)
      ((frobeniusInnerCLM (grad * Y)).coprod (frobeniusInnerCLM (gradᵀ * X))) (X, Y) := by
  intro grad
  have hB := isBoundedBilinearMap_mul_transpose n₁ n₂ r
  have hmul : HasFDerivAt
      (fun Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦ Z.1 * Z.2ᵀ)
      (hB.deriv (X, Y)) (X, Y) := hB.hasFDerivAt (X, Y)
  have hop : HasFDerivAt
      (fun Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦
        WithLp.toLp 2 (y - Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ)))
      (-((matrixRIPOpCLM A).comp (hB.deriv (X, Y)))) (X, Y) := by
    have hcomp := (matrixRIPOpCLM A).hasFDerivAt.comp (X, Y) hmul
    have hfun :
        (fun Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦
          WithLp.toLp 2 (y - Matrix.matrixRIPOp A (Z.1 * Z.2ᵀ))) =
        fun Z ↦ WithLp.toLp 2 y - matrixRIPOpCLM A (Z.1 * Z.2ᵀ) :=
      funext fun Z ↦ rfl
    rw [hfun]
    exact ((hasFDerivAt_const (WithLp.toLp 2 y) (X, Y)).sub hcomp).congr_fderiv
      (zero_sub _)
  have hloss := hop.norm_sq.const_mul (1 / 2 : ℝ)
  simp_rw [← sensingLoss_def] at hloss
  refine hloss.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dX, dY⟩ ↦ ?_
  have hderiv : hB.deriv (X, Y) (dX, dY) = X * dYᵀ + dX * Yᵀ := rfl
  have hinner_eq :
      ⟪WithLp.toLp 2 (y - Matrix.matrixRIPOp A (X * Yᵀ)),
          -(matrixRIPOpCLM A (X * dYᵀ + dX * Yᵀ))⟫_ℝ =
        ⟪grad, X * dYᵀ + dX * Yᵀ⟫_ℝ := by
    rw [inner_neg_right, ← inner_neg_left, matrixRIPOpCLM_apply]
    have hneg : -(WithLp.toLp 2 (y - Matrix.matrixRIPOp A (X * Yᵀ))) =
        WithLp.toLp 2 (Matrix.matrixRIPOp A (X * Yᵀ) - y) := by
      ext i; simp
    rw [hneg, euclideanSpace_inner_toLp, Matrix.inner_matrixRIPOp_eq_frobenius_inner]
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply, hderiv,
    ContinuousLinearMap.coprod_apply, frobeniusInnerCLM_apply]
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, hinner_eq, inner_add_right,
    frobenius_inner_mul_transpose_left, frobenius_inner_mul_transpose_right]
  ring

/-- Fréchet derivative of `X' ↦ sensingLoss A y X' Y` (`subeq:gd_sensing`). -/
theorem sensingLoss_hasFDerivAt_left {m n₁ n₂ r : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasFDerivAt (fun X' ↦ sensingLoss A y X' Y)
      (frobeniusInnerCLM
        (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (X * Yᵀ) - y) * Y)) X := by
  have hcomp := (sensingLoss_hasFDerivAt A y X Y).comp X
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) X Y)
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dX ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coprod_apply, map_zero, add_zero]

/-- Fréchet derivative of `Y' ↦ sensingLoss A y X Y'` (`subeq:gd_sensing`). -/
theorem sensingLoss_hasFDerivAt_right {m n₁ n₂ r : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasFDerivAt (fun Y' ↦ sensingLoss A y X Y')
      (frobeniusInnerCLM
        ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (X * Yᵀ) - y))ᵀ * X)) Y := by
  have hcomp := (sensingLoss_hasFDerivAt A y X Y).comp Y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) X Y)
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dY ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coprod_apply, map_zero, zero_add]

/-- Frobenius gradient of `X' ↦ sensingLoss A y X' Y` (`subeq:gd_sensing`). -/
theorem sensingLoss_hasGradientAt_left {m n₁ n₂ r : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasGradientAt (fun X' ↦ sensingLoss A y X' Y)
      (Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (X * Yᵀ) - y) * Y) X :=
  hasGradientAt_of_frobeniusInner (sensingLoss_hasFDerivAt_left A y X Y)

/-- Frobenius gradient of `Y' ↦ sensingLoss A y X Y'` (`subeq:gd_sensing`). -/
theorem sensingLoss_hasGradientAt_right {m n₁ n₂ r : ℕ}
    (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) (y : Fin m → ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasGradientAt (fun Y' ↦ sensingLoss A y X Y')
      ((Matrix.matrixRIPAdjoint A (Matrix.matrixRIPOp A (X * Yᵀ) - y))ᵀ * X) Y :=
  hasGradientAt_of_frobeniusInner (sensingLoss_hasFDerivAt_right A y X Y)

/-- Joint Fréchet derivative of `mfLoss Mstar` with respect to `(X, Y)`. -/
theorem mfLoss_hasFDerivAt {n₁ n₂ r : ℕ} (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasFDerivAt
      (fun Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦
        mfLoss Mstar Z.1 Z.2)
      ((frobeniusInnerCLM ((X * Yᵀ - Mstar) * Y)).coprod
        (frobeniusInnerCLM ((X * Yᵀ - Mstar)ᵀ * X))) (X, Y) := by
  have hB := isBoundedBilinearMap_mul_transpose n₁ n₂ r
  have hsub : HasFDerivAt
      (fun Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦ Z.1 * Z.2ᵀ - Mstar)
      (hB.deriv (X, Y)) (X, Y) :=
    (hB.hasFDerivAt (X, Y)).sub_const Mstar
  have hloss : HasFDerivAt
      (fun Z : Matrix (Fin n₁) (Fin r) ℝ × Matrix (Fin n₂) (Fin r) ℝ ↦
        mfLoss Mstar Z.1 Z.2)
      ((1 / 2 : ℝ) • (((2 : ℝ) • frobeniusInnerCLM (X * Yᵀ - Mstar)).comp
        (hB.deriv (X, Y)))) (X, Y) := by
    simp_rw [mfLoss_def]
    exact ((hasFDerivAt_frobenius_norm_sq (X * Yᵀ - Mstar)).comp (X, Y) hsub).const_mul
      (1 / 2 : ℝ)
  refine hloss.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dX, dY⟩ ↦ ?_
  have hderiv : hB.deriv (X, Y) (dX, dY) = X * dYᵀ + dX * Yᵀ := rfl
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
    frobeniusInnerCLM_apply, hderiv, ContinuousLinearMap.coprod_apply]
  rw [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul, inner_add_right,
    frobenius_inner_mul_transpose_left, frobenius_inner_mul_transpose_right]
  ring

/-- Fréchet derivative of `X' ↦ mfLoss Mstar X' Y` (`eq:gd-update`). -/
theorem mfLoss_hasFDerivAt_left {n₁ n₂ r : ℕ} (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasFDerivAt (fun X' ↦ mfLoss Mstar X' Y)
      (frobeniusInnerCLM ((X * Yᵀ - Mstar) * Y)) X := by
  have hcomp := (mfLoss_hasFDerivAt Mstar X Y).comp X
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) X Y)
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dX ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.coprod_apply, map_zero, add_zero]

/-- Fréchet derivative of `Y' ↦ mfLoss Mstar X Y'` (`eq:gd-update`). -/
theorem mfLoss_hasFDerivAt_right {n₁ n₂ r : ℕ} (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasFDerivAt (fun Y' ↦ mfLoss Mstar X Y')
      (frobeniusInnerCLM ((X * Yᵀ - Mstar)ᵀ * X)) Y := by
  have hcomp := (mfLoss_hasFDerivAt Mstar X Y).comp Y
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) X Y)
  refine hcomp.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun dY ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.coprod_apply, map_zero, zero_add]

/-- Frobenius gradient of `X' ↦ mfLoss Mstar X' Y` (`eq:gd-update`). -/
theorem mfLoss_hasGradientAt_left {n₁ n₂ r : ℕ} (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasGradientAt (fun X' ↦ mfLoss Mstar X' Y) ((X * Yᵀ - Mstar) * Y) X :=
  hasGradientAt_of_frobeniusInner (mfLoss_hasFDerivAt_left Mstar X Y)

/-- Frobenius gradient of `Y' ↦ mfLoss Mstar X Y'` (`eq:gd-update`). -/
theorem mfLoss_hasGradientAt_right {n₁ n₂ r : ℕ} (Mstar : Matrix (Fin n₁) (Fin n₂) ℝ)
    (X : Matrix (Fin n₁) (Fin r) ℝ) (Y : Matrix (Fin n₂) (Fin r) ℝ) :
    HasGradientAt (fun Y' ↦ mfLoss Mstar X Y') ((X * Yᵀ - Mstar)ᵀ * X) Y :=
  hasGradientAt_of_frobeniusInner (mfLoss_hasFDerivAt_right Mstar X Y)

end FrechetGradients

section GroundTruthHelpers

namespace GroundTruthSVD

variable {n₁ n₂ r : ℕ}

/-- Row-dimension bound `r ≤ n₁` from column orthonormality of `gt.Ustar`. -/
theorem rank_le_left (gt : GroundTruthSVD n₁ n₂ r) : r ≤ n₁ :=
  (Matrix.isOrthonormalCols_iff.mpr gt.hu).le_of_fin

/-- Column-dimension bound `r ≤ n₂` from column orthonormality of `gt.Vstar`. -/
theorem rank_le_right (gt : GroundTruthSVD n₁ n₂ r) : r ≤ n₂ :=
  (Matrix.isOrthonormalCols_iff.mpr gt.hv).le_of_fin

/-- Squared Frobenius norm of `gt.Mstar` equals the sum of squared singular values. -/
theorem mstar_norm_sq (gt : GroundTruthSVD n₁ n₂ r) :
    ‖gt.Mstar‖ ^ 2 = ∑ i : Fin r, gt.sigma i ^ 2 := by
  let D : Matrix.CompactSVD n₁ n₂ r := ⟨gt.Ustar, gt.sigma, gt.Vstar⟩
  have hD : D.IsCompactSVD gt.Mstar :=
    ⟨Matrix.isOrthonormalCols_iff.mpr gt.hu, Matrix.isOrthonormalCols_iff.mpr gt.hv,
      fun i ↦ (gt.hsigma_pos i).le, gt.hMstar⟩
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp_rw [← sq]
  exact hD.sum_sq_eq_sum_sq_entries.symm

/-- Frobenius norm lower bound `gt.sigmaMin hr ≤ ‖gt.Mstar‖` for `1 ≤ r`. -/
theorem mstar_norm_ge_sigmaMin (gt : GroundTruthSVD n₁ n₂ r) (hr : 1 ≤ r) :
    gt.sigmaMin hr ≤ ‖gt.Mstar‖ := by
  refine (sq_le_sq₀ (gt.sigmaMin_pos hr).le (norm_nonneg _)).mp ?_
  rw [gt.mstar_norm_sq, sigmaMin_def]
  exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (gt.sigma i))
    (Finset.mem_univ (⟨r - 1, Nat.sub_lt hr Nat.one_pos⟩ : Fin r))

end GroundTruthSVD

end GroundTruthHelpers

section MatrixSensingTheorem

private lemma spectralNorm_mul_orthogonal {n r : ℕ} (M : Matrix (Fin n) (Fin r) ℝ)
    (R : Matrix.orthogonalGroup (Fin r) ℝ) :
    Matrix.spectralNorm (M * (R : Matrix (Fin r) (Fin r) ℝ)) = Matrix.spectralNorm M := by
  have hRt : ((R : Matrix (Fin r) (Fin r) ℝ)ᵀ).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    exact orthogonal_mul_transpose_self R
  simpa only [Matrix.transpose_transpose] using hRt.spectralNorm_mul_transpose_right M

/-- **Initial spectral-norm equivalence inside the local basin**: when
`orthAlignDist [X₀; Y₀] [X⋆; Y⋆] ≤ c₀ * κ ^ (-3/2) * √σ_min` with `0 < c₀ ≤ 1 / 100`, both
`‖X₀‖²` and `‖Y₀‖²` lie in `[(9 / 10) * σ_max, (10 / 9) * σ_max]`. -/
theorem init_spectralNorm_sq_bounds {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) {c₀ : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (hinit : orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
      c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) :
    ((9 / 10 : ℝ) * gt.sigmaMax hr ≤ Matrix.spectralNorm X₀ ^ 2 ∧
        Matrix.spectralNorm X₀ ^ 2 ≤ (10 / 9 : ℝ) * gt.sigmaMax hr) ∧
      ((9 / 10 : ℝ) * gt.sigmaMax hr ≤ Matrix.spectralNorm Y₀ ^ 2 ∧
        Matrix.spectralNorm Y₀ ^ 2 ≤ (10 / 9 : ℝ) * gt.sigmaMax hr) := by
  have hσmax_pos := gt.sigmaMax_pos hr
  have hκ_pos := gt.kappa_pos hr
  have hκ_ge := gt.one_le_kappa hr
  obtain ⟨Rhat, hRhat_eq, _⟩ :=
    exists_best_rotation (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar)
  set R₀ : Matrix (Fin r) (Fin r) ℝ := (Rhat : Matrix (Fin r) (Fin r) ℝ)
  have hnorm_eq : ‖X₀ * R₀ - gt.Xstar‖ ^ 2 + ‖Y₀ * R₀ - gt.Ystar‖ ^ 2 =
      orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ^ 2 := by
    rw [← hRhat_eq, stackFactors_mul, stackFactors_sub, norm_sq_stackFactors]
  have hrpow_le : (gt.kappa hr) ^ (-(3 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hκ_ge (by norm_num)
  have hsqrt_le : Real.sqrt (gt.sigmaMin hr) ≤ Real.sqrt (gt.sigmaMax hr) :=
    Real.sqrt_le_sqrt (gt.sigmaMin_le_sigmaMax hr)
  have hbasin : orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
      (1 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) := by
    refine hinit.trans ?_
    have h1 : c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) ≤ 1 / 100 := by
      nlinarith only [hc₀_pos, hc₀_le, hrpow_le, Real.rpow_nonneg hκ_pos.le (-(3 / 2 : ℝ))]
    exact mul_le_mul h1 hsqrt_le (Real.sqrt_nonneg _) (by norm_num)
  have hbasin_sq := pow_le_pow_left₀ (orthAlignDist_nonneg _ _) hbasin 2
  have hX_frob : ‖X₀ * R₀ - gt.Xstar‖ ≤ (1 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) :=
    le_of_sq_le_sq (by linarith only [hnorm_eq, hbasin_sq, sq_nonneg ‖Y₀ * R₀ - gt.Ystar‖])
      (by positivity)
  have hY_frob : ‖Y₀ * R₀ - gt.Ystar‖ ≤ (1 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) :=
    le_of_sq_le_sq (by linarith only [hnorm_eq, hbasin_sq, sq_nonneg ‖X₀ * R₀ - gt.Xstar‖])
      (by positivity)
  have hX_spec_diff : Matrix.spectralNorm (X₀ * R₀ - gt.Xstar) ≤
      (1 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) :=
    (Matrix.spectralNorm_le_frobenius_norm _).trans hX_frob
  have hY_spec_diff : Matrix.spectralNorm (Y₀ * R₀ - gt.Ystar) ≤
      (1 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) :=
    (Matrix.spectralNorm_le_frobenius_norm _).trans hY_frob
  have hX_bounds : (99 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) ≤ Matrix.spectralNorm X₀ ∧
      Matrix.spectralNorm X₀ ≤ (101 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) := by
    have hrot : Matrix.spectralNorm (X₀ * R₀) = Matrix.spectralNorm X₀ :=
      spectralNorm_mul_orthogonal X₀ Rhat
    have hup : Matrix.spectralNorm X₀ ≤ (101 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) := by
      rw [← hrot, show X₀ * R₀ = gt.Xstar + (X₀ * R₀ - gt.Xstar) by abel]
      have hadd := Matrix.spectralNorm_add_le gt.Xstar (X₀ * R₀ - gt.Xstar)
      rw [gt.xstar_spectralNorm hr] at hadd
      linarith only [hadd, hX_spec_diff]
    have hlow : (99 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) ≤ Matrix.spectralNorm X₀ := by
      have hadd := Matrix.spectralNorm_add_le (X₀ * R₀) (gt.Xstar - X₀ * R₀)
      rw [show X₀ * R₀ + (gt.Xstar - X₀ * R₀) = gt.Xstar by abel, hrot,
        gt.xstar_spectralNorm hr, Matrix.spectralNorm_sub_rev] at hadd
      linarith only [hadd, hX_spec_diff]
    exact ⟨hlow, hup⟩
  have hY_bounds : (99 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) ≤ Matrix.spectralNorm Y₀ ∧
      Matrix.spectralNorm Y₀ ≤ (101 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) := by
    have hrot : Matrix.spectralNorm (Y₀ * R₀) = Matrix.spectralNorm Y₀ :=
      spectralNorm_mul_orthogonal Y₀ Rhat
    have hup : Matrix.spectralNorm Y₀ ≤ (101 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) := by
      rw [← hrot, show Y₀ * R₀ = gt.Ystar + (Y₀ * R₀ - gt.Ystar) by abel]
      have hadd := Matrix.spectralNorm_add_le gt.Ystar (Y₀ * R₀ - gt.Ystar)
      rw [gt.ystar_spectralNorm hr] at hadd
      linarith only [hadd, hY_spec_diff]
    have hlow : (99 / 100 : ℝ) * Real.sqrt (gt.sigmaMax hr) ≤ Matrix.spectralNorm Y₀ := by
      have hadd := Matrix.spectralNorm_add_le (Y₀ * R₀) (gt.Ystar - Y₀ * R₀)
      rw [show Y₀ * R₀ + (gt.Ystar - Y₀ * R₀) = gt.Ystar by abel, hrot,
        gt.ystar_spectralNorm hr, Matrix.spectralNorm_sub_rev] at hadd
      linarith only [hadd, hY_spec_diff]
    exact ⟨hlow, hup⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have hsq := pow_le_pow_left₀ (by positivity) hX_bounds.1 2
    rw [mul_pow, Real.sq_sqrt hσmax_pos.le] at hsq
    linarith only [hsq, hσmax_pos]
  · have hsq := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg X₀) hX_bounds.2 2
    rw [mul_pow, Real.sq_sqrt hσmax_pos.le] at hsq
    linarith only [hsq, hσmax_pos]
  · have hsq := pow_le_pow_left₀ (by positivity) hY_bounds.1 2
    rw [mul_pow, Real.sq_sqrt hσmax_pos.le] at hsq
    linarith only [hsq, hσmax_pos]
  · have hsq := pow_le_pow_left₀ (Matrix.spectralNorm_nonneg Y₀) hY_bounds.2 2
    rw [mul_pow, Real.sq_sqrt hσmax_pos.le] at hsq
    linarith only [hsq, hσmax_pos]

/-- **Step-size equivalence inside the local basin**: for `0 < c₀ ≤ 1 / 100`, the effective
step sizes `η * σ_max / ‖Y₀‖²` and `η * σ_max / ‖X₀‖²` satisfy
`(9 / 10) * η ≤ ηX, ηY ≤ (10 / 9) * η`. -/
theorem init_stepSize_bounds {n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) {c₀ η : ℝ} (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ 1 / 100)
    (hη_nonneg : 0 ≤ η)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (hinit : orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
      c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) :
    ((9 / 10 : ℝ) * η ≤ η * gt.sigmaMax hr / Matrix.spectralNorm Y₀ ^ 2 ∧
        η * gt.sigmaMax hr / Matrix.spectralNorm Y₀ ^ 2 ≤ (10 / 9 : ℝ) * η) ∧
      ((9 / 10 : ℝ) * η ≤ η * gt.sigmaMax hr / Matrix.spectralNorm X₀ ^ 2 ∧
        η * gt.sigmaMax hr / Matrix.spectralNorm X₀ ^ 2 ≤ (10 / 9 : ℝ) * η) := by
  have hσmax_pos := gt.sigmaMax_pos hr
  obtain ⟨⟨hX_low, hX_high⟩, ⟨hY_low, hY_high⟩⟩ :=
    init_spectralNorm_sq_bounds hr gt hc₀_pos hc₀_le X₀ Y₀ hinit
  have hX_pos : 0 < Matrix.spectralNorm X₀ ^ 2 := by linarith only [hX_low, hσmax_pos]
  have hY_pos : 0 < Matrix.spectralNorm Y₀ ^ 2 := by linarith only [hY_low, hσmax_pos]
  refine ⟨⟨(le_div_iff₀ hY_pos).mpr ?_, (div_le_iff₀ hY_pos).mpr ?_⟩,
    ⟨(le_div_iff₀ hX_pos).mpr ?_, (div_le_iff₀ hX_pos).mpr ?_⟩⟩
  · have h1 := mul_le_mul_of_nonneg_left hY_high (by positivity : 0 ≤ (9 / 10 : ℝ) * η)
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_left hY_low (by positivity : 0 ≤ (10 / 9 : ℝ) * η)
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_left hX_high (by positivity : 0 ≤ (9 / 10 : ℝ) * η)
    linarith only [h1]
  · have h1 := mul_le_mul_of_nonneg_left hX_low (by positivity : 0 ≤ (10 / 9 : ℝ) * η)
    linarith only [h1]

/-- Parameterized local linear convergence and optimal-alignment stability for unregularized
gradient descent in asymmetric low-rank matrix sensing (`sensingGDIter`). -/
theorem matrix_sensing_alignment_stable {m n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ)
    {δ c₀ η : ℝ} (hRIP : Matrix.IsMatrixRIP A (2 * r) δ) (hδ_le : δ ≤ 1 / 1000)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 120) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ η / 200000)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (hinit : orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
      c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) :
    ∃ Rhat : Matrix.orthogonalGroup (Fin r) ℝ,
      ‖stackFactors X₀ Y₀ * (Rhat : Matrix (Fin r) (Fin r) ℝ) -
          stackFactors gt.Xstar gt.Ystar‖ =
        orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ∧
      ∀ t : ℕ,
        let Z := sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀ η t
        Matrix.invertibleAlignDist Z.1 gt.Xstar Z.2 gt.Ystar ≤
          (1 - η / (50 * gt.kappa hr)) ^ t *
            Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar ∧
        ∃ Q : Matrix (Fin r) (Fin r) ℝ,
          Matrix.IsOptimalAlignment Z.1 gt.Xstar Z.2 gt.Ystar Q ∧
          ‖Q - (Rhat : Matrix (Fin r) (Fin r) ℝ)‖ ≤ 1 / (400 * Real.sqrt (gt.kappa hr)) := by
  have hc₀_100 : c₀ ≤ 1 / 100 := by linarith only [hc₀_le, hη_le]
  obtain ⟨⟨hηX_low, hηX_high⟩, ⟨hηY_low, hηY_high⟩⟩ :=
    init_stepSize_bounds hr gt hc₀_pos hc₀_100 hη_pos.le X₀ Y₀ hinit
  obtain ⟨Rhat, hRhat_eq, hconv⟩ := rip_two_step_gd_convergence hr gt A hRIP hδ_le hη_pos hη_le
    hc₀_pos hc₀_le hηX_low hηX_high hηY_low hηY_high X₀ Y₀ hinit
  refine ⟨Rhat, hRhat_eq, fun t ↦ ?_⟩
  have hiter := sensingTwoStepGDIter_eq_sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar)
    X₀ Y₀ (gt.sigmaMax_pos hr).ne' η t
  simpa only [hiter] using hconv t

/-- Parameterized local linear convergence of `sensingGDIter` (`subeq:gd_sensing`) for
asymmetric low-rank matrix sensing (`thm:matrix_sensing`). -/
theorem matrix_sensing_convergence_of {m n₁ n₂ r : ℕ} (hr : 1 ≤ r)
    (gt : GroundTruthSVD n₁ n₂ r) (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ)
    {δ c₀ η : ℝ} (hRIP : Matrix.IsMatrixRIP A (2 * r) δ) (hδ_le : δ ≤ 1 / 1000)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 120) (hc₀_pos : 0 < c₀) (hc₀_le : c₀ ≤ η / 200000)
    (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ)
    (hinit : orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
      c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr)) (t : ℕ) :
    Matrix.invertibleAlignDist
        (sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀ η t).1 gt.Xstar
        (sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀ η t).2 gt.Ystar ≤
      (1 - η / (50 * gt.kappa hr)) ^ t *
        Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar := by
  obtain ⟨_, _, hconv⟩ := matrix_sensing_alignment_stable hr gt A hRIP hδ_le hη_pos hη_le
    hc₀_pos hc₀_le X₀ Y₀ hinit
  exact (hconv t).1

/-- **Local linear convergence for asymmetric matrix sensing (`thm:matrix_sensing`)**: there
exist universal constants `c > 0`, `c₀ > 0`, and `c₁ > 0` such that whenever `A` satisfies rank-`2r`
RIP with `δ ≤ c` and the initialization `(X₀, Y₀)` lies in the local basin
`orthAlignDist [X₀; Y₀] [X⋆; Y⋆] ≤ c₀ * κ ^ (-3/2) * √σ_min`, the iterates of unregularized
gradient descent (`sensingGDIter`) with step size `c₁` converge linearly in
`invertibleAlignDist` at rate `1 - c₁ / (50 * κ)`. -/
theorem matrix_sensing_convergence :
    ∃ c > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ c₁ > (0 : ℝ),
      ∀ {m n₁ n₂ r : ℕ} (hr : 1 ≤ r) (gt : GroundTruthSVD n₁ n₂ r)
        (A : Fin m → Matrix (Fin n₁) (Fin n₂) ℝ) {δ : ℝ},
        Matrix.IsMatrixRIP A (2 * r) δ → δ ≤ c →
        ∀ (X₀ : Matrix (Fin n₁) (Fin r) ℝ) (Y₀ : Matrix (Fin n₂) (Fin r) ℝ),
          orthAlignDist (stackFactors X₀ Y₀) (stackFactors gt.Xstar gt.Ystar) ≤
            c₀ * (gt.kappa hr) ^ (-(3 / 2 : ℝ)) * Real.sqrt (gt.sigmaMin hr) →
          ∀ t : ℕ,
            Matrix.invertibleAlignDist
                (sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀ c₁ t).1 gt.Xstar
                (sensingGDIter A (Matrix.matrixRIPOp A gt.Mstar) X₀ Y₀ c₁ t).2 gt.Ystar ≤
              (1 - c₁ / (50 * gt.kappa hr)) ^ t *
                Matrix.invertibleAlignDist X₀ gt.Xstar Y₀ gt.Ystar := by
  refine ⟨1 / 1000, by norm_num, 1 / 24000000, by norm_num, 1 / 120, by norm_num,
    fun {m n₁ n₂ r} hr gt A {δ} hRIP hδ_le X₀ Y₀ hinit t ↦ ?_⟩
  exact matrix_sensing_convergence_of hr gt A hRIP hδ_le (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) X₀ Y₀ hinit t

end MatrixSensingTheorem

end Papers.arxiv_2101_05113
