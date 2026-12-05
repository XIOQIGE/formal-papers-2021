module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Kuan, Zhengye Zhou,
   "Three-dimensional Gaussian fluctuations of spectra of overlapping stochastic Wishart
   matrices", arXiv:2112.13728 (v1), https://arxiv.org/abs/2112.13728. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2112_13728.WickMoments

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.MethodOfMoments
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Wick Moment Convergence and Multivariate Gaussian CLT

This module proves symmetry and positive semidefiniteness of `wishartLimCovMatrix`, combines the
pair-cluster and merged-cluster limits from `WickMoments` and `ClusterVanishing` to establish Wick
moment convergence for arbitrary linear projections `⟪\widetilde{X}_L, t⟫`, deduces convergence in
distribution of `\widetilde{X}_L` to `multivariateGaussian 0 Smat` via the univariate Gaussian
method of moments and the Cramér--Wold device, and transfers the CLT to the untruncated centered
Wishart trace vector `X_L` via Slutsky's theorem.

## Main declarations

- `Papers.arxiv_2112_13728.wishartLimCovMatrix_isSymm`: symmetry of `wishartLimCovMatrix`.
- `Papers.arxiv_2112_13728.wishartLimCovMatrix_posSemidef`: positive semidefiniteness of
  `wishartLimCovMatrix`.
- `Papers.arxiv_2112_13728.tendsto_moments_inner_recenteredWishartTraceVector`: Wick moment
  convergence of `⟪\widetilde{X}_L, t⟫` to the moments of `gaussianReal 0 (t ⬝ᵥ Smat *ᵥ t)`.
- `Papers.arxiv_2112_13728.tendstoInDistribution_recenteredWishartTraceVector`: multivariate
  Gaussian CLT for the recentered truncated Wishart trace vector `\widetilde{X}_L`.
- `Papers.arxiv_2112_13728.tendstoInDistribution_wishartTraceVector`: multivariate Gaussian CLT
  for the untruncated centered Wishart trace vector `X_L` (with `2p_i`-th entry moments).
- `Papers.arxiv_2112_13728.tendstoInDistribution_wishartTraceVector_of_le_two`: multivariate
  Gaussian CLT for `X_L` with `p_i ∈ {1, 2}` under `4 + ε` entry moments alone.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 2 (Wick moment
  identification and multivariate Gaussian CLT).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology Nat

/-! ### Symmetry and Positive Semidefiniteness of `wishartLimCovMatrix` -/

section CovMatrixProperties

/-- Symmetry of the limiting covariance matrix `wishartLimCovMatrix` when `θ`, `c₂`, and `ρ` are
symmetric (which holds automatically from the limiting overlap and entry cross-covariances). -/
theorem wishartLimCovMatrix_isSymm (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    {μ ν : Fin k → ℝ} {θ c₂ : Fin k → Fin k → ℝ}
    {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ} {p : Fin k → ℕ}
    (hθ_symm : ∀ i j, θ i j = θ j i)
    (hc₂_symm : ∀ i j, c₂ i j = c₂ j i)
    (hρ_symm : ∀ i j u, ρ i j u = ρ j i u) :
    (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, wishartLimCovMatrix_apply, wishartLimCovEntry_def,
    hθ_symm j i, hc₂_symm j i, min_comm (p j) (p i)]
  have hρ_eq : ρ j i = ρ i j := funext fun u ↦ hρ_symm j i u
  rw [hρ_eq]
  congr 1
  · ring
  · rw [show (2 * (p j : ℝ) * p i / (dysonDim 𝔽 : ℝ)) =
        (2 * (p i : ℝ) * p j / (dysonDim 𝔽 : ℝ)) by ring]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring

/-- **Symmetry and positive semidefiniteness of the limiting covariance matrix** deduced directly
from the pairwise covariance limit `𝔼[\widetilde{X}_L(i) \widetilde{X}_L(j)] → Σ_{i j}`:
for any `t : Fin k → ℝ`, `0 ≤ 𝔼[(∑ i, t i \widetilde{X}_L(i))^2] → t ⬝ᵥ Σ *ᵥ t`. -/
theorem wishartLimCovMatrix_posSemidef {k : ℕ} {p : Fin k → ℕ} (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ)
    {μ ν : Fin k → ℝ} {θ : Fin k → Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (hθ : ∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) *
      ((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) * (L : ℝ) ^ 2 /
      ((m i L : ℝ) * (n i L : ℝ) * (m j L : ℝ) * (n j L : ℝ))) atTop (𝓝 (θ i j))) :
    (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p).PosSemidef := by
  have hcov (i j : Fin k) :=
    tendsto_integral_mul_recenteredWishartTraceStat hZ_ind hZ_mom hZ_cov hμ hν hm hn rIdx cIdx hθ
      i j (hp i) (hp j)
  have hsymm : (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p).IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply]
    have h1 := hcov j i
    have h2 : Tendsto (fun L : ℕ ↦
        ∫ ω, recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j *
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i ∂P)
        atTop (𝓝 (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p i j)) := by
      refine (hcov i j).congr fun L ↦ ?_
      congr 1; ext ω; ring
    exact tendsto_nhds_unique h1 h2
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hsymm, fun x ↦ ?_⟩
  have hlim : Tendsto (fun L : ℕ ↦
      ∑ i : Fin k, ∑ j : Fin k,
        x i * x j * ∫ ω,
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i *
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j ∂P)
      atTop (𝓝 (∑ i : Fin k, ∑ j : Fin k, x i * x j * wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p i j)) :=
    tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_finsetSum Finset.univ fun j _ ↦
      (hcov i j).const_mul (x i * x j)
  have hquad_eq :
      (star x ⬝ᵥ (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p *ᵥ x)) =
      ∑ i : Fin k, ∑ j : Fin k, x i * x j * wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p i j := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad_eq]
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_ge_atTop 1] with L hL
  have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hint_prod (i j : Fin k) :
      Integrable (fun ω ↦
        x i * x j * (recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i *
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j)) P := by
    have hAi_bd := (hZ_mom i).norm_recenteredTruncArray_le hL1 (truncTau_pos (hZ_mom i).1).le
    have hAj_bd := (hZ_mom j).norm_recenteredTruncArray_le hL1 (truncTau_pos (hZ_mom j).1).le
    have hAi_meas := fun a b ↦ measurable_recenteredTruncArray (hZ_mom i).2.2.1 P (L : ℝ)
      (truncTau ε) a b
    have hAj_meas := fun a b ↦ measurable_recenteredTruncArray (hZ_mom j).2.2.1 P (L : ℝ)
      (truncTau ε) a b
    have hmi := measurable_recenteredWishartTraceVector P (fun l ↦ (hZ_mom l).2.2.1)
      (truncTau ε) rIdx cIdx p L
    refine Integrable.of_bound
      ((measurable_const.mul (((EuclideanSpace.proj i).continuous.measurable.comp hmi).mul
        ((EuclideanSpace.proj j).continuous.measurable.comp hmi))).aestronglyMeasurable)
      (|x i * x j| *
        (((L : ℝ)⁻¹ ^ (p i) * ((walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i)).card : ℝ) *
          (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p i))) *
        ((L : ℝ)⁻¹ ^ (p j) * ((walksOn (rowPool (rIdx j L)) (colPool (cIdx j L)) (p j)).card : ℝ) *
          (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p j)))))
      (Eventually.of_forall fun ω ↦ by
        have hbd_i : |recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i| ≤
            (L : ℝ)⁻¹ ^ (p i) *
              ((walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i)).card : ℝ) *
              (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p i)) := by
          rw [recenteredWishartTraceVector_apply,
            centeredWishartTraceStat_submatrixArray_eq_walksOn_sum hAi_meas hAi_bd
              (rIdx i L) (cIdx i L) (L : ℝ) (by have := hp i; omega) ω,
            abs_mul, abs_of_nonneg (by positivity)]
          calc
            (L : ℝ)⁻¹ ^ p i * |∑ w ∈ walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i),
                centeredWalkMonomial P (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w ω|
                ≤ (L : ℝ)⁻¹ ^ p i * ∑ w ∈ walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i),
                  |centeredWalkMonomial P
                    (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε)) w ω| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (L : ℝ)⁻¹ ^ p i * ∑ _w ∈ walksOn (rowPool (rIdx i L)) (colPool (cIdx i L)) (p i),
                  (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p i)) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun w _ ↦ abs_centeredWalkMonomial_le hAi_meas hAi_bd w ω)
                    (by positivity)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        have hbd_j : |recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j| ≤
            (L : ℝ)⁻¹ ^ (p j) *
              ((walksOn (rowPool (rIdx j L)) (colPool (cIdx j L)) (p j)).card : ℝ) *
              (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p j)) := by
          rw [recenteredWishartTraceVector_apply,
            centeredWishartTraceStat_submatrixArray_eq_walksOn_sum hAj_meas hAj_bd
              (rIdx j L) (cIdx j L) (L : ℝ) (by have := hp j; omega) ω,
            abs_mul, abs_of_nonneg (by positivity)]
          calc
            (L : ℝ)⁻¹ ^ p j * |∑ w ∈ walksOn (rowPool (rIdx j L)) (colPool (cIdx j L)) (p j),
                centeredWalkMonomial P (recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε)) w ω|
                ≤ (L : ℝ)⁻¹ ^ p j * ∑ w ∈ walksOn (rowPool (rIdx j L)) (colPool (cIdx j L)) (p j),
                  |centeredWalkMonomial P
                    (recenteredTruncArray (Z j) P (L : ℝ) (truncTau ε)) w ω| :=
                  mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
            _ ≤ (L : ℝ)⁻¹ ^ p j * ∑ _w ∈ walksOn (rowPool (rIdx j L)) (colPool (cIdx j L)) (p j),
                  (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p j)) :=
                  mul_le_mul_of_nonneg_left
                    (Finset.sum_le_sum fun w _ ↦ abs_centeredWalkMonomial_le hAj_meas hAj_bd w ω)
                    (by positivity)
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        rw [Real.norm_eq_abs, abs_mul,
          abs_mul (recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul hbd_i hbd_j (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have hsq_eq :
      (∑ i : Fin k, ∑ j : Fin k,
        x i * x j * ∫ ω,
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i *
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j ∂P) =
      ∫ ω, (∑ i : Fin k, x i * recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i) ^ 2
        ∂P := by
    simp_rw [← integral_const_mul]
    have hinner (i : Fin k) :
        (∑ j : Fin k, ∫ ω, x i * x j *
          (recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i *
            recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j) ∂P) =
        ∫ ω, ∑ j : Fin k, x i * x j *
          (recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i *
            recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω j) ∂P :=
      (integral_finsetSum Finset.univ fun j _ ↦ hint_prod i j).symm
    simp_rw [hinner]
    rw [← integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ hint_prod i j]
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq_eq]
  exact integral_nonneg fun _ ↦ sq_nonneg _

end CovMatrixProperties


section MultivariateGaussianCLT

/-- **Wick (Isserlis) moment convergence of linear projections** `⟪\widetilde{X}_L, t⟫`: for every
`t : EuclideanSpace ℝ (Fin k)` and `N : ℕ`, the `N`-th moment `𝔼[⟪\widetilde{X}_L, t⟫ ^ N]`
converges to the `N`-th moment of `gaussianReal 0 (t ⬝ᵥ Smat *ᵥ t).toNNReal`. -/
theorem tendsto_moments_inner_recenteredWishartTraceVector {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ)
    {μ ν : Fin k → ℝ} {θ : Fin k → Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (hθ : ∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) *
      ((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) * (L : ℝ) ^ 2 /
      ((m i L : ℝ) * (n i L : ℝ) * (m j L : ℝ) * (n j L : ℝ))) atTop (𝓝 (θ i j)))
    (t : EuclideanSpace ℝ (Fin k)) (N : ℕ) :
    let Smat := wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p
    let v : ℝ≥0 := (t.ofLp ⬝ᵥ Smat *ᵥ t.ofLp).toNNReal
    Tendsto (fun L : ℕ ↦
      ∫ ω, ⟪recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω, t⟫ ^ N ∂P)
      atTop (𝓝 (∫ x : ℝ, x ^ N ∂gaussianReal 0 v)) := by
  classical
  intro Smat v
  have hPSD : Smat.PosSemidef :=
    wishartLimCovMatrix_posSemidef hp hZ_ind hZ_mom hZ_cov hμ hν hm hn rIdx cIdx hθ
  have hquad_nn : 0 ≤ t.ofLp ⬝ᵥ Smat *ᵥ t.ofLp := by
    simpa [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPSD).2 t.ofLp
  have hv_coe : (v : ℝ) = t.ofLp ⬝ᵥ Smat *ᵥ t.ofLp := Real.coe_toNNReal _ hquad_nn
  -- Expand `𝔼[⟪\widetilde{X}_L, t⟫ ^ N] = ∑ idx, (∏ s, t (idx s)) * 𝔼[∏ s, \widetilde{X}_L(idx s)]`
  have hmom_expand : ∀ᶠ L : ℕ in atTop,
      (∫ ω, ⟪recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω, t⟫ ^ N ∂P) =
      ∑ idx : Fin N → Fin k, (∏ s : Fin N, t (idx s)) *
        ∫ ω, (∏ s : Fin N,
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω (idx s)) ∂P := by
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hpt (ω : Ω) :
        ⟪recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω, t⟫ ^ N =
        ∑ idx : Fin N → Fin k, (∏ s : Fin N, t (idx s)) *
          ∏ s : Fin N, recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω (idx s) := by
      have hlin : ⟪recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω, t⟫ =
          ∑ i : Fin k, t i * recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω i := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial]
      rw [hlin, Finset.sum_pow']
      refine Finset.sum_congr rfl fun idx _ ↦ Finset.prod_mul_distrib
    have hint_idx (idx : Fin N → Fin k) :
        Integrable (fun ω ↦ (∏ s : Fin N, t (idx s)) *
          ∏ s : Fin N,
            recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω (idx s)) P := by
      have hmeas_vec := measurable_recenteredWishartTraceVector P (fun i ↦ (hZ_mom i).2.2.1)
        (truncTau ε) rIdx cIdx p L
      refine Integrable.of_bound
        (measurable_const.mul (Finset.measurable_prod Finset.univ fun s _ ↦
          (EuclideanSpace.proj (idx s)).continuous.measurable.comp hmeas_vec)).aestronglyMeasurable
        (|∏ s : Fin N, t (idx s)| * ∏ s : Fin N,
          ((L : ℝ)⁻¹ ^ (p (idx s)) *
            ((walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (p (idx s))).card : ℝ) *
            (2 * (2 * (L : ℝ) ^ (truncTau ε)) ^ (2 * p (idx s)))))
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul,
            Finset.abs_prod Finset.univ fun s ↦
              recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω (idx s)]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun s _ ↦
              abs_recenteredWishartTraceVector_apply_le hZ_mom rIdx cIdx (idx s) (hp _) hL ω)
            (abs_nonneg _))
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ fun idx _ ↦ hint_idx idx]
    refine Finset.sum_congr rfl fun idx _ ↦ integral_const_mul _ _
  -- For each `idx : Fin N → Fin k`, find the limit of `𝔼[∏ s, \widetilde{X}_L(idx s)]`
  have hidx_lim (idx : Fin N → Fin k) :
      Tendsto (fun L : ℕ ↦
        ∫ ω, (∏ s : Fin N,
          recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L ω (idx s)) ∂P)
        atTop
        (𝓝 (∑ D : TauCeti.PerfectMatching (Fin N),
          ∏ C : matchingPairs D,
            Smat (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C))))) := by
    have hpairs :
        Tendsto (fun L : ℕ ↦
          (L : ℝ)⁻¹ ^ (∑ s : Fin N, p (idx s)) *
            ∑ D : TauCeti.PerfectMatching (Fin N),
              ∑ w ∈ (Fintype.piFinset fun s : Fin N ↦
                  walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (p (idx s))).filter
                (fun w ↦ componentSet w = matchingPairs D),
                ∫ ω, (∏ s : Fin N, centeredWalkMonomial P
                  (recenteredTruncArray (Z (idx s)) P (L : ℝ) (truncTau ε)) (w s) ω) ∂P)
          atTop
          (𝓝 (∑ D : TauCeti.PerfectMatching (Fin N),
            ∏ C : matchingPairs D,
              Smat (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C))))) := by
      have hsum := tendsto_finsetSum (Finset.univ : Finset (TauCeti.PerfectMatching (Fin N)))
        fun D _ ↦ tendsto_matchingPairs_sum hp hZ_ind hZ_mom hZ_cov hμ hν hm hn rIdx cIdx hθ idx D
      refine hsum.congr fun L ↦ by rw [Finset.mul_sum]
    have hmerged :
        Tendsto (fun L : ℕ ↦
          (L : ℝ)⁻¹ ^ (∑ s : Fin N, p (idx s)) *
            ∑ w ∈ (Fintype.piFinset fun s : Fin N ↦
                walksOn (rowPool (rIdx (idx s) L)) (colPool (cIdx (idx s) L)) (p (idx s))).filter
              (fun w ↦ (∀ C ∈ componentSet w, 2 ≤ C.card) ∧
                ∃ C ∈ componentSet w, 3 ≤ C.card),
              ∫ ω, (∏ s : Fin N, centeredWalkMonomial P
                (recenteredTruncArray (Z (idx s)) P (L : ℝ) (truncTau ε)) (w s) ω) ∂P)
          atTop (𝓝 0) := by
      have habs := tendsto_mergedCluster_sum_zero hZ_ind hZ_mom hm hn rIdx cIdx idx
        (q := fun s ↦ p (idx s)) (fun s ↦ by have := hp (idx s); omega)
      refine squeeze_zero_norm' ?_ habs
      refine Eventually.of_forall fun L ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    have hcomb := hpairs.add hmerged
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    exact (integral_prod_recentered_eq_pairs_add_merged hp hZ_ind hZ_mom rIdx cIdx idx hL).symm
  have hsum_lim := tendsto_finsetSum (Finset.univ : Finset (Fin N → Fin k)) fun idx _ ↦
    (hidx_lim idx).const_mul (∏ s : Fin N, t (idx s))
  -- Identify the Wick sum with the Gaussian moment `∫ x, x ^ N ∂gaussianReal 0 v`
  have hgauss_eq :
      (∑ idx : Fin N → Fin k, (∏ s : Fin N, t (idx s)) *
        ∑ D : TauCeti.PerfectMatching (Fin N),
          ∏ C : matchingPairs D,
            Smat (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C)))) =
      ∫ x : ℝ, x ^ N ∂gaussianReal 0 v := by
    rcases Nat.even_or_odd N with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have h2m : m + m = 2 * m := by omega
      rw [h2m]
      have hgm : ∫ x : ℝ, x ^ (2 * m) ∂gaussianReal 0 v =
          (v : ℝ) ^ m * ((2 * m - 1 : ℕ)‼ : ℝ) := by
        simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 v m
      rw [hgm, hv_coe]
      have hquad_sum : t.ofLp ⬝ᵥ Smat *ᵥ t.ofLp =
          ∑ i : Fin k, ∑ j : Fin k, t.ofLp i * t.ofLp j * Smat i j := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hquad_sum]
      calc
        (∑ idx : Fin (2 * m) → Fin k, (∏ s : Fin (2 * m), t (idx s)) *
            ∑ D : TauCeti.PerfectMatching (Fin (2 * m)),
              ∏ C : matchingPairs D,
                Smat (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C))))
            = ∑ D : TauCeti.PerfectMatching (Fin (2 * m)),
                ∑ idx : Fin (2 * m) → Fin k, (∏ s : Fin (2 * m), t (idx s)) *
                  ∏ C : matchingPairs D,
                    Smat (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C))) := by
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
        _ = ∑ _D : TauCeti.PerfectMatching (Fin (2 * m)),
              (∑ i : Fin k, ∑ j : Fin k, t.ofLp i * t.ofLp j * Smat i j) ^ m := by
              refine Finset.sum_congr rfl fun D _ ↦
                sum_idx_prod_matchingPairs_eq t.ofLp (fun i j ↦ Smat i j) D
        _ = (Fintype.card (TauCeti.PerfectMatching (Fin (2 * m))) : ℝ) *
              (∑ i : Fin k, ∑ j : Fin k, t.ofLp i * t.ofLp j * Smat i j) ^ m := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (∑ i : Fin k, ∑ j : Fin k, t.ofLp i * t.ofLp j * Smat i j) ^ m *
              ((2 * m - 1 : ℕ)‼ : ℝ) := by
              rw [TauCeti.card_perfectMatching (Fin (2 * m)) (Fintype.card_fin (2 * m)), mul_comm]
    · have hemp : IsEmpty (TauCeti.PerfectMatching (Fin (2 * m + 1))) :=
        TauCeti.isEmpty_perfectMatching_of_not_even (by simp)
      have hgm : ∫ x : ℝ, x ^ (2 * m + 1) ∂gaussianReal 0 v = 0 := by
        have hcm := TauCeti.Probability.centralMoment_id_two_mul_add_one_gaussianReal 0 v m
        simpa [centralMoment] using hcm
      rw [hgm]
      refine Finset.sum_eq_zero fun idx _ ↦ ?_
      have hz : (∑ D : TauCeti.PerfectMatching (Fin (2 * m + 1)),
          ∏ C : matchingPairs D,
            Smat (idx (matchingPairMin C)) (idx (D.val (matchingPairMin C)))) = 0 :=
        Fintype.sum_empty _
      rw [hz, mul_zero]
  rw [hgauss_eq] at hsum_lim
  exact hsum_lim.congr' (hmom_expand.mono fun _ h ↦ h.symm)

/-- **Multivariate Gaussian CLT for recentered truncated Wishart trace vectors**: under `4 + ε`
entry moments, cross-covariance structure `(c₂, ρ)`, positive aspect ratios `(μ, ν)`, and
overlap-ratio convergence `θ`, the recentered truncated trace vector `\widetilde{X}_L` converges
in distribution to `multivariateGaussian 0 (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p)`. -/
theorem tendstoInDistribution_recenteredWishartTraceVector {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ)
    {μ ν : Fin k → ℝ} {θ : Fin k → Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (hθ : ∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) *
      ((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) * (L : ℝ) ^ 2 /
      ((m i L : ℝ) * (n i L : ℝ) * (m j L : ℝ) * (n j L : ℝ))) atTop (𝓝 (θ i j))) :
    TendstoInDistribution
      (recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p) atTop id
      (fun _ ↦ P)
      (multivariateGaussian 0 (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p)) := by
  let Smat := wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p
  let μG := multivariateGaussian 0 Smat
  have hPSD : Smat.PosSemidef :=
    wishartLimCovMatrix_posSemidef hp hZ_ind hZ_mom hZ_cov hμ hν hm hn rIdx cIdx hθ
  have hX_meas (L : ℕ) :
      AEMeasurable (recenteredWishartTraceVector P Z (truncTau ε) rIdx cIdx p L) P :=
    (measurable_recenteredWishartTraceVector P (fun i ↦ (hZ_mom i).2.2.1)
      (truncTau ε) rIdx cIdx p L).aemeasurable
  refine (tendstoInDistribution_iff_tendstoInDistribution_inner aemeasurable_id hX_meas).mpr
    fun t ↦ ?_
  let v : ℝ≥0 := (t.ofLp ⬝ᵥ Smat *ᵥ t.ofLp).toNNReal
  -- Identify the law of `fun x ↦ ⟪x, t⟫` under `multivariateGaussian 0 Smat` as `gaussianReal 0 v`
  have hLaw_t : HasLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪x, t⟫) (gaussianReal 0 v) μG := by
    let Lt : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ := innerSL ℝ t
    have hLt_eq : (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪x, t⟫) = fun x ↦ Lt x := by
      ext x; simp [Lt, real_inner_comm]
    have hGL : HasGaussianLaw (fun x : EuclideanSpace ℝ (Fin k) ↦ ⟪x, t⟫) μG := by
      rw [hLt_eq]
      exact (IsGaussian.hasGaussianLaw_id (μ := μG)).map_fun Lt
    have hmean : ∫ x, ⟪x, t⟫ ∂μG = 0 := by
      rw [hLt_eq, Lt.integral_comp_id_comm IsGaussian.integrable_id,
        integral_id_multivariateGaussian, map_zero]
    have hvar : Var[fun x ↦ ⟪x, t⟫; μG] = t.ofLp ⬝ᵥ Smat *ᵥ t.ofLp := by
      rw [hLt_eq, ← covariance_self (by fun_prop)]
      have hcov_eq := covarianceBilin_apply_eq_cov (μ := μG) IsGaussian.memLp_two_id t t
      have hcov_mg := covarianceBilin_multivariateGaussian (μ := 0) hPSD t t
      simpa [Lt, innerSL_apply_apply] using hcov_eq.symm.trans hcov_mg
    refine ⟨by fun_prop, ?_⟩
    rw [hGL.map_eq_gaussianReal, hmean, hvar]
  exact tendstoInDistribution_gaussianReal_of_moments 0 v
    (fun L ↦ (continuous_id.inner continuous_const).measurable.comp_aemeasurable (hX_meas L))
    hLaw_t
    (fun N ↦ (eventually_ge_atTop 1).mono fun L hL ↦
      integrable_inner_recenteredWishartTraceVector_pow hp hZ_mom rIdx cIdx t N hL)
    (fun N ↦ tendsto_moments_inner_recenteredWishartTraceVector hp hZ_ind hZ_mom hZ_cov
      hμ hν hm hn rIdx cIdx hθ t N)

/-- **Multivariate Gaussian CLT for untruncated centered Wishart trace vectors** (`p_i ≥ 1` with
uniform `2 p_i`-th entry moments for each coordinate `i`). -/
theorem tendstoInDistribution_wishartTraceVector {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} {M₂ : Fin k → ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (h2p : ∀ i a b, Integrable (fun ω ↦ ‖Z i a b ω‖ ^ (2 * p i)) P ∧
      ∫ ω, ‖Z i a b ω‖ ^ (2 * p i) ∂P ≤ M₂ i)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ)
    {μ ν : Fin k → ℝ} {θ : Fin k → Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (hθ : ∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) *
      ((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) * (L : ℝ) ^ 2 /
      ((m i L : ℝ) * (n i L : ℝ) * (m j L : ℝ) * (n j L : ℝ))) atTop (𝓝 (θ i j))) :
    TendstoInDistribution
      (wishartTraceVector P Z rIdx cIdx p) atTop id
      (fun _ ↦ P)
      (multivariateGaussian 0 (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p)) := by
  have hRec := tendstoInDistribution_recenteredWishartTraceVector hp hZ_ind hZ_mom hZ_cov
    hμ hν hm hn rIdx cIdx hθ
  have hDiff := tendstoInMeasure_wishartTraceVector_sub_recentered
    (fun i ↦ hZ_ind.isIndependentDysonArray i) hZ_mom h2p hm hn rIdx cIdx
  exact tendstoInDistribution_of_tendstoInMeasure_sub
    (wishartTraceVector P Z rIdx cIdx p) id hRec hDiff
    (fun L ↦ (measurable_wishartTraceVector P (fun i ↦ (hZ_mom i).2.2.1)
      rIdx cIdx p L).aemeasurable)

/-- **Multivariate Gaussian CLT for `p_i ∈ {1, 2}` under `4 + ε` entry moments alone**: no extra
`2p_i`-th moment hypothesis is needed when `p i ≤ 2` for every coordinate `i`. -/
theorem tendstoInDistribution_wishartTraceVector_of_le_two {k : ℕ} {p : Fin k → ℕ}
    (hp1 : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : Fin k → Fin k → ℝ} {ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ ρ)
    {μ ν : Fin k → ℝ} {θ : Fin k → Fin k → ℝ}
    (hμ : ∀ i, 0 < μ i) (hν : ∀ i, 0 < ν i)
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (rIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (cIdx : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (hθ : ∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card : ℝ) *
      ((colPool (cIdx i L) ∩ colPool (cIdx j L)).card : ℝ) * (L : ℝ) ^ 2 /
      ((m i L : ℝ) * (n i L : ℝ) * (m j L : ℝ) * (n j L : ℝ))) atTop (𝓝 (θ i j))) :
    TendstoInDistribution
      (wishartTraceVector P Z rIdx cIdx p) atTop id
      (fun _ ↦ P)
      (multivariateGaussian 0 (wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p)) :=
  tendstoInDistribution_wishartTraceVector hp1 hZ_ind hZ_mom
    (M₂ := fun _ ↦ 1 + M)
    (fun i a b ↦ ⟨(hZ_mom i).integrable_norm_pow_of_le_four a b (by have := hp2 i; omega),
      (hZ_mom i).integral_norm_pow_le_of_le_four a b (by have := hp2 i; omega)⟩)
    hZ_cov hμ hν hm hn rIdx cIdx hθ

end MultivariateGaussianCLT

end Papers.arxiv_2112_13728
