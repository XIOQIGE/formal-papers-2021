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

public import Papers.arxiv_2112_13728.GaussianCLT
public import PaperLib.Probability.StochasticWishart.DysonProcess

/-!
# Theorem 1.1: Double-Semicircle Contour-Integral CLT and Intended-Domain Non-Vacuity

This module derives the double-semicircle contour-integral formulation of Theorem 1.1 from the
general multivariate Gaussian CLT in `GaussianCLT`, proves the single-time `[DP18]` reduction
(Section 1.2 Remark), and instantiates the main theorems on stationary multi-time
Ornstein–Uhlenbeck Dyson arrays over `ℝ`, `ℂ`, and `ℍ` (`dysonOUArray`) with nontrivial overlapping
submatrices (`0 < θ_{i j} < 1`) to certify joint hypothesis satisfiability.

## Main declarations

- `Papers.arxiv_2112_13728.wishartContourCovMatrix`: `k × k` double-semicircle contour-integral
  covariance matrix with entries `wishartContourCovEntry`.
- `Papers.arxiv_2112_13728.wishartLimCovMatrix_const_eq_wishartContourCovMatrix`: matrix equality
  between `wishartLimCovMatrix` in the isotropic coordinate cross-covariance regime
  `ρ i j = fun _ ↦ c₁ i j` and `wishartContourCovMatrix` for all `0 ≤ θ i j`.
- `Papers.arxiv_2112_13728.tendstoInDistribution_wishartTraceVector_contour`,
  `Papers.arxiv_2112_13728.tendstoInDistribution_wishartTraceVector_contour_of_le_two`:
  Theorem 1.1 in double-semicircle contour-integral form.
- `Papers.arxiv_2112_13728.wishartContourCovEntry_singleTime_eq`,
  `Papers.arxiv_2112_13728.wishartContourCovEntry_singleTime_gaussian_eq`: Section 1.2 Remark
  single-time (`s_i = s_j`, `c₁ = 1`) reduction to `[DP18]` Lemma 2.2 and vanishing of `K_err` for
  Gaussian entries (`c₂ = 1 + 2 / β`).
- `Papers.arxiv_2112_13728.dysonOUArray_tendstoInDistribution_contour`,
  `Papers.arxiv_2112_13728.dysonOU_real_complex_quaternion_mainTheorem_nonvacuity`: explicit
  intended-domain instantiations of Theorem 1.1 on multi-time Ornstein–Uhlenbeck arrays over `ℝ`,
  `ℂ`, and `ℍ`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`):
  - Section 1.2, Theorem 1.1: `tendstoInDistribution_wishartTraceVector_contour`,
    `tendstoInDistribution_wishartTraceVector_contour_of_le_two`.
  - Section 1.2, Remark: `wishartContourCovEntry_singleTime_eq`,
    `wishartContourCovEntry_singleTime_gaussian_eq`, `c2_sub_one_sub_two_div_dim_nonpos`.

## Formalization Notes

- Theorem 1.1 (`Wishart.tex` lines 39 & 56–57): repaired exponent `(μ_j + ν_j + 2 Re ζ_j)^{p_j - 1}`
  on the second contour variable and repaired coordinate cross-covariance `c₁(s_i, s_j)^2` inside
  both `K_log` and `K_err`; see `README.md#formalization-notes` Items 1 and 2.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Quaternion RealInnerProductSpace Topology

/-! ### Double-Semicircle Contour-Integral Covariance Matrix and Theorem 1.1 -/

section ContourCLT

/-- Double-semicircle contour-integral covariance matrix `Σ^contour` on `Fin k` with `(i, j)` entry
`wishartContourCovEntry β (μ i) (ν i) (μ j) (ν j) (θ i j) (c₁ i j) (c₂ i j) (p i) (p j)`. -/
@[expose] noncomputable def wishartContourCovMatrix (β : ℝ) {k : ℕ}
    (μ ν : Fin k → ℝ) (θ c₁ c₂ : Fin k → Fin k → ℝ) (p : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    wishartContourCovEntry β (μ i) (ν i) (μ j) (ν j) (θ i j) (c₁ i j) (c₂ i j) (p i) (p j)

theorem wishartContourCovMatrix_def (β : ℝ) {k : ℕ}
    (μ ν : Fin k → ℝ) (θ c₁ c₂ : Fin k → Fin k → ℝ) (p : Fin k → ℕ) :
    wishartContourCovMatrix β μ ν θ c₁ c₂ p = Matrix.of fun i j ↦
      wishartContourCovEntry β (μ i) (ν i) (μ j) (ν j) (θ i j) (c₁ i j) (c₂ i j) (p i) (p j) := rfl

@[simp]
theorem wishartContourCovMatrix_apply (β : ℝ) {k : ℕ}
    (μ ν : Fin k → ℝ) (θ c₁ c₂ : Fin k → Fin k → ℝ) (p : Fin k → ℕ) (i j : Fin k) :
    wishartContourCovMatrix β μ ν θ c₁ c₂ p i j =
      wishartContourCovEntry β (μ i) (ν i) (μ j) (ν j) (θ i j) (c₁ i j) (c₂ i j) (p i) (p j) := rfl

/-- Automatic contour-domain inequality `c₁(i, j)^2 * θ_{i j} * √(μ_i ν_i) * √(μ_j ν_j) ≤ 1` from
Cauchy–Schwarz (`|c₁(i, j)| ≤ 1`) and submatrix pool inclusion (`m_{i j} ≤ min m_i m_j`,
`n_{i j} ≤ min n_i n_j`). -/
theorem crossCov_sq_mul_theta_sqrt_le_one {k : ℕ}
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₁ c₂ : Fin k → Fin k → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ (fun i j _ ↦ c₁ i j))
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
    (i j : Fin k) :
    c₁ i j ^ 2 * θ i j * Real.sqrt (μ i * ν i) * Real.sqrt (μ j * ν j) ≤ 1 := by
  have hc1_abs : |c₁ i j| ≤ 1 :=
    abs_crossCov_le_one hZ_mom hZ_cov i j ⟨0, dysonDim_pos 𝔽⟩
  have hc1_sq : c₁ i j ^ 2 ≤ 1 := by
    have hsq : |c₁ i j| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hc1_abs 2
    simpa [sq_abs] using hsq
  have hθ_nn : 0 ≤ θ i j := by
    refine ge_of_tendsto (hθ i j) (Eventually.of_forall fun L ↦ ?_)
    positivity
  have hθ_bd : θ i j * Real.sqrt (μ i * ν i) * Real.sqrt (μ j * ν j) ≤ 1 := by
    refine overlap_theta_mul_sqrt_le_one
      (m₁₂ := fun L ↦ (rowPool (rIdx i L) ∩ rowPool (rIdx j L)).card)
      (n₁₂ := fun L ↦ (colPool (cIdx i L) ∩ colPool (cIdx j L)).card)
      (fun L ↦ ⟨(Finset.card_le_card Finset.inter_subset_left).trans_eq (card_rowPool _),
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_rowPool _)⟩)
      (fun L ↦ ⟨(Finset.card_le_card Finset.inter_subset_left).trans_eq (card_colPool _),
        (Finset.card_le_card Finset.inter_subset_right).trans_eq (card_colPool _)⟩)
      (hm i) (hn i) (hm j) (hn j) (hμ i) (hν i) (hμ j) (hν j) (hθ i j)
  calc
    c₁ i j ^ 2 * θ i j * Real.sqrt (μ i * ν i) * Real.sqrt (μ j * ν j)
        = c₁ i j ^ 2 * (θ i j * Real.sqrt (μ i * ν i) * Real.sqrt (μ j * ν j)) := by ring
    _ ≤ 1 * 1 := mul_le_mul hc1_sq hθ_bd (by positivity) zero_le_one
    _ = 1 := one_mul 1

/-- Under isotropic coordinate cross-covariances `ρ i j = fun _ ↦ c₁ i j`, the Narayana-weight
limiting covariance matrix `wishartLimCovMatrix` coincides entrywise with the double-semicircle
contour-integral matrix `wishartContourCovMatrix` for all overlap limits `0 ≤ θ i j` derived from
submatrix pool intersections. -/
theorem wishartLimCovMatrix_const_eq_wishartContourCovMatrix {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₁ c₂ : Fin k → Fin k → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ (fun i j _ ↦ c₁ i j))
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
    wishartLimCovMatrix 𝔽 μ ν θ c₂ (fun i j _ ↦ c₁ i j) p =
      wishartContourCovMatrix (dysonDim 𝔽 : ℝ) μ ν θ c₁ c₂ p := by
  ext i j
  have hθ_nn : 0 ≤ θ i j := by
    refine ge_of_tendsto (hθ i j) (Eventually.of_forall fun L ↦ ?_)
    positivity
  rw [wishartLimCovMatrix_apply, wishartContourCovMatrix_apply]
  exact wishartLimCovEntry_const_eq_wishartContourCovEntry 𝔽 (hμ i) (hν i) (hμ j) (hν j)
    hθ_nn (hp i) (hp j)
    (crossCov_sq_mul_theta_sqrt_le_one hZ_mom hZ_cov hμ hν hm hn rIdx cIdx hθ i j)

/-- **Theorem 1.1 (Double-semicircle contour-integral CLT for overlapping stochastic Wishart
matrices)**: under isotropic coordinate cross-covariances `c₁(i, j)`, fourth-moment
cross-covariances `c₂(i, j)`, uniform `2p_i`-th and `(4 + ε)`-th entry moments, and positive aspect
ratios `μ_i, ν_i > 0`, the centered Wishart trace vector `(X_1^{(p_1)}, ..., X_k^{(p_k)})` converges
in distribution as `L → ∞` to the centered multivariate Gaussian
`multivariateGaussian 0 (wishartContourCovMatrix β μ ν θ c₁ c₂ p)` (for all overlap limits
`θ_{i j} ≥ 0`). -/
theorem tendstoInDistribution_wishartTraceVector_contour {k : ℕ} {p : Fin k → ℕ}
    (hp : ∀ i, 1 ≤ p i)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} {M₂ : Fin k → ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (h2p : ∀ i a b, Integrable (fun ω ↦ ‖Z i a b ω‖ ^ (2 * p i)) P ∧
      ∫ ω, ‖Z i a b ω‖ ^ (2 * p i) ∂P ≤ M₂ i)
    {c₁ c₂ : Fin k → Fin k → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ (fun i j _ ↦ c₁ i j))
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
      (multivariateGaussian 0 (wishartContourCovMatrix (dysonDim 𝔽 : ℝ) μ ν θ c₁ c₂ p)) := by
  rw [← wishartLimCovMatrix_const_eq_wishartContourCovMatrix hp hZ_mom hZ_cov hμ hν
    hm hn rIdx cIdx hθ]
  exact tendstoInDistribution_wishartTraceVector hp hZ_ind hZ_mom h2p hZ_cov
    hμ hν hm hn rIdx cIdx hθ

/-- **Theorem 1.1 for `p_i ∈ {1, 2}` under `(4 + ε)`-th moments alone**: double-semicircle
contour-integral Gaussian CLT requiring no moments beyond `4 + ε` (and valid for all
`θ_{i j} ≥ 0`). -/
theorem tendstoInDistribution_wishartTraceVector_contour_of_le_two {k : ℕ} {p : Fin k → ℕ}
    (hp1 : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ}
    (hZ_ind : IsJointDysonEntryArray Z P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₁ c₂ : Fin k → Fin k → ℝ}
    (hZ_cov : HasDysonCrossCovariances Z P c₂ (fun i j _ ↦ c₁ i j))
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
      (multivariateGaussian 0 (wishartContourCovMatrix (dysonDim 𝔽 : ℝ) μ ν θ c₁ c₂ p)) := by
  rw [← wishartLimCovMatrix_const_eq_wishartContourCovMatrix hp1 hZ_mom hZ_cov hμ hν
    hm hn rIdx cIdx hθ]
  exact tendstoInDistribution_wishartTraceVector_of_le_two hp1 hp2 hZ_ind hZ_mom hZ_cov
    hμ hν hm hn rIdx cIdx hθ

end ContourCLT

/-! ### Section 1.2 Remark: Single-Time `[DP18]` Reduction and Error-Term Sign -/

section SingleTimeRemark

/-- Section 1.2 Remark: when `s_i = s_j`, unit coordinate variance gives `c₁ = 1`, so
`wishartContourCovEntry` reduces to the single-time `[DP18]` Lemma 2.2 formula
`K_log(1) + K_err(c₂ - (1 + 2 / β))`. -/
theorem wishartContourCovEntry_singleTime_eq (β μ₁ ν₁ μ₂ ν₂ θ c₂ : ℝ) (p₁ p₂ : ℕ) :
    wishartContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ 1 c₂ p₁ p₂ =
      doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ 1 +
        doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ (c₂ - (1 + 2 / β)) := by
  rw [wishartContourCovEntry_def, one_pow, mul_one, sub_sub]

/-- Section 1.2 Remark: for standard real/complex/quaternionic Gaussian entries at equal times
(`c₁ = 1` and `c₂ = 1 + 2 / β`), the fourth-cumulant error kernel `K_err` vanishes identically,
leaving the pure Gaussian free-field logarithmic kernel `K_log(1)`. -/
theorem wishartContourCovEntry_singleTime_gaussian_eq (β μ₁ ν₁ μ₂ ν₂ θ : ℝ) (p₁ p₂ : ℕ) :
    wishartContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ 1 (1 + 2 / β) p₁ p₂ =
      doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ 1 := by
  rw [wishartContourCovEntry_singleTime_eq, sub_self, doubleSemicircleErrKernel_zero_kappa,
    add_zero]

/-- Section 1.2 Remark: under the `1 + 2 / β` fourth-moment normalization, Cauchy–Schwarz gives
`c₂(i, j) - 1 - 2 / β ≤ 0` when `c₁(i, j) = 1` (and more generally
`c₂(i, j) - 1 - 2 / β * c₁(i, j)^2 ≤ 2 / β * (1 - c₁(i, j)^2)`). -/
theorem c2_sub_one_sub_two_div_dim_nonpos {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DysonDivisionAlgebra 𝔽] {Z : ι → ℕ → ℕ → Ω → 𝔽}
    (h4 : ∀ i, HasDysonFourthMoments (Z i) P)
    {c₂ : ι → ι → ℝ} {ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ}
    (hCov : HasDysonCrossCovariances Z P c₂ ρ) (i j : ι) :
    c₂ i j - 1 - 2 / (dysonDim 𝔽 : ℝ) ≤ 0 := by
  have h := c2_le_one_add_two_div_dim h4 hCov i j
  linarith

end SingleTimeRemark

/-! ### Intended-Domain Instantiation on Multi-Time Ornstein–Uhlenbeck Arrays -/

section DysonOUNonvacuity

/-- Top-left rectangular index embedding `Fin m ↪ ℕ` (`a ↦ a.1`). -/
@[expose] def topLeftEmb (m : ℕ) : Fin m ↪ ℕ :=
  ⟨Fin.val, Fin.val_injective⟩

@[simp]
theorem topLeftEmb_apply (m : ℕ) (i : Fin m) : topLeftEmb m i = i.1 := rfl

@[simp]
theorem rowPool_topLeftEmb (m : ℕ) : rowPool (topLeftEmb m) = Finset.range m := by
  ext a
  simp only [mem_rowPool, topLeftEmb, Function.Embedding.coeFn_mk, Finset.mem_range]
  exact ⟨fun ⟨idx, h⟩ ↦ h ▸ idx.isLt, fun ha ↦ ⟨⟨a, ha⟩, rfl⟩⟩

@[simp]
theorem colPool_topLeftEmb (n : ℕ) : colPool (topLeftEmb n) = Finset.range n := by
  ext b
  simp only [mem_colPool, topLeftEmb, Function.Embedding.coeFn_mk, Finset.mem_range]
  exact ⟨fun ⟨idx, h⟩ ↦ h ▸ idx.isLt, fun hb ↦ ⟨⟨b, hb⟩, rfl⟩⟩

/-- Scaling limit for linear top-left submatrices `m_i(L) = a_i * L`, `n_i(L) = b_i * L` with
`a_i, b_i ≥ 1`: aspect ratios converge to `(a_i, b_i)` and overlap ratios converge to
`min a_i a_j * min b_i b_j / (a_i * b_i * a_j * b_j) > 0`. -/
theorem tendsto_topLeft_linear_overlap {k : ℕ} (a b : Fin k → ℕ)
    (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) :
    (∀ i, Tendsto (fun L : ℕ ↦ ((a i * L : ℕ) : ℝ) / L) atTop (𝓝 (a i : ℝ))) ∧
    (∀ i, Tendsto (fun L : ℕ ↦ ((b i * L : ℕ) : ℝ) / L) atTop (𝓝 (b i : ℝ))) ∧
    (∀ i j, 0 < ((min (a i) (a j) : ℝ) * (min (b i) (b j) : ℝ)) /
      ((a i : ℝ) * (b i : ℝ) * (a j : ℝ) * (b j : ℝ))) ∧
    (∀ i j, Tendsto (fun L : ℕ ↦
      ((rowPool (topLeftEmb (a i * L)) ∩ rowPool (topLeftEmb (a j * L))).card : ℝ) *
      ((colPool (topLeftEmb (b i * L)) ∩ colPool (topLeftEmb (b j * L))).card : ℝ) *
      (L : ℝ) ^ 2 /
      (((a i * L : ℕ) : ℝ) * ((b i * L : ℕ) : ℝ) *
        ((a j * L : ℕ) : ℝ) * ((b j * L : ℕ) : ℝ)))
      atTop
      (𝓝 (((min (a i) (a j) : ℝ) * (min (b i) (b j) : ℝ)) /
        ((a i : ℝ) * (b i : ℝ) * (a j : ℝ) * (b j : ℝ))))) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; exact (mul_div_cancel_right₀ (a i : ℝ) hL0).symm
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; exact (mul_div_cancel_right₀ (b i : ℝ) hL0).symm
  · have hai : (0 : ℝ) < a i := Nat.cast_pos.mpr (by have := ha i; omega)
    have hbi : (0 : ℝ) < b i := Nat.cast_pos.mpr (by have := hb i; omega)
    have haj : (0 : ℝ) < a j := Nat.cast_pos.mpr (by have := ha j; omega)
    have hbj : (0 : ℝ) < b j := Nat.cast_pos.mpr (by have := hb j; omega)
    have hmina : (0 : ℝ) < (min (a i) (a j) : ℕ) :=
      Nat.cast_pos.mpr (lt_min (ha i) (ha j))
    have hminb : (0 : ℝ) < (min (b i) (b j) : ℕ) :=
      Nat.cast_pos.mpr (lt_min (hb i) (hb j))
    simpa only [Nat.cast_min] using div_pos (mul_pos hmina hminb) (by positivity)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmin_mul (x y : ℕ) : min (x * L) (y * L) = min x y * L := by
      rcases le_total x y with hxy | hyx
      · rw [min_eq_left hxy, min_eq_left (Nat.mul_le_mul_right L hxy)]
      · rw [min_eq_right hyx, min_eq_right (Nat.mul_le_mul_right L hyx)]
    rw [rowPool_topLeftEmb, rowPool_topLeftEmb, colPool_topLeftEmb, colPool_topLeftEmb,
      Finset.range_inter_range, Finset.range_inter_range, Finset.card_range, Finset.card_range,
      hmin_mul, hmin_mul]
    push_cast
    field_simp [hL0]

/-- **Intended-domain CLT on multi-time Ornstein–Uhlenbeck Dyson arrays**: for any division algebra
`𝔽` (`ℝ`, `ℂ`, or `ℍ`), isotropic damping rate `γ ≥ 0`, monotone observation times `s : Fin k → ℝ`,
exponents `p_i ∈ {1, 2}`, and positive integer aspect multipliers `a_i, b_i ≥ 1` defining top-left
submatrices of size `(a_i L) × (b_i L)`, the centered Wishart trace vector of `dysonOUArray`
converges in distribution to the centered Gaussian with contour-integral covariance
`wishartContourCovMatrix`. -/
theorem dysonOUArray_tendstoInDistribution_contour
    (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {k : ℕ} {γ : ℝ} (hγ : 0 ≤ γ) {s : Fin k → ℝ} (hs : Monotone s)
    {p : Fin k → ℕ} (hp1 : ∀ i, 1 ≤ p i) (hp2 : ∀ i, p i ≤ 2)
    (a b : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) (hb : ∀ i, 1 ≤ b i) :
    let c₁ : Fin k → Fin k → ℝ := fun i j ↦ Real.exp (-γ * |s i - s j|)
    let c₂ : Fin k → Fin k → ℝ := fun i j ↦
      1 + (2 / (dysonDim 𝔽 : ℝ)) * Real.exp (-2 * γ * |s i - s j|)
    let θ : Fin k → Fin k → ℝ := fun i j ↦
      ((min (a i) (a j) : ℝ) * (min (b i) (b j) : ℝ)) /
        ((a i : ℝ) * (b i : ℝ) * (a j : ℝ) * (b j : ℝ))
    TendstoInDistribution
      (wishartTraceVector (dysonOUMeasure 𝔽 k)
        (dysonOUArray 𝔽 (fun _ ↦ γ) s)
        (fun i L ↦ topLeftEmb (a i * L))
        (fun i L ↦ topLeftEmb (b i * L)) p)
      atTop id
      (fun _ ↦ dysonOUMeasure 𝔽 k)
      (multivariateGaussian 0
        (wishartContourCovMatrix (dysonDim 𝔽 : ℝ)
          (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) θ c₁ c₂ p)) := by
  intro c₁ c₂ θ
  have hclt := dysonOUArray_satisfies_clt_hypotheses 𝔽 (θ := fun _ ↦ γ) (fun _ ↦ hγ) hs
  obtain ⟨hm, hn, _, hθ_lim⟩ := tendsto_topLeft_linear_overlap a b ha hb
  have hc2_eq :
      (fun i j ↦ 1 + (2 / (dysonDim 𝔽 : ℝ) ^ 2) *
        ∑ _u : Fin (dysonDim 𝔽), Real.exp (-γ * |s i - s j|) ^ 2) = c₂ := by
    ext i j
    have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
    have hexp_sq : Real.exp (-γ * |s i - s j|) ^ 2 = Real.exp (-2 * γ * |s i - s j|) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hexp_sq]
    dsimp [c₂]; field_simp [hdim_ne]
  have hcov : HasDysonCrossCovariances (dysonOUArray 𝔽 (fun _ ↦ γ) s)
      (dysonOUMeasure 𝔽 k) c₂ (fun i j _ ↦ c₁ i j) := by
    simpa only [hc2_eq] using hclt.2.2.2.2
  exact tendstoInDistribution_wishartTraceVector_contour_of_le_two
    hp1 hp2 hclt.2.1 hclt.2.2.1 hcov
    (fun i ↦ Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (ha i)))
    (fun i ↦ Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (hb i)))
    hm hn
    (fun i L ↦ topLeftEmb (a i * L))
    (fun i L ↦ topLeftEmb (b i * L))
    hθ_lim

/-- **Joint intended-domain non-vacuity across `ℝ` (`β = 1`), `ℂ` (`β = 2`), and `ℍ` (`β = 4`)**:
explicit two-time (`s = ![0, 1]`), distinct-degree (`p = ![1, 2]`), strictly partially overlapping
(`(a, b) = (![5, 3], ![2, 1])`, `θ_{0 1} = 1 / 10 ∈ (0, 1)`) stationary Ornstein–Uhlenbeck
instantiation simultaneously satisfying all hypotheses and conclusions of Theorem 1.1 across all
three Dyson symmetry classes. -/
theorem dysonOU_real_complex_quaternion_mainTheorem_nonvacuity :
    let s : Fin 2 → ℝ := ![0, 1]
    let p : Fin 2 → ℕ := ![1, 2]
    let a : Fin 2 → ℕ := ![5, 3]
    let b : Fin 2 → ℕ := ![2, 1]
    let c₁ : Fin 2 → Fin 2 → ℝ := fun i j ↦ Real.exp (-1 * |s i - s j|)
    let θ : Fin 2 → Fin 2 → ℝ := fun i j ↦
      ((min (a i) (a j) : ℝ) * (min (b i) (b j) : ℝ)) /
        ((a i : ℝ) * (b i : ℝ) * (a j : ℝ) * (b j : ℝ))
    θ 0 1 = 1 / 10 ∧
    TendstoInDistribution
      (wishartTraceVector (dysonOUMeasure ℝ 2) (dysonOUArray ℝ (fun _ ↦ 1) s)
        (fun i L ↦ topLeftEmb (a i * L)) (fun i L ↦ topLeftEmb (b i * L)) p)
      atTop id (fun _ ↦ dysonOUMeasure ℝ 2)
      (multivariateGaussian 0 (wishartContourCovMatrix (dysonDim ℝ : ℝ)
        (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) θ c₁
        (fun i j ↦ 1 + (2 / (dysonDim ℝ : ℝ)) * Real.exp (-2 * 1 * |s i - s j|)) p)) ∧
    TendstoInDistribution
      (wishartTraceVector (dysonOUMeasure ℂ 2) (dysonOUArray ℂ (fun _ ↦ 1) s)
        (fun i L ↦ topLeftEmb (a i * L)) (fun i L ↦ topLeftEmb (b i * L)) p)
      atTop id (fun _ ↦ dysonOUMeasure ℂ 2)
      (multivariateGaussian 0 (wishartContourCovMatrix (dysonDim ℂ : ℝ)
        (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) θ c₁
        (fun i j ↦ 1 + (2 / (dysonDim ℂ : ℝ)) * Real.exp (-2 * 1 * |s i - s j|)) p)) ∧
    TendstoInDistribution
      (wishartTraceVector (dysonOUMeasure ℍ 2) (dysonOUArray ℍ (fun _ ↦ 1) s)
        (fun i L ↦ topLeftEmb (a i * L)) (fun i L ↦ topLeftEmb (b i * L)) p)
      atTop id (fun _ ↦ dysonOUMeasure ℍ 2)
      (multivariateGaussian 0 (wishartContourCovMatrix (dysonDim ℍ : ℝ)
        (fun i ↦ (a i : ℝ)) (fun i ↦ (b i : ℝ)) θ c₁
        (fun i j ↦ 1 + (2 / (dysonDim ℍ : ℝ)) * Real.exp (-2 * 1 * |s i - s j|)) p)) := by
  intro s p a b c₁ θ
  have hs : Monotone s := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [s] at hij ⊢
  have hp1 : ∀ i, 1 ≤ p i := by intro i; fin_cases i <;> decide
  have hp2 : ∀ i, p i ≤ 2 := by intro i; fin_cases i <;> decide
  have ha : ∀ i, 1 ≤ a i := by intro i; fin_cases i <;> decide
  have hb : ∀ i, 1 ≤ b i := by intro i; fin_cases i <;> decide
  refine ⟨by norm_num [θ, a, b],
    dysonOUArray_tendstoInDistribution_contour ℝ zero_le_one hs hp1 hp2 a b ha hb,
    dysonOUArray_tendstoInDistribution_contour ℂ zero_le_one hs hp1 hp2 a b ha hb,
    dysonOUArray_tendstoInDistribution_contour ℍ zero_le_one hs hp1 hp2 a b ha hb⟩

end DysonOUNonvacuity

end Papers.arxiv_2112_13728
