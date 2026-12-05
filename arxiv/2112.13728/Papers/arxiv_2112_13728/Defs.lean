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

public import PaperLib.Probability.StochasticWishart.ContourKernel
public import PaperLib.Probability.StochasticWishart.Truncation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Setup and Asymptotic Covariance for Overlapping Stochastic Wishart Matrices

This module defines the paper-level vector statistics, submatrix index pools, asymptotic overlap
scaling relations, and limiting Gaussian covariance matrices (in both general `ψ_β` Narayana-sum
form and isotropic double semicircle contour-integral form) for arXiv:2112.13728v1.

## Main declarations

- `Papers.arxiv_2112_13728.rowPool`, `Papers.arxiv_2112_13728.colPool`: finite row and column
  index subsets extracted by submatrix embeddings.
- `Papers.arxiv_2112_13728.wishartTraceVector`,
  `Papers.arxiv_2112_13728.recenteredWishartTraceVector`: `EuclideanSpace ℝ (Fin k)`-valued
  centered Wishart trace vectors for the original and recentered truncated arrays.
- `Papers.arxiv_2112_13728.wishartLimCovEntry`,
  `Papers.arxiv_2112_13728.wishartLimCovMatrix`,
  `Papers.arxiv_2112_13728.wishartContourCovEntry`: limiting covariance entries and matrices,
  together with their exact equivalence in the isotropic regime.
- `Papers.arxiv_2112_13728.tendsto_overlap_mul_div_sq`: overlap-product limit from
  `m_i / L → μ_i`, `n_j / L → ν_j`, and `(m_{ij} n_{ij} L^2) / (m_i n_i m_j n_j) → θ_{ij}`.
- `Papers.arxiv_2112_13728.abs_crossCov_le_one`,
  `Papers.arxiv_2112_13728.overlap_theta_mul_sqrt_le_one`,
  `Papers.arxiv_2112_13728.c2_le_one_add_two_div_dim`: Cauchy--Schwarz cross-covariance and
  overlap bounds justifying contour convergence and the Remark on `c_2`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 1.2 (setup,
  Theorem 1.1 covariance, Remark).

## Formalization Notes

- In `Wishart.tex` (Section 1.2, Theorem 1.1), the isotropic contour covariance writes `c₁` (first
  power) outside the logarithm and `p_i - 1` on both factors; the exact limit is
  `K_log(c₁^2) + K_err(c₂ - 1 - 2 β⁻¹ c₁^2)` with exponents `p_i - 1` and `p_j - 1`.
-/

public section

namespace Papers.arxiv_2112_13728

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Submatrix Index Pools and Overlap Scaling -/

section SubmatrixPools

/-- Row index pool in `ℕ` selected by an embedding `ρ : Fin m ↪ ℕ`. -/
@[expose] def rowPool {m : ℕ} (ρ : Fin m ↪ ℕ) : Finset ℕ :=
  Finset.univ.image ρ

theorem rowPool_def {m : ℕ} (ρ : Fin m ↪ ℕ) :
    rowPool ρ = Finset.univ.image ρ := rfl

@[simp]
theorem mem_rowPool {m : ℕ} (ρ : Fin m ↪ ℕ) (a : ℕ) :
    a ∈ rowPool ρ ↔ ∃ idx : Fin m, ρ idx = a := by
  simp [rowPool_def]

@[simp]
theorem card_rowPool {m : ℕ} (ρ : Fin m ↪ ℕ) : (rowPool ρ).card = m := by
  rw [rowPool_def, Finset.card_image_of_injective _ ρ.injective, Finset.card_univ, Fintype.card_fin]

/-- Column index pool in `ℕ` selected by an embedding `γ : Fin n ↪ ℕ`. -/
@[expose] def colPool {n : ℕ} (γ : Fin n ↪ ℕ) : Finset ℕ :=
  Finset.univ.image γ

theorem colPool_def {n : ℕ} (γ : Fin n ↪ ℕ) :
    colPool γ = Finset.univ.image γ := rfl

@[simp]
theorem mem_colPool {n : ℕ} (γ : Fin n ↪ ℕ) (b : ℕ) :
    b ∈ colPool γ ↔ ∃ idx : Fin n, γ idx = b := by
  simp [colPool_def]

@[simp]
theorem card_colPool {n : ℕ} (γ : Fin n ↪ ℕ) : (colPool γ).card = n := by
  rw [colPool_def, Finset.card_image_of_injective _ γ.injective, Finset.card_univ, Fintype.card_fin]

/-- From `mᵢ(L) / L → μᵢ > 0`, `nᵢ(L) / L → νᵢ > 0`, and overlap ratio convergence
`(mᵢⱼ nᵢⱼ L²) / (mᵢ nᵢ mⱼ nⱼ) → θᵢⱼ`, the normalized overlap product
`(mᵢⱼ(L) * nᵢⱼ(L)) / L²` converges to `θᵢⱼ * μᵢ * νᵢ * μⱼ * νⱼ`. -/
theorem tendsto_overlap_mul_div_sq
    {m₁ n₁ m₂ n₂ m₁₂ n₁₂ : ℕ → ℝ} {μ₁ ν₁ μ₂ ν₂ θ : ℝ}
    (hm₁ : Tendsto (fun L : ℕ ↦ m₁ L / L) atTop (𝓝 μ₁))
    (hn₁ : Tendsto (fun L : ℕ ↦ n₁ L / L) atTop (𝓝 ν₁))
    (hm₂ : Tendsto (fun L : ℕ ↦ m₂ L / L) atTop (𝓝 μ₂))
    (hn₂ : Tendsto (fun L : ℕ ↦ n₂ L / L) atTop (𝓝 ν₂))
    (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁) (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂)
    (hθ : Tendsto (fun L : ℕ ↦
      m₁₂ L * n₁₂ L * (L : ℝ) ^ 2 / (m₁ L * n₁ L * m₂ L * n₂ L)) atTop (𝓝 θ)) :
    Tendsto (fun L : ℕ ↦ (m₁₂ L * n₁₂ L) / (L : ℝ) ^ 2) atTop
      (𝓝 (θ * μ₁ * ν₁ * μ₂ * ν₂)) := by
  have hprod : Tendsto (fun L : ℕ ↦
      (m₁₂ L * n₁₂ L * (L : ℝ) ^ 2 / (m₁ L * n₁ L * m₂ L * n₂ L)) *
        ((m₁ L / L) * (n₁ L / L) * (m₂ L / L) * (n₂ L / L)))
      atTop (𝓝 (θ * (μ₁ * ν₁ * μ₂ * ν₂))) :=
    hθ.mul (((hm₁.mul hn₁).mul hm₂).mul hn₂)
  rw [show θ * (μ₁ * ν₁ * μ₂ * ν₂) = θ * μ₁ * ν₁ * μ₂ * ν₂ by ring] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hm₁ (Ioi_mem_nhds (by linarith : μ₁ / 2 < μ₁)),
    hn₁ (Ioi_mem_nhds (by linarith : ν₁ / 2 < ν₁)),
    hm₂ (Ioi_mem_nhds (by linarith : μ₂ / 2 < μ₂)),
    hn₂ (Ioi_mem_nhds (by linarith : ν₂ / 2 < ν₂))] with L hL hm1 hn1 hm2 hn2
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hm1_ne : m₁ L ≠ 0 := by
    have : 0 < m₁ L / L := lt_trans (by linarith) hm1
    exact (div_pos_iff_of_pos_right hLpos).mp this |>.ne'
  have hn1_ne : n₁ L ≠ 0 := by
    have : 0 < n₁ L / L := lt_trans (by linarith) hn1
    exact (div_pos_iff_of_pos_right hLpos).mp this |>.ne'
  have hm2_ne : m₂ L ≠ 0 := by
    have : 0 < m₂ L / L := lt_trans (by linarith) hm2
    exact (div_pos_iff_of_pos_right hLpos).mp this |>.ne'
  have hn2_ne : n₂ L ≠ 0 := by
    have : 0 < n₂ L / L := lt_trans (by linarith) hn2
    exact (div_pos_iff_of_pos_right hLpos).mp this |>.ne'
  field_simp [hLpos.ne', hm1_ne, hn1_ne, hm2_ne, hn2_ne]

/-- Automatic overlap inequality `θ * √(μ₁ * ν₁) * √(μ₂ * ν₂) ≤ 1` when `m₁₂ ≤ min m₁ m₂` and
`n₁₂ ≤ min n₁ n₂`. -/
theorem overlap_theta_mul_sqrt_le_one
    {m₁ n₁ m₂ n₂ m₁₂ n₁₂ : ℕ → ℕ} {μ₁ ν₁ μ₂ ν₂ θ : ℝ}
    (hm₁₂ : ∀ L, m₁₂ L ≤ m₁ L ∧ m₁₂ L ≤ m₂ L)
    (hn₁₂ : ∀ L, n₁₂ L ≤ n₁ L ∧ n₁₂ L ≤ n₂ L)
    (hm₁ : Tendsto (fun L : ℕ ↦ (m₁ L : ℝ) / L) atTop (𝓝 μ₁))
    (hn₁ : Tendsto (fun L : ℕ ↦ (n₁ L : ℝ) / L) atTop (𝓝 ν₁))
    (hm₂ : Tendsto (fun L : ℕ ↦ (m₂ L : ℝ) / L) atTop (𝓝 μ₂))
    (hn₂ : Tendsto (fun L : ℕ ↦ (n₂ L : ℝ) / L) atTop (𝓝 ν₂))
    (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁) (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂)
    (hθ : Tendsto (fun L : ℕ ↦
      (m₁₂ L : ℝ) * n₁₂ L * (L : ℝ) ^ 2 / (m₁ L * n₁ L * m₂ L * n₂ L)) atTop (𝓝 θ)) :
    θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1 := by
  have hprod : Tendsto (fun L : ℕ ↦
      ((m₁₂ L : ℝ) * n₁₂ L * (L : ℝ) ^ 2 / (m₁ L * n₁ L * m₂ L * n₂ L)) *
        Real.sqrt ((m₁ L : ℝ) / L * ((n₁ L : ℝ) / L)) *
        Real.sqrt ((m₂ L : ℝ) / L * ((n₂ L : ℝ) / L)))
      atTop (𝓝 (θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂))) :=
    (hθ.mul ((hm₁.mul hn₁).sqrt)).mul ((hm₂.mul hn₂).sqrt)
  refine le_of_tendsto hprod ?_
  filter_upwards [eventually_ge_atTop 1, hm₁ (Ioi_mem_nhds (by linarith : μ₁ / 2 < μ₁)),
    hn₁ (Ioi_mem_nhds (by linarith : ν₁ / 2 < ν₁)),
    hm₂ (Ioi_mem_nhds (by linarith : μ₂ / 2 < μ₂)),
    hn₂ (Ioi_mem_nhds (by linarith : ν₂ / 2 < ν₂))] with L hL hm1 hn1 hm2 hn2
  simp only [Set.mem_preimage, Set.mem_Ioi] at hm1 hn1 hm2 hn2
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  have hm1p : (0 : ℝ) < m₁ L := (div_pos_iff_of_pos_right hLpos).mp (by linarith)
  have hn1p : (0 : ℝ) < n₁ L := (div_pos_iff_of_pos_right hLpos).mp (by linarith)
  have hm2p : (0 : ℝ) < m₂ L := (div_pos_iff_of_pos_right hLpos).mp (by linarith)
  have hn2p : (0 : ℝ) < n₂ L := (div_pos_iff_of_pos_right hLpos).mp (by linarith)
  have hm12_sq : ((m₁₂ L : ℝ)) ^ 2 ≤ (m₁ L : ℝ) * m₂ L := by
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr (hm₁₂ L).1) (Nat.cast_le.mpr (hm₁₂ L).2)
      (Nat.cast_nonneg _) hm1p.le
  have hn12_sq : ((n₁₂ L : ℝ)) ^ 2 ≤ (n₁ L : ℝ) * n₂ L := by
    rw [sq]
    exact mul_le_mul (Nat.cast_le.mpr (hn₁₂ L).1) (Nat.cast_le.mpr (hn₁₂ L).2)
      (Nat.cast_nonneg _) hn1p.le
  have hm12_le : (m₁₂ L : ℝ) ≤ Real.sqrt ((m₁ L : ℝ) * m₂ L) :=
    (Real.le_sqrt_of_sq_le hm12_sq)
  have hn12_le : (n₁₂ L : ℝ) ≤ Real.sqrt ((n₁ L : ℝ) * n₂ L) :=
    (Real.le_sqrt_of_sq_le hn12_sq)
  have hsqrt1 : Real.sqrt ((m₁ L : ℝ) / L * ((n₁ L : ℝ) / L)) =
      Real.sqrt ((m₁ L : ℝ) * n₁ L) / L := by
    rw [show (m₁ L : ℝ) / L * ((n₁ L : ℝ) / L) = ((m₁ L : ℝ) * n₁ L) / (L : ℝ) ^ 2 by ring,
      Real.sqrt_div (mul_nonneg hm1p.le hn1p.le), Real.sqrt_sq hLpos.le]
  have hsqrt2 : Real.sqrt ((m₂ L : ℝ) / L * ((n₂ L : ℝ) / L)) =
      Real.sqrt ((m₂ L : ℝ) * n₂ L) / L := by
    rw [show (m₂ L : ℝ) / L * ((n₂ L : ℝ) / L) = ((m₂ L : ℝ) * n₂ L) / (L : ℝ) ^ 2 by ring,
      Real.sqrt_div (mul_nonneg hm2p.le hn2p.le), Real.sqrt_sq hLpos.le]
  rw [hsqrt1, hsqrt2]
  have hprod_sqrt : Real.sqrt ((m₁ L : ℝ) * m₂ L) * Real.sqrt ((n₁ L : ℝ) * n₂ L) =
      Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L) := by
    rw [← Real.sqrt_mul (mul_nonneg hm1p.le hm2p.le),
      ← Real.sqrt_mul (mul_nonneg hm1p.le hn1p.le),
      show (m₁ L : ℝ) * m₂ L * (n₁ L * n₂ L) = m₁ L * n₁ L * (m₂ L * n₂ L) by ring]
  have hnum : (m₁₂ L : ℝ) * n₁₂ L ≤
      Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L) := by
    rw [← hprod_sqrt]
    exact mul_le_mul hm12_le hn12_le (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have hden_pos : 0 < (m₁ L : ℝ) * n₁ L * m₂ L * n₂ L := by positivity
  have hsqrt_pos : 0 < Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L) := by
    positivity
  calc
    (m₁₂ L : ℝ) * n₁₂ L * (L : ℝ) ^ 2 / (m₁ L * n₁ L * m₂ L * n₂ L) *
        (Real.sqrt ((m₁ L : ℝ) * n₁ L) / L) * (Real.sqrt ((m₂ L : ℝ) * n₂ L) / L)
        = ((m₁₂ L : ℝ) * n₁₂ L) *
            (Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L)) /
            ((m₁ L : ℝ) * n₁ L * (m₂ L * n₂ L)) := by
          field_simp [hLpos.ne']
    _ ≤ (Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L)) *
            (Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L)) /
            ((m₁ L : ℝ) * n₁ L * (m₂ L * n₂ L)) := by
          gcongr
    _ = 1 := by
          have hs1 : Real.sqrt ((m₁ L : ℝ) * n₁ L) ^ 2 = m₁ L * n₁ L :=
            Real.sq_sqrt (mul_nonneg hm1p.le hn1p.le)
          have hs2 : Real.sqrt ((m₂ L : ℝ) * n₂ L) ^ 2 = m₂ L * n₂ L :=
            Real.sq_sqrt (mul_nonneg hm2p.le hn2p.le)
          calc
            (Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L)) *
                (Real.sqrt ((m₁ L : ℝ) * n₁ L) * Real.sqrt ((m₂ L : ℝ) * n₂ L)) /
                ((m₁ L : ℝ) * n₁ L * (m₂ L * n₂ L))
                = (Real.sqrt ((m₁ L : ℝ) * n₁ L) ^ 2 * Real.sqrt ((m₂ L : ℝ) * n₂ L) ^ 2) /
                    ((m₁ L : ℝ) * n₁ L * (m₂ L * n₂ L)) := by ring
            _ = ((m₁ L : ℝ) * n₁ L * (m₂ L * n₂ L)) /
                    ((m₁ L : ℝ) * n₁ L * (m₂ L * n₂ L)) := by rw [hs1, hs2]
            _ = 1 := div_self (by positivity)

/-- Boundedness `m(L) ≤ C * L` implied by `m(L) / L → μ`. -/
theorem exists_nat_le_mul_of_tendsto_div {m : ℕ → ℕ} {μ : ℝ}
    (hm : Tendsto (fun L : ℕ ↦ (m L : ℝ) / L) atTop (𝓝 μ)) :
    ∃ C : ℝ, ∀ᶠ L : ℕ in atTop, (m L : ℝ) ≤ C * L := by
  refine ⟨max μ 0 + 1, ?_⟩
  have hlt : μ < max μ 0 + 1 := by linarith [le_max_left μ 0]
  filter_upwards [eventually_ge_atTop 1, hm (Iio_mem_nhds hlt)] with L hL hmL
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr (by omega)
  exact (div_le_iff₀ hLpos).mp hmL.le

end SubmatrixPools

/-! ### Centered Trace Vectors and In-Probability Equivalence -/

section TraceVectors

/-- `EuclideanSpace ℝ (Fin k)`-valued centered Wishart trace vector
`(X₁^{(p₁, L)}, ..., X_k^{(p_k, L)})` extracted from an indexed array family `Z`. -/
@[expose] noncomputable def wishartTraceVector {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) {m n : Fin k → ℕ → ℕ}
    (Z : Fin k → ℕ → ℕ → Ω → 𝔽)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦
    centeredWishartTraceStat P (L : ℝ) (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω

theorem wishartTraceVector_def {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) {m n : Fin k → ℕ → ℕ}
    (Z : Fin k → ℕ → ℕ → Ω → 𝔽)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) (ω : Ω) :
    wishartTraceVector P Z ρ γ p L ω =
      WithLp.toLp 2 fun i ↦
        centeredWishartTraceStat P (L : ℝ) (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω := rfl

@[simp]
theorem wishartTraceVector_apply {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) {m n : Fin k → ℕ → ℕ}
    (Z : Fin k → ℕ → ℕ → Ω → 𝔽)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) (ω : Ω) (i : Fin k) :
    wishartTraceVector P Z ρ γ p L ω i =
      centeredWishartTraceStat P (L : ℝ) (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω := rfl

/-- Recentered truncated Wishart trace vector
`(\widetilde{X}₁^{(p₁, L)}, ..., \widetilde{X}_k^{(p_k, L)})`. -/
@[expose] noncomputable def recenteredWishartTraceVector {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) {m n : Fin k → ℕ → ℕ}
    (Z : Fin k → ℕ → ℕ → Ω → 𝔽) (τ : ℝ)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) (ω : Ω) : EuclideanSpace ℝ (Fin k) :=
  wishartTraceVector P (fun i ↦ recenteredTruncArray (Z i) P (L : ℝ) τ) ρ γ p L ω

theorem recenteredWishartTraceVector_def {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) {m n : Fin k → ℕ → ℕ}
    (Z : Fin k → ℕ → ℕ → Ω → 𝔽) (τ : ℝ)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) (ω : Ω) :
    recenteredWishartTraceVector P Z τ ρ γ p L ω =
      wishartTraceVector P (fun i ↦ recenteredTruncArray (Z i) P (L : ℝ) τ) ρ γ p L ω := rfl

@[simp]
theorem recenteredWishartTraceVector_apply {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) {m n : Fin k → ℕ → ℕ}
    (Z : Fin k → ℕ → ℕ → Ω → 𝔽) (τ : ℝ)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) (ω : Ω) (i : Fin k) :
    recenteredWishartTraceVector P Z τ ρ γ p L ω i =
      centeredWishartTraceStat P (L : ℝ)
        (submatrixArray (recenteredTruncArray (Z i) P (L : ℝ) τ) (ρ i L) (γ i L)) (p i) ω := rfl

theorem measurable_wishartTraceVector {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽] (P : Measure Ω)
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽}
    (hZ : ∀ i a b, Measurable (Z i a b))
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) :
    Measurable (wishartTraceVector P Z ρ γ p L) := by
  change Measurable fun ω ↦ (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
    centeredWishartTraceStat P (L : ℝ) (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω
  refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.measurable.comp ?_
  refine measurable_pi_iff.mpr fun i ↦ ?_
  exact measurable_centeredWishartTraceStat_submatrixArray (hZ i) (ρ i L) (γ i L) (L : ℝ) (p i)

theorem measurable_recenteredWishartTraceVector {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽] (P : Measure Ω)
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽}
    (hZ : ∀ i a b, Measurable (Z i a b)) (τ : ℝ)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) :
    Measurable (recenteredWishartTraceVector P Z τ ρ γ p L) :=
  measurable_wishartTraceVector P
    (fun i ↦ measurable_recenteredTruncArray (hZ i) P (L : ℝ) τ) ρ γ p L

theorem inner_wishartTraceVector {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω]
    [DysonDivisionAlgebra 𝔽] (P : Measure Ω) {m n : Fin k → ℕ → ℕ}
    (Z : Fin k → ℕ → ℕ → Ω → 𝔽)
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ)
    (p : Fin k → ℕ) (L : ℕ) (t : EuclideanSpace ℝ (Fin k)) (ω : Ω) :
    inner ℝ (wishartTraceVector P Z ρ γ p L ω) t =
      ∑ i : Fin k, t i *
        centeredWishartTraceStat P (L : ℝ) (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [mul_comm]

/-- In-probability equivalence of the centered untruncated and recentered truncated Wishart trace
vectors whenever each coordinate has `2 * p i`-th moment bounds. -/
theorem tendstoInMeasure_wishartTraceVector_sub_recentered
    {k : ℕ} {Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽] [BorelSpace 𝔽]
    {m n : Fin k → ℕ → ℕ} {Z : Fin k → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} {M₂ : Fin k → ℝ}
    {p : Fin k → ℕ}
    (hZ_ind : ∀ i, IsIndependentDysonArray (Z i) P)
    (hZ_mom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    (h2p : ∀ i a b, Integrable (fun ω ↦ ‖Z i a b ω‖ ^ (2 * p i)) P ∧
      ∫ ω, ‖Z i a b ω‖ ^ (2 * p i) ∂P ≤ M₂ i)
    {μ ν : Fin k → ℝ}
    (hm : ∀ i, Tendsto (fun L : ℕ ↦ (m i L : ℝ) / L) atTop (𝓝 (μ i)))
    (hn : ∀ i, Tendsto (fun L : ℕ ↦ (n i L : ℝ) / L) atTop (𝓝 (ν i)))
    (ρ : ∀ i : Fin k, ∀ L : ℕ, Fin (m i L) ↪ ℕ)
    (γ : ∀ i : Fin k, ∀ L : ℕ, Fin (n i L) ↪ ℕ) :
    TendstoInMeasure P
      (fun L ω ↦ wishartTraceVector P Z ρ γ p L ω -
        recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω) atTop 0 := by
  rw [tendstoInMeasure_iff_norm]
  intro δ hδ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Pi.zero_apply, sub_zero]
    have hemp : ∀ L : ℕ, {ω : Ω | δ ≤ ‖wishartTraceVector P Z ρ γ p L ω -
        recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω‖} = ∅ := fun L ↦ by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have h0 : Subsingleton (EuclideanSpace ℝ (Fin 0)) := inferInstance
      simpa [Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))] using hδ
    simp_rw [hemp, measure_empty]
    exact tendsto_const_nhds
  · have hcoord (i : Fin k) :=
      tendsto_measure_abs_centeredWishartTraceStat_sub_recentered (hZ_ind i) (hZ_mom i)
        (h2p i) tendsto_natCast_atTop_atTop
        (exists_nat_le_mul_of_tendsto_div (hm i))
        (exists_nat_le_mul_of_tendsto_div (hn i))
        (ρ i) (γ i) (δ := δ / k) (div_pos hδ (Nat.cast_pos.mpr hk))
    have hsum0 : Tendsto (fun L : ℕ ↦ ∑ i : Fin k, P {ω | δ / k ≤
        |centeredWishartTraceStat P (L : ℝ) (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω -
         centeredWishartTraceStat P (L : ℝ)
           (submatrixArray (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε))
             (ρ i L) (γ i L)) (p i) ω|}) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ ↦ hcoord i
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum0
      (fun _ ↦ zero_le) fun L ↦ ?_
    have hsub : {ω : Ω | δ ≤ ‖wishartTraceVector P Z ρ γ p L ω -
        recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω - 0‖} ⊆
        ⋃ i : Fin k, {ω : Ω | δ / k ≤
          |centeredWishartTraceStat P (L : ℝ) (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω -
           centeredWishartTraceStat P (L : ℝ)
             (submatrixArray (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε))
               (ρ i L) (γ i L)) (p i) ω|} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, sub_zero] at hω
      by_contra hnot
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_le] at hnot
      have hsq : ‖wishartTraceVector P Z ρ γ p L ω -
          recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω‖ ^ 2 < δ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hlt_each : ∀ i : Fin k,
            ‖(wishartTraceVector P Z ρ γ p L ω -
              recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω) i‖ ^ 2 <
              (δ / k) ^ 2 := fun i ↦ by
          have hi := hnot i
          rw [Real.norm_eq_abs, PiLp.sub_apply, wishartTraceVector_apply,
            recenteredWishartTraceVector_apply]
          exact sq_lt_sq' (by linarith [abs_nonneg (centeredWishartTraceStat P (L : ℝ)
            (submatrixArray (Z i) (ρ i L) (γ i L)) (p i) ω -
            centeredWishartTraceStat P (L : ℝ)
              (submatrixArray (recenteredTruncArray (Z i) P (L : ℝ) (truncTau ε))
                (ρ i L) (γ i L)) (p i) ω)]) hi
        have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
        have hsum_lt : ∑ i : Fin k,
            ‖(wishartTraceVector P Z ρ γ p L ω -
              recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω) i‖ ^ 2 <
            ∑ _i : Fin k, (δ / k) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hlt_each i
        refine hsum_lt.trans_le ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow,
          ← mul_div_assoc]
        have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
        have h1 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
          nlinarith
        calc
          (k : ℝ) * δ ^ 2 / (k : ℝ) ^ 2 = δ ^ 2 * ((k : ℝ) / (k : ℝ) ^ 2) := by ring
          _ ≤ δ ^ 2 * 1 := by
            gcongr
            exact (div_le_one (sq_pos_of_pos hkpos)).mpr h1
          _ = δ ^ 2 := mul_one _
      have hlt_norm : ‖wishartTraceVector P Z ρ γ p L ω -
          recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω‖ < δ := by
        nlinarith [norm_nonneg (wishartTraceVector P Z ρ γ p L ω -
          recenteredWishartTraceVector P Z (truncTau ε) ρ γ p L ω)]
      exact hω.not_gt hlt_norm
    exact (measure_mono hsub).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _))

end TraceVectors

/-! ### Limiting Covariance Matrix and Contour Integral Identity -/

section LimitingCovariance

/-- General limiting covariance matrix entry `Σ_{i j}` in Narayana-weight form. -/
@[expose] noncomputable def wishartLimCovEntry (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (μ₁ ν₁ μ₂ ν₂ θ c₂ : ℝ) (ρ : Fin (dysonDim 𝔽) → ℝ) (p₁ p₂ : ℕ) : ℝ :=
  (c₂ - 1) * θ * (p₁ : ℝ) * p₂ *
    (μ₁ * ν₁ * narayanaWalkWeight p₁ 1 μ₁ ν₁) *
    (μ₂ * ν₂ * narayanaWalkWeight p₂ 1 μ₂ ν₂) +
  (2 * (p₁ : ℝ) * p₂ / (dysonDim 𝔽 : ℝ)) *
    ∑ r ∈ Finset.Icc 2 (min p₁ p₂),
      (psiDyson ρ r * θ ^ r / (r : ℝ)) *
        ((μ₁ * ν₁) ^ r * narayanaWalkWeight p₁ r μ₁ ν₁) *
        ((μ₂ * ν₂) ^ r * narayanaWalkWeight p₂ r μ₂ ν₂)

theorem wishartLimCovEntry_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (μ₁ ν₁ μ₂ ν₂ θ c₂ : ℝ) (ρ : Fin (dysonDim 𝔽) → ℝ) (p₁ p₂ : ℕ) :
    wishartLimCovEntry 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ ρ p₁ p₂ =
      (c₂ - 1) * θ * (p₁ : ℝ) * p₂ *
        (μ₁ * ν₁ * narayanaWalkWeight p₁ 1 μ₁ ν₁) *
        (μ₂ * ν₂ * narayanaWalkWeight p₂ 1 μ₂ ν₂) +
      (2 * (p₁ : ℝ) * p₂ / (dysonDim 𝔽 : ℝ)) *
        ∑ r ∈ Finset.Icc 2 (min p₁ p₂),
          (psiDyson ρ r * θ ^ r / (r : ℝ)) *
            ((μ₁ * ν₁) ^ r * narayanaWalkWeight p₁ r μ₁ ν₁) *
            ((μ₂ * ν₂) ^ r * narayanaWalkWeight p₂ r μ₂ ν₂) := rfl

/-- Limiting covariance matrix `Σ = (Σ_{i j})` on `Fin k`. -/
@[expose] noncomputable def wishartLimCovMatrix (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    (μ ν : Fin k → ℝ) (θ c₂ : Fin k → Fin k → ℝ)
    (ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ) (p : Fin k → ℕ) :
    Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun i j ↦
    wishartLimCovEntry 𝔽 (μ i) (ν i) (μ j) (ν j) (θ i j) (c₂ i j) (ρ i j) (p i) (p j)

theorem wishartLimCovMatrix_def (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    (μ ν : Fin k → ℝ) (θ c₂ : Fin k → Fin k → ℝ)
    (ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ) (p : Fin k → ℕ) :
    wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p = Matrix.of fun i j ↦
      wishartLimCovEntry 𝔽 (μ i) (ν i) (μ j) (ν j) (θ i j) (c₂ i j) (ρ i j) (p i) (p j) := rfl

@[simp]
theorem wishartLimCovMatrix_apply (𝔽 : Type*) [DysonDivisionAlgebra 𝔽] {k : ℕ}
    (μ ν : Fin k → ℝ) (θ c₂ : Fin k → Fin k → ℝ)
    (ρ : Fin k → Fin k → Fin (dysonDim 𝔽) → ℝ) (p : Fin k → ℕ) (i j : Fin k) :
    wishartLimCovMatrix 𝔽 μ ν θ c₂ ρ p i j =
      wishartLimCovEntry 𝔽 (μ i) (ν i) (μ j) (ν j) (θ i j) (c₂ i j) (ρ i j) (p i) (p j) := rfl

/-- Isotropic double semicircle contour-integral covariance
`K_log(c₁^2) + K_err(c₂ - 1 - 2β⁻¹c₁^2)`. -/
@[expose] noncomputable def wishartContourCovEntry
    (β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ) (p₁ p₂ : ℕ) : ℝ :=
  doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ (c₁ ^ 2) +
    doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ (c₂ - 1 - 2 / β * c₁ ^ 2)

theorem wishartContourCovEntry_def (β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ) (p₁ p₂ : ℕ) :
    wishartContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ p₁ p₂ =
      doubleSemicircleLogKernel β μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ (c₁ ^ 2) +
        doubleSemicircleErrKernel μ₁ ν₁ μ₂ ν₂ θ p₁ p₂ (c₂ - 1 - 2 / β * c₁ ^ 2) := rfl

/-- Equivalence between `wishartLimCovEntry` in the isotropic regime `ρ u = c₁` and the double
semicircle contour integral `K_log(c₁^2) + K_err(c₂ - 1 - 2 β⁻¹ c₁^2)`, for all `0 ≤ θ`. -/
theorem wishartLimCovEntry_const_eq_wishartContourCovEntry (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    {μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ} (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁) (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂)
    (hθ : 0 ≤ θ) {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hc : c₁ ^ 2 * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1) :
    wishartLimCovEntry 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ (fun _ ↦ c₁) p₁ p₂ =
      wishartContourCovEntry (dysonDim 𝔽 : ℝ) μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ p₁ p₂ := by
  rcases eq_or_lt_of_le hθ with rfl | hθ_pos
  · have hlog0 : doubleSemicircleLogKernel (dysonDim 𝔽 : ℝ) μ₁ ν₁ μ₂ ν₂ 0 p₁ p₂ (c₁ ^ 2) = 0 := by
      rw [doubleSemicircleLogKernel_of_le _ _ _ _ _ _ hp₁ hp₂]
      simp only [Complex.ofReal_zero, inv_zero]
      have harg : ∀ φ₁ φ₂ : ℝ,
          Real.log (‖0 - ((c₁ ^ 2 : ℝ) : ℂ) *
              semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
              semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂‖ /
            ‖0 - ((c₁ ^ 2 : ℝ) : ℂ) *
              semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁ *
              starRingEnd ℂ (semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂)‖) = 0 := by
        intro φ₁ φ₂
        set a : ℂ := ((c₁ ^ 2 : ℝ) : ℂ) * semicircleParam (Real.sqrt (μ₁ * ν₁)) φ₁
        set b : ℂ := semicircleParam (Real.sqrt (μ₂ * ν₂)) φ₂
        have hnorm : ‖0 - a * b‖ = ‖0 - a * starRingEnd ℂ b‖ := by
          simp only [zero_sub, norm_neg, norm_mul, Complex.norm_conj]
        rw [hnorm]
        by_cases h0 : ‖0 - a * starRingEnd ℂ b‖ = 0
        · rw [h0, zero_div, Real.log_zero]
        · rw [div_self h0, Real.log_one]
      simp only [harg, Complex.ofReal_zero, mul_zero, zero_mul, intervalIntegral.integral_zero,
        Complex.zero_re]
    rw [wishartLimCovEntry_def, wishartContourCovEntry_def, hlog0,
      doubleSemicircleErrKernel_zero_theta, add_zero]
    have hsum0 : (∑ r ∈ Finset.Icc 2 (min p₁ p₂),
        (psiDyson (𝔽 := 𝔽) (fun _ ↦ c₁) r * (0 : ℝ) ^ r / (r : ℝ)) *
          ((μ₁ * ν₁) ^ r * narayanaWalkWeight p₁ r μ₁ ν₁) *
          ((μ₂ * ν₂) ^ r * narayanaWalkWeight p₂ r μ₂ ν₂)) = 0 := by
      refine Finset.sum_eq_zero fun r hr ↦ ?_
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      rw [zero_pow (by omega)]
      ring
    simp [hsum0]
  have hdim_ne : (dysonDim 𝔽 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (dysonDim_pos 𝔽).ne'
  have hlog := doubleSemicircleLogKernel_eq_sum (β := (dysonDim 𝔽 : ℝ)) hdim_ne hμ₁ hν₁ hμ₂ hν₂
    hθ_pos hp₁ hp₂ (q := c₁ ^ 2) (by simpa [abs_of_nonneg (sq_nonneg c₁)] using hc)
  have herr := doubleSemicircleErrKernel_eq hμ₁.le hν₁.le hμ₂.le hν₂.le θ hp₁ hp₂
    (c₂ - 1 - 2 / (dysonDim 𝔽 : ℝ) * c₁ ^ 2)
  have hmin : 1 ≤ min p₁ p₂ := le_min hp₁ hp₂
  have hIcc : Finset.Icc 1 (min p₁ p₂) = insert 1 (Finset.Icc 2 (min p₁ p₂)) := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [wishartContourCovEntry_def, hlog, herr, hIcc, Finset.sum_insert (by simp)]
  have hpsi : ∀ r ∈ Finset.Icc 2 (min p₁ p₂),
      psiDyson (𝔽 := 𝔽) (fun _ ↦ c₁) r = (c₁ ^ 2) ^ r := fun r hr ↦ by
    rw [psiDyson_const (𝔽 := 𝔽) c₁ (by simp only [Finset.mem_Icc] at hr; omega), pow_mul]
  rw [wishartLimCovEntry_def]
  simp only [pow_one, Nat.cast_one, div_one]
  have hsum :
      (∑ r ∈ Finset.Icc 2 (min p₁ p₂),
        (psiDyson (𝔽 := 𝔽) (fun _ ↦ c₁) r * θ ^ r / (r : ℝ)) *
          ((μ₁ * ν₁) ^ r * narayanaWalkWeight p₁ r μ₁ ν₁) *
          ((μ₂ * ν₂) ^ r * narayanaWalkWeight p₂ r μ₂ ν₂)) =
      (∑ r ∈ Finset.Icc 2 (min p₁ p₂),
        ((c₁ ^ 2 * θ) ^ r / (r : ℝ)) *
          ((μ₁ * ν₁) ^ r * narayanaWalkWeight p₁ r μ₁ ν₁) *
          ((μ₂ * ν₂) ^ r * narayanaWalkWeight p₂ r μ₂ ν₂)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    rw [hpsi r hr, ← mul_pow]
  rw [hsum]
  ring

/-- Coordinate cross-covariance bound `|ρ(i, j, u)| ≤ 1` from Cauchy--Schwarz. -/
theorem abs_crossCov_le_one {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DysonDivisionAlgebra 𝔽] [MeasurableSpace 𝔽]
    {Z : ι → ℕ → ℕ → Ω → 𝔽} {ε M : ℝ} (hMom : ∀ i, HasDysonEntryMoments (Z i) P ε M)
    {c₂ : ι → ι → ℝ} {ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ}
    (hCov : HasDysonCrossCovariances Z P c₂ ρ) (i j : ι) (u : Fin (dysonDim 𝔽)) :
    |ρ i j u| ≤ 1 := by
  have hdim_pos : (0 : ℝ) < dysonDim 𝔽 := Nat.cast_pos.mpr (dysonDim_pos 𝔽)
  have h1 := (hMom i).2.2.2.2.1 0 0 u
  have h2 := (hMom j).2.2.2.2.1 0 0 u
  have hcov := hCov.2 i j 0 0 u u
  simp only [↓reduceIte] at hcov
  have hnonneg : ∀ t : ℝ, 0 ≤ ∫ ω, (dysonBasis.repr (Z i 0 0 ω) u +
      t * dysonBasis.repr (Z j 0 0 ω) u) ^ 2 ∂P :=
    fun t ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hpoly (t : ℝ) : 0 ≤ (1 / (dysonDim 𝔽 : ℝ)) +
      2 * (ρ i j u / (dysonDim 𝔽 : ℝ)) * t + (1 / (dysonDim 𝔽 : ℝ)) * t ^ 2 := by
    have hexp : (fun ω ↦ (dysonBasis.repr (Z i 0 0 ω) u +
        t * dysonBasis.repr (Z j 0 0 ω) u) ^ 2) = fun ω ↦
        (dysonBasis.repr (Z i 0 0 ω) u) ^ 2 +
          (2 * t) * (dysonBasis.repr (Z i 0 0 ω) u * dysonBasis.repr (Z j 0 0 ω) u) +
          t ^ 2 * (dysonBasis.repr (Z j 0 0 ω) u) ^ 2 := by
      ext1 ω; ring
    have hint12 : Integrable (fun ω ↦ (dysonBasis.repr (Z i 0 0 ω) u) ^ 2 +
        (2 * t) * (dysonBasis.repr (Z i 0 0 ω) u * dysonBasis.repr (Z j 0 0 ω) u)) P :=
      h1.1.add (hcov.1.const_mul _)
    have hval := hnonneg t
    rw [hexp, integral_add hint12 (h2.1.const_mul _), integral_add h1.1 (hcov.1.const_mul _),
      integral_const_mul, integral_const_mul, h1.2, h2.2, hcov.2] at hval
    linarith
  have hplus := hpoly (-1)
  have hminus := hpoly 1
  have hle : |ρ i j u| / (dysonDim 𝔽 : ℝ) ≤ 1 / (dysonDim 𝔽 : ℝ) := by
    have hdiv : |ρ i j u / (dysonDim 𝔽 : ℝ)| ≤ 1 / (dysonDim 𝔽 : ℝ) :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [abs_div, abs_of_pos hdim_pos] at hdiv
  exact (div_le_div_iff_of_pos_right hdim_pos).mp hle

/-- Cauchy--Schwarz fourth-moment upper bound `c₂(i, j) ≤ 1 + 2 / β` (Section 1.2 Remark). -/
theorem c2_le_one_add_two_div_dim {ι Ω 𝔽 : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [DysonDivisionAlgebra 𝔽] {Z : ι → ℕ → ℕ → Ω → 𝔽}
    (h4 : ∀ i, HasDysonFourthMoments (Z i) P)
    {c₂ : ι → ι → ℝ} {ρ : ι → ι → Fin (dysonDim 𝔽) → ℝ}
    (hCov : HasDysonCrossCovariances Z P c₂ ρ) (i j : ι) :
    c₂ i j ≤ 1 + 2 / (dysonDim 𝔽 : ℝ) := by
  have h1 := (h4 i).2 0 0
  have h2 := (h4 j).2 0 0
  have hc := hCov.1 i j 0 0
  have hdiff : 0 ≤ ∫ ω, (‖Z i 0 0 ω‖ ^ 2 - ‖Z j 0 0 ω‖ ^ 2) ^ 2 ∂P :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun ω ↦ (‖Z i 0 0 ω‖ ^ 2 - ‖Z j 0 0 ω‖ ^ 2) ^ 2) = fun ω ↦
      ‖Z i 0 0 ω‖ ^ 4 - 2 * (‖Z i 0 0 ω‖ ^ 2 * ‖Z j 0 0 ω‖ ^ 2) + ‖Z j 0 0 ω‖ ^ 4 := by
    ext1 ω; ring
  have hint12 : Integrable (fun ω ↦
      ‖Z i 0 0 ω‖ ^ 4 - 2 * (‖Z i 0 0 ω‖ ^ 2 * ‖Z j 0 0 ω‖ ^ 2)) P :=
    h1.1.sub (hc.1.const_mul 2)
  rw [hexp, integral_add hint12 h2.1, integral_sub h1.1 (hc.1.const_mul 2),
    integral_const_mul, h1.2, h2.2, hc.2] at hdiff
  linarith

end LimitingCovariance

end Papers.arxiv_2112_13728
