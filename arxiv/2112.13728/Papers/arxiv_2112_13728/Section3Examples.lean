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

public import Papers.arxiv_2112_13728.MainTheorem

/-!
# Section 3: Full-Circle Integration by Parts and Closed-Form Examples

This module formalizes all mathematical identities and concrete examples in Section 3 of
Kuan–Zhou (`arXiv:2112.13728v1`):

1. **Double full-circle contour representation** (`wishartContourCovEntry_eq_circleIntegral`):
   integrating the logarithmic kernel `doubleSemicircleLogKernel` by parts twice yields the double
   full-circle `circleIntegral` over `|z₁| = √(μ₁ ν₁)` and `|z₂| = √(μ₂ ν₂)` whenever
   `c₁ ^ 2 * θ * √(μ₁ ν₁) * √(μ₂ ν₂) < 1`.
2. **Closed-form covariance for `p₁ = p₂ = 1`** (`wishartLimCovEntry_one_one`,
   `wishartContourCovEntry_one_one`) and the explicit Ornstein–Uhlenbeck evaluation
   `wishartLimCovEntry_one_one_example` (`= 1 / 2`).
3. **Closed-form covariance for `(p₁, p₂) = (1, 2)` and `(2, 1)`**
   (`wishartLimCovEntry_one_two`, `wishartLimCovEntry_two_one`).
4. **Closed-form covariance for `p₁ = p₂ = 2`** (`wishartLimCovEntry_two_two`,
   `wishartContourCovEntry_two_two`) together with the Ornstein–Uhlenbeck evaluation
   `wishartLimCovEntry_two_two_example` (`= 681 / 4 = 170.25`) on top-left overlapping
   `(5 L × 2 L)` and `(3 L × 1 L)` submatrices (`θ = 1 / 10`).
5. **Stationary Ornstein–Uhlenbeck cross-moment identity** (`dysonOU_real_fourth_cross_moment`):
   for a real (`β = 1`) stationary Ornstein–Uhlenbeck entry with coordinate cross-covariance
   `𝔼[Z(s) Z(t)] = c₁`, `𝔼[Z(s)² Z(t)²] = 1 + 2 c₁²` (`= 3 / 2` when `c₁ = 1 / 2`).

## Main declarations

- `Papers.arxiv_2112_13728.wishartContourCovEntry_eq_circleIntegral`: Section 3 full-circle
  contour-integral formula for `wishartContourCovEntry`.
- `Papers.arxiv_2112_13728.wishartLimCovEntry_one_one`,
  `Papers.arxiv_2112_13728.wishartContourCovEntry_one_one`,
  `Papers.arxiv_2112_13728.wishartLimCovEntry_one_one_example`: `p₁ = p₂ = 1` closed form and
  numerical `1 / 2` benchmark.
- `Papers.arxiv_2112_13728.wishartLimCovEntry_one_two`,
  `Papers.arxiv_2112_13728.wishartLimCovEntry_two_one`: mixed `(1, 2)` and `(2, 1)` closed forms.
- `Papers.arxiv_2112_13728.wishartLimCovEntry_two_two`,
  `Papers.arxiv_2112_13728.wishartContourCovEntry_two_two`,
  `Papers.arxiv_2112_13728.wishartLimCovEntry_two_two_example`: `p₁ = p₂ = 2` closed form and
  exact `681 / 4` (`170.25`) evaluation.
- `Papers.arxiv_2112_13728.dysonOU_real_fourth_cross_moment`: Ornstein–Uhlenbeck cross-moment
  formula `1 + 2 c₁² = 3 / 2` at `c₁ = 1 / 2`.

## Source correspondence

- `Wishart.tex` (`arXiv:2112.13728v1`): Section 3, lines 90–106.

## Formalization Notes

- Missing `-` sign in the Section 3 full-circle formula (`Wishart.tex` line 93), `c₁²` vs `c₁`
  scaling, and top-left overlap `θ = 1 / 10` (`681 / 4` vs `186`); see
  `README.md#formalization-notes` Items 1–5
  and `Papers.arxiv_2112_13728.ErrataExamples`.
-/

public section

namespace Papers.arxiv_2112_13728

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal Matrix NNReal Topology

private lemma dysonBasis_repr_real_zero (x : ℝ) :
    dysonBasis.repr x (0 : Fin (dysonDim ℝ)) = x := by
  have h1 : (dysonBasis (0 : Fin (dysonDim ℝ)) : ℝ) = 1 := dysonBasis_zero
  rw [← dysonRe_eq_repr_zero, dysonRe_real]

/-! ### Full-Circle Integration by Parts Formula -/

section FullCircleContour

/-- **Section 3 full-circle contour-integral representation**: when `β ≠ 0`, `μ₁, ν₁, μ₂, ν₂ > 0`,
`θ > 0`, `p₁, p₂ ≥ 1`, and `c₁ ^ 2 * θ * √(μ₁ ν₁) * √(μ₂ ν₂) < 1`, integrating the main
logarithmic kernel by parts twice rewrites `wishartContourCovEntry` as a double full-circle
`circleIntegral` plus the closed-form residue evaluation of `K_err`. -/
theorem wishartContourCovEntry_eq_circleIntegral
    {β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ} (hβ : β ≠ 0)
    (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁) (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂) (hθ : 0 < θ)
    {p₁ p₂ : ℕ} (hp₁ : 1 ≤ p₁) (hp₂ : 1 ≤ p₂)
    (hc : c₁ ^ 2 * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) < 1) :
    wishartContourCovEntry β μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ p₁ p₂ =
      -(c₁ ^ 2 * θ⁻¹ / (2 * β * Real.pi ^ 2)) *
        (∮ z₁ in C(0, Real.sqrt (μ₁ * ν₁)), ∮ z₂ in C(0, Real.sqrt (μ₂ * ν₂)),
          (((μ₁ + ν₁ + 2 * z₁.re : ℝ) : ℂ) ^ p₁ *
            ((μ₂ + ν₂ + 2 * z₂.re : ℝ) : ℂ) ^ p₂) /
          ((θ⁻¹ : ℂ) - ((c₁ ^ 2 : ℝ) : ℂ) * z₁ * z₂) ^ 2).re +
      (c₂ - 1 - 2 / β * c₁ ^ 2) * θ * (p₁ : ℝ) * p₂ *
        (μ₁ * ν₁ * narayanaWalkWeight p₁ 1 μ₁ ν₁) *
        (μ₂ * ν₂ * narayanaWalkWeight p₂ 1 μ₂ ν₂) := by
  rw [wishartContourCovEntry_def,
    doubleSemicircleLogKernel_eq_circleIntegral hβ hμ₁ hν₁ hμ₂ hν₂ hθ hp₁ hp₂
      (by simpa [abs_of_nonneg (sq_nonneg c₁)] using hc),
    doubleSemicircleErrKernel_eq hμ₁.le hν₁.le hμ₂.le hν₂.le θ hp₁ hp₂
      (c₂ - 1 - 2 / β * c₁ ^ 2)]

end FullCircleContour

/-! ### Closed-Form Evaluations for `p₁, p₂ ∈ {1, 2}` -/

section SmallDegreeClosedForms

/-- **Section 3 (`p₁ = p₂ = 1` Narayana form)**: for `p₁ = p₂ = 1`, all unicyclic (`r ≥ 2`) terms
are empty and `W_{1, 1}(μ, ν) = 1`, so `wishartLimCovEntry` simplifies to
`(c₂ - 1) * θ * μ₁ * ν₁ * μ₂ * ν₂` (independent of `ρ` and `β`). -/
theorem wishartLimCovEntry_one_one (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (μ₁ ν₁ μ₂ ν₂ θ c₂ : ℝ) (ρ : Fin (dysonDim 𝔽) → ℝ) :
    wishartLimCovEntry 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ ρ 1 1 =
      (c₂ - 1) * θ * μ₁ * ν₁ * μ₂ * ν₂ := by
  have hemp : Finset.Icc 2 (min 1 1) = ∅ := by simp
  rw [wishartLimCovEntry_def, hemp, Finset.sum_empty, mul_zero, add_zero,
    narayanaWalkWeight_one_one, narayanaWalkWeight_one_one]
  ring

/-- **Section 3 (`p₁ = p₂ = 1` contour decomposition)**: decomposes into the main logarithmic term
`2 c₁² β⁻¹ θ μ₁ ν₁ μ₂ ν₂` plus the error term `(c₂ - 1 - 2 β⁻¹ c₁²) θ μ₁ ν₁ μ₂ ν₂`, summing to
`(c₂ - 1) θ μ₁ ν₁ μ₂ ν₂`. -/
theorem wishartContourCovEntry_one_one (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    {μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ} (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁)
    (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂) (hθ : 0 < θ)
    (hc : c₁ ^ 2 * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1) :
    wishartContourCovEntry (dysonDim 𝔽 : ℝ) μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ 1 1 =
      2 * c₁ ^ 2 * (dysonDim 𝔽 : ℝ)⁻¹ * θ * μ₁ * ν₁ * μ₂ * ν₂ +
        θ * μ₁ * μ₂ * ν₁ * ν₂ * (c₂ - 1 - 2 * (dysonDim 𝔽 : ℝ)⁻¹ * c₁ ^ 2) ∧
    wishartContourCovEntry (dysonDim 𝔽 : ℝ) μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ 1 1 =
      (c₂ - 1) * θ * μ₁ * ν₁ * μ₂ * ν₂ := by
  have h1 := (wishartLimCovEntry_const_eq_wishartContourCovEntry 𝔽 hμ₁ hν₁ hμ₂ hν₂ hθ.le
    le_rfl le_rfl hc).symm.trans (wishartLimCovEntry_one_one 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ (fun _ ↦ c₁))
  refine ⟨?_, h1⟩
  rw [h1]
  ring

/-- **Mixed `(p₁, p₂) = (1, 2)` closed form**: `2 (c₂ - 1) θ μ₁ ν₁ μ₂ ν₂ (μ₂ + ν₂)`. -/
theorem wishartLimCovEntry_one_two (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (μ₁ ν₁ μ₂ ν₂ θ c₂ : ℝ) (ρ : Fin (dysonDim 𝔽) → ℝ) :
    wishartLimCovEntry 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ ρ 1 2 =
      2 * (c₂ - 1) * θ * μ₁ * ν₁ * μ₂ * ν₂ * (μ₂ + ν₂) := by
  have hemp : Finset.Icc 2 (min 1 2) = ∅ := by simp
  rw [wishartLimCovEntry_def, hemp, Finset.sum_empty, mul_zero, add_zero,
    narayanaWalkWeight_one_one, narayanaWalkWeight_two_one]
  push_cast; ring

/-- **Mixed `(p₁, p₂) = (2, 1)` closed form**: `2 (c₂ - 1) θ μ₁ ν₁ (μ₁ + ν₁) μ₂ ν₂`. -/
theorem wishartLimCovEntry_two_one (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (μ₁ ν₁ μ₂ ν₂ θ c₂ : ℝ) (ρ : Fin (dysonDim 𝔽) → ℝ) :
    wishartLimCovEntry 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ ρ 2 1 =
      2 * (c₂ - 1) * θ * μ₁ * ν₁ * (μ₁ + ν₁) * μ₂ * ν₂ := by
  have hemp : Finset.Icc 2 (min 2 1) = ∅ := by simp
  rw [wishartLimCovEntry_def, hemp, Finset.sum_empty, mul_zero, add_zero,
    narayanaWalkWeight_two_one, narayanaWalkWeight_one_one]
  push_cast; ring

/-- **Section 3 (`p₁ = p₂ = 2` general Narayana form)**: combines the `r = 1` tree-pair term
`4 (c₂ - 1) θ μ₁ ν₁ (μ₁ + ν₁) μ₂ ν₂ (μ₂ + ν₂)` and the `r = 2` shared-4-cycle term
`(4 / β) Ψ₂(ρ) θ² μ₁² ν₁² μ₂² ν₂²`. -/
theorem wishartLimCovEntry_two_two (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    (μ₁ ν₁ μ₂ ν₂ θ c₂ : ℝ) (ρ : Fin (dysonDim 𝔽) → ℝ) :
    wishartLimCovEntry 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ ρ 2 2 =
      4 * (c₂ - 1) * θ * μ₁ * ν₁ * (μ₁ + ν₁) * μ₂ * ν₂ * (μ₂ + ν₂) +
        (4 / (dysonDim 𝔽 : ℝ)) * psiDyson ρ 2 * θ ^ 2 *
          μ₁ ^ 2 * ν₁ ^ 2 * μ₂ ^ 2 * ν₂ ^ 2 := by
  have hIcc : Finset.Icc 2 (min 2 2) = {2} := by rfl
  rw [wishartLimCovEntry_def, hIcc, Finset.sum_singleton,
    narayanaWalkWeight_two_one, narayanaWalkWeight_two_one,
    narayanaWalkWeight_two_two, narayanaWalkWeight_two_two]
  push_cast; ring

/-- **Section 3 (`p₁ = p₂ = 2` isotropic contour form)**: in the isotropic coordinate
cross-covariance regime `ρ u = c₁`, `Ψ₂(c₁) = c₁⁴`, giving both the expanded `(K_log, K_err)`
grouping and the simplified `(c₂ - 1, c₁⁴)` grouping. -/
theorem wishartContourCovEntry_two_two (𝔽 : Type*) [DysonDivisionAlgebra 𝔽]
    {μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ : ℝ} (hμ₁ : 0 < μ₁) (hν₁ : 0 < ν₁)
    (hμ₂ : 0 < μ₂) (hν₂ : 0 < ν₂) (hθ : 0 < θ)
    (hc : c₁ ^ 2 * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1) :
    wishartContourCovEntry (dysonDim 𝔽 : ℝ) μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ 2 2 =
      (2 / (dysonDim 𝔽 : ℝ)) * c₁ ^ 2 * θ * μ₁ * ν₁ * μ₂ * ν₂ *
          (4 * (μ₁ + ν₁) * (μ₂ + ν₂) + 2 * c₁ ^ 2 * θ * μ₁ * ν₁ * μ₂ * ν₂) +
        (c₂ - 1 - 2 / (dysonDim 𝔽 : ℝ) * c₁ ^ 2) * θ * μ₁ * ν₁ * μ₂ * ν₂ *
          (4 * (μ₁ + ν₁) * (μ₂ + ν₂)) ∧
    wishartContourCovEntry (dysonDim 𝔽 : ℝ) μ₁ ν₁ μ₂ ν₂ θ c₁ c₂ 2 2 =
      4 * (c₂ - 1) * θ * μ₁ * ν₁ * (μ₁ + ν₁) * μ₂ * ν₂ * (μ₂ + ν₂) +
        (4 / (dysonDim 𝔽 : ℝ)) * c₁ ^ 4 * θ ^ 2 *
          μ₁ ^ 2 * ν₁ ^ 2 * μ₂ ^ 2 * ν₂ ^ 2 := by
  have h1 := (wishartLimCovEntry_const_eq_wishartContourCovEntry 𝔽 hμ₁ hν₁ hμ₂ hν₂ hθ.le
    (by omega) (by omega) hc).symm.trans
    (wishartLimCovEntry_two_two 𝔽 μ₁ ν₁ μ₂ ν₂ θ c₂ (fun _ ↦ c₁))
  rw [psiDyson_const (𝔽 := 𝔽) c₁ (by omega), show 2 * 2 = 4 by rfl] at h1
  refine ⟨?_, h1⟩
  rw [h1]
  ring

end SmallDegreeClosedForms

/-! ### Section 3 Ornstein–Uhlenbeck Benchmarks and Errata Verification -/

section NumericalBenchmarks

/-- **Section 3 real Ornstein–Uhlenbeck cross-moment check**: for a real (`β = 1`) stationary
Ornstein–Uhlenbeck entry array `dysonOUArray ℝ (fun _ ↦ γ) s` at times `s 0 ≤ s 1` with
`exp(-γ |s 0 - s 1|) = 1 / 2`, the coordinate cross-covariance is `1 / 2` and the fourth-moment
cross-covariance is `1 + 2 * (1 / 2)^2 = 3 / 2`. -/
theorem dysonOU_real_fourth_cross_moment {γ : ℝ} (hγ : 0 ≤ γ) {s : Fin 2 → ℝ} (hs : Monotone s)
    (hc₁ : Real.exp (-γ * |s 0 - s 1|) = 1 / 2) :
    HasDysonCrossCovariances (dysonOUArray ℝ (fun _ ↦ γ) s) (dysonOUMeasure ℝ 2)
      (fun i j ↦ if i = j then 3 else 3 / 2)
      (fun i j _ ↦ if i = j then 1 else 1 / 2) := by
  have hcov := hasDysonCrossCovariances_dysonOUArray ℝ (θ := fun _ ↦ γ) (fun _ ↦ hγ) hs
  have hρ_eq : (fun i j (_ : Fin (dysonDim ℝ)) ↦ Real.exp (-γ * |s i - s j|)) =
      fun i j _ ↦ if i = j then 1 else 1 / 2 := by
    ext i j _
    fin_cases i <;> fin_cases j
    · simp
    · simpa using hc₁
    · rw [abs_sub_comm]; simpa using hc₁
    · simp
  have hc₂_eq :
      (fun i j : Fin 2 ↦ 1 + (2 / (dysonDim ℝ : ℝ) ^ 2) *
        ∑ u : Fin (dysonDim ℝ), Real.exp (-γ * |s i - s j|) ^ 2) =
      fun i j ↦ if i = j then 3 else 3 / 2 := by
    ext i j
    have hdim1 : dysonDim ℝ = 1 := dysonDim_real
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, hdim1]
    fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · norm_num
    · rw [hc₁]; norm_num
    · rw [abs_sub_comm, hc₁]; norm_num
    · norm_num
  simpa only [hρ_eq, hc₂_eq] using hcov

/-- **Section 3 first numerical benchmark (`p₁ = p₂ = 1`, `Wishart.tex` line 99)**: for real
Ornstein–Uhlenbeck entries with `c₁ = 1 / 2`, `c₂ = 3 / 2`, `(μ₁, ν₁, μ₂, ν₂) = (4, 2, 1, 1)`, and
overlap `(m_{12}, n_{12}) = (1, 1)` (`θ = 1 / 8`), the limiting covariance equals `1 / 2`
(compared to the paper's `L = 400` Monte Carlo estimate `0.51310`). -/
theorem wishartLimCovEntry_one_one_example :
    let μ₁ : ℝ := 4
    let ν₁ : ℝ := 2
    let μ₂ : ℝ := 1
    let ν₂ : ℝ := 1
    let θ : ℝ := (1 * 1) / (μ₁ * ν₁ * μ₂ * ν₂)
    θ = 1 / 8 ∧
    wishartLimCovEntry ℝ μ₁ ν₁ μ₂ ν₂ θ (3 / 2) (fun _ ↦ 1 / 2) 1 1 = 1 / 2 ∧
    wishartContourCovEntry (dysonDim ℝ : ℝ) μ₁ ν₁ μ₂ ν₂ θ (1 / 2) (3 / 2) 1 1 = 1 / 2 := by
  intro μ₁ ν₁ μ₂ ν₂ θ
  have hθ : θ = 1 / 8 := by norm_num [θ, μ₁, ν₁, μ₂, ν₂]
  have hlim : wishartLimCovEntry ℝ μ₁ ν₁ μ₂ ν₂ θ (3 / 2) (fun _ ↦ 1 / 2) 1 1 = 1 / 2 := by
    rw [wishartLimCovEntry_one_one, hθ]; norm_num [μ₁, ν₁, μ₂, ν₂]
  have hcont :
      wishartContourCovEntry (dysonDim ℝ : ℝ) μ₁ ν₁ μ₂ ν₂ θ (1 / 2) (3 / 2) 1 1 = 1 / 2 := by
    have hbd : (1 / 2 : ℝ) ^ 2 * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂) ≤ 1 := by
      have hs8 : Real.sqrt (μ₁ * ν₁) ≤ 3 := by
        rw [Real.sqrt_le_left (by norm_num)]; norm_num [μ₁, ν₁]
      have hs1 : Real.sqrt (μ₂ * ν₂) = 1 := by norm_num [μ₂, ν₂]
      calc (1 / 2 : ℝ) ^ 2 * θ * Real.sqrt (μ₁ * ν₁) * Real.sqrt (μ₂ * ν₂)
          = (1 / 32 : ℝ) * Real.sqrt (μ₁ * ν₁) := by rw [hθ, hs1]; ring
        _ ≤ (1 / 32 : ℝ) * 3 := by gcongr
        _ ≤ 1 := by norm_num
    rw [← wishartLimCovEntry_const_eq_wishartContourCovEntry ℝ
      (by norm_num [μ₁]) (by norm_num [ν₁]) (by norm_num [μ₂]) (by norm_num [ν₂])
      (by rw [hθ]; norm_num) le_rfl le_rfl hbd]
    exact hlim
  exact ⟨hθ, hlim, hcont⟩

/-- **Section 3 second numerical benchmark (`p₁ = p₂ = 2`, `Wishart.tex` lines 99–105)**:
for real Ornstein–Uhlenbeck entries (`β = 1`, `c₁ = 1 / 2`, `c₂ = 3 / 2`) on
`(μ₁, ν₁, μ₂, ν₂) = (5, 2, 3, 1)`:
1. Under top-left submatrix inclusion `(m_{12}, n_{12}) = (3, 1)`, the overlap ratio is
   `θ = 3 / 30 = 1 / 10`, and the exact limiting covariance is `681 / 4 = 170.25` (whereas
   evaluating the paper's literal un-squared `c₁` display in lines 101–103 at `θ = 1 / 10` yields
   `354 - 168 = 186`).
2. Under `(m_{12}, n_{12}) = (1, 1)`, the overlap ratio is `θ = 1 / 30`, and the exact limiting
   covariance is `225 / 4 = 56.25`. -/
theorem wishartLimCovEntry_two_two_example :
    let μ₁ : ℝ := 5
    let ν₁ : ℝ := 2
    let μ₂ : ℝ := 3
    let ν₂ : ℝ := 1
    let c₁ : ℝ := 1 / 2
    let c₂ : ℝ := 3 / 2
    let θ_topLeft : ℝ := (min μ₁ μ₂ * min ν₁ ν₂) / (μ₁ * ν₁ * μ₂ * ν₂)
    let θ_unit : ℝ := (1 * 1) / (μ₁ * ν₁ * μ₂ * ν₂)
    θ_topLeft = 1 / 10 ∧
    wishartLimCovEntry ℝ μ₁ ν₁ μ₂ ν₂ θ_topLeft c₂ (fun _ ↦ c₁) 2 2 = 681 / 4 ∧
    (2 * c₁ * θ_topLeft * μ₁ * ν₁ * μ₂ * ν₂ *
        (4 * (μ₁ + ν₁) * (μ₂ + ν₂) + 2 * θ_topLeft * μ₁ * ν₁ * μ₂ * ν₂) +
      (c₂ - 1 - 2 * c₁) * θ_topLeft * μ₁ * ν₁ * μ₂ * ν₂ *
        (4 * (μ₁ + ν₁) * (μ₂ + ν₂)) = 186) ∧
    θ_unit = 1 / 30 ∧
    wishartLimCovEntry ℝ μ₁ ν₁ μ₂ ν₂ θ_unit c₂ (fun _ ↦ c₁) 2 2 = 225 / 4 := by
  intro μ₁ ν₁ μ₂ ν₂ c₁ c₂ θ_topLeft θ_unit
  have hθ1 : θ_topLeft = 1 / 10 := by
    dsimp [θ_topLeft, μ₁, ν₁, μ₂, ν₂]
    rw [min_eq_right (by norm_num), min_eq_right (by norm_num)]
    norm_num
  have hθ2 : θ_unit = 1 / 30 := by norm_num [θ_unit, μ₁, ν₁, μ₂, ν₂]
  have hdim : (dysonDim ℝ : ℝ) = 1 := by exact_mod_cast dysonDim_real
  have hpsi : psiDyson (𝔽 := ℝ) (fun _ ↦ c₁) 2 = (1 / 2 : ℝ) ^ 4 :=
    psiDyson_const (𝔽 := ℝ) c₁ (by omega)
  refine ⟨hθ1, ?_, ?_, hθ2, ?_⟩
  · rw [wishartLimCovEntry_two_two, hdim, hpsi, hθ1]
    norm_num [μ₁, ν₁, μ₂, ν₂, c₂]
  · rw [hθ1]
    norm_num [μ₁, ν₁, μ₂, ν₂, c₁, c₂]
  · rw [wishartLimCovEntry_two_two, hdim, hpsi, hθ2]
    norm_num [μ₁, ν₁, μ₂, ν₂, c₂]

end NumericalBenchmarks

end Papers.arxiv_2112_13728
