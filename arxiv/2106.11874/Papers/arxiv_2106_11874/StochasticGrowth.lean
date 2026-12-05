module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Pirjol, "Growth rate of a stochastic
   growth process driven by an exponential Ornstein-Uhlenbeck process", arXiv:2106.11874 (v1),
   https://arxiv.org/abs/2106.11874, DOI: https://doi.org/10.1063/5.0065342. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Diffusion.StationaryOrnsteinUhlenbeck
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance

/-!
# Stochastic Growth Process and Lattice Gas Representation

Formalizes the discrete-time stochastic growth process
$x_{i+1} = (1 + \mu_i) x_i$ with $\mu_i = \rho \exp(Z_{t_i} - \frac{1}{2}\mathrm{Var}(Z_{t_i}))$
and $x_0 = 1$, its exact lattice-gas grand partition function expansion for general mean-zero
Gaussian drivers, and the canonical stationary and zero-initialized Ornstein–Uhlenbeck drivers.

## Main declarations

* `Papers.arxiv_2106_11874.growthProcess`, `growthProcess_eq_prod`
* `Papers.arxiv_2106_11874.ouMultiplier`, `ouGrowthProcess`
* `Papers.arxiv_2106_11874.hasGaussianLaw_finset_sum_mul`,
  `Papers.arxiv_2106_11874.integrable_exp_finset_sum_mul`,
  `Papers.arxiv_2106_11874.integral_exp_finset_sum_mul`
* `Papers.arxiv_2106_11874.integral_ouGrowthProcess_eq_powerset`,
  `Papers.arxiv_2106_11874.integral_ouGrowthProcess_eq_powersetCard`
* `Papers.arxiv_2106_11874.stationaryOU1D`, `stationaryOU1DMeasure`,
  `isGaussianProcess_stationaryOU1D`, `integral_stationaryOU1D`,
  `covariance_stationaryOU1D`, `variance_stationaryOU1D`
* `Papers.arxiv_2106_11874.zeroInitOU1D`, `isGaussianProcess_zeroInitOU1D`,
  `integral_zeroInitOU1D`, `covariance_zeroInitOU1D`, `variance_zeroInitOU1D`

## Source correspondence

* `paper.tex` (`arXiv:2106.11874v1`):
  - Section 1.1 (``, ``, ``, ``)
  - Section 2 (``, ``, ``)
  - Appendix A (``)

## Formalization Notes

* Equation `(sumrho)` (`paper.tex:199-203`) writes $\sum_{k=0}^{n-1} \rho^k Z_k(n)$ and states
  degree $n - 1$, whereas $M_n = \mathbb{E}[\prod_{i=0}^{n-1} (1 + \mu_i)]$ has $n$ factors and
  sums $k = 0, \dots, n$ (see `integral_ouGrowthProcess_eq_powersetCard`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal

namespace Papers.arxiv_2106_11874

section GrowthProcess

variable {Ω : Type*}

/-- Discrete-time stochastic growth process `x_{n+1} = (1 + μ_n) * x_n` initialized at
`x_0 = 1`. -/
def growthProcess (μ : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | 0, _ => 1
  | n + 1, ω => (1 + μ n ω) * growthProcess μ n ω

@[simp]
theorem growthProcess_zero (μ : ℕ → Ω → ℝ) (ω : Ω) : growthProcess μ 0 ω = 1 := by
  conv_lhs => unfold growthProcess

@[simp]
theorem growthProcess_succ (μ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    growthProcess μ (n + 1) ω = (1 + μ n ω) * growthProcess μ n ω := by
  conv_lhs => unfold growthProcess

/-- Closed-form product representation `x_n = ∏_{i < n} (1 + μ_i)` of `growthProcess`. -/
theorem growthProcess_eq_prod (μ : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    growthProcess μ n ω = ∏ i ∈ range n, (1 + μ i ω) := by
  induction n with
  | zero => simp
  | succ n ih => rw [growthProcess_succ, prod_range_succ, ih, mul_comm]

section OUProcess

variable [MeasurableSpace Ω]

/-- Exponential growth multiplier `μ_i = ρ * exp (Z (i * τ) - Var[Z (i * τ); P] / 2)`. -/
def ouMultiplier (ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) (i : ℕ)
    (ω : Ω) : ℝ :=
  ρ * Real.exp (Z ((i : ℝ≥0) * τ) ω - Var[Z ((i : ℝ≥0) * τ); P] / 2)

theorem ouMultiplier_def (ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) (i : ℕ) :
    ouMultiplier ρ Z P τ i =
      fun ω ↦ ρ * Real.exp (Z ((i : ℝ≥0) * τ) ω - Var[Z ((i : ℝ≥0) * τ); P] / 2) := by
  unfold ouMultiplier
  rfl

@[simp]
theorem ouMultiplier_apply (ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) (i : ℕ)
    (ω : Ω) :
    ouMultiplier ρ Z P τ i ω =
      ρ * Real.exp (Z ((i : ℝ≥0) * τ) ω - Var[Z ((i : ℝ≥0) * τ); P] / 2) := by
  unfold ouMultiplier
  rfl

/-- The stochastic growth process driven by `Z` sampled on the uniform grid `t_i = i * τ`. -/
def ouGrowthProcess (ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) : ℕ → Ω → ℝ :=
  growthProcess (ouMultiplier ρ Z P τ)

theorem ouGrowthProcess_def (ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) :
    ouGrowthProcess ρ Z P τ = growthProcess (ouMultiplier ρ Z P τ) := by
  unfold ouGrowthProcess
  rfl

@[simp]
theorem ouGrowthProcess_apply (ρ : ℝ) (Z : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (τ : ℝ≥0) (n : ℕ)
    (ω : Ω) :
    ouGrowthProcess ρ Z P τ n ω = ∏ i ∈ range n, (1 + ouMultiplier ρ Z P τ i ω) := by
  rw [ouGrowthProcess_def, growthProcess_eq_prod]

end OUProcess

end GrowthProcess

section GaussianExpectation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Any finite linear combination of evaluations of a real Gaussian process has a Gaussian
law. -/
theorem hasGaussianLaw_finset_sum_mul {Z : ℝ≥0 → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (u : Finset ℕ) (w : ℕ → ℝ) (t : ℕ → ℝ≥0) :
    HasGaussianLaw (fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω) P := by
  classical
  let S : Finset ℝ≥0 := u.image t
  let L : (S → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ i ∈ u.attach, w i.1 * x ⟨t i.1, mem_image_of_mem t i.2⟩
      map_add' := fun x y ↦ by simp [mul_add, sum_add_distrib]
      map_smul' := fun c x ↦ by simp [mul_sum, mul_left_comm] }
  have hcomp : (fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω) =
      L ∘ (fun ω ↦ S.restrict (Z · ω)) := by
    ext ω
    simp only [Function.comp_apply, ContinuousLinearMap.coe_mk', LinearMap.coe_mk,
      AddHom.coe_mk, Finset.restrict_def, L]
    exact (Finset.sum_attach u (fun i ↦ w i * Z (t i) ω)).symm
  rw [hcomp]
  exact (hZ.hasGaussianLaw S).map L

/-- Exponential moments of finite linear combinations of a Gaussian process are integrable. -/
theorem integrable_exp_finset_sum_mul {Z : ℝ≥0 → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (u : Finset ℕ) (w : ℕ → ℝ) (t : ℕ → ℝ≥0) :
    Integrable (fun ω ↦ Real.exp (∑ i ∈ u, w i * Z (t i) ω)) P := by
  have hW : HasGaussianLaw (fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω) P :=
    hasGaussianLaw_finset_sum_mul hZ u w t
  have := hW.isProbabilityMeasure
  have hlaw : HasLaw (fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω)
      (gaussianReal P[fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω]
        Var[fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω; P].toNNReal) P :=
    ⟨hW.aemeasurable, hW.map_eq_gaussianReal⟩
  have hmgf := mgf_gaussianReal hlaw 1
  have hpos : 0 < mgf (fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω) P 1 := by
    rw [hmgf]
    exact Real.exp_pos _
  simpa [mgf] using (mgf_pos_iff (X := fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω) (μ := P)
    (t := 1)).mp hpos

/-- Exact exponential moment of a finite linear combination of a mean-zero Gaussian process. -/
theorem integral_exp_finset_sum_mul {Z : ℝ≥0 → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ s, P[Z s] = 0) (u : Finset ℕ) (w : ℕ → ℝ) (t : ℕ → ℝ≥0) :
    ∫ ω, Real.exp (∑ i ∈ u, w i * Z (t i) ω) ∂P =
      Real.exp ((1 / 2 : ℝ) * ∑ i ∈ u, ∑ j ∈ u, w i * w j * cov[Z (t i), Z (t j); P]) := by
  have hW : HasGaussianLaw (fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω) P :=
    hasGaussianLaw_finset_sum_mul hZ u w t
  have := hW.isProbabilityMeasure
  have hmem : ∀ i ∈ u, MemLp (fun ω ↦ w i * Z (t i) ω) 2 P := fun i _ ↦
    ((hZ.hasGaussianLaw_eval (t i)).memLp_two).const_mul (w i)
  have hint : P[fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω] = 0 := by
    rw [integral_finsetSum u (fun i hi ↦ (hmem i hi).integrable one_le_two)]
    exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hmean (t i), mul_zero]
  have hvar : Var[fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω; P] =
      ∑ i ∈ u, ∑ j ∈ u, w i * w j * cov[Z (t i), Z (t j); P] := by
    rw [← covariance_self hW.aemeasurable, covariance_fun_sum_fun_sum' hmem hmem]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [covariance_const_mul_left, covariance_const_mul_right]
    ring
  have hlaw : HasLaw (fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω)
      (gaussianReal 0 Var[fun ω ↦ ∑ i ∈ u, w i * Z (t i) ω; P].toNNReal) P := by
    refine ⟨hW.aemeasurable, ?_⟩
    simpa [hint] using hW.map_eq_gaussianReal
  have hmgf := mgf_gaussianReal hlaw 1
  simp only [mgf, one_mul, zero_add, one_pow, mul_one,
    Real.coe_toNNReal _ (variance_nonneg _ _)] at hmgf
  rw [hmgf, hvar]
  ring_nf

private lemma sum_offDiag_cov_eq {Z : ℝ≥0 → Ω → ℝ} {t : ℕ → ℝ≥0}
    (hZ : IsGaussianProcess Z P) (u : Finset ℕ) :
    (1 / 2 : ℝ) * ∑ i ∈ u, ∑ j ∈ u, cov[Z (t i), Z (t j); P] -
        (1 / 2 : ℝ) * ∑ i ∈ u, Var[Z (t i); P] =
      ∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z (t i), Z (t j); P] := by
  have hsplit : ∑ i ∈ u, ∑ j ∈ u, cov[Z (t i), Z (t j); P] =
      (∑ i ∈ u, Var[Z (t i); P]) +
        (∑ i ∈ u, ∑ j ∈ u with i ≠ j, cov[Z (t i), Z (t j); P]) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.add_sum_erase u (fun j ↦ cov[Z (t i), Z (t j); P]) hi,
      covariance_self (hZ.aemeasurable (t i))]
    congr 1
    refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
    ext j
    simp [Finset.mem_erase, Finset.mem_filter, ne_comm, and_comm]
  have hsym : ∑ i ∈ u, ∑ j ∈ u with i ≠ j, cov[Z (t i), Z (t j); P] =
      2 * ∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z (t i), Z (t j); P] := by
    have hsplit_lt : ∀ i,
        (∑ j ∈ u with i ≠ j, cov[Z (t i), Z (t j); P]) =
          (∑ j ∈ u with i < j, cov[Z (t i), Z (t j); P]) +
            (∑ j ∈ u with j < i, cov[Z (t i), Z (t j); P]) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not (u.filter (fun j ↦ i ≠ j)) (fun j ↦ i < j)]
      congr 1
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext j
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨⟨hj, _⟩, hij⟩ ↦ ⟨hj, hij⟩, fun ⟨hj, hij⟩ ↦ ⟨⟨hj, hij.ne⟩, hij⟩⟩
      · refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
        ext j
        simp only [Finset.mem_filter, not_lt]
        exact ⟨fun ⟨⟨hj, hne⟩, hji⟩ ↦ ⟨hj, lt_of_le_of_ne hji hne.symm⟩,
          fun ⟨hj, hji⟩ ↦ ⟨⟨hj, hji.ne'⟩, hji.le⟩⟩
    simp_rw [hsplit_lt, Finset.sum_add_distrib]
    have hswap : (∑ i ∈ u, ∑ j ∈ u with j < i, cov[Z (t i), Z (t j); P]) =
        ∑ i ∈ u, ∑ j ∈ u with i < j, cov[Z (t i), Z (t j); P] := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hij : i < j <;> simp [hij, covariance_comm]
    rw [hswap, two_mul]
  rw [hsplit, hsym]
  ring

/-- Lattice-gas powerset expansion of the expected growth process `M_n = E[x_n]` for any
mean-zero Gaussian process `Z` sampled on the grid `t_i = i * τ`. -/
theorem integral_ouGrowthProcess_eq_powerset {Z : ℝ≥0 → Ω → ℝ} (hZ : IsGaussianProcess Z P)
    (hmean : ∀ s, P[Z s] = 0) (ρ : ℝ) (τ : ℝ≥0) (n : ℕ) :
    ∫ ω, ouGrowthProcess ρ Z P τ n ω ∂P =
      ∑ u ∈ (range n).powerset, ρ ^ u.card *
        Real.exp (∑ i ∈ u, ∑ j ∈ u with i < j,
          cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P]) := by
  have hprod : (fun ω ↦ ouGrowthProcess ρ Z P τ n ω) =
      fun ω ↦ ∑ u ∈ (range n).powerset, ρ ^ u.card *
        Real.exp (-((1 / 2 : ℝ) * ∑ i ∈ u, Var[Z ((i : ℝ≥0) * τ); P])) *
        Real.exp (∑ i ∈ u, Z ((i : ℝ≥0) * τ) ω) := by
    ext ω
    rw [ouGrowthProcess_apply, Finset.prod_one_add]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [ouMultiplier_apply, Finset.prod_mul_distrib, Finset.prod_const, ← Real.exp_sum]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    simp only [sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_div]
    ring
  have hint_u : ∀ u ∈ (range n).powerset,
      Integrable (fun ω ↦ ρ ^ u.card *
        Real.exp (-((1 / 2 : ℝ) * ∑ i ∈ u, Var[Z ((i : ℝ≥0) * τ); P])) *
        Real.exp (∑ i ∈ u, Z ((i : ℝ≥0) * τ) ω)) P := fun u _ ↦ by
    simpa only [one_mul] using (integrable_exp_finset_sum_mul hZ u (fun _ ↦ 1)
      (fun i ↦ (i : ℝ≥0) * τ)).const_mul _
  rw [hprod, integral_finsetSum _ hint_u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hexp := integral_exp_finset_sum_mul hZ hmean u (fun _ ↦ 1) (fun i ↦ (i : ℝ≥0) * τ)
  simp only [one_mul] at hexp
  rw [integral_const_mul, hexp, mul_assoc, ← Real.exp_add]
  congr 2
  have hcov := sum_offDiag_cov_eq (t := fun i ↦ (i : ℝ≥0) * τ) hZ u
  linarith

private lemma sum_powerset_eq_sum_powersetCard {α : Type*}
    (s : Finset α) (f : Finset α → ℝ) :
    ∑ u ∈ s.powerset, f u = ∑ k ∈ range (s.card + 1), ∑ u ∈ s.powersetCard k, f u := by
  classical
  symm
  calc ∑ k ∈ range (s.card + 1), ∑ u ∈ s.powersetCard k, f u
      = ∑ k ∈ range (s.card + 1), ∑ u ∈ s.powerset with u.card = k, f u := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.powersetCard_eq_filter]
    _ = ∑ u ∈ s.powerset, f u := by
        refine Finset.sum_fiberwise_of_maps_to (fun u hu ↦ ?_) f
        exact Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hu)))

/-- Lattice-gas grand canonical partition function formula `M_n = ∑_{k=0}^n ρ^k Z_k(n)`
grouping `integral_ouGrowthProcess_eq_powerset` by particle count `k = #S` (`0 ≤ k ≤ n`). -/
theorem integral_ouGrowthProcess_eq_powersetCard {Z : ℝ≥0 → Ω → ℝ}
    (hZ : IsGaussianProcess Z P) (hmean : ∀ s, P[Z s] = 0) (ρ : ℝ) (τ : ℝ≥0) (n : ℕ) :
    ∫ ω, ouGrowthProcess ρ Z P τ n ω ∂P =
      ∑ k ∈ range (n + 1), ρ ^ k * ∑ u ∈ (range n).powersetCard k,
        Real.exp (∑ i ∈ u, ∑ j ∈ u with i < j,
          cov[Z ((i : ℝ≥0) * τ), Z ((j : ℝ≥0) * τ); P]) := by
  rw [integral_ouGrowthProcess_eq_powerset hZ hmean ρ τ n,
    sum_powerset_eq_sum_powersetCard, Finset.card_range]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  rw [(Finset.mem_powersetCard.mp hu).2]

end GaussianExpectation

section CanonicalDrivers

/-- Canonical stationary mean-zero one-dimensional Ornstein–Uhlenbeck process on
`stationaryOU2DSpace` with mean-reversion rate `γ` and volatility `σ`. -/
def stationaryOU1D (γ σ : ℝ) (t : ℝ≥0) (ω : stationaryOU2DSpace) : ℝ :=
  (stationaryIndependentOU2D γ γ (σ ^ 2) (σ ^ 2) ω t).1

/-- Canonical stationary probability measure on `stationaryOU2DSpace` for parameters `γ, σ`. -/
def stationaryOU1DMeasure (γ σ : ℝ) : Measure stationaryOU2DSpace :=
  stationaryOU2DMeasure γ γ (σ ^ 2) (σ ^ 2)

theorem stationaryOU1D_def (γ σ : ℝ) :
    stationaryOU1D γ σ =
      fun t ω ↦ (stationaryIndependentOU2D γ γ (σ ^ 2) (σ ^ 2) ω t).1 := by
  unfold stationaryOU1D
  rfl

@[simp]
theorem stationaryOU1D_apply (γ σ : ℝ) (t : ℝ≥0) (ω : stationaryOU2DSpace) :
    stationaryOU1D γ σ t ω = (stationaryIndependentOU2D γ γ (σ ^ 2) (σ ^ 2) ω t).1 := by
  unfold stationaryOU1D
  rfl

theorem stationaryOU1DMeasure_def (γ σ : ℝ) :
    stationaryOU1DMeasure γ σ = stationaryOU2DMeasure γ γ (σ ^ 2) (σ ^ 2) := by
  unfold stationaryOU1DMeasure
  rfl

instance instIsProbabilityMeasure_stationaryOU1DMeasure (γ σ : ℝ) :
    IsProbabilityMeasure (stationaryOU1DMeasure γ σ) := by
  rw [stationaryOU1DMeasure_def]
  infer_instance

private lemma stationaryOU1D_decomp (γ σ : ℝ) (t : ℝ≥0) (ω : stationaryOU2DSpace) :
    stationaryOU1D γ σ t ω =
      Real.exp (-γ * (t : ℝ)) * ω.1.1 +
        ornsteinUhlenbeckPathwise γ 0 |σ| 0 gluedWienerProcess t ω.2.1 := by
  rw [stationaryOU1D_apply, stationaryIndependentOU2D_apply]
  have h1 := ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise γ |σ| ω.1.1
    (continuous_gluedWienerProcess ω.2.1) (gluedWienerProcess_zero ω.2.1) t
  have hsq : Real.sqrt (σ ^ 2) = |σ| := Real.sqrt_sq_eq_abs σ
  change ouDuhamelMap γ (ω.1.1, scaledWienerPath (σ ^ 2) ω.2.1) t = _
  have hpath : scaledWienerPath (σ ^ 2) ω.2.1 =
      ⟨fun u ↦ |σ| * gluedWienerProcess u ω.2.1,
        continuous_const.mul (continuous_gluedWienerProcess ω.2.1)⟩ := by
    ext u
    simp [scaledWienerPath_apply, hsq]
  rw [hpath, h1]
  simp [ornsteinUhlenbeckPathwise_apply, gluedWienerProcess_zero]
  ring

private lemma measurable_ornsteinUhlenbeckPathwise_glued (γ σ : ℝ) (t : ℝ≥0) :
    Measurable fun w : ℕ → C(unitInterval, ℝ) ↦
      ornsteinUhlenbeckPathwise γ 0 |σ| 0 gluedWienerProcess t w := by
  have heq :
      (fun w ↦ ornsteinUhlenbeckPathwise γ 0 |σ| 0 gluedWienerProcess t w) =
        fun w ↦ ouDuhamelMap γ (0, scaledWienerPath (σ ^ 2) w) t := by
    ext w
    have h1 := ouDuhamelMap_smul_eq_ornsteinUhlenbeckPathwise γ |σ| 0
      (continuous_gluedWienerProcess w) (gluedWienerProcess_zero w) t
    have hpath : scaledWienerPath (σ ^ 2) w =
        ⟨fun u ↦ |σ| * gluedWienerProcess u w,
          continuous_const.mul (continuous_gluedWienerProcess w)⟩ := by
      ext u
      simp [scaledWienerPath_apply, Real.sqrt_sq_eq_abs]
    rw [hpath, h1]
  rw [heq]
  exact (ContinuousMap.measurable_eval t).comp ((continuous_ouDuhamelMap γ).measurable.comp
    (measurable_const.prodMk (measurable_scaledWienerPath (σ ^ 2))))

private lemma measurable_stationaryOU1D (γ σ : ℝ) (t : ℝ≥0) :
    Measurable (stationaryOU1D γ σ t) :=
  measurable_fst.comp
    ((ContinuousMap.measurable_eval t).comp
      (measurable_stationaryIndependentOU2D γ γ (σ ^ 2) (σ ^ 2)))

private lemma hasLaw_stationaryOU1D_init (γ σ : ℝ) :
    HasLaw (fun ω : stationaryOU2DSpace ↦ ω.1.1)
      (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ))))
      (stationaryOU1DMeasure γ σ) := by
  have h1 : MeasurePreserving (Prod.fst : stationaryOU2DSpace → ℝ × ℝ)
      (stationaryOU1DMeasure γ σ)
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))).prod
        (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ))))) :=
    measurePreserving_fst
  have h2 : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
      ((gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))).prod
        (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))))
      (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))) :=
    measurePreserving_fst
  exact (h2.comp h1).hasLaw

private lemma measurePreserving_wiener_fst (γ σ : ℝ) :
    MeasurePreserving (fun ω : stationaryOU2DSpace ↦ ω.2.1)
      (stationaryOU1DMeasure γ σ) stdWienerInfinitePi := by
  have h1 : MeasurePreserving (Prod.snd : stationaryOU2DSpace →
      (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)))
      (stationaryOU1DMeasure γ σ) (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
    measurePreserving_snd
  have h2 : MeasurePreserving (Prod.fst : (ℕ → C(unitInterval, ℝ)) ×
      (ℕ → C(unitInterval, ℝ)) → ℕ → C(unitInterval, ℝ))
      (stdWienerInfinitePi.prod stdWienerInfinitePi) stdWienerInfinitePi :=
    measurePreserving_fst
  exact h2.comp h1

private lemma indepFun_init_wiener_fst (γ σ : ℝ) :
    IndepFun (fun ω : stationaryOU2DSpace ↦ ω.1.1)
      (fun ω : stationaryOU2DSpace ↦ ω.2.1) (stationaryOU1DMeasure γ σ) := by
  have hind : IndepFun (Prod.fst : stationaryOU2DSpace → ℝ × ℝ)
      (Prod.snd : stationaryOU2DSpace →
        (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)))
      (stationaryOU1DMeasure γ σ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
      measurable_snd.aemeasurable]
    rw [stationaryOU1DMeasure_def]
    have hmp1 : MeasurePreserving (Prod.fst : stationaryOU2DSpace → ℝ × ℝ)
        (stationaryOU2DMeasure γ γ (σ ^ 2) (σ ^ 2))
        ((gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))).prod
          (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ))))) :=
      measurePreserving_fst
    have hmp2 : MeasurePreserving (Prod.snd : stationaryOU2DSpace →
          (ℕ → C(unitInterval, ℝ)) × (ℕ → C(unitInterval, ℝ)))
        (stationaryOU2DMeasure γ γ (σ ^ 2) (σ ^ 2))
        (stdWienerInfinitePi.prod stdWienerInfinitePi) :=
      measurePreserving_snd
    rw [hmp1.map_eq, hmp2.map_eq]
    change Measure.map id _ = _
    rw [Measure.map_id]
    rfl
  exact hind.comp measurable_fst measurable_fst

/-- The canonical stationary 1D OU process `stationaryOU1D γ σ` is a Mathlib
`IsGaussianProcess`. -/
theorem isGaussianProcess_stationaryOU1D (γ σ : ℝ) :
    IsGaussianProcess (stationaryOU1D γ σ) (stationaryOU1DMeasure γ σ) where
  hasGaussianLaw I := by
    let X : stationaryOU2DSpace → (I → ℝ) := fun ω ↦ I.restrict (stationaryOU1D γ σ · ω)
    have hX_meas : AEMeasurable X (stationaryOU1DMeasure γ σ) :=
      AEMeasurable.of_eval fun i ↦ (measurable_stationaryOU1D γ σ i.1).aemeasurable
    refine ⟨hX_meas, isGaussian_of_map_eq_gaussianReal fun L ↦ ?_⟩
    let c : I → ℝ := fun i ↦ L (Pi.single i 1)
    have hL_eq (x : I → ℝ) : L x = ∑ i : I, c i * x i := by
      have hx : x = ∑ i : I, x i • Pi.single i (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hx, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let a₀ : ℝ := ∑ i : I, c i * Real.exp (-γ * (i.1 : ℝ))
    let A : stationaryOU2DSpace → ℝ := fun ω ↦ a₀ * ω.1.1
    let gW : (ℕ → C(unitInterval, ℝ)) → ℝ :=
      fun w ↦ ∑ i : I, c i * ornsteinUhlenbeckPathwise γ 0 |σ| 0 gluedWienerProcess i.1 w
    let B : stationaryOU2DSpace → ℝ := fun ω ↦ gW ω.2.1
    have hB_ou : IsGaussianProcess (ornsteinUhlenbeckPathwise γ 0 |σ| 0 gluedWienerProcess)
        stdWienerInfinitePi :=
      isBrownianReal_gluedWienerProcess.isGaussianProcess_ornsteinUhlenbeckPathwise γ 0 |σ| 0
    have hgW_meas : Measurable gW :=
      Finset.measurable_sum _ fun i _ ↦
        measurable_const.mul (measurable_ornsteinUhlenbeckPathwise_glued γ σ i.1)
    have hgW_gauss : HasGaussianLaw gW stdWienerInfinitePi := by
      let L' : (I → ℝ) →L[ℝ] ℝ :=
        { toFun := fun x ↦ ∑ i : I, c i * x i
          map_add' := fun x y ↦ by simp [mul_add, sum_add_distrib]
          map_smul' := fun r x ↦ by simp [mul_sum, mul_left_comm] }
      change HasGaussianLaw (L' ∘ fun w ↦ I.restrict
        (ornsteinUhlenbeckPathwise γ 0 |σ| 0 gluedWienerProcess · w)) stdWienerInfinitePi
      exact (hB_ou.hasGaussianLaw I).map L'
    have hA_law : HasLaw A (gaussianReal (a₀ * 0)
        (NNReal.mk (a₀ ^ 2) (sq_nonneg _) * Real.toNNReal (σ ^ 2 / (2 * γ))))
        (stationaryOU1DMeasure γ σ) :=
      gaussianReal_const_mul (hasLaw_stationaryOU1D_init γ σ) a₀
    have hmp := measurePreserving_wiener_fst γ σ
    have hB_law : HasLaw B
        (gaussianReal stdWienerInfinitePi[gW] Var[gW; stdWienerInfinitePi].toNNReal)
        (stationaryOU1DMeasure γ σ) := by
      refine ⟨hgW_meas.comp hmp.measurable |>.aemeasurable, ?_⟩
      change (stationaryOU1DMeasure γ σ).map (gW ∘ fun ω ↦ ω.2.1) = _
      rw [← Measure.map_map hgW_meas hmp.measurable, hmp.map_eq, hgW_gauss.map_eq_gaussianReal]
    have hind : IndepFun A B (stationaryOU1DMeasure γ σ) :=
      (indepFun_init_wiener_fst γ σ).comp (measurable_const.mul measurable_id) hgW_meas
    have hdecomp : L ∘ X = A + B := by
      ext ω
      simp only [Function.comp_apply, X, Finset.restrict_def, hL_eq,
        stationaryOU1D_decomp γ σ _ ω, mul_add, Finset.sum_add_distrib, Pi.add_apply, A, B, gW, a₀]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    refine ⟨a₀ * 0 + stdWienerInfinitePi[gW],
      NNReal.mk (a₀ ^ 2) (sq_nonneg _) * Real.toNNReal (σ ^ 2 / (2 * γ)) +
        Var[gW; stdWienerInfinitePi].toNNReal, ?_⟩
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hX_meas, hdecomp]
    exact gaussianReal_add_gaussianReal_of_indepFun hind hA_law hB_law

private lemma stationaryOU1D_ae_zero (γ : ℝ) (u : ℝ≥0) :
    stationaryOU1D γ 0 u =ᵐ[stationaryOU1DMeasure γ 0] 0 := by
  have h0 : (fun ω : stationaryOU2DSpace ↦ ω.1.1) =ᵐ[stationaryOU1DMeasure γ 0] 0 := by
    have hl := hasLaw_stationaryOU1D_init γ 0
    rw [zero_pow two_ne_zero, zero_div, Real.toNNReal_zero, gaussianReal_zero_var] at hl
    rw [EventuallyEq, ae_iff]
    simp only [Pi.zero_apply]
    have heq : {a : stationaryOU2DSpace | ¬a.1.1 = 0} =
        (fun ω : stationaryOU2DSpace ↦ ω.1.1) ⁻¹' ({0}ᶜ : Set ℝ) := rfl
    have hmeas : Measurable (fun ω : stationaryOU2DSpace ↦ ω.1.1) :=
      measurable_fst.comp measurable_fst
    rw [heq, ← Measure.map_apply hmeas (measurableSet_singleton (0 : ℝ)).compl, hl.map_eq,
      Measure.dirac_apply' _ (measurableSet_singleton (0 : ℝ)).compl]
    simp
  filter_upwards [h0] with ω hω
  rw [Pi.zero_apply, stationaryOU1D_decomp, hω]
  simp

/-- Mean-zero property of the canonical stationary 1D OU process for `γ > 0`. -/
theorem integral_stationaryOU1D {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (t : ℝ≥0) :
    (stationaryOU1DMeasure γ σ)[stationaryOU1D γ σ t] = 0 := by
  by_cases hσ : σ = 0
  · subst hσ
    rw [integral_congr_ae (stationaryOU1D_ae_zero γ t)]
    simp
  · have hv : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
    have hfst : HasLaw (stationaryOU1D γ σ t)
        (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))) (stationaryOU1DMeasure γ σ) := by
      rw [stationaryOU1D_def, stationaryOU1DMeasure_def]
      have hmp := (measurePreserving_fst : MeasurePreserving (Prod.fst : ℝ × ℝ → ℝ)
        ((gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))).prod
          (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ)))))
        (gaussianReal 0 (Real.toNNReal (σ ^ 2 / (2 * γ))))).hasLaw
      exact hmp.fun_comp (hasLaw_stationaryIndependentOU2D_eval hγ hγ hv hv t)
    rw [hfst.integral_eq]
    simp

/-- Exact stationary covariance `(σ ^ 2 / (2 * γ)) * exp (-γ * |t - s|)` of
`stationaryOU1D γ σ` for `γ > 0` and any volatility `σ : ℝ`. -/
theorem covariance_stationaryOU1D {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (s t : ℝ≥0) :
    cov[stationaryOU1D γ σ s, stationaryOU1D γ σ t; stationaryOU1DMeasure γ σ] =
      (σ ^ 2 / (2 * γ)) * Real.exp (-γ * |(t : ℝ) - s|) := by
  by_cases hσ : σ = 0
  · subst hσ
    have hcov : cov[stationaryOU1D γ 0 s, stationaryOU1D γ 0 t; stationaryOU1DMeasure γ 0] =
        cov[(0 : stationaryOU2DSpace → ℝ), 0; stationaryOU1DMeasure γ 0] := by
      simp only [covariance, integral_congr_ae (stationaryOU1D_ae_zero γ s),
        integral_congr_ae (stationaryOU1D_ae_zero γ t)]
      refine integral_congr_ae ?_
      filter_upwards [stationaryOU1D_ae_zero γ s, stationaryOU1D_ae_zero γ t] with ω hs ht
      rw [hs, ht]
    rw [hcov]
    simp
  · rw [stationaryOU1D_def, stationaryOU1DMeasure_def]
    exact covariance_stationaryIndependentOU2D_fst hγ (sq_pos_of_ne_zero hσ) s t

/-- Constant stationary variance `σ ^ 2 / (2 * γ)` of `stationaryOU1D γ σ` for `γ > 0`. -/
theorem variance_stationaryOU1D {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (t : ℝ≥0) :
    Var[stationaryOU1D γ σ t; stationaryOU1DMeasure γ σ] = σ ^ 2 / (2 * γ) := by
  rw [← covariance_self ((isGaussianProcess_stationaryOU1D γ σ).aemeasurable t),
    covariance_stationaryOU1D hγ σ t t]
  simp

/-- Zero-initialized one-dimensional Ornstein–Uhlenbeck process driven by a Brownian motion
`B` under `P`. -/
def zeroInitOU1D {Ω : Type*} (γ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
  ornsteinUhlenbeckPathwise γ 0 σ 0 B

theorem zeroInitOU1D_def {Ω : Type*} (γ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) :
    zeroInitOU1D γ σ B = ornsteinUhlenbeckPathwise γ 0 σ 0 B := by
  unfold zeroInitOU1D
  rfl

@[simp]
theorem zeroInitOU1D_apply {Ω : Type*} (γ σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    zeroInitOU1D γ σ B t ω = ornsteinUhlenbeckPathwise γ 0 σ 0 B t ω := by
  unfold zeroInitOU1D
  rfl

/-- Gaussian process property of the zero-initialized one-dimensional Ornstein–Uhlenbeck
process `zeroInitOU1D γ σ B` driven by a Brownian motion `B`. -/
theorem isGaussianProcess_zeroInitOU1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (γ σ : ℝ) :
    IsGaussianProcess (zeroInitOU1D γ σ B) P := by
  rw [zeroInitOU1D_def]
  exact hB.isGaussianProcess_ornsteinUhlenbeckPathwise γ 0 σ 0

/-- Zero mean `P[zeroInitOU1D γ σ B t] = 0` of the zero-initialized Ornstein–Uhlenbeck
process. -/
theorem integral_zeroInitOU1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (γ σ : ℝ) (t : ℝ≥0) :
    P[zeroInitOU1D γ σ B t] = 0 := by
  rw [zeroInitOU1D_def, hB.integral_ornsteinUhlenbeckPathwise]
  simp [ornsteinUhlenbeckMean_apply]

/-- Two-time covariance `(σ ^ 2 / (2 * γ)) * (exp (-γ * |t - s|) - exp (-γ * (t + s)))` of the
zero-initialized one-dimensional Ornstein–Uhlenbeck process for `γ ≠ 0`. -/
theorem covariance_zeroInitOU1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {γ : ℝ} (hγ : γ ≠ 0) (σ : ℝ) (s t : ℝ≥0) :
    cov[zeroInitOU1D γ σ B s, zeroInitOU1D γ σ B t; P] =
      (σ ^ 2 / (2 * γ)) * (Real.exp (-γ * |(t : ℝ) - s|) - Real.exp (-γ * ((t : ℝ) + s))) := by
  rw [zeroInitOU1D_def]
  exact hB.covariance_ornsteinUhlenbeckPathwise hγ 0 σ 0 s t

/-- Variance `(σ ^ 2 / (2 * γ)) * (1 - exp (-2 * γ * t))` of the zero-initialized
one-dimensional Ornstein–Uhlenbeck process at time `t` for `γ > 0`. -/
theorem variance_zeroInitOU1D {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) {γ : ℝ} (hγ : 0 < γ) (σ : ℝ) (t : ℝ≥0) :
    Var[zeroInitOU1D γ σ B t; P] =
      (σ ^ 2 / (2 * γ)) * (1 - Real.exp (-2 * γ * (t : ℝ))) := by
  rw [zeroInitOU1D_def, hB.variance_ornsteinUhlenbeckPathwise hγ 0 σ 0 t,
    coe_ornsteinUhlenbeckVar hγ t.coe_nonneg σ]

end CanonicalDrivers

end Papers.arxiv_2106_11874
