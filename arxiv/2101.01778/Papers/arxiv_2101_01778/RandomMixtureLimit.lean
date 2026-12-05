module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sung Chan Choi, "Spatial Parrondo games and
   an interacting particle system", arXiv:2101.01778, https://arxiv.org/abs/2101.01778. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2101_01778.Defs
public import «Papers».arxiv_2101_01778.FiniteChainEquilibrium
public import «Papers».arxiv_2101_01778.CylinderPreGenerator
public import «Papers».arxiv_2101_01778.FellerSemigroup
public import «Papers».arxiv_2101_01778.LiggettErgodicity

import «Papers».arxiv_2101_01778.GeneratorIntertwining
import PaperLib.MeasureTheory.Measure.VagueCompactness
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Convergence of Equilibrium Means for Random Mixture Game $C'$ (Theorem 3)

This module embeds finite-circle probability distributions on $\Sigma_N$ into
`ProbabilityMeasure (ℤ → Bool)`, formalizes the generator-convergence characterization of weak
convergence to a unique invariant measure (Liggett 1985, Proposition I.2.14), and proves
Theorem 3 (``) of Choi (2021): when the infinite-volume interacting
particle system with generator $\Omega_{C'}$ is ergodic with unique stationary distribution $\pi$,
the finite-$N$ equilibrium distributions $\pi^N$ converge weakly to $\pi$ and the mean profits
$\mu^N_{(\gamma, 1 - \gamma)'}$ converge to $\mu_{(\gamma, 1 - \gamma)'}$.

## Main declarations

- `Papers.arxiv_2101_01778.embedMeasure`, `Papers.arxiv_2101_01778.embedProbMeasure`:
  canonical embedding of a finite probability distribution on $\Sigma_N$ into $\Sigma$.
- `Papers.arxiv_2101_01778.tendsto_of_forall_integral_preGenerator_tendsto_zero`: Liggett's
  Proposition I.2.14 weak-convergence criterion via cylinder pre-generator test integrals.
- `Papers.arxiv_2101_01778.tendsto_meanProfitInf_of_tendsto`: weak convergence implies
  convergence of `meanProfitInf`.
- `Papers.arxiv_2101_01778.tendsto_statProbRandomFin`,
  `Papers.arxiv_2101_01778.tendsto_meanProfitRandomFin`,
  `Papers.arxiv_2101_01778.tendsto_meanProfitRandomFin_of_ergodicityCondition`: Theorem 3
  (``) and its parameter-region corollary via Theorem 1.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2101.01778`), Section 3
(``, lines 374–386, `\eqref{mean-limit}` and Theorem 3
``).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2101_01778

open MeasureTheory ProbabilityTheory Filter
open scoped CompactlySupported ENNReal NNReal Topology

noncomputable section

/-! ### Embedding finite-circle distributions into `ProbabilityMeasure (ℤ → Bool)` -/

section FiniteDistEmbedding

/-- Measure on $\Sigma := \mathbb{Z} \to \mathrm{Bool}$ obtained by pushing forward a weight
function $\pi^N : \Sigma_N \to \mathbb{R}$ along `embedConfig N`. -/
def embedMeasure (N : ℕ) (πN : (PlayerSite N → Bool) → ℝ) : Measure (ℤ → Bool) :=
  Measure.sum fun η : PlayerSite N → Bool ↦
    ENNReal.ofReal (πN η) • Measure.dirac (embedConfig N η)

/-- Evaluation of `embedMeasure N πN` on any measurable set. -/
theorem embedMeasure_apply (N : ℕ) (πN : (PlayerSite N → Bool) → ℝ) {s : Set (ℤ → Bool)}
    (hs : MeasurableSet s) :
    embedMeasure N πN s =
      ∑ η : PlayerSite N → Bool,
        ENNReal.ofReal (πN η) * Measure.dirac (embedConfig N η) s := by
  rw [embedMeasure, Measure.sum_apply _ hs, tsum_fintype]
  rfl

/-- `embedMeasure N πN` is a probability measure whenever `πN` is a finite-state probability
distribution (`IsProbDist πN`). -/
theorem isProbabilityMeasure_embedMeasure {N : ℕ} {πN : (PlayerSite N → Bool) → ℝ}
    (hπ : IsProbDist πN) : IsProbabilityMeasure (embedMeasure N πN) := by
  refine ⟨?_⟩
  rw [embedMeasure_apply N πN MeasurableSet.univ]
  simp only [measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun η _ ↦ hπ.1 η), hπ.2, ENNReal.ofReal_one]

/-- Embedding of a finite-circle probability distribution `πN` (`IsProbDist πN`) into
`ProbabilityMeasure (ℤ → Bool)`. -/
def embedProbMeasure (N : ℕ) (πN : (PlayerSite N → Bool) → ℝ)
    (hπ : IsProbDist πN) : ProbabilityMeasure (ℤ → Bool) :=
  ⟨embedMeasure N πN, isProbabilityMeasure_embedMeasure hπ⟩

/-- Underlying measure of `embedProbMeasure`. -/
@[simp]
theorem embedProbMeasure_coe (N : ℕ) (πN : (PlayerSite N → Bool) → ℝ) (hπ : IsProbDist πN) :
    (embedProbMeasure N πN hπ : Measure (ℤ → Bool)) = embedMeasure N πN := by
  simp [embedProbMeasure]

/-- Integrating a continuous observable $f \in C(\Sigma, \mathbb{R})$ against
`embedProbMeasure N πN hπ` equals $\sum_{\eta \in \Sigma_N} \pi^N(\eta) (\psi_N f)(\eta)$. -/
theorem integral_embedProbMeasure (N : ℕ) (πN : (PlayerSite N → Bool) → ℝ)
    (hπ : IsProbDist πN) (f : C(ℤ → Bool, ℝ)) :
    ∫ ω, f ω ∂(embedProbMeasure N πN hπ : Measure (ℤ → Bool)) =
      ∑ η : PlayerSite N → Bool, πN η * psiN N f η := by
  let _ : IsProbabilityMeasure (embedMeasure N πN) := isProbabilityMeasure_embedMeasure hπ
  have hint : Integrable f (embedMeasure N πN) :=
    Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (Eventually.of_forall f.norm_coe_le_norm)
  rw [embedProbMeasure_coe, embedMeasure, integral_sum_measure hint, tsum_fintype]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hπ.1 η), smul_eq_mul,
    psiN_apply]

/-- For $3 \le N$, the $(-1, 1)$ two-dimensional marginal of `embedProbMeasure N πN hπ` coincides
with `marginalNegOneOneFin hN πN`. -/
theorem embedProbMeasure_real_cyl_negOneOne {N : ℕ} (hN : 3 ≤ N)
    (πN : (PlayerSite N → Bool) → ℝ) (hπ : IsProbDist πN) (bNeg1 b1 : Bool) :
    (embedProbMeasure N πN hπ : Measure (ℤ → Bool)).real
        {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1} =
      marginalNegOneOneFin hN πN bNeg1 b1 := by
  let s : Set (ℤ → Bool) := {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1}
  have hs_open : IsOpen s := by
    have hcont : Continuous fun η : ℤ → Bool ↦ (η (-1), η 1) :=
      (continuous_apply (-1)).prodMk (continuous_apply 1)
    simpa only [s, Set.preimage, Set.mem_singleton_iff, Prod.mk.injEq] using
      (isOpen_discrete {(bNeg1, b1)}).preimage hcont
  have hs_meas : MeasurableSet s := hs_open.measurableSet
  have hmemNeg1 : (-1 : ℤ) ∈ playerFinset N :=
    (mem_playerFinset_iff N (-1)).mpr
      ⟨leftIndex_le_neg_one hN, by have := one_le_rightIndex hN; omega⟩
  have hmem1 : (1 : ℤ) ∈ playerFinset N :=
    (mem_playerFinset_iff N 1).mpr
      ⟨by have := leftIndex_le_neg_one hN; omega, one_le_rightIndex hN⟩
  rw [measureReal_def, embedProbMeasure_coe, embedMeasure_apply N πN hs_meas,
    ENNReal.toReal_sum (fun η _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
      rw [Measure.dirac_apply' _ hs_meas, Set.indicator_apply]
      split_ifs <;> simp)),
    marginalNegOneOneFin_apply]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  rw [Measure.dirac_apply' _ hs_meas, Set.indicator_apply]
  have hev : (embedConfig N η ∈ s) ↔
      (η ⟨-1, hmemNeg1⟩ = bNeg1 ∧ η ⟨1, hmem1⟩ = b1) := by
    simp only [s, Set.mem_ofPred_eq, embedConfig_of_mem η hmemNeg1, embedConfig_of_mem η hmem1]
  by_cases hc : η ⟨-1, hmemNeg1⟩ = bNeg1 ∧ η ⟨1, hmem1⟩ = b1
  · have hcin : embedConfig N η ∈ s := hev.mpr hc
    simp [hc, hcin, ENNReal.toReal_ofReal (hπ.1 η)]
  · have hcout : embedConfig N η ∉ s := fun h ↦ hc (hev.mp h)
    simp [hc, hcout]

/-- For $3 \le N$, `meanProfitInf p γ (embedProbMeasure N πN hπ)` equals
`meanProfitRandomFin p γ hN πN`. -/
theorem meanProfitInf_embedProbMeasure (p : Fin 4 → ℝ) (γ : ℝ) {N : ℕ} (hN : 3 ≤ N)
    (πN : (PlayerSite N → Bool) → ℝ) (hπ : IsProbDist πN) :
    meanProfitInf p γ (embedProbMeasure N πN hπ : Measure (ℤ → Bool)) =
      meanProfitRandomFin p γ hN πN := by
  rw [meanProfitInf_apply, meanProfitRandomFin_apply,
    embedProbMeasure_real_cyl_negOneOne hN πN hπ false false,
    embedProbMeasure_real_cyl_negOneOne hN πN hπ false true,
    embedProbMeasure_real_cyl_negOneOne hN πN hπ true false,
    embedProbMeasure_real_cyl_negOneOne hN πN hπ true true]

end FiniteDistEmbedding

/-! ### Stationary annihilator and Liggett's Proposition I.2.14 convergence criterion -/

section LiggettConvergenceCriterion

/-- For any finite stochastic matrix $P$ and stationary measure $\pi$ ($\pi P = \pi$),
$\sum_\eta \pi(\eta) \sum_\xi P(\eta, \xi) [g(\xi) - g(\eta)] = 0$. -/
theorem sum_stationary_mul_row_sub_eq_zero {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ}
    (hπ : IsStationaryMeasure P π) (g : S → ℝ) :
    ∑ η : S, π η * ∑ ξ : S, P η ξ * (g ξ - g η) = 0 := by
  have hrow : ∀ η : S, ∑ ξ : S, P η ξ = 1 := (isStochasticMatrix_iff P).mp hP |>.2
  have hstat : ∀ ξ : S, ∑ η : S, π η * P η ξ = π ξ := fun ξ ↦ by
    have h := congrFun ((isStationaryMeasure_iff P π).mp hπ) ξ
    simpa [Matrix.vecMul, dotProduct] using h
  have hexp : ∀ η : S, π η * ∑ ξ : S, P η ξ * (g ξ - g η) =
      (∑ ξ : S, π η * P η ξ * g ξ) - π η * g η := fun η ↦ by
    calc π η * ∑ ξ : S, P η ξ * (g ξ - g η)
        = ∑ ξ : S, (π η * P η ξ * g ξ - π η * P η ξ * g η) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ξ _ ↦ by ring
      _ = (∑ ξ : S, π η * P η ξ * g ξ) - ∑ ξ : S, π η * P η ξ * g η := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ ξ : S, π η * P η ξ * g ξ) - π η * (∑ ξ : S, P η ξ) * g η := by
          congr 1
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (∑ ξ : S, π η * P η ξ * g ξ) - π η * g η := by rw [hrow η, mul_one]
  simp_rw [hexp, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hleft : (∑ ξ : S, ∑ η : S, π η * P η ξ * g ξ) = ∑ ξ : S, π ξ * g ξ := by
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [← Finset.sum_mul, hstat ξ]
  rw [hleft, sub_self]

/-- For any stationary measure $\pi$ of `transMatCPrime p γ N` ($3 \le N$),
$\sum_\eta \pi(\eta) (\Omega^N_{C'} g)(\eta) = 0$. -/
theorem sum_stationary_mul_discGenCPrime_eq_zero {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {N : ℕ} (hN : 3 ≤ N) {π : (PlayerSite N → Bool) → ℝ}
    (hπ : IsStationaryMeasure (transMatCPrime p γ N) π)
    (g : (PlayerSite N → Bool) → ℝ) :
    ∑ η : PlayerSite N → Bool, π η * discGenCPrime p γ N g η = 0 := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA : ∀ η : PlayerSite N → Bool,
      ∑ ξ : PlayerSite N → Bool, transMatAPrime N η ξ * (g ξ - g η) =
        (1 / (N : ℝ)) * discGenAPrime N g η := fun η ↦ by
    rw [discGenAPrime_apply]
    simp_rw [transMatAPrime_apply, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsite : ∀ x : PlayerSite N,
        (∑ ξ : PlayerSite N → Bool,
          ((if transferFin N x false η = ξ then (1 : ℝ) else 0) +
           (if transferFin N x true η = ξ then 1 else 0)) * (g ξ - g η)) =
          (g (transferFin N x false η) - g η) + (g (transferFin N x true η) - g η) := fun x ↦ by
      simp only [add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    simp_rw [hsite, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  have hB : ∀ η : PlayerSite N → Bool,
      ∑ ξ : PlayerSite N → Bool, transMatB p N η ξ * (g ξ - g η) =
        (1 / (N : ℝ)) * discGenB p N g η := fun η ↦ by
    rw [discGenB_apply]
    simp_rw [transMatB_apply, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hsite : ∀ x : PlayerSite N,
        (∑ ξ : PlayerSite N → Bool,
          ((1 - rateBFin p N x η) * (if η = ξ then (1 : ℝ) else 0) +
           rateBFin p N x η * (if flipAt x η = ξ then 1 else 0)) * (g ξ - g η)) =
          rateBFin p N x η * (g (flipAt x η) - g η) := fun x ↦ by
      simp only [add_mul, mul_assoc, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_self, mul_zero,
        zero_add]
    simp_rw [hsite]
  have hC : ∀ η : PlayerSite N → Bool,
      ∑ ξ : PlayerSite N → Bool, transMatCPrime p γ N η ξ * (g ξ - g η) =
        (1 / (N : ℝ)) * discGenCPrime p γ N g η := fun η ↦ by
    calc ∑ ξ : PlayerSite N → Bool, transMatCPrime p γ N η ξ * (g ξ - g η)
        = γ * (∑ ξ, transMatAPrime N η ξ * (g ξ - g η)) +
          (1 - γ) * (∑ ξ, transMatB p N η ξ * (g ξ - g η)) := by
            simp_rw [transMatCPrime_apply, add_mul, Finset.sum_add_distrib, mul_assoc,
              ← Finset.mul_sum]
      _ = γ * ((1 / (N : ℝ)) * discGenAPrime N g η) +
          (1 - γ) * ((1 / (N : ℝ)) * discGenB p N g η) := by rw [hA η, hB η]
      _ = (1 / (N : ℝ)) * discGenCPrime p γ N g η := by rw [discGenCPrime_apply]; ring
  have hzero := sum_stationary_mul_row_sub_eq_zero
    (isStochasticMatrix_transMatCPrime hp ⟨hγ0, hγ1⟩ (by omega : 1 ≤ N)) hπ g
  simp_rw [hC, mul_left_comm (π _), ← Finset.mul_sum] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (one_div_ne_zero hNne)

/-- Pre-generator weak-convergence criterion: for $p \in [0, 1]^4$ and $0 \le \gamma \le 1$, if
`cPrimeSemigroup` admits a unique invariant probability measure $\pi$ and a sequence $\mu_n$ of
probability measures satisfies $\int \Omega_{C'} f \, d\mu_n \to 0$ for every cylinder function
$f \in D_0$, then $\mu_n$ converges weakly to $\pi$ in `ProbabilityMeasure (ℤ → Bool)`. -/
theorem tendsto_of_forall_integral_preGenerator_tendsto_zero {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (huniq : ∃! π₀ : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup π₀)
    (hπ : IsInvariantProbMeasure (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup π)
    (μ : ℕ → ProbabilityMeasure (ℤ → Bool))
    (hgen : ∀ f : (preGenerator p γ).domain,
      Tendsto (fun n ↦ ∫ ω, preGenerator p γ f ω ∂(μ n : Measure (ℤ → Bool)))
        atTop (𝓝 0)) :
    Tendsto μ atTop (𝓝 π) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  by_contra hnot
  have hfreq : ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ n in atTop,
      ε ≤ |∫ ω, f ω ∂(μ n : Measure (ℤ → Bool)) - ∫ ω, f ω ∂(π : Measure (ℤ → Bool))| := by
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hforall⟩ := hnot
    refine ⟨ε, hε, ?_⟩
    rw [frequently_atTop]
    intro N
    obtain ⟨n, hn, hdist⟩ := hforall N
    exact ⟨n, hn, by simpa [Real.dist_eq] using hdist⟩
  obtain ⟨ε, hε, hfreq'⟩ := hfreq
  obtain ⟨φ, hφ_mono, hφ_dist⟩ := Filter.extraction_of_frequently_atTop hfreq'
  have hbound : ∀ n : ℕ, (μ (φ n) : Measure (ℤ → Bool)) Set.univ ≤ (1 : ℝ≥0∞) := fun n ↦ by
    rw [measure_univ]
  obtain ⟨ν, ψ, _, hν_fin, _, hψ_mono, hvague⟩ :=
    MeasureTheory.exists_subseq_vague_tendsto (fun n ↦ (μ (φ n) : Measure (ℤ → Bool)))
      ENNReal.one_ne_top hbound
  let _ : IsFiniteMeasure ν := hν_fin
  have hν_univ : ν Set.univ = 1 := by
    let g1 : C_c(ℤ → Bool, ℝ) :=
      CompactlySupportedContinuousMap.continuousMapEquiv (1 : C(ℤ → Bool, ℝ))
    have hlim := hvague g1
    have hlhs : (fun n ↦ ∫ x, g1 x ∂(μ (φ (ψ n)) : Measure (ℤ → Bool))) = fun _ ↦ 1 := by
      funext n
      change ∫ _ : ℤ → Bool, (1 : ℝ) ∂(μ (φ (ψ n)) : Measure (ℤ → Bool)) = 1
      rw [integral_const, smul_eq_mul, mul_one, ProbabilityMeasure.measureReal_eq_coe_coeFn,
        ProbabilityMeasure.coeFn_univ, NNReal.coe_one]
    have hrhs : ∫ x, g1 x ∂ν = ν.real Set.univ := by
      change ∫ _ : ℤ → Bool, (1 : ℝ) ∂ν = ν.real Set.univ
      rw [integral_const, smul_eq_mul, mul_one]
    rw [hlhs, hrhs] at hlim
    have hreal : ν.real Set.univ = 1 :=
      (tendsto_nhds_unique tendsto_const_nhds hlim).symm
    rw [measureReal_def] at hreal
    exact (ENNReal.toReal_eq_one_iff (ν Set.univ)).mp hreal
  let νP : ProbabilityMeasure (ℤ → Bool) := ⟨ν, ⟨hν_univ⟩⟩
  have hν_gen : ∀ u : (preGenerator p γ).domain,
      ∫ ω, preGenerator p γ u ω ∂ν = 0 := by
    intro u
    let gu : C_c(ℤ → Bool, ℝ) :=
      CompactlySupportedContinuousMap.continuousMapEquiv (preGenerator p γ u)
    have h1 : Tendsto (fun n ↦ ∫ ω, preGenerator p γ u ω ∂(μ (φ (ψ n)) : Measure (ℤ → Bool)))
        atTop (𝓝 (∫ ω, preGenerator p γ u ω ∂ν)) := hvague gu
    have hsub : StrictMono (φ ∘ ψ) := hφ_mono.comp hψ_mono
    have h2 : Tendsto (fun n ↦ ∫ ω, preGenerator p γ u ω ∂(μ (φ (ψ n)) : Measure (ℤ → Bool)))
        atTop (𝓝 0) :=
      (hgen u).comp hsub.tendsto_atTop
    exact tendsto_nhds_unique h1 h2
  have hν_inv :
      IsInvariantProbMeasure (cPrimeSemigroup p γ hp hγ0 hγ1).toStronglyContinuousSemigroup νP :=
    isInvariantProbMeasure_iff.mpr fun t g ↦
      isInvariant_of_forall_integral_preGenerator_eq_zero hp hγ0 hγ1 hν_gen t g
  obtain ⟨π₀, _, hπ₀_uniq⟩ := huniq
  have hν_eq : νP = π := (hπ₀_uniq νP hν_inv).trans (hπ₀_uniq π hπ).symm
  have hν_meas : ν = (π : Measure (ℤ → Bool)) := congrArg Subtype.val hν_eq
  let gf : C_c(ℤ → Bool, ℝ) :=
    CompactlySupportedContinuousMap.continuousMapEquiv f.toContinuousMap
  have hflim := hvague gf
  rw [hν_meas] at hflim
  have hlim' :
      Tendsto (fun n ↦ ∫ ω, f ω ∂(μ (φ (ψ n)) : Measure (ℤ → Bool)))
        atTop (𝓝 (∫ ω, f ω ∂(π : Measure (ℤ → Bool)))) := hflim
  rw [Metric.tendsto_atTop] at hlim'
  obtain ⟨N, hN⟩ := hlim' ε hε
  have hbad := hφ_dist (ψ N)
  have hgood := hN N le_rfl
  rw [Real.dist_eq] at hgood
  linarith

private def negOneOneIndicatorBCF (bNeg1 b1 : Bool) :
    BoundedContinuousFunction (ℤ → Bool) ℝ where
  toFun η := if η (-1) = bNeg1 ∧ η 1 = b1 then 1 else 0
  continuous_toFun := by
    let g : Bool × Bool → ℝ := fun t ↦ if t.1 = bNeg1 ∧ t.2 = b1 then 1 else 0
    have hcomp : (fun η : ℤ → Bool ↦ if η (-1) = bNeg1 ∧ η 1 = b1 then (1 : ℝ) else 0) =
        g ∘ fun η : ℤ → Bool ↦ (η (-1), η 1) := rfl
    rw [hcomp]
    exact continuous_of_discreteTopology.comp ((continuous_apply (-1)).prodMk (continuous_apply 1))
  map_bounded' := ⟨1, fun η₁ η₂ ↦ by
    rw [Real.dist_eq]; split_ifs <;> norm_num⟩

private theorem integral_negOneOneIndicatorBCF (bNeg1 b1 : Bool)
    (ν : Measure (ℤ → Bool)) :
    ∫ η, negOneOneIndicatorBCF bNeg1 b1 η ∂ν =
      ν.real {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1} := by
  let s : Set (ℤ → Bool) := {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1}
  have hs_meas : MeasurableSet s := by
    have hcont : Continuous fun η : ℤ → Bool ↦ (η (-1), η 1) :=
      (continuous_apply (-1)).prodMk (continuous_apply 1)
    have hopen : IsOpen s := by
      simpa only [s, Set.preimage, Set.mem_singleton_iff, Prod.mk.injEq] using
        (isOpen_discrete {(bNeg1, b1)}).preimage hcont
    exact hopen.measurableSet
  have heq : (fun η : ℤ → Bool ↦ negOneOneIndicatorBCF bNeg1 b1 η) = s.indicator 1 := by
    ext η; simp [negOneOneIndicatorBCF, s, Set.indicator_apply]
  rw [heq, integral_indicator_one hs_meas]

/-- Weak convergence of probability measures on $\Sigma$ implies convergence of the equilibrium
mean profit `meanProfitInf p γ`. -/
theorem tendsto_meanProfitInf_of_tendsto (p : Fin 4 → ℝ) (γ : ℝ)
    {μ : ℕ → ProbabilityMeasure (ℤ → Bool)} {π : ProbabilityMeasure (ℤ → Bool)}
    (hμ : Tendsto μ atTop (𝓝 π)) :
    Tendsto (fun n ↦ meanProfitInf p γ (μ n : Measure (ℤ → Bool)))
      atTop (𝓝 (meanProfitInf p γ (π : Measure (ℤ → Bool)))) := by
  have hterm : ∀ bNeg1 b1 : Bool,
      Tendsto (fun n ↦
        (μ n : Measure (ℤ → Bool)).real {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1})
        atTop (𝓝 ((π : Measure (ℤ → Bool)).real {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1})) :=
    fun bNeg1 b1 ↦ by
      have hint := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ)
        (negOneOneIndicatorBCF bNeg1 b1)
      have hleft : (fun n ↦ ∫ η, negOneOneIndicatorBCF bNeg1 b1 η ∂(μ n : Measure (ℤ → Bool))) =
          fun n ↦ (μ n : Measure (ℤ → Bool)).real {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1} :=
        funext fun n ↦ integral_negOneOneIndicatorBCF bNeg1 b1 (μ n : Measure (ℤ → Bool))
      have hright : ∫ η, negOneOneIndicatorBCF bNeg1 b1 η ∂(π : Measure (ℤ → Bool)) =
          (π : Measure (ℤ → Bool)).real {η : ℤ → Bool | η (-1) = bNeg1 ∧ η 1 = b1} :=
        integral_negOneOneIndicatorBCF bNeg1 b1 (π : Measure (ℤ → Bool))
      rw [hleft, hright] at hint
      exact hint
  simp_rw [meanProfitInf_apply]
  exact tendsto_const_nhds.mul
    ((((((hterm false false).mul_const _).add ((hterm false true).mul_const _)).add
      ((hterm true false).mul_const _)).add ((hterm true true).mul_const _)))

end LiggettConvergenceCriterion

/-! ### Convergence of random-mixture equilibrium and Theorem 3 -/

section TheoremThreeRandomMixture

/-- Embedded probability measure $\pi^N$ of the unique stationary distribution of the
$(\gamma, 1 - \gamma)$ random mixture `transMatCPrime p γ N` ($N \ge 3$). -/
def statProbRandomFin {p : Fin 4 → ℝ} (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {N : ℕ} (hN : 3 ≤ N) :
    ProbabilityMeasure (ℤ → Bool) :=
  embedProbMeasure N (isUnichain_transMatCPrime hp hγ0 hγ1 hN).stationary
    (isUnichain_transMatCPrime hp hγ0 hγ1 hN).isProbDist_stationary

/-- For any cylinder function $f \in D_0$ supported in $[-K, K]$ and any $N \ge 2K + 4$,
$\int \Omega_{C'} f \, d\pi^N = 0$. -/
theorem integral_preGenerator_statProbRandomFin_eq_zero {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (f : (preGenerator p γ).domain) {K N : ℕ} (hN : 2 * K + 4 ≤ N)
    (hf : HasCylinderSupport (Finset.Icc (-(K : ℤ)) (K : ℤ)) (f : C(ℤ → Bool, ℝ))) :
    ∫ ω, preGenerator p γ f ω ∂(statProbRandomFin hp hγ0 hγ1 (by omega : 3 ≤ N) :
      Measure (ℤ → Bool)) = 0 := by
  have heq : (preGenerator p γ f : C(ℤ → Bool, ℝ)) =
      ⟨infGenCPrime p γ (K + 1) (f : C(ℤ → Bool, ℝ)),
        infGenCPrime_continuous p γ (K + 1) (f : C(ℤ → Bool, ℝ))⟩ := by
    ext η; exact preGenerator_apply_of_hasCylinderSupport p γ f hf η
  rw [statProbRandomFin, integral_embedProbMeasure]
  have hpsi : ∀ η : PlayerSite N → Bool,
      psiN N (preGenerator p γ f) η =
        discGenCPrime p γ N (psiN N (f : C(ℤ → Bool, ℝ))) η := fun η ↦ by
    rw [discGenCPrime_psiN p γ hN hf η, psiN_apply, psiN_apply, heq]
    rfl
  simp_rw [hpsi]
  exact sum_stationary_mul_discGenCPrime_eq_zero hp hγ0.le hγ1.le (by omega)
    (isUnichain_transMatCPrime hp hγ0 hγ1 (by omega : 3 ≤ N)).isStationaryMeasure_stationary _

/-- Weak convergence of `statProbRandomFin` assuming uniqueness of the invariant probability
measure for `cPrimeSemigroup`. -/
theorem tendsto_statProbRandomFin_of_existsUnique {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (huniq : ∃! π₀ : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure
        (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π₀)
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π) :
    Tendsto
      (fun n : ℕ ↦ statProbRandomFin hp hγ0 hγ1 (by omega : 3 ≤ n + 3))
      atTop (𝓝 π) := by
  refine tendsto_of_forall_integral_preGenerator_tendsto_zero hp hγ0.le hγ1.le huniq hπ _
    fun f ↦ ?_
  have hf_mem : (f : C(ℤ → Bool, ℝ)) ∈ cylinderSubmodule := by
    rw [← preGenerator_domain p γ]
    exact f.2
  obtain ⟨K, hf⟩ := mem_cylinderSet_iff.mp (mem_cylinderSubmodule_iff.mp hf_mem)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * K + 1)] with n hn
  exact (integral_preGenerator_statProbRandomFin_eq_zero hp hγ0 hγ1 f
    (by omega : 2 * K + 4 ≤ n + 3) hf).symm

/-- Weak convergence of `statProbRandomFin` when `cPrimeSemigroup` is ergodic with invariant
probability measure `π`. -/
theorem tendsto_statProbRandomFin {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hErg : IsErgodicSemigroup
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π) :
    Tendsto
      (fun n : ℕ ↦ statProbRandomFin hp hγ0 hγ1 (by omega : 3 ≤ n + 3))
      atTop (𝓝 π) :=
  tendsto_statProbRandomFin_of_existsUnique hp hγ0 hγ1
    hErg.existsUnique_isInvariantProbMeasure hπ

/-- For $p \in [0, 1]^4$ and $\gamma \in (0, 1)$, if `cPrimeSemigroup` has a unique invariant
probability measure $\pi$, then the finite-circle equilibrium mean profits
`meanProfitRandomFin p γ _ stationary` converge as $N = n + 3 \to \infty$ to
`meanProfitInf p γ π`. -/
theorem tendsto_meanProfitRandomFin_of_existsUnique {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (huniq : ∃! π₀ : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure
        (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π₀)
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π) :
    Tendsto
      (fun n : ℕ ↦
        meanProfitRandomFin p γ (by omega : 3 ≤ n + 3)
          (isUnichain_transMatCPrime hp hγ0 hγ1 (by omega : 3 ≤ n + 3)).stationary)
      atTop (𝓝 (meanProfitInf p γ (π : Measure (ℤ → Bool)))) := by
  have hlim := tendsto_meanProfitInf_of_tendsto p γ
    (tendsto_statProbRandomFin_of_existsUnique hp hγ0 hγ1 huniq hπ)
  refine hlim.congr fun n ↦ ?_
  rw [statProbRandomFin, meanProfitInf_embedProbMeasure]

/-- For $p \in [0, 1]^4$ and $\gamma \in (0, 1)$, if `cPrimeSemigroup` is ergodic
(`IsErgodicSemigroup`) with invariant probability measure $\pi$ (`IsInvariantProbMeasure`), then
the finite-circle random-mixture equilibrium mean profits converge as $N = n + 3 \to \infty$ to
`meanProfitInf p γ π`. -/
theorem tendsto_meanProfitRandomFin {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hErg : IsErgodicSemigroup
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π) :
    Tendsto
      (fun n : ℕ ↦
        meanProfitRandomFin p γ (by omega : 3 ≤ n + 3)
          (isUnichain_transMatCPrime hp hγ0 hγ1 (by omega : 3 ≤ n + 3)).stationary)
      atTop (𝓝 (meanProfitInf p γ (π : Measure (ℤ → Bool)))) :=
  tendsto_meanProfitRandomFin_of_existsUnique hp hγ0 hγ1
    hErg.existsUnique_isInvariantProbMeasure hπ

/-- Expected-profit per turn convergence for the $(\gamma, 1 - \gamma)$ random mixture with
$p \in [0, 1]^4$, $\gamma \in (0, 1)$, ergodic `cPrimeSemigroup`, and invariant probability
measure $\pi$, converging as $N = n + 3 \to \infty$ to `meanProfitInf p γ π`. -/
theorem tendsto_expected_profit_randomFin {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hErg : IsErgodicSemigroup
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup)
    {π : ProbabilityMeasure (ℤ → Bool)}
    (hπ : IsInvariantProbMeasure
      (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π) :
    Tendsto
      (fun n : ℕ ↦
        (1 - γ) * ∑ η : PlayerSite (n + 3) → Bool,
          (isUnichain_transMatCPrime hp hγ0 hγ1 (by omega : 3 ≤ n + 3)).stationary η *
            ((1 / ((n + 3 : ℕ) : ℝ)) *
              ∑ z : PlayerSite (n + 3), (2 * p (neighborCodeFin (n + 3) z η) - 1)))
      atTop (𝓝 (meanProfitInf p γ (π : Measure (ℤ → Bool)))) := by
  refine (tendsto_meanProfitRandomFin hp hγ0 hγ1 hErg hπ).congr fun n ↦ ?_
  exact (expected_profit_eq_meanProfitRandomFin hp hγ0 hγ1 (by omega : 3 ≤ n + 3)).symm

/-- Whenever $p \in [0, 1]^4$, $\gamma \in (0, 1)$, and `ergodicityCondition p γ` holds,
`cPrimeSemigroup` admits an invariant probability measure $\pi$ and the finite-circle
random-mixture mean profits converge as $N = n + 3 \to \infty$ to `meanProfitInf p γ π`. -/
theorem tendsto_meanProfitRandomFin_of_ergodicityCondition {p : Fin 4 → ℝ}
    (hp : ∀ m, p m ∈ Set.Icc (0 : ℝ) 1) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hCond : ergodicityCondition p γ) :
    ∃ π : ProbabilityMeasure (ℤ → Bool),
      IsInvariantProbMeasure
        (cPrimeSemigroup p γ hp hγ0.le hγ1.le).toStronglyContinuousSemigroup π ∧
      Tendsto
        (fun n : ℕ ↦
          meanProfitRandomFin p γ (by omega : 3 ≤ n + 3)
            (isUnichain_transMatCPrime hp hγ0 hγ1 (by omega : 3 ≤ n + 3)).stationary)
        atTop (𝓝 (meanProfitInf p γ (π : Measure (ℤ → Bool)))) := by
  have hErg := cPrimeSemigroup_ergodic hp hγ0.le hγ1.le hCond
  obtain ⟨π, hπ, -⟩ := hErg.existsUnique_isInvariantProbMeasure
  exact ⟨π, hπ, tendsto_meanProfitRandomFin hp hγ0 hγ1 hErg hπ⟩

end TheoremThreeRandomMixture

end

end Papers.arxiv_2101_01778
