module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2110_06168.Hessenberg

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# The Generalized Random-Coefficient Autoregressive Model (GRC-AR($p$))

Formalizes Section 7.3 of Karanasos, Paraskevopoulos, Magdalinos, and Canepa (`arXiv:2110.06168v1`,
lines 1054–1187): Special Cases I–IV (`rcArCoeff`, `markovBilinearCoeff`, `genMarkovBilinearCoeff`,
`rcExpCoeff`), moment notation and Condition 2 (`meanCoeff`, `coeffErrorCov`, `coeffSecondMoment`,
`coeffCov`, `grcMeanCond`, `grc_mean_eq`), expected principal determinants and fundamental solutions
(`integral_principalDet`, `integral_fundamentalSol`, `integral_fundamentalSol_eq_det`), the expected
Kronecker companion matrix and autocovariance theorems (`expectedKronCompanion`,
`spectralRadiusLtOne`, `grcInnovationVar`, `grc_kron_covariance_eq`, `grc_yule_walker`,
`grc_autocovariance`), the GRC-AR(2) corollary (`grcAr2_charpoly_eval`, `grcAr2_inv_col_zero`,
`grcAr2_autocovariance`), and a concrete stationary Markovian bilinear GRC-AR(2) witness
(`grcWitness_satisfies_main_theorems`).

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (`arXiv:2110.06168v1`),
Section 7.3 (Cases I–IV, Notation 1, Condition 2, Proposition 8, Condition 3, Notation 2, Theorem 7,
Remark at line 1149, Corollary 4). In the remark at line 1149, equivalence of
$|\sum_{m=1}^p \phi_m| < 1$ and $\lim_{\ell \to \infty} \xi_\ell^{(1)} = 0$ holds for $p = 1$
(`grcMeanCond_one_iff_tendsto`) while both implications fail for $p = 2$
(`grc_remark_counterexample_cond_not_tendsto`, `grc_remark_counterexample_tendsto_not_cond`);
$\xi_\ell^{(1)} \to 0 \implies \gamma(\ell) \to 0$ holds for all $p$.
-/
@[expose] public section
namespace Papers.arxiv_2110_06168
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix ProbabilityTheory ENNReal

private lemma sum_fin_eq_sum_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j : Fin n, f ((j : ℕ) + 1)) = ∑ m ∈ Finset.Icc 1 n, f m := by
  rcases n with _ | n
  · simp
  · exact Finset.sum_nbij' (fun j : Fin (n + 1) ↦ (j : ℕ) + 1) (fun m ↦ ⟨min n (m - 1), by omega⟩)
      (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j _ ↦ Fin.ext (by simp; omega))
      (fun m hm ↦ by have := Finset.mem_Icc.mp hm; simp; omega) (fun _ _ ↦ rfl)

/-! ### 1. Special Cases I–IV of the GRC-AR($p$) Model -/
section SpecialCases
variable {Ω : Type*}
/-- Case I (random coefficient AR($p$)): $\phi_{mt} = \phi_m + \eta_{mt}$. -/
def rcArCoeff (φ₀ : ℕ → ℝ) (η : ℕ → ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) (ω : Ω) : ℝ := φ₀ m + η m t ω
/-- Definitional formula for `rcArCoeff`. -/
@[simp, grind =] theorem rcArCoeff_def (φ₀ : ℕ → ℝ) (η : ℕ → ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) (ω : Ω) :
    rcArCoeff φ₀ η m t ω = φ₀ m + η m t ω := rfl
/-- Setting $\eta_{mt} = 0$ reduces `rcArCoeff` to constant AR($p$) coefficients. -/
theorem rcArCoeff_zero_eta (φ₀ : ℕ → ℝ) (m : ℕ) (t : ℤ) (ω : Ω) :
    rcArCoeff φ₀ (fun _ _ _ ↦ 0) m t ω = φ₀ m := by simp
/-- Case II (Markovian bilinear AR($p$)): $\phi_{mt} = \phi_m + \vartheta_m \varepsilon_t$. -/
def markovBilinearCoeff (φ₀ ϑ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) (ω : Ω) : ℝ :=
  φ₀ m + ϑ m * ε t ω
/-- Definitional formula for `markovBilinearCoeff`. -/
@[simp, grind =] theorem markovBilinearCoeff_def (φ₀ ϑ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (ω : Ω) : markovBilinearCoeff φ₀ ϑ ε m t ω = φ₀ m + ϑ m * ε t ω := rfl
/-- Setting $\vartheta_m = 0$ reduces `markovBilinearCoeff` to constant AR($p$) coefficients. -/
theorem markovBilinearCoeff_zero (φ₀ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (ω : Ω) : markovBilinearCoeff φ₀ (fun _ ↦ 0) ε m t ω = φ₀ m := by simp
/-- Case III (generalized Markovian bilinear): $\phi_{mt} = c_m + \vartheta_m \varepsilon_t^{r_m}$.
-/
def genMarkovBilinearCoeff (c ϑ : ℕ → ℝ) (r : ℕ → ℕ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (ω : Ω) : ℝ := c m + ϑ m * (ε t ω) ^ (r m)
/-- Definitional formula for `genMarkovBilinearCoeff`. -/
@[simp, grind =] theorem genMarkovBilinearCoeff_def (c ϑ : ℕ → ℝ) (r : ℕ → ℕ) (ε : ℤ → Ω → ℝ)
    (m : ℕ) (t : ℤ) (ω : Ω) : genMarkovBilinearCoeff c ϑ r ε m t ω = c m + ϑ m * (ε t ω) ^ (r m) :=
  rfl
/-- Setting $r_m = 1$ reduces Case III (`genMarkovBilinearCoeff`) to Case II. -/
@[simp, grind =] theorem genMarkovBilinearCoeff_one (c ϑ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) :
    genMarkovBilinearCoeff c ϑ (fun _ ↦ 1) ε = markovBilinearCoeff c ϑ ε := by ext m t ω; simp
/-- Case IV (random coefficient exponential AR($p$)):
$\phi_{mt} = c_m + (\vartheta_{m1} + \vartheta_{m2} e^{-\vartheta_{m3} \varepsilon_t^2})
\varepsilon_t$. -/
noncomputable def rcExpCoeff (c ϑ₁ ϑ₂ ϑ₃ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (ω : Ω) : ℝ := c m + (ϑ₁ m + ϑ₂ m * Real.exp (-ϑ₃ m * (ε t ω) ^ 2)) * ε t ω
/-- Definitional formula for `rcExpCoeff`. -/
@[simp, grind =] theorem rcExpCoeff_def (c ϑ₁ ϑ₂ ϑ₃ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (ω : Ω) : rcExpCoeff c ϑ₁ ϑ₂ ϑ₃ ε m t ω =
      c m + (ϑ₁ m + ϑ₂ m * Real.exp (-ϑ₃ m * (ε t ω) ^ 2)) * ε t ω := rfl
/-- Setting $\vartheta_{m2} = 0$ reduces Case IV (`rcExpCoeff`) to Case II. -/
@[simp, grind =] theorem rcExpCoeff_zero_second (c ϑ₁ ϑ₃ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) :
    rcExpCoeff c ϑ₁ (fun _ ↦ 0) ϑ₃ ε = markovBilinearCoeff c ϑ₁ ε := by ext m t ω; simp
/-- Setting $\vartheta_{m3} = 0$ reduces Case IV to Case II with slope
$\vartheta_{m1} + \vartheta_{m2}$. -/
@[simp, grind =] theorem rcExpCoeff_zero_exp (c ϑ₁ ϑ₂ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) :
    rcExpCoeff c ϑ₁ ϑ₂ (fun _ ↦ 0) ε = markovBilinearCoeff c (fun m ↦ ϑ₁ m + ϑ₂ m) ε := by
  ext m t ω; simp
/-- Expected value of Case I (`rcArCoeff`) under zero-mean perturbations. -/
theorem integral_rcArCoeff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (φ₀ : ℕ → ℝ) (η : ℕ → ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (hη_int : Integrable (η m t) μ) (hη_mean : ∫ ω, η m t ω ∂μ = 0) :
    ∫ ω, rcArCoeff φ₀ η m t ω ∂μ = φ₀ m := by
  simp only [rcArCoeff_def]; rw [integral_add (integrable_const _) hη_int, integral_const,
    probReal_univ, one_smul, hη_mean, add_zero]
/-- Expected value of Case II (`markovBilinearCoeff`) under zero-mean innovations. -/
theorem integral_markovBilinearCoeff [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (φ₀ ϑ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (hε_int : Integrable (ε t) μ) (hε_mean : ∫ ω, ε t ω ∂μ = 0) :
    ∫ ω, markovBilinearCoeff φ₀ ϑ ε m t ω ∂μ = φ₀ m := by
  simp only [markovBilinearCoeff_def]; rw [integral_add (integrable_const _) (hε_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, hε_mean, mul_zero, add_zero]
/-- Contemporaneous cross-moment for Case II:
$\mathbb{E}[\phi_{mt} \varepsilon_t] = \vartheta_m \mathrm{Var}(\varepsilon_t)$ when
$\mathbb{E}[\varepsilon_t] = 0$. -/
theorem integral_markovBilinearCoeff_mul_eps [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (φ₀ ϑ : ℕ → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (hε_lp : MemLp (ε t) 2 μ) (hε_mean : ∫ ω, ε t ω ∂μ = 0) :
    ∫ ω, markovBilinearCoeff φ₀ ϑ ε m t ω * ε t ω ∂μ = ϑ m * variance (ε t) μ := by
  rw [show (fun ω ↦ markovBilinearCoeff φ₀ ϑ ε m t ω * ε t ω) =
      fun ω ↦ φ₀ m * ε t ω + ϑ m * (ε t ω) ^ 2 by ext ω; simp; ring,
    integral_add ((hε_lp.integrable one_le_two).const_mul _) (hε_lp.integrable_sq.const_mul _),
    integral_const_mul, integral_const_mul, hε_mean, mul_zero, zero_add,
    variance_of_integral_eq_zero hε_lp.aemeasurable hε_mean]
end SpecialCases

/-! ### 2. Moment Notation, Mean Stability Condition, and Mean Formula -/
section MeanTheory
variable {Ω : Type*} [MeasurableSpace Ω]
/-- Mean coefficient $\phi_m = \mathbb{E}[\phi_{mt}]$. -/
noncomputable def meanCoeff (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) : ℝ :=
  ∫ ω, φ m t ω ∂μ
/-- Definitional formula for `meanCoeff`. -/
theorem meanCoeff_def (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) :
    meanCoeff μ φ m t = ∫ ω, φ m t ω ∂μ := rfl
/-- Contemporaneous coefficient-error cross-moment
$\sigma_{m\varepsilon} = \mathbb{E}[\phi_{mt} \varepsilon_t]$. -/
noncomputable def coeffErrorCov (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ)
    (m : ℕ) (t : ℤ) : ℝ := ∫ ω, φ m t ω * ε t ω ∂μ
/-- Definitional formula for `coeffErrorCov`. -/
theorem coeffErrorCov_def (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ) :
    coeffErrorCov μ φ ε m t = ∫ ω, φ m t ω * ε t ω ∂μ := rfl
/-- When $\mathbb{E}[\varepsilon_t] = 0$,
$\sigma_{m\varepsilon} = \mathrm{Cov}(\phi_{mt}, \varepsilon_t)$. -/
theorem coeffErrorCov_eq_covariance {μ : Measure Ω} [IsProbabilityMeasure μ]
    (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (m : ℕ) (t : ℤ)
    (hφ : MemLp (φ m t) 2 μ) (hε : MemLp (ε t) 2 μ) (hε_mean : ∫ ω, ε t ω ∂μ = 0) :
    coeffErrorCov μ φ ε m t = cov[φ m t, ε t; μ] := by
  rw [covariance_eq_sub hφ hε, hε_mean, mul_zero, sub_zero, coeffErrorCov_def]; rfl
/-- Contemporaneous coefficient second moment
$\bar{\phi}_{mn} = \mathbb{E}[\phi_{mt} \phi_{nt}]$. -/
noncomputable def coeffSecondMoment (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (m n : ℕ) (t : ℤ) : ℝ :=
  ∫ ω, φ m t ω * φ n t ω ∂μ
/-- Definitional formula for `coeffSecondMoment`. -/
theorem coeffSecondMoment_def (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (m n : ℕ) (t : ℤ) :
    coeffSecondMoment μ φ m n t = ∫ ω, φ m t ω * φ n t ω ∂μ := rfl
/-- Contemporaneous coefficient covariance $\sigma_{mn} = \mathrm{Cov}(\phi_{mt}, \phi_{nt})$. -/
noncomputable def coeffCov (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (m n : ℕ) (t : ℤ) : ℝ :=
  cov[φ m t, φ n t; μ]
/-- Definitional formula for `coeffCov`. -/
theorem coeffCov_def (μ : Measure Ω) (φ : ℕ → ℤ → Ω → ℝ) (m n : ℕ) (t : ℤ) :
    coeffCov μ φ m n t = cov[φ m t, φ n t; μ] := rfl
/-- Identity $\sigma_{mn} = \bar{\phi}_{mn} - \phi_m \phi_n$ for $L^2$ coefficients. -/
theorem coeffCov_eq_sub {μ : Measure Ω} [IsProbabilityMeasure μ]
    (φ : ℕ → ℤ → Ω → ℝ) (m n : ℕ) (t : ℤ) (hφm : MemLp (φ m t) 2 μ) (hφn : MemLp (φ n t) 2 μ) :
    coeffCov μ φ m n t = coeffSecondMoment μ φ m n t - meanCoeff μ φ m t * meanCoeff μ φ n t := by
  rw [coeffCov_def, covariance_eq_sub hφm hφn, coeffSecondMoment_def, meanCoeff_def, meanCoeff_def]
  rfl
/-- First-moment stability condition $\left|\sum_{m=1}^p \phi_m\right| < 1$. -/
def grcMeanCond (p : ℕ) (φBar : ℕ → ℝ) : Prop := |∑ m ∈ Finset.Icc 1 p, φBar m| < 1
/-- Definitional formula for `grcMeanCond`. -/
theorem grcMeanCond_def (p : ℕ) (φBar : ℕ → ℝ) :
    grcMeanCond p φBar ↔ |∑ m ∈ Finset.Icc 1 p, φBar m| < 1 := Iff.rfl
/-- Nonvanishing of $1 - \sum_{m=1}^p \phi_m$ under `grcMeanCond`. -/
theorem one_sub_sum_ne_zero_of_grcMeanCond {p : ℕ} {φBar : ℕ → ℝ} (h : grcMeanCond p φBar) :
    1 - ∑ m ∈ Finset.Icc 1 p, φBar m ≠ 0 := ne_of_gt (by linarith [(abs_lt.mp h).2])
variable {μ : Measure Ω} {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {ε y : ℤ → Ω → ℝ}
  {φBar : ℕ → ℝ} {μy : ℝ} {t : ℤ}
/-- Extracts pairwise independence $\phi_{mt} \perp\!\!\!\perp y_{t - m}$ from tuple independence
$(\phi_{0t}, \dots, \phi_{pt}, \varepsilon_t) \perp\!\!\!\perp (y_{t - 1}, \dots, y_{t - p})$. -/
theorem indepFun_coeff_lag_of_tuple_indep
    (hindep : IndepFun (fun ω ↦ (fun j : Fin (p + 1) ↦ φ j t ω, ε t ω))
      (fun ω (j : Fin p) ↦ y (t - ((j : ℕ) + 1 : ℕ)) ω) μ)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 p) : IndepFun (φ m t) (y (t - m)) μ := by
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  let idx1 : Fin (p + 1) := ⟨m, by omega⟩; let idx2 : Fin p := ⟨m - 1, by omega⟩
  convert hindep.comp ((measurable_pi_apply idx1).comp measurable_fst)
    (measurable_pi_apply idx2) using 1
  · rfl
  · ext ω; change y (t - (m : ℤ)) ω = y (t - (((m - 1 : ℕ) + 1 : ℕ) : ℤ)) ω
    rw [show t - (((m - 1 : ℕ) + 1 : ℕ) : ℤ) = t - (m : ℤ) by omega]
section MeanBalance
variable
  (hy : ∀ ω, y t ω = φ 0 t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - m) ω) + ε t ω)
  (hmean_y : ∀ m ∈ Finset.Icc 0 p, ∫ ω, y (t - m) ω ∂μ = μy)
  (hmean_φ : ∀ m ∈ Finset.Icc 0 p, ∫ ω, φ m t ω ∂μ = φBar m) (hmean_ε : ∫ ω, ε t ω ∂μ = 0)
  (hindep : ∀ m ∈ Finset.Icc 1 p, IndepFun (φ m t) (y (t - m)) μ)
  (hφ_int : ∀ m ∈ Finset.Icc 0 p, Integrable (φ m t) μ)
  (hy_int : ∀ m ∈ Finset.Icc 1 p, Integrable (y (t - m)) μ) (hε_int : Integrable (ε t) μ)
include hy hmean_y hmean_φ hmean_ε hindep hφ_int hy_int hε_int
/-- Mean balance identity $\mu_y = \bar{\phi}_0 + (\sum_{m=1}^p \bar{\phi}_m)\mu_y$. -/
theorem grc_mean_balance : μy = φBar 0 + (∑ m ∈ Finset.Icc 1 p, φBar m) * μy := by
  have hprod : ∀ m ∈ Finset.Icc 1 p, Integrable (fun ω ↦ φ m t ω * y (t - m) ω) μ := fun m hm ↦
    (hindep m hm).integrable_mul
      (hφ_int m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2⟩)) (hy_int m hm)
  have hsum := integrable_finsetSum _ hprod
  have h0 := hφ_int 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have h0sum : Integrable (fun ω ↦ φ 0 t ω + ∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - m) ω) μ :=
    h0.add hsum
  have hlhs : μy = ∫ ω, (φ 0 t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - m) ω)) + ε t ω ∂μ := by
    rw [show μy = ∫ ω, y t ω ∂μ by
        simpa using (hmean_y 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)).symm]
    exact integral_congr_ae (Filter.Eventually.of_forall hy)
  conv_lhs => rw [hlhs]
  rw [integral_add h0sum hε_int, integral_add h0 hsum,
    hmean_φ 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩), integral_finsetSum _ hprod, hmean_ε,
    add_zero, Finset.sum_mul]
  refine congrArg (φBar 0 + ·) (Finset.sum_congr rfl fun m hm ↦ ?_)
  have hm0 : m ∈ Finset.Icc 0 p := Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2⟩
  rw [(hindep m hm).integral_fun_mul_eq_mul_integral (hφ_int m hm0).aestronglyMeasurable
    (hy_int m hm).aestronglyMeasurable, hmean_φ m hm0, hmean_y m hm0]
/-- **Mean of the GRC-AR($p$) model**: under $|\sum_{m=1}^p \bar{\phi}_m| < 1$,
$\mu_y = \bar{\phi}_0 / (1 - \sum_{m=1}^p \bar{\phi}_m)$. -/
theorem grc_mean_eq (hcond : grcMeanCond p φBar) :
    μy = φBar 0 / (1 - ∑ m ∈ Finset.Icc 1 p, φBar m) :=
  eq_div_of_mul_eq (one_sub_sum_ne_zero_of_grcMeanCond hcond)
    (by linarith [grc_mean_balance hy hmean_y hmean_φ hmean_ε hindep hφ_int hy_int hε_int])
end MeanBalance
end MeanTheory

/-! ### 3. Expectation of the Principal Determinant and $m$-th Fundamental Solution -/
section ExpectedFundamentalSolution
/-- Shift-invariance of `fundamentalSol` for time-invariant coefficients. -/
theorem fundamentalSol_const_eq {R : Type*} [CommRing R] (p : ℕ) (c : ℕ → R) (m : ℕ) (s k : ℤ) :
    fundamentalSol p (fun j _ ↦ c j) m (s + k) s = fundamentalSol p (fun j _ ↦ c j) m k 0 := by
  by_cases hk : k ≤ 0
  · rw [fundamentalSol_of_le _ _ _ (by omega), fundamentalSol_of_le _ _ _ hk]
    split_ifs <;> first | rfl | (exfalso; omega)
  · rw [fundamentalSol_of_lt _ _ _ (by omega), fundamentalSol_of_lt _ _ _ (not_le.mp hk)]
    exact Finset.sum_congr rfl fun r _ ↦ congrArg _ (by
      simpa [add_comm, add_left_comm, add_assoc] using
        (principalDet_shift p (fun j _ ↦ c j) k r s).symm)
private noncomputable def detOfWindow (p : ℕ) (t s : ℤ)
    (v : Finset.Icc (s + 1) t → Fin p → ℝ) : ℝ :=
  principalDet p (fun m r ↦ if hm : 1 ≤ m ∧ m ≤ p then
    if hr : r ∈ Finset.Icc (s + 1) t then v ⟨r, hr⟩ ⟨m - 1, by omega⟩ else 0 else 0) t s
private lemma detOfWindow_eq_principalDet {Ω : Type*} (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ)
    (t s : ℤ) (ω : Ω) : detOfWindow p t s (fun r j ↦ φ ((j : ℕ) + 1) r.1 ω) =
      principalDet p (fun m r ↦ φ m r ω) t s :=
  principalDet_congr fun m hm r hr ↦ by
    obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm; simp [hm1, hmp, hr, Nat.sub_add_cancel hm1]
private lemma continuous_detOfWindow (p : ℕ) (t s : ℤ) : Continuous (detOfWindow p t s) := by
  unfold detOfWindow; simp_rw [principalDet_def]; by_cases hlt : t < s
  · simp only [hlt, ↓reduceIte]; exact continuous_const
  · simp only [hlt, ↓reduceIte]
    refine Continuous.matrix_det (continuous_pi fun _ ↦ continuous_pi fun _ ↦ ?_)
    simp only [principalMatrix_apply]
    split_ifs <;>
      first | exact continuous_const | exact (continuous_apply _).comp (continuous_apply _)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
  {φ : ℕ → ℤ → Ω → ℝ} {φBar : ℕ → ℝ}
private lemma indepFun_coeff_principalDet_of_notMem
    (hindep : iIndepFun (fun (r : ℤ) (ω : Ω) (j : Fin p) ↦ φ ((j : ℕ) + 1) r ω) μ)
    (hmeas : ∀ r : ℤ, ∀ m ∈ Finset.Icc 1 p, AEMeasurable (φ m r) μ)
    (u t s : ℤ) (hu : u ∉ Finset.Icc (s + 1) t) {m : ℕ} (hm : m ∈ Finset.Icc 1 p) :
    IndepFun (φ m u) (fun ω ↦ principalDet p (fun k r ↦ φ k r ω) t s) μ := by
  obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
  have hind := hindep.indepFun_finset₀ ({u} : Finset ℤ) (Finset.Icc (s + 1) t)
    (Finset.disjoint_singleton_left.mpr hu) fun r ↦ aemeasurable_pi_iff.mpr fun j ↦
      hmeas r ((j : ℕ) + 1) (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
  convert hind.comp ((measurable_pi_apply (⟨m - 1, by omega⟩ : Fin p)).comp
    (measurable_pi_apply ⟨u, Finset.mem_singleton_self u⟩))
    (continuous_detOfWindow p t s).measurable using 1
  · ext ω; simp [Nat.sub_add_cancel hm1]
  · ext ω; exact (detOfWindow_eq_principalDet p φ t s ω).symm
section IndependentCoeffs
variable [IsProbabilityMeasure μ]
  (hindep : iIndepFun (fun (r : ℤ) (ω : Ω) (j : Fin p) ↦ φ ((j : ℕ) + 1) r ω) μ)
  (hint : ∀ r : ℤ, ∀ m ∈ Finset.Icc 1 p, Integrable (φ m r) μ)
  (hmean : ∀ r : ℤ, ∀ m ∈ Finset.Icc 1 p, ∫ ω, φ m r ω ∂μ = φBar m)
include hindep hint hmean
private lemma integrable_and_integral_principalDet :
    ∀ t s : ℤ, Integrable (fun ω ↦ principalDet p (fun k r ↦ φ k r ω) t s) μ ∧
      ∫ ω, principalDet p (fun k r ↦ φ k r ω) t s ∂μ = principalDet p (fun k _ ↦ φBar k) t s := by
  intro t s; generalize hk : (t - s).toNat = k
  induction k using Nat.strong_induction_on generalizing t s with
  | ind k ih =>
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · exact ⟨by simp [principalDet_of_lt _ _ hlt], by simp [principalDet_of_lt _ _ hlt]⟩
    · exact ⟨by simp [principalDet_self], by simp [principalDet_self]⟩
    · have hterm : ∀ m ∈ Finset.Icc 1 p,
          Integrable (fun ω ↦ φ m t ω * principalDet p (fun k r ↦ φ k r ω) (t - m) s) μ ∧
          ∫ ω, φ m t ω * principalDet p (fun k r ↦ φ k r ω) (t - m) s ∂μ =
            φBar m * principalDet p (fun k _ ↦ φBar k) (t - m) s := fun m hm ↦ by
        obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm
        obtain ⟨hdi, hde⟩ := ih (t - (m : ℤ) - s).toNat (by omega) (t - m) s rfl
        have hi := indepFun_coeff_principalDet_of_notMem hindep
          (fun r j hj ↦ (hint r j hj).aemeasurable) t (t - m) s
          (by simp only [Finset.mem_Icc, not_and, not_le]; intro _; omega) hm
        exact ⟨hi.integrable_mul (hint t m hm) hdi, by
          rw [hi.integral_fun_mul_eq_mul_integral (hint t m hm).aestronglyMeasurable
            hdi.aestronglyMeasurable, hmean t m hm, hde]⟩
      simp_rw [principalDet_forward_rec p (fun k r ↦ φ k r _) hgt]
      exact ⟨integrable_finsetSum _ fun m hm ↦ (hterm m hm).1, by
        rw [integral_finsetSum _ fun m hm ↦ (hterm m hm).1,
          principalDet_forward_rec p (fun k _ ↦ φBar k) hgt]
        exact Finset.sum_congr rfl fun m hm ↦ (hterm m hm).2⟩
/-- Integrability of the stochastic principal determinant $\xi(t, s)$. -/
theorem integrable_principalDet (t s : ℤ) :
    Integrable (fun ω ↦ principalDet p (fun k r ↦ φ k r ω) t s) μ :=
  (integrable_and_integral_principalDet hindep hint hmean t s).1
/-- **Expectation of the principal determinant**:
$\mathbb{E}[\xi(t, s)] = \xi_{\bar{\phi}}(t, s)$. -/
theorem integral_principalDet (t s : ℤ) :
    ∫ ω, principalDet p (fun k r ↦ φ k r ω) t s ∂μ = principalDet p (fun k _ ↦ φBar k) t s :=
  (integrable_and_integral_principalDet hindep hint hmean t s).2
private lemma integrable_and_integral_fundamentalSol {m : ℕ} (hm : m ∈ Finset.Icc 1 p) (t s : ℤ) :
    Integrable (fun ω ↦ fundamentalSol p (fun k r ↦ φ k r ω) m t s) μ ∧
      ∫ ω, fundamentalSol p (fun k r ↦ φ k r ω) m t s ∂μ =
        fundamentalSol p (fun k _ ↦ φBar k) m t s := by
  by_cases hle : t ≤ s
  · simp only [fundamentalSol_of_le _ _ _ hle]; exact ⟨integrable_const _, by simp⟩
  · simp only [fundamentalSol_of_lt _ _ _ (not_le.mp hle)]
    have hterm : ∀ r ∈ Finset.Icc 1 (p + 1 - m),
        Integrable (fun ω ↦
          φ (m - 1 + r) (s + r) ω * principalDet p (fun k u ↦ φ k u ω) t (s + r)) μ ∧
        ∫ ω, φ (m - 1 + r) (s + r) ω * principalDet p (fun k u ↦ φ k u ω) t (s + r) ∂μ =
          φBar (m - 1 + r) * principalDet p (fun k _ ↦ φBar k) t (s + r) := fun r hr ↦ by
      obtain ⟨hm1, _⟩ := Finset.mem_Icc.mp hm; obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
      have hj : m - 1 + r ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hi := indepFun_coeff_principalDet_of_notMem hindep
        (fun u j hj ↦ (hint u j hj).aemeasurable) (s + r) t (s + r)
        (by simp only [Finset.mem_Icc, not_and, not_le]; intro h; omega) hj
      have hdi := integrable_principalDet hindep hint hmean t (s + r)
      exact ⟨hi.integrable_mul (hint (s + r) _ hj) hdi, by
        rw [hi.integral_fun_mul_eq_mul_integral (hint (s + r) _ hj).aestronglyMeasurable
          hdi.aestronglyMeasurable, hmean (s + r) _ hj, integral_principalDet hindep hint hmean]⟩
    exact ⟨integrable_finsetSum _ fun r hr ↦ (hterm r hr).1, by
      rw [integral_finsetSum _ fun r hr ↦ (hterm r hr).1]
      exact Finset.sum_congr rfl fun r hr ↦ (hterm r hr).2⟩
/-- Integrability of the stochastic $m$-th fundamental solution $\xi^{(m)}(t, s)$. -/
theorem integrable_fundamentalSol {m : ℕ} (hm : m ∈ Finset.Icc 1 p) (t s : ℤ) :
    Integrable (fun ω ↦ fundamentalSol p (fun k r ↦ φ k r ω) m t s) μ :=
  (integrable_and_integral_fundamentalSol hindep hint hmean hm t s).1
/-- **Expectation of the $m$-th fundamental solution**:
$\mathbb{E}[\xi^{(m)}(t, s)] = \xi^{(m)}_{\bar{\phi}}(t, s)$ for $1 \le m \le p$. -/
theorem integral_fundamentalSol {m : ℕ} (hm : m ∈ Finset.Icc 1 p) (t s : ℤ) :
    ∫ ω, fundamentalSol p (fun k r ↦ φ k r ω) m t s ∂μ =
      fundamentalSol p (fun k _ ↦ φBar k) m t s :=
  (integrable_and_integral_fundamentalSol hindep hint hmean hm t s).2
/-- Banded-Hessenbergian determinant representation of $\mathbb{E}[\xi^{(m)}(s + k, s)]$ for
$k > 0$ and $1 \le m \le p$. -/
theorem integral_fundamentalSol_eq_det {m : ℕ} (hm : m ∈ Finset.Icc 1 p) (s : ℤ) {k : ℤ}
    (hk : 0 < k) :
    ∫ ω, fundamentalSol p (fun j r ↦ φ j r ω) m (s + k) s ∂μ =
      (fundamentalMatrix p (fun j _ ↦ φBar j) m (s + k) s).det := by
  rw [integral_fundamentalSol hindep hint hmean hm (s + k) s,
    det_fundamentalMatrix_eq_fundamentalSol (fun j _ ↦ φBar j) (Finset.mem_Icc.mp hm).1 (by omega)]
end IndependentCoeffs
end ExpectedFundamentalSolution

/-! ### 4. Kronecker Companion Matrix, Spectral Radius, Innovation Variance, and Autocovariance -/
section KroneckerCovariance
/-- Expected Kronecker-squared companion matrix $\mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}]$,
constructed via `Matrix.kroneckerMap (· * ·)`. -/
noncomputable def expectedKronCompanion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ :=
  Matrix.of fun i j ↦ ∫ ω, Matrix.kroneckerMap (· * ·)
    (companionMatrix p (fun m r ↦ φ m r ω) t) (companionMatrix p (fun m r ↦ φ m r ω) t) i j ∂μ
/-- Definitional formula for `expectedKronCompanion`. -/
theorem expectedKronCompanion_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) :
    expectedKronCompanion μ p φ t = Matrix.of fun i j : Fin p × Fin p ↦
      ∫ ω, Matrix.kroneckerMap (· * ·) (companionMatrix p (fun m r ↦ φ m r ω) t)
        (companionMatrix p (fun m r ↦ φ m r ω) t) i j ∂μ := rfl
@[simp, grind =] theorem expectedKronCompanion_apply {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) (i j : Fin p × Fin p) :
    expectedKronCompanion μ p φ t i j =
      ∫ ω, companionMatrix p (fun m r ↦ φ m r ω) t i.1 j.1 *
        companionMatrix p (fun m r ↦ φ m r ω) t i.2 j.2 ∂μ := rfl
/-- Swap symmetry of `expectedKronCompanion` under transposing the two Kronecker factors. -/
theorem expectedKronCompanion_swap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) (i j : Fin p × Fin p) :
    expectedKronCompanion μ p φ t (i.2, i.1) (j.2, j.1) = expectedKronCompanion μ p φ t i j := by
  simp only [expectedKronCompanion_apply]; congr 1; ext ω; ring
/-- Any invertible matrix on `Fin p × Fin p` invariant under factor swap has a swap-invariant
inverse. -/
theorem nonsing_inv_swap_of_swap_invariant {p : ℕ} {A : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ}
    (hswap : ∀ i j, A (i.2, i.1) (j.2, j.1) = A i j) (hunit : IsUnit A) :
    ∀ i j, A⁻¹ (i.2, i.1) (j.2, j.1) = A⁻¹ i j := by
  have hdet := (Matrix.isUnit_iff_isUnit_det A).mp hunit
  let B : Matrix (Fin p × Fin p) (Fin p × Fin p) ℝ := Matrix.of fun i j ↦ A⁻¹ (i.2, i.1) (j.2, j.1)
  have hAB : A * B = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
    have hsum : (∑ k : Fin p × Fin p, A i k * A⁻¹ (k.2, k.1) (j.2, j.1)) =
        ∑ k : Fin p × Fin p, A (i.2, i.1) k * A⁻¹ k (j.2, j.1) :=
      Fintype.sum_equiv (Equiv.prodComm (Fin p) (Fin p)) _ _ fun ⟨k₁, k₂⟩ ↦
        congrArg₂ (· * ·) (hswap i (k₁, k₂)).symm rfl
    change (∑ k : Fin p × Fin p, A i k * A⁻¹ (k.2, k.1) (j.2, j.1)) = _
    rw [hsum, ← Matrix.mul_apply, Matrix.mul_nonsing_inv A hdet, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, show (i.2, i.1) ≠ (j.2, j.1) from fun h ↦
        hij (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]
  exact fun i j ↦ congrFun (congrFun (show B = A⁻¹ by
    calc B = (A⁻¹ * A) * B := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mul]
      _ = A⁻¹ := by rw [Matrix.mul_assoc, hAB, Matrix.mul_one]) i) j
/-- Swap symmetry of $(I_{p^2} - \mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}])^{-1}$. -/
theorem inv_one_sub_expectedKronCompanion_swap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) (hunit : IsUnit (1 - expectedKronCompanion μ p φ t))
    (i j : Fin p × Fin p) :
    (1 - expectedKronCompanion μ p φ t)⁻¹ (i.2, i.1) (j.2, j.1) =
      (1 - expectedKronCompanion μ p φ t)⁻¹ i j :=
  nonsing_inv_swap_of_swap_invariant (fun a b ↦ by
    simp only [Matrix.sub_apply, Matrix.one_apply, expectedKronCompanion_swap]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab, show (a.2, a.1) ≠ (b.2, b.1) from fun h ↦
        hab (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))]) hunit i j
private lemma solve_inv_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {v b : n → ℝ} (hdet : IsUnit A.det) (h : A *ᵥ v = b) : v = A⁻¹ *ᵥ b := by
  calc v = (A⁻¹ * A) *ᵥ v := by rw [Matrix.nonsing_inv_mul A hdet, Matrix.one_mulVec]
    _ = A⁻¹ *ᵥ b := by rw [← Matrix.mulVec_mulVec, h]
/-- Spectral-radius condition $\lambda_{\max}(M) < 1$: every complex eigenvalue of `M` has
modulus strictly less than `1`. -/
def spectralRadiusLtOne {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) : Prop :=
  ∀ lam : ℂ, lam ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) → ‖lam‖ < 1
/-- Definitional formula for `spectralRadiusLtOne`. -/
theorem spectralRadiusLtOne_def {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℝ) :
    spectralRadiusLtOne M ↔ ∀ lam : ℂ, lam ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) → ‖lam‖ < 1 :=
  Iff.rfl
/-- Characteristic-polynomial characterization of `spectralRadiusLtOne`. -/
theorem spectralRadiusLtOne_iff_charpoly {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    spectralRadiusLtOne M ↔
      ∀ lam : ℂ, Polynomial.IsRoot (M.map (algebraMap ℝ ℂ)).charpoly lam → ‖lam‖ < 1 := by
  simp only [spectralRadiusLtOne_def, Matrix.mem_spectrum_iff_isRoot_charpoly]
/-- Spectral radius strictly less than `1` implies `IsUnit (1 - M)`. -/
theorem isUnit_one_sub_of_spectralRadiusLtOne {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (h : spectralRadiusLtOne M) : IsUnit (1 - M) := by
  by_contra hnot
  have hdet0 : (1 - M).det = 0 := by
    by_contra hne; exact hnot ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have h1mem : (1 : ℂ) ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
    have heq : algebraMap ℂ (Matrix n n ℂ) 1 - M.map (algebraMap ℝ ℂ) =
        (1 - M).map (algebraMap ℝ ℂ) := by
      ext i j; simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.algebraMap_eq_diagonal,
        Matrix.diagonal_apply, Matrix.one_apply, map_sub]; split_ifs <;> simp
    have hdetC : ((1 - M).map (algebraMap ℝ ℂ)).det = algebraMap ℝ ℂ (1 - M).det :=
      (RingHom.map_det (algebraMap ℝ ℂ) (1 - M)).symm
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, heq, hdetC, hdet0, map_zero]
    exact not_isUnit_zero
  have hlt := h 1 h1mem; simp at hlt
/-- Effective innovation variance $\sigma^2$ for the centered GRC-AR($p$) representation. -/
noncomputable def grcInnovationVar {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (μy : ℝ) : ℝ :=
  (variance (ε t) μ + coeffCov μ φ 0 0 t + 2 * coeffErrorCov μ φ ε 0 t) +
    2 * μy * (∑ m ∈ Finset.Icc 1 p, (coeffErrorCov μ φ ε m t + coeffCov μ φ m 0 t)) +
    μy ^ 2 * ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p, coeffCov μ φ m n t
/-- Definitional formula for `grcInnovationVar`. -/
theorem grcInnovationVar_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (ε : ℤ → Ω → ℝ) (t : ℤ) (μy : ℝ) :
    grcInnovationVar μ p φ ε t μy =
      (variance (ε t) μ + coeffCov μ φ 0 0 t + 2 * coeffErrorCov μ φ ε 0 t) +
        2 * μy * (∑ m ∈ Finset.Icc 1 p, (coeffErrorCov μ φ ε m t + coeffCov μ φ m 0 t)) +
        μy ^ 2 * ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p, coeffCov μ φ m n t := rfl
/-- Centered effective innovation $w_t = (\phi_{0t} - \bar{\phi}_0)
+ \sum_{m=1}^p (\phi_{mt} - \bar{\phi}_m)\mu_y + \varepsilon_t$. -/
def grcCenteredInnov {Ω : Type*} (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φBar : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (μy : ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  (φ 0 t ω - φBar 0) + (∑ m ∈ Finset.Icc 1 p, (φ m t ω - φBar m) * μy) + ε t ω
/-- Definitional formula for `grcCenteredInnov`. -/
theorem grcCenteredInnov_def {Ω : Type*} (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φBar : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (μy : ℝ) (t : ℤ) (ω : Ω) :
    grcCenteredInnov p φ φBar ε μy t ω =
      (φ 0 t ω - φBar 0) + (∑ m ∈ Finset.Icc 1 p, (φ m t ω - φBar m) * μy) + ε t ω := rfl
private def centeredInnovOfTuple (p : ℕ) (φBar : ℕ → ℝ) (μy : ℝ)
    (x : (Fin (p + 1) → ℝ) × ℝ) : ℝ :=
  (x.1 ⟨0, Nat.zero_lt_succ p⟩ - φBar 0) +
    (∑ m : Fin p, (x.1 ⟨(m : ℕ) + 1, by omega⟩ - φBar ((m : ℕ) + 1)) * μy) + x.2
private lemma measurable_centeredInnovOfTuple (p : ℕ) (φBar : ℕ → ℝ) (μy : ℝ) :
    Measurable (centeredInnovOfTuple p φBar μy) := by
  unfold centeredInnovOfTuple
  refine ((((measurable_pi_apply _).comp measurable_fst).sub measurable_const).add ?_).add
    measurable_snd
  exact Finset.measurable_sum _ fun _ _ ↦
    (((measurable_pi_apply _).comp measurable_fst).sub measurable_const).mul measurable_const
private lemma centeredInnovOfTuple_eq {Ω : Type*} (p : ℕ) (φ : ℕ → ℤ → Ω → ℝ) (φBar : ℕ → ℝ)
    (ε : ℤ → Ω → ℝ) (μy : ℝ) (t : ℤ) (ω : Ω) :
    centeredInnovOfTuple p φBar μy (fun j : Fin (p + 1) ↦ φ j t ω, ε t ω) =
      grcCenteredInnov p φ φBar ε μy t ω := by
  simp only [centeredInnovOfTuple, grcCenteredInnov_def]
  congr 2; exact sum_fin_eq_sum_Icc p (fun m ↦ (φ m t ω - φBar m) * μy)
/-- Demeaned GRC-AR($p$) recurrence $z_t = \sum_{m=1}^p \phi_{mt} z_{t - m} + w_t$. -/
theorem grc_centered_rec {Ω : Type*} {p : ℕ} {φ : ℕ → ℤ → Ω → ℝ} {φBar : ℕ → ℝ}
    {ε y : ℤ → Ω → ℝ} {μy : ℝ} {t : ℤ} {ω : Ω}
    (hy : y t ω = φ 0 t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - m) ω) + ε t ω)
    (hbal : μy = φBar 0 + (∑ m ∈ Finset.Icc 1 p, φBar m) * μy) :
    y t ω - μy = (∑ m ∈ Finset.Icc 1 p, φ m t ω * (y (t - m) ω - μy)) +
        grcCenteredInnov p φ φBar ε μy t ω := by
  have hsum : (∑ m ∈ Finset.Icc 1 p, φ m t ω * (y (t - m) ω - μy)) +
      (∑ m ∈ Finset.Icc 1 p, (φ m t ω - φBar m) * μy) =
      (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - m) ω) - (∑ m ∈ Finset.Icc 1 p, φBar m) * μy := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith [grcCenteredInnov_def p φ φBar ε μy t ω]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {p : ℕ}
  {φ : ℕ → ℤ → Ω → ℝ} {ε y : ℤ → Ω → ℝ} {φBar : ℕ → ℝ} {μy : ℝ} {γ : ℕ → ℝ} {t : ℤ}
/-- Square-integrability of `grcCenteredInnov`. -/
theorem memLp_grcCenteredInnov [IsFiniteMeasure μ]
    (hφ_lp : ∀ m ∈ Finset.Icc 0 p, MemLp (φ m t) 2 μ) (hε_lp : MemLp (ε t) 2 μ) :
    MemLp (grcCenteredInnov p φ φBar ε μy t) 2 μ := by
  have hsum : MemLp (fun ω ↦ ∑ m ∈ Finset.Icc 1 p, (φ m t ω - φBar m) * μy) 2 μ := by
    rw [show (fun ω ↦ ∑ m ∈ Finset.Icc 1 p, (φ m t ω - φBar m) * μy) =
        ∑ m ∈ Finset.Icc 1 p, fun ω ↦ (φ m t ω - φBar m) * μy by ext ω; simp]
    exact memLp_finsetSum' _ fun m hm ↦ ((hφ_lp m (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.mem_Icc.mp hm).2⟩)).sub (memLp_const _)).mul_const _
  exact (((hφ_lp 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)).sub (memLp_const _)).add hsum).add
    hε_lp
/-- Zero expectation of `grcCenteredInnov`. -/
theorem integral_grcCenteredInnov [IsProbabilityMeasure μ]
    (hmean_φ : ∀ m ∈ Finset.Icc 0 p, ∫ ω, φ m t ω ∂μ = φBar m) (hmean_ε : ∫ ω, ε t ω ∂μ = 0)
    (hφ_int : ∀ m ∈ Finset.Icc 0 p, Integrable (φ m t) μ) (hε_int : Integrable (ε t) μ) :
    ∫ ω, grcCenteredInnov p φ φBar ε μy t ω ∂μ = 0 := by
  have hsub : ∀ m ∈ Finset.Icc 0 p, Integrable (fun ω ↦ φ m t ω - φBar m) μ ∧
      ∫ ω, (φ m t ω - φBar m) ∂μ = 0 := fun m hm ↦
    ⟨(hφ_int m hm).sub (integrable_const _), by
      rw [integral_sub (hφ_int m hm) (integrable_const _), integral_const, probReal_univ, one_smul,
        hmean_φ m hm, sub_self]⟩
  have h0 := hsub 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hterm : ∀ m ∈ Finset.Icc 1 p, Integrable (fun ω ↦ (φ m t ω - φBar m) * μy) μ := fun m hm ↦
    (hsub m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2⟩)).1.mul_const μy
  have hsum := integrable_finsetSum _ hterm
  have h0s : Integrable (fun ω ↦ (φ 0 t ω - φBar 0) +
      ∑ m ∈ Finset.Icc 1 p, (φ m t ω - φBar m) * μy) μ := h0.1.add hsum
  simp only [grcCenteredInnov_def]
  rw [integral_add h0s hε_int, integral_add h0.1 hsum, h0.2, zero_add,
    integral_finsetSum _ hterm, hmean_ε, add_zero]
  refine Finset.sum_eq_zero fun m hm ↦ by
    rw [integral_mul_const, (hsub m (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.mem_Icc.mp hm).2⟩)).2, zero_mul]
/-- Exact variance identity $\mathrm{Var}(w_t) = \sigma^2$ (`grcInnovationVar`). -/
theorem variance_grcCenteredInnov [IsProbabilityMeasure μ] (hmean_ε : ∫ ω, ε t ω ∂μ = 0)
    (hφ_lp : ∀ m ∈ Finset.Icc 0 p, MemLp (φ m t) 2 μ) (hε_lp : MemLp (ε t) 2 μ) :
    variance (grcCenteredInnov p φ φBar ε μy t) μ = grcInnovationVar μ p φ ε t μy := by
  let A : Ω → ℝ := fun ω ↦ φ 0 t ω - φBar 0
  let B : Ω → ℝ := fun ω ↦ ∑ m ∈ Finset.Icc 1 p, (φ m t ω - φBar m) * μy
  have hφ0 := hφ_lp 0 (Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le _⟩)
  have hA : MemLp A 2 μ := hφ0.sub (memLp_const _)
  have hBt : ∀ m ∈ Finset.Icc 1 p, MemLp (fun ω ↦ (φ m t ω - φBar m) * μy) 2 μ := fun m hm ↦
    ((hφ_lp m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2⟩)).sub
      (memLp_const _)).mul_const μy
  have hB : MemLp B 2 μ := by
    rw [show B = ∑ m ∈ Finset.Icc 1 p, fun ω ↦ (φ m t ω - φBar m) * μy by ext ω; simp [B]]
    exact memLp_finsetSum' _ hBt
  have hcovB : ∀ {X : Ω → ℝ}, MemLp X 2 μ → cov[B, X; μ] = μy * ∑ m ∈ Finset.Icc 1 p,
      cov[φ m t, X; μ] := fun hX ↦ by
    rw [covariance_fun_sum_left' hBt hX, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hml := hφ_lp m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2⟩)
    rw [covariance_mul_const_left, covariance_sub_const_left (hml.integrable one_le_two), mul_comm]
  rw [show grcCenteredInnov p φ φBar ε μy t = A + B + ε t from rfl,
    ← covariance_self ((hA.add hB).add hε_lp).aemeasurable,
    covariance_add_left (hA.add hB) hε_lp ((hA.add hB).add hε_lp),
    covariance_add_left hA hB ((hA.add hB).add hε_lp),
    covariance_add_right hA (hA.add hB) hε_lp, covariance_add_right hA hA hB,
    covariance_add_right hB (hA.add hB) hε_lp, covariance_add_right hB hA hB,
    covariance_add_right hε_lp (hA.add hB) hε_lp, covariance_add_right hε_lp hA hB,
    covariance_comm (ε t) A, covariance_comm A B, covariance_comm (ε t) B, hcovB hA, hcovB hε_lp,
    hcovB hB, covariance_self hε_lp.aemeasurable]
  have hAA : cov[A, A; μ] = coeffCov μ φ 0 0 t := by
    simp [A, coeffCov_def, hφ0.integrable one_le_two]
  have hAC : cov[A, ε t; μ] = coeffErrorCov μ φ ε 0 t := by
    simp only [A, covariance_sub_const_left (hφ0.integrable one_le_two)]
    exact (coeffErrorCov_eq_covariance φ ε 0 t hφ0 hε_lp hmean_ε).symm
  have hBA : ∑ m ∈ Finset.Icc 1 p, cov[φ m t, A; μ] =
      ∑ m ∈ Finset.Icc 1 p, coeffCov μ φ m 0 t := Finset.sum_congr rfl fun m _ ↦ by
    rw [covariance_sub_const_right (hφ0.integrable one_le_two), coeffCov_def]
  have hBC : ∑ m ∈ Finset.Icc 1 p, cov[φ m t, ε t; μ] =
      ∑ m ∈ Finset.Icc 1 p, coeffErrorCov μ φ ε m t := Finset.sum_congr rfl fun m hm ↦
    (coeffErrorCov_eq_covariance φ ε m t
      (hφ_lp m (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2⟩)) hε_lp hmean_ε).symm
  have hBB : ∑ m ∈ Finset.Icc 1 p, cov[φ m t, B; μ] =
      μy * ∑ n ∈ Finset.Icc 1 p, ∑ m ∈ Finset.Icc 1 p, coeffCov μ φ m n t := by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [covariance_comm, hcovB (hφ_lp m (Finset.mem_Icc.mpr ⟨Nat.zero_le _,
      (Finset.mem_Icc.mp hm).2⟩))]
    exact congrArg (μy * ·) (Finset.sum_congr rfl fun n _ ↦ by rw [covariance_comm, coeffCov_def])
  rw [hAA, hAC, hBA, hBC, hBB, grcInnovationVar_def, Finset.sum_add_distrib]; ring
/-- Second moment $\mathbb{E}[w_t^2] = \sigma^2$ (`grcInnovationVar`). -/
theorem integral_sq_grcCenteredInnov [IsProbabilityMeasure μ]
    (hmean_φ : ∀ m ∈ Finset.Icc 0 p, ∫ ω, φ m t ω ∂μ = φBar m) (hmean_ε : ∫ ω, ε t ω ∂μ = 0)
    (hφ_lp : ∀ m ∈ Finset.Icc 0 p, MemLp (φ m t) 2 μ) (hε_lp : MemLp (ε t) 2 μ) :
    ∫ ω, (grcCenteredInnov p φ φBar ε μy t ω) ^ 2 ∂μ = grcInnovationVar μ p φ ε t μy := by
  have hw := memLp_grcCenteredInnov (φBar := φBar) (μy := μy) hφ_lp hε_lp
  rw [← variance_of_integral_eq_zero hw.aemeasurable (integral_grcCenteredInnov (μy := μy) hmean_φ
      hmean_ε (fun m hm ↦ (hφ_lp m hm).integrable one_le_two) (hε_lp.integrable one_le_two)),
    variance_grcCenteredInnov hmean_ε hφ_lp hε_lp]
section GrcSecondMoments
variable [IsProbabilityMeasure μ]
  (hy : ∀ ω, y t ω = φ 0 t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - m) ω) + ε t ω)
  (hmean_φ : ∀ m ∈ Finset.Icc 0 p, ∫ ω, φ m t ω ∂μ = φBar m) (hmean_ε : ∫ ω, ε t ω ∂μ = 0)
  (hφ_lp : ∀ m ∈ Finset.Icc 0 p, MemLp (φ m t) 2 μ) (hε_lp : MemLp (ε t) 2 μ)
include hy hmean_φ hmean_ε hφ_lp hε_lp
section KronEq
variable (hp : 1 ≤ p) (hmean_y : ∀ m ∈ Finset.Icc 0 p, ∫ ω, y (t - m) ω ∂μ = μy)
  (hy_lp : ∀ m ∈ Finset.Icc 0 p, MemLp (y (t - m)) 2 μ)
  (hcov_y : ∀ i j : Fin p,
    cov[y (t - (i : ℕ)), y (t - (j : ℕ)); μ] = γ ((i : ℤ) - (j : ℤ)).natAbs)
  (hcov_y_prev : ∀ i j : Fin p,
    cov[y (t - 1 - (i : ℕ)), y (t - 1 - (j : ℕ)); μ] = γ ((i : ℤ) - (j : ℤ)).natAbs)
  (hindep : IndepFun (fun ω ↦ (fun j : Fin (p + 1) ↦ φ j t ω, ε t ω))
    (fun ω (j : Fin p) ↦ y (t - ((j : ℕ) + 1 : ℕ)) ω) μ)
include hp hmean_y hy_lp hcov_y hcov_y_prev hindep
/-- **Vectorized Kronecker second-moment equation** for a weakly stationary GRC-AR($p$) process:
$(I_{p^2} - \mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}])\, v = \sigma^2 e_{(0,0)}$. -/
theorem grc_kron_covariance_eq :
    (1 - expectedKronCompanion μ p φ t) *ᵥ
        (fun i : Fin p × Fin p ↦ γ ((i.1 : ℤ) - (i.2 : ℤ)).natAbs) =
      grcInnovationVar μ p φ ε t μy • Pi.single (⟨0, hp⟩, ⟨0, hp⟩) (1 : ℝ) := by
  let z : ℤ → Ω → ℝ := fun r ω ↦ y r ω - μy; let w : Ω → ℝ := grcCenteredInnov p φ φBar ε μy t
  let Φ : Ω → Matrix (Fin p) (Fin p) ℝ := fun ω ↦ companionMatrix p (fun m r ↦ φ m r ω) t
  have hbal := grc_mean_balance hy hmean_y hmean_φ hmean_ε
    (fun m hm ↦ indepFun_coeff_lag_of_tuple_indep hindep hm)
    (fun m hm ↦ (hφ_lp m hm).integrable one_le_two) (fun m hm ↦ (hy_lp m
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Finset.mem_Icc.mp hm).2⟩)).integrable one_le_two)
    (hε_lp.integrable one_le_two)
  have hstate : ∀ ω (i : Fin p), z (t - (i : ℕ)) ω =
      (∑ j : Fin p, Φ ω i j * z (t - 1 - (j : ℕ)) ω) + e0Vec p (w ω) i := fun ω i ↦ by
    have hrec : z t ω = 0 + (∑ m ∈ Finset.Icc 1 p, φ m t ω * z (t - m) ω) + w ω := by
      simpa [z, w, zero_add] using grc_centered_rec (hy ω) hbal
    simpa [stateVec_apply, Matrix.mulVec, dotProduct, zero_add, Φ] using congrFun
      (stateVec_eq_companionMatrix_mulVec_add (φ := fun m r ↦ φ m r ω) (y := fun r ↦ z r ω)
        (drift := fun _ ↦ 0) (u := fun _ ↦ w ω) hrec) i
  let ΦX : Fin p → Fin p → (Fin (p + 1) → ℝ) × ℝ → ℝ := fun i j x ↦
    if (i : ℕ) = 0 then x.1 ⟨(j : ℕ) + 1, by omega⟩ else if (j : ℕ) + 1 = (i : ℕ) then 1 else 0
  have hΦ_m : ∀ i j, Measurable (ΦX i j) := fun i j ↦ by
    dsimp only [ΦX]; split_ifs
    exacts [(measurable_pi_apply _).comp measurable_fst, measurable_const, measurable_const]
  have hΦ_lp : ∀ i j : Fin p, MemLp (fun ω ↦ Φ ω i j) 2 μ := fun i j ↦ by
    rw [show (fun ω ↦ Φ ω i j) = if (i : ℕ) = 0 then φ ((j : ℕ) + 1) t
        else fun _ ↦ if (j : ℕ) + 1 = (i : ℕ) then 1 else 0 by
      ext ω; simp only [Φ, companionMatrix_apply]; split_ifs <;> rfl]
    split_ifs
    exacts [hφ_lp _ (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩), memLp_const _, memLp_const _]
  have hw_lp : MemLp w 2 μ := memLp_grcCenteredInnov hφ_lp hε_lp
  have hz_m : ∀ j : Fin p, Measurable fun v : Fin p → ℝ ↦ v j - μy := fun j ↦
    (measurable_pi_apply j).sub measurable_const
  have hz_sub : ∀ j : Fin p, t - 1 - ((j : ℕ) : ℤ) = t - (((j : ℕ) + 1 : ℕ) : ℤ) := fun _ ↦ by
    push_cast; ring
  have hz_lp : ∀ j : Fin p, MemLp (fun ω ↦ z (t - 1 - (j : ℕ)) ω) 2 μ := fun j ↦ by
    simp only [z, hz_sub j]
    exact (hy_lp _ (Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)).sub (memLp_const μy)
  ext ⟨i₁, i₂⟩
  have hquad : ∀ j : Fin p × Fin p,
      Integrable (fun ω ↦ (Φ ω i₁ j.1 * Φ ω i₂ j.2) *
        (z (t - 1 - (j.1 : ℕ)) ω * z (t - 1 - (j.2 : ℕ)) ω)) μ ∧
      ∫ ω, (Φ ω i₁ j.1 * Φ ω i₂ j.2) * (z (t - 1 - (j.1 : ℕ)) ω * z (t - 1 - (j.2 : ℕ)) ω) ∂μ =
        expectedKronCompanion μ p φ t (i₁, i₂) j * γ ((j.1 : ℤ) - (j.2 : ℤ)).natAbs :=
    fun ⟨j₁, j₂⟩ ↦ by
      have hi : IndepFun (fun ω ↦ Φ ω i₁ j₁ * Φ ω i₂ j₂)
          (fun ω ↦ z (t - 1 - (j₁ : ℕ)) ω * z (t - 1 - (j₂ : ℕ)) ω) μ := by
        convert hindep.comp ((hΦ_m i₁ j₁).mul (hΦ_m i₂ j₂)) ((hz_m j₁).mul (hz_m j₂)) using 1
        · ext ω; simp [ΦX, Φ, companionMatrix_apply]
        · ext ω; simp only [Function.comp_def, Pi.mul_apply, z, hz_sub]
      have hL := (hΦ_lp i₁ j₁).integrable_mul (hΦ_lp i₂ j₂)
      have hR := (hz_lp j₁).integrable_mul (hz_lp j₂)
      exact ⟨hi.integrable_mul hL hR, by
        rw [hi.integral_fun_mul_eq_mul_integral hL.aestronglyMeasurable hR.aestronglyMeasurable,
          expectedKronCompanion_apply, ← hcov_y_prev j₁ j₂, covariance, hz_sub j₁, hz_sub j₂,
          hmean_y _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, j₁.isLt⟩),
          hmean_y _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, j₂.isLt⟩)]⟩
  have hcross : ∀ a b j : Fin p,
      Integrable (fun ω ↦ (Φ ω a j * e0Vec p (w ω) b) * z (t - 1 - (j : ℕ)) ω) μ ∧
      ∫ ω, (Φ ω a j * e0Vec p (w ω) b) * z (t - 1 - (j : ℕ)) ω ∂μ = 0 := fun a b j ↦ by
    have he0_m : Measurable fun x : (Fin (p + 1) → ℝ) × ℝ ↦
        e0Vec p (centeredInnovOfTuple p φBar μy x) b := by
      simp only [e0Vec_apply]; split_ifs
      exacts [measurable_centeredInnovOfTuple p φBar μy, measurable_const]
    have hi : IndepFun (fun ω ↦ Φ ω a j * e0Vec p (w ω) b) (fun ω ↦ z (t - 1 - (j : ℕ)) ω) μ := by
      convert hindep.comp ((hΦ_m a j).mul he0_m) (hz_m j) using 1
      · ext ω; simp [ΦX, Φ, companionMatrix_apply, centeredInnovOfTuple_eq, w]
      · ext ω; simp only [Function.comp_def, z, hz_sub]
    have he0_lp : MemLp (fun ω ↦ e0Vec p (w ω) b) 2 μ := by
      rw [show (fun ω ↦ e0Vec p (w ω) b) = if (b : ℕ) = 0 then w else fun _ ↦ 0 by
        ext ω; simp only [e0Vec_apply]; split_ifs <;> rfl]
      split_ifs; exacts [hw_lp, memLp_const _]
    have hL := (hΦ_lp a j).integrable_mul he0_lp; have hR := (hz_lp j).integrable one_le_two
    have hjm : (j : ℕ) + 1 ∈ Finset.Icc 0 p := Finset.mem_Icc.mpr ⟨Nat.zero_le _, j.isLt⟩
    exact ⟨hi.integrable_mul hL hR, by
      rw [hi.integral_fun_mul_eq_mul_integral hL.aestronglyMeasurable hR.aestronglyMeasurable,
        show ∫ ω, z (t - 1 - (j : ℕ)) ω ∂μ = 0 by
          simp only [z, hz_sub j]
          rw [integral_sub ((hy_lp _ hjm).integrable one_le_two) (integrable_const _),
            integral_const, probReal_univ, one_smul, hmean_y _ hjm, sub_self], mul_zero]⟩
  have hsq_pt : (fun ω ↦ e0Vec p (w ω) i₁ * e0Vec p (w ω) i₂) =
      if (i₁ : ℕ) = 0 ∧ (i₂ : ℕ) = 0 then fun ω ↦ (w ω) ^ 2 else fun _ ↦ 0 := by
    ext ω; simp only [e0Vec_apply]
    by_cases h1 : (i₁ : ℕ) = 0 <;> by_cases h2 : (i₂ : ℕ) = 0 <;> simp [h1, h2, sq]
  have hsq_val : ∫ ω, e0Vec p (w ω) i₁ * e0Vec p (w ω) i₂ ∂μ =
      (grcInnovationVar μ p φ ε t μy • Pi.single (⟨0, hp⟩, ⟨0, hp⟩) (1 : ℝ)) (i₁, i₂) := by
    rw [hsq_pt]; simp only [Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases h1 : (i₁ : ℕ) = 0 ∧ (i₂ : ℕ) = 0
    · simp only [h1, ↓reduceIte, show (i₁, i₂) = (⟨0, hp⟩, ⟨0, hp⟩) from
        Prod.ext (Fin.ext h1.1) (Fin.ext h1.2), mul_one]
      exact integral_sq_grcCenteredInnov hmean_φ hmean_ε hφ_lp hε_lp
    · simp [h1, show (i₁, i₂) ≠ (⟨0, hp⟩, ⟨0, hp⟩) from fun h ↦ h1 ⟨congrArg
        (fun x : Fin p × Fin p ↦ (x.1 : ℕ)) h, congrArg (fun x : Fin p × Fin p ↦ (x.2 : ℕ)) h⟩]
  have hval : γ ((i₁ : ℤ) - (i₂ : ℤ)).natAbs = (expectedKronCompanion μ p φ t *ᵥ
        (fun j : Fin p × Fin p ↦ γ ((j.1 : ℤ) - (j.2 : ℤ)).natAbs)) (i₁, i₂) +
      (grcInnovationVar μ p φ ε t μy • Pi.single (⟨0, hp⟩, ⟨0, hp⟩) (1 : ℝ)) (i₁, i₂) := by
    rw [← hcov_y i₁ i₂, covariance, hmean_y _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩),
      hmean_y _ (Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩)]
    change ∫ ω, z (t - (i₁ : ℕ)) ω * z (t - (i₂ : ℕ)) ω ∂μ = _
    have hexp : ∀ ω, z (t - (i₁ : ℕ)) ω * z (t - (i₂ : ℕ)) ω =
        (∑ j : Fin p × Fin p, (Φ ω i₁ j.1 * Φ ω i₂ j.2) *
            (z (t - 1 - (j.1 : ℕ)) ω * z (t - 1 - (j.2 : ℕ)) ω)) +
          (∑ j : Fin p, (Φ ω i₁ j * e0Vec p (w ω) i₂) * z (t - 1 - (j : ℕ)) ω) +
          (∑ j : Fin p, (Φ ω i₂ j * e0Vec p (w ω) i₁) * z (t - 1 - (j : ℕ)) ω) +
        e0Vec p (w ω) i₁ * e0Vec p (w ω) i₂ := fun ω ↦ by
      rw [hstate ω i₁, hstate ω i₂, add_mul, mul_add, mul_add, Finset.sum_mul_sum,
        ← Fintype.sum_prod_type', Finset.sum_mul, Finset.mul_sum, ← add_assoc]
      exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring))
        (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
    simp_rw [hexp]
    have hq := integrable_finsetSum (Finset.univ : Finset (Fin p × Fin p)) fun j _ ↦ (hquad j).1
    have hc1 := integrable_finsetSum (Finset.univ : Finset (Fin p)) fun j _ ↦ (hcross i₁ i₂ j).1
    have hc2 := integrable_finsetSum (Finset.univ : Finset (Fin p)) fun j _ ↦ (hcross i₂ i₁ j).1
    have h12 : Integrable (fun ω ↦ (∑ j : Fin p × Fin p, (Φ ω i₁ j.1 * Φ ω i₂ j.2) *
        (z (t - 1 - (j.1 : ℕ)) ω * z (t - 1 - (j.2 : ℕ)) ω)) +
        ∑ j : Fin p, (Φ ω i₁ j * e0Vec p (w ω) i₂) * z (t - 1 - (j : ℕ)) ω) μ := hq.add hc1
    have h123 : Integrable (fun ω ↦ ((∑ j : Fin p × Fin p, (Φ ω i₁ j.1 * Φ ω i₂ j.2) *
        (z (t - 1 - (j.1 : ℕ)) ω * z (t - 1 - (j.2 : ℕ)) ω)) +
        ∑ j : Fin p, (Φ ω i₁ j * e0Vec p (w ω) i₂) * z (t - 1 - (j : ℕ)) ω) +
        ∑ j : Fin p, (Φ ω i₂ j * e0Vec p (w ω) i₁) * z (t - 1 - (j : ℕ)) ω) μ := h12.add hc2
    have hsq_int : Integrable (fun ω ↦ e0Vec p (w ω) i₁ * e0Vec p (w ω) i₂) μ := by
      rw [hsq_pt]; split_ifs; exacts [hw_lp.integrable_sq, integrable_zero _ _ _]
    rw [integral_add h123 hsq_int, integral_add h12 hc2, integral_add hq hc1,
      integral_finsetSum _ (fun j _ ↦ (hquad j).1),
      integral_finsetSum _ (fun j _ ↦ (hcross i₁ i₂ j).1),
      integral_finsetSum _ (fun j _ ↦ (hcross i₂ i₁ j).1), hsq_val,
      Finset.sum_eq_zero (fun j _ ↦ (hcross i₁ i₂ j).2),
      Finset.sum_eq_zero (fun j _ ↦ (hcross i₂ i₁ j).2), add_zero, add_zero]
    exact congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ (hquad j).2)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]; linarith
private lemma grc_autocov_lt_of_isUnit
    (hunit : IsUnit (1 - expectedKronCompanion μ p φ t)) {ℓ : ℕ} (hℓ : ℓ < p) :
    γ ℓ = (1 - expectedKronCompanion μ p φ t)⁻¹ (⟨ℓ, hℓ⟩, ⟨0, hp⟩) (⟨0, hp⟩, ⟨0, hp⟩) *
      grcInnovationVar μ p φ ε t μy := by
  have hrow := congrFun (solve_inv_mulVec ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
    (grc_kron_covariance_eq hy hmean_φ hmean_ε hφ_lp hε_lp hp hmean_y hy_lp
      hcov_y hcov_y_prev hindep)) (⟨ℓ, hℓ⟩, ⟨0, hp⟩)
  simp only [Nat.cast_zero, sub_zero, Int.natAbs_natCast, Matrix.mulVec_smul, Pi.smul_apply,
    smul_eq_mul, Matrix.mulVec_single_one, Matrix.col_apply] at hrow; rw [hrow, mul_comm]
/-- **Autocovariance formula for short lags $0 \le \ell < p$** under
$\lambda_{\max}[\mathbb{E}(\mathbf{\Phi}_t^{\otimes 2})] < 1$. -/
theorem grc_autocov_lt (hcond : spectralRadiusLtOne (expectedKronCompanion μ p φ t))
    {ℓ : ℕ} (hℓ : ℓ < p) :
    γ ℓ = (1 - expectedKronCompanion μ p φ t)⁻¹ (⟨ℓ, hℓ⟩, ⟨0, hp⟩) (⟨0, hp⟩, ⟨0, hp⟩) *
        grcInnovationVar μ p φ ε t μy ∧
      γ ℓ = (1 - expectedKronCompanion μ p φ t)⁻¹ (⟨0, hp⟩, ⟨ℓ, hℓ⟩) (⟨0, hp⟩, ⟨0, hp⟩) *
        grcInnovationVar μ p φ ε t μy := by
  have hunit := isUnit_one_sub_of_spectralRadiusLtOne hcond
  have h1 := grc_autocov_lt_of_isUnit hy hmean_φ hmean_ε hφ_lp hε_lp hp hmean_y hy_lp hcov_y
    hcov_y_prev hindep hunit hℓ
  exact ⟨h1, by rw [h1, inv_one_sub_expectedKronCompanion_swap μ p φ t hunit
    (⟨ℓ, hℓ⟩, ⟨0, hp⟩) (⟨0, hp⟩, ⟨0, hp⟩)]⟩
end KronEq

/-- **Yule–Walker recurrence** for a weakly stationary GRC-AR($p$) process:
$\gamma(|\ell|) = \sum_{m=1}^p \bar{\phi}_m \gamma(|\ell - m|)$. -/
theorem grc_yule_walker (hmean_y : ∀ r : ℤ, ∫ ω, y r ω ∂μ = μy)
    (hy_lp : ∀ r : ℤ, MemLp (y r) 2 μ)
    (hcov_y : ∀ u v : ℤ, cov[y u, y v; μ] = γ (u - v).natAbs) {ℓ : ℤ}
    (hindep : IndepFun (fun ω ↦ (fun j : Fin (p + 1) ↦ φ j t ω, ε t ω))
      (fun ω ↦ (fun j : Fin p ↦ y (t - ((j : ℕ) + 1 : ℕ)) ω, y (t - ℓ) ω)) μ) :
    γ ℓ.natAbs = ∑ m ∈ Finset.Icc 1 p, φBar m * γ (ℓ - m).natAbs := by
  let z : ℤ → Ω → ℝ := fun r ω ↦ y r ω - μy; let w : Ω → ℝ := grcCenteredInnov p φ φBar ε μy t
  have hbal := grc_mean_balance hy (fun _ _ ↦ hmean_y _) hmean_φ hmean_ε
    (fun m hm ↦ indepFun_coeff_lag_of_tuple_indep (hindep.comp measurable_id measurable_fst) hm)
    (fun m hm ↦ (hφ_lp m hm).integrable one_le_two) (fun _ _ ↦ (hy_lp _).integrable one_le_two)
    (hε_lp.integrable one_le_two)
  have hz_cov : ∀ u v : ℤ, ∫ ω, z u ω * z v ω ∂μ = γ (u - v).natAbs := fun u v ↦ by
    rw [← hcov_y u v, covariance, hmean_y u, hmean_y v]
  have hterm : ∀ m ∈ Finset.Icc 1 p,
      Integrable (fun ω ↦ φ m t ω * (z (t - m) ω * z (t - ℓ) ω)) μ ∧
      ∫ ω, φ m t ω * (z (t - m) ω * z (t - ℓ) ω) ∂μ = φBar m * γ (ℓ - m).natAbs := fun m hm ↦ by
    obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
    let idx1 : Fin (p + 1) := ⟨m, by omega⟩; let idx2 : Fin p := ⟨m - 1, by omega⟩
    have hi : IndepFun (φ m t) (fun ω ↦ z (t - m) ω * z (t - ℓ) ω) μ := by
      convert hindep.comp ((measurable_pi_apply idx1).comp measurable_fst)
        ((((measurable_pi_apply idx2).comp measurable_fst).sub (measurable_const (a := μy))).mul
          (measurable_snd.sub (measurable_const (a := μy)))) using 1
      · rfl
      · ext ω; change (y (t - (m : ℤ)) ω - μy) * (y (t - ℓ) ω - μy) =
          (y (t - (((m - 1 : ℕ) + 1 : ℕ) : ℤ)) ω - μy) * (y (t - ℓ) ω - μy)
        rw [show t - (((m - 1 : ℕ) + 1 : ℕ) : ℤ) = t - (m : ℤ) by omega]
    have hm0 : m ∈ Finset.Icc 0 p := Finset.mem_Icc.mpr ⟨Nat.zero_le _, hmp⟩
    have hφi := (hφ_lp m hm0).integrable one_le_two
    have hzzi := ((hy_lp (t - m)).sub (memLp_const μy)).integrable_mul
      ((hy_lp (t - ℓ)).sub (memLp_const μy))
    exact ⟨hi.integrable_mul hφi hzzi, by
      rw [hi.integral_fun_mul_eq_mul_integral hφi.aestronglyMeasurable hzzi.aestronglyMeasurable,
        hmean_φ m hm0, hz_cov (t - m) (t - ℓ)]; congr 2; omega⟩
  have hind_w : IndepFun w (z (t - ℓ)) μ := by
    convert hindep.comp (measurable_centeredInnovOfTuple p φBar μy)
      (measurable_snd.sub (measurable_const (a := μy))) using 1
    · ext ω; exact (centeredInnovOfTuple_eq p φ φBar ε μy t ω).symm
    · rfl
  have hw_i := (memLp_grcCenteredInnov (φBar := φBar) (μy := μy) hφ_lp hε_lp).integrable one_le_two
  have hz_i := ((hy_lp (t - ℓ)).sub (memLp_const μy)).integrable one_le_two
  have hwz_i : Integrable (fun ω ↦ w ω * z (t - ℓ) ω) μ := hind_w.integrable_mul hw_i hz_i
  rw [show γ ℓ.natAbs = ∫ ω, z t ω * z (t - ℓ) ω ∂μ by rw [hz_cov]; congr 2; ring,
    show (fun ω ↦ z t ω * z (t - ℓ) ω) = fun ω ↦
        (∑ m ∈ Finset.Icc 1 p, φ m t ω * (z (t - m) ω * z (t - ℓ) ω)) + w ω * z (t - ℓ) ω by
      ext ω; rw [show z t ω = (∑ m ∈ Finset.Icc 1 p, φ m t ω * z (t - m) ω) + w ω from
        grc_centered_rec (hy ω) hbal, add_mul, Finset.sum_mul]
      exact congrArg (· + _) (Finset.sum_congr rfl fun _ _ ↦ by ring),
    integral_add (integrable_finsetSum _ fun m hm ↦ (hterm m hm).1) hwz_i,
    integral_finsetSum _ fun m hm ↦ (hterm m hm).1,
    hind_w.integral_fun_mul_eq_mul_integral hw_i.aestronglyMeasurable hz_i.aestronglyMeasurable,
    integral_grcCenteredInnov hmean_φ hmean_ε (fun m hm ↦ (hφ_lp m hm).integrable one_le_two)
      (hε_lp.integrable one_le_two), zero_mul, add_zero]
  exact Finset.sum_congr rfl fun m hm ↦ (hterm m hm).2
end GrcSecondMoments

/-- **Autocovariance representation via fundamental solutions**: for $p \ge 1$ and every
$\ell \in \mathbb{N}$, $\gamma(\ell) = \sum_{m=1}^p \xi_\ell^{(m)} \gamma(m - 1)$. -/
theorem autocov_eq_sum_fundamentalSol (hp : 1 ≤ p)
    (hyw : ∀ ℓ : ℤ, 0 < ℓ → γ ℓ.natAbs = ∑ m ∈ Finset.Icc 1 p, φBar m * γ (ℓ - m).natAbs)
    (ℓ : ℕ) :
    γ ℓ = ∑ m ∈ Finset.Icc 1 p, fundamentalSol p (fun k _ ↦ φBar k) m ℓ 0 * γ (m - 1) := by
  let γZ : ℤ → ℝ := fun k ↦ γ k.natAbs
  have hsol := eq_homSol_add_parSol (p := p) (φ := fun k _ ↦ φBar k) (v := fun _ ↦ 0) (y := γZ)
    (s := 0) (fun k hk ↦ by rw [add_zero]; exact hyw k hk) (ℓ : ℤ) (by omega)
  rw [show parSol p (fun k _ ↦ φBar k) (fun _ ↦ 0) ℓ 0 = 0 by rw [parSol_def]; simp,
    add_zero, homSol_def] at hsol
  rw [show γ ℓ = γZ ℓ by simp [γZ], hsol]; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm1 := (Finset.mem_Icc.mp hm).1; congr 1; simp only [γZ]
  rw [show (0 : ℤ) + 1 - (m : ℤ) = -((m - 1 : ℕ) : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]
private lemma cov_lag_shift (hcov_y : ∀ u v : ℤ, cov[y u, y v; μ] = γ (u - v).natAbs)
    (d : ℤ) (i j : Fin p) :
    cov[y (d - (i : ℕ)), y (d - (j : ℕ)); μ] = γ ((i : ℤ) - (j : ℤ)).natAbs := by
  rw [hcov_y, show d - (i : ℕ) - (d - (j : ℕ)) = -((i : ℤ) - (j : ℤ)) by ring, Int.natAbs_neg]

/-- **Full GRC-AR($p$) autocovariance representation**: inverse Kronecker entries for
$0 \le \ell < p$ and banded-Hessenbergian fundamental-solution expansion for all $\ell$. -/
theorem grc_autocovariance [IsProbabilityMeasure μ] (hp : 1 ≤ p)
    (hy : ∀ ω, y t ω = φ 0 t ω + (∑ m ∈ Finset.Icc 1 p, φ m t ω * y (t - m) ω) + ε t ω)
    (hmean_y : ∀ r : ℤ, ∫ ω, y r ω ∂μ = μy)
    (hmean_φ : ∀ m ∈ Finset.Icc 0 p, ∫ ω, φ m t ω ∂μ = φBar m) (hmean_ε : ∫ ω, ε t ω ∂μ = 0)
    (hφ_lp : ∀ m ∈ Finset.Icc 0 p, MemLp (φ m t) 2 μ) (hε_lp : MemLp (ε t) 2 μ)
    (hy_lp : ∀ r : ℤ, MemLp (y r) 2 μ)
    (hcov_y : ∀ u v : ℤ, cov[y u, y v; μ] = γ (u - v).natAbs)
    (hindep : ∀ ℓ : ℤ, 0 < ℓ → IndepFun (fun ω ↦ (fun j : Fin (p + 1) ↦ φ j t ω, ε t ω))
      (fun ω ↦ (fun j : Fin p ↦ y (t - ((j : ℕ) + 1 : ℕ)) ω, y (t - ℓ) ω)) μ)
    (hcond : spectralRadiusLtOne (expectedKronCompanion μ p φ t)) :
    (∀ ℓ (hℓ : ℓ < p), γ ℓ = (1 - expectedKronCompanion μ p φ t)⁻¹ (⟨ℓ, hℓ⟩, ⟨0, hp⟩)
        (⟨0, hp⟩, ⟨0, hp⟩) * grcInnovationVar μ p φ ε t μy) ∧
      (∀ ℓ : ℕ, γ ℓ = ∑ m ∈ Finset.Icc 1 p,
        fundamentalSol p (fun k _ ↦ φBar k) m ℓ 0 * γ (m - 1)) :=
  ⟨fun _ hℓ ↦ (grc_autocov_lt hy hmean_φ hmean_ε hφ_lp hε_lp hp (fun _ _ ↦ hmean_y _)
      (fun _ _ ↦ hy_lp _) (cov_lag_shift hcov_y t) (cov_lag_shift hcov_y (t - 1))
      ((hindep 1 zero_lt_one).comp measurable_id measurable_fst) hcond hℓ).1,
    fun ℓ ↦ autocov_eq_sum_fundamentalSol hp
      (fun k hk ↦ grc_yule_walker hy hmean_φ hmean_ε hφ_lp hε_lp hmean_y hy_lp hcov_y
        (hindep k hk)) ℓ⟩

/-! #### Asymptotic Decay Remark and Order-2 Counterexamples -/

/-- For $p = 1$, $|\phi_1| < 1$ is equivalent to $\lim_{\ell \to \infty} \xi_\ell^{(1)} = 0$. -/
theorem grcMeanCond_one_iff_tendsto (φBar : ℕ → ℝ) :
    grcMeanCond 1 φBar ↔
      Tendsto (fun ℓ : ℕ ↦ principalDet 1 (fun m _ ↦ φBar m) ℓ 0) atTop (nhds 0) := by
  have hpow : ∀ ℓ : ℕ, principalDet 1 (fun m _ ↦ φBar m) ℓ 0 = (φBar 1) ^ ℓ := fun ℓ ↦ by
    rw [principalDet_arOne (fun m _ ↦ φBar m) (Int.natCast_nonneg ℓ), Finset.prod_const]; simp
  simp_rw [hpow, grcMeanCond_def, Finset.Icc_self, Finset.sum_singleton]
  refine ⟨fun h ↦ squeeze_zero_norm (fun _ ↦ by simp [Real.norm_eq_abs])
      (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) h), fun h ↦ ?_⟩
  by_contra hnot; obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp h) 1 zero_lt_one
  have hlt := hN N le_rfl; rw [Real.dist_eq, sub_zero, abs_pow] at hlt
  linarith [one_le_pow₀ (n := N) (not_lt.mp hnot)]
/-- Decay $\xi_\ell^{(1)} \to 0$ implies $\xi_\ell^{(m)} \to 0$ for every $m$. -/
theorem tendsto_fundamentalSol_zero_of_tendsto_principalDet
    (h : Tendsto (fun ℓ : ℕ ↦ principalDet p (fun k _ ↦ φBar k) ℓ 0) atTop (nhds 0)) (m : ℕ) :
    Tendsto (fun ℓ : ℕ ↦ fundamentalSol p (fun k _ ↦ φBar k) m ℓ 0) atTop (nhds 0) := by
  have hev : (fun ℓ : ℕ ↦ fundamentalSol p (fun k _ ↦ φBar k) m ℓ 0) =ᶠ[atTop]
      fun ℓ : ℕ ↦ ∑ r ∈ Finset.Icc 1 (p + 1 - m),
        φBar (m - 1 + r) * principalDet p (fun k _ ↦ φBar k) ((ℓ - r : ℕ) : ℤ) 0 := by
    filter_upwards [eventually_ge_atTop (p + 1)] with ℓ hℓ
    rw [fundamentalSol_of_lt _ _ _ (by omega)]; refine Finset.sum_congr rfl fun r hr ↦ congrArg _ ?_
    have hr2 := (Finset.mem_Icc.mp hr).2
    have hsh := principalDet_shift p (fun k _ ↦ φBar k) ((ℓ - r : ℕ) : ℤ) 0 (r : ℤ)
    rw [show ((ℓ - r : ℕ) : ℤ) + (r : ℤ) = (ℓ : ℤ) by omega] at hsh; exact hsh.symm
  rw [tendsto_congr' hev]
  simpa using tendsto_finsetSum (Finset.Icc 1 (p + 1 - m)) fun r _ ↦
    (h.comp (tendsto_sub_atTop_nat r)).const_mul (φBar (m - 1 + r))
/-- Decay $\xi_\ell^{(1)} \to 0$ implies $\gamma(\ell) \to 0$. -/
theorem tendsto_autocov_zero_of_tendsto_principalDet
    (hrep : ∀ ℓ : ℕ, γ ℓ = ∑ m ∈ Finset.Icc 1 p,
      fundamentalSol p (fun k _ ↦ φBar k) m ℓ 0 * γ (m - 1))
    (h : Tendsto (fun ℓ : ℕ ↦ principalDet p (fun k _ ↦ φBar k) ℓ 0) atTop (nhds 0)) :
    Tendsto γ atTop (nhds 0) := by
  rw [show γ = fun ℓ : ℕ ↦ ∑ m ∈ Finset.Icc 1 p,
      fundamentalSol p (fun k _ ↦ φBar k) m ℓ 0 * γ (m - 1) from funext hrep]
  simpa using tendsto_finsetSum (Finset.Icc 1 p) fun m _ ↦
    (tendsto_fundamentalSol_zero_of_tendsto_principalDet h m).mul_const (γ (m - 1))
private lemma ar2_widom_formula {a b : ℝ} (hab : a ≠ b) (ℓ : ℕ) :
    principalDet 2 (fun m _ ↦ if m = 1 then a + b else if m = 2 then -(a * b) else 0) ℓ 0 =
      (a ^ (ℓ + 1) - b ^ (ℓ + 1)) / (a - b) := by
  let c : ℕ → ℝ := fun m ↦ if m = 1 then a + b else if m = 2 then -(a * b) else 0
  have hinj : Function.Injective ![a, b] := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd hij hab | exact absurd hij.symm hab
  have hfac : (1 : Polynomial ℝ) - ∑ m ∈ Finset.Icc 1 2, Polynomial.C (c m) * Polynomial.X ^ m =
      ∏ m : Fin 2, (1 - Polynomial.C (![a, b] m) * Polynomial.X) := by
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide),
      Fin.prod_univ_two]
    simp only [c, Matrix.cons_val_zero, Matrix.cons_val_one, ↓reduceIte,
      show (2 : ℕ) ≠ 1 by decide, pow_one, pow_two, map_add, map_neg, map_mul]; ring
  have hw := principalDet_const_eq_widom (K := ℝ) (p := 2) (by omega) c ![a, b] hinj hfac 0 ℓ
  simp only [zero_add, Fin.sum_univ_two,
    show (Finset.univ : Finset (Fin 2)).erase 0 = {1} by decide,
    show (Finset.univ : Finset (Fin 2)).erase 1 = {0} by decide, Finset.prod_singleton,
    Matrix.cons_val_zero, Matrix.cons_val_one, show ℓ + 2 - 1 = ℓ + 1 by omega] at hw
  rw [hw, show b - a = -(a - b) by ring, div_neg, ← sub_eq_add_neg, ← sub_div]
/-- Forward counterexample to the order-$p$ remark: for $p = 2$, $\phi_1 = -3/2$, $\phi_2 = 1$,
Condition 2 holds ($|-3/2 + 1| = 1/2 < 1$), yet $\xi_\ell^{(1)}$ diverges unboundedly. -/
theorem grc_remark_counterexample_cond_not_tendsto :
    let c : ℕ → ℝ := fun m ↦ if m = 1 then -(3 / 2) else if m = 2 then 1 else 0
    grcMeanCond 2 c ∧
      ¬ Tendsto (fun ℓ : ℕ ↦ principalDet 2 (fun m _ ↦ c m) ℓ 0) atTop (nhds 0) := by
  intro c
  refine ⟨by rw [grcMeanCond_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide)]; norm_num [c], fun htend ↦ ?_⟩
  have hwid : ∀ ℓ : ℕ, principalDet 2 (fun m _ ↦ c m) ℓ 0 =
      (2 / 5 : ℝ) * ((1 / 2 : ℝ) ^ (ℓ + 1) - (-2 : ℝ) ^ (ℓ + 1)) := fun ℓ ↦ by
    rw [show c = fun m ↦ if m = 1 then (-2 : ℝ) + 1 / 2 else
          if m = 2 then -((-2 : ℝ) * (1 / 2)) else 0 by
            ext m; simp only [c]; split_ifs <;> norm_num,
      ar2_widom_formula (by norm_num : (-2 : ℝ) ≠ 1 / 2) ℓ]; ring
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) (2 / 5 : ℝ) (by norm_num)
  have hlt := hN N le_rfl; rw [Real.dist_eq, sub_zero, hwid N, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)] at hlt
  have h2ge : (2 : ℝ) ≤ |(-2 : ℝ) ^ (N + 1)| := by
    rw [abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hhalf : |(1 / 2 : ℝ) ^ (N + 1)| ≤ 1 := by
    rw [abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have htri := abs_sub_abs_le_abs_sub ((-2 : ℝ) ^ (N + 1)) ((1 / 2 : ℝ) ^ (N + 1))
  rw [abs_sub_comm] at htri; linarith
/-- Converse counterexample to the order-$p$ remark: for $p = 2$, $\phi_1 = -7/5$,
$\phi_2 = -12/25$, $\xi_\ell^{(1)} \to 0$ exponentially fast, yet Condition 2 fails
($|\phi_1 + \phi_2| = 47/25 > 1$). -/
theorem grc_remark_counterexample_tendsto_not_cond :
    let c : ℕ → ℝ := fun m ↦ if m = 1 then -(7 / 5) else if m = 2 then -(12 / 25) else 0
    ¬ grcMeanCond 2 c ∧
      Tendsto (fun ℓ : ℕ ↦ principalDet 2 (fun m _ ↦ c m) ℓ 0) atTop (nhds 0) := by
  intro c
  refine ⟨by rw [grcMeanCond_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide)]; norm_num [c], ?_⟩
  have hwid : ∀ ℓ : ℕ, principalDet 2 (fun m _ ↦ c m) ℓ 0 =
      (5 : ℝ) * ((-(3 / 5 : ℝ)) ^ (ℓ + 1) - (-(4 / 5 : ℝ)) ^ (ℓ + 1)) := fun ℓ ↦ by
    rw [show c = fun m ↦ if m = 1 then -(4 / 5 : ℝ) + -(3 / 5) else
          if m = 2 then -(-(4 / 5 : ℝ) * -(3 / 5)) else 0 by
            ext m; simp only [c]; split_ifs <;> norm_num,
      ar2_widom_formula (by norm_num : -(4 / 5 : ℝ) ≠ -(3 / 5)) ℓ]; ring
  simp_rw [hwid]
  have ht : ∀ r : ℝ, 0 ≤ r → r < 1 → Tendsto (fun ℓ : ℕ ↦ (-r) ^ (ℓ + 1)) atTop (nhds 0) :=
    fun r hr0 hr1 ↦ squeeze_zero_norm (fun _ ↦ by simp [abs_of_nonneg hr0])
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).comp (tendsto_add_atTop_nat 1))
  simpa using ((ht (3 / 5) (by norm_num) (by norm_num)).sub
    (ht (4 / 5) (by norm_num) (by norm_num))).const_mul (5 : ℝ)
end KroneckerCovariance

/-! ### 5. Explicit Closed-Form GRC-AR(2) Corollary -/
section GrcAr2

/-- Denominator $D = (1 - \phi_2^2)(1 - \bar{\phi}_{11} - \bar{\phi}_{22})
- 2 \bar{\phi}_{12} \phi_1 (1 + \phi_2)$ of the GRC-AR(2) inverse Kronecker entries. -/
def grcAr2Denom (φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ : ℝ) : ℝ :=
  (1 - φ₂ ^ 2) * (1 - φBar₁₁ - φBar₂₂) - 2 * φBar₁₂ * φ₁ * (1 + φ₂)
/-- Definitional formula for `grcAr2Denom`. -/
theorem grcAr2Denom_def (φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ : ℝ) :
    grcAr2Denom φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ =
      (1 - φ₂ ^ 2) * (1 - φBar₁₁ - φBar₂₂) - 2 * φBar₁₂ * φ₁ * (1 + φ₂) := rfl
/-- Explicit 4×4 form of $\mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}]$ for $p = 2$. -/
def grcAr2KronMatrix {R : Type*} [Zero R] [One R] (φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ : R) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) R :=
  Matrix.of fun i j ↦ match i.1.1, i.2.1, j.1.1, j.2.1 with
    | 0, 0, 0, 0 => φBar₁₁ | 0, 0, 0, 1 => φBar₁₂ | 0, 0, 1, 0 => φBar₁₂ | 0, 0, 1, 1 => φBar₂₂
    | 0, 1, 0, 0 => φ₁ | 0, 1, 1, 0 => φ₂ | 1, 0, 0, 0 => φ₁ | 1, 0, 0, 1 => φ₂
    | 1, 1, 0, 0 => 1 | _, _, _, _ => 0
private def fin2ProdEquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.1 + p.2.1, by omega⟩
  invFun k := (⟨k.1 / 2, by omega⟩, ⟨k.1 % 2, by omega⟩)
  left_inv p := by ext <;> dsimp <;> omega
  right_inv k := by ext; dsimp; omega
private lemma det_scalar_sub_grcAr2KronMatrix {R : Type*} [CommRing R]
    (φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ x : R) :
    (Matrix.scalar (Fin 2 × Fin 2) x - grcAr2KronMatrix φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂).det =
      (x + φ₂) * ((x - φ₂) * (x ^ 2 - φBar₁₁ * x - φBar₂₂) - 2 * φBar₁₂ * φ₁ * x) := by
  let M : Matrix (Fin 4) (Fin 4) R :=
    (Matrix.scalar (Fin 2 × Fin 2) x - grcAr2KronMatrix φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂).submatrix
      fin2ProdEquivFin4.symm fin2ProdEquivFin4.symm
  rw [(Matrix.det_submatrix_equiv_self fin2ProdEquivFin4.symm _).symm, Matrix.det_succ_row_zero M]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply, M,
    fin2ProdEquivFin4, Equiv.coe_fn_symm_mk, Matrix.sub_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply, grcAr2KronMatrix, Fin.succAbove_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two]
  norm_num [Fin.succAbove]; ring
/-- Positivity of $D$ and $\varphi_{1,1} = (1 - \phi_2^2) / D$ under $|\phi_2| < 1$ and
$1 - \frac{2 \bar{\phi}_{12} \phi_1}{1 - \phi_2} > \bar{\phi}_{11} + \bar{\phi}_{22}$. -/
theorem grcAr2_denom_pos_of_cond {φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ : ℝ}
    (hφ₂ : |φ₂| < 1) (hineq : 1 - 2 * φBar₁₂ * φ₁ / (1 - φ₂) > φBar₁₁ + φBar₂₂) :
    0 < grcAr2Denom φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ ∧
      0 < (1 - φ₂ ^ 2) / grcAr2Denom φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hφ₂
  have h1m : 0 < 1 - φ₂ := by linarith
  have hsq : 0 < 1 - φ₂ ^ 2 := by nlinarith
  have hpos : 0 < grcAr2Denom φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ := by
    rw [show grcAr2Denom φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ =
        (1 - φ₂ ^ 2) * (1 - 2 * φBar₁₂ * φ₁ / (1 - φ₂) - φBar₁₁ - φBar₂₂) by
      rw [grcAr2Denom_def]; field_simp [ne_of_gt h1m]; ring]
    exact mul_pos hsq (by linarith)
  exact ⟨hpos, div_pos hsq hpos⟩
private lemma grcAr2_mulVec_col_zero {φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂ D : ℝ}
    (hDeq : D = grcAr2Denom φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂) (hD : D ≠ 0) :
    (1 - grcAr2KronMatrix φ₁ φ₂ φBar₁₁ φBar₂₂ φBar₁₂) *ᵥ
      (fun i : Fin 2 × Fin 2 ↦ if i.1 = i.2 then (1 - φ₂ ^ 2) / D else φ₁ * (1 + φ₂) / D) =
      Pi.single ((0 : Fin 2), (0 : Fin 2)) 1 := by
  ext ⟨i₁, i₂⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Pi.single_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  fin_cases i₁ <;> fin_cases i₂ <;>
    (simp only [grcAr2KronMatrix, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.val_zero, Fin.val_one, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false,
      and_true, and_self, zero_sub, neg_mul, sub_zero, zero_mul, one_mul, add_zero, zero_add];
      field_simp [hD]; rw [hDeq, grcAr2Denom_def]; ring)
/-- For order $p = 2$, $\xi_\ell^{(2)} = \phi_2 \xi_{\ell - 1}^{(1)}$ for every $\ell \ge 1$. -/
theorem grcAr2_fundamentalSol_two (φBar : ℕ → ℝ) {ℓ : ℤ} (hℓ : 1 ≤ ℓ) :
    fundamentalSol 2 (fun k _ ↦ φBar k) 2 ℓ 0 =
      φBar 2 * fundamentalSol 2 (fun k _ ↦ φBar k) 1 (ℓ - 1) 0 := by
  rw [fundamentalSol_of_lt _ _ _ (by omega), show Finset.Icc 1 (2 + 1 - 2) = {1} by decide,
    Finset.sum_singleton, zero_add, fundamentalSol_one]
  exact congrArg _ (by simpa using (principalDet_shift 2 (fun k _ ↦ φBar k) (ℓ - 1) 0 1).symm)
/-- Explicit tridiagonal structure of `principalMatrix 2 (fun k _ ↦ φBar k) ℓ 0`. -/
theorem grcAr2_principalMatrix_tridiagonal (φBar : ℕ → ℝ) (ℓ : ℕ) (i j : Fin ((ℓ : ℤ) - 0).toNat) :
    principalMatrix 2 (fun k _ ↦ φBar k) ℓ 0 i j =
      if (j : ℕ) = (i : ℕ) + 1 then -1 else if (j : ℕ) = (i : ℕ) then φBar 1
      else if (i : ℕ) = (j : ℕ) + 1 then φBar 2 else 0 := by
  simp only [principalMatrix_apply]
  split_ifs <;> first | rfl | (exfalso; omega) | (congr 1; omega)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- Identification of `expectedKronCompanion μ 2 φ t` with `grcAr2KronMatrix`. -/
theorem expectedKronCompanion_two_eq (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) :
    expectedKronCompanion μ 2 φ t = grcAr2KronMatrix (meanCoeff μ φ 1 t) (meanCoeff μ φ 2 t)
      (coeffSecondMoment μ φ 1 1 t) (coeffSecondMoment μ φ 2 2 t)
      (coeffSecondMoment μ φ 1 2 t) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [expectedKronCompanion_apply, grcAr2KronMatrix, companionMatrix_apply,
      meanCoeff_def, coeffSecondMoment_def, mul_comm]
/-- Exact degree-4 factorization of the complex characteristic polynomial of
$\mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}]$ for GRC-AR(2). -/
theorem grcAr2_charpoly_eval (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) (x : ℂ) :
    ((expectedKronCompanion μ 2 φ t).map (algebraMap ℝ ℂ)).charpoly.eval x =
      (x + (meanCoeff μ φ 2 t : ℂ)) *
        ((x - (meanCoeff μ φ 2 t : ℂ)) *
          (x ^ 2 - (coeffSecondMoment μ φ 1 1 t : ℂ) * x - (coeffSecondMoment μ φ 2 2 t : ℂ)) -
          2 * (coeffSecondMoment μ φ 1 2 t : ℂ) * (meanCoeff μ φ 1 t : ℂ) * x) := by
  rw [Matrix.eval_charpoly, expectedKronCompanion_two_eq,
    show (grcAr2KronMatrix (meanCoeff μ φ 1 t) (meanCoeff μ φ 2 t)
        (coeffSecondMoment μ φ 1 1 t) (coeffSecondMoment μ φ 2 2 t)
        (coeffSecondMoment μ φ 1 2 t)).map (algebraMap ℝ ℂ) =
      grcAr2KronMatrix (meanCoeff μ φ 1 t : ℂ) (meanCoeff μ φ 2 t : ℂ)
        (coeffSecondMoment μ φ 1 1 t : ℂ) (coeffSecondMoment μ φ 2 2 t : ℂ)
        (coeffSecondMoment μ φ 1 2 t : ℂ) by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> simp [grcAr2KronMatrix]]
  exact det_scalar_sub_grcAr2KronMatrix _ _ _ _ _ x
/-- Exact determinant identity $\det(I_4 - \mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}]) = D$. -/
theorem grcAr2_det_one_sub_expectedKronCompanion (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ) :
    (1 - expectedKronCompanion μ 2 φ t).det =
      grcAr2Denom (meanCoeff μ φ 1 t) (meanCoeff μ φ 2 t) (coeffSecondMoment μ φ 1 1 t)
        (coeffSecondMoment μ φ 2 2 t) (coeffSecondMoment μ φ 1 2 t) := by
  rw [expectedKronCompanion_two_eq,
    show (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) = Matrix.scalar _ (1 : ℝ) by
      ext i j; simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply],
    det_scalar_sub_grcAr2KronMatrix, grcAr2Denom_def]; ring
/-- Spectral-radius stability for GRC-AR(2) implies $|\phi_2| < 1$. -/
theorem grcAr2_abs_phi2_lt_one_of_spectralRadiusLtOne {φ : ℕ → ℤ → Ω → ℝ} {t : ℤ}
    (hcond : spectralRadiusLtOne (expectedKronCompanion μ 2 φ t)) : |meanCoeff μ φ 2 t| < 1 := by
  have hroot : Polynomial.IsRoot
      ((expectedKronCompanion μ 2 φ t).map (algebraMap ℝ ℂ)).charpoly
      (-(meanCoeff μ φ 2 t : ℂ)) := by rw [Polynomial.IsRoot, grcAr2_charpoly_eval]; simp
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (spectralRadiusLtOne_iff_charpoly _).mp hcond _ hroot
/-- Explicit column-`(0, 0)` entries $\varphi_{1,1} = (1 - \phi_2^2) / D$,
$\varphi_{2,1} = \phi_1 (1 + \phi_2) / D$ of $(I_4 - \mathbb{E}[\mathbf{\Phi}_t^{\otimes 2}])^{-1}$.
-/
theorem grcAr2_inv_col_zero (φ : ℕ → ℤ → Ω → ℝ) (t : ℤ)
    (hD : grcAr2Denom (meanCoeff μ φ 1 t) (meanCoeff μ φ 2 t) (coeffSecondMoment μ φ 1 1 t)
        (coeffSecondMoment μ φ 2 2 t) (coeffSecondMoment μ φ 1 2 t) ≠ 0) :
    let D := grcAr2Denom (meanCoeff μ φ 1 t) (meanCoeff μ φ 2 t) (coeffSecondMoment μ φ 1 1 t)
        (coeffSecondMoment μ φ 2 2 t) (coeffSecondMoment μ φ 1 2 t)
    (1 - expectedKronCompanion μ 2 φ t)⁻¹ ((0 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) =
        (1 - (meanCoeff μ φ 2 t) ^ 2) / D ∧
      (1 - expectedKronCompanion μ 2 φ t)⁻¹ ((1 : Fin 2), (0 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) =
        meanCoeff μ φ 1 t * (1 + meanCoeff μ φ 2 t) / D ∧
      (1 - expectedKronCompanion μ 2 φ t)⁻¹ ((0 : Fin 2), (1 : Fin 2)) ((0 : Fin 2), (0 : Fin 2)) =
        meanCoeff μ φ 1 t * (1 + meanCoeff μ φ 2 t) / D := by
  intro D
  have hdet : IsUnit (1 - expectedKronCompanion μ 2 φ t).det := by
    rw [grcAr2_det_one_sub_expectedKronCompanion]; exact isUnit_iff_ne_zero.mpr hD
  have hmv := grcAr2_mulVec_col_zero (D := D) rfl hD; rw [← expectedKronCompanion_two_eq] at hmv
  have hv := solve_inv_mulVec hdet hmv
  exact ⟨by simpa [Matrix.mulVec_single_one] using (congrFun hv (0, 0)).symm,
    by simpa [Matrix.mulVec_single_one] using (congrFun hv (1, 0)).symm,
    by simpa [Matrix.mulVec_single_one] using (congrFun hv (0, 1)).symm⟩
/-- **GRC-AR(2) autocovariance corollary**: closed-form lags $\gamma(0)$, $\gamma(1)$, and
fundamental-solution expansion $\gamma(\ell) = \xi_\ell^{(1)} \gamma(0) +
\xi_\ell^{(2)} \gamma(1)$. -/
theorem grcAr2_autocovariance {φ : ℕ → ℤ → Ω → ℝ} {ε y : ℤ → Ω → ℝ} {φBar : ℕ → ℝ}
    {μy : ℝ} {γ : ℕ → ℝ} {t : ℤ}
    (hy : ∀ ω, y t ω = φ 0 t ω + (∑ m ∈ Finset.Icc 1 2, φ m t ω * y (t - m) ω) + ε t ω)
    (hmean_y : ∀ r : ℤ, ∫ ω, y r ω ∂μ = μy)
    (hmean_φ : ∀ m ∈ Finset.Icc 0 2, ∫ ω, φ m t ω ∂μ = φBar m) (hmean_ε : ∫ ω, ε t ω ∂μ = 0)
    (hφ_lp : ∀ m ∈ Finset.Icc 0 2, MemLp (φ m t) 2 μ) (hε_lp : MemLp (ε t) 2 μ)
    (hy_lp : ∀ r : ℤ, MemLp (y r) 2 μ)
    (hcov_y : ∀ u v : ℤ, cov[y u, y v; μ] = γ (u - v).natAbs)
    (hindep : ∀ ℓ : ℤ, 0 < ℓ → IndepFun (fun ω ↦ (fun j : Fin 3 ↦ φ j t ω, ε t ω))
      (fun ω ↦ (fun j : Fin 2 ↦ y (t - ((j : ℕ) + 1 : ℕ)) ω, y (t - ℓ) ω)) μ)
    (hφ₂ : |φBar 2| < 1)
    (hineq : 1 - 2 * coeffSecondMoment μ φ 1 2 t * φBar 1 / (1 - φBar 2) >
      coeffSecondMoment μ φ 1 1 t + coeffSecondMoment μ φ 2 2 t) :
    let D := grcAr2Denom (φBar 1) (φBar 2) (coeffSecondMoment μ φ 1 1 t)
      (coeffSecondMoment μ φ 2 2 t) (coeffSecondMoment μ φ 1 2 t)
    0 < D ∧ γ 0 = (1 - (φBar 2) ^ 2) / D * grcInnovationVar μ 2 φ ε t μy ∧
      γ 1 = (φBar 1 * (1 + φBar 2)) / D * grcInnovationVar μ 2 φ ε t μy ∧
      (∀ ℓ : ℕ, γ ℓ = fundamentalSol 2 (fun k _ ↦ φBar k) 1 ℓ 0 * γ 0 +
        fundamentalSol 2 (fun k _ ↦ φBar k) 2 ℓ 0 * γ 1) := by
  intro D; have hm1 : meanCoeff μ φ 1 t = φBar 1 := hmean_φ 1 (by decide)
  have hm2 : meanCoeff μ φ 2 t = φBar 2 := hmean_φ 2 (by decide)
  have hDpos : 0 < D := (grcAr2_denom_pos_of_cond hφ₂ hineq).1
  have hDne : grcAr2Denom (meanCoeff μ φ 1 t) (meanCoeff μ φ 2 t) (coeffSecondMoment μ φ 1 1 t)
      (coeffSecondMoment μ φ 2 2 t) (coeffSecondMoment μ φ 1 2 t) ≠ 0 := by
    rw [hm1, hm2]; exact ne_of_gt hDpos
  have hlt := fun {ℓ} (hℓ : ℓ < 2) ↦ grc_autocov_lt_of_isUnit hy hmean_φ hmean_ε hφ_lp hε_lp
    (by omega : 1 ≤ 2) (fun _ _ ↦ hmean_y _) (fun _ _ ↦ hy_lp _)
    (cov_lag_shift hcov_y t) (cov_lag_shift hcov_y (t - 1))
    ((hindep 1 zero_lt_one).comp measurable_id measurable_fst) ((Matrix.isUnit_iff_isUnit_det _).mpr
      (by rw [grcAr2_det_one_sub_expectedKronCompanion]; exact isUnit_iff_ne_zero.mpr hDne)) hℓ
  have hinv := grcAr2_inv_col_zero φ t hDne
  refine ⟨hDpos, by simpa only [Fin.zero_eta, hm1, hm2] using
      (hlt (by omega : 0 < 2)).trans (congrArg (· * _) hinv.1),
    by simpa only [Fin.zero_eta, Fin.mk_one, hm1, hm2] using
      (hlt (by omega : 1 < 2)).trans (congrArg (· * _) hinv.2.1), fun ℓ ↦ ?_⟩
  have hrep := autocov_eq_sum_fundamentalSol (by omega : 1 ≤ 2)
    (fun k hk ↦ grc_yule_walker hy hmean_φ hmean_ε hφ_lp hε_lp hmean_y hy_lp hcov_y
      (hindep k hk)) ℓ
  rwa [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)] at hrep
end GrcAr2

/-! ### 6. Concrete Non-Vacuous GRC-AR(2) Witness on `ℤ → Bool` -/
section ConcreteWitness
/-- Fair Bernoulli probability measure on `Bool`. -/
noncomputable def fairBoolMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
instance instIsProbabilityMeasureFairBool : IsProbabilityMeasure fairBoolMeasure :=
  ⟨by simp [fairBoolMeasure, ENNReal.inv_two_add_inv_two]⟩
/-- Infinite product probability measure on `ℤ → Bool` with i.i.d. fair coin flips. -/
noncomputable def grcWitnessMeasure : Measure (ℤ → Bool) :=
  Measure.infinitePi fun _ : ℤ ↦ fairBoolMeasure
instance instIsProbabilityMeasureGrcWitness : IsProbabilityMeasure grcWitnessMeasure :=
  inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi _))
/-- Rademacher innovations $\varepsilon_t(\omega) \in \{-1, +1\}$ on `ℤ → Bool`. -/
def grcWitnessEps (t : ℤ) (ω : ℤ → Bool) : ℝ := if ω t then 1 else -1
/-- Mean coefficients $(\bar{\phi}_0, \bar{\phi}_1, \bar{\phi}_2) = (1, 1/4, 1/8)$ of the
concrete Markovian bilinear GRC-AR(2) witness. -/
noncomputable def grcWitnessPhiBar (m : ℕ) : ℝ :=
  if m = 0 then 1 else if m = 1 then 1 / 4 else if m = 2 then 1 / 8 else 0
/-- Bilinear slopes $(\vartheta_0, \vartheta_1, \vartheta_2) = (1/4, 1/8, 1/16)$ introducing
non-constant randomness and contemporaneous correlation with $\varepsilon_t$. -/
noncomputable def grcWitnessTheta (m : ℕ) : ℝ :=
  if m = 0 then 1 / 4 else if m = 1 then 1 / 8 else if m = 2 then 1 / 16 else 0
/-- Concrete Case II (Markovian bilinear) GRC-AR(2) coefficients on `ℤ → Bool`. -/
noncomputable def grcWitnessPhi (m : ℕ) (t : ℤ) (ω : ℤ → Bool) : ℝ :=
  markovBilinearCoeff grcWitnessPhiBar grcWitnessTheta grcWitnessEps m t ω
private lemma integral_grcWitness_eval (t : ℤ) (g : Bool → ℝ) :
    ∫ ω, g (ω t) ∂grcWitnessMeasure = (g true + g false) / 2 := by
  have hfair : ∫ b, g b ∂fairBoolMeasure = (g true + g false) / 2 := by
    have hfin : ∀ b : Bool, IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac b) := fun _ ↦ ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := hfin true
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := hfin false
    rw [fairBoolMeasure, integral_add_measure .of_finite .of_finite, integral_smul_measure,
      integral_smul_measure, integral_dirac, integral_dirac]; simp [smul_eq_mul]; ring
  rw [← hfair, ← Measure.infinitePi_map_eval (fun _ : ℤ ↦ fairBoolMeasure) t,
    integral_map (measurable_pi_apply t).aemeasurable (measurable_of_finite g).aestronglyMeasurable]
  rfl
private lemma grcWitnessEps_memLp (t : ℤ) : MemLp (grcWitnessEps t) 2 grcWitnessMeasure :=
  MemLp.of_bound ((measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
    (measurable_pi_apply t)).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ by dsimp [grcWitnessEps]; split_ifs <;> norm_num)
private lemma grcWitnessPhi_memLp (m : ℕ) (t : ℤ) : MemLp (grcWitnessPhi m t) 2 grcWitnessMeasure :=
  (memLp_const _).add ((grcWitnessEps_memLp t).const_mul _)
private lemma grcWitness_bounds (r : ℤ) (ω : ℤ → Bool) :
    |grcWitnessPhi 1 r ω| ≤ 3 / 8 ∧ |grcWitnessPhi 2 r ω| ≤ 3 / 16 ∧
      |grcWitnessPhi 0 r ω + grcWitnessEps r ω| ≤ 9 / 4 := by
  dsimp [grcWitnessPhi, markovBilinearCoeff, grcWitnessPhiBar, grcWitnessTheta, grcWitnessEps]
  split_ifs <;> norm_num
private lemma abs_principalDet_grcWitness_le (t s : ℤ) (ω : ℤ → Bool) :
    |principalDet 2 (fun m r ↦ grcWitnessPhi m r ω) t s| ≤ (3 / 4 : ℝ) ^ (t - s).toNat := by
  generalize hk : (t - s).toNat = k
  induction k using Nat.strong_induction_on generalizing t s with
  | ind k ih =>
    rcases lt_trichotomy t s with hlt | rfl | hgt
    · rw [principalDet_of_lt _ _ hlt, abs_zero]; positivity
    · rw [principalDet_self]; subst hk; simp
    · rw [principalDet_forward_rec 2 _ hgt, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
        Finset.sum_pair (by decide)]
      rcases k with _ | _ | k'
      · omega
      · rw [show t - ((1 : ℕ) : ℤ) = s by omega, principalDet_self, mul_one,
          principalDet_of_lt _ _ (by omega), mul_zero, add_zero]
        exact (grcWitness_bounds t ω).1.trans (by norm_num)
      · have hm1 := mul_le_mul (grcWitness_bounds t ω).1
          (by simpa using ih (k' + 1) (by omega) (t - 1) s (by omega)) (abs_nonneg _) (by norm_num)
        have hm2 := mul_le_mul (grcWitness_bounds t ω).2.1
          (by simpa using ih k' (by omega) (t - 2) s (by omega)) (abs_nonneg _) (by norm_num)
        rw [← abs_mul] at hm1 hm2
        have hpow : (0 : ℝ) ≤ (3 / 4 : ℝ) ^ k' := by positivity
        refine ((abs_add_le _ _).trans (add_le_add hm1 hm2)).trans ?_
        rw [pow_succ (3 / 4 : ℝ) (k' + 1), pow_succ (3 / 4 : ℝ) k']; nlinarith
private lemma grcWitness_term_norm_le (t : ℤ) (ω : ℤ → Bool) (k : ℕ) :
    ‖principalDet 2 (fun m r ↦ grcWitnessPhi m r ω) t (t - k) *
      (grcWitnessPhi 0 (t - k) ω + grcWitnessEps (t - k) ω)‖ ≤ (9 / 4 : ℝ) * (3 / 4 : ℝ) ^ k := by
  rw [Real.norm_eq_abs, abs_mul]
  have hdet := abs_principalDet_grcWitness_le t (t - k) ω
  rw [show (t - (t - (k : ℤ))).toNat = k by omega] at hdet
  nlinarith [mul_le_mul hdet (grcWitness_bounds (t - k) ω).2.2 (abs_nonneg _) (by positivity)]
private lemma summable_grcWitness_term (t : ℤ) (ω : ℤ → Bool) :
    Summable fun k : ℕ ↦ principalDet 2 (fun m r ↦ grcWitnessPhi m r ω) t (t - k) *
      (grcWitnessPhi 0 (t - k) ω + grcWitnessEps (t - k) ω) :=
  Summable.of_norm_bounded ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    (grcWitness_term_norm_le t ω)
/-- Strictly stationary causal solution of the concrete Markovian bilinear GRC-AR(2) witness. -/
noncomputable def grcWitnessY (t : ℤ) (ω : ℤ → Bool) : ℝ :=
  ∑' k : ℕ, principalDet 2 (fun m r ↦ grcWitnessPhi m r ω) t (t - k) *
    (grcWitnessPhi 0 (t - k) ω + grcWitnessEps (t - k) ω)
/-- Exact pointwise GRC-AR(2) recurrence for `grcWitnessY`. -/
theorem grcWitnessY_rec (t : ℤ) (ω : ℤ → Bool) :
    grcWitnessY t ω = grcWitnessPhi 0 t ω +
      (∑ m ∈ Finset.Icc 1 2, grcWitnessPhi m t ω * grcWitnessY (t - m) ω) +
      grcWitnessEps t ω := by
  let u : ℤ → ℝ := fun r ↦ grcWitnessPhi 0 r ω + grcWitnessEps r ω
  let ξ : ℤ → ℤ → ℝ := principalDet 2 (fun m r ↦ grcWitnessPhi m r ω)
  have hsum2s : Summable fun k : ℕ ↦
      grcWitnessPhi 2 t ω * (ξ (t - 2) (t - 1 - (k : ℤ)) * u (t - 1 - (k : ℤ))) := by
    rw [← summable_nat_add_iff 1]
    convert (summable_grcWitness_term (t - 2) ω).mul_left (grcWitnessPhi 2 t ω) using 1; ext k
    rw [show t - 1 - ((k + 1 : ℕ) : ℤ) = t - 2 - (k : ℤ) by push_cast; ring]
  have hterm : ∀ k : ℕ, ξ t (t - ((k + 1 : ℕ) : ℤ)) * u (t - ((k + 1 : ℕ) : ℤ)) =
      grcWitnessPhi 1 t ω * (ξ (t - 1) (t - 1 - (k : ℤ)) * u (t - 1 - (k : ℤ))) +
      grcWitnessPhi 2 t ω * (ξ (t - 2) (t - 1 - (k : ℤ)) * u (t - 1 - (k : ℤ))) := fun k ↦ by
    have hrec := principalDet_forward_rec 2 (fun m r ↦ grcWitnessPhi m r ω) (t := t)
      (s := t - ((k + 1 : ℕ) : ℤ)) (by omega)
    rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide),
      show t - ((1 : ℕ) : ℤ) = t - 1 by omega, show t - ((2 : ℕ) : ℤ) = t - 2 by omega] at hrec
    change ξ t (t - ((k + 1 : ℕ) : ℤ)) = _ at hrec
    rw [hrec, show t - ((k + 1 : ℕ) : ℤ) = t - 1 - (k : ℤ) by push_cast; ring]; ring
  have htsum2 : (∑' k : ℕ, grcWitnessPhi 2 t ω *
        (ξ (t - 2) (t - 1 - (k : ℤ)) * u (t - 1 - (k : ℤ)))) =
      grcWitnessPhi 2 t ω * grcWitnessY (t - 2) ω := by
    rw [hsum2s.tsum_eq_zero_add,
      show ξ (t - 2) (t - 1 - ((0 : ℕ) : ℤ)) = 0 from principalDet_of_lt _ _ (by omega),
      zero_mul, mul_zero, zero_add, tsum_mul_left, grcWitnessY]; congr 2; ext k
    rw [show t - 1 - ((k + 1 : ℕ) : ℤ) = t - 2 - (k : ℤ) by push_cast; ring]
  rw [grcWitnessY, (summable_grcWitness_term t ω).tsum_eq_zero_add]
  change ξ t (t - ((0 : ℕ) : ℤ)) * u (t - ((0 : ℕ) : ℤ)) +
      (∑' k : ℕ, ξ t (t - ((k + 1 : ℕ) : ℤ)) * u (t - ((k + 1 : ℕ) : ℤ))) = _
  rw [show ξ t (t - ((0 : ℕ) : ℤ)) * u (t - ((0 : ℕ) : ℤ)) =
      grcWitnessPhi 0 t ω + grcWitnessEps t ω by simp [ξ, u]]
  simp_rw [hterm]
  rw [((summable_grcWitness_term (t - 1) ω).mul_left _).tsum_add hsum2s, tsum_mul_left, htsum2,
    show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
  change grcWitnessPhi 0 t ω + grcWitnessEps t ω + (grcWitnessPhi 1 t ω * grcWitnessY (t - 1) ω +
    grcWitnessPhi 2 t ω * grcWitnessY (t - 2) ω) = grcWitnessPhi 0 t ω + (grcWitnessPhi 1 t ω *
    grcWitnessY (t - ((1 : ℕ) : ℤ)) ω + grcWitnessPhi 2 t ω * grcWitnessY (t - ((2 : ℕ) : ℤ)) ω) +
    grcWitnessEps t ω
  simp only [Nat.cast_one, Nat.cast_ofNat]; ring
private lemma grcWitnessY_shift (t d : ℤ) (ω : ℤ → Bool) :
    grcWitnessY (t + d) ω = grcWitnessY t (fun r ↦ ω (r + d)) := by
  simp only [grcWitnessY]; congr 1; ext k
  have hsh := principalDet_shift 2 (fun m r ↦ grcWitnessPhi m r ω) t (t - k) d
  rw [show t + d - (k : ℤ) = t - (k : ℤ) + d by ring]
  exact congrArg₂ (· * ·) (hsh.symm.trans (principalDet_congr fun _ _ _ _ ↦ rfl)) rfl
private lemma measurable_grcWitnessY_past (t r : ℤ) (hr : r < t) :
    ∃ f : ({u : ℤ | u < t} → Bool) → ℝ, Measurable f ∧
      ∀ ω : ℤ → Bool, grcWitnessY r ω = f (fun u ↦ ω u.1) := by
  let extΩ : ({u : ℤ | u < t} → Bool) → (ℤ → Bool) := fun v u ↦
    if hu : u < t then v ⟨u, hu⟩ else false
  have hm_eps : ∀ u : ℤ, Measurable fun v ↦ grcWitnessEps u (extΩ v) := fun u ↦
    (measurable_of_finite fun b : Bool ↦ if b then (1 : ℝ) else -1).comp (by
      dsimp only [extΩ]; split_ifs with hu
      exacts [measurable_pi_apply (⟨u, hu⟩ : {u : ℤ | u < t}), measurable_const])
  have hm_term : ∀ k : ℕ, Measurable fun v ↦
      principalDet 2 (fun m s ↦ grcWitnessPhi m s (extΩ v)) r (r - k) *
        (grcWitnessPhi 0 (r - k) (extΩ v) + grcWitnessEps (r - k) (extΩ v)) := fun k ↦ by
    have hm_phi : ∀ m u, Measurable fun v ↦ grcWitnessPhi m u (extΩ v) := fun _ u ↦
      measurable_const.add (measurable_const.mul (hm_eps u))
    have hm_det : Measurable fun v ↦
        principalDet 2 (fun m s ↦ grcWitnessPhi m s (extΩ v)) r (r - k) := by
      rw [show (fun v ↦ principalDet 2 (fun m s ↦ grcWitnessPhi m s (extΩ v)) r (r - k)) =
          fun v ↦ detOfWindow 2 r (r - k) (fun s j ↦ grcWitnessPhi ((j : ℕ) + 1) s.1 (extΩ v)) from
        funext fun v ↦ (detOfWindow_eq_principalDet (Ω := {u : ℤ | u < t} → Bool) 2
          (fun m s v ↦ grcWitnessPhi m s (extΩ v)) r (r - k) v).symm]
      exact (continuous_detOfWindow 2 r (r - k)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ hm_phi _ _)
    exact hm_det.mul ((hm_phi 0 (r - k)).add (hm_eps (r - k)))
  refine ⟨fun v ↦ ∑' k : ℕ, principalDet 2 (fun m s ↦ grcWitnessPhi m s (extΩ v)) r (r - k) *
      (grcWitnessPhi 0 (r - k) (extΩ v) + grcWitnessEps (r - k) (extΩ v)),
    measurable_of_tendsto_metrizable (fun N ↦ Finset.measurable_sum _ fun k _ ↦ hm_term k)
      (tendsto_pi_nhds.mpr fun v ↦ (summable_grcWitness_term r (extΩ v)).hasSum.tendsto_sum_nat),
    fun ω ↦ by
      simp only [grcWitnessY]; congr 1; ext k
      rw [principalDet_congr (φ₂ := fun m s ↦ grcWitnessPhi m s (extΩ fun u ↦ ω u.1))
        fun _ _ s hs ↦ by
          have hlt : s < t := by have := (Finset.mem_Icc.mp hs).2; omega
          simp [grcWitnessPhi, markovBilinearCoeff, grcWitnessEps, extΩ, hlt]]
      have hlt : r - (k : ℤ) < t := by omega
      simp [grcWitnessPhi, markovBilinearCoeff, grcWitnessEps, extΩ, hlt]⟩
private lemma grcWitnessY_measurable (t : ℤ) : Measurable (grcWitnessY t) := by
  obtain ⟨f, hf, hfeq⟩ := measurable_grcWitnessY_past (t + 1) t (lt_add_one t)
  rw [show grcWitnessY t = fun ω ↦ f (fun u ↦ ω u.1) from funext hfeq]
  exact hf.comp (measurable_pi_iff.mpr fun u ↦ measurable_pi_apply u.1)
private lemma grcWitnessY_memLp (t : ℤ) : MemLp (grcWitnessY t) 2 grcWitnessMeasure :=
  MemLp.of_bound (grcWitnessY_measurable t).aestronglyMeasurable 9 (ae_of_all _ fun ω ↦ by
    have hle := (norm_tsum_le_tsum_norm (summable_grcWitness_term t ω).norm).trans
      (Summable.tsum_le_tsum (grcWitness_term_norm_le t ω) (summable_grcWitness_term t ω).norm
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
    exact hle.trans (by norm_num))
private lemma grcWitness_map_shift (d : ℤ) :
    grcWitnessMeasure.map (fun (ω : ℤ → Bool) r ↦ ω (r + d)) = grcWitnessMeasure := by
  simpa [grcWitnessMeasure] using Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : ℤ ↦ fairBoolMeasure) (f := fun r : ℤ ↦ r + d) (fun _ _ h ↦ by dsimp at h; omega)
private lemma grcWitnessY_mean_const (t : ℤ) :
    ∫ ω, grcWitnessY t ω ∂grcWitnessMeasure = ∫ ω, grcWitnessY 0 ω ∂grcWitnessMeasure := by
  rw [show grcWitnessY t = fun ω ↦ grcWitnessY 0 (fun r ↦ ω (r + t)) from
      funext fun ω ↦ by simpa using grcWitnessY_shift 0 t ω,
    ← integral_map (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + t)).aemeasurable
      (grcWitnessY_measurable 0).aestronglyMeasurable, grcWitness_map_shift t]
/-- Autocovariance function of the concrete Markovian bilinear GRC-AR(2) witness. -/
noncomputable def grcWitnessGamma (ℓ : ℕ) : ℝ :=
  cov[grcWitnessY (ℓ : ℤ), grcWitnessY 0; grcWitnessMeasure]
private lemma grcWitnessY_cov_stationary (u v : ℤ) :
    cov[grcWitnessY u, grcWitnessY v; grcWitnessMeasure] = grcWitnessGamma (u - v).natAbs := by
  have hshift : ∀ a b d : ℤ, cov[grcWitnessY (a + d), grcWitnessY (b + d); grcWitnessMeasure] =
      cov[grcWitnessY a, grcWitnessY b; grcWitnessMeasure] := fun a b d ↦ by
    have h1 := covariance_map_fun (μ := grcWitnessMeasure) (Z := fun ω r ↦ ω (r + d))
      (X := grcWitnessY a) (Y := grcWitnessY b)
      (by rw [grcWitness_map_shift d]; exact (grcWitnessY_measurable a).aestronglyMeasurable)
      (by rw [grcWitness_map_shift d]; exact (grcWitnessY_measurable b).aestronglyMeasurable)
      (measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (r + d)).aemeasurable
    rw [grcWitness_map_shift d] at h1; rw [h1]; simp_rw [← grcWitnessY_shift]
  rcases le_or_gt v u with hle | hlt
  · have h1 := hshift (u - v) 0 v; rw [sub_add_cancel, zero_add] at h1
    rw [h1, grcWitnessGamma, Int.natAbs_of_nonneg (sub_nonneg.mpr hle)]
  · rw [covariance_comm]; have h1 := hshift (v - u) 0 u; rw [sub_add_cancel, zero_add] at h1
    rw [h1, grcWitnessGamma, show ((u - v).natAbs : ℤ) = v - u by omega]
private lemma grcWitness_indep_past (t ℓ : ℤ) (hℓ : 0 < ℓ) :
    IndepFun (fun ω ↦ (fun j : Fin 3 ↦ grcWitnessPhi j t ω, grcWitnessEps t ω))
      (fun ω ↦ (fun j : Fin 2 ↦ grcWitnessY (t - ((j : ℕ) + 1 : ℕ)) ω, grcWitnessY (t - ℓ) ω))
      grcWitnessMeasure := by
  have hind := (iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairBoolMeasure) (X := fun _ b ↦ b)
    (fun _ ↦ measurable_id)).indepFun_set ({t} : Set ℤ) {u : ℤ | u < t}
    (Set.disjoint_singleton_left.mpr (lt_irrefl t)) (fun r ↦ measurable_pi_apply r)
  obtain ⟨f0, hf0, hfeq0⟩ := measurable_grcWitnessY_past t (t - 1) (by omega)
  obtain ⟨f1, hf1, hfeq1⟩ := measurable_grcWitnessY_past t (t - 2) (by omega)
  obtain ⟨fℓ, hfℓ, hfeqℓ⟩ := measurable_grcWitnessY_past t (t - ℓ) (by omega)
  let fL : Bool → (Fin 3 → ℝ) × ℝ := fun b ↦
    let e : ℝ := if b then 1 else -1
    (fun j : Fin 3 ↦ grcWitnessPhiBar j + grcWitnessTheta j * e, e)
  have hgR : Measurable (fun v : {u : ℤ | u < t} → Bool ↦
      (fun j : Fin 2 ↦ if (j : ℕ) = 0 then f0 v else f1 v, fℓ v)) :=
    (measurable_pi_iff.mpr fun j : Fin 2 ↦ by fin_cases j; exacts [hf0, hf1]).prodMk hfℓ
  convert hind.comp ((measurable_of_finite fL).comp
      (measurable_pi_apply (⟨t, Set.mem_singleton t⟩ : ({t} : Set ℤ)))) hgR using 1
  · rfl
  · funext ω; apply Prod.ext
    · funext j; fin_cases j <;> simp [hfeq0, hfeq1]
    · simp [hfeqℓ]
  · rfl

/-- **Concrete non-vacuous GRC-AR(2) witness verification**: the Markovian bilinear process
`grcWitnessY` on `ℤ → Bool` has genuinely random coefficients ($\sigma_{11} = 1/64 > 0$),
nonzero contemporaneous coefficient-error correlation ($\sigma_{1\varepsilon} = 1/8 \ne 0$),
satisfies Condition 2 and Condition 3, has exact mean $8/5$, satisfies the expected
fundamental-solution Hessenbergian identity, and verifies Theorem 7 and Corollary 4. -/
theorem grcWitness_satisfies_main_theorems :
    grcMeanCond 2 grcWitnessPhiBar ∧
      spectralRadiusLtOne (expectedKronCompanion grcWitnessMeasure 2 grcWitnessPhi 0) ∧
      coeffCov grcWitnessMeasure grcWitnessPhi 1 1 0 = 1 / 64 ∧
      coeffErrorCov grcWitnessMeasure grcWitnessPhi grcWitnessEps 1 0 = 1 / 8 ∧
      ∫ ω, grcWitnessY 0 ω ∂grcWitnessMeasure = 8 / 5 ∧
      (∀ m ∈ Finset.Icc 1 2, ∀ t s : ℤ,
        ∫ ω, fundamentalSol 2 (fun k r ↦ grcWitnessPhi k r ω) m t s ∂grcWitnessMeasure =
          fundamentalSol 2 (fun k _ ↦ grcWitnessPhiBar k) m t s) ∧
      (∀ ℓ : ℕ, grcWitnessGamma ℓ =
        fundamentalSol 2 (fun k _ ↦ grcWitnessPhiBar k) 1 ℓ 0 * grcWitnessGamma 0 +
        fundamentalSol 2 (fun k _ ↦ grcWitnessPhiBar k) 2 ℓ 0 * grcWitnessGamma 1) := by
  have hmean_eps : ∀ t, ∫ ω, grcWitnessEps t ω ∂grcWitnessMeasure = 0 := fun t ↦ by
    simpa [grcWitnessEps] using integral_grcWitness_eval t (fun b ↦ if b then (1 : ℝ) else -1)
  have hmean_phi : ∀ m t, ∫ ω, grcWitnessPhi m t ω ∂grcWitnessMeasure = grcWitnessPhiBar m :=
    fun m t ↦ integral_markovBilinearCoeff _ _ _ m t ((grcWitnessEps_memLp t).integrable one_le_two)
      (hmean_eps t)
  have hsec : ∀ m n t, coeffSecondMoment grcWitnessMeasure grcWitnessPhi m n t =
      grcWitnessPhiBar m * grcWitnessPhiBar n + grcWitnessTheta m * grcWitnessTheta n :=
    fun m n t ↦ by
      have h := integral_grcWitness_eval t (fun b ↦ (grcWitnessPhiBar m + grcWitnessTheta m *
        (if b then 1 else -1)) * (grcWitnessPhiBar n + grcWitnessTheta n * (if b then 1 else -1)))
      simp only [↓reduceIte, Bool.false_eq_true] at h
      simpa [coeffSecondMoment_def, grcWitnessPhi, markovBilinearCoeff, grcWitnessEps] using
        h.trans (by ring)
  have hcond2 : grcMeanCond 2 grcWitnessPhiBar := by
    rw [grcMeanCond_def, show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide,
      Finset.sum_pair (by decide)]; norm_num [grcWitnessPhiBar]
  have hi_phi : iIndepFun (fun (r : ℤ) (ω : ℤ → Bool) (j : Fin 2) ↦
      grcWitnessPhi ((j : ℕ) + 1) r ω) grcWitnessMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℤ ↦ fairBoolMeasure) (X := fun _ b (j : Fin 2) ↦
      grcWitnessPhiBar ((j : ℕ) + 1) + grcWitnessTheta ((j : ℕ) + 1) * (if b then 1 else -1))
      (fun _ ↦ measurable_of_finite _)
  refine ⟨hcond2, ?_, by
      rw [coeffCov_eq_sub _ _ _ _ (grcWitnessPhi_memLp 1 0) (grcWitnessPhi_memLp 1 0), hsec,
        meanCoeff_def, hmean_phi]; norm_num [grcWitnessPhiBar, grcWitnessTheta], ?_, ?_,
    fun m hm t s ↦ integral_fundamentalSol hi_phi
      (fun r j _ ↦ (grcWitnessPhi_memLp j r).integrable one_le_two) (fun r j _ ↦ hmean_phi j r)
      hm t s,
    (grcAr2_autocovariance (grcWitnessY_rec 0) grcWitnessY_mean_const (fun m _ ↦ hmean_phi m 0)
      (hmean_eps 0) (fun m _ ↦ grcWitnessPhi_memLp m 0) (grcWitnessEps_memLp 0) grcWitnessY_memLp
      grcWitnessY_cov_stationary (grcWitness_indep_past 0) (by norm_num [grcWitnessPhiBar])
      (by rw [hsec, hsec, hsec]; norm_num [grcWitnessPhiBar, grcWitnessTheta])).2.2.2⟩
  · rw [spectralRadiusLtOne_iff_charpoly]; intro lam hroot
    rw [Polynomial.IsRoot, grcAr2_charpoly_eval, meanCoeff_def, meanCoeff_def, hmean_phi, hmean_phi,
      hsec, hsec, hsec] at hroot; norm_num [grcWitnessPhiBar, grcWitnessTheta] at hroot
    rcases hroot with hlin | hcub
    · rw [eq_neg_of_add_eq_zero_left hlin, norm_neg]; norm_num
    · by_contra hge; have hlam1 : (1 : ℝ) ≤ ‖lam‖ := not_lt.mp hge
      have heq : lam ^ 3 = ((13 / 64 : ℝ) : ℂ) * lam ^ 2 + ((15 / 512 : ℝ) : ℂ) * lam -
          ((5 / 2048 : ℝ) : ℂ) := by push_cast at hcub ⊢; linear_combination hcub
      have h1 := (norm_sub_le (((13 / 64 : ℝ) : ℂ) * lam ^ 2 + ((15 / 512 : ℝ) : ℂ) * lam)
        ((5 / 2048 : ℝ) : ℂ)).trans (add_le_add (norm_add_le _ _) le_rfl)
      rw [← heq, norm_pow] at h1
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 13 / 64), abs_of_pos (by norm_num : (0 : ℝ) < 15 / 512),
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 2048)] at h1
      nlinarith [sq_nonneg (‖lam‖ - 1)]
  · rw [coeffErrorCov_def, show ∫ ω, grcWitnessPhi 1 0 ω * grcWitnessEps 0 ω ∂grcWitnessMeasure =
        grcWitnessTheta 1 * variance (grcWitnessEps 0) grcWitnessMeasure from
        integral_markovBilinearCoeff_mul_eps _ _ _ 1 0 (grcWitnessEps_memLp 0) (hmean_eps 0),
      variance_of_integral_eq_zero (grcWitnessEps_memLp 0).aemeasurable (hmean_eps 0),
      show ∫ ω, (grcWitnessEps 0 ω) ^ 2 ∂grcWitnessMeasure = 1 by simp [grcWitnessEps]]
    norm_num [grcWitnessTheta]
  · rw [grc_mean_eq (p := 2) (t := 0) (μy := ∫ ω, grcWitnessY 0 ω ∂grcWitnessMeasure)
      (grcWitnessY_rec 0) (fun _ _ ↦ grcWitnessY_mean_const _) (fun m _ ↦ hmean_phi m 0)
      (hmean_eps 0) (fun m hm ↦ indepFun_coeff_lag_of_tuple_indep
        ((grcWitness_indep_past 0 1 zero_lt_one).comp measurable_id measurable_fst) hm)
      (fun m _ ↦ (grcWitnessPhi_memLp m 0).integrable one_le_two)
      (fun _ _ ↦ (grcWitnessY_memLp _).integrable one_le_two)
      ((grcWitnessEps_memLp 0).integrable one_le_two) hcond2,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    norm_num [grcWitnessPhiBar]
end ConcreteWitness
end Papers.arxiv_2110_06168
