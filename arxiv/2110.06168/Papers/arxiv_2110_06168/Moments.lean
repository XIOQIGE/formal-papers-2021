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

public import Papers.arxiv_2110_06168.WoldDecomposition
public import PaperLib.Statistics.TimeSeries.WhiteNoise

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Unconditional Moments, Autocovariances, Counterexamples, and Concrete Witnesses

Formalizes the unconditional moment structure and autocovariance function of the Wold–Cramér
decomposition of DTV-ARMA($p, q$) models (arXiv:2110.06168v1, Sections 5.2 and 5.3), concrete
probability-space non-vacuity witnesses, and two counterexamples documenting scope gaps in the
source preprint (Section 4.1 and Section 5.3).

## Main declarations (in `Papers.arxiv_2110_06168`)

- Unconditional moments and commutative diagram (Section 5.2): `integral_woldCramerProcess`,
  `hasSum_integral_woldCramerProcess`, `integral_woldCramerProcess_eq_pure_ar`,
  `variance_woldCramerProcess`, `hasSum_variance_woldCramerProcess`,
  `tendsto_principalDet_mul_drift_zero_of_summable`,
  `tendsto_maHessenbergCoeff_sq_mul_sigmaSq_zero_of_summable`,
  `tendsto_principalDet_zero_of_hasAbsSummableGreen`,
  `tendsto_maHessenbergCoeff_zero_of_tendsto_principalDet`,
  `tendsto_drift_and_varTerm_zero_of_tendsto_principalDet`, `prop_unconditional_moments_diagram`.
- Autocovariance function and repaired absolute summability (Section 5.3): `cov_woldCramerProcess`,
  `hasSum_cov_woldCramerProcess`, `cov_woldCramerProcess_zero`, `cov_woldCramerProcess_pure_ar`,
  `summable_abs_cov_woldCramerProcess_of_forward_bound`,
  `summable_abs_cov_woldCramerProcess_of_forward_tsum_bound`,
  `summable_abs_cov_woldCramerProcess_const`.
- Non-vacuity witnesses: `isInnovationProcess_rademacherCoordProcess`,
  `altARMA11_woldCramer_witness`.
- Counterexamples to source claims: `not_summable_abs_cov_of_hasAbsSummableGreen` (Section 5.3,
  line 701) and `exists_stoch_ar_not_asymptoticallyStableL2` (Section 4.1, stochastic stability).

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (arXiv:2110.06168v1):
Sections 4.1 (`theo: asympt. stability in L2` part (ii), lines 517–521), 5.2 (`ABSSUM`,
`first unconditional moment`, `VAR`, `commutative diagram`, lines 644–686), and 5.3 (`ProSecMom`,
`autocovariance function`, line 701, lines 688–720). Two source discrepancies in v1 are witnessed:
(1) in Section 5.3 (line 701), backward absolute summability $\sum_{r=-\infty}^t |\xi(t, r)| <
\infty$ for all $t$ does not alone imply $\sum_{\ell=0}^\infty |\gamma_t(\ell)| < \infty$ without
a forward summability bound (`not_summable_abs_cov_of_hasAbsSummableGreen`, repaired by
`summable_abs_cov_woldCramerProcess_of_forward_bound`);
(2) in Section 4.1 (line 519), for stochastic AR coefficients, $\sup_t \mathbb{E}[\phi_m(t)^2] <
\infty$, $\sup_t \mathbb{E}[y_t^2] < \infty$, and $\xi(t, s) \to 0$ in $L^2$ do not imply $L^2$
asymptotic stability without an independence or moment-factorization condition
(`exists_stoch_ar_not_asymptoticallyStableL2`).
-/

@[expose] public section

namespace Papers.arxiv_2110_06168

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory ENNReal

/-! ### 1. Section 5.2: Unconditional Moments and Commutative Diagram -/

section UnconditionalMoments

private lemma hasSum_nat_shift_zero {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] {f g : ℕ → E} {a : E} (k : ℕ)
    (h0 : ∀ i < k, f i = 0) (hsh : ∀ n : ℕ, f (n + k) = g n) (hg : HasSum g a) : HasSum f a := by
  rw [← hasSum_nat_add_iff' k, Finset.sum_eq_zero fun i hi ↦ h0 i (Finset.mem_range.mp hi),
    sub_zero]
  exact (funext hsh).symm ▸ hg

private lemma sum_range_succ_rev (k : ℕ) (f g : ℕ → ℝ) (h : ∀ ℓ ≤ k, f ℓ = g (k - ℓ)) :
    ∑ ℓ ∈ Finset.range (k + 1), f ℓ = ∑ j ∈ Finset.range (k + 1), g j :=
  Finset.sum_nbij' (fun ℓ ↦ k - ℓ) (fun j ↦ k - j)
    (fun ℓ hℓ ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hℓ; omega))
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun ℓ hℓ ↦ by have := Finset.mem_range.mp hℓ; omega)
    (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)
    (fun ℓ hℓ ↦ h ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)))

private lemma covariance_congr {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX : X₁ =ᵐ[μ] X₂) (hY : Y₁ =ᵐ[μ] Y₂) :
    cov[X₁, Y₁; μ] = cov[X₂, Y₂; μ] := by
  simp only [covariance, integral_congr_ae hX, integral_congr_ae hY]
  exact integral_congr_ae (hX.mp (hY.mono fun ω hy hx ↦ by dsimp only; rw [hx, hy]))

private lemma woldCramerProcess_ae_eq_const_add_rand {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ)
    (ε : ℤ → Ω → ℝ) (t : ℤ) :
    woldCramerProcess p q φ θ drift ε μ t =ᵐ[μ] fun ω ↦
      woldCramerDet p φ drift t + (woldCramerRandLp p q φ θ ε μ t : Ω → ℝ) ω := by
  rw [woldCramerProcess_def, woldCramerLp_def]
  filter_upwards [Lp.coeFn_add (toLpOrZero μ (fun _ ↦ woldCramerDet p φ drift t))
      (woldCramerRandLp p q φ θ ε μ t),
    coeFn_toLpOrZero_of_memLp (μ := μ) (memLp_const (woldCramerDet p φ drift t))] with ω hadd hc
  rw [hadd, Pi.add_apply, hc]

section MomentsFormulas

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}

/-- Unconditional mean of `woldCramerProcess` equals
$\sum_{n=0}^{\infty} \xi(t, t - n)\,\varphi(t - n)$. -/
theorem integral_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    ∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ =
      ∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)) := by
  have hsq := summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t
  have hrand0 : ∫ ω, (woldCramerRandLp p q φ θ ε μ t : Ω → ℝ) ω ∂μ = 0 := by
    rw [woldCramerRandLp_def]
    exact hε.integral_tsum_smul_toLp_eq_zero (fun _ _ h ↦ by omega) hsq
  rw [integral_congr_ae (woldCramerProcess_ae_eq_const_add_rand p q φ θ drift ε t),
    integral_add (integrable_const _) ((Lp.memLp _).integrable one_le_two),
    integral_const, probReal_univ, one_smul, hrand0, add_zero, woldCramerDet_def]

/-- Under bounded drift, the deterministic Green-function series converges unconditionally to the
expectation $\mathbb{E}[y_t]$ of `woldCramerProcess`. -/
theorem hasSum_integral_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)))
      (∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ) := by
  rw [integral_woldCramerProcess habs hθ hε t]
  exact (summable_principalDet_mul_drift habs hd t).hasSum

/-- The unconditional mean of `woldCramerProcess` is independent of the moving-average order `q`
and coefficients `θ`, coinciding with the pure AR($p$) mean. -/
theorem integral_woldCramerProcess_eq_pure_ar (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    ∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ =
      ∫ ω, woldCramerProcess p 0 φ (fun _ _ ↦ 0) drift ε μ t ω ∂μ := by
  rw [integral_woldCramerProcess habs hθ hε t,
    integral_woldCramerProcess (q := 0) (θ := fun _ _ ↦ 0) (Bθ := 0) habs
      (fun l hl ↦ by simp at hl) hε t]

/-- Unconditional variance of `woldCramerProcess`:
$\mathrm{Var}(y_t) = \sum_{n=0}^{\infty} \xi_q(t, t - n)^2\,\sigma^2(t - n)$. -/
theorem variance_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Var[woldCramerProcess p q φ θ drift ε μ t; μ] =
      ∑' n : ℕ, (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ)) := by
  have hsq := summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t
  rw [variance_congr (woldCramerProcess_ae_eq_const_add_rand p q φ θ drift ε t),
    variance_const_add (Lp.aestronglyMeasurable _) _, woldCramerRandLp_def]
  exact hε.variance_tsum_smul_toLp (fun _ _ h ↦ by omega) hsq

/-- The variance series $\sum_{n=0}^{\infty} \xi_q(t, t - n)^2\,\sigma^2(t - n)$ converges to
$\mathrm{Var}(y_t)$. -/
theorem hasSum_variance_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    HasSum (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ)))
      (Var[woldCramerProcess p q φ θ drift ε μ t; μ]) := by
  rw [variance_woldCramerProcess habs hθ hε t]
  exact (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t).hasSum

end MomentsFormulas

section CommutativeDiagram

variable {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift σSq : ℤ → ℝ}

/-- Necessary condition for convergence of the unconditional mean series. -/
theorem tendsto_principalDet_mul_drift_zero_of_summable {t : ℤ}
    (h : Summable (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)))) :
    Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)))
      atTop (nhds 0) :=
  h.tendsto_atTop_zero

/-- Necessary condition for convergence of the unconditional variance series. -/
theorem tendsto_maHessenbergCoeff_sq_mul_sigmaSq_zero_of_summable {t : ℤ}
    (h : Summable (fun n : ℕ ↦
      (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ)))) :
    Tendsto (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ)))
      atTop (nhds 0) :=
  h.tendsto_atTop_zero

/-- Absolute summability of the Green function implies $\xi(t, t - n) \to 0$ as $n \to \infty$. -/
theorem tendsto_principalDet_zero_of_hasAbsSummableGreen (habs : HasAbsSummableGreen p φ) (t : ℤ) :
    Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ))) atTop (nhds 0) :=
  (habs t).of_abs.tendsto_atTop_zero

/-- Under bounded moving-average coefficients, $\xi(t, t - n) \to 0$ implies
$\xi_q(t, t - n) \to 0$ as $n \to \infty$. -/
theorem tendsto_maHessenbergCoeff_zero_of_tendsto_principalDet {t : ℤ} {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hξ : Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ))) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ maHessenbergCoeff p q φ θ t (t - (n : ℤ))) atTop (nhds 0) := by
  let B := max 0 Bθ
  have h0abs : Tendsto (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ))|) atTop (nhds 0) := by
    simpa only [Function.comp_def, abs_zero] using (continuous_abs.tendsto 0).comp hξ
  have hshift : ∀ l ∈ Finset.Icc 1 q,
      Tendsto (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ) + (l : ℤ))|) atTop (nhds 0) := by
    intro l _
    have hnl : Tendsto (fun n : ℕ ↦ n - l) atTop atTop :=
      tendsto_atTop.mpr fun N ↦ eventually_atTop.mpr ⟨N + l, fun n hn ↦ by omega⟩
    refine (h0abs.comp hnl).congr' ?_
    filter_upwards [eventually_ge_atTop l] with n hn
    dsimp only [Function.comp_def]; congr 2; omega
  have hmaj : Tendsto (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ))| +
      B * ∑ l ∈ Finset.Icc 1 q, |principalDet p φ t (t - (n : ℤ) + (l : ℤ))|) atTop (nhds 0) := by
    have h0 : (0 : ℝ) + B * ∑ _l ∈ Finset.Icc 1 q, (0 : ℝ) = 0 := by simp
    rw [← h0]; exact h0abs.add ((tendsto_finsetSum (Finset.Icc 1 q) hshift).const_mul B)
  refine squeeze_zero_norm (fun n ↦ ?_) hmaj
  rw [Real.norm_eq_abs, maHessenbergCoeff_def]
  refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) _)
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hθ l hl _).trans (le_max_right 0 Bθ)) (abs_nonneg _)

/-- Under bounded drift, moving-average coefficients, and innovation variances,
$\xi(t, t - n) \to 0$ implies both tail limits $\xi(t, t - n)\,\varphi(t - n) \to 0$ and
$\xi_q(t, t - n)^2\,\sigma^2(t - n) \to 0$. -/
theorem tendsto_drift_and_varTerm_zero_of_tendsto_principalDet {t : ℤ} {Bd Bθ M : ℝ}
    (hd : ∀ r : ℤ, |drift r| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hσ : ∀ r : ℤ, |σSq r| ≤ M)
    (hξ : Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ))) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))) atTop (nhds 0) ∧
    Tendsto (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ)))
      atTop (nhds 0) := by
  constructor
  · have hlim : Tendsto (fun n : ℕ ↦ |principalDet p φ t (t - (n : ℤ))| * max 0 Bd)
        atTop (nhds 0) := by
      simpa only [Function.comp_def, abs_zero, zero_mul] using
        ((continuous_abs.tendsto 0).comp hξ).mul_const (max 0 Bd)
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hd _).trans (le_max_right 0 Bd)) (abs_nonneg _)
  · have hma := tendsto_maHessenbergCoeff_zero_of_tendsto_principalDet hθ hξ
    have hlim : Tendsto (fun n : ℕ ↦
        (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * max 0 M) atTop (nhds 0) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), zero_mul] using
        (hma.pow 2).mul_const (max 0 M)
    refine squeeze_zero_norm (fun n ↦ ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left ((hσ _).trans (le_max_right 0 M)) (sq_nonneg _)

/-- **Unconditional moments and commutative diagram**: bundles all implications of the
unconditional-moment commutative diagram together with the exact mean and variance formulas for
`woldCramerProcess`. -/
theorem prop_unconditional_moments_diagram {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ε : ℤ → Ω → ℝ} {Bd Bθ : ℝ}
    (hd : ∀ r : ℤ, |drift r| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    (HasAbsSummableGreen p φ →
      Summable (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))) ∧
      Summable (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ))) ∧
      Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ))) atTop (nhds 0) ∧
      ∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ =
        ∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)) ∧
      Var[woldCramerProcess p q φ θ drift ε μ t; μ] =
        ∑' n : ℕ, (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ))) ∧
    (Summable (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))) →
      Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)))
        atTop (nhds 0)) ∧
    (Summable (fun n : ℕ ↦
        (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ))) →
      Tendsto (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ)))
        atTop (nhds 0)) ∧
    (Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ))) atTop (nhds 0) →
      Tendsto (fun n : ℕ ↦ principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ)))
        atTop (nhds 0) ∧
      Tendsto (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (n : ℤ))) ^ 2 * σSq (t - (n : ℤ)))
        atTop (nhds 0)) := by
  obtain ⟨M, _, hM⟩ := hε.exists_sigmaSq_bound
  have hσ : ∀ r : ℤ, |σSq r| ≤ M := fun r ↦ by rw [abs_of_pos (hM r).1]; exact (hM r).2
  exact ⟨fun habs ↦ ⟨summable_principalDet_mul_drift habs hd t,
      summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t,
      tendsto_principalDet_zero_of_hasAbsSummableGreen habs t,
      integral_woldCramerProcess habs hθ hε t, variance_woldCramerProcess habs hθ hε t⟩,
    tendsto_principalDet_mul_drift_zero_of_summable,
    tendsto_maHessenbergCoeff_sq_mul_sigmaSq_zero_of_summable,
    tendsto_drift_and_varTerm_zero_of_tendsto_principalDet hd hθ hσ⟩

end CommutativeDiagram

end UnconditionalMoments

/-! ### 2. Section 5.3: Autocovariance Function and Repaired Absolute Summability -/

section Autocovariance

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}

omit [IsProbabilityMeasure μ] in
/-- Absolute summability of the terms in the lag-`ℓ` autocovariance series. -/
theorem summable_abs_cov_term (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) (ℓ : ℕ) :
    Summable (fun n : ℕ ↦
      |maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ)) *
        maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ)) *
        σSq (t - (ℓ : ℤ) - (n : ℤ))|) := by
  have h1 : Summable (fun n : ℕ ↦
      (maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ))) ^ 2 *
        σSq (t - (ℓ : ℤ) - (n : ℤ))) := by
    have h := (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t).comp_injective
      (add_left_injective ℓ)
    exact h.congr fun n ↦ by
      simp only [Function.comp_apply, show t - ((n + ℓ : ℕ) : ℤ) = t - (ℓ : ℤ) - (n : ℤ) by omega]
  have h2 := summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε (t - (ℓ : ℤ))
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) ((h1.add h2).mul_left (1 / 2))
  set a := maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ))
  set b := maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ))
  have hs0 : 0 ≤ σSq (t - (ℓ : ℤ) - (n : ℤ)) := hε.sigmaSq_nonneg _
  rw [abs_mul, abs_mul, abs_of_nonneg hs0]
  have hab : |a| * |b| ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
  linarith [mul_le_mul_of_nonneg_right hab hs0]

/-- **Time-varying lag-`ℓ` autocovariance function** of `woldCramerProcess`:
$\mathrm{Cov}(y_t, y_{t - \ell}) = \sum_{n=0}^{\infty} \xi_q(t, t - \ell - n)\,
\xi_q(t - \ell, t - \ell - n)\,\sigma^2(t - \ell - n)$. -/
theorem cov_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) (ℓ : ℕ) :
    cov[woldCramerProcess p q φ θ drift ε μ t,
        woldCramerProcess p q φ θ drift ε μ (t - (ℓ : ℤ)); μ] =
      ∑' n : ℕ, maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ)) *
        maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ)) *
        σSq (t - (ℓ : ℤ) - (n : ℤ)) := by
  have ha := summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t
  have hb0 := summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε (t - (ℓ : ℤ))
  have hb : Summable (fun k : ℕ ↦
      (maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (k : ℤ))) ^ 2 * σSq (t - (k : ℤ))) :=
    (hasSum_nat_shift_zero ℓ
      (fun i hi ↦ by rw [maHessenbergCoeff_of_lt _ _ _ _ (by omega), zero_pow (by norm_num),
        zero_mul])
      (fun n ↦ by rw [show t - ((n + ℓ : ℕ) : ℤ) = t - (ℓ : ℤ) - (n : ℤ) by omega])
      hb0.hasSum).summable
  have hrand_shift : woldCramerRandLp p q φ θ ε μ (t - (ℓ : ℤ)) =
      ∑' k : ℕ, maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (k : ℤ)) •
        toLpOrZero μ (ε (t - (k : ℤ))) := by
    have hbase : HasSum (fun n : ℕ ↦
        maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) ((t - (ℓ : ℤ)) - (n : ℤ)) •
          toLpOrZero μ (ε ((t - (ℓ : ℤ)) - (n : ℤ))))
        (woldCramerRandLp p q φ θ ε μ (t - (ℓ : ℤ))) := by
      rw [woldCramerRandLp_def]
      exact ((hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _).mpr hb0).hasSum
    exact (hasSum_nat_shift_zero ℓ
      (fun i hi ↦ by rw [maHessenbergCoeff_of_lt _ _ _ _ (by omega), zero_smul])
      (fun n ↦ by rw [show t - ((n + ℓ : ℕ) : ℤ) = (t - (ℓ : ℤ)) - (n : ℤ) by omega])
      hbase).tsum_eq.symm
  rw [covariance_congr (woldCramerProcess_ae_eq_const_add_rand p q φ θ drift ε t)
      (woldCramerProcess_ae_eq_const_add_rand p q φ θ drift ε (t - (ℓ : ℤ))),
    covariance_const_add_left ((Lp.memLp _).integrable one_le_two) _,
    covariance_const_add_right ((Lp.memLp _).integrable one_le_two) _,
    woldCramerRandLp_def, hrand_shift,
    hε.cov_tsum_smul_toLp (fun _ _ h ↦ by omega) ha hb]
  refine (hasSum_nat_shift_zero ℓ (fun i hi ↦ ?_)
    (fun n ↦ by rw [show t - ((n + ℓ : ℕ) : ℤ) = t - (ℓ : ℤ) - (n : ℤ) by omega])
    (summable_abs_cov_term habs hθ hε t ℓ).of_abs.hasSum).tsum_eq
  rw [maHessenbergCoeff_of_lt p q φ θ (t := t - (ℓ : ℤ)) (r := t - (i : ℤ)) (by omega),
    mul_zero, zero_mul]

/-- The autocovariance series converges unconditionally to $\mathrm{Cov}(y_t, y_{t - \ell})$. -/
theorem hasSum_cov_woldCramerProcess (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) (ℓ : ℕ) :
    HasSum (fun n : ℕ ↦ maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ)) *
        maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ)) *
        σSq (t - (ℓ : ℤ) - (n : ℤ)))
      (cov[woldCramerProcess p q φ θ drift ε μ t,
        woldCramerProcess p q φ θ drift ε μ (t - (ℓ : ℤ)); μ]) := by
  rw [cov_woldCramerProcess habs hθ hε t ℓ]
  exact (summable_abs_cov_term habs hθ hε t ℓ).of_abs.hasSum

omit [IsProbabilityMeasure μ] in
/-- Lag-`0` specialization of `cov_woldCramerProcess` recovers the unconditional variance. -/
theorem cov_woldCramerProcess_zero (t : ℤ) :
    cov[woldCramerProcess p q φ θ drift ε μ t,
        woldCramerProcess p q φ θ drift ε μ (t - ((0 : ℕ) : ℤ)); μ] =
      Var[woldCramerProcess p q φ θ drift ε μ t; μ] := by
  simp only [Nat.cast_zero, sub_zero]
  exact covariance_self (memLp_woldCramerProcess p q φ θ drift ε μ t).aemeasurable

/-- Pure AR($p$) (`q = 0`) specialization of `cov_woldCramerProcess`. -/
theorem cov_woldCramerProcess_pure_ar (habs : HasAbsSummableGreen p φ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) (ℓ : ℕ) :
    cov[woldCramerProcess p 0 φ θ drift ε μ t,
        woldCramerProcess p 0 φ θ drift ε μ (t - (ℓ : ℤ)); μ] =
      ∑' n : ℕ, principalDet p φ t (t - (ℓ : ℤ) - (n : ℤ)) *
        principalDet p φ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ)) *
        σSq (t - (ℓ : ℤ) - (n : ℤ)) := by
  rw [cov_woldCramerProcess (q := 0) (Bθ := 0) habs (fun l hl ↦ by simp at hl) hε t ℓ]
  simp only [maHessenbergCoeff_zero_ma]

private lemma sum_abs_maHessenbergCoeff_le_of_forward_bound {Cf Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ) {t : ℤ}
    (hfwd : ∀ k : ℕ,
      ∑ ℓ ∈ Finset.range (k + 1), |principalDet p φ (t - (ℓ : ℤ)) (t - (k : ℤ))| ≤ Cf) (k : ℕ) :
    ∑ ℓ ∈ Finset.range (k + 1), |maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (k : ℤ))| ≤
      (1 + (q : ℝ) * max 0 Bθ) * Cf := by
  have hCf0 : 0 ≤ Cf := le_trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hfwd 0)
  let B := max 0 Bθ
  have hstep : ∑ ℓ ∈ Finset.range (k + 1), |maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (k : ℤ))| ≤
      (∑ ℓ ∈ Finset.range (k + 1), |principalDet p φ (t - (ℓ : ℤ)) (t - (k : ℤ))|) +
        B * ∑ l ∈ Finset.Icc 1 q, ∑ ℓ ∈ Finset.range (k + 1),
          |principalDet p φ (t - (ℓ : ℤ)) (t - (k : ℤ) + (l : ℤ))| := by
    rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_
    rw [maHessenbergCoeff_def]
    refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) _)
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((hθ l hl _).trans (le_max_right 0 Bθ)) (abs_nonneg _)
  have hj : ∀ l ∈ Finset.Icc 1 q, ∑ ℓ ∈ Finset.range (k + 1),
      |principalDet p φ (t - (ℓ : ℤ)) (t - (k : ℤ) + (l : ℤ))| ≤ Cf := by
    intro l _
    by_cases hlk : l ≤ k
    · have h1 : ∑ ℓ ∈ Finset.range (k + 1),
            |principalDet p φ (t - (ℓ : ℤ)) (t - (k : ℤ) + (l : ℤ))| =
          ∑ ℓ ∈ Finset.range (k + 1), |principalDet p φ (t - (ℓ : ℤ)) (t - ((k - l : ℕ) : ℤ))| :=
        Finset.sum_congr rfl fun ℓ _ ↦ by congr 2; omega
      have h2 : ∑ ℓ ∈ Finset.range (k - l + 1),
            |principalDet p φ (t - (ℓ : ℤ)) (t - ((k - l : ℕ) : ℤ))| =
          ∑ ℓ ∈ Finset.range (k + 1), |principalDet p φ (t - (ℓ : ℤ)) (t - ((k - l : ℕ) : ℤ))| :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun ℓ _ hnot ↦ by
          have hlt : k - l < ℓ := by simp only [Finset.mem_range, not_lt] at hnot; omega
          rw [principalDet_of_lt _ _ (by omega), abs_zero]
      rw [h1, ← h2]; exact hfwd (k - l)
    · rw [Finset.sum_eq_zero fun ℓ _ ↦ by rw [principalDet_of_lt _ _ (by omega), abs_zero]]
      exact hCf0
  calc ∑ ℓ ∈ Finset.range (k + 1), |maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (k : ℤ))|
    _ ≤ Cf + B * ∑ _l ∈ Finset.Icc 1 q, Cf :=
        hstep.trans (add_le_add (hfwd k)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hj) (le_max_left 0 Bθ)))
    _ = (1 + (q : ℝ) * B) * Cf := by
        rw [Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]; ring

/-- **Repaired absolute summability of autocovariances**: in addition to backward absolute
summability `HasAbsSummableGreen`, a uniform forward column bound
$\sum_{\ell=0}^k |\xi(t - \ell, t - k)| \le C_f$ guarantees
$\sum_{\ell=0}^{\infty} |\mathrm{Cov}(y_t, y_{t - \ell})| < \infty$. -/
theorem summable_abs_cov_woldCramerProcess_of_forward_bound (habs : HasAbsSummableGreen p φ)
    {Bθ : ℝ} (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) {t : ℤ}
    (hfwd : ∃ Cf : ℝ, ∀ k : ℕ,
      ∑ ℓ ∈ Finset.range (k + 1), |principalDet p φ (t - (ℓ : ℤ)) (t - (k : ℤ))| ≤ Cf) :
    Summable (fun ℓ : ℕ ↦
      |cov[woldCramerProcess p q φ θ drift ε μ t,
           woldCramerProcess p q φ θ drift ε μ (t - (ℓ : ℤ)); μ]|) := by
  obtain ⟨Cf, hCf⟩ := hfwd
  obtain ⟨M, hMpos, hM⟩ := hε.exists_sigmaSq_bound
  have hma_sum := (summable_abs_maHessenbergCoeff habs hθ t).1
  let K : ℝ := M * ((1 + (q : ℝ) * max 0 Bθ) * Cf)
  refine summable_of_sum_range_le (c := K * ∑' k : ℕ, |maHessenbergCoeff p q φ θ t (t - (k : ℤ))|)
    (fun _ ↦ abs_nonneg _) fun N ↦ ?_
  let term (ℓ k : ℕ) : ℝ :=
    if ℓ ≤ k then
      |maHessenbergCoeff p q φ θ t (t - (k : ℤ))| *
        |maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (k : ℤ))| * M
    else 0
  let tail (ℓ n : ℕ) : ℝ :=
    |maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ))| *
      |maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ))| * M
  have htail_sum : ∀ ℓ : ℕ, Summable (tail ℓ) := fun ℓ ↦ by
    have h1 : Summable (fun n : ℕ ↦ (maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ))) ^ 2) :=
      ((summable_sq_maHessenbergCoeff habs hθ t).comp_injective
        (add_left_injective ℓ)).congr fun n ↦ by
        simp only [Function.comp_apply, show t - ((n + ℓ : ℕ) : ℤ) = t - (ℓ : ℤ) - (n : ℤ) by omega]
    have h2 := summable_sq_maHessenbergCoeff habs hθ (t - (ℓ : ℤ))
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((h1.add h2).mul_left (1 / 2)).mul_right M)
    set a := maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ))
    set b := maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ))
    have hab : |a| * |b| ≤ (1 / 2 : ℝ) * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    linarith [mul_le_mul_of_nonneg_right hab hMpos.le]
  have hterm_hasSum : ∀ ℓ : ℕ, HasSum (term ℓ) (∑' n : ℕ, tail ℓ n) := fun ℓ ↦
    hasSum_nat_shift_zero ℓ (fun i hi ↦ by simp [term, Nat.not_le.mpr hi]) (fun n ↦ by
      simp only [term, tail, Nat.le_add_left, ↓reduceIte,
        show t - ((n + ℓ : ℕ) : ℤ) = t - (ℓ : ℤ) - (n : ℤ) by omega]) (htail_sum ℓ).hasSum
  have hle_ℓ : ∀ ℓ : ℕ,
      |cov[woldCramerProcess p q φ θ drift ε μ t,
           woldCramerProcess p q φ θ drift ε μ (t - (ℓ : ℤ)); μ]| ≤ ∑' k : ℕ, term ℓ k := by
    intro ℓ
    rw [cov_woldCramerProcess habs hθ hε t ℓ, (hterm_hasSum ℓ).tsum_eq]
    have habs_cov := summable_abs_cov_term habs hθ hε t ℓ
    have hnorm_sum : Summable (fun n : ℕ ↦ ‖maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ)) *
        maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ)) *
        σSq (t - (ℓ : ℤ) - (n : ℤ))‖) := by
      simpa only [Real.norm_eq_abs] using habs_cov
    have hnorm : |∑' n : ℕ, maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ)) *
          maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ)) *
          σSq (t - (ℓ : ℤ) - (n : ℤ))| ≤
        ∑' n : ℕ, |maHessenbergCoeff p q φ θ t (t - (ℓ : ℤ) - (n : ℤ)) *
          maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (ℓ : ℤ) - (n : ℤ)) *
          σSq (t - (ℓ : ℤ) - (n : ℤ))| := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
    refine hnorm.trans (habs_cov.tsum_le_tsum (fun n ↦ ?_) (htail_sum ℓ))
    rw [abs_mul, abs_mul, abs_of_pos (hM _).1]
    exact mul_le_mul_of_nonneg_left (hM _).2 (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc ∑ ℓ ∈ Finset.range N, |cov[woldCramerProcess p q φ θ drift ε μ t,
          woldCramerProcess p q φ θ drift ε μ (t - (ℓ : ℤ)); μ]|
    _ ≤ ∑ ℓ ∈ Finset.range N, ∑' k : ℕ, term ℓ k := Finset.sum_le_sum fun ℓ _ ↦ hle_ℓ ℓ
    _ = ∑' k : ℕ, ∑ ℓ ∈ Finset.range N, term ℓ k :=
        (Summable.tsum_finsetSum fun ℓ _ ↦ (hterm_hasSum ℓ).summable).symm
    _ ≤ ∑' k : ℕ, K * |maHessenbergCoeff p q φ θ t (t - (k : ℤ))| := by
        refine (summable_sum fun ℓ _ ↦ (hterm_hasSum ℓ).summable).tsum_le_tsum
          (fun k ↦ ?_) (hma_sum.mul_left K)
        have h1 : ∑ ℓ ∈ Finset.range N, term ℓ k ≤ ∑ ℓ ∈ Finset.range (k + 1), term ℓ k := by
          have hle_max := Finset.sum_le_sum_of_subset_of_nonneg
            (f := fun ℓ ↦ term ℓ k) (Finset.range_mono (le_max_left N (k + 1)))
            (fun ℓ _ _ ↦ by dsimp [term]; split_ifs <;> positivity)
          have heq_k : ∑ ℓ ∈ Finset.range (k + 1), term ℓ k =
              ∑ ℓ ∈ Finset.range (max N (k + 1)), term ℓ k :=
            Finset.sum_subset (Finset.range_mono (le_max_right N (k + 1))) fun ℓ _ hnot ↦ by
              have hlt : k < ℓ := by simp only [Finset.mem_range, not_lt] at hnot; omega
              simp [term, Nat.not_le.mpr hlt]
          exact hle_max.trans_eq heq_k.symm
        have hcol : ∑ ℓ ∈ Finset.range (k + 1), term ℓ k =
            |maHessenbergCoeff p q φ θ t (t - (k : ℤ))| * M * ∑ ℓ ∈ Finset.range (k + 1),
              |maHessenbergCoeff p q φ θ (t - (ℓ : ℤ)) (t - (k : ℤ))| := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
          have hℓk : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
          simp only [term, hℓk, ↓reduceIte]; ring
        have hbound := sum_abs_maHessenbergCoeff_le_of_forward_bound hθ hCf k
        calc ∑ ℓ ∈ Finset.range N, term ℓ k
          _ ≤ |maHessenbergCoeff p q φ θ t (t - (k : ℤ))| * M *
                ((1 + (q : ℝ) * max 0 Bθ) * Cf) :=
              (h1.trans_eq hcol).trans (mul_le_mul_of_nonneg_left hbound (by positivity))
          _ = K * |maHessenbergCoeff p q φ θ t (t - (k : ℤ))| := by dsimp [K]; ring
    _ = K * ∑' k : ℕ, |maHessenbergCoeff p q φ θ t (t - (k : ℤ))| := tsum_mul_left

/-- Corollary: a uniform forward `tsum` bound $\sum_{k=0}^{\infty} |\xi(r + k, r)| \le C_f$ for
all $r \le t$ implies absolute summability of the lag autocovariances at time $t$. -/
theorem summable_abs_cov_woldCramerProcess_of_forward_tsum_bound (habs : HasAbsSummableGreen p φ)
    {Bθ : ℝ} (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) {t : ℤ}
    (hfwd : ∃ Cf : ℝ, ∀ r : ℤ, r ≤ t →
      Summable (fun k : ℕ ↦ |principalDet p φ (r + (k : ℤ)) r|) ∧
      ∑' k : ℕ, |principalDet p φ (r + (k : ℤ)) r| ≤ Cf) :
    Summable (fun ℓ : ℕ ↦
      |cov[woldCramerProcess p q φ θ drift ε μ t,
           woldCramerProcess p q φ θ drift ε μ (t - (ℓ : ℤ)); μ]|) := by
  obtain ⟨Cf, hCf⟩ := hfwd
  refine summable_abs_cov_woldCramerProcess_of_forward_bound habs hθ hε ⟨Cf, fun k ↦ ?_⟩
  obtain ⟨hsum, hle⟩ := hCf (t - (k : ℤ)) (by omega)
  have hrew : (∑ ℓ ∈ Finset.range (k + 1), |principalDet p φ (t - (ℓ : ℤ)) (t - (k : ℤ))|) =
      ∑ j ∈ Finset.range (k + 1), |principalDet p φ ((t - (k : ℤ)) + (j : ℤ)) (t - (k : ℤ))| :=
    sum_range_succ_rev k _ _ fun ℓ hℓ ↦ by congr 2; omega
  rw [hrew]
  exact (hsum.sum_le_tsum (Finset.range (k + 1)) (fun _ _ ↦ abs_nonneg _)).trans hle

/-- **Time-invariant corollary**: for constant AR coefficients $\phi_m(t) = c_m$, backward and
forward Green-function sums coincide, so `HasAbsSummableGreen` alone implies absolute summability
of the autocovariance sequence. -/
theorem summable_abs_cov_woldCramerProcess_const {c : ℕ → ℝ}
    (habs : HasAbsSummableGreen p (fun m _ ↦ c m)) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) (t : ℤ) :
    Summable (fun ℓ : ℕ ↦
      |cov[woldCramerProcess p q (fun m _ ↦ c m) θ drift ε μ t,
           woldCramerProcess p q (fun m _ ↦ c m) θ drift ε μ (t - (ℓ : ℤ)); μ]|) := by
  refine summable_abs_cov_woldCramerProcess_of_forward_bound habs hθ hε
    ⟨∑' j : ℕ, |principalDet p (fun m _ ↦ c m) t (t - (j : ℤ))|, fun k ↦ ?_⟩
  have hrew : (∑ ℓ ∈ Finset.range (k + 1),
        |principalDet p (fun m _ ↦ c m) (t - (ℓ : ℤ)) (t - (k : ℤ))|) =
      ∑ j ∈ Finset.range (k + 1), |principalDet p (fun m _ ↦ c m) t (t - (j : ℤ))| :=
    sum_range_succ_rev k _ _ fun ℓ hℓ ↦ by
      have hL : principalDet p (fun m _ ↦ c m) (t - (ℓ : ℤ)) (t - (k : ℤ)) =
          principalDet p (fun m _ ↦ c m) ((k - ℓ : ℕ) : ℤ) 0 := by
        rw [show t - (ℓ : ℤ) = (t - (k : ℤ)) + ((k - ℓ : ℕ) : ℤ) by omega, principalDet_const_eq]
      have hR : principalDet p (fun m _ ↦ c m) t (t - ((k - ℓ : ℕ) : ℤ)) =
          principalDet p (fun m _ ↦ c m) ((k - ℓ : ℕ) : ℤ) 0 := by
        have := principalDet_const_eq p c (t - ((k - ℓ : ℕ) : ℤ)) ((k - ℓ : ℕ) : ℤ)
        rwa [sub_add_cancel] at this
      rw [hL, hR]
  rw [hrew]
  exact (habs t).sum_le_tsum (Finset.range (k + 1)) (fun _ _ ↦ abs_nonneg _)

end Autocovariance

/-! ### 3. Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- The Rademacher coordinate process on $\mathbb{Z} \to \mathrm{Bool}$ under the infinite product
of `fairCoinMeasure` is a genuine innovation process with unit variance $\sigma^2(t) = 1$. -/
theorem isInnovationProcess_rademacherCoordProcess :
    IsInnovationProcess rademacherCoordProcess (fun _ ↦ (1 : ℝ))
      (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) := by
  have hw := isWhiteNoise_rademacherCoordProcess
  rw [isInnovationProcess_iff]
  exact ⟨hw.memLp, hw.integral_eq_zero, hw.variance_eq, fun _ _ h ↦ hw.cov_eq_zero h,
    ⟨1, zero_lt_one, fun _ ↦ ⟨zero_lt_one, le_rfl⟩⟩⟩

private noncomputable def altPhi (m : ℕ) (t : ℤ) : ℝ :=
  if m = 1 then (if t % 2 = 0 then (1 / 2 : ℝ) else 1 / 4) else 0

private noncomputable def altTheta (l : ℕ) (_ : ℤ) : ℝ :=
  if l = 1 then (1 / 3 : ℝ) else 0

private lemma abs_principalDet_altPhi_le (t : ℤ) (n : ℕ) :
    |principalDet 1 altPhi t (t - (n : ℤ))| ≤ (1 / 2 : ℝ) ^ n := by
  rw [principalDet_arOne altPhi (by omega), Finset.abs_prod]
  have hle : ∏ r ∈ Finset.Icc (t - (n : ℤ) + 1) t, |altPhi 1 r| ≤
      ∏ _r ∈ Finset.Icc (t - (n : ℤ) + 1) t, (1 / 2 : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ by
      dsimp [altPhi]; split_ifs <;> norm_num
  refine hle.trans_eq ?_
  rw [Finset.prod_const, Int.card_Icc, show (t + 1 - (t - (n : ℤ) + 1)).toNat = n by omega]

private lemma hasUniformAbsSummableGreen_altPhi : HasUniformAbsSummableGreen 1 altPhi := by
  rw [hasUniformAbsSummableGreen_iff]
  have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num at h; exact h
  have habs : HasAbsSummableGreen 1 altPhi := fun t ↦
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (abs_principalDet_altPhi_le t) hgeom.summable
  exact ⟨habs, 2, fun t ↦ ((habs t).tsum_le_tsum (abs_principalDet_altPhi_le t)
    hgeom.summable).trans_eq hgeom.tsum_eq⟩

private lemma altPhi_one_of_even {r : ℤ} (h : r % 2 = 0) : altPhi 1 r = 1 / 2 := by
  simp [altPhi, h]

private lemma altPhi_one_of_odd {r : ℤ} (h : r % 2 ≠ 0) : altPhi 1 r = 1 / 4 := by
  simp [altPhi, h]

private lemma principalDet_altPhi_zero (k : ℕ) :
    principalDet 1 altPhi 0 (-(2 * (k : ℤ))) = (1 / 8 : ℝ) ^ k ∧
    principalDet 1 altPhi 0 (-(2 * (k : ℤ) + 1)) = (1 / 2 : ℝ) * (1 / 8 : ℝ) ^ k := by
  have hev : ∀ j : ℕ, principalDet 1 altPhi 0 (-(2 * (j : ℤ))) = (1 / 8 : ℝ) ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [principalDet_arOne altPhi (by omega),
        show Finset.Icc (-(2 * ((j + 1 : ℕ) : ℤ)) + 1) 0 = insert (-(2 * (j : ℤ)) - 1)
          (insert (-(2 * (j : ℤ))) (Finset.Icc (-(2 * (j : ℤ)) + 1) 0)) from by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
        ← principalDet_arOne altPhi (by omega), ih,
        altPhi_one_of_odd (by omega), altPhi_one_of_even (by omega), pow_succ]
      ring
  refine ⟨hev k, ?_⟩
  rw [principalDet_arOne altPhi (by omega),
    show Finset.Icc (-(2 * (k : ℤ) + 1) + 1) 0 =
      insert (-(2 * (k : ℤ))) (Finset.Icc (-(2 * (k : ℤ)) + 1) 0) from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
    ← principalDet_arOne altPhi (by omega), hev k, altPhi_one_of_even (by omega)]

private lemma principalDet_altPhi_negOne (k : ℕ) :
    principalDet 1 altPhi (-1) (-1 - 2 * (k : ℤ)) = (1 / 8 : ℝ) ^ k ∧
    principalDet 1 altPhi (-1) (-1 - (2 * (k : ℤ) + 1)) = (1 / 4 : ℝ) * (1 / 8 : ℝ) ^ k := by
  have hev : ∀ j : ℕ, principalDet 1 altPhi (-1) (-1 - 2 * (j : ℤ)) = (1 / 8 : ℝ) ^ j := by
    intro j; induction j with
    | zero => simp
    | succ j ih =>
      rw [principalDet_arOne altPhi (by omega),
        show Finset.Icc (-1 - 2 * ((j + 1 : ℕ) : ℤ) + 1) (-1) = insert (-1 - 2 * (j : ℤ) - 1)
          (insert (-1 - 2 * (j : ℤ)) (Finset.Icc (-1 - 2 * (j : ℤ) + 1) (-1))) from by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
        Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
        ← principalDet_arOne altPhi (by omega), ih,
        altPhi_one_of_even (by omega), altPhi_one_of_odd (by omega), pow_succ]
      ring
  refine ⟨hev k, ?_⟩
  rw [principalDet_arOne altPhi (by omega),
    show Finset.Icc (-1 - (2 * (k : ℤ) + 1) + 1) (-1) =
      insert (-1 - 2 * (k : ℤ)) (Finset.Icc (-1 - 2 * (k : ℤ) + 1) (-1)) from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.prod_insert (by simp only [Finset.mem_Icc]; omega),
    ← principalDet_arOne altPhi (by omega), hev k, altPhi_one_of_odd (by omega)]

private lemma maCoeff_altPhi_zero (k : ℕ) :
    maHessenbergCoeff 1 1 altPhi altTheta 0 (-(2 * (k : ℤ) + 1)) = (5 / 6 : ℝ) * (1 / 8 : ℝ) ^ k ∧
    maHessenbergCoeff 1 1 altPhi altTheta 0 (-(2 * (k : ℤ) + 2)) =
      (7 / 24 : ℝ) * (1 / 8 : ℝ) ^ k := by
  constructor
  · rw [maHessenbergCoeff_def, Finset.Icc_self, Finset.sum_singleton,
      show -(2 * (k : ℤ) + 1) + ((1 : ℕ) : ℤ) = -(2 * (k : ℤ)) by omega,
      (principalDet_altPhi_zero k).2, (principalDet_altPhi_zero k).1]
    dsimp [altTheta]; norm_num; ring
  · rw [maHessenbergCoeff_def, Finset.Icc_self, Finset.sum_singleton,
      show -(2 * (k : ℤ) + 2) + ((1 : ℕ) : ℤ) = -(2 * (k : ℤ) + 1) by omega,
      show -(2 * (k : ℤ) + 2) = -(2 * ((k + 1 : ℕ) : ℤ)) by push_cast; ring,
      (principalDet_altPhi_zero (k + 1)).1, (principalDet_altPhi_zero k).2, pow_succ]
    dsimp [altTheta]; norm_num; ring

private lemma maCoeff_altPhi_negOne (k : ℕ) :
    maHessenbergCoeff 1 1 altPhi altTheta (-1) (-1 - (2 * (k : ℤ) + 1)) =
      (7 / 12 : ℝ) * (1 / 8 : ℝ) ^ k ∧
    maHessenbergCoeff 1 1 altPhi altTheta (-1) (-1 - (2 * (k : ℤ) + 2)) =
      (5 / 24 : ℝ) * (1 / 8 : ℝ) ^ k := by
  constructor
  · rw [maHessenbergCoeff_def, Finset.Icc_self, Finset.sum_singleton,
      show -1 - (2 * (k : ℤ) + 1) + ((1 : ℕ) : ℤ) = -1 - 2 * (k : ℤ) by omega,
      (principalDet_altPhi_negOne k).2, (principalDet_altPhi_negOne k).1]
    dsimp [altTheta]; norm_num; ring
  · rw [maHessenbergCoeff_def, Finset.Icc_self, Finset.sum_singleton,
      show -1 - (2 * (k : ℤ) + 2) + ((1 : ℕ) : ℤ) = -1 - (2 * (k : ℤ) + 1) by omega,
      show -1 - (2 * (k : ℤ) + 2) = -1 - 2 * ((k + 1 : ℕ) : ℤ) by push_cast; ring,
      (principalDet_altPhi_negOne (k + 1)).1, (principalDet_altPhi_negOne k).2, pow_succ]
    dsimp [altTheta]; norm_num; ring

/-- Concrete non-vacuity witness on a genuinely time-varying ARMA($1, 1$) model with alternating
AR coefficient $\phi_1(t) \in \{1/2, 1/4\}$, moving-average coefficient $\theta_1(t) = 1/3$,
unit drift $\varphi(t) = 1$, and Rademacher innovations on $\mathbb{Z} \to \mathrm{Bool}$:
verifies uniform absolute summability, DTV-ARMA solution, $L^2$ asymptotic stability, absolute
summability of autocovariances, exact mean $12/7$, exact positive variance $1016/567$, and exact
lag-$1$ autocovariance $583/567$. -/
theorem altARMA11_woldCramer_witness :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let φ : ℕ → ℤ → ℝ := fun m t ↦ if m = 1 then (if t % 2 = 0 then 1 / 2 else 1 / 4) else 0
    let θ : ℕ → ℤ → ℝ := fun l _ ↦ if l = 1 then 1 / 3 else 0
    let drift : ℤ → ℝ := fun _ ↦ 1
    let y : ℤ → (ℤ → Bool) → ℝ := woldCramerProcess 1 1 φ θ drift rademacherCoordProcess μ
    HasUniformAbsSummableGreen 1 φ ∧
      SolvesDTVARMA 1 1 φ θ drift rademacherCoordProcess y μ ∧
      IsAsymptoticallyStableL2 1 (fun m r _ ↦ φ m r) y μ ∧
      ∫ ω, y 0 ω ∂μ = 12 / 7 ∧
      Var[y 0; μ] = 1016 / 567 ∧
      0 < Var[y 0; μ] ∧
      cov[y 0, y (-1); μ] = 583 / 567 ∧
      Summable (fun ℓ : ℕ ↦ |cov[y 0, y (0 - (ℓ : ℤ)); μ]|) := by
  intro μ φ θ drift y
  have hφ_eq : φ = altPhi := rfl
  have hθ_eq : θ = altTheta := rfl
  have hunif : HasUniformAbsSummableGreen 1 φ := hφ_eq ▸ hasUniformAbsSummableGreen_altPhi
  have hε := isInnovationProcess_rademacherCoordProcess
  have hd : ∀ t : ℤ, |drift t| ≤ (1 : ℝ) := fun _ ↦ by dsimp [drift]; norm_num
  have hθ : ∀ l ∈ Finset.Icc 1 1, ∀ t : ℤ, |θ l t| ≤ (1 / 3 : ℝ) := fun l hl _ ↦ by
    obtain rfl : l = 1 := by simp only [Finset.mem_Icc] at hl; omega
    dsimp [θ]; norm_num
  have hg64 : HasSum (fun k : ℕ ↦ (1 / 64 : ℝ) ^ k) (64 / 63) := by
    have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 64) (by norm_num)
    norm_num at h; exact h
  have hmean : ∫ ω, y 0 ω ∂μ = 12 / 7 := by
    rw [show y = woldCramerProcess 1 1 φ θ drift rademacherCoordProcess μ from rfl,
      integral_woldCramerProcess hunif.1 hθ hε 0]
    have hg8 : HasSum (fun k : ℕ ↦ (1 / 8 : ℝ) ^ k) (8 / 7) := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)
      norm_num at h; exact h
    have hcomb : HasSum (fun n : ℕ ↦ principalDet 1 φ 0 (0 - (n : ℤ)) * drift (0 - (n : ℤ)))
        (8 / 7 + (1 / 2 : ℝ) * (8 / 7)) := by
      refine HasSum.even_add_odd ?_ ?_
      · convert hg8 using 1; ext k
        simp only [drift, mul_one, zero_sub, hφ_eq, Nat.cast_mul, Nat.cast_ofNat]
        exact (principalDet_altPhi_zero k).1
      · convert hg8.mul_left (1 / 2 : ℝ) using 1; ext k
        simp only [drift, mul_one, zero_sub, hφ_eq, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
          Nat.cast_one]
        exact (principalDet_altPhi_zero k).2
    rw [hcomb.tsum_eq]; norm_num
  have hvar : Var[y 0; μ] = 1016 / 567 := by
    rw [show y = woldCramerProcess 1 1 φ θ drift rademacherCoordProcess μ from rfl,
      variance_woldCramerProcess hunif.1 hθ hε 0,
      (summable_sq_maHessenbergCoeff_mul_sigmaSq hunif.1 hθ hε 0).tsum_eq_zero_add]
    simp only [Nat.cast_zero, sub_zero, maHessenbergCoeff_self, one_pow, mul_one]
    have htail : HasSum (fun n : ℕ ↦ (maHessenbergCoeff 1 1 φ θ 0 (0 - ((n + 1 : ℕ) : ℤ))) ^ 2)
        ((25 / 36 : ℝ) * (64 / 63) + (49 / 576 : ℝ) * (64 / 63)) := by
      refine HasSum.even_add_odd ?_ ?_
      · convert hg64.mul_left (25 / 36 : ℝ) using 1; ext k
        rw [zero_sub, hφ_eq, hθ_eq, show ((2 * k + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 1 by push_cast; ring,
          (maCoeff_altPhi_zero k).1, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      · convert hg64.mul_left (49 / 576 : ℝ) using 1; ext k
        rw [zero_sub, hφ_eq, hθ_eq,
          show ((2 * k + 1 + 1 : ℕ) : ℤ) = 2 * (k : ℤ) + 2 by push_cast; ring,
          (maCoeff_altPhi_zero k).2, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    rw [htail.tsum_eq]; norm_num
  have hcov : cov[y 0, y (-1); μ] = 583 / 567 := by
    rw [show (-1 : ℤ) = 0 - ((1 : ℕ) : ℤ) by norm_num,
      show y = woldCramerProcess 1 1 φ θ drift rademacherCoordProcess μ from rfl,
      cov_woldCramerProcess hunif.1 hθ hε 0 1,
      (summable_abs_cov_term hunif.1 hθ hε 0 1).of_abs.tsum_eq_zero_add]
    have h0 : maHessenbergCoeff 1 1 φ θ 0 (0 - ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) *
        maHessenbergCoeff 1 1 φ θ (0 - ((1 : ℕ) : ℤ)) (0 - ((1 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) * 1 =
        (5 / 6 : ℝ) := by
      simp only [Nat.cast_one, Nat.cast_zero, sub_zero, maHessenbergCoeff_self, mul_one, hφ_eq,
        hθ_eq]
      simpa using (maCoeff_altPhi_zero 0).1
    rw [h0]
    have htail : HasSum (fun n : ℕ ↦
        maHessenbergCoeff 1 1 φ θ 0 (0 - ((1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) *
          maHessenbergCoeff 1 1 φ θ (0 - ((1 : ℕ) : ℤ)) (0 - ((1 : ℕ) : ℤ) - ((n + 1 : ℕ) : ℤ)) *
          1)
        ((49 / 288 : ℝ) * (64 / 63) + (25 / 1152 : ℝ) * (64 / 63)) := by
      refine HasSum.even_add_odd ?_ ?_
      · convert hg64.mul_left (49 / 288 : ℝ) using 1; ext k
        rw [hφ_eq, hθ_eq, show (0 : ℤ) - ((1 : ℕ) : ℤ) = -1 by norm_num,
          show (-1 : ℤ) - ((2 * k + 1 : ℕ) : ℤ) = -(2 * (k : ℤ) + 2) by push_cast; ring,
          (maCoeff_altPhi_zero k).2, show -(2 * (k : ℤ) + 2) = -1 - (2 * (k : ℤ) + 1) by ring,
          (maCoeff_altPhi_negOne k).1, mul_one]
        have hpow : (1 / 8 : ℝ) ^ k * (1 / 8 : ℝ) ^ k = (1 / 64 : ℝ) ^ k := by
          rw [← mul_pow]; norm_num
        linarith
      · convert hg64.mul_left (25 / 1152 : ℝ) using 1; ext k
        rw [hφ_eq, hθ_eq, show (0 : ℤ) - ((1 : ℕ) : ℤ) = -1 by norm_num,
          show (-1 : ℤ) - ((2 * k + 1 + 1 : ℕ) : ℤ) = -(2 * ((k + 1 : ℕ) : ℤ) + 1) by
            push_cast; ring, (maCoeff_altPhi_zero (k + 1)).1,
          show -(2 * ((k + 1 : ℕ) : ℤ) + 1) = -1 - (2 * (k : ℤ) + 2) by push_cast; ring,
          (maCoeff_altPhi_negOne k).2, mul_one, pow_succ]
        have hpow : (1 / 8 : ℝ) ^ k * (1 / 8 : ℝ) ^ k = (1 / 64 : ℝ) ^ k := by
          rw [← mul_pow]; norm_num
        linarith
    rw [htail.tsum_eq]; norm_num
  have hfwd : ∃ Cf : ℝ, ∀ k : ℕ,
      ∑ ℓ ∈ Finset.range (k + 1), |principalDet 1 φ (0 - (ℓ : ℤ)) (0 - (k : ℤ))| ≤ Cf := by
    refine ⟨2, fun k ↦ ?_⟩
    have hbij : (∑ ℓ ∈ Finset.range (k + 1), |principalDet 1 φ (0 - (ℓ : ℤ)) (0 - (k : ℤ))|) =
        ∑ j ∈ Finset.range (k + 1),
          |principalDet 1 φ (0 - ((k - j : ℕ) : ℤ)) ((0 - ((k - j : ℕ) : ℤ)) - (j : ℤ))| :=
      sum_range_succ_rev k _ _ fun ℓ hℓ ↦ by congr 2 <;> omega
    have hgeom : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at h; exact h
    exact (hbij.le.trans (Finset.sum_le_sum fun j _ ↦ hφ_eq ▸ abs_principalDet_altPhi_le _ j)).trans
      ((hgeom.summable.sum_le_tsum (Finset.range (k + 1)) (fun _ _ ↦ by positivity)).trans_eq
        hgeom.tsum_eq)
  exact ⟨hunif, solvesDTVARMA_woldCramerProcess hunif.1 hd hθ hε,
    isAsymptoticallyStableL2_woldCramerProcess hunif.1 hd hθ hε, hmean, hvar,
    by rw [hvar]; norm_num, hcov,
    summable_abs_cov_woldCramerProcess_of_forward_bound hunif.1 hθ hε hfwd⟩

end NonVacuityWitnesses

/-! ### 4. Counterexample A: Backward Absolute Summability Without Forward Bound (Section 5.3) -/

section CounterexampleAutocov

private noncomputable def ceWeight (j : ℕ) : ℝ := by
  classical
  exact if ∃ m : ℕ, j = 4 ^ m then (1 / 8 : ℝ) else 1

private noncomputable def cePhiA (r : ℤ) : ℝ :=
  if r ≤ 0 then ceWeight (-r).toNat else 1 / 2

private lemma cePhiA_bounds (r : ℤ) : 0 < cePhiA r ∧ cePhiA r ≤ 1 := by
  classical
  dsimp [cePhiA, ceWeight]; split_ifs <;> constructor <;> norm_num

private lemma principalDet_cePhiA_pos (t s : ℤ) (hst : s ≤ t) :
    0 < principalDet 1 (fun _ ↦ cePhiA) t s := by
  rw [principalDet_arOne _ hst]; exact Finset.prod_pos fun r _ ↦ (cePhiA_bounds r).1

private lemma principalDet_cePhiA_mul (t u s : ℤ) (hsu : s ≤ u) (hut : u ≤ t) :
    principalDet 1 (fun _ ↦ cePhiA) t s =
      principalDet 1 (fun _ ↦ cePhiA) t u * principalDet 1 (fun _ ↦ cePhiA) u s := by
  rw [principalDet_arOne _ (hsu.trans hut), principalDet_arOne _ hut, principalDet_arOne _ hsu,
    show Finset.Icc (s + 1) t = Finset.Icc (u + 1) t ∪ Finset.Icc (s + 1) u from by
      ext r; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
    Finset.prod_union (Finset.disjoint_left.mpr fun r h1 h2 ↦ by
      have := (Finset.mem_Icc.mp h1).1; have := (Finset.mem_Icc.mp h2).2; omega)]

private lemma principalDet_cePhiA_zero_eq_prod (k : ℕ) :
    principalDet 1 (fun _ ↦ cePhiA) 0 (-(k : ℤ)) = ∏ j ∈ Finset.range k, ceWeight j := by
  rw [principalDet_arOne _ (by omega)]
  refine Finset.prod_nbij' (fun r ↦ (-r).toNat) (fun j ↦ -(j : ℤ))
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hj; omega, by omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun j _ ↦ by omega) (fun r hr ↦ by
      have hr2 : r ≤ 0 := (Finset.mem_Icc.mp hr).2
      dsimp [cePhiA]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr2))

private lemma principalDet_cePhiA_neg_eq_prod (ℓ n : ℕ) :
    principalDet 1 (fun _ ↦ cePhiA) (-(ℓ : ℤ)) (-(ℓ : ℤ) - (n : ℤ)) =
      ∏ j ∈ Finset.Ico ℓ (ℓ + n), ceWeight j := by
  rw [principalDet_arOne _ (by omega)]
  refine Finset.prod_nbij' (fun r ↦ (-r).toNat) (fun j ↦ -(j : ℤ))
    (fun r hr ↦ Finset.mem_Ico.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
      by have := Finset.mem_Icc.mp hr; omega⟩)
    (fun j hj ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Ico.mp hj; omega,
      by have := Finset.mem_Ico.mp hj; omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun j _ ↦ by omega) (fun r hr ↦ by
      have hr2 : r ≤ 0 := by have := (Finset.mem_Icc.mp hr).2; omega
      dsimp [cePhiA]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hr2))

private lemma prod_ceWeight_block (m k : ℕ) (hk1 : 4 ^ m < k) (hk2 : k ≤ 4 ^ (m + 1)) :
    ∏ j ∈ Finset.range k, ceWeight j = (1 / 8 : ℝ) ^ (m + 1) := by
  classical
  let P : ℕ → Prop := fun j ↦ ∃ i : ℕ, j = 4 ^ i
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range k) P]
  have hfilt : (Finset.range k).filter P = (Finset.range (m + 1)).image (fun i : ℕ ↦ 4 ^ i) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image, P]
    constructor
    · rintro ⟨hjk, i, rfl⟩
      exact ⟨i, (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp (lt_of_lt_of_le hjk hk2), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (Nat.lt_succ_iff.mp hi)) hk1,
        i, rfl⟩
  have hp1 : ∏ j ∈ (Finset.range k).filter P, ceWeight j = (1 / 8 : ℝ) ^ (m + 1) := by
    have hcongr : ∏ j ∈ (Finset.range k).filter P, ceWeight j =
        ∏ _j ∈ (Finset.range k).filter P, (1 / 8 : ℝ) :=
      Finset.prod_congr rfl fun j hj ↦ by
        have hP : P j := (Finset.mem_filter.mp hj).2
        dsimp [ceWeight]; exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hP)
    rw [hcongr, hfilt, Finset.prod_const,
      Finset.card_image_of_injective _ (Nat.pow_right_injective (by norm_num : 1 < 4)),
      Finset.card_range]
  have hp2 : ∏ j ∈ (Finset.range k).filter (fun j ↦ ¬ P j), ceWeight j = 1 :=
    Finset.prod_eq_one fun j hj ↦ by
      have hnP : ¬ P j := (Finset.mem_filter.mp hj).2
      dsimp [ceWeight]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnP h)
  rw [hp1, hp2, mul_one]

private lemma hasAbsSummableGreen_cePhiA : HasAbsSummableGreen 1 (fun _ ↦ cePhiA) := by
  have hpart : ∀ n : ℕ,
      ∑ k ∈ Finset.range (4 ^ n + 1), |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - (k : ℤ))| =
        2 + ∑ m ∈ Finset.range n, (3 / 8 : ℝ) * (1 / 2 : ℝ) ^ m := by
    intro n; induction n with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      rw [show (1 + 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
      have h0 : |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - ((0 : ℕ) : ℤ))| = 1 := by simp
      have h1 : |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - ((1 : ℕ) : ℤ))| = 1 := by
        rw [zero_sub, principalDet_cePhiA_zero_eq_prod 1, Finset.prod_range_one]
        have hnot : ¬ ∃ m : ℕ, 0 = 4 ^ m := fun ⟨m, hm⟩ ↦ (pow_ne_zero m (by norm_num)) hm.symm
        classical
        dsimp [ceWeight]; rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h), abs_one]
      rw [h0, h1]; norm_num
    | succ n ih =>
      have hpow : 4 ^ n ≤ 4 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
      rw [show Finset.range (4 ^ (n + 1) + 1) =
            Finset.range (4 ^ n + 1) ∪ Finset.Ioc (4 ^ n) (4 ^ (n + 1)) from by
            ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun k h1 h2 ↦ by
          simp only [Finset.mem_range, Finset.mem_Ioc] at h1 h2; omega),
        ih, Finset.sum_range_succ, add_assoc]
      congr 1
      have hblock : ∑ k ∈ Finset.Ioc ((4 : ℕ) ^ n) ((4 : ℕ) ^ (n + 1)),
            |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - (k : ℤ))| =
          ∑ _k ∈ Finset.Ioc ((4 : ℕ) ^ n) ((4 : ℕ) ^ (n + 1)), (1 / 8 : ℝ) ^ (n + 1) :=
        Finset.sum_congr rfl fun k hk ↦ by
          obtain ⟨hk1, hk2⟩ := Finset.mem_Ioc.mp hk
          rw [zero_sub, principalDet_cePhiA_zero_eq_prod, prod_ceWeight_block n k hk1 hk2,
            abs_of_nonneg (by positivity)]
      rw [hblock, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, pow_succ 4 n]
      have hcard : ((4 ^ n * 4 - 4 ^ n : ℕ) : ℝ) = 3 * (4 : ℝ) ^ n := by
        rw [show 4 ^ n * 4 - 4 ^ n = 3 * 4 ^ n by omega]; push_cast; ring
      rw [hcard, pow_succ (1 / 8 : ℝ) n]
      have hcomb : (4 : ℝ) ^ n * (1 / 8 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
      linarith
  have h0 : Summable (fun k : ℕ ↦ |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - (k : ℤ))|) := by
    refine summable_of_sum_range_le (c := 11 / 4) (fun _ ↦ abs_nonneg _) fun N ↦ ?_
    have hN : N ≤ 4 ^ N + 1 := by
      have := lt_of_lt_of_le (Nat.lt_two_pow_self (n := N))
        (Nat.pow_le_pow_left (by norm_num : 2 ≤ 4) N)
      omega
    have hgeom : HasSum (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) 2 := by
      have h := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      norm_num at h; exact h
    have hle : ∑ k ∈ Finset.range (4 ^ N + 1),
        |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - (k : ℤ))| ≤ 11 / 4 := by
      rw [hpart N, ← Finset.mul_sum]
      have hs := (hgeom.summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)).trans_eq
        hgeom.tsum_eq
      linarith
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
      (fun _ _ _ ↦ abs_nonneg _)).trans hle
  intro t
  rcases le_or_gt t 0 with ht | ht
  · have hpos := principalDet_cePhiA_pos 0 t ht
    have hrew : (fun n : ℕ ↦ |principalDet 1 (fun _ ↦ cePhiA) t (t - (n : ℤ))|) =
        fun n : ℕ ↦ (principalDet 1 (fun _ ↦ cePhiA) 0 t)⁻¹ *
          |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - ((n + (-t).toNat : ℕ) : ℤ))| := funext fun n ↦ by
      rw [show (0 : ℤ) - ((n + (-t).toNat : ℕ) : ℤ) = t - (n : ℤ) by omega,
        principalDet_cePhiA_mul 0 t (t - (n : ℤ)) (by omega) ht, abs_mul,
        abs_of_pos hpos, inv_mul_cancel_left₀ hpos.ne']
    rw [hrew]
    exact (h0.comp_injective (add_left_injective (-t).toNat)).mul_left _
  · rw [← summable_nat_add_iff t.toNat]
    have hrew : (fun n : ℕ ↦ |principalDet 1 (fun _ ↦ cePhiA) t (t - ((n + t.toNat : ℕ) : ℤ))|) =
        fun n : ℕ ↦ |principalDet 1 (fun _ ↦ cePhiA) t 0| *
          |principalDet 1 (fun _ ↦ cePhiA) 0 (0 - (n : ℤ))| := funext fun n ↦ by
      rw [principalDet_cePhiA_mul t 0 (t - ((n + t.toNat : ℕ) : ℤ)) (by omega) ht.le, abs_mul,
        show t - ((n + t.toNat : ℕ) : ℤ) = 0 - (n : ℤ) by omega]
    rw [hrew]; exact h0.mul_left _

/-- **Counterexample to autocovariance absolute summability without a forward bound**: there
exists a bounded strictly positive AR(1) coefficient $\phi_1(r) \in (0, 1]$ satisfying backward
absolute summability `HasAbsSummableGreen 1 (fun _ ↦ φ)` for all $t \in \mathbb{Z}$, with zero
drift and $q = 0$ driven by the unit-variance Rademacher innovation process, whose lag
autocovariance sequence at $t = 0$ is not absolutely summable. -/
theorem not_summable_abs_cov_of_hasAbsSummableGreen :
    ∃ φ : ℤ → ℝ,
      (∀ r : ℤ, 0 < φ r ∧ φ r ≤ 1) ∧
      HasAbsSummableGreen 1 (fun _ ↦ φ) ∧
      ¬ Summable (fun ℓ : ℕ ↦
        |cov[woldCramerProcess 1 0 (fun _ ↦ φ) (fun _ _ ↦ 0) (fun _ ↦ 0)
              rademacherCoordProcess (Measure.infinitePi (Function.const ℤ fairCoinMeasure)) 0,
            woldCramerProcess 1 0 (fun _ ↦ φ) (fun _ _ ↦ 0) (fun _ ↦ 0)
              rademacherCoordProcess (Measure.infinitePi (Function.const ℤ fairCoinMeasure))
              (0 - (ℓ : ℤ));
            Measure.infinitePi (Function.const ℤ fairCoinMeasure)]|) := by
  let μ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let y := woldCramerProcess 1 0 (fun _ ↦ cePhiA) (fun _ _ ↦ 0) (fun _ ↦ 0)
    rademacherCoordProcess μ
  refine ⟨cePhiA, cePhiA_bounds, hasAbsSummableGreen_cePhiA, fun hsum ↦ ?_⟩
  have hε := isInnovationProcess_rademacherCoordProcess
  have hblock_ge : ∀ m : ℕ, (1 / 4 : ℝ) * (2 : ℝ) ^ m ≤
      ∑ ℓ ∈ Finset.Ioc ((4 : ℕ) ^ m) (2 * (4 : ℕ) ^ m), |cov[y 0, y (0 - (ℓ : ℤ)); μ]| := by
    intro m
    have hterm_ge : ∀ ℓ ∈ Finset.Ioc ((4 : ℕ) ^ m) (2 * (4 : ℕ) ^ m),
        (2 * (4 : ℝ) ^ m) * (1 / 8 : ℝ) ^ (m + 1) ≤ |cov[y 0, y (0 - (ℓ : ℤ)); μ]| := by
      intro ℓ hℓ; obtain ⟨hℓ1, hℓ2⟩ := Finset.mem_Ioc.mp hℓ
      rw [show y = woldCramerProcess 1 0 (fun _ ↦ cePhiA) (fun _ _ ↦ 0) (fun _ ↦ 0)
          rademacherCoordProcess μ from rfl,
        cov_woldCramerProcess_pure_ar hasAbsSummableGreen_cePhiA hε 0 ℓ]
      have hcov_sum := (summable_abs_cov_term (q := 0) (θ := fun _ _ ↦ 0) (Bθ := 0)
        hasAbsSummableGreen_cePhiA (fun l hl ↦ by simp at hl) hε 0 ℓ).of_abs
      simp only [maHessenbergCoeff_zero_ma] at hcov_sum
      have hge_part := (hcov_sum.sum_le_tsum (Finset.range (2 * 4 ^ m)) fun n _ ↦ by
        have hp1 := (principalDet_cePhiA_pos 0 (0 - (ℓ : ℤ) - (n : ℤ)) (by omega)).le
        have hp2 := (principalDet_cePhiA_pos (0 - (ℓ : ℤ)) (0 - (ℓ : ℤ) - (n : ℤ)) (by omega)).le
        positivity).trans (le_abs_self _)
      refine le_trans ?_ hge_part
      have heq_const : ∑ n ∈ Finset.range (2 * 4 ^ m),
            principalDet 1 (fun _ ↦ cePhiA) 0 (0 - (ℓ : ℤ) - (n : ℤ)) *
              principalDet 1 (fun _ ↦ cePhiA) (0 - (ℓ : ℤ)) (0 - (ℓ : ℤ) - (n : ℤ)) * 1 =
          ∑ _n ∈ Finset.range (2 * 4 ^ m), (1 / 8 : ℝ) ^ (m + 1) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        have hnlt : n < 2 * 4 ^ m := Finset.mem_range.mp hn
        have h1 : principalDet 1 (fun _ ↦ cePhiA) 0 (0 - (ℓ : ℤ) - (n : ℤ)) =
            (1 / 8 : ℝ) ^ (m + 1) := by
          rw [show (0 : ℤ) - (ℓ : ℤ) - (n : ℤ) = -((ℓ + n : ℕ) : ℤ) by push_cast; ring,
            principalDet_cePhiA_zero_eq_prod]
          exact prod_ceWeight_block m (ℓ + n) (by omega) (by rw [pow_succ]; omega)
        have h2 : principalDet 1 (fun _ ↦ cePhiA) (0 - (ℓ : ℤ)) (0 - (ℓ : ℤ) - (n : ℤ)) = 1 := by
          rw [zero_sub, principalDet_cePhiA_neg_eq_prod]
          refine Finset.prod_eq_one fun j hj ↦ ?_
          obtain ⟨hj1, hj2⟩ := Finset.mem_Ico.mp hj
          have hnot : ¬ ∃ i : ℕ, j = 4 ^ i := by
            rintro ⟨i, rfl⟩
            have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp (by omega : 4 ^ m < 4 ^ i)
            have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 4)).mp
              (by rw [pow_succ]; omega : 4 ^ i < 4 ^ (m + 1))
            omega
          classical
          dsimp [ceWeight]; exact ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h)
        rw [h1, h2, mul_one, mul_one]
      rw [heq_const, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    refine le_trans ?_ (Finset.sum_le_sum hterm_ge)
    rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul,
      show ((2 * 4 ^ m - 4 ^ m : ℕ) : ℝ) = (4 : ℝ) ^ m from by
        rw [show 2 * 4 ^ m - 4 ^ m = 4 ^ m by omega]; push_cast; ring,
      pow_succ (1 / 8 : ℝ) m]
    have hcomb : (4 : ℝ) ^ m * (4 : ℝ) ^ m * (1 / 8 : ℝ) ^ m = (2 : ℝ) ^ m := by
      rw [← mul_pow, ← mul_pow]; norm_num
    linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * ∑' ℓ : ℕ, |cov[y 0, y (0 - (ℓ : ℤ)); μ]|)
  have hle1 : (1 / 4 : ℝ) * (2 : ℝ) ^ m ≤ ∑' ℓ : ℕ, |cov[y 0, y (0 - (ℓ : ℤ)); μ]| :=
    (hblock_ge m).trans (hsum.sum_le_tsum (Finset.Ioc ((4 : ℕ) ^ m) (2 * (4 : ℕ) ^ m))
      (fun _ _ ↦ abs_nonneg _))
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := by exact_mod_cast Nat.lt_two_pow_self (n := m)
  linarith

end CounterexampleAutocov

/-! ### 5. Counterexample B: Stochastic AR(1) Stability Without Independence (Section 4.1) -/

section CounterexampleStochStab

private noncomputable def geomMeasure : Measure ℕ :=
  Measure.sum fun n : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac n

private lemma geomMeasure_apply_singleton (k : ℕ) :
    geomMeasure {k} = ((2 : ℝ≥0∞)⁻¹) ^ (k + 1) := by
  rw [geomMeasure, Measure.sum_apply _ (measurableSet_singleton k), tsum_eq_single k]
  · simp [Measure.dirac_apply' _ (measurableSet_singleton k)]
  · intro n hnk; simp [Measure.dirac_apply' _ (measurableSet_singleton k), hnk.symm]

private instance instIsProbabilityMeasureGeomMeasure : IsProbabilityMeasure geomMeasure := by
  constructor
  rw [geomMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm : (fun n : ℕ ↦ (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac n) Set.univ) =
      fun n : ℕ ↦ (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ n := funext fun n ↦ by
    simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.mem_univ,
      Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, pow_succ']
  rw [hterm, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

private lemma geomMeasure_tail (N : ℕ) :
    (geomMeasure {n : ℕ | N ≤ n}).toReal = (1 / 2 : ℝ) ^ N := by
  have hmeas : MeasurableSet {n : ℕ | N ≤ n} := MeasurableSet.of_discrete
  rw [geomMeasure, Measure.sum_apply _ hmeas]
  have hrew : (fun n : ℕ ↦ (((2 : ℝ≥0∞)⁻¹) ^ (n + 1) • Measure.dirac n) {n : ℕ | N ≤ n}) =
      fun n : ℕ ↦ if N ≤ n then ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) else 0 := funext fun n ↦ by
    simp only [smul_apply, Measure.dirac_apply' _ hmeas, smul_eq_mul]
    by_cases hn : N ≤ n <;> simp [hn]
  have htail_val : (∑' k : ℕ, if N ≤ k + N then ((2 : ℝ≥0∞)⁻¹) ^ (k + N + 1) else 0) =
      ((2 : ℝ≥0∞)⁻¹) ^ N := by
    have hcongr : (fun k : ℕ ↦ if N ≤ k + N then ((2 : ℝ≥0∞)⁻¹) ^ (k + N + 1) else 0) =
        fun k : ℕ ↦ ((2 : ℝ≥0∞)⁻¹) ^ N * ((2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹) ^ k) := funext fun k ↦ by
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (Nat.le_add_left N k)),
        show k + N + 1 = N + (k + 1) by omega, pow_add, pow_succ']
    rw [hcongr, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two,
      ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]
  let f : ℕ → ℝ≥0∞ := fun n ↦ if N ≤ n then ((2 : ℝ≥0∞)⁻¹) ^ (n + 1) else 0
  have hbase : HasSum (fun k : ℕ ↦ f (k + N)) (((2 : ℝ≥0∞)⁻¹) ^ N) :=
    htail_val ▸ CompleteLattice.summable.hasSum
  have hfull : HasSum f ((∑ i ∈ Finset.range N, f i) + ((2 : ℝ≥0∞)⁻¹) ^ N) :=
    HasSum.sum_range_add hbase
  rw [Finset.sum_eq_zero fun i hi ↦ by
      have : ¬ N ≤ i := Nat.not_le.mpr (Finset.mem_range.mp hi); simp [f, this], zero_add] at hfull
  rw [hrew, hfull.tsum_eq, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat, one_div]

private noncomputable def ceScale (k : ℤ) (n : ℕ) : ℝ :=
  if 0 ≤ k then 1
  else if n = (-k - 1).toNat then Real.sqrt ((2 : ℝ) ^ (-k - 1).toNat)
  else Real.sqrt (1 / (2 * (1 - (1 / 2 : ℝ) ^ ((-k - 1).toNat + 1))))

private lemma ceScale_bounded (k : ℤ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, |ceScale k n| ≤ B := by
  by_cases hk : 0 ≤ k
  · exact ⟨1, zero_le_one, fun n ↦ by simp [ceScale, hk]⟩
  · let j : ℕ := (-k - 1).toNat
    let a : ℝ := Real.sqrt ((2 : ℝ) ^ j)
    let b : ℝ := Real.sqrt (1 / (2 * (1 - (1 / 2 : ℝ) ^ (j + 1))))
    refine ⟨max a b, le_trans (Real.sqrt_nonneg _) (le_max_left _ _), fun n ↦ ?_⟩
    simp only [ceScale, hk, ↓reduceIte]
    split_ifs
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_left _ _
    · rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact le_max_right _ _

private lemma integral_ceScale_sq (k : ℤ) : ∫ n, (ceScale k n) ^ 2 ∂geomMeasure = 1 := by
  by_cases hk : 0 ≤ k
  · rw [show (fun n : ℕ ↦ (ceScale k n) ^ 2) = fun _ ↦ (1 : ℝ) from funext fun n ↦ by
      simp [ceScale, hk], integral_const, probReal_univ, one_smul]
  · set j : ℕ := (-k - 1).toNat
    have hp_lt : (1 / 2 : ℝ) ^ (j + 1) < 1 := lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_pos j)) (by norm_num)
    have hdenom_pos : 0 < 2 * (1 - (1 / 2 : ℝ) ^ (j + 1)) := by linarith
    let a : ℝ := 1 / (2 * (1 - (1 / 2 : ℝ) ^ (j + 1)))
    have hfun : (fun n : ℕ ↦ (ceScale k n) ^ 2) =
        fun n : ℕ ↦ a + Set.indicator {j} (fun _ ↦ (2 : ℝ) ^ j - a) n := funext fun n ↦ by
      simp only [ceScale, hk, ↓reduceIte]
      by_cases hnj : n = j
      · subst hnj
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
          Set.indicator_of_mem (Set.mem_singleton _), Real.sq_sqrt (by positivity)]; ring
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnj h),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hnj), add_zero]
        exact Real.sq_sqrt (div_nonneg zero_le_one hdenom_pos.le)
    rw [hfun, integral_add (integrable_const a)
        ((integrable_const ((2 : ℝ) ^ j - a)).indicator (measurableSet_singleton j)),
      integral_const, probReal_univ, one_smul,
      integral_indicator_const _ (measurableSet_singleton j), Measure.real_def,
      geomMeasure_apply_singleton j, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      smul_eq_mul, inv_eq_one_div]
    have hmul1 : (1 / 2 : ℝ) ^ (j + 1) * (2 : ℝ) ^ j = 1 / 2 := by
      rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    have hmul2 : (1 - (1 / 2 : ℝ) ^ (j + 1)) * a = 1 / 2 := by
      dsimp [a]; field_simp [hdenom_pos.ne']
    linarith

private noncomputable def ceEpsB (t : ℤ) (ω : ℕ × (ℤ → Bool)) : ℝ :=
  ceScale (t / 2) ω.1 * rademacherCoordProcess t ω.2

private noncomputable def ceYB (t : ℤ) (ω : ℕ × (ℤ → Bool)) : ℝ :=
  if t % 2 = 0 then ceEpsB t ω else 0

private noncomputable def cePhiB (t : ℤ) (ω : ℕ × (ℤ → Bool)) : ℝ :=
  if t % 2 = 0 then
    (if -(2 * ((ω.1 + 1 : ℕ) : ℤ)) < t ∧ t ≤ 0 then (1 : ℝ) else 0)
  else
    -rademacherCoordProcess t ω.2 * rademacherCoordProcess (t - 1) ω.2

private lemma rademacher_sq_eq_one (t : ℤ) (ζ : ℤ → Bool) :
    (rademacherCoordProcess t ζ) ^ 2 = 1 := by
  rw [rademacherCoordProcess_apply]; cases ζ t <;> norm_num

private lemma abs_rademacher_eq_one (t : ℤ) (ζ : ℤ → Bool) :
    |rademacherCoordProcess t ζ| = 1 := by
  rw [rademacherCoordProcess_apply]; cases ζ t <;> norm_num

private lemma abs_cePhiB_le_one (t : ℤ) (ω : ℕ × (ℤ → Bool)) : |cePhiB t ω| ≤ 1 := by
  by_cases ht : t % 2 = 0
  · simp only [cePhiB, ht, ↓reduceIte]; split_ifs <;> norm_num
  · simp only [cePhiB, ht, ↓reduceIte, abs_mul, abs_neg, abs_rademacher_eq_one]; norm_num

private lemma measurable_rademacher (t : ℤ) : Measurable (rademacherCoordProcess t) := by
  rw [show rademacherCoordProcess t = (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ (fun ζ ↦ ζ t)
    from funext fun ζ ↦ rademacherCoordProcess_apply t ζ]
  exact Measurable.of_discrete.comp (measurable_pi_apply t)

private lemma measurable_ceEpsB (t : ℤ) : Measurable (ceEpsB t) := by
  change Measurable (fun ω : ℕ × (ℤ → Bool) ↦ ceScale (t / 2) ω.1 * rademacherCoordProcess t ω.2)
  exact ((Measurable.of_discrete (f := ceScale (t / 2))).comp measurable_fst).mul
    ((measurable_rademacher t).comp measurable_snd)

private lemma measurable_ceYB (t : ℤ) : Measurable (ceYB t) := by
  by_cases ht : t % 2 = 0
  · rw [show ceYB t = ceEpsB t from funext fun ω ↦ by simp [ceYB, ht]]; exact measurable_ceEpsB t
  · rw [show ceYB t = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by simp [ceYB, ht]]
    exact measurable_const

private lemma measurable_cePhiB (t : ℤ) : Measurable (cePhiB t) := by
  by_cases ht : t % 2 = 0
  · rw [show cePhiB t = (fun n : ℕ ↦ if -(2 * ((n + 1 : ℕ) : ℤ)) < t ∧ t ≤ 0 then (1 : ℝ) else 0) ∘
      Prod.fst from funext fun ω ↦ by simp [cePhiB, ht]]
    exact Measurable.of_discrete.comp measurable_fst
  · rw [show cePhiB t = fun ω ↦
      -rademacherCoordProcess t ω.2 * rademacherCoordProcess (t - 1) ω.2 from
      funext fun ω ↦ by simp [cePhiB, ht]]
    exact ((measurable_rademacher t).comp measurable_snd).neg.mul
      ((measurable_rademacher (t - 1)).comp measurable_snd)

private lemma ceEpsB_memLp (t : ℤ) :
    MemLp (ceEpsB t) 2
      (geomMeasure.prod (Measure.infinitePi (Function.const ℤ fairCoinMeasure))) := by
  obtain ⟨B, _, hB⟩ := ceScale_bounded (t / 2)
  refine MemLp.of_bound (measurable_ceEpsB t).aestronglyMeasurable B (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, ceEpsB, abs_mul, abs_rademacher_eq_one, mul_one]; exact hB ω.1

private lemma ceEpsB_isInnovationProcess :
    IsInnovationProcess ceEpsB (fun _ ↦ (1 : ℝ))
      (geomMeasure.prod (Measure.infinitePi (Function.const ℤ fairCoinMeasure))) := by
  let μB : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let μ : Measure (ℕ × (ℤ → Bool)) := geomMeasure.prod μB
  have hw := isWhiteNoise_rademacherCoordProcess
  have hmean : ∀ t : ℤ, ∫ ω, ceEpsB t ω ∂μ = 0 := fun t ↦ by
    change ∫ ω, ceScale (t / 2) ω.1 * rademacherCoordProcess t ω.2 ∂(geomMeasure.prod μB) = 0
    rw [integral_prod_mul (ceScale (t / 2)) (rademacherCoordProcess t),
      hw.integral_eq_zero t, mul_zero]
  have hvar : ∀ t : ℤ, Var[ceEpsB t; μ] = 1 := fun t ↦ by
    rw [variance_eq_sub (ceEpsB_memLp t), hmean t, zero_pow (by norm_num), sub_zero]
    have hsq : (fun ω : ℕ × (ℤ → Bool) ↦ (ceEpsB t ω) ^ 2) =
        fun ω ↦ (ceScale (t / 2) ω.1) ^ 2 * (1 : ℝ) := funext fun ω ↦ by
      rw [ceEpsB, mul_pow, rademacher_sq_eq_one, mul_one]
    change ∫ ω, (ceEpsB t ω) ^ 2 ∂(geomMeasure.prod μB) = 1
    rw [hsq, integral_prod_mul (fun n ↦ (ceScale (t / 2) n) ^ 2) (fun _ ↦ (1 : ℝ)),
      integral_ceScale_sq, integral_const, probReal_univ, one_smul, mul_one]
  have hcov : ∀ t s : ℤ, t ≠ s → cov[ceEpsB t, ceEpsB s; μ] = 0 := fun t s hts ↦ by
    rw [covariance_eq_sub (ceEpsB_memLp t) (ceEpsB_memLp s), hmean t, hmean s, mul_zero, sub_zero]
    have hprod : (fun ω : ℕ × (ℤ → Bool) ↦ ceEpsB t ω * ceEpsB s ω) =
        fun ω ↦ (ceScale (t / 2) ω.1 * ceScale (s / 2) ω.1) *
          (rademacherCoordProcess t ω.2 * rademacherCoordProcess s ω.2) := funext fun ω ↦ by
      dsimp [ceEpsB]; ring
    change ∫ ω, ceEpsB t ω * ceEpsB s ω ∂(geomMeasure.prod μB) = 0
    rw [hprod, integral_prod_mul (fun n ↦ ceScale (t / 2) n * ceScale (s / 2) n)
      (fun ζ ↦ rademacherCoordProcess t ζ * rademacherCoordProcess s ζ),
      hw.integral_mul_eq_zero hts, mul_zero]
  rw [isInnovationProcess_iff]
  exact ⟨ceEpsB_memLp, hmean, hvar, hcov, ⟨1, zero_lt_one, fun _ ↦ ⟨zero_lt_one, le_rfl⟩⟩⟩

private lemma ceYB_solvesTVARMA :
    SolvesTVARMA 1 0 (fun _ ↦ cePhiB) (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ceEpsB ceYB
      (geomMeasure.prod (Measure.infinitePi (Function.const ℤ fairCoinMeasure))) := by
  rw [solvesTVARMA_iff]; intro t; refine ae_of_all _ fun ω ↦ ?_
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, maProcessStoch_apply,
    show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, add_zero, zero_add]
  by_cases ht : t % 2 = 0
  · have htm1 : (t - 1) % 2 ≠ 0 := by omega
    simp [ceYB, ht, htm1]
  · have htm1 : (t - 1) % 2 = 0 := by omega
    have hdiv : (t - 1) / 2 = t / 2 := by omega
    simp only [ceYB, ht, ↓reduceIte, htm1, cePhiB, ceEpsB, hdiv]
    have hsq := rademacher_sq_eq_one (t - 1) ω.2
    have hcalc : (-rademacherCoordProcess t ω.2 * rademacherCoordProcess (t - 1) ω.2) *
        (ceScale (t / 2) ω.1 * rademacherCoordProcess (t - 1) ω.2) +
        ceScale (t / 2) ω.1 * rademacherCoordProcess t ω.2 =
        ceScale (t / 2) ω.1 * rademacherCoordProcess t ω.2 *
          (1 - (rademacherCoordProcess (t - 1) ω.2) ^ 2) := by ring
    rw [hcalc, hsq, sub_self, mul_zero]

private lemma cePhiB_principalDet_sq_eq_zero {t s : ℤ} (hst : s < t - 1) {n : ℕ}
    (hn : 2 * ((n + 1 : ℕ) : ℤ) ≤ -s - 1) (ζ : ℤ → Bool) :
    (principalDet 1 (fun _ r ↦ cePhiB r (n, ζ)) t s) ^ 2 = 0 := by
  rw [principalDet_arOne _ (by omega), ← Finset.prod_pow]
  have hex : ∃ r ∈ Finset.Icc (s + 1) t, (cePhiB r (n, ζ)) ^ 2 = 0 := by
    by_cases hle : -(2 * ((n + 1 : ℕ) : ℤ)) ≤ t
    · refine ⟨-(2 * ((n + 1 : ℕ) : ℤ)), Finset.mem_Icc.mpr ⟨by omega, hle⟩, ?_⟩
      dsimp [cePhiB]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
        ite_eq_right_iff.mpr fun _ ↦ by omega, zero_pow (by norm_num)]
    · refine ⟨2 * (t / 2), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      dsimp [cePhiB]; rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (by omega)),
        ite_eq_right_iff.mpr fun _ ↦ by omega, zero_pow (by norm_num)]
  obtain ⟨r, hr, hr0⟩ := hex; exact Finset.prod_eq_zero hr hr0

/-- **Counterexample to stochastic $L^2$ stability without independence**:
on the probability space $\mathbb{N} \times (\mathbb{Z} \to \mathrm{Bool})$, there exist a
unit-variance innovation process $\varepsilon_t$ (uncorrelated with all past $y_s$ for $s < t$),
a uniformly bounded stochastic AR(1) coefficient $|\phi_1(t)| \le 1$ with
$\mathbb{E}[\xi(t, s)^2] \to 0$ as $s \to -\infty$ for every $t \in \mathbb{Z}$, and an
$L^2$-bounded solution $y_t$ of $y_t = \phi_1(t)\,y_{t-1} + \varepsilon_t$ that is not
asymptotically stable in $L^2$. -/
theorem exists_stoch_ar_not_asymptoticallyStableL2 :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : @Measure Ω mΩ)
      (ε : ℤ → Ω → ℝ) (σSq : ℤ → ℝ) (φ : ℕ → ℤ → Ω → ℝ) (y : ℤ → Ω → ℝ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ μ ∧
        IsInnovationProcess ε σSq μ ∧
        (∀ t : ℤ, ∀ ω : Ω, |φ 1 t ω| ≤ 1) ∧
        (∀ m ∈ Finset.Icc 1 1, ∀ t : ℤ, MemLp (φ m t) 2 μ) ∧
        (∀ m ∈ Finset.Icc 1 1, ∃ C : ℝ, ∀ t : ℤ, ∫ ω, (φ m t ω) ^ 2 ∂μ ≤ C) ∧
        (∀ t : ℤ, Tendsto
          (fun s : ℤ ↦ ∫ ω, (principalDet 1 (fun m r ↦ φ m r ω) t s) ^ 2 ∂μ)
          atBot (nhds 0)) ∧
        (∀ t : ℤ, MemLp (y t) 2 μ) ∧
        (∃ B : ℝ, ∀ t : ℤ, ∫ ω, (y t ω) ^ 2 ∂μ ≤ B) ∧
        (∀ t s : ℤ, s < t → cov[ε t, y s; μ] = 0) ∧
        SolvesTVARMA 1 0 φ (fun _ _ _ ↦ 0) (fun _ _ ↦ 0) ε y μ ∧
        ¬ IsAsymptoticallyStableL2 1 φ y μ := by
  let μB : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
  let μ : Measure (ℕ × (ℤ → Bool)) := geomMeasure.prod μB
  have hε := ceEpsB_isInnovationProcess
  have hφL2 : ∀ m ∈ Finset.Icc 1 1, ∀ t : ℤ, MemLp (cePhiB t) 2 μ := fun _ _ t ↦
    MemLp.of_bound (measurable_cePhiB t).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]; exact abs_cePhiB_le_one t ω)
  have hφB : ∀ m ∈ Finset.Icc 1 1, ∃ C : ℝ, ∀ t : ℤ, ∫ ω, (cePhiB t ω) ^ 2 ∂μ ≤ C := fun _ _ ↦
    ⟨1, fun t ↦ (integral_mono ((hφL2 1 (by simp) t).integrable_sq) (integrable_const 1) fun ω ↦ by
        rw [← sq_abs]; nlinarith [abs_cePhiB_le_one t ω, abs_nonneg (cePhiB t ω)]).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])⟩
  have hyL2 : ∀ t : ℤ, MemLp (ceYB t) 2 μ := fun t ↦ by
    by_cases ht : t % 2 = 0
    · rw [show ceYB t = ceEpsB t from funext fun ω ↦ by simp [ceYB, ht]]; exact ceEpsB_memLp t
    · rw [show ceYB t = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by simp [ceYB, ht]]; exact memLp_const 0
  have hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (ceYB t ω) ^ 2 ∂μ ≤ B := ⟨1, fun t ↦ by
    by_cases ht : t % 2 = 0
    · rw [show ceYB t = ceEpsB t from funext fun ω ↦ by simp [ceYB, ht]]
      exact (hε.integral_sq_eq t).le
    · rw [show ceYB t = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by simp [ceYB, ht]]; simp⟩
  have hcov_past : ∀ t s : ℤ, s < t → cov[ceEpsB t, ceYB s; μ] = 0 := fun t s hst ↦ by
    by_cases hs : s % 2 = 0
    · rw [show ceYB s = ceEpsB s from funext fun ω ↦ by simp [ceYB, hs]]
      exact hε.cov_eq_zero hst.ne'
    · rw [show ceYB s = fun _ ↦ (0 : ℝ) from funext fun ω ↦ by simp [ceYB, hs]]
      exact covariance_const_right 0
  have hξ_le_one : ∀ (t s : ℤ) (_ : s ≤ t) (ω : ℕ × (ℤ → Bool)),
      (principalDet 1 (fun _ r ↦ cePhiB r ω) t s) ^ 2 ≤ 1 := fun t s hst ω ↦ by
    rw [principalDet_arOne _ hst, ← Finset.prod_pow]
    exact Finset.prod_le_one₀ (fun _ _ ↦ sq_nonneg _) fun r _ ↦ by
      rw [← sq_abs]; nlinarith [abs_cePhiB_le_one r ω, abs_nonneg (cePhiB r ω)]
  have hξ_lim : ∀ t : ℤ, Tendsto
      (fun s : ℤ ↦ ∫ ω, (principalDet 1 (fun _ r ↦ cePhiB r ω) t s) ^ 2 ∂μ) atBot (nhds 0) := by
    intro t
    have hlim_pow : Tendsto (fun s : ℤ ↦ (1 / 2 : ℝ) ^ ((-s - 1) / 2).toNat) atBot (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (tendsto_atTop.mpr fun N ↦ eventually_atBot.mpr ⟨-(2 * (N : ℤ) + 1), fun s hs ↦ by omega⟩)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_pow
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    filter_upwards [eventually_lt_atBot (t - 1)] with s hst
    let N₀ : ℕ := ((-s - 1) / 2).toNat
    have hmeas_ξ : Measurable (fun ω : ℕ × (ℤ → Bool) ↦
        (principalDet 1 (fun _ r ↦ cePhiB r ω) t s) ^ 2) := by
      rw [show (fun ω : ℕ × (ℤ → Bool) ↦ (principalDet 1 (fun _ r ↦ cePhiB r ω) t s) ^ 2) =
        fun ω ↦ (∏ r ∈ Finset.Icc (s + 1) t, cePhiB r ω) ^ 2 from funext fun ω ↦ by
        rw [principalDet_arOne _ (by omega)]]
      exact (Finset.measurable_prod _ fun r _ ↦ measurable_cePhiB r).pow_const 2
    have hint_ξ : Integrable (fun ω : ℕ × (ℤ → Bool) ↦
        (principalDet 1 (fun _ r ↦ cePhiB r ω) t s) ^ 2) μ :=
      (MemLp.of_bound hmeas_ξ.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact hξ_le_one t s (by omega) ω)).integrable one_le_two
    have hSmeas : MeasurableSet ({n : ℕ | N₀ ≤ n} ×ˢ (Set.univ : Set (ℤ → Bool))) :=
      MeasurableSet.of_discrete.prod MeasurableSet.univ
    have hdom : ∀ ω : ℕ × (ℤ → Bool), (principalDet 1 (fun _ r ↦ cePhiB r ω) t s) ^ 2 ≤
        Set.indicator ({n : ℕ | N₀ ≤ n} ×ˢ (Set.univ : Set (ℤ → Bool)))
          (fun _ ↦ (1 : ℝ)) ω := fun ω ↦ by
      by_cases hN : N₀ ≤ ω.1
      · rw [Set.indicator_of_mem (Set.mem_prod.mpr ⟨hN, Set.mem_univ _⟩)]
        exact hξ_le_one t s (by omega) ω
      · rw [Set.indicator_of_notMem (fun h ↦ hN (Set.mem_prod.mp h).1),
          cePhiB_principalDet_sq_eq_zero hst (by omega) ω.2]
    refine (integral_mono hint_ξ ((integrable_const (1 : ℝ)).indicator hSmeas) hdom).trans_eq ?_
    rw [integral_indicator_const _ hSmeas, Measure.real_def, Measure.prod_prod, measure_univ,
      mul_one, geomMeasure_tail N₀, smul_eq_mul, mul_one]
  have hnot_stab : ¬ IsAsymptoticallyStableL2 1 (fun _ ↦ cePhiB) ceYB μ := by
    rw [isAsymptoticallyStableL2_iff]; intro hstab
    have hsub := (hstab 0).2.comp (tendsto_atBot.mpr fun b ↦
      eventually_atTop.mpr ⟨(-b).toNat, fun m hm ↦ by omega⟩ :
      Tendsto (fun m : ℕ ↦ -(2 * ((m + 1 : ℕ) : ℤ))) atTop atBot)
    have hge : ∀ m : ℕ, (1 / 2 : ℝ) ≤
        ∫ ω, (homSol 1 (fun _ r ↦ cePhiB r ω) (fun r ↦ ceYB r ω) 0 (-(2 * ((m + 1 : ℕ) : ℤ)))) ^ 2
          ∂μ := by
      intro m
      let s : ℤ := -(2 * ((m + 1 : ℕ) : ℤ))
      have hhom_eq : ∀ ω : ℕ × (ℤ → Bool),
          (homSol 1 (fun _ r ↦ cePhiB r ω) (fun r ↦ ceYB r ω) 0 s) ^ 2 =
            (principalDet 1 (fun _ r ↦ cePhiB r ω) 0 s) ^ 2 * (ceYB s ω) ^ 2 := fun ω ↦ by
        rw [homSol_def, Finset.Icc_self, Finset.sum_singleton, fundamentalSol_one,
          show s + 1 - ((1 : ℕ) : ℤ) = s by ring, mul_pow]
      have hmeas_hom : Measurable (fun ω : ℕ × (ℤ → Bool) ↦
          (homSol 1 (fun _ r ↦ cePhiB r ω) (fun r ↦ ceYB r ω) 0 s) ^ 2) := by
        rw [show (fun ω : ℕ × (ℤ → Bool) ↦
            (homSol 1 (fun _ r ↦ cePhiB r ω) (fun r ↦ ceYB r ω) 0 s) ^ 2) =
          fun ω ↦ (∏ r ∈ Finset.Icc (s + 1) 0, cePhiB r ω) ^ 2 * (ceYB s ω) ^ 2 from
          funext fun ω ↦ by rw [hhom_eq ω, principalDet_arOne _ (by omega)]]
        exact ((Finset.measurable_prod _ fun r _ ↦ measurable_cePhiB r).pow_const 2).mul
          ((measurable_ceYB s).pow_const 2)
      obtain ⟨B, _, hB⟩ := ceScale_bounded (s / 2)
      have hint_hom : Integrable (fun ω : ℕ × (ℤ → Bool) ↦
          (homSol 1 (fun _ r ↦ cePhiB r ω) (fun r ↦ ceYB r ω) 0 s) ^ 2) μ := by
        refine (MemLp.of_bound hmeas_hom.aestronglyMeasurable (B ^ 2)
          (ae_of_all _ fun ω ↦ ?_)).integrable one_le_two
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hhom_eq ω]
        have hyB2 : (ceYB s ω) ^ 2 ≤ B ^ 2 := by
          by_cases hs : s % 2 = 0
          · simp only [ceYB, hs, ↓reduceIte, ceEpsB, mul_pow, rademacher_sq_eq_one, mul_one]
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB ω.1) 2
          · simp only [ceYB, hs, ↓reduceIte, zero_pow (by norm_num : 2 ≠ 0)]; exact sq_nonneg B
        exact (mul_le_mul (hξ_le_one 0 s (by omega) ω) hyB2 (sq_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      have hSmeas : MeasurableSet (({m} : Set ℕ) ×ˢ (Set.univ : Set (ℤ → Bool))) :=
        (measurableSet_singleton m).prod MeasurableSet.univ
      have hlow : ∀ ω : ℕ × (ℤ → Bool),
          Set.indicator (({m} : Set ℕ) ×ˢ (Set.univ : Set (ℤ → Bool))) (fun _ ↦ (2 : ℝ) ^ m) ω ≤
            (homSol 1 (fun _ r ↦ cePhiB r ω) (fun r ↦ ceYB r ω) 0 s) ^ 2 := fun ω ↦ by
        by_cases hmem : ω ∈ ({m} : Set ℕ) ×ˢ (Set.univ : Set (ℤ → Bool))
        · rw [Set.indicator_of_mem hmem, hhom_eq ω]
          have hm_eq : ω.1 = m := Set.mem_singleton_iff.mp (Set.mem_prod.mp hmem).1
          have hξ_one : (principalDet 1 (fun _ r ↦ cePhiB r ω) 0 s) ^ 2 = 1 := by
            rw [principalDet_arOne _ (by omega), ← Finset.prod_pow]
            refine Finset.prod_eq_one fun r hr ↦ ?_
            obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
            by_cases hev : r % 2 = 0
            · simp only [cePhiB, hev, ↓reduceIte]
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨by omega, hr2⟩), one_pow]
            · simp only [cePhiB, hev, ↓reduceIte]
              rw [mul_pow, neg_pow, rademacher_sq_eq_one, rademacher_sq_eq_one]; norm_num
          have hy_val : (ceYB s ω) ^ 2 = (2 : ℝ) ^ m := by
            have hs_ev : s % 2 = 0 := by omega
            have hs_neg : ¬ (0 : ℤ) ≤ s / 2 := by omega
            have hj_eq : (-(s / 2) - 1).toNat = m := by omega
            simp only [ceYB, hs_ev, ↓reduceIte, ceEpsB, mul_pow, rademacher_sq_eq_one, mul_one,
              ceScale, hs_neg, hj_eq, hm_eq]
            exact Real.sq_sqrt (by positivity)
          rw [hξ_one, hy_val, one_mul]
        · rw [Set.indicator_of_notMem hmem]; exact sq_nonneg _
      have hint_low : ∫ ω, Set.indicator (({m} : Set ℕ) ×ˢ (Set.univ : Set (ℤ → Bool)))
          (fun _ ↦ (2 : ℝ) ^ m) ω ∂μ = 1 / 2 := by
        rw [integral_indicator_const _ hSmeas, Measure.real_def, Measure.prod_prod, measure_univ,
          mul_one, geomMeasure_apply_singleton m, ENNReal.toReal_pow, ENNReal.toReal_inv,
          ENNReal.toReal_ofNat, smul_eq_mul, inv_eq_one_div, pow_succ', mul_assoc, ← mul_pow]
        norm_num
      rw [← hint_low]
      exact integral_mono ((integrable_const ((2 : ℝ) ^ m)).indicator hSmeas) hint_hom hlow
    linarith [ge_of_tendsto' hsub hge]
  exact ⟨ℕ × (ℤ → Bool), inferInstance, μ, ceEpsB, fun _ ↦ 1, fun _ ↦ cePhiB, ceYB,
    inferInstance, inferInstance, hε, abs_cePhiB_le_one, hφL2, hφB, hξ_lim, hyL2, hyB,
    hcov_past, ceYB_solvesTVARMA, hnot_stab⟩

end CounterexampleStochStab

end Papers.arxiv_2110_06168
