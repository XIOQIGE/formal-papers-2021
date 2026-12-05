module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Claire Mathieu, Hang Zhou, "Probabilistic
   Analysis of Euclidean Capacitated Vehicle Routing", arXiv:2109.06958,
   https://arxiv.org/abs/2109.06958, DOI: https://doi.org/10.4230/LIPIcs.ISAAC.2021.43. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06958.TSPMeanAsymptotics
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2109_06958.NearestNeighborDensities
import Papers.arxiv_2109_06958.TSPLowerBoundBase

/-!
# Quantitative Lower Bound `0.62866 < β` on the Euclidean TSP Constant

This module completes the proof of `betaLower_lt_tspBeta` (`betaLower < tspBeta`, i.e.,
`0.62866 < β`) by evaluating the limiting isolated 3-cluster excess integral to at least
`53 / (4608 * π) > 0.003661`, combining it with the `5 / 8 = 0.625` 1st+2nd nearest-neighbor bound
from `TSPLowerBoundBase.lean`, and applying `nn12_add_bonus_le_tspCostFin` from
`TSPLowerBoundCluster.lean`.

## Main results

- `betaLower_lt_tspBeta`: strict lower bound `betaLower < tspBeta` (`0.62866 < β`).
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal Pointwise

public section

namespace Papers.arxiv_2109_06958

section AnalyticClusterIntegral

/-- Linear isometry `Plane ≃ₗᵢ[ℝ] ℂ` sending `p` to `⟨p 0, p 1⟩`. -/
noncomputable def planeToComplex : Plane ≃ₗᵢ[ℝ] ℂ where
  toFun p := ⟨p 0, p 1⟩
  invFun z := WithLp.toLp 2 ![z.re, z.im]
  map_add' p q := Complex.ext rfl rfl
  map_smul' c p := Complex.ext (by simp) (by simp)
  left_inv p := by
    ext i; fin_cases i <;> rfl
  right_inv z := Complex.ext rfl rfl
  norm_map' p := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq, abs_mul_abs_self]
    rfl

theorem planeToComplex_measurePreserving :
    MeasurePreserving planeToComplex volume volume :=
  planeToComplex.measurePreserving

/-- Complex rotation `w ↦ u * w` for unit-modulus `u : ℂ`, as a linear isometry equivalence. -/
private noncomputable def complexRotEquiv (u : ℂ) (hu : ‖u‖ = 1) : ℂ ≃ₗᵢ[ℝ] ℂ where
  toFun w := u * w
  invFun w := u⁻¹ * w
  map_add' x y := mul_add u x y
  map_smul' c x := by simp [Complex.real_smul]; ring
  left_inv x := by
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
  right_inv x := by
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hu0, one_mul]
  norm_map' w := by change ‖u * w‖ = ‖w‖; rw [norm_mul, hu, one_mul]

/-- Limiting isolated 3-cluster excess kernel on `(y, z) ∈ ℂ × ℂ`. -/
noncomputable def clusterKernel (y z : ℂ) : ℝ≥0∞ :=
  if ‖y‖ < ‖z‖ ∧ ‖z‖ < ‖y - z‖ then
    ENNReal.ofReal ((‖z‖ - ‖y‖) / 2 * Real.exp (-Real.pi * (‖z‖ + ‖y - z‖) ^ 2)) +
      ∫⁻ t in Set.Ioi (‖z‖ + ‖y - z‖), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))
  else 0

/-- Truncated limiting 3-cluster excess kernel with cutoff `M` on `r₃`. -/
noncomputable def clusterKernelTrunc (M : ℝ) (y z : ℂ) : ℝ :=
  if ‖y‖ < ‖z‖ ∧ ‖z‖ < ‖y - z‖ ∧ ‖z‖ + ‖y - z‖ < M then
    (‖z‖ - ‖y‖) / 2 * Real.exp (-Real.pi * (‖z‖ + ‖y - z‖) ^ 2) +
      ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M, Real.exp (-Real.pi * t ^ 2)
  else 0

theorem clusterKernel_eq (y z : ℂ) :
    clusterKernel y z =
      if ‖y‖ < ‖z‖ ∧ ‖z‖ < ‖y - z‖ then
        ENNReal.ofReal ((‖z‖ - ‖y‖) / 2 * Real.exp (-Real.pi * (‖z‖ + ‖y - z‖) ^ 2)) +
          ∫⁻ t in Set.Ioi (‖z‖ + ‖y - z‖), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))
      else 0 := by rw [clusterKernel]

theorem clusterKernelTrunc_eq (M : ℝ) (y z : ℂ) :
    clusterKernelTrunc M y z =
      if ‖y‖ < ‖z‖ ∧ ‖z‖ < ‖y - z‖ ∧ ‖z‖ + ‖y - z‖ < M then
        (‖z‖ - ‖y‖) / 2 * Real.exp (-Real.pi * (‖z‖ + ‖y - z‖) ^ 2) +
          ∫ t in Set.Ioo (‖z‖ + ‖y - z‖) M, Real.exp (-Real.pi * t ^ 2)
      else 0 := by rw [clusterKernelTrunc]

private theorem lintegral_pow_four_mul_exp_Ioi {α : ℝ} (hα : 0 < α) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t ^ 4 * Real.exp (-Real.pi * α ^ 2 * t ^ 2)) =
      ENNReal.ofReal (3 / (8 * Real.pi ^ 2 * α ^ 5)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 4 * Real.exp (-Real.pi * α ^ 2 * t ^ 2))
      (Set.Ioi 0) volume := by
    have hc : 0 < Real.pi * α ^ 2 := by positivity
    have h1 := (integrable_rpow_mul_exp_neg_mul_sq hc
      (by norm_num : (-1 : ℝ) < (4 : ℕ))).integrableOn (s := Set.Ioi 0)
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [show -(Real.pi * α ^ 2) * t ^ 2 = -Real.pi * α ^ 2 * t ^ 2 by ring]
  rw [← integral_pow_four_mul_exp_Ioi hα, ofReal_integral_eq_lintegral_ofReal hint]
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun t ht ↦ ?_)
  have : 0 < t := ht
  positivity

private theorem lintegral_cube_tail_exp_Ioi {α : ℝ} (hα : 0 < α) :
    ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 3) *
        (∫⁻ t in Set.Ioi (α * s), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))) =
      ENNReal.ofReal (3 / (32 * Real.pi ^ 2 * α ^ 4)) := by
  -- Direct Tonelli using `lintegral_lintegral_swap` on `volume.restrict (Ioi 0)`.
  let f : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    if α * s < t then ENNReal.ofReal (s ^ 3) * ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)) else 0
  have hf_meas : Measurable (Function.uncurry f) := by
    have hs : MeasurableSet { p : ℝ × ℝ | α * p.1 < p.2 } :=
      measurableSet_lt (measurable_const.mul measurable_fst) measurable_snd
    refine Measurable.ite hs ?_ measurable_const
    exact (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 3)).mul
      (ENNReal.measurable_ofReal.comp
        (Real.measurable_exp.comp (measurable_const.mul (measurable_snd.pow_const 2))))
  have hLHS : ∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (s ^ 3) *
        (∫⁻ t in Set.Ioi (α * s), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ t in Set.Ioi (0 : ℝ), f s t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    rw [← lintegral_const_mul _ (by fun_prop : Measurable fun t : ℝ ↦
      ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)))]
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext t
    by_cases ht0 : 0 < t
    · by_cases hta : α * s < t
      · simp [f, Set.indicator_of_mem, ht0, hta]
      · simp [f, Set.indicator_of_mem, Set.indicator_of_notMem, ht0, hta]
    · have hta : ¬ α * s < t := by linarith [mul_pos hα hs]
      simp [f, Set.indicator_of_notMem, ht0, hta]
  rw [hLHS, lintegral_lintegral_swap hf_meas.aemeasurable]
  have hinner_t : ∀ t : ℝ, 0 < t →
      ∫⁻ s in Set.Ioi (0 : ℝ), f s t =
        ENNReal.ofReal (1 / (4 * α ^ 4)) *
          ENNReal.ofReal (t ^ 4 * Real.exp (-Real.pi * (1 : ℝ) ^ 2 * t ^ 2)) := by
    intro t ht
    have hcut : ∫⁻ s in Set.Ioi (0 : ℝ), f s t =
        (∫⁻ s in Set.Ioo (0 : ℝ) (t / α), ENNReal.ofReal (s ^ 3)) *
          ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)) := by
      rw [← lintegral_mul_const _ (by fun_prop : Measurable fun s : ℝ ↦ ENNReal.ofReal (s ^ 3)),
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      congr 1; ext s
      by_cases hs0 : 0 < s
      · have hiff : α * s < t ↔ s < t / α := (lt_div_iff₀' hα).symm
        by_cases hst : s < t / α
        · simp [f, hiff.mpr hst, Set.indicator_of_mem, hs0, hst]
        · simp [f, hiff.not.mpr hst, Set.indicator_of_mem, Set.indicator_of_notMem, hs0, hst]
      · simp [f, Set.indicator_of_notMem, hs0]
    have hcube : ∫⁻ s in Set.Ioo (0 : ℝ) (t / α), ENNReal.ofReal (s ^ 3) =
        ENNReal.ofReal ((t / α) ^ 4 / 4) := by
      have hint : IntegrableOn (fun s : ℝ ↦ s ^ 3) (Set.Ioo (0 : ℝ) (t / α)) volume :=
        (continuous_pow 3).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun s hs ↦
          pow_nonneg (le_of_lt hs.1) 3))]
      congr 1
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ t / α)]
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) (t / α),
          HasDerivAt (fun x : ℝ ↦ x ^ 4 / 4) (s ^ 3) s := fun s _ ↦ by
        convert (hasDerivAt_pow 4 s).div_const 4 using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_pow 3).intervalIntegrable _ _)]
      norm_num
    rw [hcut, hcube, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp [hα.ne']
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner_t,
    lintegral_const_mul _ (by fun_prop), lintegral_pow_four_mul_exp_Ioi zero_lt_one,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp [Real.pi_pos.ne', hα.ne']; ring

/-- Exact 1-D rational integral `∫ g in 1..2, (g(2-g)/(1+g)⁴ + g(2-g)²/(1+g)⁵) = 53 / 1728`. -/
private theorem integral_g_rational :
    ∫ g in (1 : ℝ)..2, (g * (2 - g) / (1 + g) ^ 4 + g * (2 - g) ^ 2 / (1 + g) ^ 5) = 53 / 1728 := by
  let F : ℝ → ℝ := fun g ↦
    (3 / 2 : ℝ) * ((1 + g) ^ 2)⁻¹ - 4 * ((1 + g) ^ 3)⁻¹ + (9 / 4 : ℝ) * ((1 + g) ^ 4)⁻¹
  have hderiv : ∀ g ∈ Set.uIcc (1 : ℝ) 2,
      HasDerivAt F (g * (2 - g) / (1 + g) ^ 4 + g * (2 - g) ^ 2 / (1 + g) ^ 5) g := by
    intro g hg
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hg
    have hne : 1 + g ≠ 0 := by linarith [hg.1]
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 g := (hasDerivAt_id g).const_add 1
    have hp : ∀ k : ℕ, HasDerivAt (fun x : ℝ ↦ ((1 + x) ^ k)⁻¹)
        (-(k : ℝ) * (1 + g) ^ (k - 1) / ((1 + g) ^ k) ^ 2) g := fun k ↦ by
      have hk := hlin.pow k
      convert hk.inv (pow_ne_zero k hne) using 1
      dsimp only [Pi.pow_apply]; ring
    have h1 := (hp 2).const_mul (3 / 2 : ℝ)
    have h2 := (hp 3).const_mul (4 : ℝ)
    have h3 := (hp 4).const_mul (9 / 4 : ℝ)
    convert (h1.sub h2).add h3 using 1
    field_simp [hne]
    ring
  have hcont : ContinuousOn
      (fun g : ℝ ↦ g * (2 - g) / (1 + g) ^ 4 + g * (2 - g) ^ 2 / (1 + g) ^ 5)
      (Set.uIcc 1 2) := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    refine ContinuousOn.add ?_ ?_
    · exact ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).div
        ((continuousOn_const.add continuousOn_id).pow 4) fun g hg ↦
          pow_ne_zero 4 (by linarith [hg.1]))
    · exact ((continuousOn_id.mul ((continuousOn_const.sub continuousOn_id).pow 2)).div
        ((continuousOn_const.add continuousOn_id).pow 5) fun g hg ↦
          pow_ne_zero 5 (by linarith [hg.1]))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable)]
  dsimp only [F]; norm_num

/-- Lower bound on the inner angular integral for fixed `u ∈ (0, 1)` via `0 ≤ sin θ ≤ 1`,
`c = -cos θ`, and `g = √(1 + u² + 2 u c)`. -/
private theorem inner_theta_integral_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5) ≤
      ∫ θ in (0 : ℝ)..Real.pi,
        (if 1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) then
          u / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 4 +
          2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 5
         else 0) := by
  let ψ : ℝ → ℝ := fun g ↦ u / (1 + g) ^ 4 + 2 * u * (1 - u) / (1 + g) ^ 5
  have hψ_nn : ∀ g : ℝ, 0 ≤ g → 0 ≤ ψ g := fun g hg ↦ by
    dsimp only [ψ]
    have h1 : 0 < 1 + g := by linarith
    have h2 : 0 < 1 - u := by linarith
    exact add_nonneg (div_nonneg (le_of_lt hu0) (pow_nonneg (le_of_lt h1) 4))
      (div_nonneg (by positivity) (pow_nonneg (le_of_lt h1) 5))
  let Φ : ℝ → ℝ := fun c ↦
    if -(u / 2) < c then ψ (Real.sqrt (1 + u ^ 2 + 2 * u * c)) else 0
  have hcond : ∀ θ : ℝ,
      (1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ↔ -(u / 2) < -Real.cos θ := fun θ ↦ by
    constructor
    · intro h
      have hsq : 1 < 1 + u ^ 2 - 2 * u * Real.cos θ := by
        have h1 : (1 : ℝ) ^ 2 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) ^ 2 :=
          sq_lt_sq' (by linarith [Real.sqrt_nonneg (1 + u ^ 2 - 2 * u * Real.cos θ)]) h
        have hrad : 0 ≤ 1 + u ^ 2 - 2 * u * Real.cos θ := by
          have : 0 ≤ (1 - u) ^ 2 := sq_nonneg _
          nlinarith [Real.cos_le_one θ]
        rw [Real.sq_sqrt hrad] at h1; linarith
      nlinarith
    · intro h
      have hsq : 1 < 1 + u ^ 2 - 2 * u * Real.cos θ := by nlinarith
      have h1 := Real.sqrt_lt_sqrt zero_le_one hsq
      rwa [Real.sqrt_one] at h1
  -- Step 1: On `[0, π]`, `0 ≤ sin θ ≤ 1`, so multiplying the nonnegative integrand by `sin θ`
  -- lowers it.
  have hsin_le : ∫ θ in (0 : ℝ)..Real.pi, Φ (-Real.cos θ) * Real.sin θ ≤
      ∫ θ in (0 : ℝ)..Real.pi, Φ (-Real.cos θ) := by
    have hΦ_meas : Measurable Φ := by
      refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
      have hsq : Measurable (fun c : ℝ ↦ Real.sqrt (1 + u ^ 2 + 2 * u * c)) := by fun_prop
      exact (measurable_const.div ((measurable_const.add hsq).pow_const 4)).add
        (measurable_const.div ((measurable_const.add hsq).pow_const 5))
    have hΦ_bd : ∀ c : ℝ, 0 ≤ Φ c ∧ Φ c ≤ u + 2 * u := fun c ↦ by
      dsimp only [Φ]; split_ifs
      · have hs : 0 ≤ Real.sqrt (1 + u ^ 2 + 2 * u * c) := Real.sqrt_nonneg _
        have h1 : (1 : ℝ) ≤ (1 + Real.sqrt (1 + u ^ 2 + 2 * u * c)) ^ 4 := by
          have : 1 ≤ 1 + Real.sqrt (1 + u ^ 2 + 2 * u * c) := by linarith
          exact one_le_pow₀ this
        have h2 : (1 : ℝ) ≤ (1 + Real.sqrt (1 + u ^ 2 + 2 * u * c)) ^ 5 := by
          have : 1 ≤ 1 + Real.sqrt (1 + u ^ 2 + 2 * u * c) := by linarith
          exact one_le_pow₀ this
        refine ⟨hψ_nn _ hs, ?_⟩
        dsimp only [ψ]
        have ha : u / (1 + Real.sqrt (1 + u ^ 2 + 2 * u * c)) ^ 4 ≤ u :=
          div_le_self (le_of_lt hu0) h1
        have hb : 2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 + 2 * u * c)) ^ 5 ≤ 2 * u := by
          calc 2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 + 2 * u * c)) ^ 5
              ≤ 2 * u * (1 - u) := div_le_self (by nlinarith) h2
            _ ≤ 2 * u := by nlinarith
        linarith
      · exact ⟨le_rfl, by linarith⟩
    have hint1 :
        IntervalIntegrable (fun θ : ℝ ↦ Φ (-Real.cos θ) * Real.sin θ) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt Real.pi_pos)]
      refine Integrable.of_bound
        ((hΦ_meas.comp Real.measurable_cos.neg).mul Real.measurable_sin).aestronglyMeasurable
        (u + 2 * u) (Filter.Eventually.of_forall fun θ ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hΦ_bd _).1, Real.norm_eq_abs]
      calc Φ (-Real.cos θ) * |Real.sin θ|
          ≤ (u + 2 * u) * 1 :=
            mul_le_mul (hΦ_bd _).2 (Real.abs_sin_le_one θ) (abs_nonneg _) (by linarith)
        _ = u + 2 * u := mul_one _
    have hint2 : IntervalIntegrable (fun θ : ℝ ↦ Φ (-Real.cos θ)) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt Real.pi_pos)]
      refine Integrable.of_bound
        (hΦ_meas.comp Real.measurable_cos.neg).aestronglyMeasurable (u + 2 * u)
        (Filter.Eventually.of_forall fun θ ↦ by
          rw [Real.norm_of_nonneg (hΦ_bd _).1]; exact (hΦ_bd _).2)
    refine intervalIntegral.integral_mono_on (le_of_lt Real.pi_pos) hint1 hint2 fun θ hθ ↦ ?_
    have hsn := Real.sin_le_one θ
    have hnn := (hΦ_bd (-Real.cos θ)).1
    nlinarith
  -- Step 2: Substitute `c = -cos θ` on `[0, π]` (split at `θ₀ = arccos (u / 2)` so integrand is
  -- continuous!).
  set θ₀ : ℝ := Real.arccos (u / 2)
  have hu2_mem : u / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hθ₀_ge : 0 ≤ θ₀ := Real.arccos_nonneg _
  have hθ₀_le : θ₀ ≤ Real.pi := Real.arccos_le_pi _
  have hcos_θ₀ : Real.cos θ₀ = u / 2 := Real.cos_arccos hu2_mem.1 hu2_mem.2
  have hstep_sub : ∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5) =
      ∫ θ in θ₀..Real.pi, ψ (Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) * Real.sin θ := by
    -- First substitute `c = -cos θ` on `[θ₀, π]`: `c(θ₀) = -u/2`, `c(π) = 1`.
    have hcont_c : ContinuousOn (fun c : ℝ ↦ ψ (Real.sqrt (1 + u ^ 2 + 2 * u * c)))
        (Set.Icc (-(u / 2)) 1) := by
      have hsq : ContinuousOn (fun c : ℝ ↦ Real.sqrt (1 + u ^ 2 + 2 * u * c))
          (Set.Icc (-(u / 2)) 1) := by fun_prop
      refine ContinuousOn.add ?_ ?_
      · exact continuousOn_const.div ((continuousOn_const.add hsq).pow 4) fun c _ ↦
          pow_ne_zero 4 (by linarith [Real.sqrt_nonneg (1 + u ^ 2 + 2 * u * c)])
      · exact continuousOn_const.div ((continuousOn_const.add hsq).pow 5) fun c _ ↦
          pow_ne_zero 5 (by linarith [Real.sqrt_nonneg (1 + u ^ 2 + 2 * u * c)])
    have hsub1 : ∫ θ in θ₀..Real.pi,
          ψ (Real.sqrt (1 + u ^ 2 + 2 * u * (-Real.cos θ))) * Real.sin θ =
        ∫ c in (-(u / 2))..1, ψ (Real.sqrt (1 + u ^ 2 + 2 * u * c)) := by
      have h1 := intervalIntegral.integral_comp_mul_deriv'
        (f := fun θ : ℝ ↦ -Real.cos θ) (f' := Real.sin)
        (g := fun c : ℝ ↦ ψ (Real.sqrt (1 + u ^ 2 + 2 * u * c)))
        (a := θ₀) (b := Real.pi)
        (fun θ _ ↦ by convert (Real.hasDerivAt_cos θ).neg using 1; ring)
        (Real.continuous_sin.continuousOn)
        (by
          refine hcont_c.mono fun c hc ↦ ?_
          obtain ⟨θ, hθ, rfl⟩ := hc
          rw [Set.uIcc_of_le hθ₀_le] at hθ
          have hcos_le : Real.cos θ ≤ Real.cos θ₀ :=
            Real.strictAntiOn_cos.antitoneOn ⟨hθ₀_ge, hθ₀_le⟩ ⟨by linarith [hθ.1], hθ.2⟩ hθ.1
          rw [hcos_θ₀] at hcos_le
          exact ⟨by linarith, by linarith [Real.neg_one_le_cos θ]⟩)
      rw [hcos_θ₀, Real.cos_pi, neg_neg] at h1
      exact h1
    -- Next substitute `c(g) = (g² - 1 - u²) / (2 u)` for `g ∈ [1, 1 + u]`:
    have hsub2 : ∫ g in (1 : ℝ)..(1 + u),
          ψ (Real.sqrt (1 + u ^ 2 + 2 * u * ((g ^ 2 - 1 - u ^ 2) / (2 * u)))) * (g / u) =
        ∫ c in (-(u / 2))..1, ψ (Real.sqrt (1 + u ^ 2 + 2 * u * c)) := by
      have h1 := intervalIntegral.integral_comp_mul_deriv'
        (f := fun g : ℝ ↦ (g ^ 2 - 1 - u ^ 2) / (2 * u))
        (f' := fun g : ℝ ↦ g / u)
        (g := fun c : ℝ ↦ ψ (Real.sqrt (1 + u ^ 2 + 2 * u * c)))
        (a := 1) (b := 1 + u)
        (fun g _ ↦ by
          convert (((hasDerivAt_pow 2 g).sub_const 1).sub_const (u ^ 2)).div_const (2 * u) using 1
          field_simp [hu0.ne']; ring)
        ((continuous_id.div_const u).continuousOn)
        (by
          refine hcont_c.mono fun c hc ↦ ?_
          obtain ⟨g, hg, rfl⟩ := hc
          rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + u)] at hg
          constructor
          · calc -(u / 2)
                = (1 ^ 2 - 1 - u ^ 2) / (2 * u) := by field_simp [hu0.ne']; ring
              _ ≤ (g ^ 2 - 1 - u ^ 2) / (2 * u) :=
                  div_le_div_of_nonneg_right (by nlinarith [hg.1]) (by positivity)
          · calc (g ^ 2 - 1 - u ^ 2) / (2 * u)
                ≤ ((1 + u) ^ 2 - 1 - u ^ 2) / (2 * u) :=
                  div_le_div_of_nonneg_right (by nlinarith [hg.1, hg.2]) (by positivity)
              _ = 1 := by field_simp [hu0.ne']; ring)
      rw [show (1 ^ 2 - 1 - u ^ 2) / (2 * u) = -(u / 2) by field_simp [hu0.ne']; ring,
        show ((1 + u) ^ 2 - 1 - u ^ 2) / (2 * u) = 1 by field_simp [hu0.ne']; ring] at h1
      exact h1
    have hsimp_g : ∀ g ∈ Set.uIcc (1 : ℝ) (1 + u),
        ψ (Real.sqrt (1 + u ^ 2 + 2 * u * ((g ^ 2 - 1 - u ^ 2) / (2 * u)))) * (g / u) =
          g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5 := by
      intro g hg
      rw [Set.uIcc_of_le (by linarith : (1 : ℝ) ≤ 1 + u)] at hg
      have hrad : 1 + u ^ 2 + 2 * u * ((g ^ 2 - 1 - u ^ 2) / (2 * u)) = g ^ 2 := by
        field_simp [hu0.ne']; ring
      rw [hrad, Real.sqrt_sq (by linarith [hg.1])]
      dsimp only [ψ]; field_simp [hu0.ne']
    have hsimp_θ : ∀ θ : ℝ, 1 + u ^ 2 + 2 * u * (-Real.cos θ) = 1 + u ^ 2 - 2 * u * Real.cos θ :=
      fun θ ↦ by ring
    rw [← intervalIntegral.integral_congr hsimp_g, hsub2, ← hsub1]
    simp_rw [hsimp_θ]
  -- Step 3: Relate `∫ θ in θ₀..π` to `∫ θ in 0..π, Φ (-cos θ) * sin θ`.
  have hsplit_0pi : ∫ θ in θ₀..Real.pi, ψ (Real.sqrt (1 +
    u ^ 2 - 2 * u * Real.cos θ)) * Real.sin θ =
      ∫ θ in (0 : ℝ)..Real.pi, Φ (-Real.cos θ) * Real.sin θ := by
    have h0_eq : ∫ θ in (0 : ℝ)..θ₀, Φ (-Real.cos θ) * Real.sin θ = 0 := by
      refine (intervalIntegral.integral_congr_ae (g := fun _ ↦ (0 : ℝ)) ?_).trans
        intervalIntegral.integral_zero
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le hθ₀_ge] at hθ
      have hcos_ge : Real.cos θ₀ ≤ Real.cos θ :=
        Real.strictAntiOn_cos.antitoneOn ⟨le_of_lt hθ.1, le_trans hθ.2 hθ₀_le⟩ ⟨hθ₀_ge, hθ₀_le⟩ hθ.2
      rw [hcos_θ₀] at hcos_ge
      have hnot : ¬ -(u / 2) < -Real.cos θ := by linarith
      simp [Φ, hnot]
    have h1_eq : ∫ θ in θ₀..Real.pi, Φ (-Real.cos θ) * Real.sin θ =
        ∫ θ in θ₀..Real.pi, ψ (Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) * Real.sin θ := by
      refine intervalIntegral.integral_congr_ae ?_
      refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
      rw [Set.uIoc_of_le hθ₀_le] at hθ
      have hcos_lt : Real.cos θ < Real.cos θ₀ :=
        Real.strictAntiOn_cos ⟨hθ₀_ge, hθ₀_le⟩ ⟨le_trans hθ₀_ge (le_of_lt hθ.1), hθ.2⟩ hθ.1
      rw [hcos_θ₀] at hcos_lt
      have hlt : -(u / 2) < -Real.cos θ := by linarith
      simp only [Φ, hlt, ↓reduceIte]
      have heq : 1 + u ^ 2 + 2 * u * -Real.cos θ = 1 + u ^ 2 - 2 * u * Real.cos θ := by ring
      rw [heq]
    have hint_all :
        IntervalIntegrable (fun θ : ℝ ↦ Φ (-Real.cos θ) * Real.sin θ) volume 0 Real.pi := by
      have hΦ_meas : Measurable Φ := by
        refine Measurable.ite (measurableSet_lt measurable_const measurable_id) ?_ measurable_const
        have hsq : Measurable (fun c : ℝ ↦ Real.sqrt (1 + u ^ 2 + 2 * u * c)) := by fun_prop
        exact (measurable_const.div ((measurable_const.add hsq).pow_const 4)).add
          (measurable_const.div ((measurable_const.add hsq).pow_const 5))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (le_of_lt Real.pi_pos)]
      refine Integrable.of_bound
        ((hΦ_meas.comp Real.measurable_cos.neg).mul Real.measurable_sin).aestronglyMeasurable
        (u + 2 * u) (Filter.Eventually.of_forall fun θ ↦ ?_)
      have hnn : 0 ≤ Φ (-Real.cos θ) := by
        dsimp only [Φ]; split_ifs
        · exact hψ_nn _ (Real.sqrt_nonneg _)
        · exact le_rfl
      have hle : Φ (-Real.cos θ) ≤ u + 2 * u := by
        dsimp only [Φ]; split_ifs
        · have hs : 0 ≤ Real.sqrt (1 + u ^ 2 + 2 * u * (-Real.cos θ)) := Real.sqrt_nonneg _
          have h1 : (1 : ℝ) ≤ (1 + Real.sqrt (1 + u ^ 2 + 2 * u * (-Real.cos θ))) ^ 4 :=
            one_le_pow₀ (by linarith)
          have h2 : (1 : ℝ) ≤ (1 + Real.sqrt (1 + u ^ 2 + 2 * u * (-Real.cos θ))) ^ 5 :=
            one_le_pow₀ (by linarith)
          dsimp only [ψ]
          have hb : 2 * u * (1 - u) ≤ 2 * u := by nlinarith
          linarith [div_le_self (le_of_lt hu0) h1, div_le_self (by nlinarith : 0 ≤
            2 * u * (1 - u)) h2]
        · linarith
      rw [norm_mul, Real.norm_of_nonneg hnn, Real.norm_eq_abs]
      calc Φ (-Real.cos θ) * |Real.sin θ|
          ≤ (u + 2 * u) * 1 := mul_le_mul hle (Real.abs_sin_le_one θ) (abs_nonneg _) (by linarith)
        _ = u + 2 * u := mul_one _
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hint_all.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hθ₀_ge hθ₀_le)))
      (hint_all.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hθ₀_ge hθ₀_le)))
    rw [← h1_eq, ← hadd, h0_eq, zero_add]
  have hEq_rhs : (fun θ : ℝ ↦ Φ (-Real.cos θ)) = fun θ : ℝ ↦
      if 1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) then
        u / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 4 +
        2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 5
      else 0 := by
    ext θ
    dsimp only [Φ, ψ]
    by_cases h : -(u / 2) < -Real.cos θ
    · have h' := (hcond θ).mpr h
      simp only [h, h', ↓reduceIte]
      have heq : 1 + u ^ 2 + 2 * u * -Real.cos θ = 1 + u ^ 2 - 2 * u * Real.cos θ := by ring
      rw [heq]
    · have h' := (hcond θ).not.mpr h
      simp only [h, h', ↓reduceIte]
  rw [hstep_sub, hsplit_0pi, ← hEq_rhs]
  exact hsin_le

/-- Double integral in `(u, g)` is integrable on `(0, 1)` and equals `53 / 1728`. -/
private theorem double_integral_ug_eq :
    IntegrableOn (fun u : ℝ ↦
      ∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5))
      (Set.Ioo (0 : ℝ) 1) volume ∧
    ∫ u in Set.Ioo (0 : ℝ) 1,
      (∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5)) = 53 / 1728 := by
  let K : ℝ × ℝ → ℝ := fun p ↦
    if p.2 < 1 + p.1 then p.2 / (1 + p.2) ^ 4 + 2 * (1 - p.1) * p.2 / (1 + p.2) ^ 5 else 0
  have hK_meas : Measurable K := by
    refine Measurable.ite (measurableSet_lt measurable_snd (measurable_const.add measurable_fst)) ?_
      measurable_const
    exact (measurable_snd.div ((measurable_const.add measurable_snd).pow_const 4)).add
      (((measurable_const.mul (measurable_const.sub measurable_fst)).mul measurable_snd).div
        ((measurable_const.add measurable_snd).pow_const 5))
  have hK_int : Integrable K
      ((volume.restrict (Set.Ioo (0 : ℝ) 1)).prod (volume.restrict (Set.Ioo (1 : ℝ) 2))) := by
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (1 : ℝ) 2)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
    refine Integrable.of_bound hK_meas.aestronglyMeasurable 6 ?_
    rw [Measure.prod_restrict]
    refine (ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)).mpr
      (Filter.Eventually.of_forall fun p hp ↦ ?_)
    have hu0 : 0 < p.1 := hp.1.1; have hu1 : p.1 < 1 := hp.1.2
    have hg1 : 1 < p.2 := hp.2.1; have hg2 : p.2 < 2 := hp.2.2
    dsimp only [K]; split_ifs
    · have h1 : (1 : ℝ) ≤ (1 + p.2) ^ 4 := one_le_pow₀ (by linarith)
      have h2 : (1 : ℝ) ≤ (1 + p.2) ^ 5 := one_le_pow₀ (by linarith)
      have hnn : 0 ≤ p.2 / (1 + p.2) ^ 4 + 2 * (1 - p.1) * p.2 / (1 + p.2) ^ 5 := by
        have h1p : 0 < 1 - p.1 := by linarith
        have hp2 : 0 < p.2 := by linarith
        positivity
      rw [Real.norm_of_nonneg hnn]
      have ha : p.2 / (1 + p.2) ^ 4 ≤ 2 := (div_le_self (by linarith) h1).trans (by linarith)
      have hb : 2 * (1 - p.1) * p.2 / (1 + p.2) ^ 5 ≤ 4 :=
        (div_le_self (by nlinarith) h2).trans (by nlinarith)
      linarith
    · norm_num
  have hlhs_pt : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5)) =
        ∫ g in Set.Ioo (1 : ℝ) 2, K (u, g) := fun u hu ↦ by
    rw [intervalIntegral.integral_of_le (by linarith [hu.1]),
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
    have hEq : (Set.Ioo (1 : ℝ) (1 + u)).indicator
        (fun g : ℝ ↦ g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5) =
        (Set.Ioo (1 : ℝ) 2).indicator (fun g ↦ K (u, g)) := by
      ext g
      by_cases hg1 : 1 < g
      · by_cases hgu : g < 1 + u
        · have hg2 : g < 2 := by linarith [hu.2]
          simp [K, Set.indicator_of_mem, hg1, hgu, hg2]
        · by_cases hg2 : g < 2
          · simp [K, Set.indicator_of_mem, Set.indicator_of_notMem, hg1, hgu, hg2]
          · simp [K, Set.indicator_of_notMem, hg1, hgu, hg2]
      · simp [K, Set.indicator_of_notMem, hg1]
    rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo, hEq]
  refine ⟨?_, ?_⟩
  · exact IntegrableOn.congr_fun hK_int.integral_prod_left
      (fun u hu ↦ (hlhs_pt u hu).symm) measurableSet_Ioo
  have hlhs : ∫ u in Set.Ioo (0 : ℝ) 1,
        (∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5)) =
      ∫ u in Set.Ioo (0 : ℝ) 1, ∫ g in Set.Ioo (1 : ℝ) 2, K (u, g) :=
    setIntegral_congr_fun measurableSet_Ioo hlhs_pt
  rw [hlhs, MeasureTheory.integral_integral_swap hK_int]
  have hrhs : ∀ g ∈ Set.Ioo (1 : ℝ) 2,
      ∫ u in Set.Ioo (0 : ℝ) 1, K (u, g) =
        g * (2 - g) / (1 + g) ^ 4 + g * (2 - g) ^ 2 / (1 + g) ^ 5 := by
    intro g hg
    have hEq : (Set.Ioo (0 : ℝ) 1).indicator (fun u ↦ K (u, g)) =
        (Set.Ioo (g - 1) 1).indicator
          (fun u : ℝ ↦ g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5) := by
      ext u
      by_cases hu1 : u < 1
      · by_cases hug : g - 1 < u
        · have hu0 : 0 < u := by linarith [hg.1]
          have hlt : g < 1 + u := by linarith
          simp [K, Set.indicator_of_mem, hu0, hu1, hug, hlt]
        · have hnot : ¬ g < 1 + u := by linarith
          by_cases hu0 : 0 < u
          · simp [K, Set.indicator_of_mem, Set.indicator_of_notMem, hu0, hu1, hug, hnot]
          · simp [K, Set.indicator_of_notMem, hu0, hu1, hug]
      · simp [K, Set.indicator_of_notMem, hu1]
    rw [← integral_indicator measurableSet_Ioo, hEq, integral_indicator measurableSet_Ioo,
      ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [hg.2])]
    have hderiv : ∀ u ∈ Set.uIcc (g - 1) 1,
        HasDerivAt (fun x : ℝ ↦ x * (g / (1 + g) ^ 4) - (1 - x) ^ 2 * (g / (1 + g) ^ 5))
          (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x * (g / (1 + g) ^ 4)) (g / (1 + g) ^ 4) u := by
        simpa using (hasDerivAt_id u).mul_const (g / (1 + g) ^ 4)
      have h2 : HasDerivAt (fun x : ℝ ↦ (1 - x) ^ 2 * (g / (1 + g) ^ 5))
          (-2 * (1 - u) * (g / (1 + g) ^ 5)) u := by
        have ha : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
        convert (ha.pow 2).mul_const (g / (1 + g) ^ 5) using 1; ring
      convert h1.sub h2 using 1; ring
    have hcont : Continuous (fun u : ℝ ↦ g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hrhs, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
  exact integral_g_rational

/-- Core analytic lower bound: `53 / (4608 * π) ≤ ∫⁻ z, ∫⁻ y, clusterKernel y z`. -/
theorem lintegral_clusterKernel_ge :
    ENNReal.ofReal (53 / (4608 * Real.pi)) ≤ ∫⁻ z : ℂ, ∫⁻ y : ℂ, clusterKernel y z := by
  -- Step 1: For fixed `z ≠ 0`, change `y = z * w` (`rot(z/‖z‖)` then scale by `‖z‖`).
  have hinner_z : ∀ z : ℂ, z ≠ 0 →
      ∫⁻ y : ℂ, clusterKernel y z =
        ∫⁻ w : ℂ,
          (if ‖w‖ < 1 ∧ 1 < ‖w - 1‖ then
            ENNReal.ofReal (‖z‖ ^ 2) *
              (ENNReal.ofReal (‖z‖ * (1 - ‖w‖) / 2 *
                  Real.exp (-Real.pi * (1 + ‖w - 1‖) ^ 2 * ‖z‖ ^ 2)) +
                ∫⁻ t in Set.Ioi ((1 + ‖w - 1‖) * ‖z‖),
                  ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)))
           else 0) := by
    intro z hz
    set s : ℝ := ‖z‖
    have hs_pos : 0 < s := norm_pos_iff.mpr hz
    set u : ℂ := z / (s : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp only [u]; rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hs_pos),
        div_self hs_pos.ne']
    have hus : u * (s : ℂ) = z := by
      dsimp only [u]; exact div_mul_cancel₀ z (Complex.ofReal_ne_zero.mpr hs_pos.ne')
    -- Rotate `y = u * v`.
    have hrot : ∫⁻ y : ℂ, clusterKernel y z = ∫⁻ v : ℂ, clusterKernel (u * v) z :=
      ((complexRotEquiv u hu_norm).measurePreserving.lintegral_comp_emb
        (complexRotEquiv u hu_norm).toHomeomorph.measurableEmbedding
        (fun y ↦ clusterKernel y z)).symm
    -- Scale `v = s • w`.
    have hscale_map : Measure.map (fun w : ℂ ↦ s • w) volume =
        ENNReal.ofReal ((s ^ 2)⁻¹) • volume := by
      ext A hA
      rw [Measure.map_apply (by fun_prop) hA, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hpre : (fun w : ℂ ↦ s • w) ⁻¹' A = s⁻¹ • A := by
        ext w; simp only [Set.mem_preimage, Set.mem_smul_set]
        exact ⟨fun hw ↦ ⟨s • w, hw, by rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]⟩,
          fun ⟨v, hv, hw⟩ ↦ by rw [← hw, smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]; exact hv⟩
      rw [hpre, Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr (le_of_lt hs_pos))]
      have hfr : Module.finrank ℝ ℂ = 2 := Complex.finrank_real_complex
      rw [hfr, inv_pow]
    have hscale : ∀ f : ℂ → ℝ≥0∞, Measurable f →
        ∫⁻ v : ℂ, f v = ENNReal.ofReal (s ^ 2) * ∫⁻ w : ℂ, f (s • w) := fun f hf ↦ by
      have h1 := lintegral_map hf (by fun_prop : Measurable fun w : ℂ ↦ s • w) (μ := volume)
      rw [hscale_map, lintegral_smul_measure, smul_eq_mul] at h1
      have hne : ENNReal.ofReal (s ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
      calc ∫⁻ v : ℂ, f v
          = ENNReal.ofReal (s ^ 2) * (ENNReal.ofReal ((s ^ 2)⁻¹) * ∫⁻ v : ℂ, f v) := by
            rw [← mul_assoc, ENNReal.ofReal_inv_of_pos (by positivity),
              ENNReal.mul_inv_cancel hne ENNReal.ofReal_ne_top, one_mul]
        _ = ENNReal.ofReal (s ^ 2) * ∫⁻ w : ℂ, f (s • w) := by rw [h1]
    have hck_meas : Measurable (fun v : ℂ ↦ clusterKernel (u * v) z) := by
      unfold clusterKernel
      have hs1 : MeasurableSet { v : ℂ | ‖u * v‖ < ‖z‖ ∧ ‖z‖ < ‖u * v - z‖ } :=
        (measurableSet_lt ((continuous_const.mul continuous_id).norm).measurable
            measurable_const).inter
          (measurableSet_lt measurable_const
            (((continuous_const.mul continuous_id).sub continuous_const).norm).measurable)
      refine Measurable.ite hs1 ?_ measurable_const
      refine (by fun_prop : Measurable fun v : ℂ ↦
        ENNReal.ofReal ((‖z‖ - ‖u * v‖) / 2 * Real.exp (-Real.pi * (‖z‖ + ‖u * v - z‖) ^ 2))).add ?_
      have htail_meas : Measurable (fun a : ℝ ↦
          ∫⁻ t in Set.Ioi a, ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))) := by
        have hanti : Antitone (fun a : ℝ ↦
            ∫⁻ t in Set.Ioi a, ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))) := fun a b hab ↦
          lintegral_mono_set (Set.Ioi_subset_Ioi hab)
        exact hanti.measurable
      exact htail_meas.comp
        (measurable_const.add
          (((continuous_const.mul continuous_id).sub continuous_const).norm).measurable)
    have hsm_meas : Measurable (fun w : ℂ ↦ s • w) := measurable_const_smul s
    have hcomp_meas : Measurable (fun w : ℂ ↦ clusterKernel (u * (s • w)) z) :=
      hck_meas.comp hsm_meas
    rw [hrot, hscale _ hck_meas, ← lintegral_const_mul _ hcomp_meas]
    refine lintegral_congr fun w ↦ ?_
    have hnorm1 : ‖u * (s • w)‖ = s * ‖w‖ := by
      rw [norm_mul, hu_norm, one_mul, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
    have hnorm2 : ‖u * (s • w) - z‖ = s * ‖w - 1‖ := by
      have hsub : u * (s • w) - z = u * (s • (w - 1)) := by
        rw [Complex.real_smul, Complex.real_smul, ← hus]; ring
      rw [hsub, norm_mul, hu_norm, one_mul, norm_smul, Real.norm_of_nonneg (le_of_lt hs_pos)]
    unfold clusterKernel
    rw [hnorm1, hnorm2]
    have hiff : (s * ‖w‖ < s ∧ s < s * ‖w - 1‖) ↔ (‖w‖ < 1 ∧ 1 < ‖w - 1‖) := by
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨by nlinarith, by nlinarith⟩
    by_cases hw : ‖w‖ < 1 ∧ 1 < ‖w - 1‖
    · have hw' : s * ‖w‖ < ‖z‖ ∧ ‖z‖ < s * ‖w - 1‖ := hiff.mpr hw
      rw [ite_eq_left_iff.mpr fun h ↦ (h hw).elim, ite_eq_left_iff.mpr fun h ↦ (h hw').elim]
      congr 1
      have h1 : (‖z‖ - s * ‖w‖) / 2 * Real.exp (-Real.pi * (‖z‖ + s * ‖w - 1‖) ^ 2) =
          s * (1 - ‖w‖) / 2 * Real.exp (-Real.pi * (1 + ‖w - 1‖) ^ 2 * s ^ 2) := by
        dsimp only [s]
        congr 1
        · ring
        · congr 1; ring
      have h2 : ‖z‖ + s * ‖w - 1‖ = (1 + ‖w - 1‖) * s := by dsimp only [s]; ring
      rw [h1, h2]
    · have hw' : ¬(s * ‖w‖ < ‖z‖ ∧ ‖z‖ < s * ‖w - 1‖) := hiff.not.mpr hw
      rw [ite_eq_right_iff.mpr fun h ↦ (hw h).elim, ite_eq_right_iff.mpr fun h ↦ (hw' h).elim,
        mul_zero]
  -- Step 2: Swap `z` and `w` via Tonelli, and integrate `z` via
  -- `Complex.lintegral_comp_polarCoord_symm`.
  let G : ℂ → ℂ → ℝ≥0∞ := fun z w ↦
    if ‖w‖ < 1 ∧ 1 < ‖w - 1‖ then
      ENNReal.ofReal (‖z‖ ^ 2) *
        (ENNReal.ofReal (‖z‖ * (1 - ‖w‖) / 2 *
            Real.exp (-Real.pi * (1 + ‖w - 1‖) ^ 2 * ‖z‖ ^ 2)) +
          ∫⁻ t in Set.Ioi ((1 + ‖w - 1‖) * ‖z‖),
            ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)))
    else 0
  have htail_meas : Measurable (fun a : ℝ ↦
      ∫⁻ t in Set.Ioi a, ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))) :=
    Antitone.measurable
      (f := fun a : ℝ ↦ ∫⁻ t in Set.Ioi a, ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)))
      (fun _ _ hab ↦ lintegral_mono_set (Set.Ioi_subset_Ioi hab))
  have hG_meas : Measurable (Function.uncurry G) := by
    have hs : MeasurableSet { p : ℂ × ℂ | ‖p.2‖ < 1 ∧ 1 < ‖p.2 - 1‖ } :=
      (measurableSet_lt measurable_snd.norm measurable_const).inter
        (measurableSet_lt measurable_const (measurable_snd.sub measurable_const).norm)
    refine Measurable.ite hs ?_ measurable_const
    have h1 : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (‖p.1‖ ^ 2)) := by fun_prop
    have h2 : Measurable (fun p : ℂ × ℂ ↦ ENNReal.ofReal (‖p.1‖ * (1 - ‖p.2‖) / 2 *
        Real.exp (-Real.pi * (1 + ‖p.2 - 1‖) ^ 2 * ‖p.1‖ ^ 2))) := by fun_prop
    have h3 : Measurable (fun p : ℂ × ℂ ↦ (1 + ‖p.2 - 1‖) * ‖p.1‖) := by fun_prop
    exact h1.mul (h2.add (htail_meas.comp h3))
  have hstep1 : ∫⁻ z : ℂ, ∫⁻ y : ℂ, clusterKernel y z = ∫⁻ w : ℂ, ∫⁻ z : ℂ, G z w := by
    have hae : ∀ᵐ z : ℂ ∂volume, ∫⁻ y : ℂ, clusterKernel y z = ∫⁻ w : ℂ, G z w := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℂ))] with z hz
      exact hinner_z z hz
    rw [lintegral_congr_ae hae, lintegral_lintegral_swap hG_meas.aemeasurable]
  -- Step 3: Evaluate `∫⁻ z : ℂ, G z w` for each `w` with `‖w‖ < 1 ∧ 1 < ‖w - 1‖`.
  have hinner_w : ∀ w : ℂ,
      ∫⁻ z : ℂ, G z w =
        if ‖w‖ < 1 ∧ 1 < ‖w - 1‖ then
          ENNReal.ofReal ((3 / (16 * Real.pi)) *
            (1 / (1 + ‖w - 1‖) ^ 4 + 2 * (1 - ‖w‖) / (1 + ‖w - 1‖) ^ 5))
        else 0 := by
    intro w
    by_cases hw : ‖w‖ < 1 ∧ 1 < ‖w - 1‖
    · simp only [hw, and_self, ↓reduceIte]
      set α : ℝ := 1 + ‖w - 1‖
      have hα : 0 < α := by linarith [norm_nonneg (w - 1)]
      have hw1 : 0 < 1 - ‖w‖ := by linarith [hw.1]
      rw [← Complex.lintegral_comp_polarCoord_symm (fun z ↦ G z w)]
      have hpt : ∀ p ∈ Complex.polarCoord.target,
          ENNReal.ofReal p.1 • G (Complex.polarCoord.symm p) w =
            ENNReal.ofReal ((1 - ‖w‖) / 2) *
              ENNReal.ofReal (p.1 ^ 4 * Real.exp (-Real.pi * α ^ 2 * p.1 ^ 2)) +
            ENNReal.ofReal (p.1 ^ 3) *
              ∫⁻ t in Set.Ioi (α * p.1), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2)) := by
        intro p hp
        have hr0 : 0 < p.1 := hp.1
        have hnp : ‖Complex.polarCoord.symm p‖ = p.1 := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
        dsimp only [G]
        simp only [hw, and_self, ↓reduceIte, hnp, smul_eq_mul]
        rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (le_of_lt hr0), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        · congr 1; dsimp only [α]; ring
        · congr 1; congr 1; ring
      have hrad_meas : Measurable (fun r : ℝ ↦
          ENNReal.ofReal ((1 - ‖w‖) / 2) *
            ENNReal.ofReal (r ^ 4 * Real.exp (-Real.pi * α ^ 2 * r ^ 2)) +
          ENNReal.ofReal (r ^ 3) *
            ∫⁻ t in Set.Ioi (α * r), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))) := by
        have h1 : Measurable (fun r : ℝ ↦ ENNReal.ofReal ((1 - ‖w‖) / 2) *
            ENNReal.ofReal (r ^ 4 * Real.exp (-Real.pi * α ^ 2 * r ^ 2))) := by fun_prop
        have h2 : Measurable (fun r : ℝ ↦ ENNReal.ofReal (r ^ 3)) := by fun_prop
        exact h1.add (h2.mul (htail_meas.comp (measurable_const.mul measurable_id)))
      have hrad_fst : Measurable (fun p : ℝ × ℝ ↦
          ENNReal.ofReal ((1 - ‖w‖) / 2) *
            ENNReal.ofReal (p.1 ^ 4 * Real.exp (-Real.pi * α ^ 2 * p.1 ^ 2)) +
          ENNReal.ofReal (p.1 ^ 3) *
            ∫⁻ t in Set.Ioi (α * p.1), ENNReal.ofReal (Real.exp (-Real.pi * t ^ 2))) :=
        hrad_meas.comp measurable_fst
      refine (setLIntegral_congr_fun Complex.polarCoord.open_target.measurableSet hpt).trans ?_
      rw [Complex.polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod _ hrad_fst.aemeasurable]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      have hlen : Real.pi - -Real.pi = 2 * Real.pi := by ring
      rw [hlen, lintegral_mul_const _ hrad_meas,
        lintegral_add_left (by fun_prop),
        lintegral_const_mul _ (by fun_prop),
        lintegral_pow_four_mul_exp_Ioi hα, lintegral_cube_tail_exp_Ioi hα,
        ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; dsimp only [α]; field_simp [Real.pi_pos.ne', hα.ne']; ring
    · simp only [G, hw, ↓reduceIte, lintegral_zero]
  -- Step 4: Integrate over `w : ℂ` via `Complex.lintegral_comp_polarCoord_symm` and apply
  -- `inner_theta_integral_ge`!
  rw [hstep1]
  simp_rw [hinner_w]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hsub_pos : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact Set.prod_mono (fun u hu ↦ hu.1) (fun θ hθ ↦ ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩)
  have hsub_neg : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) 0 ⊆ Complex.polarCoord.target := by
    rw [Complex.polarCoord_target]
    exact Set.prod_mono (fun u hu ↦ hu.1) (fun θ hθ ↦ ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩)
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi)
      (Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) 0) := by
    rw [Set.disjoint_left]
    rintro ⟨u, θ⟩ h1 h2; linarith [h1.2.1, h2.2.2]
  have hsplit_union :
      (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal p.1 •
          (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 5))
           else 0)) +
      (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) 0,
        ENNReal.ofReal p.1 •
          (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 5))
           else 0)) ≤
      ∫⁻ p in Complex.polarCoord.target,
        ENNReal.ofReal p.1 •
          (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 5))
           else 0) := by
    rw [← lintegral_union (measurableSet_Ioo.prod measurableSet_Ioo) hdisj]
    exact lintegral_mono_set (Set.union_subset hsub_pos hsub_neg)
  -- Check that `‖polarCoord.symm (u, θ) - 1‖ = √(1 + u² - 2 u cos θ)` (even in `θ`!).
  have hnorm_sub : ∀ u θ : ℝ, 0 < u →
      ‖Complex.polarCoord.symm (u, θ) - 1‖ = Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) := by
    intro u θ _
    rw [Complex.polarCoord_symm_apply, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add]
    have hcs := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hsymm_neg :
      (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (-Real.pi) 0,
        ENNReal.ofReal p.1 •
          (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 5))
           else 0)) =
      (∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal p.1 •
          (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 5))
           else 0)) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 •
          (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 5))
           else 0)) := by
      have hp_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        simp only [Complex.polarCoord_symm_apply]; fun_prop
      have hs : MeasurableSet { p : ℝ × ℝ | ‖Complex.polarCoord.symm p‖ < 1 ∧
          1 < ‖Complex.polarCoord.symm p - 1‖ } :=
        (measurableSet_lt (hp_meas.norm) measurable_const).inter
          (measurableSet_lt measurable_const ((hp_meas.sub measurable_const).norm))
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (Measurable.ite hs
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((measurable_const.div
              ((measurable_const.add (hp_meas.sub measurable_const).norm).pow_const 4)).add
            ((measurable_const.mul (measurable_const.sub hp_meas.norm)).div
              ((measurable_const.add (hp_meas.sub measurable_const).norm).pow_const 5)))))
        measurable_const)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      lintegral_prod _ hmeas.aemeasurable, lintegral_prod _ hmeas.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hneg : Measure.map Neg.neg (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) =
        volume.restrict (Set.Ioo (-Real.pi) 0) := by
      ext s hs
      rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
        Measure.restrict_apply hs]
      have h1 : volume (s ∩ Set.Ioo (-Real.pi) 0) =
          (Measure.map Neg.neg volume) (s ∩ Set.Ioo (-Real.pi) 0) := by
        rw [Measure.map_neg_eq_self]
      rw [h1, Measure.map_apply measurable_neg (hs.inter measurableSet_Ioo)]
      congr 1; ext θ
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_Ioo]
      constructor <;> rintro ⟨h1', h2', h3'⟩ <;> exact ⟨h1', by linarith, by linarith⟩
    have hmeas_u : Measurable (fun θ : ℝ ↦
        ENNReal.ofReal (u, θ).1 •
          (if ‖Complex.polarCoord.symm (u, θ)‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm (u, θ) - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm (u, θ) - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm (u, θ)‖) /
                  (1 + ‖Complex.polarCoord.symm (u, θ) - 1‖) ^ 5))
           else 0)) := hmeas.comp (measurable_const.prodMk measurable_id)
    rw [← hneg, lintegral_map hmeas_u measurable_neg]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ ↦ ?_
    simp only [Complex.norm_polarCoord_symm, hnorm_sub u (-θ) hu.1, hnorm_sub u θ hu.1,
      Real.cos_neg]
  -- Evaluate the half-integral on `(0, 1) × (0, π)` via `inner_theta_integral_ge` and
  -- `double_integral_ug_eq`.
  have hpos_half :
      ENNReal.ofReal ((3 / (16 * Real.pi)) * (53 / 1728)) ≤
        ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal p.1 •
            (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
              ENNReal.ofReal ((3 / (16 * Real.pi)) *
                (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                  2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 +
                    ‖Complex.polarCoord.symm p - 1‖) ^ 5))
             else 0) := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 •
          (if ‖Complex.polarCoord.symm p‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm p - 1‖ then
            ENNReal.ofReal ((3 / (16 * Real.pi)) *
              (1 / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 4 +
                2 * (1 - ‖Complex.polarCoord.symm p‖) / (1 + ‖Complex.polarCoord.symm p - 1‖) ^ 5))
           else 0)) := by
      have hp_meas : Measurable (fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p) := by
        simp only [Complex.polarCoord_symm_apply]; fun_prop
      have hs : MeasurableSet { p : ℝ × ℝ | ‖Complex.polarCoord.symm p‖ < 1 ∧
          1 < ‖Complex.polarCoord.symm p - 1‖ } :=
        (measurableSet_lt (hp_meas.norm) measurable_const).inter
          (measurableSet_lt measurable_const ((hp_meas.sub measurable_const).norm))
      exact (ENNReal.measurable_ofReal.comp measurable_fst).mul (Measurable.ite hs
        (ENNReal.measurable_ofReal.comp (measurable_const.mul
          ((measurable_const.div
              ((measurable_const.add (hp_meas.sub measurable_const).norm).pow_const 4)).add
            ((measurable_const.mul (measurable_const.sub hp_meas.norm)).div
              ((measurable_const.add (hp_meas.sub measurable_const).norm).pow_const 5)))))
        measurable_const)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ hmeas.aemeasurable]
    have hper_u : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal (3 / (16 * Real.pi)) *
          ENNReal.ofReal (∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 +
            g) ^ 5)) ≤
        ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal u •
            (if ‖Complex.polarCoord.symm (u, θ)‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm (u, θ) - 1‖ then
              ENNReal.ofReal ((3 / (16 * Real.pi)) *
                (1 / (1 + ‖Complex.polarCoord.symm (u, θ) - 1‖) ^ 4 +
                  2 * (1 - ‖Complex.polarCoord.symm (u, θ)‖) /
                    (1 + ‖Complex.polarCoord.symm (u, θ) - 1‖) ^ 5))
             else 0) := by
      intro u hu
      have hsimp : ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi,
          ENNReal.ofReal u •
            (if ‖Complex.polarCoord.symm (u, θ)‖ < 1 ∧ 1 < ‖Complex.polarCoord.symm (u, θ) - 1‖ then
              ENNReal.ofReal ((3 / (16 * Real.pi)) *
                (1 / (1 + ‖Complex.polarCoord.symm (u, θ) - 1‖) ^ 4 +
                  2 * (1 - ‖Complex.polarCoord.symm (u, θ)‖) /
                    (1 + ‖Complex.polarCoord.symm (u, θ) - 1‖) ^ 5))
             else 0) =
          ENNReal.ofReal (3 / (16 * Real.pi)) *
            ENNReal.ofReal (if 1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) then
              u / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 4 +
              2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 5
             else 0) := by
        intro θ _
        rw [Complex.norm_polarCoord_symm, abs_of_pos hu.1, hnorm_sub u θ hu.1]
        by_cases hgt : 1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)
        · simp only [hu.2, hgt, and_self, ↓reduceIte, smul_eq_mul]
          rw [← ENNReal.ofReal_mul (le_of_lt hu.1), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; ring
        · simp only [hu.2, hgt, and_false, ↓reduceIte, smul_eq_mul, mul_zero, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun measurableSet_Ioo hsimp, lintegral_const_mul _ (by
        refine ENNReal.measurable_ofReal.comp (Measurable.ite
          (measurableSet_lt measurable_const (by fun_prop)) ?_ measurable_const)
        have hsq : Measurable (fun θ : ℝ ↦ Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) := by
          fun_prop
        exact (measurable_const.div ((measurable_const.add hsq).pow_const 4)).add
          (measurable_const.div ((measurable_const.add hsq).pow_const 5)))]
      refine mul_le_mul' le_rfl ?_
      have hint_θ : IntegrableOn (fun θ : ℝ ↦
          if 1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) then
            u / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 4 +
            2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 5
          else 0) (Set.Ioo (0 : ℝ) Real.pi) volume := by
        have hsq : Measurable (fun θ : ℝ ↦ Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) := by
          fun_prop
        have hm : Measurable (fun θ : ℝ ↦
            if 1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) then
              u / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 4 +
              2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 5
            else 0) :=
          Measurable.ite (measurableSet_lt measurable_const hsq)
            ((measurable_const.div ((measurable_const.add hsq).pow_const 4)).add
              (measurable_const.div ((measurable_const.add hsq).pow_const 5)))
            measurable_const
        have _ : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) Real.pi)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioo_lt_top⟩
        refine Integrable.of_bound hm.aestronglyMeasurable (u + 2 * u)
          (Filter.Eventually.of_forall fun θ ↦ ?_)
        split_ifs
        · have hs := Real.sqrt_nonneg (1 + u ^ 2 - 2 * u * Real.cos θ)
          have h1 : (1 : ℝ) ≤ (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 4 :=
            one_le_pow₀ (by linarith)
          have h2 : (1 : ℝ) ≤ (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 5 :=
            one_le_pow₀ (by linarith)
          have h1u : 0 < 1 - u := by linarith [hu.2]
          have hu0 : 0 < u := hu.1
          rw [Real.norm_of_nonneg (by positivity)]
          have hb : 2 * u * (1 - u) ≤ 2 * u := by nlinarith [hu.1, hu.2]
          linarith [div_le_self (le_of_lt hu.1) h1,
            div_le_self (by nlinarith [hu.1, hu.2] : 0 ≤ 2 * u * (1 - u)) h2]
        · rw [norm_zero]; linarith [hu.1]
      rw [← ofReal_integral_eq_lintegral_ofReal hint_θ (Filter.Eventually.of_forall fun θ ↦ by
        change (0 : ℝ) ≤ if 1 < Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ) then
          u / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 4 +
            2 * u * (1 - u) / (1 + Real.sqrt (1 + u ^ 2 - 2 * u * Real.cos θ)) ^ 5
          else 0
        split_ifs
        · have hs := Real.sqrt_nonneg (1 + u ^ 2 - 2 * u * Real.cos θ)
          have h1u : 0 < 1 - u := by linarith [hu.2]
          have hu0 : 0 < u := hu.1
          positivity
        · exact le_rfl),
        ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (le_of_lt Real.pi_pos)]
      exact ENNReal.ofReal_le_ofReal (inner_theta_integral_ge hu.1 hu.2)
    have hle_u := setLIntegral_mono_ae' (μ := volume) measurableSet_Ioo
      (Filter.Eventually.of_forall hper_u)
    refine le_trans ?_ hle_u
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl ?_
    have hnn_u : ∀ᵐ u ∂volume.restrict (Set.Ioo (0 : ℝ) 1),
        0 ≤ ∫ g in (1 : ℝ)..(1 + u), (g / (1 + g) ^ 4 + 2 * (1 - u) * g / (1 + g) ^ 5) := by
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall fun u hu ↦ ?_)
      refine intervalIntegral.integral_nonneg (by linarith [hu.1]) fun g hg ↦ ?_
      have hg0 : 0 < g := by linarith [hg.1]
      have hu1 : 0 < 1 - u := by linarith [hu.2]
      positivity
    rw [← double_integral_ug_eq.2,
      ofReal_integral_eq_lintegral_ofReal double_integral_ug_eq.1 hnn_u]
  calc ENNReal.ofReal (53 / (4608 * Real.pi))
      = ENNReal.ofReal ((3 / (16 * Real.pi)) * (53 / 1728)) +
          ENNReal.ofReal ((3 / (16 * Real.pi)) * (53 / 1728)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [Real.pi_pos.ne']; ring
    _ ≤ _ := by
        have h2 := add_le_add hpos_half (hsymm_neg ▸ hpos_half)
        exact h2.trans hsplit_union

end AnalyticClusterIntegral

end Papers.arxiv_2109_06958
