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

public import Papers.arxiv_2109_06958.Defs
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Poisson and Finite-Sample Nearest-Neighbor Densities

This module establishes the exact Rayleigh law for the nearest-neighbor distance `δ_P` of a
homogeneous unit-intensity Poisson point process on `ℝ²`, together with the exact truncated 1-point
and 2-point finite-sample nearest-neighbor densities on `[0, 1]²` and their `L¹` convergence as
`n → ∞`. These results feed directly into `NearestNeighborLLN.lean` (`lem:large-numbers`,
`lem:random`).

## Main definitions

- `poissonNNDist`: distance `δ_P` from `0 ∈ ℝ²` to the closest point of a point process `N ω`.
- `rayleighDensity` and `rayleighMeasure`: the Rayleigh density `2 π r exp(-π r²)` on `[0, ∞)` and
  its induced probability measure on `ℝ`.
- `coordNNDist`, `minDistTo`, `innerSquare`, `rho1`, `rho2`: finite-sample nearest-neighbor
  distances and exact truncated densities on `[0, R]` and `[0, R]²`.

## Main results

- `hasLaw_poissonNNDist` and `integral_poissonNNDist`: `δ_P` has law `rayleighMeasure`.
- `law_scaled_minDistTo_restrict` and `law_scaled_pair_minDistTo_restrict`: exact truncated 1-point
  and 2-point laws on interior points of `[0, 1]²`.
- `tendsto_rho1_integral` and `tendsto_rho2_integral`: convergence of the truncated finite-sample
  integrals for arbitrary bounded nonnegative measurable functions `φ`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section PoissonNearestNeighbor

/-- Distance from the origin `0 ∈ ℝ²` to the closest point of a point-process realization `N ω`. -/
noncomputable def poissonNNDist {Ω : Type*} (N : Ω → Measure Plane) (ω : Ω) : ℝ :=
  sInf { r : ℝ | 0 ≤ r ∧ 1 ≤ N ω (Metric.closedBall 0 r) }

/-- The 2D Poisson nearest-neighbor (Rayleigh) density `2 π r exp(-π r²)` on `[0, ∞)`. -/
noncomputable def rayleighDensity (r : ℝ) : ℝ :=
  if 0 ≤ r then 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2) else 0

/-- The 2D Poisson nearest-neighbor probability measure on `ℝ`. -/
noncomputable def rayleighMeasure : Measure ℝ :=
  volume.withDensity (fun r ↦ ENNReal.ofReal (rayleighDensity r))

theorem poissonNNDist_eq {Ω : Type*} (N : Ω → Measure Plane) (ω : Ω) :
    poissonNNDist N ω = sInf { r : ℝ | 0 ≤ r ∧ 1 ≤ N ω (Metric.closedBall 0 r) } := by
  rw [poissonNNDist]

theorem rayleighDensity_eq (r : ℝ) :
    rayleighDensity r = if 0 ≤ r then 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2) else 0 := by
  rw [rayleighDensity]

theorem rayleighMeasure_eq :
    rayleighMeasure = volume.withDensity (fun r ↦ ENNReal.ofReal (rayleighDensity r)) := by
  rw [rayleighMeasure]

theorem rayleighDensity_nonneg (r : ℝ) : 0 ≤ rayleighDensity r := by
  rw [rayleighDensity_eq]
  split_ifs with h
  · positivity
  · exact le_rfl

theorem measurable_rayleighDensity : Measurable rayleighDensity := by
  unfold rayleighDensity
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  fun_prop

private theorem hasDerivAt_neg_exp_pi_sq (r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -Real.exp (-Real.pi * t ^ 2))
      (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) r := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -Real.pi * t ^ 2) (-Real.pi * (2 * r)) r := by
    simpa [pow_one] using (hasDerivAt_pow 2 r).const_mul (-Real.pi)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2))
      (Real.exp (-Real.pi * r ^ 2) * (-Real.pi * (2 * r))) r :=
    h1.exp
  have h3 : HasDerivAt (fun t : ℝ ↦ -Real.exp (-Real.pi * t ^ 2))
      (-(Real.exp (-Real.pi * r ^ 2) * (-Real.pi * (2 * r)))) r :=
    h2.neg
  convert h3 using 1
  ring

theorem rayleighMeasure_Iic (a : ℝ) :
    rayleighMeasure (Set.Iic a) =
      if 0 ≤ a then ENNReal.ofReal (1 - Real.exp (-Real.pi * a ^ 2)) else 0 := by
  rw [rayleighMeasure_eq, withDensity_apply _ measurableSet_Iic]
  split_ifs with ha
  · have hsplit : ∫⁻ r in Set.Iic a, ENNReal.ofReal (rayleighDensity r) =
        ∫⁻ r in Set.Ioc 0 a, ENNReal.ofReal (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) := by
      rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
      apply lintegral_congr_ae
      have h0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by rw [ae_iff]; simp
      filter_upwards [h0] with r hr0
      by_cases hle : r ≤ a
      · by_cases hpos : 0 < r
        · have hmem : r ∈ Set.Ioc 0 a := ⟨hpos, hle⟩
          have hmem2 : r ∈ Set.Iic a := hle
          simp [Set.indicator_of_mem hmem2, Set.indicator_of_mem hmem, rayleighDensity_eq,
            le_of_lt hpos]
        · have hneg : ¬ 0 ≤ r := fun h ↦ hpos (lt_of_le_of_ne h (Ne.symm hr0))
          have hnot : r ∉ Set.Ioc 0 a := fun h ↦ hpos h.1
          have hmem2 : r ∈ Set.Iic a := hle
          simp [Set.indicator_of_mem hmem2, Set.indicator_of_notMem hnot, rayleighDensity_eq, hneg]
      · have hnot : r ∉ Set.Ioc 0 a := fun h ↦ hle h.2
        have hnot2 : r ∉ Set.Iic a := hle
        simp [Set.indicator_of_notMem hnot2, Set.indicator_of_notMem hnot]
    rw [hsplit]
    have hcont : Continuous (fun r : ℝ ↦ 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) := by
      fun_prop
    rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
        have : 0 ≤ r := le_of_lt hr.1; positivity)]
    rw [← intervalIntegral.integral_of_le ha,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_neg_exp_pi_sq r) (hcont.intervalIntegrable 0 a)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, Real.exp_zero,
      sub_neg_eq_add]
    congr 1
    ring
  · have hzero : ∀ r ∈ Set.Iic a, ENNReal.ofReal (rayleighDensity r) = 0 := by
      intro r hr
      have hlt : ¬ 0 ≤ r := by linarith [Set.mem_Iic.mp hr]
      simp [rayleighDensity_eq, hlt]
    rw [setLIntegral_congr_fun measurableSet_Iic hzero]
    simp

instance isProbabilityMeasure_rayleighMeasure : IsProbabilityMeasure rayleighMeasure := by
  refine ⟨?_⟩
  have hlim : Tendsto (fun n : ℕ ↦ rayleighMeasure (Set.Iic (n : ℝ))) atTop
      (𝓝 (rayleighMeasure (⋃ n : ℕ, Set.Iic (n : ℝ)))) :=
    tendsto_measure_iUnion_atTop fun _ _ hmn _ hx ↦ le_trans hx (Nat.cast_le.mpr hmn)
  have huniv : (⋃ n : ℕ, Set.Iic (n : ℝ)) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
    exact exists_nat_ge x
  rw [huniv] at hlim
  have hlim2 : Tendsto (fun n : ℕ ↦ rayleighMeasure (Set.Iic (n : ℝ))) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ rayleighMeasure (Set.Iic (n : ℝ))) =
        (fun n : ℕ ↦ ENNReal.ofReal (1 - Real.exp (-Real.pi * (n : ℝ) ^ 2))) := by
      ext n; rw [rayleighMeasure_Iic]; simp [Nat.cast_nonneg]
    rw [heq]
    have hexp : Tendsto (fun n : ℕ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2)) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp ?_
      rw [Filter.tendsto_atBot]
      intro b
      obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (-b / Real.pi))
      refine Filter.eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hnR : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h1 : -b / Real.pi < (n : ℝ) := lt_of_lt_of_le (lt_of_le_of_lt (le_max_right _ _) hN) hnR
      have hge1 : 1 ≤ (n : ℝ) := le_trans (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hN)) hnR
      have h4 : -b < Real.pi * (n : ℝ) := by
        have := (div_lt_iff₀ Real.pi_pos).mp h1
        linarith
      have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
      nlinarith [Real.pi_pos]
    have hsub : Tendsto (fun n : ℕ ↦ 1 - Real.exp (-Real.pi * (n : ℝ) ^ 2)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hexp
    have hcomp := (ENNReal.continuous_ofReal.tendsto 1).comp hsub
    simpa [Function.comp_def] using hcomp
  exact tendsto_nhds_unique hlim hlim2

theorem measurable_poissonNNDist {Ω : Type*} [MeasurableSpace Ω] {N : Ω → Measure Plane}
    (hN : Measurable N) : Measurable (poissonNNDist N) := by
  have heval : ∀ r : ℝ, Measurable (fun ω ↦ N ω (Metric.closedBall (0 : Plane) r)) :=
    fun r ↦ (Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp hN
  refine measurable_of_Iio fun a ↦ ?_
  by_cases ha : a ≤ 0
  · have hemp : poissonNNDist N ⁻¹' Set.Iio a = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [poissonNNDist_eq]
      exact le_trans ha (Real.sInf_nonneg fun r hr ↦ hr.1)
    rw [hemp]
    exact MeasurableSet.empty
  · push Not at ha
    have hset : poissonNNDist N ⁻¹' Set.Iio a =
        (⋂ n : ℕ, { ω | N ω (Metric.closedBall 0 (n : ℝ)) < 1 }) ∪
          (⋃ q : ℚ, if (0 : ℝ) ≤ q ∧ (q : ℝ) < a then
            { ω | 1 ≤ N ω (Metric.closedBall 0 (q : ℝ)) } else ∅) := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_iInter, Set.mem_iUnion,
        Set.mem_ofPred_eq, poissonNNDist_eq]
      set S : Set ℝ := { r : ℝ | 0 ≤ r ∧ 1 ≤ N ω (Metric.closedBall 0 r) }
      have hSbdd : BddBelow S := ⟨0, fun x (hx : 0 ≤ x ∧ _) ↦ hx.1⟩
      constructor
      · intro hlt
        by_cases hne : S.Nonempty
        · right
          obtain ⟨r, hrS, hra⟩ := (csInf_lt_iff hSbdd hne).mp hlt
          obtain ⟨q, hrq, hqa⟩ := exists_rat_btwn hra
          refine ⟨q, ?_⟩
          have hq0 : (0 : ℝ) ≤ q := le_trans hrS.1 (le_of_lt hrq)
          simp only [hq0, hqa, and_self, ↓reduceIte, Set.mem_ofPred_eq]
          exact le_trans hrS.2 (measure_mono (Metric.closedBall_subset_closedBall (le_of_lt hrq)))
        · left
          intro n
          by_contra hge
          push Not at hge
          exact hne ⟨(n : ℝ), Nat.cast_nonneg n, hge⟩
      · rintro (hemp | ⟨q, hq⟩)
        · have hSemp : S = ∅ := by
            ext r
            simp only [S, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
            intro _
            obtain ⟨n, hn⟩ := exists_nat_ge r
            exact lt_of_le_of_lt (measure_mono (Metric.closedBall_subset_closedBall hn)) (hemp n)
          rw [hSemp, Real.sInf_empty]
          exact ha
        · split_ifs at hq with hcond
          · exact lt_of_le_of_lt (csInf_le hSbdd ⟨hcond.1, hq⟩) hcond.2
          · exact False.elim hq
    rw [hset]
    refine MeasurableSet.union
      (MeasurableSet.iInter fun n ↦ measurableSet_lt (heval n) measurable_const)
      (MeasurableSet.iUnion fun q ↦ ?_)
    split_ifs
    · exact measurableSet_le measurable_const (heval q)
    · exact MeasurableSet.empty

/-- For a homogeneous unit-intensity Poisson point process on `ℝ²`, `poissonNNDist N` has the
Rayleigh distribution `rayleighMeasure`. -/
theorem hasLaw_poissonNNDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane} (hP : TauCeti.Probability.IsPoissonRandomMeasure P N volume) :
    HasLaw (poissonNNDist N) rayleighMeasure P := by
  have : IsProbabilityMeasure P := hP.isProbabilityMeasure
  have hmeas : Measurable (poissonNNDist N) := measurable_poissonNNDist hP.measurable
  refine ⟨hmeas.aemeasurable, ?_⟩
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply hmeas measurableSet_Iic, rayleighMeasure_Iic]
  split_ifs with ha
  · have hvol_ball : ∀ r : ℝ, 0 ≤ r → volume (Metric.closedBall (0 : Plane) r) =
        ENNReal.ofReal (Real.pi * r ^ 2) := by
      intro r hr
      rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul (le_of_lt Real.pi_pos),
        mul_comm, ← ENNReal.ofReal_pow hr]
    have hfin_ball : ∀ r : ℝ, volume (Metric.closedBall (0 : Plane) r) < ∞ := by
      intro r
      rw [EuclideanSpace.volume_closedBall_fin_two]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
    have hae_fin : ∀ᵐ ω ∂P, N ω (Metric.closedBall (0 : Plane) (a + 1)) < ∞ :=
      hP.ae_lt_top Metric.isClosed_closedBall.measurableSet (hfin_ball (a + 1))
    have hae_univ : ∀ᵐ ω ∂P, N ω Set.univ = ∞ :=
      hP.ae_eq_top MeasurableSet.univ (by
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_gt
          (Real.sqrt ((volume (Set.univ : Set Plane)).toReal / Real.pi))
        have h1 : (volume (Set.univ : Set Plane)).toReal / Real.pi < (n : ℝ) ^ 2 := by
          have hnn : 0 ≤ (volume (Set.univ : Set Plane)).toReal / Real.pi := by positivity
          have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hn
          simpa [pow_two, Real.mul_self_sqrt hnn] using hsq
        have h2 : (volume (Set.univ : Set Plane)).toReal < Real.pi * (n : ℝ) ^ 2 := by
          rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
        have hle : ENNReal.ofReal (Real.pi * (n : ℝ) ^ 2) ≤ volume (Set.univ : Set Plane) := by
          rw [← hvol_ball n (Nat.cast_nonneg n)]; exact measure_mono (Set.subset_univ _)
        have h3 := ENNReal.toReal_mono hne hle
        rw [ENNReal.toReal_ofReal (by positivity)] at h3
        linarith)
    have hae_nat : ∀ᵐ ω ∂P, ∃ k : ℕ, N ω (Metric.closedBall (0 : Plane) a) = k :=
      hP.ae_exists_eq_natCast Metric.isClosed_closedBall.measurableSet (hfin_ball a)
    have hae_eq : (poissonNNDist N ⁻¹' Set.Iic a : Set Ω) =ᵐ[P]
        { ω | N ω (Metric.closedBall (0 : Plane) a) ≠ 0 } := by
      filter_upwards [hae_fin, hae_univ, hae_nat] with ω hfin huniv ⟨k, hk⟩
      change (poissonNNDist N ω ≤ a) ↔ (N ω (Metric.closedBall (0 : Plane) a) ≠ 0)
      rw [poissonNNDist_eq]
      set S : Set ℝ := { r : ℝ | 0 ≤ r ∧ 1 ≤ N ω (Metric.closedBall (0 : Plane) r) }
      have hSbdd : BddBelow S := ⟨0, fun x (hx : 0 ≤ x ∧ _) ↦ hx.1⟩
      have hSne : S.Nonempty := by
        by_contra hemp
        have hall : ∀ n : ℕ, N ω (Metric.closedBall (0 : Plane) (n : ℝ)) < 1 := by
          intro n; by_contra hge; push Not at hge
          exact hemp ⟨(n : ℝ), Nat.cast_nonneg n, hge⟩
        have hcov : (⋃ n : ℕ, Metric.closedBall (0 : Plane) (n : ℝ)) = Set.univ := by
          ext x
          simp only [Set.mem_iUnion, Metric.mem_closedBall, dist_zero_right, Set.mem_univ, iff_true]
          exact exists_nat_ge ‖x‖
        have hlim : Tendsto (fun n : ℕ ↦ N ω (Metric.closedBall (0 : Plane) (n : ℝ))) atTop
            (𝓝 (N ω Set.univ)) := by
          rw [← hcov]
          exact tendsto_measure_iUnion_atTop fun _ _ hmn ↦
            Metric.closedBall_subset_closedBall (Nat.cast_le.mpr hmn)
        have hle1 : N ω Set.univ ≤ 1 :=
          le_of_tendsto hlim (Filter.Eventually.of_forall fun n ↦ le_of_lt (hall n))
        rw [huniv] at hle1
        simp at hle1
      constructor
      · intro hle
        have h1 : ∀ n : ℕ, 1 ≤ N ω (Metric.closedBall (0 : Plane) (a + 1 / ((n : ℝ) + 1))) := by
          intro n
          have hlt : sInf S < a + 1 / ((n : ℝ) + 1) := by
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
          obtain ⟨r, hrS, hra⟩ := (csInf_lt_iff hSbdd hSne).mp hlt
          exact le_trans hrS.2 (measure_mono (Metric.closedBall_subset_closedBall (le_of_lt hra)))
        have hinter : (⋂ n : ℕ, Metric.closedBall (0 : Plane) (a + 1 / ((n : ℝ) + 1))) =
            Metric.closedBall (0 : Plane) a := by
          ext x
          simp only [Set.mem_iInter, Metric.mem_closedBall]
          constructor
          · intro hx
            have hlim : Tendsto (fun n : ℕ ↦ a + 1 / ((n : ℝ) + 1)) atTop (𝓝 (a + 0)) :=
              tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
            rw [add_zero] at hlim
            exact ge_of_tendsto hlim (Filter.Eventually.of_forall hx)
          · intro hx n
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
        have hlim : Tendsto
            (fun n : ℕ ↦ N ω (Metric.closedBall (0 : Plane) (a + 1 / ((n : ℝ) + 1))))
            atTop (𝓝 (N ω (Metric.closedBall (0 : Plane) a))) := by
          rw [← hinter]
          refine tendsto_measure_iInter_atTop
            (fun _ ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
            (fun m n hmn ↦ Metric.closedBall_subset_closedBall (by
              have : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
                one_div_le_one_div_of_le (by positivity)
                  (by exact_mod_cast Nat.add_le_add_right hmn 1)
              linarith))
            ⟨0, by simpa using hfin.ne⟩
        have hge1 : 1 ≤ N ω (Metric.closedBall (0 : Plane) a) :=
          ge_of_tendsto hlim (Filter.Eventually.of_forall h1)
        intro h0; rw [h0] at hge1; exact absurd hge1 (by simp)
      · intro hne0
        have hkpos : 1 ≤ k := by
          rcases Nat.eq_zero_or_pos k with rfl | hpos
          · exact (hne0 (by simpa using hk)).elim
          · exact hpos
        exact csInf_le hSbdd ⟨ha, by rw [hk]; exact_mod_cast hkpos⟩
    rw [measure_congr hae_eq]
    have hlaw := hP.hasLaw_natFloor Metric.isClosed_closedBall.measurableSet (hfin_ball a)
    have hae_floor : { ω | N ω (Metric.closedBall (0 : Plane) a) ≠ 0 } =ᵐ[P]
        { ω | ⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊ ≠ 0 } := by
      filter_upwards [hae_nat] with ω ⟨k, hk⟩
      change (N ω (Metric.closedBall (0 : Plane) a) ≠ 0) ↔
        (⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊ ≠ 0)
      rw [hk]; simp
    rw [measure_congr hae_floor]
    have hmf : Measurable (fun ω ↦ ⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊) :=
      (Monotone.measurable (fun _ _ h ↦ Nat.floor_mono h)).comp
        (ENNReal.measurable_toNNReal.comp
          ((Measure.measurable_coe Metric.isClosed_closedBall.measurableSet).comp hP.measurable))
    have hcompl : P { ω | ⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊ ≠ 0 } =
        1 - P { ω | ⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊ = 0 } :=
      prob_compl_eq_one_sub (hmf (measurableSet_singleton 0))
    rw [hcompl]
    have h0 : P { ω | ⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊ = 0 } =
        ENNReal.ofReal (Real.exp (-Real.pi * a ^ 2)) := by
      have hpre : { ω | ⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊ = 0 } =
          (fun ω ↦ ⌊(N ω (Metric.closedBall (0 : Plane) a)).toNNReal⌋₊) ⁻¹' {0} := rfl
      rw [hpre, ← Measure.map_apply hmf (measurableSet_singleton 0), hlaw.map_eq]
      let rNN : ℝ≥0 := ⟨Real.pi * a ^ 2, by positivity⟩
      have hr : (volume (Metric.closedBall (0 : Plane) a)).toNNReal = rNN := by
        rw [hvol_ball a ha, ENNReal.ofReal_eq_coe_nnreal (by positivity), ENNReal.toNNReal_coe]
        rfl
      rw [hr]
      have hreal := TauCeti.Probability.poissonMeasure_real_singleton_zero rNN
      rw [measureReal_def] at hreal
      have hne : ProbabilityTheory.poissonMeasure rNN {0} ≠ ∞ := measure_ne_top _ _
      rw [← ENNReal.ofReal_toReal hne, hreal]
      congr 1
      change Real.exp (-(Real.pi * a ^ 2)) = Real.exp (-Real.pi * a ^ 2)
      congr 1; ring
    rw [h0, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (le_of_lt (Real.exp_pos _))]
  · push Not at ha
    have hemp : poissonNNDist N ⁻¹' Set.Iic a = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      rw [poissonNNDist_eq]
      exact lt_of_lt_of_le ha (Real.sInf_nonneg fun r hr ↦ hr.1)
    rw [hemp, measure_empty]

/-- Expectation of `φ (poissonNNDist N ω)` for any measurable function `φ : ℝ → ℝ`. -/
theorem integral_poissonNNDist {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure Plane} (hP : TauCeti.Probability.IsPoissonRandomMeasure P N volume)
    {φ : ℝ → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (poissonNNDist N ω) ∂P =
      ∫ r in Set.Ioi (0 : ℝ), φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) := by
  have hlaw := hasLaw_poissonNNDist hP
  have h1 : ∫ ω, φ (poissonNNDist N ω) ∂P = ∫ r, φ r ∂rayleighMeasure := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable hφ.aestronglyMeasurable]
  rw [h1, rayleighMeasure_eq,
    TauCeti.Probability.integral_withDensity_ofReal measurable_rayleighDensity.aemeasurable
      (Filter.Eventually.of_forall rayleighDensity_nonneg)]
  simp only [smul_eq_mul]
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  have h0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [h0] with r hr0
  by_cases hpos : 0 < r
  · have hmem : r ∈ Set.Ioi (0 : ℝ) := hpos
    have hnn : 0 ≤ r := le_of_lt hpos
    rw [Set.indicator_of_mem hmem, rayleighDensity_eq]
    simp only [hnn, ↓reduceIte, mul_comm]
  · have hnot : r ∉ Set.Ioi (0 : ℝ) := hpos
    have hneg : ¬ 0 ≤ r := fun h ↦ hpos (lt_of_le_of_ne h (Ne.symm hr0))
    rw [Set.indicator_of_notMem hnot, rayleighDensity_eq]
    simp only [hneg, ↓reduceIte, zero_mul]

end PoissonNearestNeighbor

section FiniteSampleDensities

private theorem measurable_finset_inf' {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun a ↦ s.inf' hs (fun i ↦ f i a)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton j =>
    simpa using hf j (Finset.mem_singleton_self j)
  | cons a t ha ht ih =>
    have heq : (fun x : α ↦
        (Finset.cons a t ha).inf' ⟨a, Finset.mem_cons_self a t⟩ (fun i ↦ f i x)) =
        fun x : α ↦ min (f a x) (t.inf' ht (fun i ↦ f i x)) := by
      ext x
      exact Finset.inf'_cons (f := fun i ↦ f i x) ht
    rw [heq]
    exact (hf a (Finset.mem_cons_self a t)).min
      (ih (fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))))

/-- Nearest-neighbor distance from coordinate `i` to `{x j | j ≠ i}` for an `n`-tuple in `ℝ²`. -/
noncomputable def coordNNDist (n : ℕ) (i : Fin n) (x : Fin n → Plane) : ℝ :=
  if h : ((Finset.univ : Finset (Fin n)).erase i).Nonempty then
    ((Finset.univ : Finset (Fin n)).erase i).inf' h (fun j ↦ dist (x i) (x j))
  else 0

/-- Explicit `Finset.inf'` characterization of `coordNNDist` when `Fin n \ {i}` is nonempty. -/
theorem coordNNDist_eq_inf' {n : ℕ} (i : Fin n) (x : Fin n → Plane)
    (h : ((Finset.univ : Finset (Fin n)).erase i).Nonempty) :
    coordNNDist n i x =
      ((Finset.univ : Finset (Fin n)).erase i).inf' h (fun j ↦ dist (x i) (x j)) := by
  unfold coordNNDist
  simp only [h, ↓reduceDIte]

/-- `coordNNDist` vanishes when `Fin n \ {i}` is empty (i.e. `n = 1`). -/
theorem coordNNDist_eq_zero_of_not_nonempty {n : ℕ} (i : Fin n) (x : Fin n → Plane)
    (h : ¬ ((Finset.univ : Finset (Fin n)).erase i).Nonempty) :
    coordNNDist n i x = 0 := by
  unfold coordNNDist
  simp only [h, ↓reduceDIte]

/-- Minimum distance from a point `p ∈ ℝ²` to an `m`-tuple `y : Fin m → Plane`. -/
noncomputable def minDistTo (p : Plane) {m : ℕ} (y : Fin m → Plane) : ℝ :=
  if h : (Finset.univ : Finset (Fin m)).Nonempty then
    (Finset.univ : Finset (Fin m)).inf' h (fun k ↦ dist p (y k))
  else 0

theorem measurable_coordNNDist (n : ℕ) (i : Fin n) : Measurable (coordNNDist n i) := by
  unfold coordNNDist
  split_ifs with h
  · exact measurable_finset_inf' _ h (fun j (x : Fin n → Plane) ↦ dist (x i) (x j))
      fun j _ ↦ by fun_prop
  · exact measurable_const

theorem measurable_minDistTo {m : ℕ} :
    Measurable (fun q : Plane × (Fin m → Plane) ↦ minDistTo q.1 q.2) := by
  unfold minDistTo
  split_ifs with h
  · exact measurable_finset_inf' _ h (fun k (q : Plane × (Fin m → Plane)) ↦ dist q.1 (q.2 k))
      fun k _ ↦ by fun_prop
  · exact measurable_const

theorem measurable_minDistTo_right (p : Plane) {m : ℕ} :
    Measurable (fun y : Fin m → Plane ↦ minDistTo p y) := by
  unfold minDistTo
  split_ifs with h
  · exact measurable_finset_inf' _ h (fun k (y : Fin m → Plane) ↦ dist p (y k))
      fun k _ ↦ by fun_prop
  · exact measurable_const

theorem minDistTo_nonneg (p : Plane) {m : ℕ} (y : Fin m → Plane) : 0 ≤ minDistTo p y := by
  unfold minDistTo
  split_ifs with h
  · exact Finset.le_inf' h _ fun _ _ ↦ dist_nonneg
  · exact le_rfl

theorem coordNNDist_eq_minDistTo_piFinSuccAbove {m : ℕ} (hm : 1 ≤ m)
    (i : Fin (m + 1)) (x : Fin (m + 1) → Plane) :
    coordNNDist (m + 1) i x =
      minDistTo (x i) (fun k : Fin m ↦ x (i.succAbove k)) := by
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have her_ne : ((Finset.univ : Finset (Fin (m + 1))).erase i).Nonempty :=
    ⟨i.succAbove ⟨0, hm⟩, Finset.mem_erase.mpr ⟨i.succAbove_ne _, Finset.mem_univ _⟩⟩
  simp only [coordNNDist, minDistTo, hm_ne, her_ne, ↓reduceDIte]
  apply le_antisymm
  · refine Finset.le_inf' hm_ne _ fun k _ ↦
      Finset.inf'_le _ (Finset.mem_erase.mpr ⟨i.succAbove_ne k, Finset.mem_univ _⟩)
  · refine Finset.le_inf' her_ne _ fun j hj ↦ ?_
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hj).1
    exact Finset.inf'_le _ (Finset.mem_univ k)

theorem coordNNDist_pair_eq_min {m : ℕ} (hm : 1 ≤ m)
    (i j : Fin (m + 2)) (hij : i ≠ j) (x : Fin (m + 2) → Plane) :
    let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ Plane) i
    let j' : Fin (m + 1) := (Fin.exists_succAbove_eq hij.symm).choose
    let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Plane) j'
    let p₀ : Plane := (e₁ x).1
    let p₁ : Plane := (e₂ (e₁ x).2).1
    let y : Fin m → Plane := (e₂ (e₁ x).2).2
    coordNNDist (m + 2) i x = min (dist p₀ p₁) (minDistTo p₀ y) ∧
    coordNNDist (m + 2) j x = min (dist p₁ p₀) (minDistTo p₁ y) := by
  intro e₁ j' e₂ p₀ p₁ y
  have hj' : i.succAbove j' = j := (Fin.exists_succAbove_eq hij.symm).choose_spec
  have hp₀ : p₀ = x i := rfl
  have hp₁ : p₁ = x j := by change x (i.succAbove j') = x j; rw [hj']
  have hy : ∀ k : Fin m, y k = x (i.succAbove (j'.succAbove k)) := fun _ ↦ rfl
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have her_i : ((Finset.univ : Finset (Fin (m + 2))).erase i).Nonempty :=
    ⟨j, Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩⟩
  have her_j : ((Finset.univ : Finset (Fin (m + 2))).erase j).Nonempty :=
    ⟨i, Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩⟩
  simp only [coordNNDist, minDistTo, hm_ne, her_i, her_j, ↓reduceDIte]
  constructor
  · apply le_antisymm
    · refine le_min ?_ (Finset.le_inf' hm_ne _ fun k _ ↦ ?_)
      · rw [hp₀, hp₁]; exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ _⟩)
      · rw [hp₀, hy k]
        exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨i.succAbove_ne _, Finset.mem_univ _⟩)
    · refine Finset.le_inf' her_i _ fun l hl ↦ ?_
      obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hl).1
      by_cases hl' : l' = j'
      · subst hl'; rw [hj', ← hp₀, ← hp₁]; exact min_le_left _ _
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl'
        rw [← hp₀, ← hy k]; exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ k))
  · apply le_antisymm
    · refine le_min ?_ (Finset.le_inf' hm_ne _ fun k _ ↦ ?_)
      · rw [hp₀, hp₁]; exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
      · rw [hp₁, hy k]
        have hne : i.succAbove (j'.succAbove k) ≠ j := by
          rw [← hj']; exact fun h ↦ j'.succAbove_ne k (i.succAbove_right_injective h)
        exact Finset.inf'_le _ (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
    · refine Finset.le_inf' her_j _ fun l hl ↦ ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      by_cases hli : l = i
      · subst hli; rw [← hp₀, ← hp₁]; exact min_le_left _ _
      · obtain ⟨l', rfl⟩ := Fin.exists_succAbove_eq hli
        have hl' : l' ≠ j' := fun h ↦ hlj (h ▸ hj')
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hl'
        rw [← hp₁, ← hy k]; exact le_trans (min_le_right _ _) (Finset.inf'_le _ (Finset.mem_univ k))

/-- Interior square `[d, 1 - d]² ⊆ [0, 1]²`. -/
def innerSquare (d : ℝ) : Set Plane :=
  { p | p 0 ∈ Set.Icc d (1 - d) ∧ p 1 ∈ Set.Icc d (1 - d) }

theorem mem_innerSquare_iff {d : ℝ} {p : Plane} :
    p ∈ innerSquare d ↔ p 0 ∈ Set.Icc d (1 - d) ∧ p 1 ∈ Set.Icc d (1 - d) := Iff.rfl

theorem measurableSet_innerSquare (d : ℝ) : MeasurableSet (innerSquare d) := by
  have h0 : Measurable (fun p : Plane ↦ p 0) :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun p : Plane ↦ p 1) :=
    (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  exact (h0 measurableSet_Icc).inter (h1 measurableSet_Icc)

theorem closedBall_subset_unitSquare_of_mem_innerSquare {d r : ℝ}
    {p : Plane} (hp : p ∈ innerSquare d) (hr : r ≤ d) :
    Metric.closedBall p r ⊆ unitSquare := by
  intro q hq
  rw [Metric.mem_closedBall, dist_eq_norm] at hq
  have hcoord : ∀ idx : Fin 2, |q idx - p idx| ≤ r := fun idx ↦ by
    have h1 : ‖q idx - p idx‖ ≤ ‖q - p‖ := by simpa using PiLp.norm_apply_le (q - p) idx
    simpa [Real.norm_eq_abs] using le_trans h1 hq
  rw [mem_unitSquare_iff]
  have h0 := abs_le.mp (hcoord 0)
  have h1 := abs_le.mp (hcoord 1)
  exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
    ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩

theorem volume_innerSquare {d : ℝ} (hd : 2 * d ≤ 1) :
    volume (innerSquare d) = ENNReal.ofReal ((1 - 2 * d) ^ 2) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have mp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpre : innerSquare d = e ⁻¹' (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc d (1 - d)) := by
    ext p
    simp only [innerSquare, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ,
      forall_const, Fin.forall_fin_two, e]
    rfl
  rw [hpre, mp.measure_preimage (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp only [Fin.prod_univ_two, Real.volume_Icc]
  have hlen : (1 - d) - d = 1 - 2 * d := by ring
  rw [hlen, ← ENNReal.ofReal_mul (by linarith), sq]

theorem uniformMeasure_innerSquare_compl_le {d : ℝ} (hd0 : 0 ≤ d) (hd : 2 * d ≤ 1) :
    (uniformMeasure unitSquare) (innerSquare d)ᶜ ≤ ENNReal.ofReal (4 * d) := by
  have : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  rw [prob_compl_eq_one_sub (measurableSet_innerSquare d), uniformMeasure_unitSquare,
    Measure.restrict_apply (measurableSet_innerSquare d)]
  have hsub : innerSquare d ⊆ unitSquare := fun p hp ↦ by
    rw [mem_unitSquare_iff]
    exact ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
      ⟨by linarith [hp.2.1], by linarith [hp.2.2]⟩⟩
  rw [Set.inter_eq_left.mpr hsub, volume_innerSquare hd, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by nlinarith)

theorem uniformMeasure_closedBall_of_mem_innerSquare {d r : ℝ} (hr0 : 0 ≤ r)
    {p : Plane} (hp : p ∈ innerSquare d) (hr : r ≤ d) :
    uniformMeasure unitSquare (Metric.closedBall p r) = ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [uniformMeasure_unitSquare, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
    Set.inter_eq_left.mpr (closedBall_subset_unitSquare_of_mem_innerSquare hp hr),
    EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul (le_of_lt Real.pi_pos),
    mul_comm, ← ENNReal.ofReal_pow hr0]

theorem uniformMeasure_closedBall_le (p : Plane) {r : ℝ} (hr0 : 0 ≤ r) :
    uniformMeasure unitSquare (Metric.closedBall p r) ≤ ENNReal.ofReal (Real.pi * r ^ 2) := by
  rw [uniformMeasure_unitSquare, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet]
  calc volume (Metric.closedBall p r ∩ unitSquare)
      ≤ volume (Metric.closedBall p r) := measure_mono Set.inter_subset_left
    _ = ENNReal.ofReal (Real.pi * r ^ 2) := by
      rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul (le_of_lt Real.pi_pos),
        mul_comm, ← ENNReal.ofReal_pow hr0]

theorem minDistTo_gt_measure {m : ℕ} (hm : 1 ≤ m) {p : Plane} {r : ℝ} :
    let ν := uniformMeasure unitSquare
    (Measure.pi (fun _ : Fin m ↦ ν)) { y | r < minDistTo p y } =
      (1 - ν (Metric.closedBall p r)) ^ m := by
  intro ν
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hset : { y : Fin m → Plane | r < minDistTo p y } =
      Set.univ.pi (fun _ : Fin m ↦ (Metric.closedBall p r)ᶜ) := by
    ext y
    simp only [Set.mem_ofPred_eq, minDistTo, hm_ne, ↓reduceDIte, Finset.lt_inf'_iff,
      Finset.mem_univ, forall_const, Set.mem_pi, Set.mem_univ, Set.mem_compl_iff,
      Metric.mem_closedBall, not_le, dist_comm]
  rw [hset, Measure.pi_pi]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [prob_compl_eq_one_sub Metric.isClosed_closedBall.measurableSet]

/-- Uniqueness of finite measures on `ℝ × ℝ` agreeing on all quadrants `Iic a ×ˢ Iic b` and on
`Set.univ`. -/
theorem measure_prod_ext_of_Iic {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hquad : ∀ a b : ℝ, μ (Set.Iic a ×ˢ Set.Iic b) = ν (Set.Iic a ×ˢ Set.Iic b))
    (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  let C : Set (Set (ℝ × ℝ)) := Set.image2 (· ×ˢ ·) (Set.range Set.Iic) (Set.range Set.Iic)
  have hPi : IsPiSystem C := by
    rintro _ ⟨_, ⟨a₁, rfl⟩, _, ⟨b₁, rfl⟩, rfl⟩ _ ⟨_, ⟨a₂, rfl⟩, _, ⟨b₂, rfl⟩, rfl⟩ _
    refine ⟨Set.Iic (min a₁ a₂), ⟨min a₁ a₂, rfl⟩, Set.Iic (min b₁ b₂), ⟨min b₁ b₂, rfl⟩, ?_⟩
    ext ⟨x, y⟩
    simp [le_min_iff]
  have hgen : (inferInstance : MeasurableSpace (ℝ × ℝ)) = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic,
          MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
        have hcov : Prod.fst ⁻¹' Set.Iic a =
            ⋃ n : ℕ, Set.Iic a ×ˢ Set.Iic (n : ℝ) := by
          ext ⟨x, y⟩
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_prod]
          exact ⟨fun hx ↦ let ⟨n, hn⟩ := exists_nat_ge y; ⟨n, hx, hn⟩, fun ⟨_, hx, _⟩ ↦ hx⟩
        rw [hcov]
        exact MeasurableSet.iUnion fun n ↦
          MeasurableSpace.measurableSet_generateFrom ⟨_, ⟨a, rfl⟩, _, ⟨n, rfl⟩, rfl⟩
      · rw [BorelSpace.measurable_eq (α := ℝ), borel_eq_generateFrom_Iic,
          MeasurableSpace.comap_generateFrom]
        refine MeasurableSpace.generateFrom_le ?_
        rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
        have hcov : Prod.snd ⁻¹' Set.Iic b =
            ⋃ n : ℕ, Set.Iic (n : ℝ) ×ˢ Set.Iic b := by
          ext ⟨x, y⟩
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_iUnion, Set.mem_prod]
          exact ⟨fun hy ↦ let ⟨n, hn⟩ := exists_nat_ge x; ⟨n, hn, hy⟩, fun ⟨_, _, hy⟩ ↦ hy⟩
        rw [hcov]
        exact MeasurableSet.iUnion fun n ↦
          MeasurableSpace.measurableSet_generateFrom ⟨_, ⟨n, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      exact measurableSet_Iic.prod measurableSet_Iic
  refine ext_of_generate_finite C hgen hPi ?_ huniv
  rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
  exact hquad a b

/-- Truncated 1-point finite-sample density on `[0, R]` for `√n · min_{k < n-1} dist(p, y_k)`. -/
noncomputable def rho1 (n : ℕ) (R r : ℝ) : ℝ :=
  if r ∈ Set.Icc (0 : ℝ) R then
    (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r) * (1 - Real.pi * r ^ 2 / (n : ℝ)) ^ (n - 2)
  else 0

theorem rho1_eq (n : ℕ) (R r : ℝ) :
    rho1 n R r = if r ∈ Set.Icc (0 : ℝ) R then
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r) * (1 - Real.pi * r ^ 2 / (n : ℝ)) ^ (n - 2)
    else 0 := by rw [rho1]

theorem rho1_nonneg {n : ℕ} {R : ℝ} (hn : Real.pi * R ^ 2 < n) (r : ℝ) :
    0 ≤ rho1 n R r := by
  rw [rho1_eq]
  split_ifs with hr
  · have hsub : 0 ≤ 1 - Real.pi * r ^ 2 / (n : ℝ) := by
      have hsq : r ^ 2 ≤ R ^ 2 := by nlinarith [hr.1, hr.2]
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
      rw [sub_nonneg, div_le_one hn_pos]
      nlinarith [Real.pi_pos]
    have : 0 ≤ r := hr.1
    positivity
  · exact le_rfl

theorem measurable_rho1 (n : ℕ) (R : ℝ) : Measurable (rho1 n R) := by
  unfold rho1
  refine Measurable.ite measurableSet_Icc ?_ measurable_const
  fun_prop

private theorem hasDerivAt_pow_lin (n k : ℕ) (c r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 - Real.pi * (t ^ 2 + c) / (n : ℝ)) ^ k)
      ((k : ℝ) * (1 - Real.pi * (r ^ 2 + c) / (n : ℝ)) ^ (k - 1) *
        (-(2 * Real.pi * r / (n : ℝ)))) r := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
    simpa [pow_one] using hasDerivAt_pow 2 r
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * (t ^ 2 + c) / (n : ℝ))
      (Real.pi * (2 * r) / (n : ℝ)) r :=
    ((hsq.add_const c).const_mul Real.pi).div_const (n : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.pi * (t ^ 2 + c) / (n : ℝ))
      (-(2 * Real.pi * r / (n : ℝ))) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub h1 using 1
    ring
  exact h2.pow k

private theorem lintegral_rho1_Iic {n : ℕ} (hn2 : 2 ≤ n) {R a : ℝ}
    (hRn : Real.pi * R ^ 2 < (n : ℝ)) (hb : 0 ≤ min a R) :
    ∫⁻ r in Set.Iic a, ENNReal.ofReal (rho1 n R r) =
      ENNReal.ofReal (1 - (1 - Real.pi * (min a R) ^ 2 / (n : ℝ)) ^ (n - 1)) := by
  set b := min a R
  have hbR : b ≤ R := min_le_right a R
  have hlint : ∫⁻ r in Set.Iic a, ENNReal.ofReal (rho1 n R r) =
      ∫⁻ r in Set.Ioc 0 b,
        ENNReal.ofReal ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r) *
          (1 - Real.pi * r ^ 2 / (n : ℝ)) ^ (n - 2)) := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    apply lintegral_congr_ae
    have h0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by rw [ae_iff]; simp
    filter_upwards [h0] with r hr0
    by_cases hmem : r ∈ Set.Ioc 0 b
    · have hra : r ∈ Set.Iic a := le_trans hmem.2 (min_le_left a R)
      have hrIcc : r ∈ Set.Icc (0 : ℝ) R := ⟨le_of_lt hmem.1, le_trans hmem.2 hbR⟩
      rw [Set.indicator_of_mem hra, Set.indicator_of_mem hmem, rho1_eq]
      simp only [hrIcc, ↓reduceIte]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hra : r ∈ Set.Iic a
      · rw [Set.indicator_of_mem hra, rho1_eq]
        split_ifs with hIcc
        · exfalso; exact hmem ⟨lt_of_le_of_ne hIcc.1 (Ne.symm hr0), le_min hra hIcc.2⟩
        · simp
      · rw [Set.indicator_of_notMem hra]
  rw [hlint]
  have hcont : Continuous (fun r : ℝ ↦
      (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r) *
        (1 - Real.pi * r ^ 2 / (n : ℝ)) ^ (n - 2)) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
      have hrIcc : r ∈ Set.Icc (0 : ℝ) R := ⟨le_of_lt hr.1, le_trans hr.2 hbR⟩
      simpa [rho1_eq, hrIcc] using rho1_nonneg hRn r)]
  rw [← intervalIntegral.integral_of_le hb]
  have hderiv : ∀ r : ℝ, HasDerivAt
      (fun t : ℝ ↦ -(1 - Real.pi * t ^ 2 / (n : ℝ)) ^ (n - 1))
      ((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r) *
        (1 - Real.pi * r ^ 2 / (n : ℝ)) ^ (n - 2)) r := by
    intro r
    have h := (hasDerivAt_pow_lin n (n - 1) 0 r).neg
    have hexp : n - 1 - 1 = n - 2 := by omega
    simp only [add_zero, hexp] at h
    exact h.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
    (hcont.intervalIntegrable 0 b)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    sub_zero, one_pow, sub_neg_eq_add]
  congr 1; ring

/-- Exact truncated 1-point finite-sample law on `[0, R]` for any interior point `p`. -/
theorem law_scaled_minDistTo_restrict {n : ℕ} (hn2 : 2 ≤ n) {R : ℝ} (hR0 : 0 ≤ R)
    (hRn : Real.pi * R ^ 2 < (n : ℝ)) {p : Plane}
    (hp : p ∈ innerSquare (R / Real.sqrt (n : ℝ))) :
    ((Measure.pi (fun _ : Fin (n - 1) ↦ uniformMeasure unitSquare)).map
        (fun y ↦ Real.sqrt (n : ℝ) * minDistTo p y)).restrict (Set.Iic R) =
      volume.withDensity (fun r ↦ ENNReal.ofReal (rho1 n R r)) := by
  have hProb : IsProbabilityMeasure (uniformMeasure unitSquare) :=
    isProbabilityMeasure_uniformMeasure_unitSquare
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  let U : (Fin (n - 1) → Plane) → ℝ := fun y ↦ Real.sqrt (n : ℝ) * minDistTo p y
  have hU_meas : Measurable U := measurable_const.mul (measurable_minDistTo_right p)
  change ((Measure.pi (fun _ : Fin (n - 1) ↦ uniformMeasure unitSquare)).map U).restrict
      (Set.Iic R) = _
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.restrict_apply measurableSet_Iic, Set.Iic_inter_Iic,
    Measure.map_apply hU_meas measurableSet_Iic, withDensity_apply _ measurableSet_Iic]
  by_cases hb : 0 ≤ min a R
  · rw [lintegral_rho1_Iic hn2 hRn hb]
    have hpre : U ⁻¹' Set.Iic (min a R) = { y | min a R < U y }ᶜ := by ext y; simp [not_lt]
    rw [hpre, prob_compl_eq_one_sub (measurableSet_lt measurable_const hU_meas)]
    have hset_gt : { y | min a R < U y } = { y | min a R / Real.sqrt (n : ℝ) < minDistTo p y } := by
      ext y; simp only [Set.mem_ofPred_eq, U, div_lt_iff₀' hsq_pos]
    rw [hset_gt, minDistTo_gt_measure (by omega : 1 ≤ n - 1)]
    have hball := uniformMeasure_closedBall_of_mem_innerSquare (div_nonneg hb (le_of_lt hsq_pos))
      hp (div_le_div_of_nonneg_right (min_le_right a R) (le_of_lt hsq_pos))
    have hsq_eq : Real.pi * (min a R / Real.sqrt (n : ℝ)) ^ 2 =
        Real.pi * (min a R) ^ 2 / (n : ℝ) := by
      rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
    have hfrac_le : Real.pi * (min a R) ^ 2 / (n : ℝ) ≤ 1 := by
      have hsq : (min a R) ^ 2 ≤ R ^ 2 := by nlinarith [min_le_right a R]
      rw [div_le_one hn_pos]; nlinarith [Real.pi_pos]
    have hsub_nn : 0 ≤ 1 - Real.pi * (min a R) ^ 2 / (n : ℝ) := sub_nonneg.mpr hfrac_le
    have h1 : (1 - uniformMeasure unitSquare
        (Metric.closedBall p (min a R / Real.sqrt (n : ℝ)))) ^ (n - 1) =
        ENNReal.ofReal ((1 - Real.pi * (min a R) ^ 2 / (n : ℝ)) ^ (n - 1)) := by
      rw [hball, hsq_eq, ENNReal.ofReal_pow hsub_nn,
        ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
    rw [h1, ENNReal.ofReal_sub 1 (pow_nonneg hsub_nn _), ENNReal.ofReal_one]
  · push Not at hb
    have hemp : U ⁻¹' Set.Iic (min a R) = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le, U]
      linarith [mul_nonneg (le_of_lt hsq_pos) (minDistTo_nonneg p y)]
    rw [hemp, measure_empty]
    have ha0 : a < 0 := by
      by_contra h; push Not at h; linarith [le_min h hR0]
    have hzero : ∀ r ∈ Set.Iic a, ENNReal.ofReal (rho1 n R r) = 0 := fun r hr ↦ by
      have : ¬ 0 ≤ r := by linarith [Set.mem_Iic.mp hr]
      simp [rho1_eq, this]
    rw [setLIntegral_congr_fun measurableSet_Iic hzero]; simp

/-- Truncated 2-point finite-sample joint density on `[0, R] × [0, R]` for well-separated pairs. -/
noncomputable def rho2 (n : ℕ) (R : ℝ) (z : ℝ × ℝ) : ℝ :=
  if z.1 ∈ Set.Icc (0 : ℝ) R ∧ z.2 ∈ Set.Icc (0 : ℝ) R then
    ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
      (2 * Real.pi * z.1) * (2 * Real.pi * z.2) *
      (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / (n : ℝ)) ^ (n - 4)
  else 0

theorem rho2_eq (n : ℕ) (R : ℝ) (z : ℝ × ℝ) :
    rho2 n R z = if z.1 ∈ Set.Icc (0 : ℝ) R ∧ z.2 ∈ Set.Icc (0 : ℝ) R then
      ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
        (2 * Real.pi * z.1) * (2 * Real.pi * z.2) *
        (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / (n : ℝ)) ^ (n - 4)
    else 0 := by rw [rho2]

theorem rho2_nonneg {n : ℕ} {R : ℝ} (hn : 2 * Real.pi * R ^ 2 < n) (z : ℝ × ℝ) :
    0 ≤ rho2 n R z := by
  rw [rho2_eq]
  split_ifs with hz
  · have hsub : 0 ≤ 1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / (n : ℝ) := by
      have h1 : z.1 ^ 2 ≤ R ^ 2 := by nlinarith [hz.1.1, hz.1.2]
      have h2 : z.2 ^ 2 ≤ R ^ 2 := by nlinarith [hz.2.1, hz.2.2]
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
      rw [sub_nonneg, div_le_one hn_pos]; nlinarith [Real.pi_pos]
    have hz1 : 0 ≤ z.1 := hz.1.1
    have hz2 : 0 ≤ z.2 := hz.2.1
    positivity
  · exact le_rfl

theorem measurable_rho2 (n : ℕ) (R : ℝ) : Measurable (rho2 n R) := by
  unfold rho2
  have hset : MeasurableSet { z : ℝ × ℝ | z.1 ∈ Set.Icc (0 : ℝ) R ∧ z.2 ∈ Set.Icc (0 : ℝ) R } :=
    (measurable_fst measurableSet_Icc).inter (measurable_snd measurableSet_Icc)
  refine Measurable.ite hset ?_ measurable_const
  fun_prop

private theorem double_integral_rho2_core {n : ℕ} (hn4 : 4 ≤ n) (a b : ℝ) :
    ∫ r₁ in (0 : ℝ)..a, ∫ r₂ in (0 : ℝ)..b,
      ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
        (2 * Real.pi * r₁) * (2 * Real.pi * r₂) *
        (1 - Real.pi * (r₁ ^ 2 + r₂ ^ 2) / (n : ℝ)) ^ (n - 4) =
      1 - (1 - Real.pi * a ^ 2 / (n : ℝ)) ^ (n - 2) -
        (1 - Real.pi * b ^ 2 / (n : ℝ)) ^ (n - 2) +
        (1 - Real.pi * (a ^ 2 + b ^ 2) / (n : ℝ)) ^ (n - 2) := by
  have hinner : ∀ r₁ : ℝ,
      ∫ r₂ in (0 : ℝ)..b,
        ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
          (2 * Real.pi * r₁) * (2 * Real.pi * r₂) *
          (1 - Real.pi * (r₁ ^ 2 + r₂ ^ 2) / (n : ℝ)) ^ (n - 4) =
        (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r₁) *
          ((1 - Real.pi * r₁ ^ 2 / (n : ℝ)) ^ (n - 3) -
            (1 - Real.pi * (r₁ ^ 2 + b ^ 2) / (n : ℝ)) ^ (n - 3)) := by
    intro r₁
    have hderiv : ∀ r₂ : ℝ, HasDerivAt
        (fun t : ℝ ↦ -((((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r₁) *
          (1 - Real.pi * (t ^ 2 + r₁ ^ 2) / (n : ℝ)) ^ (n - 3)))
        (((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
          (2 * Real.pi * r₁) * (2 * Real.pi * r₂) *
          (1 - Real.pi * (r₁ ^ 2 + r₂ ^ 2) / (n : ℝ)) ^ (n - 4)) r₂ := by
      intro r₂
      have h := ((hasDerivAt_pow_lin n (n - 3) (r₁ ^ 2) r₂).const_mul
        ((((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r₁))).neg
      have hexp : n - 3 - 1 = n - 4 := by omega
      rw [hexp] at h
      convert h using 1
      ring
    have hcont : Continuous (fun r₂ : ℝ ↦
        ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
          (2 * Real.pi * r₁) * (2 * Real.pi * r₂) *
          (1 - Real.pi * (r₁ ^ 2 + r₂ ^ 2) / (n : ℝ)) ^ (n - 4)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r₂ _ ↦ hderiv r₂)
      (hcont.intervalIntegrable 0 b)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    ring
  simp_rw [hinner]
  have hderiv_outer : ∀ r₁ : ℝ, HasDerivAt
      (fun t : ℝ ↦ (1 - Real.pi * (t ^ 2 + b ^ 2) / (n : ℝ)) ^ (n - 2) -
        (1 - Real.pi * (t ^ 2 + 0) / (n : ℝ)) ^ (n - 2))
      ((((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r₁) *
        ((1 - Real.pi * r₁ ^ 2 / (n : ℝ)) ^ (n - 3) -
          (1 - Real.pi * (r₁ ^ 2 + b ^ 2) / (n : ℝ)) ^ (n - 3))) r₁ := by
    intro r₁
    have h := (hasDerivAt_pow_lin n (n - 2) (b ^ 2) r₁).fun_sub (hasDerivAt_pow_lin n (n - 2) 0 r₁)
    have hexp : n - 2 - 1 = n - 3 := by omega
    rw [hexp] at h
    exact h.congr_deriv (by ring)
  have hcont_outer : Continuous (fun r₁ : ℝ ↦
      (((n - 2 : ℕ) : ℝ) / (n : ℝ)) * (2 * Real.pi * r₁) *
        ((1 - Real.pi * r₁ ^ 2 / (n : ℝ)) ^ (n - 3) -
          (1 - Real.pi * (r₁ ^ 2 + b ^ 2) / (n : ℝ)) ^ (n - 3))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r₁ _ ↦ hderiv_outer r₁)
    (hcont_outer.intervalIntegrable 0 a)]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, add_zero,
    mul_zero, zero_div, sub_zero, one_pow]
  ring

private theorem lintegral_rho2_quad {n : ℕ} (hn4 : 4 ≤ n) {R a b : ℝ}
    (hRn : 2 * Real.pi * R ^ 2 < (n : ℝ)) (ha' : 0 ≤ min a R) (hb' : 0 ≤ min b R) :
    ∫⁻ z in Set.Iic a ×ˢ Set.Iic b, ENNReal.ofReal (rho2 n R z) =
      ENNReal.ofReal (1 - (1 - Real.pi * (min a R) ^ 2 / (n : ℝ)) ^ (n - 2) -
        (1 - Real.pi * (min b R) ^ 2 / (n : ℝ)) ^ (n - 2) +
        (1 - Real.pi * ((min a R) ^ 2 + (min b R) ^ 2) / (n : ℝ)) ^ (n - 2)) := by
  set a' := min a R
  set b' := min b R
  have ha'R : a' ≤ R := min_le_right a R
  have hb'R : b' ≤ R := min_le_right b R
  have hlint : ∫⁻ z in Set.Iic a ×ˢ Set.Iic b, ENNReal.ofReal (rho2 n R z) =
      ∫⁻ z in Set.Ioc 0 a' ×ˢ Set.Ioc 0 b',
        ENNReal.ofReal (((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
          (2 * Real.pi * z.1) * (2 * Real.pi * z.2) *
          (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / (n : ℝ)) ^ (n - 4)) := by
    rw [← lintegral_indicator (measurableSet_Iic.prod measurableSet_Iic),
      ← lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioc)]
    apply lintegral_congr_ae
    have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by rw [ae_iff]; simp
    have h1 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), z.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae h0
    have h2 : ∀ᵐ z : ℝ × ℝ ∂(volume.prod volume), z.2 ≠ 0 :=
      Measure.quasiMeasurePreserving_snd.ae h0
    filter_upwards [h1, h2] with z hz1 hz2
    by_cases hmem : z ∈ Set.Ioc 0 a' ×ˢ Set.Ioc 0 b'
    · have hz_ab : z ∈ Set.Iic a ×ˢ Set.Iic b :=
        ⟨le_trans hmem.1.2 (min_le_left a R), le_trans hmem.2.2 (min_le_left b R)⟩
      have hz_RR : z.1 ∈ Set.Icc (0 : ℝ) R ∧ z.2 ∈ Set.Icc (0 : ℝ) R :=
        ⟨⟨le_of_lt hmem.1.1, le_trans hmem.1.2 ha'R⟩, ⟨le_of_lt hmem.2.1, le_trans hmem.2.2 hb'R⟩⟩
      rw [Set.indicator_of_mem hz_ab, Set.indicator_of_mem hmem, rho2_eq]
      simp only [hz_RR, and_self, ↓reduceIte]
    · rw [Set.indicator_of_notMem hmem]
      by_cases hz_ab : z ∈ Set.Iic a ×ˢ Set.Iic b
      · rw [Set.indicator_of_mem hz_ab, rho2_eq]
        split_ifs with hIcc
        · exfalso
          exact hmem ⟨⟨lt_of_le_of_ne hIcc.1.1 (Ne.symm hz1), le_min hz_ab.1 hIcc.1.2⟩,
            ⟨lt_of_le_of_ne hIcc.2.1 (Ne.symm hz2), le_min hz_ab.2 hIcc.2.2⟩⟩
        · simp
      · rw [Set.indicator_of_notMem hz_ab]
  rw [hlint]
  have hcont : Continuous (fun z : ℝ × ℝ ↦
      ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
        (2 * Real.pi * z.1) * (2 * Real.pi * z.2) *
        (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / (n : ℝ)) ^ (n - 4)) := by fun_prop
  have hint : IntegrableOn (fun z : ℝ × ℝ ↦
      ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
        (2 * Real.pi * z.1) * (2 * Real.pi * z.2) *
        (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / (n : ℝ)) ^ (n - 4))
      (Set.Ioc 0 a' ×ˢ Set.Ioc 0 b') volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun z hz ↦ by
      have hz_in : z.1 ∈ Set.Icc (0 : ℝ) R ∧ z.2 ∈ Set.Icc (0 : ℝ) R :=
        ⟨⟨le_of_lt hz.1.1, le_trans hz.1.2 ha'R⟩, ⟨le_of_lt hz.2.1, le_trans hz.2.2 hb'R⟩⟩
      simpa [rho2_eq, hz_in] using rho2_nonneg hRn z)]
  have hint_prod : Integrable (fun z : ℝ × ℝ ↦
      ((((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) *
        (2 * Real.pi * z.1) * (2 * Real.pi * z.2) *
        (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / (n : ℝ)) ^ (n - 4))
      ((volume.restrict (Set.Ioc 0 a')).prod (volume.restrict (Set.Ioc 0 b'))) := by
    rwa [Measure.prod_restrict]
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    ← Measure.prod_restrict, integral_prod _ hint_prod]
  simp_rw [← intervalIntegral.integral_of_le hb', ← intervalIntegral.integral_of_le ha']
  rw [double_integral_rho2_core hn4 a' b']

/-- Exact truncated 2-point finite-sample joint law on `[0, R]²` for well-separated interior pairs.
-/
theorem law_scaled_pair_minDistTo_restrict {n : ℕ} (hn4 : 4 ≤ n) {R : ℝ} (hR0 : 0 ≤ R)
    (hRn : 2 * Real.pi * R ^ 2 < (n : ℝ)) {p₀ p₁ : Plane}
    (hp₀ : p₀ ∈ innerSquare (R / Real.sqrt (n : ℝ)))
    (hp₁ : p₁ ∈ innerSquare (R / Real.sqrt (n : ℝ)))
    (hsep : 2 * R / Real.sqrt (n : ℝ) < dist p₀ p₁) :
    ((Measure.pi (fun _ : Fin (n - 2) ↦ uniformMeasure unitSquare)).map
        (fun y ↦ (Real.sqrt (n : ℝ) * minDistTo p₀ y,
          Real.sqrt (n : ℝ) * minDistTo p₁ y))).restrict (Set.Iic R ×ˢ Set.Iic R) =
      volume.withDensity (fun z ↦ ENNReal.ofReal (rho2 n R z)) := by
  set ν := uniformMeasure unitSquare
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  set μ := Measure.pi (fun _ : Fin (n - 2) ↦ ν)
  set U : (Fin (n - 2) → Plane) → ℝ × ℝ :=
    fun y ↦ (Real.sqrt (n : ℝ) * minDistTo p₀ y, Real.sqrt (n : ℝ) * minDistTo p₁ y)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hU0_meas : Measurable (fun y : Fin (n - 2) → Plane ↦ Real.sqrt (n : ℝ) * minDistTo p₀ y) :=
    measurable_const.mul (measurable_minDistTo_right p₀)
  have hU1_meas : Measurable (fun y : Fin (n - 2) → Plane ↦ Real.sqrt (n : ℝ) * minDistTo p₁ y) :=
    measurable_const.mul (measurable_minDistTo_right p₁)
  have hU_meas : Measurable U := hU0_meas.prodMk hU1_meas
  have hquad_eval : ∀ a b : ℝ,
      ((μ.map U).restrict (Set.Iic R ×ˢ Set.Iic R)) (Set.Iic a ×ˢ Set.Iic b) =
        (volume.withDensity (fun z ↦ ENNReal.ofReal (rho2 n R z))) (Set.Iic a ×ˢ Set.Iic b) := by
    intro a b
    rw [Measure.restrict_apply (measurableSet_Iic.prod measurableSet_Iic), Set.prod_inter_prod,
      Set.Iic_inter_Iic, Set.Iic_inter_Iic,
      Measure.map_apply hU_meas (measurableSet_Iic.prod measurableSet_Iic),
      withDensity_apply _ (measurableSet_Iic.prod measurableSet_Iic)]
    by_cases hab : 0 ≤ min a R ∧ 0 ≤ min b R
    · obtain ⟨ha', hb'⟩ := hab
      rw [lintegral_rho2_quad hn4 hRn ha' hb']
      let A : Set (Fin (n - 2) → Plane) := { y | min a R < Real.sqrt (n : ℝ) * minDistTo p₀ y }
      let B : Set (Fin (n - 2) → Plane) := { y | min b R < Real.sqrt (n : ℝ) * minDistTo p₁ y }
      have hmA : MeasurableSet A := measurableSet_lt measurable_const hU0_meas
      have hmB : MeasurableSet B := measurableSet_lt measurable_const hU1_meas
      have hpre : U ⁻¹' (Set.Iic (min a R) ×ˢ Set.Iic (min b R)) = (A ∪ B)ᶜ := by
        ext y; simp [A, B, U, not_or, not_lt]
      rw [hpre, prob_compl_eq_one_sub (hmA.union hmB)]
      have hball0 : ν (Metric.closedBall p₀ (min a R / Real.sqrt (n : ℝ))) =
          ENNReal.ofReal (Real.pi * (min a R) ^ 2 / (n : ℝ)) := by
        rw [uniformMeasure_closedBall_of_mem_innerSquare (div_nonneg ha' (le_of_lt hsq_pos))
          hp₀ (div_le_div_of_nonneg_right (min_le_right a R) (le_of_lt hsq_pos)),
          div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        congr 1; ring
      have hball1 : ν (Metric.closedBall p₁ (min b R / Real.sqrt (n : ℝ))) =
          ENNReal.ofReal (Real.pi * (min b R) ^ 2 / (n : ℝ)) := by
        rw [uniformMeasure_closedBall_of_mem_innerSquare (div_nonneg hb' (le_of_lt hsq_pos))
          hp₁ (div_le_div_of_nonneg_right (min_le_right b R) (le_of_lt hsq_pos)),
          div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        congr 1; ring
      have hdisj : Disjoint (Metric.closedBall p₀ (min a R / Real.sqrt (n : ℝ)))
          (Metric.closedBall p₁ (min b R / Real.sqrt (n : ℝ))) := by
        rw [Set.disjoint_left]
        intro q hq0 hq1
        rw [Metric.mem_closedBall] at hq0 hq1
        have htri := dist_triangle p₀ q p₁
        rw [dist_comm p₀ q] at htri
        have hle : dist p₀ p₁ ≤ (min a R + min b R) / Real.sqrt (n : ℝ) := by rw [add_div]; linarith
        have hab_le : (min a R + min b R) / Real.sqrt (n : ℝ) ≤ 2 * R / Real.sqrt (n : ℝ) :=
          div_le_div_of_nonneg_right (by linarith [min_le_right a R, min_le_right b R])
            (le_of_lt hsq_pos)
        linarith
      have hsqA : (min a R) ^ 2 ≤ R ^ 2 := by nlinarith [min_le_right a R]
      have hsqB : (min b R) ^ 2 ≤ R ^ 2 := by nlinarith [min_le_right b R]
      have hleA : Real.pi * (min a R) ^ 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith [Real.pi_pos]
      have hleB : Real.pi * (min b R) ^ 2 / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith [Real.pi_pos]
      have hleAB : Real.pi * ((min a R) ^ 2 + (min b R) ^ 2) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith [Real.pi_pos]
      have hA_meas : μ A = ENNReal.ofReal ((1 - Real.pi * (min a R) ^ 2 / (n : ℝ)) ^ (n - 2)) := by
        have hsetA : A = { y | min a R / Real.sqrt (n : ℝ) < minDistTo p₀ y } := by
          ext y; simp only [Set.mem_ofPred_eq, A, div_lt_iff₀' hsq_pos]
        rw [hsetA, minDistTo_gt_measure (by omega : 1 ≤ n - 2), hball0,
          ENNReal.ofReal_pow (sub_nonneg.mpr hleA),
          ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
      have hB_meas : μ B = ENNReal.ofReal ((1 - Real.pi * (min b R) ^ 2 / (n : ℝ)) ^ (n - 2)) := by
        have hsetB : B = { y | min b R / Real.sqrt (n : ℝ) < minDistTo p₁ y } := by
          ext y; simp only [Set.mem_ofPred_eq, B, div_lt_iff₀' hsq_pos]
        rw [hsetB, minDistTo_gt_measure (by omega : 1 ≤ n - 2), hball1,
          ENNReal.ofReal_pow (sub_nonneg.mpr hleB),
          ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
      have hAB_meas : μ (A ∩ B) =
          ENNReal.ofReal ((1 - Real.pi * ((min a R) ^ 2 + (min b R) ^ 2) / (n : ℝ)) ^ (n - 2)) := by
        have hm_ne : (Finset.univ : Finset (Fin (n - 2))).Nonempty :=
          ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        have hsetAB : A ∩ B = Set.univ.pi (fun _ : Fin (n - 2) ↦
            (Metric.closedBall p₀ (min a R / Real.sqrt (n : ℝ)) ∪
              Metric.closedBall p₁ (min b R / Real.sqrt (n : ℝ)))ᶜ) := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, A, B, minDistTo, hm_ne, ↓reduceDIte,
            Set.mem_pi, Set.mem_univ, Set.mem_compl_iff, Set.mem_union, Metric.mem_closedBall,
            not_or, not_le, forall_const]
          rw [← div_lt_iff₀' hsq_pos, ← div_lt_iff₀' hsq_pos, Finset.lt_inf'_iff,
            Finset.lt_inf'_iff]
          simp only [Finset.mem_univ, forall_const, dist_comm]
          exact forall_and.symm
        rw [hsetAB, Measure.pi_pi]
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [prob_compl_eq_one_sub
          (Metric.isClosed_closedBall.measurableSet.union Metric.isClosed_closedBall.measurableSet),
          measure_union hdisj Metric.isClosed_closedBall.measurableSet, hball0, hball1,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have hadd : Real.pi * (min a R) ^ 2 / (n : ℝ) + Real.pi * (min b R) ^ 2 / (n : ℝ) =
            Real.pi * ((min a R) ^ 2 + (min b R) ^ 2) / (n : ℝ) := by ring
        rw [hadd, ENNReal.ofReal_pow (sub_nonneg.mpr hleAB),
          ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one]
      have hincR := congrArg ENNReal.toReal (measure_union_add_inter (μ := μ) A hmB)
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        hA_meas, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hleA) _),
        hB_meas, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hleB) _),
        hAB_meas, ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hleAB) _)] at hincR
      have hreal : (1 - μ (A ∪ B)).toReal =
          1 - (1 - Real.pi * (min a R) ^ 2 / (n : ℝ)) ^ (n - 2) -
            (1 - Real.pi * (min b R) ^ 2 / (n : ℝ)) ^ (n - 2) +
            (1 - Real.pi * ((min a R) ^ 2 + (min b R) ^ 2) / (n : ℝ)) ^ (n - 2) := by
        rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one]
        linarith
      rw [← hreal, ENNReal.ofReal_toReal (ENNReal.sub_ne_top ENNReal.one_ne_top)]
    · have hor : min a R < 0 ∨ min b R < 0 :=
        (not_and_or.mp hab).imp lt_of_not_ge lt_of_not_ge
      have hemp : U ⁻¹' (Set.Iic (min a R) ×ˢ Set.Iic (min b R)) = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_prod, Set.mem_Iic, Set.mem_empty_iff_false,
          iff_false, U]
        rintro ⟨h1, h2⟩
        rcases hor with ha' | hb' <;>
          linarith [mul_nonneg (le_of_lt hsq_pos) (minDistTo_nonneg p₀ y),
            mul_nonneg (le_of_lt hsq_pos) (minDistTo_nonneg p₁ y)]
      rw [hemp, measure_empty]
      have hzero : ∀ z ∈ Set.Iic a ×ˢ Set.Iic b, ENNReal.ofReal (rho2 n R z) = 0 := fun z hz ↦ by
        have hnot : ¬ (z.1 ∈ Set.Icc (0 : ℝ) R ∧ z.2 ∈ Set.Icc (0 : ℝ) R) := by
          rintro ⟨h1, h2⟩
          rcases hor with ha' | hb'
          · have : a < 0 := by by_contra h; push Not at h; linarith [le_min h hR0]
            linarith [Set.mem_Iic.mp hz.1, h1.1]
          · have : b < 0 := by by_contra h; push Not at h; linarith [le_min h hR0]
            linarith [Set.mem_Iic.mp hz.2, h2.1]
        simp only [rho2_eq, hnot, ↓reduceIte, ENNReal.ofReal_zero]
      rw [setLIntegral_congr_fun (measurableSet_Iic.prod measurableSet_Iic) hzero]; simp
  refine measure_prod_ext_of_Iic hquad_eval ?_
  have huniv : (⋃ k : ℕ, Set.Iic (k : ℝ) ×ˢ Set.Iic (k : ℝ)) = Set.univ := by
    ext ⟨x, y⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_Iic, Set.mem_univ, iff_true]
    obtain ⟨k, hk⟩ := exists_nat_ge (max x y)
    exact ⟨k, le_trans (le_max_left x y) hk, le_trans (le_max_right x y) hk⟩
  have hmono : Monotone (fun k : ℕ ↦ Set.Iic (k : ℝ) ×ˢ Set.Iic (k : ℝ)) := fun _ _ hij ↦
    Set.prod_mono (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hij))
      (Set.Iic_subset_Iic.mpr (Nat.cast_le.mpr hij))
  have hlim1 := tendsto_measure_iUnion_atTop (μ :=
    (μ.map U).restrict (Set.Iic R ×ˢ Set.Iic R)) hmono
  have hlim2 := tendsto_measure_iUnion_atTop
    (μ := volume.withDensity (fun z ↦ ENNReal.ofReal (rho2 n R z))) hmono
  rw [huniv] at hlim1 hlim2
  exact tendsto_nhds_unique (hlim1.congr fun k : ℕ ↦ hquad_eval (k : ℝ) (k : ℝ)) hlim2

/-- Standard limit `(1 - c / n)^(n - k) → exp(-c)` as `n → ∞`. -/
theorem tendsto_one_sub_div_pow_sub (c : ℝ) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ (n - k)) atTop (𝓝 (Real.exp (-c))) := by
  have hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * Real.log (1 - c / (n : ℝ))) atTop (𝓝 (-c)) := by
    by_cases hc : c = 0
    · subst hc; simp
    · have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
      rw [hasDerivAt_iff_tendsto_slope] at hd
      have hseq : Tendsto (fun n : ℕ ↦ -c / (n : ℝ)) atTop (𝓝[≠] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa using tendsto_const_div_atTop_nhds_zero_nat (-c), ?_⟩
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        exact div_ne_zero (neg_ne_zero.mpr hc) hn0
      have hcomp := (hd.comp (tendsto_nhdsWithin_iff.mpr ⟨by
        have h0 : Tendsto (fun n : ℕ ↦ 1 + (-c / (n : ℝ))) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (-c))
        simpa using h0, by
        filter_upwards [eventually_ge_atTop 1] with n hn
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        have hne0 : -c / (n : ℝ) ≠ 0 := div_ne_zero (neg_ne_zero.mpr hc) hn0
        intro heq1
        exact hne0 (by linarith)⟩)).const_mul (-c)
      rw [mul_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℝ) ≠ 0 := by positivity
      simp only [Function.comp_apply, slope_def_field, Real.log_one, sub_zero, add_sub_cancel_left]
      have h1 : 1 + -c / (n : ℝ) = 1 - c / (n : ℝ) := by ring
      rw [h1]
      field_simp [hn0, hc]
  have h1 : Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ n) atTop (𝓝 (Real.exp (-c))) := by
    refine (Real.continuous_exp.tendsto (-c) |>.comp hlog).congr' ?_
    filter_upwards [eventually_ge_atTop (⌈|c| + 1⌉₊)] with n hn
    have hnc : |c| + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg c]
    have hpos : 0 < 1 - c / (n : ℝ) := by
      have : c / (n : ℝ) < 1 := by rw [div_lt_one hn_pos]; linarith [le_abs_self c]
      linarith
    simp only [Function.comp_apply]
    rw [← Real.log_pow, Real.exp_log (pow_pos hpos n)]
  have h2 : Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ k) atTop (𝓝 1) := by
    have hsub : Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat c)
    simpa using hsub.pow k
  have hdiv' : Tendsto (fun n : ℕ ↦ (1 - c / (n : ℝ)) ^ n / (1 - c / (n : ℝ)) ^ k) atTop
      (𝓝 (Real.exp (-c) / 1)) := h1.div h2 one_ne_zero
  rw [div_one] at hdiv'
  refine hdiv'.congr' ?_
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (⌈|c| + 1⌉₊)] with n hnk hn2
  have hnc : |c| + 1 ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (Nat.cast_le.mpr hn2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [abs_nonneg c]
  have hne : 1 - c / (n : ℝ) ≠ 0 := by
    have : c / (n : ℝ) < 1 := by rw [div_lt_one hn_pos]; linarith [le_abs_self c]
    linarith
  rw [div_eq_mul_inv, ← pow_sub₀ _ hne hnk]

theorem tendsto_rho1_integral {φ : ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hφ0 : ∀ r, 0 ≤ φ r) (hφM : ∀ r, φ r ≤ M) {R : ℝ} (hR0 : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦ ∫ r, φ r * rho1 n R r) atTop
      (𝓝 (∫ r in Set.Icc (0 : ℝ) R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))) := by
  set N₀ := ⌈Real.pi * R ^ 2 + 2⌉₊
  have hM0 : 0 ≤ M := le_trans (hφ0 0) (hφM 0)
  rw [← tendsto_add_atTop_iff_nat N₀]
  have hlim : Tendsto
      (fun k : ℕ ↦ ∫ r in Set.Icc (0 : ℝ) R, φ r * rho1 (k + N₀) R r) atTop
      (𝓝 (∫ r in Set.Icc (0 : ℝ) R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M * (2 * Real.pi * R))
      (fun k ↦ (hφ.mul (measurable_rho1 (k + N₀) R)).aestronglyMeasurable)
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) ?_ ?_
    · intro k
      have hRn : Real.pi * R ^ 2 < ((k + N₀ : ℕ) : ℝ) := by
        have h1 : Real.pi * R ^ 2 + 2 ≤ (N₀ : ℝ) := Nat.le_ceil _
        have h2 : (N₀ : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ k
        linarith
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have hrho_nn : 0 ≤ rho1 (k + N₀) R r := rho1_nonneg hRn r
      rw [Real.norm_of_nonneg (mul_nonneg (hφ0 r) hrho_nn)]
      have hrho_le : rho1 (k + N₀) R r ≤ 2 * Real.pi * R := by
        rw [rho1_eq]
        simp only [hr, ↓reduceIte]
        have hn_pos : (0 : ℝ) < ((k + N₀ : ℕ) : ℝ) := lt_of_le_of_lt (by positivity) hRn
        have hfrac1 : (((k + N₀ - 1 : ℕ) : ℝ)) / ((k + N₀ : ℕ) : ℝ) ≤ 1 := by
          rw [div_le_one hn_pos]; exact_mod_cast Nat.sub_le (k + N₀) 1
        have harg_nn : 0 ≤ 1 - Real.pi * r ^ 2 / ((k + N₀ : ℕ) : ℝ) := by
          have hsq : r ^ 2 ≤ R ^ 2 := by nlinarith [hr.1, hr.2]
          rw [sub_nonneg, div_le_one hn_pos]; nlinarith [Real.pi_pos]
        have harg_le : 1 - Real.pi * r ^ 2 / ((k + N₀ : ℕ) : ℝ) ≤ 1 := by
          have hpos : 0 ≤ Real.pi * r ^ 2 / ((k + N₀ : ℕ) : ℝ) := by positivity
          linarith
        have hpow_le : (1 - Real.pi * r ^ 2 / ((k + N₀ : ℕ) : ℝ)) ^ (k + N₀ - 2) ≤ 1 :=
          pow_le_one₀ harg_nn harg_le
        have h1 : (((k + N₀ - 1 : ℕ) : ℝ) / ((k + N₀ : ℕ) : ℝ)) * (2 * Real.pi * r) ≤
            2 * Real.pi * R := by
          calc _ ≤ 1 * (2 * Real.pi * r) :=
                mul_le_mul_of_nonneg_right hfrac1 (by have := hr.1; positivity)
            _ ≤ 2 * Real.pi * R := by nlinarith [Real.pi_pos, hr.2]
        calc _ ≤ (2 * Real.pi * R) * 1 :=
              mul_le_mul h1 hpow_le (pow_nonneg harg_nn _) (by positivity)
          _ = 2 * Real.pi * R := mul_one _
      exact mul_le_mul (hφM r) hrho_le hrho_nn hM0
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have heq : (fun k : ℕ ↦ φ r * rho1 (k + N₀) R r) = fun k : ℕ ↦
          φ r * ((((k + N₀ - 1 : ℕ) : ℝ) / ((k + N₀ : ℕ) : ℝ)) * (2 * Real.pi * r) *
            (1 - Real.pi * r ^ 2 / ((k + N₀ : ℕ) : ℝ)) ^ (k + N₀ - 2)) := by
        ext k; rw [rho1_eq]; simp only [hr, ↓reduceIte]
      rw [heq]
      have hfrac : Tendsto (fun n : ℕ ↦ ((n - 1 : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        rw [Nat.cast_sub hn, Nat.cast_one]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      have hfrac' := (tendsto_add_atTop_iff_nat N₀).mpr hfrac
      have hpow' := (tendsto_add_atTop_iff_nat N₀).mpr
        (tendsto_one_sub_div_pow_sub (Real.pi * r ^ 2) 2)
      have hprod := ((hfrac'.mul_const (2 * Real.pi * r)).mul hpow').const_mul (φ r)
      simpa [neg_mul] using hprod
  refine hlim.congr fun k ↦ ?_
  rw [← integral_indicator measurableSet_Icc]
  congr 1; ext r
  by_cases hr : r ∈ Set.Icc (0 : ℝ) R
  · rw [Set.indicator_of_mem hr]
  · rw [Set.indicator_of_notMem hr, rho1_eq]
    simp only [hr, ↓reduceIte, mul_zero]

theorem tendsto_rho2_integral {φ : ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hφ0 : ∀ r, 0 ≤ φ r) (hφM : ∀ r, φ r ≤ M) {R : ℝ} (hR0 : 0 ≤ R) :
    Tendsto (fun n : ℕ ↦ ∫ z : ℝ × ℝ, (φ z.1 * φ z.2) * rho2 n R z) atTop
      (𝓝 ((∫ r in Set.Icc (0 : ℝ) R,
        φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) ^ 2)) := by
  set N₀ := ⌈2 * Real.pi * R ^ 2 + 4⌉₊
  have hM0 : 0 ≤ M := le_trans (hφ0 0) (hφM 0)
  let S : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) R ×ˢ Set.Icc (0 : ℝ) R
  have hmS : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  rw [← tendsto_add_atTop_iff_nat N₀]
  have hlim : Tendsto
      (fun k : ℕ ↦ ∫ z in S, (φ z.1 * φ z.2) * rho2 (k + N₀) R z) atTop
      (𝓝 (∫ z in S,
        (φ z.1 * (2 * Real.pi * z.1 * Real.exp (-Real.pi * z.1 ^ 2))) *
        (φ z.2 * (2 * Real.pi * z.2 * Real.exp (-Real.pi * z.2 ^ 2))))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ ↦ M ^ 2 * (2 * Real.pi * R) ^ 2)
      (fun k ↦ (((hφ.comp measurable_fst).mul (hφ.comp measurable_snd)).mul
        (measurable_rho2 (k + N₀) R)).aestronglyMeasurable)
      (integrableOn_const (hs := by
        rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, Measure.prod_prod]
        exact (ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top).ne)) ?_ ?_
    · intro k
      have hRn : 2 * Real.pi * R ^ 2 < ((k + N₀ : ℕ) : ℝ) := by
        have h1 : 2 * Real.pi * R ^ 2 + 4 ≤ (N₀ : ℝ) := Nat.le_ceil _
        have h2 : (N₀ : ℝ) ≤ ((k + N₀ : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N₀ k
        linarith
      filter_upwards [ae_restrict_mem hmS] with z hz
      have hrho_nn : 0 ≤ rho2 (k + N₀) R z := rho2_nonneg hRn z
      have hφ_nn : 0 ≤ φ z.1 * φ z.2 := mul_nonneg (hφ0 z.1) (hφ0 z.2)
      rw [Real.norm_of_nonneg (mul_nonneg hφ_nn hrho_nn)]
      have hφ_le : φ z.1 * φ z.2 ≤ M ^ 2 := by
        rw [sq]; exact mul_le_mul (hφM z.1) (hφM z.2) (hφ0 z.2) hM0
      have hrho_le : rho2 (k + N₀) R z ≤ (2 * Real.pi * R) ^ 2 := by
        rw [rho2_eq]
        simp only [hz.1, hz.2, and_self, ↓reduceIte]
        have hn_pos : (0 : ℝ) < ((k + N₀ : ℕ) : ℝ) := lt_of_le_of_lt (by positivity) hRn
        have hfrac : ((((k + N₀ - 2 : ℕ) : ℝ) * ((k + N₀ - 3 : ℕ) : ℝ))) /
            (((k + N₀ : ℕ) : ℝ) ^ 2) ≤ 1 := by
          rw [div_le_one (sq_pos_of_pos hn_pos), sq]
          exact mul_le_mul (by exact_mod_cast Nat.sub_le (k + N₀) 2)
            (by exact_mod_cast Nat.sub_le (k + N₀) 3) (Nat.cast_nonneg _) (le_of_lt hn_pos)
        have harg_nn : 0 ≤ 1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / ((k + N₀ : ℕ) : ℝ) := by
          have h1 : z.1 ^ 2 ≤ R ^ 2 := by nlinarith [hz.1.1, hz.1.2]
          have h2 : z.2 ^ 2 ≤ R ^ 2 := by nlinarith [hz.2.1, hz.2.2]
          rw [sub_nonneg, div_le_one hn_pos]; nlinarith [Real.pi_pos]
        have harg_le : 1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / ((k + N₀ : ℕ) : ℝ) ≤ 1 := by
          have hpos : 0 ≤ Real.pi * (z.1 ^ 2 + z.2 ^ 2) / ((k + N₀ : ℕ) : ℝ) := by positivity
          linarith
        have hpow_le : (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / ((k + N₀ : ℕ) : ℝ)) ^
            (k + N₀ - 4) ≤ 1 := pow_le_one₀ harg_nn harg_le
        have h01 : 0 ≤ 2 * Real.pi * z.1 := by have := hz.1.1; positivity
        have h02 : 0 ≤ 2 * Real.pi * z.2 := by have := hz.2.1; positivity
        have hstep1 : ((((k + N₀ - 2 : ℕ) : ℝ) * ((k + N₀ - 3 : ℕ) : ℝ)) /
            (((k + N₀ : ℕ) : ℝ) ^ 2)) * (2 * Real.pi * z.1) ≤ 2 * Real.pi * R := by
          calc _ ≤ 1 * (2 * Real.pi * z.1) := mul_le_mul_of_nonneg_right hfrac h01
            _ ≤ 2 * Real.pi * R := by nlinarith [Real.pi_pos, hz.1.2]
        have hprod_le : ((((k + N₀ - 2 : ℕ) : ℝ) * ((k + N₀ - 3 : ℕ) : ℝ)) /
            (((k + N₀ : ℕ) : ℝ) ^ 2)) * (2 * Real.pi * z.1) * (2 * Real.pi * z.2) ≤
            (2 * Real.pi * R) ^ 2 := by
          calc _ ≤ (2 * Real.pi * R) * (2 * Real.pi * R) :=
                mul_le_mul hstep1 (by nlinarith [Real.pi_pos, hz.2.2]) h02 (by positivity)
            _ = (2 * Real.pi * R) ^ 2 := (sq _).symm
        calc _ ≤ (2 * Real.pi * R) ^ 2 * 1 :=
              mul_le_mul hprod_le hpow_le (pow_nonneg harg_nn _) (by positivity)
          _ = (2 * Real.pi * R) ^ 2 := mul_one _
      exact mul_le_mul hφ_le hrho_le hrho_nn (sq_nonneg M)
    · filter_upwards [ae_restrict_mem hmS] with z hz
      have heq : (fun k : ℕ ↦ (φ z.1 * φ z.2) * rho2 (k + N₀) R z) = fun k : ℕ ↦
          (φ z.1 * φ z.2) *
            (((((k + N₀ - 2 : ℕ) : ℝ) * ((k + N₀ - 3 : ℕ) : ℝ)) / (((k + N₀ : ℕ) : ℝ) ^ 2)) *
              (2 * Real.pi * z.1) * (2 * Real.pi * z.2) *
              (1 - Real.pi * (z.1 ^ 2 + z.2 ^ 2) / ((k + N₀ : ℕ) : ℝ)) ^ (k + N₀ - 4)) := by
        ext k; rw [rho2_eq]; simp only [hz.1, hz.2, and_self, ↓reduceIte]
      rw [heq]
      have hfr : ∀ j : ℕ, Tendsto (fun n : ℕ ↦ ((n - j : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
        intro j
        have h0 : Tendsto (fun n : ℕ ↦ 1 - (j : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
          simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (j : ℝ))
        refine h0.congr' ?_
        filter_upwards [eventually_ge_atTop (max j 1)] with n hn
        have hnj : j ≤ n := le_trans (le_max_left j 1) hn
        have hn1 : 1 ≤ n := le_trans (le_max_right j 1) hn
        rw [Nat.cast_sub hnj]
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]
      have hfrac2 : Tendsto
          (fun n : ℕ ↦ (((n - 2 : ℕ) : ℝ) * ((n - 3 : ℕ) : ℝ)) / ((n : ℝ) ^ 2)) atTop (𝓝 1) := by
        have := (hfr 2).mul (hfr 3)
        rw [mul_one] at this
        exact this.congr fun n ↦ by ring
      have hfrac2' := (tendsto_add_atTop_iff_nat N₀).mpr hfrac2
      have hpow' := (tendsto_add_atTop_iff_nat N₀).mpr
        (tendsto_one_sub_div_pow_sub (Real.pi * (z.1 ^ 2 + z.2 ^ 2)) 4)
      have hprod := (((hfrac2'.mul_const (2 * Real.pi * z.1)).mul_const (2 * Real.pi * z.2)).mul
        hpow').const_mul (φ z.1 * φ z.2)
      have hexp_eq : Real.exp (-(Real.pi * (z.1 ^ 2 + z.2 ^ 2))) =
          Real.exp (-Real.pi * z.1 ^ 2) * Real.exp (-Real.pi * z.2 ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      simpa only [one_mul, hexp_eq, show (φ z.1 * φ z.2) *
          (2 * Real.pi * z.1 * (2 * Real.pi * z.2) *
            (Real.exp (-Real.pi * z.1 ^ 2) * Real.exp (-Real.pi * z.2 ^ 2))) =
          (φ z.1 * (2 * Real.pi * z.1 * Real.exp (-Real.pi * z.1 ^ 2))) *
          (φ z.2 * (2 * Real.pi * z.2 * Real.exp (-Real.pi * z.2 ^ 2))) by ring] using hprod
  have hprod_int :
      ∫ z in S,
        (φ z.1 * (2 * Real.pi * z.1 * Real.exp (-Real.pi * z.1 ^ 2))) *
        (φ z.2 * (2 * Real.pi * z.2 * Real.exp (-Real.pi * z.2 ^ 2))) =
      (∫ r in Set.Icc (0 : ℝ) R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) ^ 2 := by
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      ← Measure.prod_restrict]
    have hpm := integral_prod_mul
      (μ := volume.restrict (Set.Icc (0 : ℝ) R)) (ν := volume.restrict (Set.Icc (0 : ℝ) R))
      (fun r ↦ φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))
      (fun r ↦ φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))
    simpa only [sq] using hpm
  rw [hprod_int] at hlim
  refine hlim.congr fun k ↦ ?_
  rw [← integral_indicator hmS]
  congr 1; ext z
  by_cases hz : z ∈ S
  · rw [Set.indicator_of_mem hz]
  · have hnot : ¬ (z.1 ∈ Set.Icc (0 : ℝ) R ∧ z.2 ∈ Set.Icc (0 : ℝ) R) := hz
    rw [Set.indicator_of_notMem hz, rho2_eq]
    simp only [hnot, ↓reduceIte, mul_zero]

end FiniteSampleDensities

end Papers.arxiv_2109_06958
