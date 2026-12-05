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

public import Papers.arxiv_2109_06958.NearestNeighborDensities

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Density

/-!
# First- and Second-Moment Convergence for Rescaled Nearest Neighbors

This module proves Lemma `lem:large-numbers` (Penrose 2003, Theorem 2.4 for Euclidean nearest
neighbors) and Lemma `lem:random` from Section 4.2 of Mathieu and Zhou (`arXiv:2109.06958`),
completely from standard Lean axioms.

## Main results

- `nearestNeighbor_wlln_rayleigh`: weak law of large numbers (via `L²` convergence) for
  `(1 / n) ∑_{x ∈ V} φ(√n · δ(x, V \ {x}))` converging in probability to
  `∫ r in (0, ∞), φ(r) · 2 π r exp(-π r²)` for any bounded nonnegative measurable `φ`.
- `nearestNeighbor_wlln` (`lem:large-numbers`): exact statement comparing with `E[φ(δ_P)]` for a
  unit-intensity homogeneous Poisson point process on `ℝ²`.
- `random_nn_sum_lower_bound` (`lem:random`): a.a.s. uniform lower bound
  `∑_{x ∈ U} δ(x, V \ {x}) > (ξ_λ - ε) √n` over all subsets `U ⊆ V` with `|U| > (λ + ε/2) n`.
-/

open Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal NNReal

public section

namespace Papers.arxiv_2109_06958

section MomentConvergence

private theorem tail_rayleigh_bound {φ : ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hφ0 : ∀ r, 0 ≤ φ r) (hφM : ∀ r, φ r ≤ M) {R : ℝ} (hR0 : 0 ≤ R) :
    let Iφ := ∫ r in Set.Ioi (0 : ℝ), φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))
    0 ≤ Iφ ∧ Iφ ≤ M ∧
    |Iφ - ∫ r in Set.Icc (0 : ℝ) R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))| ≤
      M * Real.exp (-Real.pi * R ^ 2) := by
  intro Iφ
  have hM0 : 0 ≤ M := le_trans (hφ0 0) (hφM 0)
  have hray_int : Integrable rayleighDensity volume := by
    refine ⟨measurable_rayleighDensity.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have htot : ∫⁻ r, ENNReal.ofReal (rayleighDensity r) = 1 := by
      have := measure_univ (μ := rayleighMeasure)
      rw [rayleighMeasure_eq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
      exact this
    have heq : (fun r ↦ ‖rayleighDensity r‖ₑ) = fun r ↦ ENNReal.ofReal (rayleighDensity r) := by
      ext r; rw [Real.eNorm_eq_ofReal (rayleighDensity_nonneg r)]
    rw [heq, htot]
    exact ENNReal.one_lt_top
  have hInt_Ioi : IntegrableOn (fun r ↦ φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))
      (Set.Ioi (0 : ℝ)) volume := by
    refine (hray_int.const_mul M).integrableOn.mono' (hφ.mul (by fun_prop)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_of_lt hr
    rw [Real.norm_of_nonneg (mul_nonneg (hφ0 r) (by positivity)), rayleighDensity_eq]
    simp only [hr0, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right (hφM r) (by positivity)
  have hI_nn : 0 ≤ Iφ := setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
    have : 0 ≤ r := le_of_lt hr; exact mul_nonneg (hφ0 r) (by positivity)
  have htail_eq : ∀ a : ℝ, 0 ≤ a →
      ∫ r in Set.Ioi a, 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2) =
        Real.exp (-Real.pi * a ^ 2) := by
    intro a ha
    have hray_Ioi : rayleighMeasure (Set.Ioi a) = ENNReal.ofReal (Real.exp (-Real.pi * a ^ 2)) := by
      rw [← Set.compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, rayleighMeasure_Iic]
      simp only [ha, ↓reduceIte]
      have h1 : Real.exp (-Real.pi * a ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have : 0 ≤ Real.pi * a ^ 2 := by positivity
        linarith
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by linarith)]
      congr 1; ring
    rw [rayleighMeasure_eq, withDensity_apply _ measurableSet_Ioi] at hray_Ioi
    have hcongr : ∫⁻ r in Set.Ioi a, ENNReal.ofReal (rayleighDensity r) =
        ∫⁻ r in Set.Ioi a, ENNReal.ofReal (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) :=
      setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        have hr0 : 0 ≤ r := le_trans ha (le_of_lt hr)
        simp only [rayleighDensity_eq, hr0, ↓reduceIte]
    rw [hcongr] at hray_Ioi
    have hint_d : IntegrableOn (fun r ↦ 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))
        (Set.Ioi a) volume := by
      refine hray_int.integrableOn.mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := le_trans ha (le_of_lt hr)
      rw [Real.norm_of_nonneg (by positivity), rayleighDensity_eq]
      simp only [hr0, ↓reduceIte, le_rfl]
    have h2 := ofReal_integral_eq_lintegral_ofReal hint_d
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
        have : 0 ≤ r := le_trans ha (le_of_lt hr); positivity)
    rw [hray_Ioi] at h2
    have hnn2 : 0 ≤ ∫ r in Set.Ioi a, 2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2) :=
      setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
        have : 0 ≤ r := le_trans ha (le_of_lt hr); positivity
    exact (ENNReal.ofReal_eq_ofReal_iff hnn2 (le_of_lt (Real.exp_pos _))).mp h2
  have hI_le : Iφ ≤ M := by
    have h1 : IntegrableOn (fun r ↦ M * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))
        (Set.Ioi (0 : ℝ)) volume := by
      refine (hray_int.const_mul M).integrableOn.mono'
        (by fun_prop : Continuous _).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 ≤ r := le_of_lt hr
      rw [Real.norm_of_nonneg (by positivity), rayleighDensity_eq]
      simp only [hr0, ↓reduceIte, le_rfl]
    calc Iφ ≤ ∫ r in Set.Ioi (0 : ℝ), M * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) :=
          setIntegral_mono_on hInt_Ioi h1 measurableSet_Ioi fun r hr ↦
            mul_le_mul_of_nonneg_right (hφM r) (by have : 0 ≤ r := le_of_lt hr; positivity)
      _ = M * Real.exp (-Real.pi * (0 : ℝ) ^ 2) := by rw [integral_const_mul, htail_eq 0 le_rfl]
      _ = M := by simp
  refine ⟨hI_nn, hI_le, ?_⟩
  have hsplit : Iφ = (∫ r in Set.Ioc (0 : ℝ) R,
        φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) +
      (∫ r in Set.Ioi R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) := by
    dsimp only [Iφ]
    rw [← Set.Ioc_union_Ioi_eq_Ioi hR0,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hInt_Ioi.mono_set Set.Ioc_subset_Ioi_self) (hInt_Ioi.mono_set (Set.Ioi_subset_Ioi hR0))]
  rw [integral_Icc_eq_integral_Ioc, hsplit, add_sub_cancel_left]
  have hnn : 0 ≤ ∫ r in Set.Ioi R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) :=
    setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
      have : 0 ≤ r := le_trans hR0 (le_of_lt hr); exact mul_nonneg (hφ0 r) (by positivity)
  rw [abs_of_nonneg hnn]
  have h1 : IntegrableOn (fun r ↦ M * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))
      (Set.Ioi R) volume := by
    refine (hray_int.const_mul M).integrableOn.mono'
      (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr0 : 0 ≤ r := le_trans hR0 (le_of_lt hr)
    rw [Real.norm_of_nonneg (by positivity), rayleighDensity_eq]
    simp only [hr0, ↓reduceIte, le_rfl]
  calc ∫ r in Set.Ioi R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))
      ≤ ∫ r in Set.Ioi R, M * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) :=
        setIntegral_mono_on (hInt_Ioi.mono_set (Set.Ioi_subset_Ioi hR0)) h1 measurableSet_Ioi
          fun r hr ↦ mul_le_mul_of_nonneg_right (hφM r) (by
            have : 0 ≤ r := le_trans hR0 (le_of_lt hr); positivity)
    _ = M * Real.exp (-Real.pi * R ^ 2) := by rw [integral_const_mul, htail_eq R hR0]

private theorem exists_large_R_exp_lt {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ R : ℝ, 0 ≤ R ∧ C * Real.exp (-Real.pi * R ^ 2) < ε := by
  have hexp : Tendsto (fun R : ℝ ↦ C * Real.exp (-Real.pi * R ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -Real.pi * R ^ 2) atTop atBot := by
      rw [Filter.tendsto_atBot]
      intro b
      refine Filter.eventually_atTop.mpr ⟨max 1 (|b| / Real.pi), fun R hR ↦ ?_⟩
      have h1 : 1 ≤ R := le_trans (le_max_left _ _) hR
      have h2 : |b| / Real.pi ≤ R := le_trans (le_max_right _ _) hR
      have h3 : |b| ≤ Real.pi * R := by rwa [div_le_iff₀ Real.pi_pos, mul_comm] at h2
      have hsq : R ≤ R ^ 2 := by nlinarith
      nlinarith [neg_abs_le b, Real.pi_pos]
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp hexp ε hε
  refine ⟨max R 0, le_max_right R 0, ?_⟩
  have hlt := hR (max R 0) (le_max_left R 0)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
  exact hlt

/-- First-moment convergence for the rescaled nearest-neighbor distance on `[0, 1]²`. -/
theorem tendsto_first_moment {φ : ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hφ0 : ∀ r, 0 ≤ φ r) (hφM : ∀ r, φ r ≤ M) :
    let ν := uniformMeasure unitSquare
    let Iφ := ∫ r in Set.Ioi (0 : ℝ), φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))
    Tendsto (fun n : ℕ ↦
      if h : 2 ≤ n then
        ∫ x, φ (Real.sqrt (n : ℝ) * coordNNDist n ⟨0, by omega⟩ x) ∂Measure.pi (fun _ : Fin n ↦ ν)
      else 0) atTop (𝓝 Iφ) := by
  intro ν Iφ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  have hM0 : 0 ≤ M := le_trans (hφ0 0) (hφM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR0, hR_tail⟩ := exists_large_R_exp_lt hM0 (show 0 < ε / 5 by linarith)
  have hI_diff := (tail_rayleigh_bound hφ hφ0 hφM hR0).2.2
  have hrho_lim := (Metric.tendsto_atTop.mp (tendsto_rho1_integral hφ hφ0 hφM hR0)) (ε / 5)
    (by linarith)
  have htail_lim : Tendsto (fun n : ℕ ↦ M * (1 - Real.pi * R ^ 2 / (n : ℝ)) ^ (n - 1)) atTop
      (𝓝 (M * Real.exp (-Real.pi * R ^ 2))) := by
    simpa [neg_mul] using (tendsto_one_sub_div_pow_sub (Real.pi * R ^ 2) 1).const_mul M
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      M * (1 - Real.pi * R ^ 2 / (n : ℝ)) ^ (n - 1) < ε / 5 :=
    htail_lim.eventually (gt_mem_nhds hR_tail)
  have hbdr_lim : Tendsto (fun n : ℕ ↦ M * (4 * (R / Real.sqrt (n : ℝ)))) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ R / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using (hsq.const_mul 4).const_mul M
  have hbdr_ev : ∀ᶠ n : ℕ in atTop, M * (4 * (R / Real.sqrt (n : ℝ))) < ε / 5 :=
    hbdr_lim.eventually (gt_mem_nhds (by linarith))
  have hlarge : ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧ Real.pi * R ^ 2 < (n : ℝ) ∧ 2 * (R / Real.sqrt (n : ℝ)) ≤ 1 := by
    filter_upwards [eventually_ge_atTop (max 2 (max (⌈Real.pi * R ^ 2⌉₊ + 1)
        (⌈(2 * R) ^ 2⌉₊ + 1)))] with n hn
    have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hn
    have h1 : Real.pi * R ^ 2 < (n : ℝ) := by
      have hceil : Real.pi * R ^ 2 ≤ (⌈Real.pi * R ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈Real.pi * R ^ 2⌉₊ + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hlt : (⌈Real.pi * R ^ 2⌉₊ : ℝ) < (n : ℝ) := by
        exact_mod_cast (by omega : ⌈Real.pi * R ^ 2⌉₊ < n)
      linarith
    have h2 : 2 * (R / Real.sqrt (n : ℝ)) ≤ 1 := by
      have hle : ⌈(2 * R) ^ 2⌉₊ + 1 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hsq : (2 * R) ^ 2 ≤ (n : ℝ) :=
        le_trans (Nat.le_ceil _) (by exact_mod_cast (by omega : ⌈(2 * R) ^ 2⌉₊ ≤ n))
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [mul_div_assoc', div_le_one hsq_pos]
      calc 2 * R = Real.sqrt ((2 * R) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hsq
    exact ⟨hn2, h1, h2⟩
  obtain ⟨N₁, hN₁⟩ := hrho_lim
  have hcomb := htail_ev.and (hbdr_ev.and hlarge)
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N₂, hN₂⟩ := hcomb
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hrho_d := hN₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨htail_n, hbdr_n, hn2, hRn, h2d⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
  simp only [hn2, ↓reduceDIte]
  rw [Real.dist_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, (Nat.sub_add_cancel (by omega : 1 ≤ n)).symm⟩
  have hm1 : 1 ≤ m := by omega
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Plane) (0 : Fin (m + 1))
  have mp : MeasurePreserving e (Measure.pi (fun _ : Fin (m + 1) ↦ ν))
      (ν.prod (Measure.pi (fun _ : Fin m ↦ ν))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0
  let F : Plane × (Fin m → Plane) → ℝ :=
    fun q ↦ φ (Real.sqrt ((m + 1 : ℕ) : ℝ) * minDistTo q.1 q.2)
  have hF_meas : Measurable F := hφ.comp (measurable_const.mul measurable_minDistTo)
  have hF_int : Integrable F (ν.prod (Measure.pi (fun _ : Fin m ↦ ν))) :=
    Integrable.of_bound hF_meas.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun q ↦ by rw [Real.norm_of_nonneg (hφ0 _)]; exact hφM _)
  have hint_eq :
      ∫ x, φ (Real.sqrt ((m + 1 : ℕ) : ℝ) * coordNNDist (m + 1) ⟨0, by omega⟩ x)
        ∂Measure.pi (fun _ : Fin (m + 1) ↦ ν) =
      ∫ p, (∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂ν := by
    have hcomp : ∀ x : Fin (m + 1) → Plane,
        φ (Real.sqrt ((m + 1 : ℕ) : ℝ) * coordNNDist (m + 1) ⟨0, by omega⟩ x) = F (e x) := by
      intro x
      dsimp only [F, e]
      rw [coordNNDist_eq_minDistTo_piFinSuccAbove hm1 ⟨0, by omega⟩ x]
      rfl
    simp_rw [hcomp]
    rw [mp.integral_comp' (g := F), integral_prod F hF_int]
  rw [hint_eq]
  set d := R / Real.sqrt ((m + 1 : ℕ) : ℝ)
  have hd0 : 0 ≤ d := div_nonneg hR0 (Real.sqrt_nonneg _)
  set J := ∫ r, φ r * rho1 (m + 1) R r
  have hinner_diff : ∀ p ∈ innerSquare d,
      |(∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J| ≤
        M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m := by
    intro p hp
    let μm := Measure.pi (fun _ : Fin m ↦ ν)
    let U : (Fin m → Plane) → ℝ := fun y ↦ Real.sqrt ((m + 1 : ℕ) : ℝ) * minDistTo p y
    have hU_meas : Measurable U := measurable_const.mul (measurable_minDistTo_right p)
    have hlaw' : (μm.map U).restrict (Set.Iic R) =
        volume.withDensity (fun r ↦ ENNReal.ofReal (rho1 (m + 1) R r)) := by
      simpa [μm, U] using law_scaled_minDistTo_restrict hn2 hR0 hRn hp
    have hInt_p : Integrable (fun y ↦ φ (U y)) μm :=
      Integrable.of_bound (hφ.comp hU_meas).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hφ0 _)]; exact hφM _)
    have hsplit_y : ∫ y, F (p, y) ∂μm =
        (∫ y in U ⁻¹' Set.Iic R, φ (U y) ∂μm) + (∫ y in (U ⁻¹' Set.Iic R)ᶜ, φ (U y) ∂μm) :=
      (integral_add_compl (hU_meas measurableSet_Iic) hInt_p).symm
    have hpart1 : ∫ y in U ⁻¹' Set.Iic R, φ (U y) ∂μm = J := by
      rw [← setIntegral_map measurableSet_Iic hφ.aestronglyMeasurable hU_meas.aemeasurable,
        hlaw', TauCeti.Probability.integral_withDensity_ofReal (measurable_rho1 _ _).aemeasurable
          (Filter.Eventually.of_forall (rho1_nonneg hRn))]
      simp only [smul_eq_mul, mul_comm, J]
    rw [hsplit_y, hpart1, add_sub_cancel_left,
      abs_of_nonneg (setIntegral_nonneg (hU_meas measurableSet_Iic).compl fun _ _ ↦ hφ0 _)]
    have htail_m : μm (U ⁻¹' Set.Iic R)ᶜ =
        ENNReal.ofReal ((1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m) := by
      have hset : (U ⁻¹' Set.Iic R)ᶜ = { y | d < minDistTo p y } := by
        ext y
        have hsq_pos : 0 < Real.sqrt ((m + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq, not_le,
          U, d, div_lt_iff₀' hsq_pos]
      rw [hset, minDistTo_gt_measure hm1,
        uniformMeasure_closedBall_of_mem_innerSquare hd0 hp le_rfl]
      have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hsq : Real.pi * d ^ 2 = Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ) := by
        dsimp only [d]; rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
      rw [hsq]
      have hle1 : Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; exact le_of_lt hRn
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
        ← ENNReal.ofReal_pow (sub_nonneg.mpr hle1)]
    calc ∫ y in (U ⁻¹' Set.Iic R)ᶜ, φ (U y) ∂μm
        ≤ ∫ _y in (U ⁻¹' Set.Iic R)ᶜ, M ∂μm :=
          setIntegral_mono_on hInt_p.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            (hU_meas measurableSet_Iic).compl fun _ _ ↦ hφM _
      _ = μm.real (U ⁻¹' Set.Iic R)ᶜ * M := by rw [setIntegral_const, smul_eq_mul]
      _ = M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m := by
          rw [measureReal_def, htail_m, ENNReal.toReal_ofReal (pow_nonneg (by
            have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            rw [sub_nonneg, div_le_one hn_pos]; exact le_of_lt hRn) _), mul_comm]
  have hJ_bound : 0 ≤ J ∧ J ≤ M := by
    have hmid : (WithLp.toLp 2 ![1 / 2, 1 / 2] : Plane) ∈ innerSquare d := by
      rw [mem_innerSquare_iff]
      change (1 / 2 : ℝ) ∈ Set.Icc d (1 - d) ∧ (1 / 2 : ℝ) ∈ Set.Icc d (1 - d)
      have h2d' : 2 * d ≤ 1 := h2d
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hlaw := law_scaled_minDistTo_restrict hn2 hR0 hRn hmid
    have hint_rho : Integrable (rho1 (m + 1) R) volume := by
      refine ⟨(measurable_rho1 _ _).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : ∫⁻ r, ‖rho1 (m + 1) R r‖ₑ = ∫⁻ r, ENNReal.ofReal (rho1 (m + 1) R r) :=
        lintegral_congr fun r ↦ Real.eNorm_eq_ofReal (rho1_nonneg hRn r)
      rw [heq]
      have hfin := congrArg (fun μ' ↦ μ' Set.univ) hlaw
      simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hfin
      rw [← hfin]
      exact measure_lt_top _ _
    have htot : ∫ r, rho1 (m + 1) R r ≤ 1 := by
      have hmeas_eq := congrArg (fun μ' ↦ (μ' Set.univ).toReal) hlaw
      simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hmeas_eq
      have h2 := ofReal_integral_eq_lintegral_ofReal hint_rho
        (Filter.Eventually.of_forall (rho1_nonneg hRn))
      rw [← h2, ENNReal.toReal_ofReal (integral_nonneg (rho1_nonneg hRn))] at hmeas_eq
      rw [← hmeas_eq]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    refine ⟨integral_nonneg fun r ↦ mul_nonneg (hφ0 r) (rho1_nonneg hRn r), ?_⟩
    exact (integral_mono (by
      refine (hint_rho.const_mul M).mono' (hφ.mul (measurable_rho1 _ _)).aestronglyMeasurable ?_
      filter_upwards with r
      rw [Real.norm_of_nonneg (mul_nonneg (hφ0 r) (rho1_nonneg hRn r))]
      exact mul_le_mul_of_nonneg_right (hφM r) (rho1_nonneg hRn r))
      (hint_rho.const_mul M) fun r ↦ mul_le_mul_of_nonneg_right (hφM r) (rho1_nonneg hRn r)).trans
      (by rw [integral_const_mul]; nlinarith)
  have houter_diff : |(∫ p, (∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂ν) - J| ≤
      M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m + M * (4 * d) := by
    have hg_int : Integrable (fun p ↦ (∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J) ν :=
      (hF_int.integral_prod_left).sub (integrable_const J)
    have hsub_eq : (∫ p, (∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂ν) - J =
        ∫ p, ((∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J) ∂ν := by
      rw [integral_sub hF_int.integral_prod_left (integrable_const J), integral_const,
        probReal_univ, one_smul]
    rw [hsub_eq]
    calc |∫ p, ((∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J) ∂ν|
        ≤ ∫ p, |(∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J| ∂ν :=
          abs_integral_le_integral_abs
      _ = (∫ p in innerSquare d, |(∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J| ∂ν) +
          (∫ p in (innerSquare d)ᶜ, |(∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J| ∂ν) :=
          (integral_add_compl (measurableSet_innerSquare d) hg_int.abs).symm
      _ ≤ M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m + M * (4 * d) := by
          have hpartA : ∫ p in innerSquare d,
              |(∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J| ∂ν ≤
              M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m := by
            calc _ ≤ ∫ _p in innerSquare d,
                    M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m ∂ν :=
                  setIntegral_mono_on hg_int.abs.integrableOn
                    (integrableOn_const (hs := measure_ne_top _ _))
                    (measurableSet_innerSquare d) hinner_diff
              _ = ν.real (innerSquare d) * (M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m) := by
                  rw [setIntegral_const, smul_eq_mul]
              _ ≤ 1 * (M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m) :=
                  mul_le_mul_of_nonneg_right (measureReal_le_one ν _) (by
                    apply mul_nonneg hM0 (pow_nonneg _ _)
                    have hn_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
                    rw [sub_nonneg, div_le_one hn_pos]; exact le_of_lt hRn)
              _ = M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m := one_mul _
          have hpartB : ∫ p in (innerSquare d)ᶜ,
              |(∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J| ∂ν ≤ M * (4 * d) := by
            have hpt : ∀ p, |(∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J| ≤ M := fun p ↦ by
              have h0 : 0 ≤ ∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν) :=
                integral_nonneg fun _ ↦ hφ0 _
              have hInt_p : Integrable (fun y ↦ F (p, y)) (Measure.pi (fun _ : Fin m ↦ ν)) :=
                Integrable.of_bound
                  (hφ.comp (measurable_const.mul
                    (measurable_minDistTo_right p))).aestronglyMeasurable
                  M (Filter.Eventually.of_forall fun _ ↦ by
                    rw [Real.norm_of_nonneg (hφ0 _)]; exact hφM _)
              have hle : ∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ M :=
                (integral_mono hInt_p (integrable_const M) fun _ ↦ hφM _).trans
                  (by rw [integral_const, probReal_univ, one_smul])
              rw [abs_le]; constructor <;> linarith [hJ_bound.1, hJ_bound.2]
            calc _ ≤ ∫ _p in (innerSquare d)ᶜ, M ∂ν :=
                  setIntegral_mono_on hg_int.abs.integrableOn
                    (integrableOn_const (hs := measure_ne_top _ _))
                    (measurableSet_innerSquare d).compl fun p _ ↦ hpt p
              _ = ν.real (innerSquare d)ᶜ * M := by rw [setIntegral_const, smul_eq_mul]
              _ ≤ (4 * d) * M := mul_le_mul_of_nonneg_right (by
                  rw [measureReal_def]
                  exact ENNReal.toReal_le_of_le_ofReal (by linarith)
                    (uniformMeasure_innerSquare_compl_le hd0 h2d)) hM0
              _ = M * (4 * d) := mul_comm _ _
          linarith
  rw [Real.dist_eq] at hrho_d
  have h1 := abs_sub_le (∫ p, (∫ y, F (p, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂ν) J Iφ
  have h2 := abs_sub_le J
    (∫ r in Set.Icc (0 : ℝ) R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) Iφ
  rw [abs_sub_comm (∫ r in Set.Icc (0 : ℝ) R,
    φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))) Iφ] at h2
  have htail_m' : M * (1 - Real.pi * R ^ 2 / ((m + 1 : ℕ) : ℝ)) ^ m < ε / 5 := by
    simpa using htail_n
  have hbdr_n' : M * (4 * d) < ε / 5 := by simpa [d] using hbdr_n
  have hrho_d' : |J - ∫ r in Set.Icc (0 : ℝ) R,
      φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))| < ε / 5 := hrho_d
  have hI_tail : |Iφ - ∫ r in Set.Icc (0 : ℝ) R,
      φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))| ≤ M * Real.exp (-Real.pi * R ^ 2) :=
    hI_diff
  linarith

/-- Second-moment (off-diagonal pair) convergence for rescaled nearest-neighbor distances on
`[0, 1]²`. -/
theorem tendsto_second_moment {φ : ℝ → ℝ} (hφ : Measurable φ)
    {M : ℝ} (hφ0 : ∀ r, 0 ≤ φ r) (hφM : ∀ r, φ r ≤ M) :
    let ν := uniformMeasure unitSquare
    let Iφ := ∫ r in Set.Ioi (0 : ℝ), φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))
    Tendsto (fun n : ℕ ↦
      if h : 4 ≤ n then
        ∫ x, φ (Real.sqrt (n : ℝ) * coordNNDist n ⟨0, by omega⟩ x) *
            φ (Real.sqrt (n : ℝ) * coordNNDist n ⟨1, by omega⟩ x)
          ∂Measure.pi (fun _ : Fin n ↦ ν)
      else 0) atTop (𝓝 (Iφ ^ 2)) := by
  intro ν Iφ
  have : IsProbabilityMeasure ν := isProbabilityMeasure_uniformMeasure_unitSquare
  have hM0 : 0 ≤ M := le_trans (hφ0 0) (hφM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR0, hR_tail⟩ := exists_large_R_exp_lt (show 0 ≤ 2 * M ^ 2 by positivity)
    (show 0 < ε / 5 by linarith)
  have hI_props := tail_rayleigh_bound hφ hφ0 hφM hR0
  set I_R := ∫ r in Set.Icc (0 : ℝ) R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2))
  have hI_sq_diff : |Iφ ^ 2 - I_R ^ 2| ≤ 2 * M ^ 2 * Real.exp (-Real.pi * R ^ 2) := by
    have hIR_nn : 0 ≤ I_R := setIntegral_nonneg measurableSet_Icc fun r hr ↦
      mul_nonneg (hφ0 r) (by have := hr.1; positivity)
    have hIR_le : I_R ≤ M := by
      have h1 : I_R ≤ Iφ := by
        rw [show I_R = ∫ r in Set.Ioc (0 : ℝ) R,
            φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) from integral_Icc_eq_integral_Ioc]
        have hnn : 0 ≤ Iφ - ∫ r in Set.Ioc (0 : ℝ) R,
            φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) := by
          have : Iφ - ∫ r in Set.Ioc (0 : ℝ) R,
              φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) =
              ∫ r in Set.Ioi R, φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)) := by
            have hray_int : Integrable rayleighDensity volume := by
              refine ⟨measurable_rayleighDensity.aestronglyMeasurable, ?_⟩
              rw [HasFiniteIntegral]
              have htot : ∫⁻ r, ENNReal.ofReal (rayleighDensity r) = 1 := by
                have := measure_univ (μ := rayleighMeasure)
                rw [rayleighMeasure_eq, withDensity_apply _ MeasurableSet.univ,
                  Measure.restrict_univ] at this
                exact this
              have heq : (fun r ↦ ‖rayleighDensity r‖ₑ) =
                fun r ↦ ENNReal.ofReal (rayleighDensity r) := by
                ext r; rw [Real.eNorm_eq_ofReal (rayleighDensity_nonneg r)]
              rw [heq, htot]; exact ENNReal.one_lt_top
            have hInt : IntegrableOn (fun r ↦ φ r * (2 * Real.pi * r * Real.exp (-Real.pi * r ^ 2)))
                (Set.Ioi (0 : ℝ)) volume := by
              refine (hray_int.const_mul M).integrableOn.mono'
                (hφ.mul (by fun_prop)).aestronglyMeasurable ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
              have hr0 : 0 ≤ r := le_of_lt hr
              rw [Real.norm_of_nonneg (mul_nonneg (hφ0 r) (by positivity)), rayleighDensity_eq]
              simp only [hr0, ↓reduceIte]
              exact mul_le_mul_of_nonneg_right (hφM r) (by positivity)
            dsimp only [Iφ]
            rw [← Set.Ioc_union_Ioi_eq_Ioi hR0, setIntegral_union Set.Ioc_disjoint_Ioi_same
              measurableSet_Ioi (hInt.mono_set Set.Ioc_subset_Ioi_self)
              (hInt.mono_set (Set.Ioi_subset_Ioi hR0)), add_sub_cancel_left]
          rw [this]
          exact setIntegral_nonneg measurableSet_Ioi fun r hr ↦ by
            have : 0 ≤ r := le_trans hR0 (le_of_lt hr); exact mul_nonneg (hφ0 r) (by positivity)
        linarith
      exact le_trans h1 hI_props.2.1
    have hfac : Iφ ^ 2 - I_R ^ 2 = (Iφ - I_R) * (Iφ + I_R) := by ring
    have hsum_nn : 0 ≤ Iφ + I_R := by linarith [hI_props.1]
    rw [hfac, abs_mul, abs_of_nonneg hsum_nn]
    calc |Iφ - I_R| * (Iφ + I_R)
        ≤ (M * Real.exp (-Real.pi * R ^ 2)) * (2 * M) :=
          mul_le_mul hI_props.2.2 (by linarith [hI_props.2.1]) (by linarith [hI_props.1])
            (by positivity)
      _ = 2 * M ^ 2 * Real.exp (-Real.pi * R ^ 2) := by ring
  have hrho_lim := (Metric.tendsto_atTop.mp (tendsto_rho2_integral hφ hφ0 hφM hR0)) (ε / 5)
    (by linarith)
  have htail_lim : Tendsto (fun n : ℕ ↦ 2 * M ^ 2 * (1 - Real.pi * R ^ 2 / (n : ℝ)) ^ (n - 2)) atTop
      (𝓝 (2 * M ^ 2 * Real.exp (-Real.pi * R ^ 2))) := by
    simpa [neg_mul] using (tendsto_one_sub_div_pow_sub (Real.pi * R ^ 2) 2).const_mul (2 * M ^ 2)
  have htail_ev : ∀ᶠ n : ℕ in atTop,
      2 * M ^ 2 * (1 - Real.pi * R ^ 2 / (n : ℝ)) ^ (n - 2) < ε / 5 :=
    htail_lim.eventually (gt_mem_nhds hR_tail)
  have hbdr_lim : Tendsto (fun n : ℕ ↦
      M ^ 2 * (8 * (R / Real.sqrt (n : ℝ)) + 4 * Real.pi * R ^ 2 / (n : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ 8 * (R / Real.sqrt (n : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul 8
    have h2 : Tendsto (fun n : ℕ ↦ 4 * Real.pi * R ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    simpa using (h1.add h2).const_mul (M ^ 2)
  have hbdr_ev : ∀ᶠ n : ℕ in atTop,
      M ^ 2 * (8 * (R / Real.sqrt (n : ℝ)) + 4 * Real.pi * R ^ 2 / (n : ℝ)) < ε / 5 :=
    hbdr_lim.eventually (gt_mem_nhds (by linarith))
  have hlarge : ∀ᶠ n : ℕ in atTop,
      4 ≤ n ∧ 2 * Real.pi * R ^ 2 < (n : ℝ) ∧ 5 * (R / Real.sqrt (n : ℝ)) < 1 := by
    filter_upwards [eventually_ge_atTop (max 4 (max (⌈2 * Real.pi * R ^ 2⌉₊ + 1)
        (⌈(5 * R) ^ 2⌉₊ + 1)))] with n hn
    have hn4 : 4 ≤ n := le_trans (le_max_left _ _) hn
    have h1 : 2 * Real.pi * R ^ 2 < (n : ℝ) := by
      have hceil : 2 * Real.pi * R ^ 2 ≤ (⌈2 * Real.pi * R ^ 2⌉₊ : ℝ) := Nat.le_ceil _
      have hle : ⌈2 * Real.pi * R ^ 2⌉₊ + 1 ≤ n :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hn)
      have hlt : (⌈2 * Real.pi * R ^ 2⌉₊ : ℝ) < (n : ℝ) := by
        exact_mod_cast (by omega : ⌈2 * Real.pi * R ^ 2⌉₊ < n)
      linarith
    have h2 : 5 * (R / Real.sqrt (n : ℝ)) < 1 := by
      have hle : ⌈(5 * R) ^ 2⌉₊ + 1 ≤ n :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hn)
      have hsq : (5 * R) ^ 2 < (n : ℝ) := by
        have hceil : (5 * R) ^ 2 ≤ (⌈(5 * R) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
        have hlt : (⌈(5 * R) ^ 2⌉₊ : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : ⌈(5 * R) ^ 2⌉₊ < n)
        linarith
      have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (by positivity)
      rw [mul_div_assoc', div_lt_one hsq_pos]
      calc 5 * R = Real.sqrt ((5 * R) ^ 2) := (Real.sqrt_sq (by linarith)).symm
        _ < Real.sqrt (n : ℝ) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    exact ⟨hn4, h1, h2⟩
  obtain ⟨N₁, hN₁⟩ := hrho_lim
  have hcomb := htail_ev.and (hbdr_ev.and hlarge)
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨N₂, hN₂⟩ := hcomb
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hrho_d := hN₁ n (le_trans (le_max_left _ _) hn)
  obtain ⟨htail_n, hbdr_n, hn4, hRn, h5d⟩ := hN₂ n (le_trans (le_max_right _ _) hn)
  simp only [hn4, ↓reduceDIte]
  rw [Real.dist_eq]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, (Nat.sub_add_cancel (by omega : 2 ≤ n)).symm⟩
  have hm2 : 2 ≤ m := by omega
  have hm1 : 1 ≤ m := by omega
  let e₁ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) ↦ Plane) (0 : Fin (m + 2))
  let e₂ := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ Plane) (0 : Fin (m + 1))
  let e := (e₁.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Plane) e₂)).trans
    (MeasurableEquiv.prodAssoc (α := Plane) (β := Plane) (γ := Fin m → Plane)).symm
  have mp₁ : MeasurePreserving e₁ (Measure.pi (fun _ : Fin (m + 2) ↦ ν))
      (ν.prod (Measure.pi (fun _ : Fin (m + 1) ↦ ν))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ν) 0
  have mp₂ : MeasurePreserving e₂ (Measure.pi (fun _ : Fin (m + 1) ↦ ν))
      (ν.prod (Measure.pi (fun _ : Fin m ↦ ν))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ν) 0
  have mp_assoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := Plane) (β := Plane) (γ := Fin m → Plane))
      ((ν.prod ν).prod (Measure.pi (fun _ : Fin m ↦ ν)))
      (ν.prod (ν.prod (Measure.pi (fun _ : Fin m ↦ ν)))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have mp : MeasurePreserving e (Measure.pi (fun _ : Fin (m + 2) ↦ ν))
      ((ν.prod ν).prod (Measure.pi (fun _ : Fin m ↦ ν))) :=
    (mp₁.trans ((MeasurePreserving.id ν).prod mp₂)).trans (mp_assoc.symm _)
  let G : (Plane × Plane) × (Fin m → Plane) → ℝ := fun q ↦
    φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * min (dist q.1.1 q.1.2) (minDistTo q.1.1 q.2)) *
    φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * min (dist q.1.2 q.1.1) (minDistTo q.1.2 q.2))
  have hG_meas : Measurable G := by
    have h0 : Measurable (fun q : (Plane × Plane) × (Fin m → Plane) ↦
        min (dist q.1.1 q.1.2) (minDistTo q.1.1 q.2)) :=
      (continuous_dist.comp ((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp continuous_fst))).measurable.min
        (measurable_minDistTo.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have h1 : Measurable (fun q : (Plane × Plane) × (Fin m → Plane) ↦
        min (dist q.1.2 q.1.1) (minDistTo q.1.2 q.2)) :=
      (continuous_dist.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_fst))).measurable.min
        (measurable_minDistTo.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    exact (hφ.comp (measurable_const.mul h0)).mul (hφ.comp (measurable_const.mul h1))
  have hG_bound : ∀ q, 0 ≤ G q ∧ G q ≤ M ^ 2 := fun q ↦
    ⟨mul_nonneg (hφ0 _) (hφ0 _), by rw [sq]; exact mul_le_mul (hφM _) (hφM _) (hφ0 _) hM0⟩
  have hG_int : Integrable G ((ν.prod ν).prod (Measure.pi (fun _ : Fin m ↦ ν))) :=
    Integrable.of_bound hG_meas.aestronglyMeasurable (M ^ 2)
      (Filter.Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (hG_bound q).1]; exact (hG_bound q).2)
  have hint_eq :
      ∫ x, φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * coordNNDist (m + 2) ⟨0, by omega⟩ x) *
          φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * coordNNDist (m + 2) ⟨1, by omega⟩ x)
        ∂Measure.pi (fun _ : Fin (m + 2) ↦ ν) =
      ∫ pp, (∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂(ν.prod ν) := by
    have hcomp : ∀ x : Fin (m + 2) → Plane,
        φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * coordNNDist (m + 2) ⟨0, by omega⟩ x) *
        φ (Real.sqrt ((m + 2 : ℕ) : ℝ) * coordNNDist (m + 2) ⟨1, by omega⟩ x) = G (e x) := by
      intro x
      have h01 : (⟨0, by omega⟩ : Fin (m + 2)) ≠ ⟨1, by omega⟩ := by simp
      have hpair := coordNNDist_pair_eq_min hm1 ⟨0, by omega⟩ ⟨1, by omega⟩ h01 x
      have hj'_eq : (Fin.exists_succAbove_eq h01.symm).choose = (0 : Fin (m + 1)) := by
        have hspec := (Fin.exists_succAbove_eq h01.symm).choose_spec
        change (0 : Fin (m + 2)).succAbove _ = ⟨1, by omega⟩ at hspec
        rw [Fin.succAbove_zero] at hspec
        have hval : (Fin.exists_succAbove_eq h01.symm).choose.val + 1 = 1 :=
          congrArg Fin.val hspec
        exact Fin.ext (by simp only [Fin.val_zero]; omega)
      dsimp only [G, e, e₁, e₂]
      rw [hpair.1, hpair.2]
      simp only [hj'_eq]
      rfl
    simp_rw [hcomp]
    rw [mp.integral_comp' (g := G), integral_prod G hG_int]
  rw [hint_eq]
  set d := R / Real.sqrt ((m + 2 : ℕ) : ℝ)
  have hd0 : 0 ≤ d := div_nonneg hR0 (Real.sqrt_nonneg _)
  have h2d : 2 * d ≤ 1 := by linarith
  set J₂ := ∫ z : ℝ × ℝ, (φ z.1 * φ z.2) * rho2 (m + 2) R z
  let Good : Set (Plane × Plane) :=
    { pp | pp.1 ∈ innerSquare d ∧ pp.2 ∈ innerSquare d ∧ 2 * d < dist pp.1 pp.2 }
  have hmGood : MeasurableSet Good :=
    (measurable_fst (measurableSet_innerSquare d)).inter
      ((measurable_snd (measurableSet_innerSquare d)).inter
        (measurableSet_lt measurable_const continuous_dist.measurable))
  have hinner_diff : ∀ pp ∈ Good,
      |(∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂| ≤
        2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m := by
    intro pp ⟨hp₀, hp₁, hsep⟩
    let μm := Measure.pi (fun _ : Fin m ↦ ν)
    let U : (Fin m → Plane) → ℝ × ℝ :=
      fun y ↦ (Real.sqrt ((m + 2 : ℕ) : ℝ) * minDistTo pp.1 y,
        Real.sqrt ((m + 2 : ℕ) : ℝ) * minDistTo pp.2 y)
    have hU0_meas : Measurable (fun y : Fin m → Plane ↦
        Real.sqrt ((m + 2 : ℕ) : ℝ) * minDistTo pp.1 y) :=
      measurable_const.mul (measurable_minDistTo_right pp.1)
    have hU1_meas : Measurable (fun y : Fin m → Plane ↦
        Real.sqrt ((m + 2 : ℕ) : ℝ) * minDistTo pp.2 y) :=
      measurable_const.mul (measurable_minDistTo_right pp.2)
    have hU_meas : Measurable U := hU0_meas.prodMk hU1_meas
    have hlaw' : (μm.map U).restrict (Set.Iic R ×ˢ Set.Iic R) =
        volume.withDensity (fun z ↦ ENNReal.ofReal (rho2 (m + 2) R z)) := by
      have hsep' : 2 * R / Real.sqrt ((m + 2 : ℕ) : ℝ) < dist pp.1 pp.2 := by
        simpa [d, mul_div_assoc'] using hsep
      exact law_scaled_pair_minDistTo_restrict hn4 hR0 hRn hp₀ hp₁ hsep'
    have hG_pp_meas : Measurable (fun y : Fin m → Plane ↦ G (pp, y)) := by
      dsimp only [G]
      exact (hφ.comp (((measurable_const (a := dist pp.1 pp.2)).min
        (measurable_minDistTo_right pp.1)).const_mul _)).mul
        (hφ.comp (((measurable_const (a := dist pp.2 pp.1)).min
          (measurable_minDistTo_right pp.2)).const_mul _))
    have hInt_pp : Integrable (fun y ↦ G (pp, y)) μm :=
      Integrable.of_bound hG_pp_meas.aestronglyMeasurable
        (M ^ 2) (Filter.Eventually.of_forall fun y ↦ by
          rw [Real.norm_of_nonneg (hG_bound (pp, y)).1]; exact (hG_bound (pp, y)).2)
    let E := U ⁻¹' (Set.Iic R ×ˢ Set.Iic R)
    have hmE : MeasurableSet E := hU_meas (measurableSet_Iic.prod measurableSet_Iic)
    have hsplit_y : ∫ y, G (pp, y) ∂μm = (∫ y in E, G (pp, y) ∂μm) + (∫ y in Eᶜ, G (pp, y) ∂μm) :=
      (integral_add_compl hmE hInt_pp).symm
    have hpart1 : ∫ y in E, G (pp, y) ∂μm = J₂ := by
      have hcongr : ∫ y in E, G (pp, y) ∂μm = ∫ y in E, (φ (U y).1 * φ (U y).2) ∂μm := by
        refine setIntegral_congr_fun hmE fun y hy ↦ ?_
        have hsq_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        have h0_le : minDistTo pp.1 y ≤ d := (le_div_iff₀' hsq_pos).mpr hy.1
        have h1_le : minDistTo pp.2 y ≤ d := (le_div_iff₀' hsq_pos).mpr hy.2
        have hmin0 : min (dist pp.1 pp.2) (minDistTo pp.1 y) = minDistTo pp.1 y :=
          min_eq_right (by linarith)
        have hmin1 : min (dist pp.2 pp.1) (minDistTo pp.2 y) = minDistTo pp.2 y := by
          rw [dist_comm]; exact min_eq_right (by linarith)
        simp only [G, U, hmin0, hmin1]
      rw [hcongr]
      have hφ2 : Measurable (fun z : ℝ × ℝ ↦ φ z.1 * φ z.2) :=
        (hφ.comp measurable_fst).mul (hφ.comp measurable_snd)
      rw [← setIntegral_map (measurableSet_Iic.prod measurableSet_Iic)
        hφ2.aestronglyMeasurable hU_meas.aemeasurable, hlaw',
        TauCeti.Probability.integral_withDensity_ofReal (measurable_rho2 _ _).aemeasurable
          (Filter.Eventually.of_forall (rho2_nonneg hRn))]
      simp only [smul_eq_mul, mul_comm, J₂]
    rw [hsplit_y, hpart1, add_sub_cancel_left,
      abs_of_nonneg (setIntegral_nonneg hmE.compl fun y _ ↦ (hG_bound (pp, y)).1)]
    have htail_m : μm Eᶜ ≤
        ENNReal.ofReal (2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m) := by
      have hsub : Eᶜ ⊆ { y | d < minDistTo pp.1 y } ∪ { y | d < minDistTo pp.2 y } := by
        intro y hy
        simp only [E, Set.mem_compl_iff, Set.mem_preimage, Set.mem_prod, Set.mem_Iic,
          not_and_or, not_le, U] at hy
        have hsq_pos : 0 < Real.sqrt ((m + 2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
        rcases hy with h0 | h1
        · exact Or.inl ((div_lt_iff₀' hsq_pos).mpr h0)
        · exact Or.inr ((div_lt_iff₀' hsq_pos).mpr h1)
      have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
      have hsq : Real.pi * d ^ 2 = Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ) := by
        dsimp only [d]; rw [div_pow, Real.sq_sqrt (le_of_lt hn_pos)]; ring
      have hle1 : Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; nlinarith [Real.pi_pos]
      have hpow_nn : 0 ≤ (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m :=
        pow_nonneg (sub_nonneg.mpr hle1) _
      have hm0 : μm { y | d < minDistTo pp.1 y } =
          ENNReal.ofReal ((1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m) := by
        rw [minDistTo_gt_measure hm1, uniformMeasure_closedBall_of_mem_innerSquare hd0 hp₀ le_rfl,
          hsq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
          ← ENNReal.ofReal_pow (sub_nonneg.mpr hle1)]
      have hm1' : μm { y | d < minDistTo pp.2 y } =
          ENNReal.ofReal ((1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m) := by
        rw [minDistTo_gt_measure hm1, uniformMeasure_closedBall_of_mem_innerSquare hd0 hp₁ le_rfl,
          hsq, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by positivity),
          ← ENNReal.ofReal_pow (sub_nonneg.mpr hle1)]
      calc μm Eᶜ ≤ μm ({ y | d < minDistTo pp.1 y } ∪ { y | d < minDistTo pp.2 y }) :=
            measure_mono hsub
        _ ≤ μm { y | d < minDistTo pp.1 y } + μm { y | d < minDistTo pp.2 y } :=
            measure_union_le _ _
        _ = ENNReal.ofReal (2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m) := by
            rw [hm0, hm1', ← ENNReal.ofReal_add hpow_nn hpow_nn, two_mul]
    calc ∫ y in Eᶜ, G (pp, y) ∂μm
        ≤ ∫ _y in Eᶜ, M ^ 2 ∂μm :=
          setIntegral_mono_on hInt_pp.integrableOn (integrableOn_const (hs := measure_ne_top _ _))
            hmE.compl fun y _ ↦ (hG_bound (pp, y)).2
      _ = μm.real Eᶜ * M ^ 2 := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ (2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m) * M ^ 2 :=
          mul_le_mul_of_nonneg_right (by
            rw [measureReal_def]
            refine ENNReal.toReal_le_of_le_ofReal (by
              have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
              have : Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
                rw [div_le_one hn_pos]; nlinarith [Real.pi_pos]
              have := pow_nonneg (sub_nonneg.mpr this) m
              linarith) htail_m) (sq_nonneg M)
      _ = 2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m := by ring
  have hJ₂_bound : 0 ≤ J₂ ∧ J₂ ≤ M ^ 2 := by
    let p₀ : Plane := WithLp.toLp 2 ![1 / 4, 1 / 2]
    let p₁ : Plane := WithLp.toLp 2 ![3 / 4, 1 / 2]
    have hp₀ : p₀ ∈ innerSquare d := by
      rw [mem_innerSquare_iff]
      change (1 / 4 : ℝ) ∈ Set.Icc d (1 - d) ∧ (1 / 2 : ℝ) ∈ Set.Icc d (1 - d)
      have h5d' : 5 * d < 1 := h5d
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hp₁ : p₁ ∈ innerSquare d := by
      rw [mem_innerSquare_iff]
      change (3 / 4 : ℝ) ∈ Set.Icc d (1 - d) ∧ (1 / 2 : ℝ) ∈ Set.Icc d (1 - d)
      have h5d' : 5 * d < 1 := h5d
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    have hsep : 2 * R / Real.sqrt ((m + 2 : ℕ) : ℝ) < dist p₀ p₁ := by
      have hd12 : dist p₀ p₁ = 1 / 2 := by
        rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_two, p₀, p₁, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        norm_num
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      have : 2 * R / Real.sqrt ((m + 2 : ℕ) : ℝ) = 2 * d := by dsimp only [d]; ring
      linarith
    have hlaw := law_scaled_pair_minDistTo_restrict hn4 hR0 hRn hp₀ hp₁ hsep
    have hint_rho2 : Integrable (rho2 (m + 2) R) volume := by
      refine ⟨(measurable_rho2 _ _).aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have heq : ∫⁻ z, ‖rho2 (m + 2) R z‖ₑ = ∫⁻ z, ENNReal.ofReal (rho2 (m + 2) R z) :=
        lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (rho2_nonneg hRn z)
      rw [heq]
      have hfin := congrArg (fun μ' ↦ μ' Set.univ) hlaw
      simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hfin
      rw [← hfin]
      exact measure_lt_top _ _
    have htot : ∫ z, rho2 (m + 2) R z ≤ 1 := by
      have hmeas_eq := congrArg (fun μ' ↦ (μ' Set.univ).toReal) hlaw
      simp only [Measure.restrict_apply_univ, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at hmeas_eq
      have h2 := ofReal_integral_eq_lintegral_ofReal hint_rho2
        (Filter.Eventually.of_forall (rho2_nonneg hRn))
      rw [← h2, ENNReal.toReal_ofReal (integral_nonneg (rho2_nonneg hRn))] at hmeas_eq
      rw [← hmeas_eq]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    refine ⟨integral_nonneg fun z ↦ mul_nonneg (mul_nonneg (hφ0 z.1) (hφ0 z.2)) (rho2_nonneg hRn z),
      ?_⟩
    have hφ2_le : ∀ z : ℝ × ℝ, φ z.1 * φ z.2 ≤ M ^ 2 := fun z ↦ by
      rw [sq]; exact mul_le_mul (hφM z.1) (hφM z.2) (hφ0 z.2) hM0
    exact (integral_mono (by
      refine (hint_rho2.const_mul (M ^ 2)).mono'
        (((hφ.comp measurable_fst).mul (hφ.comp measurable_snd)).mul
          (measurable_rho2 _ _)).aestronglyMeasurable ?_
      filter_upwards with z
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hφ0 z.1) (hφ0 z.2)) (rho2_nonneg hRn z))]
      exact mul_le_mul_of_nonneg_right (hφ2_le z) (rho2_nonneg hRn z))
      (hint_rho2.const_mul (M ^ 2)) fun z ↦
        mul_le_mul_of_nonneg_right (hφ2_le z) (rho2_nonneg hRn z)).trans
      (by rw [integral_const_mul]; nlinarith [sq_nonneg M])
  have hGood_compl : (ν.prod ν).real Goodᶜ ≤
      8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ) := by
    have hsub : Goodᶜ ⊆ ((innerSquare d)ᶜ ×ˢ Set.univ) ∪
        (Set.univ ×ˢ (innerSquare d)ᶜ) ∪ { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d } := by
      intro pp hpp
      simp only [Good, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and_or, not_lt] at hpp
      rcases hpp with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h1, trivial⟩)
      · exact Or.inl (Or.inr ⟨trivial, h2⟩)
      · exact Or.inr h3
    have hm1 : (ν.prod ν) ((innerSquare d)ᶜ ×ˢ Set.univ) ≤ ENNReal.ofReal (4 * d) := by
      rw [Measure.prod_prod, measure_univ, mul_one]
      exact uniformMeasure_innerSquare_compl_le hd0 h2d
    have hm2 : (ν.prod ν) (Set.univ ×ˢ (innerSquare d)ᶜ) ≤ ENNReal.ofReal (4 * d) := by
      rw [Measure.prod_prod, measure_univ, one_mul]
      exact uniformMeasure_innerSquare_compl_le hd0 h2d
    have hm3 : (ν.prod ν) { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d } ≤
        ENNReal.ofReal (4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := by
      have hmS : MeasurableSet { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d } :=
        measurableSet_le continuous_dist.measurable measurable_const
      rw [Measure.prod_apply hmS]
      have hpt : ∀ p₀ : Plane,
          ν (Prod.mk p₀ ⁻¹' { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d }) ≤
            ENNReal.ofReal (4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := by
        intro p₀
        have hpre : Prod.mk p₀ ⁻¹' { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d } =
            Metric.closedBall p₀ (2 * d) := by
          ext p₁; simp [Metric.mem_closedBall, dist_comm]
        rw [hpre]
        refine (uniformMeasure_closedBall_le p₀ (by linarith)).trans (ENNReal.ofReal_le_ofReal ?_)
        have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        dsimp only [d]
        rw [mul_pow, div_pow, Real.sq_sqrt (le_of_lt hn_pos)]
        ring_nf; exact le_rfl
      calc ∫⁻ p₀, ν (Prod.mk p₀ ⁻¹' { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d }) ∂ν
          ≤ ∫⁻ _p₀, ENNReal.ofReal (4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ∂ν :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := by
            rw [lintegral_const, measure_univ, mul_one]
    have hle : (ν.prod ν) Goodᶜ ≤
        ENNReal.ofReal (8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := by
      calc (ν.prod ν) Goodᶜ
          ≤ (ν.prod ν) (((innerSquare d)ᶜ ×ˢ Set.univ) ∪ (Set.univ ×ˢ (innerSquare d)ᶜ)) +
              (ν.prod ν) { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d } :=
            (measure_mono hsub).trans (measure_union_le _ _)
        _ ≤ (ν.prod ν) ((innerSquare d)ᶜ ×ˢ Set.univ) + (ν.prod ν) (Set.univ ×ˢ (innerSquare d)ᶜ) +
              (ν.prod ν) { pp : Plane × Plane | dist pp.1 pp.2 ≤ 2 * d } :=
            add_le_add (measure_union_le _ _) le_rfl
        _ ≤ ENNReal.ofReal (4 * d) + ENNReal.ofReal (4 * d) +
              ENNReal.ofReal (4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) :=
            add_le_add (add_le_add hm1 hm2) hm3
        _ = ENNReal.ofReal (8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := by
            rw [← ENNReal.ofReal_add (by linarith) (by linarith),
              ← ENNReal.ofReal_add (by linarith) (by positivity)]
            congr 1; ring
    rw [measureReal_def]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hle
  have houter_diff : |(∫ pp, (∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂(ν.prod ν)) - J₂| ≤
      2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m +
        M ^ 2 * (8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := by
    have hg_int : Integrable (fun pp ↦ (∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂)
        (ν.prod ν) := (hG_int.integral_prod_left).sub (integrable_const J₂)
    have hsub_eq : (∫ pp, (∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂(ν.prod ν)) - J₂ =
        ∫ pp, ((∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂) ∂(ν.prod ν) := by
      rw [integral_sub hG_int.integral_prod_left (integrable_const J₂), integral_const,
        probReal_univ, one_smul]
    rw [hsub_eq]
    calc |∫ pp, ((∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂) ∂(ν.prod ν)|
        ≤ ∫ pp, |(∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂| ∂(ν.prod ν) :=
          abs_integral_le_integral_abs
      _ = (∫ pp in Good, |(∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂| ∂(ν.prod ν)) +
          (∫ pp in Goodᶜ, |(∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂| ∂(ν.prod ν)) :=
          (integral_add_compl hmGood hg_int.abs).symm
      _ ≤ _ := by
          have hpartA : ∫ pp in Good,
              |(∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂| ∂(ν.prod ν) ≤
              2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m := by
            calc _ ≤ ∫ _pp in Good,
                    2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m ∂(ν.prod ν) :=
                  setIntegral_mono_on hg_int.abs.integrableOn
                    (integrableOn_const (hs := measure_ne_top _ _)) hmGood hinner_diff
              _ = (ν.prod ν).real Good *
                    (2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m) := by
                  rw [setIntegral_const, smul_eq_mul]
              _ ≤ 1 * (2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m) :=
                  mul_le_mul_of_nonneg_right (measureReal_le_one (ν.prod ν) _) (by
                    apply mul_nonneg (by positivity) (pow_nonneg _ _)
                    have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
                    rw [sub_nonneg, div_le_one hn_pos]; nlinarith [Real.pi_pos])
              _ = 2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m := one_mul _
          have hpartB : ∫ pp in Goodᶜ,
              |(∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂| ∂(ν.prod ν) ≤
              M ^ 2 * (8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := by
            have hpt : ∀ pp, |(∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) - J₂| ≤ M ^ 2 := by
              intro pp
              have h0 : 0 ≤ ∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν) :=
                integral_nonneg fun y ↦ (hG_bound (pp, y)).1
              have hG_pp_meas : Measurable (fun y : Fin m → Plane ↦ G (pp, y)) := by
                dsimp only [G]
                exact (hφ.comp (((measurable_const (a := dist pp.1 pp.2)).min
                  (measurable_minDistTo_right pp.1)).const_mul _)).mul
                  (hφ.comp (((measurable_const (a := dist pp.2 pp.1)).min
                    (measurable_minDistTo_right pp.2)).const_mul _))
              have hInt_pp : Integrable (fun y ↦ G (pp, y)) (Measure.pi (fun _ : Fin m ↦ ν)) :=
                Integrable.of_bound hG_pp_meas.aestronglyMeasurable
                  (M ^ 2) (Filter.Eventually.of_forall fun y ↦ by
                    rw [Real.norm_of_nonneg (hG_bound (pp, y)).1]; exact (hG_bound (pp, y)).2)
              have hle : ∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν) ≤ M ^ 2 :=
                (integral_mono hInt_pp (integrable_const (M ^ 2)) fun y ↦ (hG_bound (pp,
                  y)).2).trans
                  (by rw [integral_const, probReal_univ, one_smul])
              rw [abs_le]; constructor <;> linarith [hJ₂_bound.1, hJ₂_bound.2]
            calc _ ≤ ∫ _pp in Goodᶜ, M ^ 2 ∂(ν.prod ν) :=
                  setIntegral_mono_on hg_int.abs.integrableOn
                    (integrableOn_const (hs := measure_ne_top _ _)) hmGood.compl fun pp _ ↦ hpt pp
              _ = (ν.prod ν).real Goodᶜ * M ^ 2 := by rw [setIntegral_const, smul_eq_mul]
              _ ≤ (8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) * M ^ 2 :=
                  mul_le_mul_of_nonneg_right hGood_compl (sq_nonneg M)
              _ = M ^ 2 * (8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) := mul_comm _ _
          linarith
  rw [Real.dist_eq] at hrho_d
  have h1 := abs_sub_le (∫ pp, (∫ y, G (pp, y) ∂Measure.pi (fun _ : Fin m ↦ ν)) ∂(ν.prod ν))
    J₂ (Iφ ^ 2)
  have h2 := abs_sub_le J₂ (I_R ^ 2) (Iφ ^ 2)
  rw [abs_sub_comm (I_R ^ 2) (Iφ ^ 2)] at h2
  have htail_m' : 2 * M ^ 2 * (1 - Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) ^ m < ε / 5 := by
    simpa using htail_n
  have hbdr_n' : M ^ 2 * (8 * d + 4 * Real.pi * R ^ 2 / ((m + 2 : ℕ) : ℝ)) < ε / 5 := by
    simpa [d] using hbdr_n
  have hrho_d' : |J₂ - I_R ^ 2| < ε / 5 := hrho_d
  have hsq_lt : |Iφ ^ 2 - I_R ^ 2| < ε / 5 := lt_of_le_of_lt hI_sq_diff hR_tail
  linarith

end MomentConvergence

end Papers.arxiv_2109_06958
