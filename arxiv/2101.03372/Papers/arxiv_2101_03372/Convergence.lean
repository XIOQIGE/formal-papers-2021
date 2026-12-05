module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele D'Ambrosio, Carmela Scalone, "On
   the numerical solution of stochastic oscillators driven by time-varying and random forces",
   arXiv:2101.03372, https://arxiv.org/abs/2101.03372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_03372.StochasticOscillator

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Stochastic Discretization Errors and Linear Mean-Square Convergence

Mean-square convergence analysis for the linear stochastic trigonometric integrator from Section 4
(`\label{convergence}`) of R. D'Ambrosio and C. Scalone, *On the numerical solution of stochastic
oscillators driven by time-varying and random forces* (`arXiv:2101.03372v1`). The full nonlinear
Filon–trigonometric convergence analysis (Theorem 1 and Remark 1) is formalized in
`Papers/arxiv-2101.03372/FilonConvergence.lean`.

## Main declarations

* `Papers.«arxiv-2101.03372».norm_lpConst_add_wienerIntegralL2_sq`: exact $L^2(P)$ Pythagorean
  decomposition $\|d + S\|_{L^2(P)}^2 = d^2 + \|f\|_{L^2(\mathrm{timeMeasure})}^2$.
* `Papers.«arxiv-2101.03372».norm_stochPosition_error_sq`,
  `Papers.«arxiv-2101.03372».norm_stochVelocity_error_sq`: exact $L^2(P)$ discretization errors
  $\mathbb{E}|s_1 - \hat{s}_1|^2$ and $\mathbb{E}|s_2 - \hat{s}_2|^2$ of the Wiener increments.
* `Papers.«arxiv-2101.03372».norm_stochPosition_error_sq_le`,
  `Papers.«arxiv-2101.03372».norm_stochVelocity_error_sq_le`: frequency-uniform mean-square error
  bounds $\mathbb{E}|s_1 - \hat{s}_1|^2 \le 4\omega^{-2}T\varepsilon^2$ and
  $\mathbb{E}|s_2 - \hat{s}_2|^2 \le 4T\varepsilon^2$ for $nh \le T$.
* `Papers.«arxiv-2101.03372».proposition1_linear_convergence`: Proposition 1 (`\label{prop1}`),
  mean-square error bounds $\left(\mathbb{E}|X_{t_n} - X_n|^2\right)^{1/2} \le C\varepsilon \le Ch$
  and $\left(\mathbb{E}|V_{t_n} - V_n|^2\right)^{1/2} \le C T^{1/2}$ for the linear scheme
  ($g \equiv 0$) with step size $h \le h_0$ and $h / \varepsilon \ge c_0 > 0$.

## Source correspondence

* `oscill_arxiv.tex` (`arXiv:2101.03372v1`):
  - Section 4 (`\label{convergence}`): Proposition 1 (`\label{prop1}`, lines 294–317).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03372

open MeasureTheory ProbabilityTheory Set Filter TauCeti.Probability
open scoped NNReal ENNReal InnerProductSpace

/-! ### 1. $L^2(P)$ Pythagorean Identity and Stochastic Discretization Error -/

section StochasticError

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Exact mean-square Pythagorean decomposition: for any deterministic scalar $d \in \mathbb{R}$
and centered Wiener integral $S = \mathrm{wienerIntegralL2}(f)$,
$\|d + S\|_{L^2(P)}^2 = d^2 + \|f\|_{L^2(\mathrm{timeMeasure})}^2$. -/
theorem norm_lpConst_add_wienerIntegralL2_sq (hW : IsPreBrownianReal W P) (T : ℝ≥0)
    (d : ℝ) (f : Lp ℝ 2 (timeMeasure T)) :
    ‖lpConstOfPreBrownian hW d + hW.wienerIntegralL2 T f‖ ^ 2 = d ^ 2 + ‖f‖ ^ 2 := by
  let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    real_inner_comm (hW.wienerIntegralL2 T f) (lpConstOfPreBrownian hW d),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hW.norm_wienerIntegralL2]
  have hconst_sq : ‖lpConstOfPreBrownian hW d‖ ^ 2 = d ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : (fun ω ↦ ⟪(lpConstOfPreBrownian hW d) ω, (lpConstOfPreBrownian hW d) ω⟫_ℝ) =ᵐ[P]
        fun _ ↦ d ^ 2 := by
      filter_upwards [Lp.coeFn_const 2 P d] with ω hω
      rw [lpConstOfPreBrownian_def]
      dsimp only
      rw [hω, RCLike.inner_apply, conj_trivial, sq]; rfl
    rw [integral_congr_ae h1, integral_const, probReal_univ, one_smul]
  have hcross : ⟪lpConstOfPreBrownian hW d, hW.wienerIntegralL2 T f⟫_ℝ = 0 := by
    rw [L2.inner_def]
    have h1 : (fun ω ↦ ⟪(lpConstOfPreBrownian hW d) ω, (hW.wienerIntegralL2 T f) ω⟫_ℝ) =ᵐ[P]
        fun ω ↦ d * (hW.wienerIntegralL2 T f) ω := by
      filter_upwards [Lp.coeFn_const 2 P d] with ω hω
      rw [lpConstOfPreBrownian_def]
      dsimp only
      rw [hω, RCLike.inner_apply, conj_trivial, mul_comm]; rfl
    rw [integral_congr_ae h1, integral_const_mul, hW.integral_wienerIntegralL2_eq_zero, mul_zero]
  have hcross' : ⟪hW.wienerIntegralL2 T f, lpConstOfPreBrownian hW d⟫_ℝ = 0 := by
    rw [real_inner_comm, hcross]
  rw [hconst_sq, hcross', zero_add, add_zero]

private lemma norm_stepSum_sub_wienerIntegralL2_sq (hW : IsPreBrownianReal W P)
    (h : ℝ≥0) (n : ℕ) (c : ℕ → ℝ) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (ker : Lp ℝ 2 (timeMeasure (n * h)))
    (hker : ⇑ker =ᵐ[timeMeasure (n * h)] fun s : ℝ≥0 ↦ φ (s : ℝ)) :
    ‖(∑ m ∈ Finset.range n, c m • wienerStepL2 hW h m) -
        hW.wienerIntegralL2 (n * h) ker‖ ^ 2 =
      ∑ m ∈ Finset.range n,
        ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)), (c m - φ s) ^ 2 := by
  let T : ℝ≥0 := n * h
  let stepLp : Lp ℝ 2 (timeMeasure T) :=
    ∑ m ∈ Finset.range n,
      indicatorConstLp 2 (s := Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h))
        measurableSet_Ioc (measure_ne_top _ _) (c m)
  have hstep_wiener :
      hW.wienerIntegralL2 T stepLp =
        ∑ m ∈ Finset.range n, c m • wienerStepL2 hW h m := by
    simp only [stepLp, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have hle1 : (m : ℝ≥0) * h ≤ ((m + 1 : ℕ) : ℝ≥0) * h := by
      gcongr; exact_mod_cast Nat.le_succ m
    have hle2 : ((m + 1 : ℕ) : ℝ≥0) * h ≤ T := by
      dsimp only [T]; gcongr; exact_mod_cast hmn
    have hle3 : (m : ℝ≥0) * h ≤ T := hle1.trans hle2
    rw [hW.wienerIntegralL2_indicatorConstLp_Ioc_of_le T hle1, min_eq_left hle2, min_eq_left hle3,
      wienerStepL2_def]
    congr 2; simp [add_mul]
  rw [← hstep_wiener, ← map_sub, hW.norm_wienerIntegralL2, ← real_inner_self_eq_norm_sq,
    L2.inner_def]
  have hcoe_step : ⇑stepLp =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦
      ∑ m ∈ Finset.range n,
        (Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h)).indicator (fun _ ↦ c m) s := by
    have h1 := Lp.coeFn_finsetSum (s := Finset.range n) fun m ↦
      indicatorConstLp (μ := timeMeasure T) 2
        (s := Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h))
        measurableSet_Ioc (measure_ne_top _ _) (c m)
    have h2 : ∀ᶠ s in ae (timeMeasure T), ∀ m ∈ Finset.range n,
        indicatorConstLp (μ := timeMeasure T) 2
          (s := Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h))
          measurableSet_Ioc (measure_ne_top _ _) (c m) s =
        (Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h)).indicator (fun _ ↦ c m) s :=
      eventually_all_finset (Finset.range n) |>.mpr fun m _ ↦ indicatorConstLp_coeFn
    filter_upwards [h1, h2] with s hs1 hs2
    rw [hs1, Finset.sum_apply, Finset.sum_congr rfl hs2]
  have hae : (fun s ↦ ⟪(stepLp - ker) s, (stepLp - ker) s⟫_ℝ)
      =ᵐ[timeMeasure T] fun s : ℝ≥0 ↦ ∑ m ∈ Finset.range n,
        (Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h)).indicator
          (fun u : ℝ≥0 ↦ (c m - φ (u : ℝ)) ^ 2) s := by
    have hmem_Ioc : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc (0 : ℝ≥0) T := by
      rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
    filter_upwards [Lp.coeFn_sub stepLp ker, hcoe_step, hker, hmem_Ioc]
      with s hsub hs_step hs_ker hs_Ioc
    rw [RCLike.inner_apply, conj_trivial, ← sq, hsub, Pi.sub_apply, hs_step, hs_ker]
    rcases eq_or_ne h 0 with rfl | hh
    · simp [T] at hs_Ioc
    · have hh_pos : (0 : ℝ≥0) < h := pos_iff_ne_zero.mpr hh
      have hex : ∃ m < n, s ∈ Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h) := by
        have hlt_n : (s : ℝ) / (h : ℝ) ≤ n := by
          rw [div_le_iff₀ (show (0 : ℝ) < h from hh_pos)]
          have : (s : ℝ) ≤ (T : ℝ) := by exact_mod_cast hs_Ioc.2
          simpa [T] using this
        have hs_pos : (0 : ℝ) < s := by exact_mod_cast hs_Ioc.1
        let k := Nat.ceil ((s : ℝ) / (h : ℝ))
        have hk_pos : 0 < k := Nat.ceil_pos.mpr (div_pos hs_pos hh_pos)
        have hk_le : k ≤ n := Nat.ceil_le.mpr hlt_n
        refine ⟨k - 1, by omega, ?_, ?_⟩
        · have hlt : ((k - 1 : ℕ) : ℝ) < (s : ℝ) / (h : ℝ) := by
            have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
              rw [Nat.cast_sub hk_pos, Nat.cast_one]
            rw [hcast]
            by_contra hle
            push Not at hle
            have hce : k ≤ k - 1 := Nat.ceil_le.mpr (by have := hle; rwa [← hcast] at this)
            omega
          have hmul := (lt_div_iff₀ (show (0 : ℝ) < h from hh_pos)).mp hlt
          exact_mod_cast hmul
        · have hle : (s : ℝ) / (h : ℝ) ≤ (k : ℝ) := Nat.le_ceil _
          have hmul := (div_le_iff₀ (show (0 : ℝ) < h from hh_pos)).mp hle
          have hsucc : k - 1 + 1 = k := by omega
          rw [hsucc]
          exact_mod_cast hmul
      obtain ⟨m₀, hm₀n, hm₀_mem⟩ := hex
      have hdisj : ∀ m ∈ Finset.range n, m ≠ m₀ →
          s ∉ Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h) := fun m _ hmne hmem ↦ hmne (by
        have hlt1 : (m : ℝ) < (m₀ + 1 : ℕ) := by
          have h1 : ((m : ℝ≥0) * h : ℝ) < (((m₀ + 1 : ℕ) : ℝ≥0) * h : ℝ) := by
            exact_mod_cast hmem.1.trans_le hm₀_mem.2
          exact lt_of_mul_lt_mul_right h1 h.coe_nonneg
        have hlt2 : (m₀ : ℝ) < (m + 1 : ℕ) := by
          have h2 : ((m₀ : ℝ≥0) * h : ℝ) < (((m + 1 : ℕ) : ℝ≥0) * h : ℝ) := by
            exact_mod_cast hm₀_mem.1.trans_le hmem.2
          exact lt_of_mul_lt_mul_right h2 h.coe_nonneg
        have h1' : m < m₀ + 1 := by exact_mod_cast hlt1
        have h2' : m₀ < m + 1 := by exact_mod_cast hlt2
        omega)
      have hsum1 :
          (∑ m ∈ Finset.range n,
            (Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h)).indicator (fun _ ↦ c m) s) =
          c m₀ := by
        rw [Finset.sum_eq_single m₀]
        · exact Set.indicator_of_mem hm₀_mem _
        · intro m hm hmne; exact Set.indicator_of_notMem (hdisj m hm hmne) _
        · intro hnot; exact absurd (Finset.mem_range.mpr hm₀n) hnot
      have hsum2 :
          (∑ m ∈ Finset.range n,
            (Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h)).indicator
              (fun u : ℝ≥0 ↦ (c m - φ (u : ℝ)) ^ 2) s) =
          (c m₀ - φ (s : ℝ)) ^ 2 := by
        rw [Finset.sum_eq_single m₀]
        · exact Set.indicator_of_mem hm₀_mem _
        · intro m hm hmne; exact Set.indicator_of_notMem (hdisj m hm hmne) _
        · intro hnot; exact absurd (Finset.mem_range.mpr hm₀n) hnot
      rw [hsum1, hsum2]
  rw [integral_congr_ae hae, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m < n := Finset.mem_range.mp hm
    have hle1 : (m : ℝ≥0) * h ≤ ((m + 1 : ℕ) : ℝ≥0) * h := by
      gcongr; exact_mod_cast Nat.le_succ m
    have hle2 : ((m + 1 : ℕ) : ℝ≥0) * h ≤ T := by
      dsimp only [T]; gcongr; exact_mod_cast hmn
    have hsub_Ioc : Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h) ⊆ Ioc 0 T :=
      fun u hu ↦ ⟨lt_of_le_of_lt (show (0 : ℝ≥0) ≤ (m : ℝ≥0) * h from by positivity) hu.1,
        hu.2.trans hle2⟩
    rw [integral_indicator measurableSet_Ioc, timeMeasure_def,
      Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub_Ioc]
    have hemb := NNReal.isClosedEmbedding_coe.measurableEmbedding
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Ioc ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) =
        Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h) := rfl
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ)
        ((Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict
          (Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h))) =
        volume.restrict (Ioc ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ))) := by
      rw [← hpre, ← hemb.comap_restrict, hemb.map_comap,
        Measure.restrict_restrict hemb.measurableSet_range, inter_eq_right.mpr]
      intro r hr; rw [NNReal.range_coe]
      exact (show (0 : ℝ) ≤ (m : ℝ) * (h : ℝ) by positivity).trans hr.1.le
    have hmeas_int := hemb.integral_map
      (μ := (Measure.comap ((↑) : ℝ≥0 → ℝ) volume).restrict
        (Ioc ((m : ℝ≥0) * h) (((m + 1 : ℕ) : ℝ≥0) * h)))
      (fun u : ℝ ↦ (c m - φ u) ^ 2)
    rw [hmap] at hmeas_int
    rw [intervalIntegral.integral_of_le (show (m : ℝ) * (h : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (h : ℝ) by
        exact_mod_cast hle1), ← hmeas_int]
  · intro m _
    have hcont_nn : Continuous fun u : ℝ≥0 ↦ (c m - φ (u : ℝ)) ^ 2 := by fun_prop
    exact ((IsPreBrownianReal.memLp_continuous_timeMeasure T hcont_nn).integrable
      one_le_two).indicator measurableSet_Ioc

/-- Exact mean-square error of the stochastic position discretization
$\mathbb{E}|s_1 - \hat{s}_1|^2$. -/
theorem norm_stochPosition_error_sq (hW : IsPreBrownianReal W P) (ω ε : ℝ) (h : ℝ≥0) (n : ℕ) :
    ‖(ε * ω⁻¹) • (∑ m ∈ Finset.range n,
        Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
      stochPositionL2 hW ω ε (n * h)‖ ^ 2 =
      (ε * ω⁻¹) ^ 2 * ∑ m ∈ Finset.range n,
        ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
          (Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
            Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2 := by
  rw [stochPositionL2_def, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  have hT_coe : ((n * h : ℝ≥0) : ℝ) = (n : ℝ) * (h : ℝ) := by simp
  have hker := coeFn_sinKernelL2 ω (n * h)
  simp only [hT_coe] at hker
  exact norm_stepSum_sub_wienerIntegralL2_sq hW h n
    (fun m ↦ Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω))
    (fun s ↦ Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)) (by fun_prop)
    (sinKernelL2 ω (n * h)) hker

/-- Exact mean-square error of the stochastic velocity discretization
$\mathbb{E}|s_2 - \hat{s}_2|^2$. -/
theorem norm_stochVelocity_error_sq (hW : IsPreBrownianReal W P) (ω ε : ℝ) (h : ℝ≥0) (n : ℕ) :
    ‖ε • (∑ m ∈ Finset.range n,
        Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
      stochVelocityL2 hW ω ε (n * h)‖ ^ 2 =
      ε ^ 2 * ∑ m ∈ Finset.range n,
        ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
          (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
            Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2 := by
  rw [stochVelocityL2_def, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1
  have hT_coe : ((n * h : ℝ≥0) : ℝ) = (n : ℝ) * (h : ℝ) := by simp
  have hker := coeFn_cosKernelL2 ω (n * h)
  simp only [hT_coe] at hker
  exact norm_stepSum_sub_wienerIntegralL2_sq hW h n
    (fun m ↦ Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω))
    (fun s ↦ Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)) (by fun_prop)
    (cosKernelL2 ω (n * h)) hker

/-- Frequency-uniform mean-square error bound
$\mathbb{E}|s_1 - \hat{s}_1|^2 \le 4\omega^{-2}T\varepsilon^2$ for $nh \le T$. -/
theorem norm_stochPosition_error_sq_le (hW : IsPreBrownianReal W P) (ω ε : ℝ) (h : ℝ≥0) (n : ℕ)
    {T : ℝ} (hnT : (n : ℝ) * (h : ℝ) ≤ T) :
    ‖(ε * ω⁻¹) • (∑ m ∈ Finset.range n,
        Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
      stochPositionL2 hW ω ε (n * h)‖ ^ 2 ≤ 4 * ω⁻¹ ^ 2 * T * ε ^ 2 := by
  rw [norm_stochPosition_error_sq]
  have hsum_le : ∑ m ∈ Finset.range n,
      ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
        (Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
          Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2 ≤ 4 * ((n : ℝ) * (h : ℝ)) := by
    calc ∑ m ∈ Finset.range n,
          ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
            (Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
              Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2
        ≤ ∑ _m ∈ Finset.range n, 4 * (h : ℝ) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hle : (m : ℝ) * (h : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (h : ℝ) := by
            push_cast; nlinarith [h.coe_nonneg]
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4)
            (a := (m : ℝ) * (h : ℝ)) (b := ((m + 1 : ℕ) : ℝ) * (h : ℝ))
            (f := fun s ↦ (Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
              Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2) fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_sq]
            have hdiff : |Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
                Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)| ≤ 2 := by
              calc |Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
                      Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)|
                  ≤ |Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω)| +
                      |Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
                _ = 2 := by norm_num
            rw [← sq_abs]
            nlinarith [abs_nonneg (Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
              Real.sin (((n : ℝ) * (h : ℝ) - s) * ω))]
          rw [Real.norm_eq_abs,
            abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _),
            show ((m + 1 : ℕ) : ℝ) * (h : ℝ) - (m : ℝ) * (h : ℝ) = (h : ℝ) by push_cast; ring,
            abs_of_nonneg h.coe_nonneg] at hint
          linarith
      _ = 4 * ((n : ℝ) * (h : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc (ε * ω⁻¹) ^ 2 * ∑ m ∈ Finset.range n,
        ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
          (Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
            Real.sin (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2
      ≤ (ε * ω⁻¹) ^ 2 * (4 * ((n : ℝ) * (h : ℝ))) := by gcongr
    _ ≤ (ε * ω⁻¹) ^ 2 * (4 * T) := by gcongr
    _ = 4 * ω⁻¹ ^ 2 * T * ε ^ 2 := by ring

/-- Frequency-uniform mean-square error bound $\mathbb{E}|s_2 - \hat{s}_2|^2 \le 4T\varepsilon^2$
for $nh \le T$. -/
theorem norm_stochVelocity_error_sq_le (hW : IsPreBrownianReal W P) (ω ε : ℝ) (h : ℝ≥0) (n : ℕ)
    {T : ℝ} (hnT : (n : ℝ) * (h : ℝ) ≤ T) :
    ‖ε • (∑ m ∈ Finset.range n,
        Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
      stochVelocityL2 hW ω ε (n * h)‖ ^ 2 ≤ 4 * T * ε ^ 2 := by
  rw [norm_stochVelocity_error_sq]
  have hsum_le : ∑ m ∈ Finset.range n,
      ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
        (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
          Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2 ≤ 4 * ((n : ℝ) * (h : ℝ)) := by
    calc ∑ m ∈ Finset.range n,
          ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
            (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
              Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2
        ≤ ∑ _m ∈ Finset.range n, 4 * (h : ℝ) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          have hle : (m : ℝ) * (h : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * (h : ℝ) := by
            push_cast; nlinarith [h.coe_nonneg]
          have hint := intervalIntegral.norm_integral_le_of_norm_le_const (C := 4)
            (a := (m : ℝ) * (h : ℝ)) (b := ((m + 1 : ℕ) : ℝ) * (h : ℝ))
            (f := fun s ↦ (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
              Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2) fun s _ ↦ by
            rw [Real.norm_eq_abs, abs_sq]
            have hdiff : |Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
                Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)| ≤ 2 := by
              calc |Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
                      Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)|
                  ≤ |Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω)| +
                      |Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)| := abs_sub _ _
                _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
                _ = 2 := by norm_num
            rw [← sq_abs]
            nlinarith [abs_nonneg (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
              Real.cos (((n : ℝ) * (h : ℝ) - s) * ω))]
          rw [Real.norm_eq_abs,
            abs_of_nonneg (intervalIntegral.integral_nonneg hle fun _ _ ↦ sq_nonneg _),
            show ((m + 1 : ℕ) : ℝ) * (h : ℝ) - (m : ℝ) * (h : ℝ) = (h : ℝ) by push_cast; ring,
            abs_of_nonneg h.coe_nonneg] at hint
          linarith
      _ = 4 * ((n : ℝ) * (h : ℝ)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  calc ε ^ 2 * ∑ m ∈ Finset.range n,
        ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
          (Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) -
            Real.cos (((n : ℝ) * (h : ℝ) - s) * ω)) ^ 2
      ≤ ε ^ 2 * (4 * ((n : ℝ) * (h : ℝ))) := by gcongr
    _ ≤ ε ^ 2 * (4 * T) := by gcongr
    _ = 4 * T * ε ^ 2 := by ring

end StochasticError

/-! ### 2. Proposition 1: Linear Stochastic Trigonometric Integrator ($g \equiv 0$) -/

section Proposition1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- **Proposition 1 (`\label{prop1}`, Section 4)**: for the linear stochastic oscillator
$\ddot{x} = -\omega^2 x + \varepsilon\dot{W}_t$ ($g \equiv 0$) with $\omega > 0$, step size
$h \le h_0$ ($h_0$ independent of $\varepsilon$), $h / \varepsilon \ge c_0 > 0$ ($\varepsilon > 0$),
and $n h \le T$, there exists a constant $C > 0$ independent of $\varepsilon$, $h$, and $n$ such
that
$$
  \left(\mathbb{E}|X_{t_n} - X_n|^2\right)^{1/2} \le C\varepsilon \le C h, \qquad
  \left(\mathbb{E}|V_{t_n} - V_n|^2\right)^{1/2} \le C T^{1/2}.
$$ -/
theorem proposition1_linear_convergence (hW : IsPreBrownianReal W P)
    {ω h₀ c₀ T : ℝ} (hω : 0 < ω) (hc₀ : 0 < c₀) (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 < C ∧ ∀ {ε : ℝ} {h : ℝ≥0} {n : ℕ} (X₀ V₀ : ℝ),
      0 < ε → (h : ℝ) ≤ h₀ → c₀ ≤ (h : ℝ) / ε → (n : ℝ) * (h : ℝ) ≤ T →
        ‖linearDiscrPosL2 hW ω ε X₀ V₀ h n -
            exactPositionL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ≤ C * ε ∧
        ‖linearDiscrPosL2 hW ω ε X₀ V₀ h n -
            exactPositionL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ≤ C * (h : ℝ) ∧
        ‖linearDiscrVelL2 hW ω ε X₀ V₀ h n -
            exactVelocityL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ≤ C * Real.sqrt T := by
  let C : ℝ :=
    2 * max (ω⁻¹ * Real.sqrt T) (max (ω⁻¹ * Real.sqrt T * c₀⁻¹) (max h₀ 0 * c₀⁻¹)) + 1
  have hC_pos : 0 < C := by
    dsimp only [C]
    have : 0 ≤ ω⁻¹ * Real.sqrt T := by positivity
    linarith [le_max_left (ω⁻¹ * Real.sqrt T)
      (max (ω⁻¹ * Real.sqrt T * c₀⁻¹) (max h₀ 0 * c₀⁻¹))]
  refine ⟨C, hC_pos, fun {ε h n} X₀ V₀ hε hh₀ hratio hnT ↦ ?_⟩
  have hunroll := fullyDiscrStateL2_eq_unrolled hW hω.ne' ε X₀ V₀ h (fun _ ↦ 0) (fun _ ↦ 0) n
  have hpos_diff : linearDiscrPosL2 hW ω ε X₀ V₀ h n -
      exactPositionL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h) =
      (ε * ω⁻¹) • (∑ m ∈ Finset.range n,
        Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
      stochPositionL2 hW ω ε (n * h) := by
    rw [linearDiscrPosL2_def, fullyDiscrPosL2_def, hunroll, exactPositionL2_def]
    simp only [detPosition_def, detPositionForce_def, mul_zero, intervalIntegral.integral_zero,
      add_zero, Finset.sum_const_zero, NNReal.coe_mul, NNReal.coe_natCast]
    abel
  have hvel_diff : linearDiscrVelL2 hW ω ε X₀ V₀ h n -
      exactVelocityL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h) =
      ε • (∑ m ∈ Finset.range n,
        Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
      stochVelocityL2 hW ω ε (n * h) := by
    rw [linearDiscrVelL2_def, fullyDiscrVelL2_def, hunroll, exactVelocityL2_def]
    simp only [detVelocity_def, detVelocityForce_def, mul_zero, intervalIntegral.integral_zero,
      add_zero, Finset.sum_const_zero, NNReal.coe_mul, NNReal.coe_natCast]
    abel
  have hpos_sq := norm_stochPosition_error_sq_le hW ω ε h n hnT
  rw [← hpos_diff] at hpos_sq
  have hpos_norm : ‖linearDiscrPosL2 hW ω ε X₀ V₀ h n -
      exactPositionL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ≤ 2 * ω⁻¹ * Real.sqrt T * ε := by
    have hsq : ‖linearDiscrPosL2 hW ω ε X₀ V₀ h n -
        exactPositionL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ^ 2 ≤
        (2 * ω⁻¹ * Real.sqrt T * ε) ^ 2 := by
      calc ‖linearDiscrPosL2 hW ω ε X₀ V₀ h n -
            exactPositionL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ^ 2
          ≤ 4 * ω⁻¹ ^ 2 * T * ε ^ 2 := hpos_sq
        _ = (2 * ω⁻¹ * Real.sqrt T * ε) ^ 2 := by
            rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hT]; ring
    nlinarith [norm_nonneg (linearDiscrPosL2 hW ω ε X₀ V₀ h n -
      exactPositionL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)),
      show 0 ≤ 2 * ω⁻¹ * Real.sqrt T * ε by positivity]
  have hvel_sq := norm_stochVelocity_error_sq_le hW ω ε h n hnT
  rw [← hvel_diff] at hvel_sq
  have hvel_norm : ‖linearDiscrVelL2 hW ω ε X₀ V₀ h n -
      exactVelocityL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ≤ 2 * ε * Real.sqrt T := by
    have hsq : ‖linearDiscrVelL2 hW ω ε X₀ V₀ h n -
        exactVelocityL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ^ 2 ≤
        (2 * ε * Real.sqrt T) ^ 2 := by
      calc ‖linearDiscrVelL2 hW ω ε X₀ V₀ h n -
            exactVelocityL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)‖ ^ 2
          ≤ 4 * T * ε ^ 2 := hvel_sq
        _ = (2 * ε * Real.sqrt T) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt hT]; ring
    nlinarith [norm_nonneg (linearDiscrVelL2 hW ω ε X₀ V₀ h n -
      exactVelocityL2 hW ω ε X₀ V₀ (fun _ ↦ 0) (n * h)),
      show 0 ≤ 2 * ε * Real.sqrt T by positivity]
  have h1 : 2 * ω⁻¹ * Real.sqrt T ≤ C := by
    dsimp only [C]
    linarith [le_max_left (ω⁻¹ * Real.sqrt T)
      (max (ω⁻¹ * Real.sqrt T * c₀⁻¹) (max h₀ 0 * c₀⁻¹))]
  have h1h : 2 * ω⁻¹ * Real.sqrt T * c₀⁻¹ ≤ C := by
    dsimp only [C]
    have hm := (le_max_left (ω⁻¹ * Real.sqrt T * c₀⁻¹) (max h₀ 0 * c₀⁻¹)).trans
      (le_max_right (ω⁻¹ * Real.sqrt T) _)
    linarith
  have hε_le : ε ≤ c₀⁻¹ * (h : ℝ) := by
    have hmul : c₀ * ε ≤ (h : ℝ) := (le_div_iff₀ hε).mp hratio
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]
    linarith
  have h2 : 2 * ε ≤ C := by
    have hε_bound : ε ≤ max h₀ 0 * c₀⁻¹ := calc
      ε ≤ c₀⁻¹ * (h : ℝ) := hε_le
      _ ≤ c₀⁻¹ * max h₀ 0 := mul_le_mul_of_nonneg_left (hh₀.trans (le_max_left h₀ 0))
          (inv_nonneg.mpr hc₀.le)
      _ = max h₀ 0 * c₀⁻¹ := mul_comm _ _
    have hm := (le_max_right (ω⁻¹ * Real.sqrt T * c₀⁻¹) (max h₀ 0 * c₀⁻¹)).trans
      (le_max_right (ω⁻¹ * Real.sqrt T) _)
    dsimp only [C]
    linarith
  refine ⟨hpos_norm.trans (mul_le_mul_of_nonneg_right h1 hε.le),
    hpos_norm.trans ?_,
    hvel_norm.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg T))⟩
  calc 2 * ω⁻¹ * Real.sqrt T * ε
      ≤ 2 * ω⁻¹ * Real.sqrt T * (c₀⁻¹ * (h : ℝ)) := by gcongr
    _ = (2 * ω⁻¹ * Real.sqrt T * c₀⁻¹) * (h : ℝ) := by ring
    _ ≤ C * (h : ℝ) := mul_le_mul_of_nonneg_right h1h h.coe_nonneg

end Proposition1

end Papers.arxiv_2101_03372
