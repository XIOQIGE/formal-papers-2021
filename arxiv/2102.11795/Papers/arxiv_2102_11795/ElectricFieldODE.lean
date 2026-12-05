module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schrödinger evolution of superoscillations
   and supershifts", arXiv:2102.11795v1, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.SchrodingerDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Coefficient ODEs for the Time-Dependent Uniform Electric Field

This module constructs the explicit closed-form coefficient functions `electricFieldAlpha` and
`electricFieldBeta` for Potential (II) ($V(t, x) = \lambda(t) x$) of Section 5 (`EXAMP`) of
Aharonov, Behrndt, Colombo, and Schlosser (`arXiv:2102.11795`) and proves their regularity,
asymptotics, and differential equations:

* `electricFieldAlpha`: $\alpha(t) = -\frac{1}{t} \int_0^t \int_0^s \lambda(u)\,du\,ds$ for
  $t \neq 0$, with $\alpha(0) = 0$.
* `electricFieldBeta`: $\beta(t) = -\int_0^t (s \alpha'(s))^2\,ds$.
* `electricFieldAlpha_ode`: $t\alpha''(t) + 2\alpha'(t) = -\lambda(t)$ for all $t > 0$, with
  $\alpha \in C^1(\mathbb{R})$ and $\lim_{t \to 0^+} t\alpha'(t) = 0$.
* `electricFieldBeta_deriv`: $\beta'(t) = -t^2 \alpha'(t)^2$ with $\beta(0) = 0$.

## Source correspondence

* Equation (5.7) (`main.tex:972-974`): `electricFieldAlpha`,
  `electricFieldBeta`, `electricFieldAlpha_ode`, `electricFieldBeta_deriv`, and
  `tendsto_mul_deriv_electricFieldAlpha`.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval

/-- Auxiliary inner integral $L(t) = \int_0^t \lambda(\max(u, 0))\,du$. -/
private noncomputable def electricFieldPrim (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, lam (max u 0)

/-- Auxiliary double integral $M(t) = \int_0^t L(s)\,ds$. -/
private noncomputable def electricFieldDoublePrim (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, electricFieldPrim lam s

/-- Closed-form solution $\alpha(t) = -\frac{1}{t} \int_0^t \int_0^s \lambda(u)\,du\,ds$
(with $\alpha(0) = 0$) of $t\alpha''(t) + 2\alpha'(t) = -\lambda(t)$
(`Eq_Coefficients_Electric_field`). -/
noncomputable def electricFieldAlpha (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else -(1 / t) * electricFieldDoublePrim lam t

/-- Closed-form solution $\beta(t) = -\int_0^t (s\alpha'(s))^2\,ds$ of
$\beta'(t) = -t^2 \alpha'(t)^2$ (`Eq_Coefficients_Electric_field`). -/
noncomputable def electricFieldBeta (lam : ℝ → ℝ) (t : ℝ) : ℝ :=
  -∫ s in (0 : ℝ)..t, (s * deriv (electricFieldAlpha lam) s) ^ 2

private lemma hasDerivAt_electricFieldPrim {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0))
    (t : ℝ) :
    HasDerivAt (electricFieldPrim lam) (lam (max t 0)) t := by
  have hcont : Continuous (fun u : ℝ => lam (max u 0)) :=
    hlam.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u 0
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

private lemma continuous_electricFieldPrim {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    Continuous (electricFieldPrim lam) :=
  Differentiable.continuous fun t => (hasDerivAt_electricFieldPrim hlam t).differentiableAt

private lemma hasDerivAt_electricFieldDoublePrim {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0))
    (t : ℝ) :
    HasDerivAt (electricFieldDoublePrim lam) (electricFieldPrim lam t) t := by
  have hcont := continuous_electricFieldPrim hlam
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt

/-- Initial value $\alpha(0) = 0$. -/
@[simp]
theorem electricFieldAlpha_zero (lam : ℝ → ℝ) : electricFieldAlpha lam 0 = 0 := by
  simp [electricFieldAlpha]

private theorem hasDerivAt_electricFieldAlpha_of_ne_zero_aux {lam : ℝ → ℝ}
    (hlam : ContinuousOn lam (Ici 0)) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (electricFieldAlpha lam)
      ((electricFieldDoublePrim lam t - t * electricFieldPrim lam t) / t ^ 2) t := by
  have hd_inv : HasDerivAt (fun s : ℝ => -(1 / s)) (1 / t ^ 2) t := by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht).neg
    refine h1.congr_deriv ?_
    simp only [id_eq, zero_mul, one_mul, zero_sub]
    ring
  have hd_prod := hd_inv.mul (hasDerivAt_electricFieldDoublePrim hlam t)
  have hev : (fun s => -(1 / s) * electricFieldDoublePrim lam s) =ᶠ[𝓝 t]
      electricFieldAlpha lam := by
    filter_upwards [isOpen_ne.mem_nhds ht] with s hs
    simp [electricFieldAlpha, hs]
  refine (hd_prod.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  field_simp [ht]
  ring

private lemma electricFieldPrim_sub_const {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0))
    (s : ℝ) :
    ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0) = electricFieldPrim lam s - lam 0 * s := by
  have hcont : Continuous (fun u : ℝ => lam (max u 0)) :=
    hlam.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u 0
  rw [intervalIntegral.integral_sub (hcont.intervalIntegrable 0 s) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  rfl

private lemma electricFieldDoublePrim_sub_const {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0))
    (t : ℝ) :
    ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0) =
      electricFieldDoublePrim lam t - lam 0 * (t ^ 2 / 2) := by
  simp_rw [electricFieldPrim_sub_const hlam]
  have h1 : IntervalIntegrable (electricFieldPrim lam) volume 0 t :=
    (continuous_electricFieldPrim hlam).intervalIntegrable 0 t
  have h2 : IntervalIntegrable (fun s : ℝ => lam 0 * s) volume 0 t :=
    (continuous_const.mul (continuous_id : Continuous fun s : ℝ => s)).intervalIntegrable 0 t
  have hsub := intervalIntegral.integral_sub h1 h2
  rw [intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero] at hsub
  exact hsub

private lemma norm_double_integral_le
    {lam : ℝ → ℝ} {s η : ℝ} (hbound_u : ∀ r ∈ uIcc (0 : ℝ) s, ∀ u ∈ uIoc (0 : ℝ) r,
      ‖lam (max u 0) - lam 0‖ ≤ η) :
    ‖∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)‖ ≤ (η / 2) * s ^ 2 := by
  have h_in : ∀ r ∈ uIcc (0 : ℝ) s,
      ‖∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)‖ ≤ η * |r| := by
    intro r hr
    simpa [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const (hbound_u r hr)
  have hint_lin : ∀ b : ℝ, IntervalIntegrable (fun r : ℝ => η * r) volume 0 b := fun b =>
    (continuous_const.mul (continuous_id : Continuous fun r : ℝ => r)).intervalIntegrable 0 b
  rcases le_total 0 s with hs0 | hs0
  · have hle := intervalIntegral.norm_integral_le_of_norm_le hs0
      (Filter.Eventually.of_forall fun r hr => by
        have := h_in r (by rw [uIcc_of_le hs0]; exact ⟨hr.1.le, hr.2⟩)
        rwa [abs_of_nonneg hr.1.le] at this)
      (hint_lin s)
    rw [intervalIntegral.integral_const_mul, integral_id] at hle
    linarith
  · rw [intervalIntegral.integral_symm s 0, norm_neg]
    let g : ℝ → ℝ := fun r => ∫ u in (0 : ℝ)..(-r), (lam (max u 0) - lam 0)
    have hchg : ∫ r in s..(0 : ℝ), (∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)) =
        ∫ r in (0 : ℝ)..(-s), g r := by
      have h1 := intervalIntegral.integral_comp_neg
        (fun x => ∫ u in (0 : ℝ)..x, (lam (max u 0) - lam 0)) (a := 0) (b := -s)
      simpa [g] using h1.symm
    rw [hchg]
    have hle := intervalIntegral.norm_integral_le_of_norm_le (by linarith)
      (Filter.Eventually.of_forall fun r hr => by
        have hmem : -r ∈ uIcc (0 : ℝ) s := by
          rw [uIcc_of_ge hs0]; exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
        have := h_in (-r) hmem
        rwa [abs_neg, abs_of_nonneg hr.1.le] at this)
      (hint_lin (-s))
    rw [intervalIntegral.integral_const_mul, integral_id] at hle
    nlinarith

private lemma oscillation_bound_near_zero {lam : ℝ → ℝ}
    {s δ ε : ℝ} (hs_dist : dist s 0 < δ)
    (hclose : ∀ ⦃x : ℝ⦄, dist x 0 < δ → dist (lam (max x 0)) (lam (max 0 0)) < ε) :
    ∀ r ∈ uIcc (0 : ℝ) s, ∀ u ∈ uIoc (0 : ℝ) r, ‖lam (max u 0) - lam 0‖ ≤ ε := by
  intro r hr u hu
  have hu_s : u ∈ uIcc (0 : ℝ) s :=
    uIcc_subset_uIcc left_mem_uIcc hr (uIoc_subset_uIcc hu)
  have hu_dist : dist u 0 < δ := by
    rw [Real.dist_eq, sub_zero] at hs_dist ⊢
    rcases le_total 0 s with hs0 | hs0
    · rw [uIcc_of_le hs0] at hu_s
      rw [abs_of_nonneg hu_s.1]
      rw [abs_of_nonneg hs0] at hs_dist
      exact lt_of_le_of_lt hu_s.2 hs_dist
    · rw [uIcc_of_ge hs0] at hu_s
      rw [abs_of_nonpos hu_s.2]
      rw [abs_of_nonpos hs0] at hs_dist
      linarith [hu_s.1]
  have hc := hclose hu_dist
  simp only [max_self, Real.dist_eq] at hc
  rw [Real.norm_eq_abs]
  exact hc.le

/-- Derivative of $\alpha$ at $t = 0$: $\alpha'(0) = -\frac{1}{2}\lambda(0)$. -/
theorem hasDerivAt_electricFieldAlpha_zero {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    HasDerivAt (electricFieldAlpha lam) (-lam 0 / 2) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hcont : Continuous (fun u : ℝ => lam (max u 0)) :=
    hlam.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u 0
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) ε hε
  refine ⟨δ, hδ, fun t ht_ne hdist => ?_⟩
  have ht_ne' : t ≠ 0 := ht_ne
  rw [electricFieldAlpha_zero, sub_zero, smul_eq_mul, zero_add, Real.dist_eq]
  have hval : t⁻¹ * electricFieldAlpha lam t - (-lam 0 / 2) =
      -(1 / t ^ 2) * ∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0) := by
    rw [electricFieldAlpha, ite_eq_right_iff.mpr fun h => (ht_ne' h).elim,
      electricFieldDoublePrim_sub_const hlam t]
    field_simp [ht_ne']
    ring
  rw [hval, abs_mul, abs_neg, abs_div, abs_one, abs_sq, ← Real.norm_eq_abs]
  have h_outer := norm_double_integral_le (oscillation_bound_near_zero hdist hclose)
  calc (1 / t ^ 2) * ‖∫ s in (0 : ℝ)..t, ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0)‖
    _ ≤ (1 / t ^ 2) * ((ε / 2) * t ^ 2) := by gcongr
    _ = ε / 2 := by field_simp [pow_ne_zero 2 ht_ne']
    _ < ε := half_lt_self hε

/-- Global differentiability of `electricFieldAlpha` on $\mathbb{R}$. -/
theorem differentiable_electricFieldAlpha {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    Differentiable ℝ (electricFieldAlpha lam) := by
  intro t
  by_cases ht : t = 0
  · subst ht; exact (hasDerivAt_electricFieldAlpha_zero hlam).differentiableAt
  · exact (hasDerivAt_electricFieldAlpha_of_ne_zero_aux hlam ht).differentiableAt

/-- Continuity of `electricFieldAlpha` on $\mathbb{R}$. -/
theorem continuous_electricFieldAlpha {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    Continuous (electricFieldAlpha lam) :=
  (differentiable_electricFieldAlpha hlam).continuous

/-- Continuity of `deriv (electricFieldAlpha lam)` on $\mathbb{R}$ (`electricFieldAlpha` is
$C^1$). -/
theorem continuous_deriv_electricFieldAlpha {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    Continuous (deriv (electricFieldAlpha lam)) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, (hasDerivAt_electricFieldAlpha_zero hlam).deriv, Metric.tendsto_nhds_nhds]
    intro ε hε
    have hcont : Continuous (fun u : ℝ => lam (max u 0)) :=
      hlam.comp_continuous (continuous_id.max continuous_const) fun u => le_max_right u 0
    obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := 0)) (ε / 2)
      (by positivity)
    refine ⟨δ, hδ, fun s hs_dist => ?_⟩
    by_cases hs : s = 0
    · subst hs; rw [(hasDerivAt_electricFieldAlpha_zero hlam).deriv, dist_self]; exact hε
    · rw [(hasDerivAt_electricFieldAlpha_of_ne_zero_aux hlam hs).deriv, Real.dist_eq]
      let η : ℝ := ε / 2
      have hexpr : (electricFieldDoublePrim lam s - s * electricFieldPrim lam s) / s ^ 2 -
          (-lam 0 / 2) =
          ((∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)) -
            s * ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0)) / s ^ 2 := by
        rw [electricFieldDoublePrim_sub_const hlam s, electricFieldPrim_sub_const hlam s]
        field_simp [hs]
        ring
      rw [hexpr, abs_div, abs_sq]
      have hbound_u := oscillation_bound_near_zero hs_dist hclose
      have h1 : |s * ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0)| ≤ η * s ^ 2 := by
        rw [abs_mul, ← Real.norm_eq_abs (∫ u in (0 : ℝ)..s, _)]
        have hb := intervalIntegral.norm_integral_le_of_norm_le_const (hbound_u s right_mem_uIcc)
        rw [sub_zero] at hb
        calc |s| * ‖∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0)‖
          _ ≤ |s| * (η * |s|) := by gcongr
          _ = η * s ^ 2 := by rw [mul_left_comm, ← sq, sq_abs]
      have h2 : |∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)| ≤
          (η / 2) * s ^ 2 := by
        rw [← Real.norm_eq_abs]
        exact norm_double_integral_le hbound_u
      have hnum : |(∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)) -
          s * ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0)| ≤ (3 / 2 * η) * s ^ 2 := by
        calc _ ≤ |∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)| +
              |s * ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0)| := abs_sub _ _
          _ ≤ (η / 2) * s ^ 2 + η * s ^ 2 := add_le_add h2 h1
          _ = (3 / 2 * η) * s ^ 2 := by ring
      have hdiv : |(∫ r in (0 : ℝ)..s, ∫ u in (0 : ℝ)..r, (lam (max u 0) - lam 0)) -
          s * ∫ u in (0 : ℝ)..s, (lam (max u 0) - lam 0)| / s ^ 2 ≤ 3 / 2 * η := by
        calc _ ≤ ((3 / 2 * η) * s ^ 2) / s ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg s)
          _ = 3 / 2 * η := by field_simp [pow_ne_zero 2 hs]
      dsimp only [η] at hdiv
      linarith
  · have hev : deriv (electricFieldAlpha lam) =ᶠ[𝓝 t]
        fun s => (electricFieldDoublePrim lam s - s * electricFieldPrim lam s) / s ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds ht] with s hs
      exact (hasDerivAt_electricFieldAlpha_of_ne_zero_aux hlam hs).deriv
    have hc : ContinuousAt
        (fun s => (electricFieldDoublePrim lam s - s * electricFieldPrim lam s) / s ^ 2) t := by
      refine ContinuousAt.div ?_ (continuous_id.pow 2).continuousAt (pow_ne_zero 2 ht)
      exact (hasDerivAt_electricFieldDoublePrim hlam t).continuousAt.sub
        (continuousAt_id.mul (continuous_electricFieldPrim hlam).continuousAt)
    exact hc.congr hev.symm

/-- Asymptotic initial condition $\lim_{t \to 0^+} t\alpha'(t) = 0$ (`main.tex:974`). -/
theorem tendsto_mul_deriv_electricFieldAlpha {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    Tendsto (fun t => t * deriv (electricFieldAlpha lam) t) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous (fun t => t * deriv (electricFieldAlpha lam) t) :=
    continuous_id.mul (continuous_deriv_electricFieldAlpha hlam)
  have h0 : 0 * deriv (electricFieldAlpha lam) 0 = 0 := zero_mul _
  simpa [h0] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- Second derivative and ODE $t\alpha''(t) + 2\alpha'(t) = -\lambda(t)$ for $t > 0$
(`Eq_Coefficients_Electric_field`, `main.tex:972`). -/
theorem hasDerivAt_deriv_electricFieldAlpha {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    HasDerivAt (deriv (electricFieldAlpha lam))
      ((-lam t - 2 * deriv (electricFieldAlpha lam) t) / t) t := by
  have hev : deriv (electricFieldAlpha lam) =ᶠ[𝓝 t]
      fun s => (electricFieldDoublePrim lam s - s * electricFieldPrim lam s) / s ^ 2 := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact (hasDerivAt_electricFieldAlpha_of_ne_zero_aux hlam (mem_Ioi.mp hs).ne').deriv
  have hd_num : HasDerivAt
      (fun s => electricFieldDoublePrim lam s - s * electricFieldPrim lam s)
      (-t * lam t) t := by
    have h1 := hasDerivAt_electricFieldDoublePrim hlam t
    have h2 := (hasDerivAt_id t).mul (hasDerivAt_electricFieldPrim hlam t)
    refine (h1.sub h2).congr_deriv ?_
    simp only [id_eq, one_mul, max_eq_left ht.le]
    ring
  have hd_div := hd_num.div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht.ne')
  refine (hd_div.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [(hasDerivAt_electricFieldAlpha_of_ne_zero_aux hlam ht.ne').deriv]
  dsimp only [Pi.pow_apply, id_eq]
  field_simp [ht.ne']
  norm_num
  ring

/-- `electricFieldAlpha` satisfies $t\alpha''(t) + 2\alpha'(t) = -\lambda(t)$ for all $t > 0$. -/
theorem electricFieldAlpha_ode {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0))
    {t : ℝ} (ht : 0 < t) :
    t * deriv (deriv (electricFieldAlpha lam)) t + 2 * deriv (electricFieldAlpha lam) t =
      -lam t := by
  rw [(hasDerivAt_deriv_electricFieldAlpha hlam ht).deriv]
  field_simp [ht.ne']
  ring

/-- Initial value $\beta(0) = 0$. -/
@[simp]
theorem electricFieldBeta_zero (lam : ℝ → ℝ) : electricFieldBeta lam 0 = 0 := by
  simp [electricFieldBeta]

/-- Derivative of `electricFieldBeta`: $\beta'(t) = -t^2 \alpha'(t)^2$ (`main.tex:972`). -/
theorem hasDerivAt_electricFieldBeta {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) (t : ℝ) :
    HasDerivAt (electricFieldBeta lam) (-(t * deriv (electricFieldAlpha lam) t) ^ 2) t := by
  have hcont : Continuous (fun s => (s * deriv (electricFieldAlpha lam) s) ^ 2) :=
    (continuous_id.mul (continuous_deriv_electricFieldAlpha hlam)).pow 2
  exact (intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t)) hcont.continuousAt).neg

/-- Derivative equation $\beta'(t) = -t^2 \alpha'(t)^2$. -/
theorem electricFieldBeta_deriv {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) (t : ℝ) :
    deriv (electricFieldBeta lam) t = -t ^ 2 * deriv (electricFieldAlpha lam) t ^ 2 := by
  rw [(hasDerivAt_electricFieldBeta hlam t).deriv]
  ring

/-- Continuity of `electricFieldBeta` on $\mathbb{R}$. -/
theorem continuous_electricFieldBeta {lam : ℝ → ℝ} (hlam : ContinuousOn lam (Ici 0)) :
    Continuous (electricFieldBeta lam) :=
  Differentiable.continuous fun t => (hasDerivAt_electricFieldBeta hlam t).differentiableAt

end Papers.arxiv_2102_11795
