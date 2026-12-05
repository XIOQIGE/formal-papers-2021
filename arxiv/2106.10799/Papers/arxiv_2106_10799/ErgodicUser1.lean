module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmed Al Amin, Soo Young Shin, "Performance
   Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol", arXiv:2106.10799 (v1),
   https://arxiv.org/abs/2106.10799. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_10799.ProtocolModel
public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

/-!
# Closed-Form Ergodic Capacity of the Near User ($UE_1$) for CNOMA-IHS

This module establishes the Exponential-Rayleigh Shannon capacity integral identity and proves
Theorem 1 (closed-form ergodic capacity $C_{1}^{\mathrm{erg}}$ of the near user $UE_1$) for
the cooperative NOMA improved hybrid SWIPT (CNOMA-IHS) protocol of Ahmed Al Amin and Soo Young
Shin, *Performance Evaluation of Cooperative NOMA-based Improved Hybrid SWIPT Protocol*
(`arXiv:2106.10799v1`), under standard Lean axioms.

## Main declarations

* `eiTail`: Exponential-integral tail function $-\mathrm{Ei}(-1/x) e^{1/x}$, together with its
  identification $e^{1/x} E_1(1/x)$, positivity, and strict monotonicity on $(0, \infty)$.
* `integrable_log_one_add_mul_expMeasure`, `integral_log_one_add_mul_expMeasure`: Integrability
  and exact evaluation $\int \log(1 + a x)\,d\mathrm{Exp}(r)(x) = \mathrm{eiTail}(a / r)$ for
  $r > 0$ and $a > 0$.
* `integrable_logb_two_one_add_mul_of_hasLaw_exp`, `integral_logb_two_one_add_mul_of_hasLaw_exp`:
  Base-2 Shannon capacity expectation $\mathbb{E}[\log_2(1 + a X)] = \mathrm{eiTail}(a / r) / \ln 2$
  for exponentially distributed random variables.
* `ergodicCapUE1Paper`, `expectedCapX4_eq`, `ergodicCapUE1_eq_paper_of_perfectSIC`: Closed-form
  ergodic capacity $C_1^{\mathrm{erg}}$ of $UE_1$ under perfect successive interference
  cancellation ($\beta = 0$).
* `ergodicCapUE1_eq_of_eq9`, `ergodicCapUE1_eq9_lt_paper`: Closed-form ergodic capacity under the
  printed Equation (9) SINR formula and proof that it is strictly smaller than $C_1^{\mathrm{erg}}$.
* `ergodicCapUE1_eq_of_imperfectSIC`, `ergodicCapUE1_imperfectSIC_lt_paper`: Closed-form
  ergodic capacity under physical imperfect SIC ($\beta > 0$) and strict degradation relative to
  $C_1^{\mathrm{erg}}$.
* Benchmark specializations on `paperBenchmarkChannel`, `paperBenchmarkPerfectSicConfig`, and
  `paperBenchmarkConfig`.

## Source correspondence

* Section 2.3 (Channel Capacities of CNOMA-IHS), Equation (22):
  $C_1 = \mathbb{E}[C_{x_2}] + \mathbb{E}[C_{x_4}]$.
* Section 2.3, Theorem 1, Equation (25): `eiTail`, `ergodicCapUE1Paper`, `expectedCapX4_eq`, and
  `ergodicCapUE1_eq_paper_of_perfectSIC`.
* Section 3 (Result Analysis): `ergodicCapUE1_paperBenchmarkPerfectSic`,
  `ergodicCapUE1_paperBenchmarkImperfectSic`, `ergodicCapUE1_paperBenchmarkImperfectSic_lt_paper`,
  and `ergodicCapUE1_paperBenchmarkEq9_lt_paper`.

## Formalization notes

* Equation (9) vs. Theorem 1: Theorem 1 evaluates $\mathbb{E}[C_{x_2}]$ using the perfect-SIC
  ($\beta = 0$) SNR $A = (1 - \delta)\rho |h_{S,1}|^2 p_N$ (`sinrX2Phase1Perfect`) rather than
  the printed Equation (9) formula $\gamma_{x_2}^{t_1} = \frac{(1 - \delta)\rho |h_{S,1}|^2 p_N}
  {(1 - \delta) + 1}$ (`sinrX2Phase1Paper`), which omits the residual SIC term and yields a
  strictly smaller ergodic capacity (`ergodicCapUE1_eq_of_eq9`, `ergodicCapUE1_eq9_lt_paper`).
* Imperfect SIC ($\beta > 0$) in Theorem 1: For general $\beta > 0$ (`sinrX2Phase1Phys`), the
  post-SIC SINR of $x_2$ includes residual interference $\beta^2 (1 - \delta)\rho |h_{S,1}|^2 p_F$
  from Equation (8), producing the difference-of-$\mathrm{Ei}$ closed form
  `ergodicCapUE1_eq_of_imperfectSIC`, which is strictly below Equation (25) when $\beta > 0$ and
  $p_F > 0$ (`ergodicCapUE1_imperfectSIC_lt_paper`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2106_10799

/-! ### Exponential-Rayleigh Shannon Capacity Integrals -/

/-- Exponential-integral tail function $-\mathrm{Ei}(-1/x) e^{1/x}$ appearing in Rayleigh-fading
ergodic Shannon capacity formulas. -/
noncomputable def eiTail (x : ℝ) : ℝ :=
  -Real.cauchyExpIntegral (-1 / x) * Real.exp (1 / x)

/-- Definitional equation for `eiTail`. -/
theorem eiTail_def (x : ℝ) :
    eiTail x = -Real.cauchyExpIntegral (-1 / x) * Real.exp (1 / x) := rfl

/-- Simplification rule for `eiTail`. -/
@[simp, grind =]
theorem eiTail_apply (x : ℝ) :
    eiTail x = -Real.cauchyExpIntegral (-1 / x) * Real.exp (1 / x) := rfl

/-- For every $x > 0$, `eiTail x` equals $e^{1/x} E_1(1/x)$. -/
theorem eiTail_eq_expIntegralE1_mul {x : ℝ} (hx : 0 < x) :
    eiTail x = Real.exp (1 / x) * Real.expIntegralE1 (1 / x) := by
  rw [eiTail_apply, show (-1 : ℝ) / x = -(1 / x) by ring,
    Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 (one_div_pos.mpr hx)]
  ring

/-- Positivity of `eiTail x` for every $x > 0$. -/
theorem eiTail_pos {x : ℝ} (hx : 0 < x) : 0 < eiTail x := by
  rw [eiTail_eq_expIntegralE1_mul hx]
  exact mul_pos (Real.exp_pos (1 / x)) (Real.expIntegralE1_pos (one_div_pos.mpr hx))

private lemma integral_lt_of_ae_lt {α : Type*} [MeasurableSpace α] {μ : Measure α} [NeZero μ]
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hfg : ∀ᵐ a ∂μ, f a < g a) :
    ∫ a, f a ∂μ < ∫ a, g a ∂μ := by
  have hle : f ≤ᵐ[μ] g := hfg.mono fun _ h ↦ h.le
  refine (integral_mono_ae hf hg hle).lt_of_ne fun heq ↦ ?_
  have hae : f =ᵐ[μ] g := (integral_eq_iff_of_ae_le hf hg hle).mp heq
  obtain ⟨a, ha1, ha2⟩ := (hfg.and hae).exists
  exact ha1.ne ha2

/-- Integrability of $x \mapsto \log(1 + a x)$ against `expMeasure r` for $r > 0$ and $a \ge 0$. -/
theorem integrable_log_one_add_mul_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    Integrable (fun x : ℝ ↦ Real.log (1 + a * x)) (expMeasure r) := by
  rw [TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr]
  have hpow : IntegrableOn (fun x : ℝ ↦ r * Real.exp (-(r * x)) * x) (Ioi 0) := by
    simpa [smul_eq_mul, mul_assoc] using
      (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
        (fun x : ℝ ↦ x ^ 1)).mp (TauCeti.Probability.integrable_pow_expMeasure hr 1)
  have hlin : IntegrableOn (fun x : ℝ ↦ a * (r * Real.exp (-(r * x)) * x)) (Ioi 0) :=
    hpow.const_mul a
  refine hlin.mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x)
  have h1ax : 0 < 1 + a * x := by positivity
  have hlog_nn : 0 ≤ Real.log (1 + a * x) := Real.log_nonneg (by linarith [mul_nonneg ha hx.le])
  have hlog_le : Real.log (1 + a * x) ≤ a * x := by
    linarith [Real.log_le_sub_one_of_pos h1ax]
  rw [smul_eq_mul, Real.norm_of_nonneg (by positivity)]
  calc r * Real.exp (-(r * x)) * Real.log (1 + a * x)
    _ ≤ r * Real.exp (-(r * x)) * (a * x) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    _ = a * (r * Real.exp (-(r * x)) * x) := by ring

private lemma hasDerivAt_log_one_add_mul_antideriv {r a x : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hx : 0 ≤ x) :
    HasDerivAt
      (fun t : ℝ ↦ -Real.exp (-(r * t)) * Real.log (1 + a * t) -
        Real.exp (r / a) * Real.expIntegralE1 (r * (t + 1 / a)))
      (r * Real.exp (-(r * x)) * Real.log (1 + a * x)) x := by
  have h1ax : 0 < 1 + a * x := by positivity
  have hu : 0 < r * (x + 1 / a) := by positivity
  have hd_exp : HasDerivAt (fun t : ℝ ↦ -Real.exp (-(r * t))) (r * Real.exp (-(r * x))) x := by
    have h : HasDerivAt (fun t : ℝ ↦ -Real.exp ((-r) * id t))
        (-(Real.exp ((-r) * id x) * ((-r) * 1))) x :=
      ((hasDerivAt_id x).const_mul (-r)).exp.neg
    simpa [neg_mul, mul_comm] using h
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a * t)) (a / (1 + a * x)) x := by
    simpa using (((hasDerivAt_id x).const_mul a).const_add 1).log h1ax.ne'
  have hd_u : HasDerivAt (fun t : ℝ ↦ r * (t + 1 / a)) r x := by
    simpa using ((hasDerivAt_id x).add_const (1 / a)).const_mul r
  have hd_ei : HasDerivAt (fun t : ℝ ↦ Real.expIntegralE1 (r * (t + 1 / a)))
      ((-Real.exp (-(r * (x + 1 / a))) / (r * (x + 1 / a))) * r) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_expIntegralE1 hu).comp x hd_u
  refine ((hd_exp.mul hd_log).sub (hd_ei.const_mul (Real.exp (r / a)))).congr_deriv ?_
  have hexp_prod : Real.exp (r / a) * Real.exp (-(r * (x + 1 / a))) = Real.exp (-(r * x)) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [ha.ne']
    ring
  calc r * Real.exp (-(r * x)) * Real.log (1 + a * x) +
        -Real.exp (-(r * x)) * (a / (1 + a * x)) -
        Real.exp (r / a) * ((-Real.exp (-(r * (x + 1 / a))) / (r * (x + 1 / a))) * r)
    _ = r * Real.exp (-(r * x)) * Real.log (1 + a * x) -
        Real.exp (-(r * x)) * (a / (1 + a * x)) +
        (Real.exp (r / a) * Real.exp (-(r * (x + 1 / a)))) * (r / (r * (x + 1 / a))) := by ring
    _ = r * Real.exp (-(r * x)) * Real.log (1 + a * x) -
        Real.exp (-(r * x)) * (a / (1 + a * x)) +
        Real.exp (-(r * x)) * (r / (r * (x + 1 / a))) := by rw [hexp_prod]
    _ = r * Real.exp (-(r * x)) * Real.log (1 + a * x) := by
        have hrat : r / (r * (x + 1 / a)) = a / (1 + a * x) := by
          field_simp [hr.ne', ha.ne', h1ax.ne']
          ring
        rw [hrat]
        ring

/-- Evaluation of the Exponential-Rayleigh Shannon capacity integral:
$\int \log(1 + a x)\,d\mathrm{Exp}(r)(x) = \mathrm{eiTail}(a / r)$ for $r > 0$ and $a > 0$. -/
theorem integral_log_one_add_mul_expMeasure {r a : ℝ} (hr : 0 < r) (ha : 0 < a) :
    ∫ x : ℝ, Real.log (1 + a * x) ∂(expMeasure r) = eiTail (a / r) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  simp only [smul_eq_mul]
  let f : ℝ → ℝ := fun x ↦ r * Real.exp (-(r * x)) * Real.log (1 + a * x)
  have hf_int : IntegrableOn f (Ioi 0) := by
    have h := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hr
      (fun x : ℝ ↦ Real.log (1 + a * x))).mp (integrable_log_one_add_mul_expMeasure hr ha.le)
    simpa [f, smul_eq_mul] using h
  have hlim_int : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, f x) atTop (𝓝 (∫ x in Ioi 0, f x)) :=
    intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hf_int tendsto_id
  let F : ℝ → ℝ := fun x ↦ -Real.exp (-(r * x)) * Real.log (1 + a * x) -
    Real.exp (r / a) * Real.expIntegralE1 (r * (x + 1 / a))
  have hF0 : F 0 = -(Real.exp (r / a) * Real.expIntegralE1 (r / a)) := by
    simp [F, ← div_eq_mul_inv]
  have hlim1 : Tendsto (fun R : ℝ ↦ Real.exp (-(r * R)) * Real.log (1 + a * R)) atTop (𝓝 0) := by
    have hbase : Tendsto (fun R : ℝ ↦ (a / r) * ((r * R) * Real.exp (-(r * R)))) atTop (𝓝 0) := by
      have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_id.const_mul_atTop hr)
      simpa using (h1.const_mul (a / r))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact mul_nonneg (Real.exp_pos _).le (Real.log_nonneg (by linarith [mul_nonneg ha.le hR]))
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have h1aR : 0 < 1 + a * R := by positivity
      have hle : Real.log (1 + a * R) ≤ a * R := by linarith [Real.log_le_sub_one_of_pos h1aR]
      calc Real.exp (-(r * R)) * Real.log (1 + a * R)
        _ ≤ Real.exp (-(r * R)) * (a * R) := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
        _ = (a / r) * ((r * R) * Real.exp (-(r * R))) := by
          field_simp [hr.ne']
  have hlim2 : Tendsto (fun R : ℝ ↦ Real.expIntegralE1 (r * (R + 1 / a))) atTop (𝓝 0) := by
    have hbase : Tendsto (fun R : ℝ ↦ Real.exp (-(r * R)) / (r / a)) atTop (𝓝 0) := by
      have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hr)
      simpa using h1.div_const (r / a)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbase ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      exact (Real.expIntegralE1_pos (by positivity)).le
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hu : 0 < r * (R + 1 / a) := by positivity
      have hle_u : r / a ≤ r * (R + 1 / a) := by
        calc r / a = r * (0 + 1 / a) := by ring
          _ ≤ r * (R + 1 / a) := mul_le_mul_of_nonneg_left (by linarith) hr.le
      have hexp_le : Real.exp (-(r * (R + 1 / a))) ≤ Real.exp (-(r * R)) := by
        apply Real.exp_le_exp.mpr
        have hpos : 0 < r / a := div_pos hr ha
        linarith [show -(r * (R + 1 / a)) = -(r * R) - r / a by ring]
      calc Real.expIntegralE1 (r * (R + 1 / a))
        _ ≤ Real.exp (-(r * (R + 1 / a))) / (r * (R + 1 / a)) :=
          Real.expIntegralE1_le_exp_neg_div hu
        _ ≤ Real.exp (-(r * R)) / (r / a) :=
          div_le_div₀ (Real.exp_pos _).le hexp_le (div_pos hr ha) hle_u
  have hlim_F : Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, f x) atTop
      (𝓝 (Real.exp (r / a) * Real.expIntegralE1 (r / a))) := by
    have hlim_sub : Tendsto (fun R : ℝ ↦ Real.exp (r / a) * Real.expIntegralE1 (r / a) -
        Real.exp (-(r * R)) * Real.log (1 + a * R) -
        Real.exp (r / a) * Real.expIntegralE1 (r * (R + 1 / a))) atTop
        (𝓝 (Real.exp (r / a) * Real.expIntegralE1 (r / a))) := by
      simpa using ((tendsto_const_nhds.sub hlim1).sub (hlim2.const_mul (Real.exp (r / a))))
    refine hlim_sub.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hint_0R : IntervalIntegrable f volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr (hf_int.mono_set Ioc_subset_Ioi_self)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (fun x hx ↦ ?_) hint_0R
    · rw [hftc, hF0]
      dsimp [F]
      ring
    · rw [uIcc_of_le hR] at hx
      exact hasDerivAt_log_one_add_mul_antideriv hr ha hx.1
  have heq := tendsto_nhds_unique hlim_int hlim_F
  rw [heq, ← one_div_div a r, eiTail_eq_expIntegralE1_mul (div_pos ha hr)]

/-- Evaluation of $\int \log(1 + a x)\,d\mathrm{Exp}(r)(x) = \mathrm{eiTail}(a / r)$ for
$r > 0$ and $a \ge 0$. -/
theorem integral_log_one_add_mul_expMeasure_of_nonneg {r a : ℝ} (hr : 0 < r) (ha : 0 ≤ a) :
    ∫ x : ℝ, Real.log (1 + a * x) ∂(expMeasure r) = eiTail (a / r) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [eiTail_apply]
  · exact integral_log_one_add_mul_expMeasure hr ha_pos

/-- Strict monotonicity of `eiTail` on $(0, \infty)$. -/
theorem eiTail_strictMonoOn : StrictMonoOn eiTail (Ioi 0) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have hx₁' : 0 < x₁ := hx₁
  have hx₂' : 0 < x₂ := hx₂
  let μ : Measure ℝ := expMeasure 1
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure zero_lt_one
  have hi1 : ∫ t : ℝ, Real.log (1 + x₁ * t) ∂μ = eiTail x₁ := by
    simpa [μ] using integral_log_one_add_mul_expMeasure zero_lt_one hx₁'
  have hi2 : ∫ t : ℝ, Real.log (1 + x₂ * t) ∂μ = eiTail x₂ := by
    simpa [μ] using integral_log_one_add_mul_expMeasure zero_lt_one hx₂'
  rw [← hi1, ← hi2]
  refine integral_lt_of_ae_lt
    (integrable_log_one_add_mul_expMeasure zero_lt_one hx₁'.le)
    (integrable_log_one_add_mul_expMeasure zero_lt_one hx₂'.le) ?_
  filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with t (ht : 0 < t)
  exact Real.log_lt_log (by positivity) (by nlinarith)

private lemma integrable_log_one_add_mul_of_hasLaw_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hX : HasLaw X (expMeasure r) P) :
    Integrable (fun ω ↦ Real.log (1 + a * X ω)) P :=
  hX.integrable_fun_comp (integrable_log_one_add_mul_expMeasure hr ha)

private lemma integral_log_one_add_mul_of_hasLaw_exp_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hX : HasLaw X (expMeasure r) P) :
    ∫ ω, Real.log (1 + a * X ω) ∂P = eiTail (a / r) := by
  have hcomp := hX.integral_comp (f := fun x : ℝ ↦ Real.log (1 + a * x))
    (Measurable.aestronglyMeasurable (by fun_prop))
  change ∫ ω, Real.log (1 + a * X ω) ∂P = ∫ x, Real.log (1 + a * x) ∂expMeasure r at hcomp
  rw [hcomp, integral_log_one_add_mul_expMeasure_of_nonneg hr ha]

/-- Integrability of $\omega \mapsto \log_2(1 + a X(\omega))$ when $X \sim \mathrm{Exp}(r)$
with $r > 0$ and $a \ge 0$. -/
theorem integrable_logb_two_one_add_mul_of_hasLaw_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hX : HasLaw X (expMeasure r) P) :
    Integrable (fun ω ↦ Real.logb 2 (1 + a * X ω)) P := by
  simpa [Real.logb] using (integrable_log_one_add_mul_of_hasLaw_exp hr ha hX).div_const (Real.log 2)

/-- Expected base-2 Shannon capacity $\mathbb{E}[\log_2(1 + a X)] = \mathrm{eiTail}(a / r) / \ln 2$
for $X \sim \mathrm{Exp}(r)$ with $r > 0$ and $a > 0$. -/
theorem integral_logb_two_one_add_mul_of_hasLaw_exp
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 < a) (hX : HasLaw X (expMeasure r) P) :
    ∫ ω, Real.logb 2 (1 + a * X ω) ∂P = eiTail (a / r) / Real.log 2 := by
  simp only [Real.logb, integral_div]
  rw [integral_log_one_add_mul_of_hasLaw_exp_of_nonneg hr ha.le hX]

/-- Expected base-2 Shannon capacity $\mathbb{E}[\log_2(1 + a X)] = \mathrm{eiTail}(a / r) / \ln 2$
for $X \sim \mathrm{Exp}(r)$ with $r > 0$ and $a \ge 0$. -/
theorem integral_logb_two_one_add_mul_of_hasLaw_exp_of_nonneg
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ} {r a : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hX : HasLaw X (expMeasure r) P) :
    ∫ ω, Real.logb 2 (1 + a * X ω) ∂P = eiTail (a / r) / Real.log 2 := by
  simp only [Real.logb, integral_div]
  rw [integral_log_one_add_mul_of_hasLaw_exp_of_nonneg hr ha hX]

/-! ### Closed-Form Ergodic Capacity of $UE_1$ -/

/-- Closed-form analytical ergodic capacity of the near user $UE_1$:
$$C_{1}^{\mathrm{erg}} = \frac{1 - \theta}{3 \ln 2} \mathrm{eiTail}\big((1 - \delta)\lambda_{S,1}
\rho p_N\big) + \frac{1 - \theta}{3 \ln 2} \mathrm{eiTail}\big(\lambda_{S,1}\rho p_N\big).$$ -/
noncomputable def ergodicCapUE1Paper (θ δ «λS1» ρ pN : ℝ) : ℝ :=
  ((1 - θ) / (3 * Real.log 2)) * eiTail ((1 - δ) * «λS1» * ρ * pN) +
    ((1 - θ) / (3 * Real.log 2)) * eiTail («λS1» * ρ * pN)

/-- Definitional equation for `ergodicCapUE1Paper`. -/
theorem ergodicCapUE1Paper_def (θ δ «λS1» ρ pN : ℝ) :
    ergodicCapUE1Paper θ δ «λS1» ρ pN =
      ((1 - θ) / (3 * Real.log 2)) * eiTail ((1 - δ) * «λS1» * ρ * pN) +
        ((1 - θ) / (3 * Real.log 2)) * eiTail («λS1» * ρ * pN) := rfl

/-- Simplification rule for `ergodicCapUE1Paper`. -/
@[simp, grind =]
theorem ergodicCapUE1Paper_apply (θ δ «λS1» ρ pN : ℝ) :
    ergodicCapUE1Paper θ δ «λS1» ρ pN =
      ((1 - θ) / (3 * Real.log 2)) * eiTail ((1 - δ) * «λS1» * ρ * pN) +
        ((1 - θ) / (3 * Real.log 2)) * eiTail («λS1» * ρ * pN) := rfl

private lemma isProbabilityMeasure_of_channel {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (ch : RayleighRelayChannel Ω) [hch : IsRayleighRelayChannel ch P] :
    IsProbabilityMeasure P := by
  have hmem : IsProbabilityMeasure (expMeasure ch.«λS1»⁻¹) :=
    isProbabilityMeasure_expMeasure (inv_pos.mpr («λS1_pos» (ch := ch) (P := P)))
  exact hch.hS1_law.isProbabilityMeasure

private lemma integrable_slot_logb_two_hS1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [hch : IsRayleighRelayChannel ch P]
    (θ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    Integrable (fun ω ↦ ((1 - θ) / 3) * Real.logb 2 (1 + c * ‖ch.hS1 ω‖ ^ 2)) P :=
  (integrable_logb_two_one_add_mul_of_hasLaw_exp
    (inv_pos.mpr («λS1_pos» (ch := ch) (P := P))) hc hch.hS1_law).const_mul ((1 - θ) / 3)

private lemma integral_slot_logb_two_hS1 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [hch : IsRayleighRelayChannel ch P]
    (θ : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∫ ω, ((1 - θ) / 3) * Real.logb 2 (1 + c * ‖ch.hS1 ω‖ ^ 2) ∂P =
      ((1 - θ) / (3 * Real.log 2)) * eiTail (c * ch.«λS1») := by
  rw [integral_const_mul, integral_logb_two_one_add_mul_of_hasLaw_exp_of_nonneg
    (inv_pos.mpr («λS1_pos» (ch := ch) (P := P))) hc hch.hS1_law, div_inv_eq_mul]
  ring

private lemma instCapX4_eq_slot_logb (θ pN ρ : ℝ) (hS1 : ℂ) :
    instCapX4 θ pN ρ hS1 = ((1 - θ) / 3) * Real.logb 2 (1 + (pN * ρ) * ‖hS1‖ ^ 2) := by
  simp only [instCapX4_apply, sinrX4Phase2_apply]
  congr 2
  ring

/-- Integrability of the phase-2 near-user capacity `instCapX4` over a Rayleigh relay channel. -/
theorem integrable_instCapX4 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (θ : ℝ) {pN ρ : ℝ} (hpN : 0 ≤ pN) (hρ : 0 ≤ ρ) :
    Integrable (fun ω ↦ instCapX4 θ pN ρ (ch.hS1 ω)) P := by
  simp_rw [instCapX4_eq_slot_logb]
  exact integrable_slot_logb_two_hS1 ch θ (mul_nonneg hpN hρ)

/-- Closed-form expected phase-2 capacity $\mathbb{E}[C_{x_4}]$ at the near user $UE_1$:
$\mathbb{E}[C_{x_4}] = \frac{1 - \theta}{3 \ln 2} \mathrm{eiTail}(\lambda_{S,1}\rho p_N)$. -/
theorem expectedCapX4_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (θ : ℝ) {pN ρ : ℝ} (hpN : 0 < pN) (hρ : 0 < ρ) :
    ∫ ω, instCapX4 θ pN ρ (ch.hS1 ω) ∂P =
      ((1 - θ) / (3 * Real.log 2)) * eiTail (ch.«λS1» * ρ * pN) := by
  simp_rw [instCapX4_eq_slot_logb]
  rw [integral_slot_logb_two_hS1 ch θ (mul_pos hpN hρ).le,
    show (pN * ρ) * ch.«λS1» = ch.«λS1» * ρ * pN by ring]

private lemma instCapX2_perfect_eq_slot_logb (θ δ ρ pN : ℝ) (hS1 : ℂ) :
    instCapX2 θ (sinrX2Phase1Perfect δ ρ pN hS1) =
      ((1 - θ) / 3) * Real.logb 2 (1 + ((1 - δ) * ρ * pN) * ‖hS1‖ ^ 2) := by
  simp only [instCapX2_apply, sinrX2Phase1Perfect_apply]
  congr 2
  ring

/-- Integrability of the perfect-SIC phase-1 near-user capacity `instCapX2` over a Rayleigh relay
channel. -/
theorem integrable_instCapX2_perfect {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (θ : ℝ) {δ ρ pN : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) :
    Integrable (fun ω ↦ instCapX2 θ (sinrX2Phase1Perfect δ ρ pN (ch.hS1 ω))) P := by
  simp_rw [instCapX2_perfect_eq_slot_logb]
  exact integrable_slot_logb_two_hS1 ch θ
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ) hρ) hpN)

/-- Closed-form ergodic capacity of the near user $UE_1$ under perfect SIC ($\beta = 0$),
matching `ergodicCapUE1Paper`. -/
theorem ergodicCapUE1_eq_paper_of_perfectSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (θ : ℝ) {δ ρ pN : ℝ} (hδ : δ < 1) (hρ : 0 < ρ) (hpN : 0 < pN) :
    ∫ ω, (instCapX2 θ (sinrX2Phase1Perfect δ ρ pN (ch.hS1 ω)) +
        instCapX4 θ pN ρ (ch.hS1 ω)) ∂P =
      ergodicCapUE1Paper θ δ ch.«λS1» ρ pN := by
  rw [integral_add (integrable_instCapX2_perfect ch θ hδ.le hρ.le hpN.le)
    (integrable_instCapX4 ch θ hpN.le hρ.le), expectedCapX4_eq ch θ hpN hρ]
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hc : 0 ≤ (1 - δ) * ρ * pN := by positivity
  simp_rw [instCapX2_perfect_eq_slot_logb]
  rw [integral_slot_logb_two_hS1 ch θ hc, ergodicCapUE1Paper_apply,
    show ((1 - δ) * ρ * pN) * ch.«λS1» = (1 - δ) * ch.«λS1» * ρ * pN by ring]

/-- Closed-form ergodic capacity of the near user $UE_1$ under the printed SINR formula
`sinrX2Phase1Paper`, replacing $(1 - \delta)$ with $\frac{1 - \delta}{2 - \delta}$. -/
theorem ergodicCapUE1_eq_of_eq9 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (θ : ℝ) {δ ρ pN : ℝ} (hδ : δ < 1) (hρ : 0 < ρ) (hpN : 0 < pN) :
    ∫ ω, (instCapX2 θ (sinrX2Phase1Paper δ ρ pN (ch.hS1 ω)) +
        instCapX4 θ pN ρ (ch.hS1 ω)) ∂P =
      ((1 - θ) / (3 * Real.log 2)) *
        eiTail (((1 - δ) / (2 - δ)) * ch.«λS1» * ρ * pN) +
      ((1 - θ) / (3 * Real.log 2)) * eiTail (ch.«λS1» * ρ * pN) := by
  have h : (fun ω ↦ instCapX2 θ (sinrX2Phase1Paper δ ρ pN (ch.hS1 ω))) =
      fun ω ↦ ((1 - θ) / 3) *
        Real.logb 2 (1 + (((1 - δ) / (2 - δ)) * ρ * pN) * ‖ch.hS1 ω‖ ^ 2) := by
    ext ω
    simp only [instCapX2_apply, sinrX2Phase1Paper_apply]
    congr 2
    ring
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h2δ : 0 < 2 - δ := by linarith
  have hc : 0 ≤ ((1 - δ) / (2 - δ)) * ρ * pN := by positivity
  have hint2 : Integrable (fun ω ↦ instCapX2 θ (sinrX2Phase1Paper δ ρ pN (ch.hS1 ω))) P := by
    rw [h]
    exact integrable_slot_logb_two_hS1 ch θ hc
  rw [integral_add hint2 (integrable_instCapX4 ch θ hpN.le hρ.le),
    expectedCapX4_eq ch θ hpN hρ, h, integral_slot_logb_two_hS1 ch θ hc,
    show (((1 - δ) / (2 - δ)) * ρ * pN) * ch.«λS1» =
      ((1 - δ) / (2 - δ)) * ch.«λS1» * ρ * pN by ring]

/-- For $\theta < 1$, $\delta < 1$, $\rho > 0$, and $p_N > 0$, the ergodic capacity computed with
the printed SINR formula `sinrX2Phase1Paper` is strictly smaller than `ergodicCapUE1Paper`. -/
theorem ergodicCapUE1_eq9_lt_paper_of_lt_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    {θ δ ρ pN : ℝ} (hθ : θ < 1) (hδ : δ < 1) (hρ : 0 < ρ) (hpN : 0 < pN) :
    ∫ ω, (instCapX2 θ (sinrX2Phase1Paper δ ρ pN (ch.hS1 ω)) +
        instCapX4 θ pN ρ (ch.hS1 ω)) ∂P <
      ergodicCapUE1Paper θ δ ch.«λS1» ρ pN := by
  rw [ergodicCapUE1_eq_of_eq9 ch θ hδ hρ hpN, ergodicCapUE1Paper_apply]
  have hlam : 0 < ch.«λS1» := «λS1_pos» (ch := ch) (P := P)
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have h2δ : 1 < 2 - δ := by linarith
  set gEq9 : ℝ := ((1 - δ) / (2 - δ)) * ch.«λS1» * ρ * pN
  set gPap : ℝ := (1 - δ) * ch.«λS1» * ρ * pN
  have hgEq9_pos : 0 < gEq9 := by positivity
  have hg_lt : gEq9 < gPap := by
    have hdiv : (1 - δ) / (2 - δ) < 1 - δ := div_lt_self h1δ h2δ
    have hpos : 0 < ch.«λS1» * ρ * pN := by positivity
    simpa [gEq9, gPap, mul_assoc] using mul_lt_mul_of_pos_right hdiv hpos
  have hei_lt : eiTail gEq9 < eiTail gPap :=
    eiTail_strictMonoOn hgEq9_pos (hgEq9_pos.trans hg_lt) hg_lt
  have hpref : 0 < (1 - θ) / (3 * Real.log 2) :=
    div_pos (sub_pos.mpr hθ) (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  linarith [mul_lt_mul_of_pos_left hei_lt hpref]

/-- For $\theta < 1$, $0 < \delta < 1$, $\rho > 0$, and $p_N > 0$, the ergodic capacity computed
with the printed SINR formula `sinrX2Phase1Paper` is strictly smaller than
`ergodicCapUE1Paper`. -/
theorem ergodicCapUE1_eq9_lt_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    {θ δ ρ pN : ℝ} (hθ : θ < 1) (_hδ0 : 0 < δ) (hδ1 : δ < 1) (hρ : 0 < ρ) (hpN : 0 < pN) :
    ∫ ω, (instCapX2 θ (sinrX2Phase1Paper δ ρ pN (ch.hS1 ω)) +
        instCapX4 θ pN ρ (ch.hS1 ω)) ∂P <
      ergodicCapUE1Paper θ δ ch.«λS1» ρ pN :=
  ergodicCapUE1_eq9_lt_paper_of_lt_one ch hθ hδ1 hρ hpN

private lemma instCapX2_phys_eq_sub {θ δ β ρ pN pF : ℝ}
    (hδ : δ ≤ 1) (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) (hS1 : ℂ) :
    instCapX2 θ (sinrX2Phase1Phys δ β ρ pN pF hS1) =
      ((1 - θ) / 3) *
        Real.logb 2 (1 + ((1 - δ) * ρ * (pN + β ^ 2 * pF)) * ‖hS1‖ ^ 2) -
      ((1 - θ) / 3) *
        Real.logb 2 (1 + (β ^ 2 * (1 - δ) * ρ * pF) * ‖hS1‖ ^ 2) := by
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  have hden : 0 < β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pF + 1 := by positivity
  have hnum : 0 < 1 + ((1 - δ) * ρ * (pN + β ^ 2 * pF)) * ‖hS1‖ ^ 2 := by positivity
  have hden' : 0 < 1 + (β ^ 2 * (1 - δ) * ρ * pF) * ‖hS1‖ ^ 2 := by positivity
  have hdiv_eq : 1 + ((1 - δ) * ρ * ‖hS1‖ ^ 2 * pN) /
      (β ^ 2 * (1 - δ) * ρ * ‖hS1‖ ^ 2 * pF + 1) =
      (1 + ((1 - δ) * ρ * (pN + β ^ 2 * pF)) * ‖hS1‖ ^ 2) /
        (1 + (β ^ 2 * (1 - δ) * ρ * pF) * ‖hS1‖ ^ 2) := by
    field_simp [hden.ne', hden'.ne']
    ring
  simp only [instCapX2_apply, sinrX2Phase1Phys_apply, Real.logb]
  rw [hdiv_eq, Real.log_div hnum.ne' hden'.ne']
  ring

/-- Integrability of the physical post-SIC phase-1 near-user capacity `instCapX2` over a
Rayleigh relay channel. -/
theorem integrable_instCapX2_phys {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (θ : ℝ) {δ β ρ pN pF : ℝ} (hδ : δ ≤ 1) (hρ : 0 ≤ ρ) (hpN : 0 ≤ pN) (hpF : 0 ≤ pF) :
    Integrable (fun ω ↦ instCapX2 θ (sinrX2Phase1Phys δ β ρ pN pF (ch.hS1 ω))) P := by
  simp_rw [instCapX2_phys_eq_sub hδ hρ hpN hpF]
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ
  have hc1 : 0 ≤ (1 - δ) * ρ * (pN + β ^ 2 * pF) := by positivity
  have hc2 : 0 ≤ β ^ 2 * (1 - δ) * ρ * pF := by positivity
  exact (integrable_slot_logb_two_hS1 ch θ hc1).sub (integrable_slot_logb_two_hS1 ch θ hc2)

private lemma integral_slot_logb_two_hS1_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [hch : IsRayleighRelayChannel ch P]
    (θ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ ω, ((1 - θ) / 3) * Real.logb 2 (1 + c * ‖ch.hS1 ω‖ ^ 2) ∂P =
      ((1 - θ) / (3 * Real.log 2)) * eiTail (c * ch.«λS1») := by
  rw [integral_const_mul, integral_logb_two_one_add_mul_of_hasLaw_exp
    (inv_pos.mpr («λS1_pos» (ch := ch) (P := P))) hc hch.hS1_law, div_inv_eq_mul]
  ring

/-- Closed-form ergodic capacity of the near user $UE_1$ under physical imperfect SIC ($\beta > 0$)
using `sinrX2Phase1Phys`. -/
theorem ergodicCapUE1_eq_of_imperfectSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (θ : ℝ) {δ β ρ pN pF : ℝ}
    (hδ : δ < 1) (hβ : 0 < β) (hρ : 0 < ρ) (hpN : 0 < pN) (hpF : 0 < pF) :
    ∫ ω, (instCapX2 θ (sinrX2Phase1Phys δ β ρ pN pF (ch.hS1 ω)) +
        instCapX4 θ pN ρ (ch.hS1 ω)) ∂P =
      ((1 - θ) / (3 * Real.log 2)) *
        (eiTail ((1 - δ) * ch.«λS1» * ρ * (pN + β ^ 2 * pF)) -
          eiTail (β ^ 2 * (1 - δ) * ch.«λS1» * ρ * pF)) +
      ((1 - θ) / (3 * Real.log 2)) * eiTail (ch.«λS1» * ρ * pN) := by
  have h1δ : 0 < 1 - δ := sub_pos.mpr hδ
  have hc1 : 0 < (1 - δ) * ρ * (pN + β ^ 2 * pF) := by positivity
  have hc2 : 0 < β ^ 2 * (1 - δ) * ρ * pF := by positivity
  rw [integral_add (integrable_instCapX2_phys ch θ hδ.le hρ.le hpN.le hpF.le)
    (integrable_instCapX4 ch θ hpN.le hρ.le), expectedCapX4_eq ch θ hpN hρ]
  simp_rw [instCapX2_phys_eq_sub hδ.le hρ.le hpN.le hpF.le]
  rw [integral_sub (integrable_slot_logb_two_hS1 ch θ hc1.le)
      (integrable_slot_logb_two_hS1 ch θ hc2.le),
    integral_slot_logb_two_hS1_pos ch θ hc1, integral_slot_logb_two_hS1_pos ch θ hc2,
    show ((1 - δ) * ρ * (pN + β ^ 2 * pF)) * ch.«λS1» =
      (1 - δ) * ch.«λS1» * ρ * (pN + β ^ 2 * pF) by ring,
    show (β ^ 2 * (1 - δ) * ρ * pF) * ch.«λS1» =
      β ^ 2 * (1 - δ) * ch.«λS1» * ρ * pF by ring]
  ring

/-- Under imperfect SIC ($\beta > 0$) with $p_F > 0$, $\theta < 1$, $\delta < 1$, $\rho > 0$, and
$p_N > 0$, the physical ergodic capacity of $UE_1$ is strictly smaller than
`ergodicCapUE1Paper`. -/
theorem ergodicCapUE1_imperfectSIC_lt_paper {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [hch : IsRayleighRelayChannel ch P]
    {θ δ β ρ pN pF : ℝ}
    (hθ : θ < 1) (hδ : δ < 1) (hβ : 0 < β) (hρ : 0 < ρ) (hpN : 0 < pN) (hpF : 0 < pF) :
    ∫ ω, (instCapX2 θ (sinrX2Phase1Phys δ β ρ pN pF (ch.hS1 ω)) +
        instCapX4 θ pN ρ (ch.hS1 ω)) ∂P <
      ergodicCapUE1Paper θ δ ch.«λS1» ρ pN := by
  rw [← ergodicCapUE1_eq_paper_of_perfectSIC (P := P) ch θ hδ hρ hpN]
  have hprob : IsProbabilityMeasure P := isProbabilityMeasure_of_channel P ch
  refine integral_lt_of_ae_lt
    ((integrable_instCapX2_phys ch θ hδ.le hρ.le hpN.le hpF.le).add
      (integrable_instCapX4 ch θ hpN.le hρ.le))
    ((integrable_instCapX2_perfect ch θ hδ.le hρ.le hpN.le).add
      (integrable_instCapX4 ch θ hpN.le hρ.le)) ?_
  filter_upwards [TauCeti.Probability.ae_pos_of_hasLaw_expMeasure hch.hS1_law] with ω hω
  have hh : ch.hS1 ω ≠ 0 := by
    intro h0
    simp [h0] at hω
  have hsinr_lt := sinrX2Phase1Phys_lt_perfect hδ hβ hρ hpN hpF hh
  have hsinr_nn := sinrX2Phase1Phys_nonneg hδ.le hρ.le hpN.le hpF.le β (ch.hS1 ω)
  have hlog_lt : Real.logb 2 (1 + sinrX2Phase1Phys δ β ρ pN pF (ch.hS1 ω)) <
      Real.logb 2 (1 + sinrX2Phase1Perfect δ ρ pN (ch.hS1 ω)) := by
    simp only [Real.logb]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (by linarith) (by linarith)) (Real.log_pos one_lt_two)
  have hslot : 0 < (1 - θ) / 3 := by linarith
  simp only [instCapX2_apply]
  linarith [mul_lt_mul_of_pos_left hlog_lt hslot]

/-! ### System Configuration and Benchmark Specializations -/

/-- Closed-form ergodic capacity of $UE_1$ under perfect SIC ($\beta = 0$) for any admissible
CNOMA-IHS system configuration. -/
theorem ergodicCapUE1_config_perfectSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (cfg : SwiptNomaConfig) [hcfg : IsAdmissibleSwiptNoma cfg] :
    ∫ ω, (instCapX2 cfg.tsRatio
        (sinrX2Phase1Perfect cfg.psRatio (transmitSNR cfg.power cfg.noiseVar)
          (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2) (ch.hS1 ω)) +
        instCapX4 cfg.tsRatio (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2)
          (transmitSNR cfg.power cfg.noiseVar) (ch.hS1 ω)) ∂P =
      ergodicCapUE1Paper cfg.tsRatio cfg.psRatio ch.«λS1»
        (transmitSNR cfg.power cfg.noiseVar)
        (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2) :=
  ergodicCapUE1_eq_paper_of_perfectSIC ch cfg.tsRatio hcfg.psRatio_lt_one
    (transmitSNR_config_pos cfg) (nomaPowerNear_pos hcfg.rateTarget1_pos hcfg.rateTarget2_pos)

/-- Closed-form ergodic capacity of $UE_1$ under imperfect SIC ($\beta > 0$) for any admissible
CNOMA-IHS system configuration. -/
theorem ergodicCapUE1_config_imperfectSIC {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (cfg : SwiptNomaConfig) [hcfg : IsAdmissibleSwiptNoma cfg] (hβ : 0 < cfg.sicFactor) :
    ∫ ω, (instCapX2 cfg.tsRatio
        (sinrX2Phase1Phys cfg.psRatio cfg.sicFactor (transmitSNR cfg.power cfg.noiseVar)
          (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2)
          (nomaPowerFar cfg.rateTarget1 cfg.rateTarget2) (ch.hS1 ω)) +
        instCapX4 cfg.tsRatio (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2)
          (transmitSNR cfg.power cfg.noiseVar) (ch.hS1 ω)) ∂P =
      ((1 - cfg.tsRatio) / (3 * Real.log 2)) *
        (eiTail ((1 - cfg.psRatio) * ch.«λS1» * transmitSNR cfg.power cfg.noiseVar *
            (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2 +
              cfg.sicFactor ^ 2 * nomaPowerFar cfg.rateTarget1 cfg.rateTarget2)) -
          eiTail (cfg.sicFactor ^ 2 * (1 - cfg.psRatio) * ch.«λS1» *
            transmitSNR cfg.power cfg.noiseVar *
            nomaPowerFar cfg.rateTarget1 cfg.rateTarget2)) +
      ((1 - cfg.tsRatio) / (3 * Real.log 2)) *
        eiTail (ch.«λS1» * transmitSNR cfg.power cfg.noiseVar *
          nomaPowerNear cfg.rateTarget1 cfg.rateTarget2) :=
  ergodicCapUE1_eq_of_imperfectSIC ch cfg.tsRatio hcfg.psRatio_lt_one hβ
    (transmitSNR_config_pos cfg) (nomaPowerNear_pos hcfg.rateTarget1_pos hcfg.rateTarget2_pos)
    (nomaPowerFar_pos hcfg.rateTarget1_pos hcfg.rateTarget2_pos)

/-- Under imperfect SIC ($\beta > 0$) for any admissible CNOMA-IHS system configuration, the
physical ergodic capacity of $UE_1$ is strictly smaller than `ergodicCapUE1Paper`. -/
theorem ergodicCapUE1_config_imperfectSIC_lt_paper
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (ch : RayleighRelayChannel Ω) [IsRayleighRelayChannel ch P]
    (cfg : SwiptNomaConfig) [hcfg : IsAdmissibleSwiptNoma cfg] (hβ : 0 < cfg.sicFactor) :
    ∫ ω, (instCapX2 cfg.tsRatio
        (sinrX2Phase1Phys cfg.psRatio cfg.sicFactor (transmitSNR cfg.power cfg.noiseVar)
          (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2)
          (nomaPowerFar cfg.rateTarget1 cfg.rateTarget2) (ch.hS1 ω)) +
        instCapX4 cfg.tsRatio (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2)
          (transmitSNR cfg.power cfg.noiseVar) (ch.hS1 ω)) ∂P <
      ergodicCapUE1Paper cfg.tsRatio cfg.psRatio ch.«λS1»
        (transmitSNR cfg.power cfg.noiseVar)
        (nomaPowerNear cfg.rateTarget1 cfg.rateTarget2) :=
  ergodicCapUE1_imperfectSIC_lt_paper ch hcfg.tsRatio_lt_one hcfg.psRatio_lt_one hβ
    (transmitSNR_config_pos cfg) (nomaPowerNear_pos hcfg.rateTarget1_pos hcfg.rateTarget2_pos)
    (nomaPowerFar_pos hcfg.rateTarget1_pos hcfg.rateTarget2_pos)

private lemma paperBenchmarkConfig_sicFactor_pos : 0 < paperBenchmarkConfig.sicFactor := by
  change (0 : ℝ) < 1
  norm_num

/-- Closed-form ergodic capacity of $UE_1$ on the benchmark Rayleigh channel under the
perfect-SIC benchmark configuration ($\beta = 0$). -/
theorem ergodicCapUE1_paperBenchmarkPerfectSic :
    ∫ ω, (instCapX2 paperBenchmarkPerfectSicConfig.tsRatio
        (sinrX2Phase1Phys paperBenchmarkPerfectSicConfig.psRatio
          paperBenchmarkPerfectSicConfig.sicFactor
          (transmitSNR paperBenchmarkPerfectSicConfig.power
            paperBenchmarkPerfectSicConfig.noiseVar)
          (nomaPowerNear paperBenchmarkPerfectSicConfig.rateTarget1
            paperBenchmarkPerfectSicConfig.rateTarget2)
          (nomaPowerFar paperBenchmarkPerfectSicConfig.rateTarget1
            paperBenchmarkPerfectSicConfig.rateTarget2)
          (paperBenchmarkChannel.hS1 ω)) +
        instCapX4 paperBenchmarkPerfectSicConfig.tsRatio
          (nomaPowerNear paperBenchmarkPerfectSicConfig.rateTarget1
            paperBenchmarkPerfectSicConfig.rateTarget2)
          (transmitSNR paperBenchmarkPerfectSicConfig.power
            paperBenchmarkPerfectSicConfig.noiseVar)
          (paperBenchmarkChannel.hS1 ω))
      ∂(canonicalRayleighMeasure (pathLossVariance (3 / 5) 2) (pathLossVariance 1 2)
        (pathLossVariance (2 / 5) 2)) =
      ergodicCapUE1Paper paperBenchmarkPerfectSicConfig.tsRatio
        paperBenchmarkPerfectSicConfig.psRatio paperBenchmarkChannel.«λS1»
        (transmitSNR paperBenchmarkPerfectSicConfig.power
          paperBenchmarkPerfectSicConfig.noiseVar)
        (nomaPowerNear paperBenchmarkPerfectSicConfig.rateTarget1
          paperBenchmarkPerfectSicConfig.rateTarget2) := by
  have hβ0 : paperBenchmarkPerfectSicConfig.sicFactor = 0 := rfl
  simp_rw [hβ0, sinrX2Phase1Phys_zero]
  exact ergodicCapUE1_config_perfectSIC paperBenchmarkChannel paperBenchmarkPerfectSicConfig

/-- Closed-form ergodic capacity of $UE_1$ on the benchmark Rayleigh channel under the
imperfect-SIC benchmark configuration ($\beta = 1$). -/
theorem ergodicCapUE1_paperBenchmarkImperfectSic :
    ∫ ω, (instCapX2 paperBenchmarkConfig.tsRatio
        (sinrX2Phase1Phys paperBenchmarkConfig.psRatio paperBenchmarkConfig.sicFactor
          (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
          (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (nomaPowerFar paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (paperBenchmarkChannel.hS1 ω)) +
        instCapX4 paperBenchmarkConfig.tsRatio
          (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
          (paperBenchmarkChannel.hS1 ω))
      ∂(canonicalRayleighMeasure (pathLossVariance (3 / 5) 2) (pathLossVariance 1 2)
        (pathLossVariance (2 / 5) 2)) =
      ((1 - paperBenchmarkConfig.tsRatio) / (3 * Real.log 2)) *
        (eiTail ((1 - paperBenchmarkConfig.psRatio) * paperBenchmarkChannel.«λS1» *
            transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar *
            (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2 +
              paperBenchmarkConfig.sicFactor ^ 2 *
                nomaPowerFar paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)) -
          eiTail (paperBenchmarkConfig.sicFactor ^ 2 * (1 - paperBenchmarkConfig.psRatio) *
            paperBenchmarkChannel.«λS1» *
            transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar *
            nomaPowerFar paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)) +
      ((1 - paperBenchmarkConfig.tsRatio) / (3 * Real.log 2)) *
        eiTail (paperBenchmarkChannel.«λS1» *
          transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar *
          nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2) :=
  ergodicCapUE1_config_imperfectSIC paperBenchmarkChannel paperBenchmarkConfig
    paperBenchmarkConfig_sicFactor_pos

/-- On the benchmark Rayleigh channel and imperfect-SIC benchmark configuration ($\beta = 1$), the
physical ergodic capacity of $UE_1$ is strictly smaller than `ergodicCapUE1Paper`. -/
theorem ergodicCapUE1_paperBenchmarkImperfectSic_lt_paper :
    ∫ ω, (instCapX2 paperBenchmarkConfig.tsRatio
        (sinrX2Phase1Phys paperBenchmarkConfig.psRatio paperBenchmarkConfig.sicFactor
          (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
          (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (nomaPowerFar paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (paperBenchmarkChannel.hS1 ω)) +
        instCapX4 paperBenchmarkConfig.tsRatio
          (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
          (paperBenchmarkChannel.hS1 ω))
      ∂(canonicalRayleighMeasure (pathLossVariance (3 / 5) 2) (pathLossVariance 1 2)
        (pathLossVariance (2 / 5) 2)) <
      ergodicCapUE1Paper paperBenchmarkConfig.tsRatio paperBenchmarkConfig.psRatio
        paperBenchmarkChannel.«λS1»
        (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
        (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2) :=
  ergodicCapUE1_config_imperfectSIC_lt_paper paperBenchmarkChannel paperBenchmarkConfig
    paperBenchmarkConfig_sicFactor_pos

/-- On the benchmark Rayleigh channel and benchmark configuration, the ergodic capacity computed
with the printed SINR formula `sinrX2Phase1Paper` is strictly smaller than
`ergodicCapUE1Paper`. -/
theorem ergodicCapUE1_paperBenchmarkEq9_lt_paper :
    ∫ ω, (instCapX2 paperBenchmarkConfig.tsRatio
        (sinrX2Phase1Paper paperBenchmarkConfig.psRatio
          (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
          (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (paperBenchmarkChannel.hS1 ω)) +
        instCapX4 paperBenchmarkConfig.tsRatio
          (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2)
          (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
          (paperBenchmarkChannel.hS1 ω))
      ∂(canonicalRayleighMeasure (pathLossVariance (3 / 5) 2) (pathLossVariance 1 2)
        (pathLossVariance (2 / 5) 2)) <
      ergodicCapUE1Paper paperBenchmarkConfig.tsRatio paperBenchmarkConfig.psRatio
        paperBenchmarkChannel.«λS1»
        (transmitSNR paperBenchmarkConfig.power paperBenchmarkConfig.noiseVar)
        (nomaPowerNear paperBenchmarkConfig.rateTarget1 paperBenchmarkConfig.rateTarget2) := by
  have hcfg := isAdmissibleSwiptNoma_paperBenchmark
  exact ergodicCapUE1_eq9_lt_paper paperBenchmarkChannel
    hcfg.tsRatio_lt_one hcfg.psRatio_pos hcfg.psRatio_lt_one
    (transmitSNR_config_pos paperBenchmarkConfig)
    (nomaPowerNear_pos hcfg.rateTarget1_pos hcfg.rateTarget2_pos)

end Papers.arxiv_2106_10799
