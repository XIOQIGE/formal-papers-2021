module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Piergiacomo Sabino, "Normal Tempered Stable Processes and the Pricing of Energy Derivatives",
arXiv:2105.03071 (v1), https://arxiv.org/abs/2105.03071. Original paper copyright (c) 2021 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2105_03071.SymmetricOUNTSDecomposition

/-!
# Intensity Asymptotics and Small-Step Approximations for OU-SNTS Processes

Formalization of the small-step jump intensity asymptotics, compound Poisson zero-jump probability,
and small-step consistency versus finite-step bias of Approximations 1 and 2 in Section 3.1
(`\label{sub:sec:ou:sncts:alg}`, lines 704–715) and Section 3.2 (lines 777–781) of Piergiacomo
Sabino, *Normal Tempered Stable Processes and the Pricing of Energy Derivatives*
(`arXiv:2105.03071v1`, <https://arxiv.org/abs/2105.03071>), under standard Lean axioms (companion
to `Papers/arxiv_2105_03071/SymmetricOUNTSSimulation.lean`):

1. **Small-step jump intensity asymptotic and compound Poisson zero-jump probability**:
   $\lim_{\Delta t \to 0^+} \Lambda_\omega / \Delta t^2 = c \Gamma(1 - \alpha) b \beta^\alpha$
   (`tendsto_ouSNTSJumpIntensity_div_sq`), refutation of the extraneous $1/4$ factor in Section 3.1
   line 707 (`tendsto_ouSNTSJumpIntensity_div_sq_ne_quarter`), exact zero-jump atom identity
   $\mathbb{P}(M_2 = 0) = \exp(-\Lambda_\omega)$
   (`ouSNTSCompoundPoissonMeasure_real_singleton_zero`), and quadratic vanishing rate
   $\lim_{\Delta t \to 0^+} (1 - \mathbb{P}(M_2 = 0)) / \Delta t^2 =
   c \Gamma(1 - \alpha) b \beta^\alpha$ (`tendsto_ouSNTSCompoundPoissonMeasure_singleton_zero`,
   `tendsto_one_sub_prob_zero_div_sq`).
2. **Approximation 1 (omitting $M_2$) and Approximation 2 (Euler SNTS scheme)**: transition
   measures and log-characteristic functions (`ouSNTSApproxOneMeasure`, `ouSNTSApproxOneLogChf`,
   `ouSNTSApproxTwoMeasure`, `ouSNTSApproxTwoLogChf`, `ouSNTSExactLogChf`), first-order small-step
   consistency as $\Delta t \to 0^+$ (`tendsto_ouSNTSApproxOneLogChf_div_dt`,
   `tendsto_ouSNTSApproxTwoLogChf_div_dt`, `tendsto_ouSNTSExactLogChf_div_dt`), and strict
   finite-step bias for every $\Delta t > 0$, $\sigma \ne 0$, $u \ne 0$
   (`charFun_approxOne_ne_exact`, `charFun_approxTwo_ne_exact`).

## Main declarations

* `Papers.arxiv_2105_03071.tendsto_ouSNTSJumpIntensity_div_sq`,
  `Papers.arxiv_2105_03071.tendsto_ouSNTSJumpIntensity_div_sq_ne_quarter`,
  `Papers.arxiv_2105_03071.tendsto_ouSNTSJumpIntensity_nhdsGT_zero`,
  `Papers.arxiv_2105_03071.ouSNTSCompoundPoissonMeasure_real_singleton_zero`,
  `Papers.arxiv_2105_03071.tendsto_ouSNTSCompoundPoissonMeasure_singleton_zero`,
  `Papers.arxiv_2105_03071.tendsto_one_sub_prob_zero_div_sq`.
* `Papers.arxiv_2105_03071.ouSNTSApproxOneMeasure`,
  `Papers.arxiv_2105_03071.ouSNTSApproxOneLogChf`,
  `Papers.arxiv_2105_03071.ouSNTSApproxTwoMeasure`,
  `Papers.arxiv_2105_03071.ouSNTSApproxTwoLogChf`,
  `Papers.arxiv_2105_03071.ouSNTSExactLogChf`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSApproxOneMeasure`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSApproxTwoMeasure`,
  `Papers.arxiv_2105_03071.charFun_ouSNTSIntegral_eq_exp_exactLogChf`,
  `Papers.arxiv_2105_03071.tendsto_ouSNTSApproxOneLogChf_div_dt`,
  `Papers.arxiv_2105_03071.tendsto_ouSNTSApproxTwoLogChf_div_dt`,
  `Papers.arxiv_2105_03071.tendsto_ouSNTSExactLogChf_div_dt`,
  `Papers.arxiv_2105_03071.charFun_approxOne_ne_exact`,
  `Papers.arxiv_2105_03071.charFun_approxTwo_ne_exact`.

## Source correspondence

* `Sabino_NCTS.tex` (Section 3.1 `\label{sub:sec:ou:sncts:alg}`,
  lines 704–715, and Section 3.2 lines 777–781):
  * Small-step jump intensity and $M_2$ negligibility (lines 704–711):
    `tendsto_ouSNTSJumpIntensity_div_sq`, `tendsto_ouSNTSJumpIntensity_div_sq_ne_quarter`,
    `tendsto_ouSNTSJumpIntensity_nhdsGT_zero`, `ouSNTSCompoundPoissonMeasure_real_singleton_zero`,
    `tendsto_ouSNTSCompoundPoissonMeasure_singleton_zero`, `tendsto_one_sub_prob_zero_div_sq`.
  * Approximation 1 and Approximation 2 small-step consistency vs. finite-step bias (lines 711–715
    and 777–781): `ouSNTSApproxOneMeasure`, `ouSNTSApproxOneLogChf`, `ouSNTSApproxTwoMeasure`,
    `ouSNTSApproxTwoLogChf`, `ouSNTSExactLogChf`, `charFun_ouSNTSApproxOneMeasure`,
    `charFun_ouSNTSApproxTwoMeasure`, `charFun_ouSNTSIntegral_eq_exp_exactLogChf`,
    `tendsto_ouSNTSApproxOneLogChf_div_dt`, `tendsto_ouSNTSApproxTwoLogChf_div_dt`,
    `tendsto_ouSNTSExactLogChf_div_dt`, `charFun_approxOne_ne_exact`, `charFun_approxTwo_ne_exact`.

## Formalization Notes

* In `Sabino_NCTS.tex` (Section 3.1, line 707), the small-$\Delta t$ expansion of $\Lambda_\omega$
  includes an extraneous factor of $1/4$: $\lim_{\Delta t \to 0^+} \Lambda_\omega / \Delta t^2 =
  c \Gamma(1 - \alpha) b \beta^\alpha$ rather than $\frac{1}{4} c \Gamma(1 - \alpha) b \beta^\alpha$
  (`tendsto_ouSNTSJumpIntensity_div_sq`, `tendsto_ouSNTSJumpIntensity_div_sq_ne_quarter`; see
  `Papers/arxiv_2105_03071/README.md` `## Formalization Notes`).
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2105_03071

private lemma measurable_ouSNTSIntegral_nonneg (b σ : ℝ) {α ν t : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (ht : 0 ≤ t) :
    Measurable (ouSNTSIntegral b σ α ν t) := by
  rw [ouSNTSIntegral_def]
  exact measurable_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν) ht

/-! ### 1. Small-Step Jump Intensity Asymptotic and Zero-Jump Probability -/

section IntensityAsymptotics

/-- **Small-step asymptotic of the compound Poisson jump intensity** (Section 3.1, lines 707–708):
as $\Delta t \to 0^+$,
$\Lambda(e^{-2 b \Delta t}) / \Delta t^2 \to c \Gamma(1 - \alpha) b \beta^\alpha$. -/
theorem tendsto_ouSNTSJumpIntensity_div_sq {α β c b : ℝ} (hα0 : 0 < α) (hb : 0 < b) :
    Tendsto (fun dt : ℝ ↦ ouSNTSJumpIntensity α β c b dt / dt ^ 2) (𝓝[>] 0)
      (𝓝 (c * Real.Gamma (1 - α) * b * β ^ α)) := by
  let K : ℝ := c * Real.Gamma (1 - α) * b * β ^ α
  have hident : ∀ dt : ℝ, dt ≠ 0 →
      ouSNTSJumpIntensity α β c b dt / dt ^ 2 =
        (2 * K) * ((Real.exp (2 * α * b * dt) - 1 - 2 * α * b * dt) / (2 * α * b * dt) ^ 2) := by
    intro dt hdt
    rw [ouSNTSJumpIntensity_def]; dsimp only [K]
    let ω : ℝ := Real.exp (-2 * b * dt)
    have hω0 : 0 < ω := Real.exp_pos _
    have hωα_eq : ω ^ α = Real.exp (-(2 * α * b * dt)) := by
      dsimp only [ω]; rw [← Real.exp_mul]; congr 1; ring
    have hωα_inv : (ω ^ α)⁻¹ = Real.exp (2 * α * b * dt) := by
      rw [hωα_eq, ← Real.exp_neg, neg_neg]
    have hlog : Real.log (ω ^ α) = -(2 * α * b * dt) := by rw [hωα_eq, Real.log_exp]
    have hωα_ne : ω ^ α ≠ 0 := (Real.rpow_pos_of_pos hω0 α).ne'
    have hnum : (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) / ω ^ α =
        Real.exp (2 * α * b * dt) - 1 - 2 * α * b * dt := by
      rw [hlog, add_div, sub_div, div_self hωα_ne, mul_div_cancel_left₀ _ hωα_ne, one_div,
        hωα_inv]
      ring
    calc (c * β ^ α * Real.Gamma (1 - α) / (2 * b * α ^ 2 * ω ^ α)) *
            (1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) / dt ^ 2
      _ = (c * β ^ α * Real.Gamma (1 - α) / (2 * b * α ^ 2)) *
            ((1 - ω ^ α + ω ^ α * Real.log (ω ^ α)) / ω ^ α) / dt ^ 2 := by ring
      _ = (c * β ^ α * Real.Gamma (1 - α) / (2 * b * α ^ 2)) *
            (Real.exp (2 * α * b * dt) - 1 - 2 * α * b * dt) / dt ^ 2 := by rw [hnum]
      _ = 2 * (c * Real.Gamma (1 - α) * b * β ^ α) *
            ((Real.exp (2 * α * b * dt) - 1 - 2 * α * b * dt) / (2 * α * b * dt) ^ 2) := by
          field_simp [hα0.ne', hb.ne', hdt]
  have hlim_exp : Tendsto (fun x : ℝ ↦ (Real.exp x - 1 - x) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hderiv_f : ∀ u : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp x - 1 - x) (Real.exp u - 1) u := by
      intro u
      convert ((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u) using 1
      ext x; simp [sub_eq_add_neg, add_assoc]
    have h2' : HasDerivAt (fun x : ℝ ↦ Real.exp x - 1) 1 0 := by
      simpa using ((Real.hasDerivAt_exp 0).sub_const 1)
    have hderiv_lim : Tendsto (fun c : ℝ ↦ (Real.exp c - 1) / c) (𝓝[≠] 0) (𝓝 1) := by
      simpa [div_eq_mul_inv, mul_comm] using h2'.tendsto_slope_zero
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hderiv_lim (2 * ε) (by positivity)
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with x ⟨hx_pos, hxδ⟩
    obtain ⟨c, hc, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
      (fun u : ℝ ↦ Real.exp u - 1 - u) (fun u : ℝ ↦ Real.exp u - 1) hx_pos
      (by fun_prop : Continuous fun u : ℝ ↦ Real.exp u - 1 - u).continuousOn
      (fun u _ ↦ hderiv_f u)
      (fun u : ℝ ↦ u ^ 2) (fun u : ℝ ↦ 2 * u) (by fun_prop)
      (fun u _ ↦ by simpa using hasDerivAt_pow 2 u)
    simp only [Real.exp_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at hrat
    have hc0 : c ≠ 0 := hc.1.ne'
    have hx0 : x ≠ 0 := hx_pos.ne'
    have hc_eq : (Real.exp x - 1 - x) / x ^ 2 = (1 / 2) * ((Real.exp c - 1) / c) := by
      field_simp [hc0, hx0] at hrat ⊢; linarith
    have hc_ball : dist ((Real.exp c - 1) / c) 1 < 2 * ε :=
      hδ hc0 (by rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; linarith [hc.2])
    rw [Real.dist_eq] at hc_ball
    rw [hc_eq, Real.dist_eq]
    rw [show (1 / 2 : ℝ) * ((Real.exp c - 1) / c) - 1 / 2 =
        (1 / 2 : ℝ) * ((Real.exp c - 1) / c - 1) by ring, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hscale : Tendsto (fun dt : ℝ ↦ 2 * α * b * dt) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      have hid : Tendsto (fun dt : ℝ ↦ dt) (𝓝[>] 0) (𝓝 0) :=
        Tendsto.mono_left (continuous_id.continuousAt.tendsto) nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := 2 * α * b)).mul hid,
      eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦
        show 0 < 2 * α * b * dt by positivity⟩
  have hlim_all := ((hlim_exp.comp hscale).const_mul (2 * K)).congr'
    (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦ (hident dt hdt.ne').symm)
  convert hlim_all using 2; dsimp [K]; ring

/-- **Erratum witness (extraneous $1/4$ factor in Section 3.1 intensity expansion, line 707)**:
for any $\alpha < 1$, $\beta > 0$, $c > 0$, and $b > 0$,
$\lim_{\Delta t \to 0^+} \Lambda_\omega / \Delta t^2 = c \Gamma(1 - \alpha) b \beta^\alpha \ne
\frac{1}{4} c \Gamma(1 - \alpha) b \beta^\alpha$. -/
theorem tendsto_ouSNTSJumpIntensity_div_sq_ne_quarter {α β c b : ℝ}
    (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b) :
    c * Real.Gamma (1 - α) * b * β ^ α ≠
      c * Real.Gamma (1 - α) * b * β ^ α / 4 := by
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos (by linarith)
  have hpos : 0 < c * Real.Gamma (1 - α) * b * β ^ α := by positivity
  linarith

/-- Vanishing of `ouSNTSJumpIntensity` as $\Delta t \to 0^+$. -/
theorem tendsto_ouSNTSJumpIntensity_nhdsGT_zero {α β c b : ℝ} (hα0 : 0 < α) (hb : 0 < b) :
    Tendsto (fun dt : ℝ ↦ ouSNTSJumpIntensity α β c b dt) (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun dt : ℝ ↦ dt ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left
      nhdsWithin_le_nhds
  have hprod := (tendsto_ouSNTSJumpIntensity_div_sq (β := β) (c := c) hα0 hb).mul hsq
  rw [mul_zero] at hprod
  exact hprod.congr' (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦
    div_mul_cancel₀ _ (pow_ne_zero 2 hdt.ne'))

private lemma jumpDensity_withDensity_Iic_zero (α β ω : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (ouSNTSJumpDensity α β ω x)) (Iic 0) = 0 := by
  rw [withDensity_apply _ measurableSet_Iic,
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      rw [ouSNTSJumpDensity_def, ite_eq_right fun h ↦ not_lt_of_ge hx h.2.2.2.2.2,
        ENNReal.ofReal_zero], lintegral_zero]

private lemma convolutionPower_jumpDensity_Iio_zero (α β ω : ℝ) (n : ℕ) :
    ((volume.withDensity fun x ↦
      ENNReal.ofReal (ouSNTSJumpDensity α β ω x)).convolutionPower n) (Iio 0) = 0 := by
  induction n with
  | zero => simp [Measure.convolutionPower_zero]
  | succ n ih =>
      rw [Measure.convolutionPower_succ, Measure.conv,
        Measure.map_apply (by fun_prop) measurableSet_Iio]
      have hsub : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iio 0) ⊆
          (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iio 0) := by
        rintro ⟨x, y⟩ (hxy : x + y < 0)
        by_cases hx : x < 0
        · exact Or.inl ⟨hx, mem_univ _⟩
        · exact Or.inr ⟨mem_univ _, show y < 0 by linarith⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, ih, zero_mul]
      · rw [Measure.prod_prod, measure_mono_null Iio_subset_Iic_self
          (jumpDensity_withDensity_Iic_zero α β ω), mul_zero]

/-- **Exact zero-jump probability of $M_2$**: because `ouSNTSJumpDensity` is supported strictly on
$(0, \infty)$, the compound Poisson law `ouSNTSCompoundPoissonMeasure α β c b dt` assigns mass
$\exp(-\Lambda_\omega(\Delta t))$ to $\{0\}$. -/
theorem ouSNTSCompoundPoissonMeasure_real_singleton_zero {α β c b dt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b) (hdt : 0 < dt) :
    (ouSNTSCompoundPoissonMeasure α β c b dt).real {0} =
      Real.exp (-ouSNTSJumpIntensity α β c b dt) := by
  let ω : ℝ := Real.exp (-2 * b * dt)
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  let μJ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ouSNTSJumpDensity α β ω x)
  have : IsProbabilityMeasure μJ :=
    isProbabilityMeasure_withDensity_ouSNTSJumpDensity hα0 hα1 hβ hω0 hω1
  have hΛ : 0 < ouSNTSJumpIntensity α β c b dt :=
    ouSNTSJumpIntensity_pos hα0 hα1 hβ hc hb hdt
  have hconv_zero : ∀ m : ℕ, (μJ.convolutionPower (m + 1)).real {0} = 0 := by
    intro m
    have hle0 : (μJ.convolutionPower (m + 1)) (Iic 0) = 0 := by
      rw [Measure.convolutionPower_succ, Measure.conv,
        Measure.map_apply (by fun_prop) measurableSet_Iic]
      have hsub : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' Iic 0) ⊆
          (Iio 0 ×ˢ univ) ∪ (univ ×ˢ Iic 0) := by
        rintro ⟨x, y⟩ (hxy : x + y ≤ 0)
        by_cases hx : x < 0
        · exact Or.inl ⟨hx, mem_univ _⟩
        · exact Or.inr ⟨mem_univ _, show y ≤ 0 by linarith⟩
      refine measure_mono_null hsub (measure_union_null ?_ ?_)
      · rw [Measure.prod_prod, convolutionPower_jumpDensity_Iio_zero α β ω m, zero_mul]
      · rw [Measure.prod_prod, jumpDensity_withDensity_Iic_zero α β ω, mul_zero]
    rw [measureReal_def, measure_mono_null (singleton_subset_iff.mpr le_rfl) hle0,
      ENNReal.toReal_zero]
  rw [ouSNTSCompoundPoissonMeasure_def, TauCeti.Probability.compoundPoissonMeasure_real_singleton,
    tsum_eq_single 0 fun n hn ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      rw [hconv_zero m, mul_zero]]
  simp [Measure.convolutionPower_zero, Real.coe_toNNReal _ hΛ.le]

/-- **Small-step convergence $\mathbb{P}(M_2 = 0) \to 1$** (Section 3.1, lines 709–711): as
$\Delta t \to 0^+$, the compound Poisson component $M_2$ vanishes with probability tending to
$1$. -/
theorem tendsto_ouSNTSCompoundPoissonMeasure_singleton_zero {α β c b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun dt : ℝ ↦ (ouSNTSCompoundPoissonMeasure α β c b dt).real {0}) (𝓝[>] 0) (𝓝 1) := by
  have hexp : Tendsto (fun dt : ℝ ↦ Real.exp (-ouSNTSJumpIntensity α β c b dt)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, neg_zero, Real.exp_zero] using
      (Real.continuous_exp.tendsto (-0)).comp
        (tendsto_ouSNTSJumpIntensity_nhdsGT_zero (β := β) (c := c) hα0 hb).neg
  exact hexp.congr' (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦
    (ouSNTSCompoundPoissonMeasure_real_singleton_zero hα0 hα1 hβ hc hb hdt).symm)

/-- **Quadratic small-step asymptotic of $\mathbb{P}(M_2 \ne 0)$**: as $\Delta t \to 0^+$,
$(1 - \mathbb{P}(M_2 = 0)) / \Delta t^2 \to c \Gamma(1 - \alpha) b \beta^\alpha$. -/
theorem tendsto_one_sub_prob_zero_div_sq {α β c b : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b) :
    Tendsto (fun dt : ℝ ↦ (1 - (ouSNTSCompoundPoissonMeasure α β c b dt).real {0}) / dt ^ 2)
      (𝓝[>] 0) (𝓝 (c * Real.Gamma (1 - α) * b * β ^ α)) := by
  have hexp_slope : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-x)) / x) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        ((Real.hasDerivAt_exp (-0)).comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)))
      exact h1.congr_deriv (by simp)
    have hne : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hx ↦ ne_of_gt hx
    simpa [div_eq_mul_inv, mul_comm] using hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hne)
  have hΛ_nhds : Tendsto (fun dt : ℝ ↦ ouSNTSJumpIntensity α β c b dt) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_ouSNTSJumpIntensity_nhdsGT_zero hα0 hb,
      eventually_nhdsWithin_of_forall fun dt hdt ↦ ouSNTSJumpIntensity_pos hα0 hα1 hβ hc hb hdt⟩
  have hprod := (hexp_slope.comp hΛ_nhds).mul
    (tendsto_ouSNTSJumpIntensity_div_sq (β := β) (c := c) hα0 hb)
  rw [one_mul] at hprod
  refine hprod.congr' (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦ ?_)
  dsimp only [Function.comp_apply]
  have hΛ_pos : 0 < ouSNTSJumpIntensity α β c b dt :=
    ouSNTSJumpIntensity_pos hα0 hα1 hβ hc hb hdt
  rw [ouSNTSCompoundPoissonMeasure_real_singleton_zero hα0 hα1 hβ hc hb hdt]
  field_simp [hΛ_pos.ne', hdt.ne']

end IntensityAsymptotics

/-! ### 2. Approximations 1 & 2: Small-Step Consistency vs. Finite-Step Bias -/

section SmallStepApproximations

/-- **Approximation 1 transition law** (Section 3.1, line 711): omitting the compound Poisson
component $M_2$ approximates $Z_Y(\Delta t)$ by
$N_1 \sim \mathcal{SNTS}(\sigma, \alpha, \beta / \omega, c \frac{1 - \omega^\alpha}{2 \alpha b})$
with $\omega = e^{-2 b \Delta t}$. -/
def ouSNTSApproxOneMeasure (σ α β c b dt : ℝ) : Measure ℝ :=
  let ω : ℝ := Real.exp (-2 * b * dt)
  Measure.map (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1)
    (sntsLaw α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)))

/-- Defining equation for `ouSNTSApproxOneMeasure`. -/
theorem ouSNTSApproxOneMeasure_def (σ α β c b dt : ℝ) :
    ouSNTSApproxOneMeasure σ α β c b dt =
      let ω : ℝ := Real.exp (-2 * b * dt)
      Measure.map (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1)
        (sntsLaw α (β / ω) (c * (1 - ω ^ α) / (2 * α * b))) := by rfl

/-- Log-characteristic function of **Approximation 1** at step $\Delta t$. -/
def ouSNTSApproxOneLogChf (b σ α β c dt u : ℝ) : ℂ :=
  let ω : ℝ := Real.exp (-2 * b * dt)
  sntsCharExp σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) u

/-- Defining equation for `ouSNTSApproxOneLogChf`. -/
theorem ouSNTSApproxOneLogChf_def (b σ α β c dt u : ℝ) :
    ouSNTSApproxOneLogChf b σ α β c dt u =
      let ω : ℝ := Real.exp (-2 * b * dt)
      sntsCharExp σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) u := by rfl

/-- **Approximation 2 transition law** (Section 3.1, lines 712–715): Euler SDE approximation
$L_Y(\Delta t) \sim \mathcal{SNTS}(\sigma, \alpha, \beta, c \Delta t)$. -/
def ouSNTSApproxTwoMeasure (σ α β c dt : ℝ) : Measure ℝ :=
  Measure.map (sntsProcess σ α β c dt) (sntsLaw α β c)

/-- Defining equation for `ouSNTSApproxTwoMeasure`. -/
theorem ouSNTSApproxTwoMeasure_def (σ α β c dt : ℝ) :
    ouSNTSApproxTwoMeasure σ α β c dt =
      Measure.map (sntsProcess σ α β c dt) (sntsLaw α β c) := by rfl

/-- Log-characteristic function of **Approximation 2** at step $\Delta t$. -/
def ouSNTSApproxTwoLogChf (σ α β c dt u : ℝ) : ℂ :=
  (dt : ℂ) * sntsCharExp σ α β c u

/-- Defining equation for `ouSNTSApproxTwoLogChf`. -/
theorem ouSNTSApproxTwoLogChf_def (σ α β c dt u : ℝ) :
    ouSNTSApproxTwoLogChf σ α β c dt u = (dt : ℂ) * sntsCharExp σ α β c u := by rfl

/-- Exact log-characteristic function $\int_0^{\Delta t} \psi_Y(u e^{-br})\,dr$ of
`ouSNTSIntegral b σ α ν dt`. -/
def ouSNTSExactLogChf (b σ α ν dt u : ℝ) : ℂ :=
  ∫ r in (0 : ℝ)..dt, ntsCharExp 0 σ α ν (u * Real.exp (-b * r))

/-- Defining equation for `ouSNTSExactLogChf`. -/
theorem ouSNTSExactLogChf_def (b σ α ν dt u : ℝ) :
    ouSNTSExactLogChf b σ α ν dt u =
      ∫ r in (0 : ℝ)..dt, ntsCharExp 0 σ α ν (u * Real.exp (-b * r)) := by rfl

private lemma measurable_sntsProcess_eval (σ : ℝ) {α β c t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hβ : 0 < β) (hc : 0 < c) (ht : 0 ≤ t) :
    Measurable (sntsProcess σ α β c t) := by
  rw [sntsProcess_def]
  exact (isLevyProcessInProb_subordinatedBrownianMotion 0 σ
    isBrownianReal_gluedWienerProcess.toIsPreBrownianReal measurable_gluedWienerProcess
    continuous_gluedWienerProcess
    (isSubordinator_prmSubordinator
      (isSubordinatorLevyMeasure_temperedStableLevyMeasure hα0 hα1 hc hβ))).2.1 ht

/-- Characteristic function of `ouSNTSApproxOneMeasure`. -/
theorem charFun_ouSNTSApproxOneMeasure (σ : ℝ) {α β c b dt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hb : 0 < b) (hdt : 0 < dt) (u : ℝ) :
    charFun (ouSNTSApproxOneMeasure σ α β c b dt) u =
      Complex.exp (ouSNTSApproxOneLogChf b σ α β c dt u) := by
  let ω : ℝ := Real.exp (-2 * b * dt)
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hωα1 : ω ^ α < 1 := Real.rpow_lt_one hω0.le hω1 hα0
  have hc_sc : 0 < c * (1 - ω ^ α) / (2 * α * b) := by positivity
  have hm := measurable_sntsProcess_eval σ hα0 hα1 (div_pos hβ hω0) hc_sc zero_le_one
  rw [ouSNTSApproxOneMeasure_def, ouSNTSApproxOneLogChf_def, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * (u : ℂ) * (x : ℂ) by
    intro x; ring]
  have hcf := charFun_sntsProcess σ hα0 hα1 (div_pos hβ hω0) hc_sc zero_le_one u
  rwa [Complex.ofReal_one, one_mul] at hcf

/-- Characteristic function of `ouSNTSApproxTwoMeasure`. -/
theorem charFun_ouSNTSApproxTwoMeasure (σ : ℝ) {α β c dt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 < β) (hc : 0 < c) (hdt : 0 ≤ dt) (u : ℝ) :
    charFun (ouSNTSApproxTwoMeasure σ α β c dt) u =
      Complex.exp (ouSNTSApproxTwoLogChf σ α β c dt u) := by
  have hm := measurable_sntsProcess_eval σ hα0 hα1 hβ hc hdt
  rw [ouSNTSApproxTwoMeasure_def, ouSNTSApproxTwoLogChf_def, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * (u : ℂ) * (x : ℂ) by
    intro x; ring]
  exact charFun_sntsProcess σ hα0 hα1 hβ hc hdt u

/-- Characteristic function of `ouSNTSIntegral b σ α ν dt` in terms of `ouSNTSExactLogChf`. -/
theorem charFun_ouSNTSIntegral_eq_exp_exactLogChf (b σ : ℝ) {α ν dt : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hdt : 0 ≤ dt) (u : ℝ) :
    charFun (Measure.map (ouSNTSIntegral b σ α ν dt) (ntsLaw α ν)) u =
      Complex.exp (ouSNTSExactLogChf b σ α ν dt u) := by
  have hm := measurable_ouSNTSIntegral_nonneg b σ hα0 hα1 hν hdt
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop), ouSNTSIntegral_def,
    ouSNTSExactLogChf_def]
  simp_rw [show ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * (u : ℂ) * (x : ℂ) by
    intro x; ring]
  exact charFun_ouIntegralProcess b (isLevyProcess_ntsProcess 0 σ hα0 hα1 hν)
    (continuous_ntsCharExp 0 σ hα1 hν)
    (fun s hs v ↦ charFun_ntsProcess 0 σ hα0 hα1 hν hs v) hdt u

/-- **First-order small-step consistency of Approximation 2**:
$\lim_{\Delta t \to 0^+} \mathrm{ouSNTSApproxTwoLogChf}\,\sigma\,\alpha\,\beta\,c\,\Delta t\,u /
\Delta t = \mathrm{sntsCharExp}\,\sigma\,\alpha\,\beta\,c\,u$. -/
theorem tendsto_ouSNTSApproxTwoLogChf_div_dt (σ α β c u : ℝ) :
    Tendsto (fun dt : ℝ ↦ ouSNTSApproxTwoLogChf σ α β c dt u / (dt : ℂ)) (𝓝[>] 0)
      (𝓝 (sntsCharExp σ α β c u)) :=
  tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦ by
    dsimp only
    rw [ouSNTSApproxTwoLogChf_def, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hdt.ne')])

/-- **First-order small-step consistency of Approximation 1**: for $0 < \alpha < 1$, $\beta > 0$,
and $b > 0$,
$\lim_{\Delta t \to 0^+} \mathrm{ouSNTSApproxOneLogChf}\,b\,\sigma\,\alpha\,\beta\,c\,\Delta t\,u /
\Delta t = \mathrm{sntsCharExp}\,\sigma\,\alpha\,\beta\,c\,u$. -/
theorem tendsto_ouSNTSApproxOneLogChf_div_dt (σ c u : ℝ) {α β b : ℝ}
    (hα0 : 0 < α) (hβ : 0 < β) (hb : 0 < b) :
    Tendsto (fun dt : ℝ ↦ ouSNTSApproxOneLogChf b σ α β c dt u / (dt : ℂ)) (𝓝[>] 0)
      (𝓝 (sntsCharExp σ α β c u)) := by
  have hslope_r : Tendsto (fun dt : ℝ ↦ (1 - (Real.exp (-2 * b * dt)) ^ α) / (2 * α * b * dt))
      (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun dt : ℝ ↦ 1 - Real.exp (-(2 * α * b) * dt)) (2 * α * b) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub
        (((hasDerivAt_id (0 : ℝ)).const_mul (-(2 * α * b))).exp)
      exact h1.congr_deriv (by dsimp only [id_eq]; simp)
    have hne : Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ := fun _ hdt ↦ ne_of_gt hdt
    have hlim0 := (hd.tendsto_slope_zero.mono_left (nhdsWithin_mono 0 hne)).div_const (2 * α * b)
    rw [div_self (by positivity)] at hlim0
    refine hlim0.congr' (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦ ?_)
    have hωα : (Real.exp (-2 * b * dt)) ^ α = Real.exp (-(2 * α * b) * dt) := by
      rw [← Real.exp_mul]; congr 1; ring
    dsimp only [Function.comp_apply]
    rw [hωα]; simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero, sub_self, sub_zero]
    set E : ℝ := Real.exp (-(2 * α * b) * dt)
    field_simp [hα0.ne', hb.ne', hdt.ne']
  have hdiff_r : Tendsto (fun dt : ℝ ↦
      (β / Real.exp (-2 * b * dt) + σ ^ 2 * u ^ 2 / 2) ^ α -
        (β / Real.exp (-2 * b * dt)) ^ α) (𝓝[>] 0)
      (𝓝 ((β + σ ^ 2 * u ^ 2 / 2) ^ α - β ^ α)) := by
    have hcont : ContinuousAt (fun dt : ℝ ↦
        (β / Real.exp (-2 * b * dt) + σ ^ 2 * u ^ 2 / 2) ^ α -
          (β / Real.exp (-2 * b * dt)) ^ α) 0 := by
      have hc1 : ContinuousAt (fun dt : ℝ ↦ β / Real.exp (-2 * b * dt)) 0 :=
        continuousAt_const.div (by fun_prop) (by simp)
      refine ((Real.continuousAt_rpow_const _ α (Or.inl ?_)).comp
        (hc1.add continuousAt_const)).sub ((Real.continuousAt_rpow_const _ α (Or.inl ?_)).comp hc1)
      · simp only [neg_mul, Pi.add_apply, mul_zero, neg_zero, Real.exp_zero, div_one, ne_eq]
        positivity
      · simp [hβ.ne']
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hprod_r := ((tendsto_const_nhds (x := -(c * Real.Gamma (1 - α) / α))).mul hslope_r).mul
    hdiff_r
  have hprod_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp hprod_r)
  have hlim_val : (((-(c * Real.Gamma (1 - α) / α) * 1 *
      ((β + σ ^ 2 * u ^ 2 / 2) ^ α - β ^ α) : ℝ) : ℂ)) = sntsCharExp σ α β c u := by
    rw [sntsCharExp_def]
    have hp1 : ((β : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2) ^ (α : ℂ) =
        (((β + σ ^ 2 * u ^ 2 / 2) ^ α : ℝ) : ℂ) := by
      rw [show (β : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 =
        ((β + σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.ofReal_cpow (by positivity)]
    have hp2 : (β : ℂ) ^ (α : ℂ) = ((β ^ α : ℝ) : ℂ) := (Complex.ofReal_cpow hβ.le α).symm
    rw [hp1, hp2]; push_cast; ring
  rw [hlim_val] at hprod_c
  refine hprod_c.congr' (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ouSNTSApproxOneLogChf_def, sntsCharExp_def]
  set ω : ℝ := Real.exp (-2 * b * dt)
  have hω0 : 0 < ω := Real.exp_pos _
  have hp1 : ((β / ω : ℝ) : ℂ) + (σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 =
      ((β / ω + σ ^ 2 * u ^ 2 / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hp1, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_cpow (by positivity)]
  set P1 : ℝ := (β / ω + σ ^ 2 * u ^ 2 / 2) ^ α
  set P2 : ℝ := (β / ω) ^ α
  set W : ℝ := ω ^ α
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hα0.ne', Complex.ofReal_ne_zero.mpr hb.ne',
    Complex.ofReal_ne_zero.mpr hdt.ne']

/-- **First-order small-step consistency of the exact OU-SNTS innovation**: for $0 < \alpha < 1$
and $\nu > 0$,
$\lim_{\Delta t \to 0^+} \mathrm{ouSNTSExactLogChf}\,b\,\sigma\,\alpha\,\nu\,\Delta t\,u /
\Delta t = \mathrm{ntsCharExp}\,0\,\sigma\,\alpha\,\nu\,u$. -/
theorem tendsto_ouSNTSExactLogChf_div_dt (b σ u : ℝ) {α ν : ℝ} (hα1 : α < 1) (hν : 0 < ν) :
    Tendsto (fun dt : ℝ ↦ ouSNTSExactLogChf b σ α ν dt u / (dt : ℂ)) (𝓝[>] 0)
      (𝓝 (ntsCharExp 0 σ α ν u)) := by
  let g (r : ℝ) : ℂ := ntsCharExp 0 σ α ν (u * Real.exp (-b * r))
  have hg_cont : Continuous g := (continuous_ntsCharExp 0 σ hα1 hν).comp (by fun_prop)
  have hg0 : g 0 = ntsCharExp 0 σ α ν u := by simp [g]
  rw [← hg0, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := 0)) (ε / 2) (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with dt ⟨hdt0, hdtδ⟩
  rw [dist_eq_norm, ouSNTSExactLogChf_def]
  have hconst : g 0 = (∫ _ in (0 : ℝ)..dt, g 0) / (dt : ℂ) := by
    rw [intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hdt0.ne')]
  have hsub : (∫ r in (0 : ℝ)..dt, g r) / (dt : ℂ) - g 0 =
      ((dt : ℂ))⁻¹ * ∫ r in (0 : ℝ)..dt, (g r - g 0) := by
    calc (∫ r in (0 : ℝ)..dt, g r) / (dt : ℂ) - g 0
      _ = ((∫ r in (0 : ℝ)..dt, g r) - ∫ _ in (0 : ℝ)..dt, g 0) / (dt : ℂ) := by
            conv_lhs => rw [hconst]
            ring
      _ = ((dt : ℂ))⁻¹ * ∫ r in (0 : ℝ)..dt, (g r - g 0) := by
            rw [← intervalIntegral.integral_sub (hg_cont.intervalIntegrable 0 dt)
              intervalIntegrable_const, div_eq_inv_mul]
  rw [hsub, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hdt0.le]
  have hbound : ‖∫ r in (0 : ℝ)..dt, (g r - g 0)‖ ≤ (ε / 2) * |dt - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr ↦ by
      rw [uIoc_of_le hdt0.le] at hr
      rw [← dist_eq_norm]
      exact (hδ (by rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]; linarith [hr.2])).le
  rw [sub_zero, abs_of_pos hdt0] at hbound
  calc dt⁻¹ * ‖∫ r in (0 : ℝ)..dt, (g r - g 0)‖
    _ ≤ dt⁻¹ * ((ε / 2) * dt) := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hdt0.le)
    _ = ε / 2 := by field_simp [hdt0.ne']
    _ < ε := by linarith

private lemma intervalIntegral_pos_of_pos_on_Ioc {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc a b)) (hg_pos : ∀ x ∈ Ioc a b, 0 < g x) :
    0 < ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab.le]
  have hint : IntegrableOn g (Ioc a b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mp
      (hg_cont.intervalIntegrable_of_Icc hab.le)
  refine (setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ (hg_pos x hx).le) hint).mpr ?_
  rw [inter_eq_right.mpr fun x hx ↦ ne_of_gt (hg_pos x hx), Real.volume_Ioc]
  exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)

/-- **Finite-step bias of Approximation 1** (Section 3.2, lines 779–781): for any positive step
$\Delta t > 0$, $\sigma \ne 0$, and $u \ne 0$, omitting $M_2$ yields a characteristic function
strictly different from that of `ouSNTSIntegral b σ α ν dt`. -/
theorem charFun_approxOne_ne_exact {b σ α ν dt u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (hdt : 0 < dt)
    (hσ : σ ≠ 0) (hu : u ≠ 0) :
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    charFun (ouSNTSApproxOneMeasure σ α β c b dt) u ≠
      charFun (Measure.map (ouSNTSIntegral b σ α ν dt) (ntsLaw α ν)) u := by
  intro β c
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hc : 0 < c := by positivity
  let ω : ℝ := Real.exp (-2 * b * dt)
  have hω0 : 0 < ω := Real.exp_pos _
  have hω1 : ω < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ω : 1 < 1 / ω := (one_lt_div hω0).mpr hω1
  let lam : ℝ := σ ^ 2 * u ^ 2 / 2
  have hlam_pos : 0 < lam := div_pos (mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hu))
    zero_lt_two
  obtain ⟨P', hP', M₁, M₂, X, hind, _, hM₂_law, hX_law⟩ :=
    exists_indep_ouSNTS_decomp_rv hα0 hα1 hν hb hdt
  have hM₂X : IndepFun M₂ X P' := by
    simpa using hind.indepFun (i := (1 : Fin 3)) (j := (2 : Fin 3)) (by decide)
  rw [ouSNTSApproxOneMeasure_def,
    charFun_ouSNTSIntegral_eq_decomp σ hα0 hα1 hν hb hdt hM₂X hM₂_law hX_law u]
  have hcf1_ne : charFun (Measure.map
      (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1)
      (sntsLaw α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)))) u ≠ 0 := by
    rw [← ouSNTSApproxOneMeasure_def, charFun_ouSNTSApproxOneMeasure σ hα0 hα1 hβ hc hb hdt u]
    exact Complex.exp_ne_zero _
  have hμ₂_nn : ∀ᵐ v ∂(ouSNTSCompoundPoissonMeasure α β c b dt), 0 ≤ v := by
    refine (ae_iff).mpr ?_
    rw [show {x : ℝ | ¬ 0 ≤ x} = Iio 0 by ext x; simp,
      ouSNTSCompoundPoissonMeasure_def,
      TauCeti.Probability.compoundPoissonMeasure_apply_eq_tsum, tsum_eq_zero_iff]
    intro n
    rw [convolutionPower_jumpDensity_Iio_zero α β ω n, mul_zero]
  have hcf2_lt1 : charFun (Measure.map (normalVarianceMeanMix 0 0 σ M₂ X) P') u ≠ 1 := by
    rw [charFun_normalVarianceMeanMix_of_hasLaw 0 0 σ hM₂_law hμ₂_nn hM₂X hX_law u]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, one_mul, zero_add]
    have hcongr : (fun v : ℝ ↦ Complex.exp (Complex.I * (Complex.I * (σ : ℂ) ^ 2 *
        (u : ℂ) ^ 2 / 2) * (v : ℂ))) =
        fun v : ℝ ↦ ((Real.exp (-lam * v) : ℝ) : ℂ) := by
      ext v; rw [Complex.ofReal_exp]; congr 1; dsimp [lam]; push_cast
      linear_combination ((σ : ℂ) ^ 2 * (u : ℂ) ^ 2 / 2 * (v : ℂ)) * Complex.I_sq
    rw [hcongr, integral_complex_ofReal, ne_eq, Complex.ofReal_eq_one,
      integral_exp_mul_ouSNTSCompoundPoissonMeasure hα0 hα1 hβ hc hb hdt hlam_pos.le,
      Real.exp_eq_one_iff]
    have hint_pos : 0 < ∫ v in (1 : ℝ)..(1 / ω),
        (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v) := by
      have hcont_int : ContinuousOn (fun v : ℝ ↦
          (1 - (1 + lam / (β * v)) ^ (α - 1)) * ((v ^ α - 1) / v)) (Icc 1 (1 / ω)) := by
        have hv_ne : ∀ v ∈ Icc (1 : ℝ) (1 / ω), v ≠ 0 :=
          fun v hv ↦ (zero_lt_one.trans_le hv.1).ne'
        refine (continuousOn_const.sub ((continuousOn_const.add
            (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
              fun v hv ↦ mul_ne_zero hβ.ne' (hv_ne v hv))).rpow_const
            fun v hv ↦ Or.inl ?_)).mul
          (((continuousOn_id.rpow_const fun v hv ↦ Or.inl (hv_ne v hv)).sub
            continuousOn_const).div continuousOn_id hv_ne)
        have hv0 : 0 < v := zero_lt_one.trans_le hv.1
        change (1 + lam / (β * v)) ≠ 0; positivity
      refine intervalIntegral_pos_of_pos_on_Ioc h1ω hcont_int fun v hv ↦ ?_
      have hv0 : 0 < v := zero_lt_one.trans hv.1
      have hvα : 1 < v ^ α := Real.one_lt_rpow hv.1 hα0
      have hbase : 1 < 1 + lam / (β * v) := by linarith [div_pos hlam_pos (mul_pos hβ hv0)]
      have hrpow_lt : (1 + lam / (β * v)) ^ (α - 1) < 1 :=
        Real.rpow_lt_one_of_one_lt_of_neg hbase (by linarith)
      exact mul_pos (by linarith) (div_pos (by linarith) hv0)
    have hcoef_pos : 0 < c * β ^ α * Real.Gamma (1 - α) / (2 * α * b) := by positivity
    exact (mul_neg_of_neg_of_pos (neg_neg_of_pos hcoef_pos) hint_pos).ne
  intro heq
  have heq' : charFun (Measure.map
      (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1)
      (sntsLaw α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)))) u *
      charFun (Measure.map (normalVarianceMeanMix 0 0 σ M₂ X) P') u =
      charFun (Measure.map
        (sntsProcess σ α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)) 1)
        (sntsLaw α (β / ω) (c * (1 - ω ^ α) / (2 * α * b)))) u * 1 := by
    rw [mul_one]; exact heq.symm
  exact hcf2_lt1 (mul_left_cancel₀ hcf1_ne heq')

/-- **Finite-step bias of Approximation 2** (Section 3.2, lines 779–781): for any positive step
$\Delta t > 0$, $\sigma \ne 0$, and $u \ne 0$, the Euler SNTS approximation
$L_Y(\Delta t) \sim \mathcal{SNTS}(\sigma, \alpha, \beta, c \Delta t)$ has a characteristic
function strictly different from that of `ouSNTSIntegral b σ α ν dt`. -/
theorem charFun_approxTwo_ne_exact {b σ α ν dt u : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hν : 0 < ν) (hb : 0 < b) (hdt : 0 < dt)
    (hσ : σ ≠ 0) (hu : u ≠ 0) :
    let β : ℝ := (1 - α) / ν
    let c : ℝ := (1 / Real.Gamma (1 - α)) * β ^ (1 - α)
    charFun (ouSNTSApproxTwoMeasure σ α β c dt) u ≠
      charFun (Measure.map (ouSNTSIntegral b σ α ν dt) (ntsLaw α ν)) u := by
  intro β c
  have h1α : 0 < 1 - α := by linarith
  have hβ : 0 < β := div_pos h1α hν
  have hΓ : 0 < Real.Gamma (1 - α) := Real.Gamma_pos_of_pos h1α
  have hc : 0 < c := by positivity
  let lam : ℝ := σ ^ 2 * u ^ 2 / 2
  have hlam_pos : 0 < lam := div_pos (mul_pos (sq_pos_of_ne_zero hσ) (sq_pos_of_ne_zero hu))
    zero_lt_two
  have hQ := isSubordinatorLevyMeasure_ntsSubordinatorMeasure hα0 hα1 hν
  have hsub := hasZeroDriftSubordinatorLaw_prmSubordinator hQ
  have hm := measurable_ouSNTSIntegral_nonneg b σ hα0 hα1 hν hdt.le
  rw [charFun_ouSNTSApproxTwoMeasure σ hα0 hα1 hβ hc hdt.le u, ouSNTSApproxTwoLogChf_def,
    sntsCharExp_unitMean_eq_ntsCharExp σ hα0 hα1 hν u, charFun_apply_real,
    integral_map hm.aemeasurable (by fun_prop)]
  simp_rw [show ∀ x : ℝ, (u : ℂ) * (x : ℂ) * Complex.I = Complex.I * (u : ℂ) * (x : ℂ) by
    intro x; ring]
  rw [charFun_ouSNTSIntegral_eq_laplace_subordinator_ou hb σ hα0 hα1 hν hdt.le u,
    laplace_ouIntegralProcess_subordinator (by positivity : 0 < 2 * b) hsub hdt.le hlam_pos.le]
  let Φ (y : ℝ) : ℝ := ((1 - α) / (α * ν)) * ((1 + ν * y / (1 - α)) ^ α - 1)
  have hnts_eq : (dt : ℂ) * ntsCharExp 0 σ α ν u = ((-(dt * Φ lam) : ℝ) : ℂ) := by
    rw [ntsCharExp_def]
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    have hbase : 1 + (ν : ℂ) * ((u : ℂ) ^ 2 * (σ : ℂ) ^ 2 / 2) / ((1 - α : ℝ) : ℂ) =
        ((1 + ν * lam / (1 - α) : ℝ) : ℂ) := by dsimp [lam]; push_cast; ring
    rw [hbase, ← Complex.ofReal_cpow (by positivity)]
    dsimp [Φ]; push_cast; ring
  rw [hnts_eq, ← Complex.ofReal_exp]
  intro heq
  have hreal := neg_inj.mp (Real.exp_injective (Complex.ofReal_injective heq))
  have hrhs : (∫ r in (0 : ℝ)..dt, ∫ x in Set.Ioi (0 : ℝ),
      (1 - Real.exp (-(lam * Real.exp (-(2 * b) * r)) * x)) ∂(ntsSubordinatorMeasure α ν)) =
      ∫ r in (0 : ℝ)..dt, Φ (lam * Real.exp (-(2 * b) * r)) :=
    intervalIntegral.integral_congr fun r _ ↦
      ntsSubordinator_laplace_exponent hα0 hα1 hν (by positivity)
  have hlhs : dt * Φ lam = ∫ _ in (0 : ℝ)..dt, Φ lam := by
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hlhs, hrhs] at hreal
  have hcont_sub : Continuous (fun r : ℝ ↦ Φ lam - Φ (lam * Real.exp (-(2 * b) * r))) := by
    refine continuous_const.sub (continuous_const.mul ((Continuous.rpow_const
      (by fun_prop) fun r ↦ Or.inl ?_).sub continuous_const))
    positivity
  have hdiff_zero : (∫ r in (0 : ℝ)..dt, (Φ lam - Φ (lam * Real.exp (-(2 * b) * r)))) = 0 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (by
        refine Continuous.intervalIntegrable (continuous_const.mul ((Continuous.rpow_const
          (by fun_prop) fun r ↦ Or.inl ?_).sub continuous_const)) 0 dt
        positivity), hreal, sub_self]
  have hdiff_pos : 0 < ∫ r in (0 : ℝ)..dt, (Φ lam - Φ (lam * Real.exp (-(2 * b) * r))) := by
    refine intervalIntegral_pos_of_pos_on_Ioc hdt hcont_sub.continuousOn fun r hr ↦ ?_
    dsimp only [Φ]
    have hexp_lt : Real.exp (-(2 * b) * r) < 1 :=
      Real.exp_lt_one_iff.mpr (by nlinarith [hr.1])
    have harg_lt : 1 + ν * (lam * Real.exp (-(2 * b) * r)) / (1 - α) <
        1 + ν * lam / (1 - α) := by
      refine (add_lt_add_iff_left 1).mpr (div_lt_div_of_pos_right ?_ h1α)
      exact mul_lt_mul_of_pos_left (mul_lt_of_lt_one_right hlam_pos hexp_lt) hν
    have hrpow_lt : (1 + ν * (lam * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α <
        (1 + ν * lam / (1 - α)) ^ α :=
      Real.rpow_lt_rpow (by positivity) harg_lt hα0
    have hcoef_pos : 0 < (1 - α) / (α * ν) := by positivity
    have hsub_pos : 0 < ((1 + ν * lam / (1 - α)) ^ α - 1) -
        ((1 + ν * (lam * Real.exp (-(2 * b) * r)) / (1 - α)) ^ α - 1) := by linarith
    simpa only [mul_sub] using mul_pos hcoef_pos hsub_pos
  linarith

end SmallStepApproximations

end Papers.arxiv_2105_03071
