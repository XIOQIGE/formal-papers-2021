module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Radford, "The gamma function and a
   certain sequence of differences", arXiv:2106.01983 (v1), https://arxiv.org/abs/2106.01983.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01983.GammaRootSeries
public import Papers.arxiv_2106_01983.HarmonicTrigammaEstimates

import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Scaled Logarithmic-Gamma Derivatives and Gamma-Root Asymptotics

This module formalizes the integral-test bounds, integer evaluations, harmonic-root monotonicity,
and first- and second-derivative asymptotics of Sections 2 and 3 of David E. Radford, *The gamma
function and a certain sequence of differences* (`arXiv:2106.01983v1`), in Lean with standard
axioms.

On $(0, \infty)$, we study $h(x) = x f'(x)$ and its deficit $d(x) = 1 - h(x)$, establish the strict
integral-test inequalities $1 - \frac{\ln(1 + x)}{x} < h(x) < \frac{x}{x + 1}$ and the resulting
estimates for $d(x)$ and $d(x)^2$, evaluate $h(m)$ and $d(m)$ at positive integers $m \ge 1$ in
terms of the Euler–Mascheroni approximations $C_n$ and harmonic-root differences $D_m$, and deduce
strict monotonicity of $D_m$, Stirling-type root limits, two-sided derivative bounds for $G'(x)$ via
$R(x) = \frac{1 + x}{x^2}(x - \ln(1 + x))$, and the asymptotic limits of $G'(x)$, $G(x)/x$,
$x G''(x)$, $x^2 G''(x)$, $A(x) = e G'(x)$, and $a(x) = (A(x) - 1) x$.

## Main declarations

* `Papers.arxiv_2106_01983.scaledLogGammaDeriv`, `Papers.arxiv_2106_01983.scaledDerivDeficit`:
  $h(x) = x f'(x)$ and $d(x) = 1 - h(x)$, with series expansions, integral-test bounds
  `one_sub_log_div_lt_scaledLogGammaDeriv` and `scaledLogGammaDeriv_lt_div_add_one`, deficit bounds
  `inv_add_one_lt_scaledDerivDeficit` and `scaledDerivDeficit_lt_log_div`, and asymptotic limits
  `tendsto_scaledLogGammaDeriv`, `tendsto_scaledDerivDeficit`, and
  `tendsto_sq_mul_deriv2_add_sq_deriv_logGammaDiv`.
* `Papers.arxiv_2106_01983.scaledLogGammaDerivPartial`: partial sums $h_N(x)$, integer identity
  `scaledLogGammaDerivPartial_natCast_eq`, closed forms
  `scaledLogGammaDeriv_natCast_eq_sum_eulerUpperSeq` and
  `scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq`, and harmonic-root formulas
  `scaledDerivDeficit_natCast_eq_harmonicRootDiff` and
  `scaledLogGammaDeriv_natCast_eq_harmonicRootDiff`.
* `Papers.arxiv_2106_01983.tendsto_harmonicRootDiff`,
  `Papers.arxiv_2106_01983.strictMonoOn_harmonicRootDiff`,
  `Papers.arxiv_2106_01983.tendsto_factorialRoot_div`,
  `Papers.arxiv_2106_01983.tendsto_deriv_gammaRoot`,
  `Papers.arxiv_2106_01983.tendsto_gammaRoot_div`,
  `Papers.arxiv_2106_01983.tendsto_mul_deriv2_gammaRoot`: convergence and strict monotonicity of
  $D_m$, asymptotic ratio $\sqrt[m]{m!}/m \to 1/e$, and limits of $G'(x)$, $G(x)/x$, and $x G''(x)$.
* `Papers.arxiv_2106_01983.gammaRootRatioFactor`: $R(x) = \frac{1 + x}{x^2}(x - \ln(1 + x))$,
  strict monotonicity on $(0, \infty)$, two-sided bounds on $G'(x)$, and
  `strictMonoOn_gammaRoot_div_add_one_mul_rpow`.
* `Papers.arxiv_2106_01983.rescaledGammaRootDeriv`,
  `Papers.arxiv_2106_01983.rescaledDerivRemainder`: $A(x) = e G'(x)$ and $a(x) = (A(x) - 1) x$,
  trigamma-tail estimates `neg_half_add_lt_mul_trigammaTail_sub`,
  `mul_trigammaTail_sub_lt_neg_half_add`, and `tendsto_mul_trigammaTail_sub`, second-derivative
  asymptotic `tendsto_sq_mul_deriv2_gammaRoot`, and L'Hôpital limit
  `tendsto_rescaledDerivRemainder`.

## Source correspondence

* `` (Section 2, lines 139–170), ``,
  ``, ``,
  ``, ``: `scaledLogGammaDeriv`,
  `hasSum_scaledLogGammaDeriv`, `scaledLogGammaDeriv_eq_tsum`, `scaledLogGammaDeriv_pos`,
  `scaledDerivDeficit`, `scaledDerivDeficit_eq_digamma`, `scaledLogGammaDeriv_kernel_pos`,
  `strictAntiOn_scaledLogGammaDeriv_kernel`, `integrableOn_scaledLogGammaDeriv_kernel`,
  `integral_scaledLogGammaDeriv_kernel`, `one_sub_log_div_lt_scaledLogGammaDeriv`,
  `scaledLogGammaDeriv_lt_div_add_one`, `tendsto_scaledLogGammaDeriv`, `tendsto_scaledDerivDeficit`,
  `inv_add_one_lt_scaledDerivDeficit`, `scaledDerivDeficit_lt_log_div`,
  `inv_add_one_sq_lt_scaledDerivDeficit_sq`, `scaledDerivDeficit_sq_lt_log_div_sq`,
  `one_sub_div_sq_lt_trigammaTail_add_deficit_sq`, `trigammaTail_add_deficit_sq_lt`,
  `tendsto_sq_mul_deriv2_add_sq_deriv_logGammaDiv`, `tendsto_deriv2_add_sq_deriv_logGammaDiv`.
* ``, ``, ``, ``
  (Section 2, lines 173–235): `scaledLogGammaDerivPartial`, `tendsto_scaledLogGammaDerivPartial`,
  `scaledLogGammaDerivPartial_natCast_eq`, `log_add_sub_log_sub_sum_inv_eq`,
  `scaledLogGammaDeriv_natCast_eq_sum_eulerUpperSeq`,
  `scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq`,
  `inv_add_one_lt_eulerMascheroni_sub_sum_eulerUpperSeq`,
  `eulerMascheroni_sub_sum_eulerUpperSeq_lt_log_div`,
  `scaledDerivDeficit_natCast_eq_harmonicRootDiff`,
  `scaledLogGammaDeriv_natCast_eq_harmonicRootDiff`.
* ``, ``, ``
  (Section 2, lines 236–258): `tendsto_harmonicRootDiff`, `tendsto_div_factorialRoot`,
  `tendsto_factorialRoot_div`, `strictAntiOn_logGammaDiv_sub_log_add_one`,
  `strictAntiOn_gammaRoot_div_add_one`, `tendsto_log_factorialRoot_div_add_one`,
  `strictMonoOn_harmonicRootDiff`, `tendsto_logGammaDiv_sub_log_add_one`,
  `add_one_mul_deriv_logGammaDiv_pos`, `tendsto_add_one_mul_deriv_logGammaDiv`,
  `tendsto_deriv_gammaRoot`, `tendsto_gammaRoot_div`, `tendsto_mul_deriv2_gammaRoot`,
  `gammaRootRatioFactor`, `gammaRootRatioFactor_pos`, `gammaRootRatioFactor_lt_one`,
  `strictMonoOn_gammaRootRatioFactor`, `tendsto_gammaRootRatioFactor`,
  `gammaRoot_div_add_one_mul_ratio_le_deriv_gammaRoot`, `deriv_gammaRoot_le_gammaRoot_div_add_one`,
  `strictMonoOn_gammaRoot_div_add_one_mul_rpow`.
* `` (Section 3, lines 259–306), ``, ``,
  ``, ``: `rescaledGammaRootDeriv`,
  `tendsto_rescaledGammaRootDeriv`, `rescaledDerivRemainder`,
  `rescaledGammaRootDeriv_eq_one_add_div`, `deriv_rescaledDerivRemainder`,
  `tendsto_deriv_rescaledDerivRemainder`, `mul_trigammaTail_sub_eq`,
  `neg_half_add_lt_mul_trigammaTail_sub`, `mul_trigammaTail_sub_lt_neg_half_add`,
  `tendsto_mul_trigammaTail_sub`, `sq_mul_deriv2_gammaRoot_eq`, `sq_mul_deriv2_gammaRoot_eq_div`,
  `tendsto_mul_scaledDerivDeficit_sq`, `tendsto_sq_mul_deriv2_gammaRoot`,
  `tendsto_rescaledDerivRemainder`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology

namespace Papers.arxiv_2106_01983

/-! ### Section 2: Scaled derivative $h(x) = x f'(x)$, deficit $d(x)$, and integral test -/

/-- The scaled logarithmic-Gamma quotient derivative $h(x) = x f'(x)$. -/
def scaledLogGammaDeriv (x : ℝ) : ℝ := x * deriv logGammaDiv x

/-- Definitional unfolding of `scaledLogGammaDeriv`. -/
theorem scaledLogGammaDeriv_def (x : ℝ) :
    scaledLogGammaDeriv x = x * deriv logGammaDiv x := (rfl)

/-- Infinite series `HasSum` representation for $h(x) = x f'(x)$ on $(0, \infty)$. -/
theorem hasSum_scaledLogGammaDeriv {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ 1 / x * Real.log (1 + x / ((n : ℝ) + 1)) - 1 / (x + ((n : ℝ) + 1)))
      (scaledLogGammaDeriv x) := by
  rw [scaledLogGammaDeriv_def]
  exact hasSum_mul_deriv_logGammaDiv hx

/-- Infinite series formula for $h(x) = x f'(x)$ on $(0, \infty)$. -/
theorem scaledLogGammaDeriv_eq_tsum {x : ℝ} (hx : 0 < x) :
    scaledLogGammaDeriv x =
      ∑' n : ℕ, (1 / x * Real.log (1 + x / ((n : ℝ) + 1)) - 1 / (x + ((n : ℝ) + 1))) := by
  rw [scaledLogGammaDeriv_def]
  exact mul_deriv_logGammaDiv_eq_tsum hx

/-- For every $x > 0$, $h(x) = x f'(x) > 0$. -/
theorem scaledLogGammaDeriv_pos {x : ℝ} (hx : 0 < x) : 0 < scaledLogGammaDeriv x := by
  rw [scaledLogGammaDeriv_def]
  exact mul_deriv_logGammaDiv_pos hx

/-- The asymptotic deficit $d(x) = 1 - h(x) = 1 - x f'(x)$. -/
def scaledDerivDeficit (x : ℝ) : ℝ := 1 - scaledLogGammaDeriv x

/-- Definitional unfolding of `scaledDerivDeficit`. -/
theorem scaledDerivDeficit_def (x : ℝ) :
    scaledDerivDeficit x = 1 - scaledLogGammaDeriv x := (rfl)

/-- Closed-form expression $d(x) = 1 - \psi(x + 1) + \frac{\ln \Gamma(x + 1)}{x}$ for $x > 0$. -/
theorem scaledDerivDeficit_eq_digamma {x : ℝ} (hx : 0 < x) :
    scaledDerivDeficit x = 1 - Real.digamma (x + 1) + Real.log (Real.Gamma (x + 1)) / x := by
  rw [scaledDerivDeficit_def, scaledLogGammaDeriv_def, mul_deriv_logGammaDiv_eq_digamma_add_one hx,
    logGammaDiv_def]
  ring

private theorem strict_integral_test_Ioi_one {D : ℝ → ℝ} (hcont : ContinuousOn D (Set.Ici 1))
    (hanti : StrictAntiOn D (Set.Ici 1)) (hnn : ∀ t ∈ Set.Ici (1 : ℝ), 0 ≤ D t)
    (hint : IntegrableOn D (Set.Ioi (1 : ℝ))) :
    (∫ t in Set.Ioi (1 : ℝ), D t < ∑' n : ℕ, D ((n : ℝ) + 1)) ∧
      (∑' n : ℕ, D ((n : ℝ) + 1) < D 1 + ∫ t in Set.Ioi (1 : ℝ), D t) := by
  have hsum0 : Summable (fun n : ℕ ↦ D (n : ℝ)) :=
    (by simpa using hanti.antitoneOn : AntitoneOn D (Set.Ici ((1 : ℕ) : ℝ)))
      |>.summable_of_integrableOn_Ioi (by simpa using hint)
      (fun t ht ↦ hnn t (le_of_lt (by simpa using ht)))
  have hsum1 : Summable (fun n : ℕ ↦ D ((n : ℝ) + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hsum0
  have hsum2 : Summable (fun n : ℕ ↦ D ((n : ℝ) + 2)) := by
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (summable_nat_add_iff 2).mpr hsum0
  have hint_Ioi2 : IntegrableOn D (Set.Ioi (2 : ℝ)) := hint.mono_set (Ioi_subset_Ioi one_le_two)
  have hsplit_int : ∫ t in Set.Ioi (1 : ℝ), D t =
      (∫ t in (1 : ℝ)..2, D t) + ∫ t in Set.Ioi (2 : ℝ), D t := by
    rw [intervalIntegral.integral_of_le one_le_two, ← setIntegral_union Ioc_disjoint_Ioi_same
      measurableSet_Ioi (hint.mono_set Ioc_subset_Ioi_self) hint_Ioi2,
      Ioc_union_Ioi_eq_Ioi one_le_two]
  have hcont12 : ContinuousOn D (Set.Icc 1 2) := hcont.mono fun _ ht ↦ ht.1
  have hD2_lt_D1 : D 2 < D 1 :=
    hanti Set.self_mem_Ici (by norm_num : (2 : ℝ) ∈ Set.Ici 1) one_lt_two
  have hint_lt_D1 : (∫ t in (1 : ℝ)..2, D t) < D 1 := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      one_lt_two hcont12 continuousOn_const
      (fun _ ht ↦ hanti.antitoneOn Set.self_mem_Ici (le_of_lt ht.1) (le_of_lt ht.1))
      ⟨2, right_mem_Icc.mpr one_le_two, hD2_lt_D1⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlt; linarith
  have hD2_lt_int : D 2 < ∫ t in (1 : ℝ)..2, D t := by
    have hlt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      one_lt_two continuousOn_const hcont12
      (fun _ ht ↦ hanti.antitoneOn (le_of_lt ht.1) (by norm_num : (2 : ℝ) ∈ Set.Ici 1) ht.2)
      ⟨1, left_mem_Icc.mpr one_le_two, hD2_lt_D1⟩
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hlt; linarith
  have hanti2 : AntitoneOn D (Set.Ici ((2 : ℕ) : ℝ)) :=
    hanti.antitoneOn.mono fun _ ht ↦ le_trans one_le_two (by simpa using ht)
  have hlow2 : ∫ t in Set.Ioi (2 : ℝ), D t ≤ ∑' n : ℕ, D ((n + 2 : ℕ) : ℝ) := by
    simpa using hanti2.integral_le_tsum_comp_add 2 hsum0
      (fun t ht ↦ hnn t (le_trans one_le_two (le_of_lt (by simpa using ht))))
  have hhigh2 : ∑' n : ℕ, D ((n + 2 + 1 : ℕ) : ℝ) ≤ ∫ t in Set.Ioi (2 : ℝ), D t := by
    simpa using hanti2.tsum_comp_add_le_integral 2 (by simpa using hint_Ioi2)
      (fun t ht ↦ hnn t (le_trans one_le_two (le_of_lt (by simpa using ht))))
  have htsum_split1 : (∑' n : ℕ, D ((n : ℝ) + 1)) = D 1 + ∑' n : ℕ, D ((n + 2 : ℕ) : ℝ) := by
    rw [hsum1.tsum_eq_zero_add]; simp only [Nat.cast_zero, zero_add]
    exact congrArg (D 1 + ·) (tsum_congr fun _ ↦ by congr 1; push_cast; ring)
  have htsum_split2 : (∑' n : ℕ, D ((n + 2 : ℕ) : ℝ)) =
      D 2 + ∑' n : ℕ, D ((n + 2 + 1 : ℕ) : ℝ) := by
    have hs : Summable (fun n : ℕ ↦ D ((n + 2 : ℕ) : ℝ)) :=
      hsum2.congr fun _ ↦ by congr 1; push_cast; ring
    rw [hs.tsum_eq_zero_add]; simp only [zero_add, Nat.cast_ofNat]
  exact ⟨by linarith, by linarith⟩

/-- For all $x > 0$ and $t > 0$, $\frac{1}{x}\ln\left(1 + \frac{x}{t}\right) - \frac{1}{x + t} > 0$.
-/
theorem scaledLogGammaDeriv_kernel_pos {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    0 < 1 / x * Real.log (1 + x / t) - 1 / (x + t) := by
  have hlow := div_one_add_lt_log_one_add (by positivity : 0 < x / t)
  have hid : 1 / x * ((x / t) / (1 + x / t)) = 1 / (x + t) := by
    field_simp [hx.ne', ht.ne', show x + t ≠ 0 by linarith, show 1 + x / t ≠ 0 by positivity]; ring
  rw [← hid, ← mul_sub]
  exact mul_pos (one_div_pos.mpr hx) (sub_pos.mpr hlow)

/-- For every $x \in \mathbb{R}$,
$\lim_{t \to \infty} \left(\frac{1}{x}\ln\left(1 + \frac{x}{t}\right) - \frac{1}{x + t}\right) =
0$. -/
theorem tendsto_scaledLogGammaDeriv_kernel_atTop (x : ℝ) :
    Filter.Tendsto (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t) - 1 / (x + t))
      Filter.atTop (nhds 0) := by
  have hdiv : Tendsto (fun t : ℝ ↦ 1 + x / t) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).const_add (1 : ℝ)
  have hlog : Tendsto (fun t : ℝ ↦ Real.log (1 + x / t)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
  have h1 : Tendsto (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t)) atTop (𝓝 0) := by
    simpa using hlog.const_mul (1 / x)
  simpa using h1.sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_left atTop x tendsto_id))

private theorem hasDerivAt_scaledLogGammaDeriv_kernel {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ 1 / x * Real.log (1 + x / u) - 1 / (x + u))
      (-(x / (t * (x + t) ^ 2))) t := by
  have hxt : 0 < x + t := by linarith
  have hd_log1 : HasDerivAt (fun u : ℝ ↦ Real.log (x + u)) (1 / (x + t)) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).const_add x).log hxt.ne'
  have hd_log2 : HasDerivAt Real.log (1 / t) t := by
    simpa only [one_div] using Real.hasDerivAt_log ht.ne'
  have hd1 := (hd_log1.sub hd_log2).const_mul (1 / x)
  refine ((hd1.sub (((hasDerivAt_id' t).const_add x).inv hxt.ne')).congr_of_eventuallyEq
      ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    have hxu : 0 < x + u := by linarith
    dsimp only [Pi.sub_def, Pi.inv_def]
    rw [show 1 + x / u = (x + u) / u by field_simp [hu.ne']; ring, Real.log_div hxu.ne' hu.ne']
    ring
  · field_simp [hx.ne', ht.ne', hxt.ne']; ring

/-- For fixed $x > 0$, $t \mapsto \frac{1}{x}\ln\left(1 + \frac{x}{t}\right) - \frac{1}{x + t}$ is
strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_scaledLogGammaDeriv_kernel {x : ℝ} (hx : 0 < x) :
    StrictAntiOn (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t) - 1 / (x + t)) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ ht ↦ (hasDerivAt_scaledLogGammaDeriv_kernel hx ht).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioi, mem_Ioi] at ht; rw [(hasDerivAt_scaledLogGammaDeriv_kernel hx ht).deriv]
  linarith [show 0 < x / (t * (x + t) ^ 2) by positivity]

private theorem hasDerivAt_scaledLogGammaDeriv_antideriv {x t : ℝ} (hx : 0 < x) (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ (u / x) * Real.log (1 + x / u))
      (1 / x * Real.log (1 + x / t) - 1 / (x + t)) t := by
  have hxt : 0 < x + t := by linarith
  have hd_u : HasDerivAt (fun u : ℝ ↦ u / x) (1 / x) t := by
    simpa only [one_div] using (hasDerivAt_id' t).div_const x
  have h1 : HasDerivAt (fun u : ℝ ↦ Real.log (x + u)) (1 / (x + t)) t := by
    simpa only [one_div] using ((hasDerivAt_id' t).const_add x).log hxt.ne'
  have h2 : HasDerivAt Real.log (1 / t) t := by
    simpa only [one_div] using Real.hasDerivAt_log ht.ne'
  refine ((hd_u.mul (h1.sub h2)).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with u (hu : 0 < u)
    have hxu : 0 < x + u := by linarith
    dsimp only [Pi.mul_def, Pi.sub_def]
    rw [show 1 + x / u = (x + u) / u by field_simp [hu.ne']; ring, Real.log_div hxu.ne' hu.ne']
  · dsimp only [Pi.sub_def]
    rw [show 1 + x / t = (x + t) / t by field_simp [ht.ne']; ring, Real.log_div hxt.ne' ht.ne']
    field_simp [hx.ne', ht.ne', hxt.ne']; ring

private theorem tendsto_scaledLogGammaDeriv_antideriv_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun t : ℝ ↦ (t / x) * Real.log (1 + x / t)) atTop (𝓝 1) := by
  have hlow_lim : Tendsto (fun t : ℝ ↦ t / (t + x)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ 1 - x / (t + x)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop x tendsto_id))
    rw [sub_zero] at hinv
    exact hinv.congr' (eventually_gt_atTop 0 |>.mono fun _ ht ↦ by
      field_simp [show _ + x ≠ 0 by linarith]; ring)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds
    (eventually_gt_atTop 0 |>.mono fun t ht ↦ ?_) (eventually_gt_atTop 0 |>.mono fun t ht ↦ ?_)
  · have h := div_one_add_lt_log_one_add (by positivity : 0 < x / t)
    have hid : (t / x) * ((x / t) / (1 + x / t)) = t / (t + x) := by
      field_simp [hx.ne', ht.ne', show t + x ≠ 0 by linarith, show 1 + x / t ≠ 0 by positivity]
    rw [← hid]; exact mul_le_mul_of_nonneg_left h.le (by positivity)
  · calc
      (t / x) * Real.log (1 + x / t) ≤ (t / x) * (x / t) :=
        mul_le_mul_of_nonneg_left (log_one_add_lt (by positivity)).le (by positivity)
      _ = 1 := by field_simp [hx.ne', ht.ne']

/-- Integrability of $t \mapsto \frac{1}{x}\ln\left(1 + \frac{x}{t}\right) - \frac{1}{x + t}$ on
$(1, \infty)$ for $x > 0$. -/
theorem integrableOn_scaledLogGammaDeriv_kernel {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun t : ℝ ↦ 1 / x * Real.log (1 + x / t) - 1 / (x + t)) (Set.Ioi (1 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg'
    (fun _ ht ↦ hasDerivAt_scaledLogGammaDeriv_antideriv hx (zero_lt_one.trans_le ht))
    (fun _ ht ↦ (scaledLogGammaDeriv_kernel_pos hx (zero_lt_one.trans ht)).le)
    (tendsto_scaledLogGammaDeriv_antideriv_atTop hx)

/-- Improper integral evaluation
$\int_1^\infty \left(\frac{1}{x}\ln\left(1 + \frac{x}{t}\right) - \frac{1}{x + t}\right) dt =
1 - \frac{\ln(1 + x)}{x}$ for $x > 0$. -/
theorem integral_scaledLogGammaDeriv_kernel {x : ℝ} (hx : 0 < x) :
    ∫ t in Set.Ioi (1 : ℝ), (1 / x * Real.log (1 + x / t) - 1 / (x + t)) =
      1 - Real.log (1 + x) / x := by
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun _ ht ↦ hasDerivAt_scaledLogGammaDeriv_antideriv hx (zero_lt_one.trans_le ht))
    (fun _ ht ↦ (scaledLogGammaDeriv_kernel_pos hx (zero_lt_one.trans ht)).le)
    (tendsto_scaledLogGammaDeriv_antideriv_atTop hx)
  rw [hint, div_one]; ring

private theorem scaledLogGammaDeriv_integral_bounds {x : ℝ} (hx : 0 < x) :
    (1 - Real.log (1 + x) / x < scaledLogGammaDeriv x) ∧
      (scaledLogGammaDeriv x < x / (x + 1)) := by
  have htest := strict_integral_test_Ioi_one
    (D := fun t ↦ 1 / x * Real.log (1 + x / t) - 1 / (x + t))
    (fun _ ht ↦ (hasDerivAt_scaledLogGammaDeriv_kernel hx
      (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt)
    ((strictAntiOn_scaledLogGammaDeriv_kernel hx).mono fun _ ht ↦ zero_lt_one.trans_le ht)
    (fun _ ht ↦ (scaledLogGammaDeriv_kernel_pos hx (zero_lt_one.trans_le ht)).le)
    (integrableOn_scaledLogGammaDeriv_kernel hx)
  rw [integral_scaledLogGammaDeriv_kernel hx, ← scaledLogGammaDeriv_eq_tsum hx, div_one] at htest
  have hid : (1 / x * Real.log (1 + x) - 1 / (x + 1)) + (1 - Real.log (1 + x) / x) =
      x / (x + 1) := by field_simp [hx.ne', show x + 1 ≠ 0 by linarith]; ring
  exact ⟨htest.1, by linarith [htest.2]⟩

/-- Strict integral-test lower bound $1 - \frac{\ln(1 + x)}{x} < h(x)$ for $x > 0$. -/
theorem one_sub_log_div_lt_scaledLogGammaDeriv {x : ℝ} (hx : 0 < x) :
    1 - Real.log (1 + x) / x < scaledLogGammaDeriv x :=
  (scaledLogGammaDeriv_integral_bounds hx).1

/-- Strict integral-test upper bound $h(x) < \frac{x}{x + 1}$ for $x > 0$. -/
theorem scaledLogGammaDeriv_lt_div_add_one {x : ℝ} (hx : 0 < x) :
    scaledLogGammaDeriv x < x / (x + 1) :=
  (scaledLogGammaDeriv_integral_bounds hx).2

/-! ### Asymptotic limits and estimates for $h(x)$, $d(x)$, and $f''(x) + f'(x)^2$ -/

private theorem tendsto_one_add_div_self_atTop :
    Tendsto (fun x : ℝ ↦ (1 + x) / x) atTop (𝓝 1) := by
  have h1 : Tendsto (fun x : ℝ ↦ 1 / x + 1) atTop (𝓝 (0 + 1)) :=
    (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_const_nhds
  rw [zero_add] at h1
  exact h1.congr' (eventually_gt_atTop 0 |>.mono fun _ hx ↦ by field_simp [hx.ne'])

private theorem tendsto_add_one_div_self_atTop :
    Tendsto (fun x : ℝ ↦ (x + 1) / x) atTop (𝓝 1) :=
  tendsto_one_add_div_self_atTop.congr fun _ ↦ by rw [add_comm]

private theorem tendsto_log_one_add_div_atTop :
    Tendsto (fun x : ℝ ↦ Real.log (1 + x) / x) atTop (𝓝 0) := by
  have hlog : Tendsto (fun y : ℝ ↦ Real.log y / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hcomp : Tendsto (fun x : ℝ ↦ Real.log (1 + x) / (1 + x)) atTop (𝓝 0) :=
    hlog.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hmul := hcomp.mul tendsto_one_add_div_self_atTop
  rw [zero_mul] at hmul
  exact hmul.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ by
    field_simp [hx.ne', show 1 + x ≠ 0 by linarith])

/-- Asymptotic limit $\lim_{x \to \infty} h(x) = 1$. -/
theorem tendsto_scaledLogGammaDeriv : Filter.Tendsto scaledLogGammaDeriv Filter.atTop (nhds 1) := by
  have hlow : Tendsto (fun x : ℝ ↦ 1 - Real.log (1 + x) / x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_log_one_add_div_atTop
  have hhigh : Tendsto (fun x : ℝ ↦ x / (x + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x : ℝ ↦ 1 - 1 / (x + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub
        (tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop 1 tendsto_id))
    rw [sub_zero] at h1
    exact h1.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ by
      field_simp [show x + 1 ≠ 0 by linarith]; ring)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (eventually_gt_atTop 0 |>.mono fun _ hx ↦ (one_sub_log_div_lt_scaledLogGammaDeriv hx).le)
    (eventually_gt_atTop 0 |>.mono fun _ hx ↦ (scaledLogGammaDeriv_lt_div_add_one hx).le)

/-- Asymptotic limit $\lim_{x \to \infty} d(x) = 0$. -/
theorem tendsto_scaledDerivDeficit : Filter.Tendsto scaledDerivDeficit Filter.atTop (nhds 0) := by
  have h := tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_scaledLogGammaDeriv
  rw [sub_self] at h
  exact h.congr fun x ↦ (scaledDerivDeficit_def x).symm

/-- Strict lower bound $\frac{1}{x + 1} < d(x)$ for $x > 0$. -/
theorem inv_add_one_lt_scaledDerivDeficit {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) < scaledDerivDeficit x := by
  rw [scaledDerivDeficit_def]
  have hid : 1 - x / (x + 1) = 1 / (x + 1) := by field_simp [show x + 1 ≠ 0 by linarith]; ring
  linarith [scaledLogGammaDeriv_lt_div_add_one hx]

/-- For every $x > 0$, $d(x) > 0$. -/
theorem scaledDerivDeficit_pos {x : ℝ} (hx : 0 < x) : 0 < scaledDerivDeficit x :=
  (by positivity : 0 < 1 / (x + 1)).trans (inv_add_one_lt_scaledDerivDeficit hx)

/-- Strict upper bound $d(x) < \frac{\ln(1 + x)}{x}$ for $x > 0$. -/
theorem scaledDerivDeficit_lt_log_div {x : ℝ} (hx : 0 < x) :
    scaledDerivDeficit x < Real.log (1 + x) / x := by
  rw [scaledDerivDeficit_def]; linarith [one_sub_log_div_lt_scaledLogGammaDeriv hx]

/-- Strict squared lower bound $\frac{1}{(x + 1)^2} < d(x)^2$ for $x > 0$. -/
theorem inv_add_one_sq_lt_scaledDerivDeficit_sq {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ^ 2 < scaledDerivDeficit x ^ 2 := by
  have hsq : (1 / (x + 1)) ^ 2 < scaledDerivDeficit x ^ 2 :=
    pow_lt_pow_left₀ (inv_add_one_lt_scaledDerivDeficit hx) (by positivity) (by norm_num)
  rwa [div_pow, one_pow] at hsq

/-- Strict squared upper bound $d(x)^2 < \left(\frac{\ln(1 + x)}{x}\right)^2$ for $x > 0$. -/
theorem scaledDerivDeficit_sq_lt_log_div_sq {x : ℝ} (hx : 0 < x) :
    scaledDerivDeficit x ^ 2 < (Real.log (1 + x) / x) ^ 2 :=
  pow_lt_pow_left₀ (scaledDerivDeficit_lt_log_div hx) (scaledDerivDeficit_pos hx).le (by norm_num)

/-- Combined integral-test lower bound $1 - \frac{x}{(x + 1)^2} < g(x) + d(x)^2$ for $x > 0$. -/
theorem one_sub_div_sq_lt_trigammaTail_add_deficit_sq {x : ℝ} (hx : 0 < x) :
    1 - x / (x + 1) ^ 2 < trigammaTail x + scaledDerivDeficit x ^ 2 := by
  have hid : x / (x + 1) + 1 / (x + 1) ^ 2 = 1 - x / (x + 1) ^ 2 := by
    field_simp [show x + 1 ≠ 0 by linarith]; ring
  linarith [div_add_one_lt_trigammaTail hx, inv_add_one_sq_lt_scaledDerivDeficit_sq hx]

/-- Combined integral-test upper bound
$g(x) + d(x)^2 < 1 + \left(\frac{\ln(1 + x)}{x}\right)^2 - \frac{1}{(x + 1)^2}$ for $x > 0$. -/
theorem trigammaTail_add_deficit_sq_lt {x : ℝ} (hx : 0 < x) :
    trigammaTail x + scaledDerivDeficit x ^ 2 <
      1 + (Real.log (1 + x) / x) ^ 2 - 1 / (x + 1) ^ 2 := by
  linarith [trigammaTail_lt_one_sub_inv_sq hx, scaledDerivDeficit_sq_lt_log_div_sq hx]

/-- Asymptotic limit $\lim_{x \to \infty} x^2 (f''(x) + f'(x)^2) = 0$. -/
theorem tendsto_sq_mul_deriv2_add_sq_deriv_logGammaDiv :
    Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * (deriv (deriv logGammaDiv) x + deriv logGammaDiv x ^ 2))
      Filter.atTop (nhds 0) := by
  have hsum := tendsto_sq_mul_deriv2_logGammaDiv.add (tendsto_scaledLogGammaDeriv.pow 2)
  rw [show (-1 : ℝ) + 1 ^ 2 = 0 by norm_num] at hsum
  exact hsum.congr fun x ↦ by rw [scaledLogGammaDeriv_def]; ring

/-- Asymptotic limit $\lim_{x \to \infty} (f''(x) + f'(x)^2) = 0$. -/
theorem tendsto_deriv2_add_sq_deriv_logGammaDiv :
    Filter.Tendsto (fun x : ℝ ↦ deriv (deriv logGammaDiv) x + deriv logGammaDiv x ^ 2)
      Filter.atTop (nhds 0) := by
  have hmul := tendsto_sq_mul_deriv2_add_sq_deriv_logGammaDiv.mul
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_pow_atTop (by norm_num : 2 ≠ 0)))
  rw [mul_zero] at hmul
  exact hmul.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ by field_simp [hx.ne'])

/-! ### Partial sums $h_N(x)$ and evaluation at positive integers $x = m$ -/

/-- The $N$-th partial sum $h_N(x) = \sum_{n=1}^N \left(\frac{1}{x}\ln\left(1 + \frac{x}{n}\right) -
\frac{1}{x + n}\right)$ of $h(x)$. -/
def scaledLogGammaDerivPartial (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, (1 / x * Real.log (1 + x / (n : ℝ)) - 1 / (x + (n : ℝ)))

/-- Definitional unfolding of `scaledLogGammaDerivPartial`. -/
theorem scaledLogGammaDerivPartial_def (N : ℕ) (x : ℝ) :
    scaledLogGammaDerivPartial N x =
      ∑ n ∈ Finset.Icc 1 N, (1 / x * Real.log (1 + x / (n : ℝ)) - 1 / (x + (n : ℝ))) := (rfl)

/-- For every $x > 0$, $\lim_{N \to \infty} h_N(x) = h(x)$. -/
theorem tendsto_scaledLogGammaDerivPartial {x : ℝ} (hx : 0 < x) :
    Filter.Tendsto (fun N : ℕ ↦ scaledLogGammaDerivPartial N x)
      Filter.atTop (nhds (scaledLogGammaDeriv x)) := by
  refine (hasSum_scaledLogGammaDeriv hx).tendsto_sum_nat.congr fun N ↦ ?_
  rw [scaledLogGammaDerivPartial_def]
  change (∑ k ∈ Finset.range N, _) = ∑ n ∈ Finset.Ico 1 (N + 1), _
  rw [Finset.sum_Ico_eq_sum_range]
  simp only [add_tsub_cancel_right]
  exact Finset.sum_congr rfl fun k _ ↦ by push_cast; rw [add_comm 1 (k : ℝ)]

/-- Rewriting $h_N(m)$ for integers $1 \le m \le N$ as a finite sum of $m$ logarithmic-harmonic
blocks. -/
theorem scaledLogGammaDerivPartial_natCast_eq {m N : ℕ} (hm : 1 ≤ m) (hmN : m ≤ N) :
    scaledLogGammaDerivPartial N (m : ℝ) =
      1 / (m : ℝ) *
        ∑ l ∈ Finset.Icc 1 m,
          (Real.log ((N : ℝ) + (l : ℝ)) - Real.log (l : ℝ) -
            ∑ n ∈ Finset.Icc 1 N, 1 / ((m : ℝ) + (n : ℝ))) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [scaledLogGammaDerivPartial_def]
  have hlog_sum :
      (∑ n ∈ Finset.Icc 1 N, 1 / (m : ℝ) * Real.log (1 + (m : ℝ) / (n : ℝ))) =
        1 / (m : ℝ) *
          ∑ l ∈ Finset.Icc 1 m, (Real.log ((N : ℝ) + (l : ℝ)) - Real.log (l : ℝ)) := by
    rw [← Finset.mul_sum]; congr 1
    calc
      (∑ n ∈ Finset.Icc 1 N, Real.log (1 + (m : ℝ) / (n : ℝ)))
        = ∑ n ∈ Finset.Icc 1 N, (Real.log ((m + n : ℕ) : ℝ) - Real.log (n : ℝ)) :=
            Finset.sum_congr rfl fun n hn ↦ by
              have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
              rw [show 1 + (m : ℝ) / (n : ℝ) = ((m + n : ℕ) : ℝ) / (n : ℝ) by
                push_cast; field_simp [hn_pos.ne']; ring]
              exact Real.log_div (by positivity) hn_pos.ne'
      _ = ∑ l ∈ Finset.Icc 1 m, (Real.log ((N + l : ℕ) : ℝ) - Real.log (l : ℝ)) :=
            sum_Icc_add_sub_eq (fun k : ℕ ↦ Real.log (k : ℝ)) hm hmN
      _ = ∑ l ∈ Finset.Icc 1 m, (Real.log ((N : ℝ) + (l : ℝ)) - Real.log (l : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  have hrhs :
      (∑ l ∈ Finset.Icc 1 m, (Real.log ((N : ℝ) + (l : ℝ)) - Real.log (l : ℝ) -
          ∑ n ∈ Finset.Icc 1 N, 1 / ((m : ℝ) + (n : ℝ)))) =
        (∑ l ∈ Finset.Icc 1 m, (Real.log ((N : ℝ) + (l : ℝ)) - Real.log (l : ℝ))) -
          (m : ℝ) * ∑ n ∈ Finset.Icc 1 N, 1 / ((m : ℝ) + (n : ℝ)) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, show m + 1 - 1 = m by omega,
      nsmul_eq_mul]
  rw [Finset.sum_sub_distrib, hlog_sum, hrhs]; field_simp [hm_pos.ne']

private theorem sum_Icc_split (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    (∑ j ∈ Finset.Icc 1 a, f j) + (∑ j ∈ Finset.Icc (a + 1) b, f j) =
      ∑ j ∈ Finset.Icc 1 b, f j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = a + d + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : a + 1 ≤ a + d + 1),
      Finset.sum_Icc_succ_top (by omega : 1 ≤ a + d + 1)]
    linarith [ih (Nat.le_add_right a d)]

private theorem sum_Icc_shift (f : ℕ → ℝ) (k c : ℕ) :
    (∑ n ∈ Finset.Icc 1 c, f (k + n)) = ∑ j ∈ Finset.Icc (k + 1) (k + c), f j := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 c), show k + (c + 1) = k + c + 1 by omega,
      Finset.sum_Icc_succ_top (by omega : k + 1 ≤ k + c + 1), ih]

/-- Exact finite-$N$ decomposition of the logarithmic-harmonic block in terms of `eulerUpperSeq`. -/
theorem log_add_sub_log_sub_sum_inv_eq {m N l : ℕ} (hlm : l ≤ m) :
    Real.log ((N : ℝ) + (l : ℝ)) - Real.log (l : ℝ) -
        (∑ n ∈ Finset.Icc 1 N, 1 / ((m : ℝ) + (n : ℝ))) =
      -eulerUpperSeq (N + l) + eulerUpperSeq l -
        (∑ j ∈ Finset.Icc (l + 1) m, 1 / ((N : ℝ) + (j : ℝ))) +
        ∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ) := by
  rw [eulerUpperSeq_def, eulerUpperSeq_def, Nat.cast_add]
  have h1 := sum_Icc_split (fun j : ℕ ↦ 1 / (j : ℝ)) hlm
  have h2_shift : (∑ j ∈ Finset.Icc (l + 1) m, 1 / ((N : ℝ) + (j : ℝ))) =
      ∑ j ∈ Finset.Icc (N + l + 1) (N + m), 1 / (j : ℝ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hlm
    rw [← sum_Icc_shift (fun j : ℕ ↦ 1 / ((N : ℝ) + (j : ℝ))) l d,
      show N + (l + d) = N + l + d by omega,
      ← sum_Icc_shift (fun j : ℕ ↦ 1 / (j : ℝ)) (N + l) d]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have h2 := sum_Icc_split (fun j : ℕ ↦ 1 / (j : ℝ)) (by omega : N + l ≤ N + m)
  have h3_shift : (∑ n ∈ Finset.Icc 1 N, 1 / ((m : ℝ) + (n : ℝ))) =
      ∑ j ∈ Finset.Icc (m + 1) (N + m), 1 / (j : ℝ) := by
    rw [Nat.add_comm N m, ← sum_Icc_shift (fun j : ℕ ↦ 1 / (j : ℝ)) m N]
    exact Finset.sum_congr rfl fun _ _ ↦ by push_cast; rfl
  have h3 := sum_Icc_split (fun j : ℕ ↦ 1 / (j : ℝ)) (by omega : m ≤ N + m)
  linarith

private theorem tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ} {g : ι → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N : ℕ ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Closed-form evaluation $h(m) = 1 - \gamma + \frac{\sum_{l=1}^{m-1} C_l - \ln m}{m}$ for
positive integers $m \ge 1$. -/
theorem scaledLogGammaDeriv_natCast_eq_sum_eulerUpperSeq {m : ℕ} (hm : 1 ≤ m) :
    scaledLogGammaDeriv (m : ℝ) =
      1 - Real.eulerMascheroniConstant +
        ((∑ l ∈ Finset.Icc 1 (m - 1), eulerUpperSeq l) - Real.log (m : ℝ)) / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hterm_lim : ∀ l ∈ Finset.Icc 1 m,
      Tendsto (fun N : ℕ ↦ Real.log ((N : ℝ) + (l : ℝ)) - Real.log (l : ℝ) -
          ∑ n ∈ Finset.Icc 1 N, 1 / ((m : ℝ) + (n : ℝ)))
        atTop (𝓝 (-Real.eulerMascheroniConstant + eulerUpperSeq l +
          ∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ))) := by
    intro l hl
    have hC := tendsto_eulerUpperSeq.comp (tendsto_add_atTop_nat l)
    have htail : Tendsto (fun N : ℕ ↦ ∑ j ∈ Finset.Icc (l + 1) m, 1 / ((N : ℝ) + (j : ℝ)))
        atTop (𝓝 0) := by
      have hs := tendsto_sum_finset (Finset.Icc (l + 1) m)
        (f := fun j N ↦ (1 : ℝ) / ((N : ℝ) + (j : ℝ))) (g := fun _ ↦ 0) fun j _ ↦
        (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_atTop_add_const_right atTop (j : ℝ) tendsto_natCast_atTop_atTop)
      rwa [Finset.sum_const_zero] at hs
    have hrhs := ((hC.neg.add_const (eulerUpperSeq l)).sub htail).add_const
      (∑ j ∈ Finset.Icc (l + 1) m, 1 / (j : ℝ))
    rw [sub_zero] at hrhs
    exact hrhs.congr fun N ↦ (log_add_sub_log_sub_sum_inv_eq (Finset.mem_Icc.mp hl).2).symm
  have hlim2 := ((tendsto_sum_finset (Finset.Icc 1 m) hterm_lim).const_mul (1 / (m : ℝ))).congr'
    (eventually_ge_atTop m |>.mono fun _ hN ↦ (scaledLogGammaDerivPartial_natCast_eq hm hN).symm)
  have heq := tendsto_nhds_unique (tendsto_scaledLogGammaDerivPartial hm_pos) hlim2
  have hsplit_C : (∑ l ∈ Finset.Icc 1 m, eulerUpperSeq l) =
      (∑ l ∈ Finset.Icc 1 (m - 1), eulerUpperSeq l) + eulerUpperSeq m := by
    conv_lhs => rw [show m = m - 1 + 1 by omega]
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m - 1 + 1), show m - 1 + 1 = m by omega]
  rw [heq, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show m + 1 - 1 = m by omega, nsmul_eq_mul, sum_Icc_sum_Icc_inv_eq_sub_eulerUpperSeq m,
    hsplit_C]
  field_simp [hm_pos.ne']; ring

/-- Closed-form evaluation $d(m) = \gamma - \frac{\sum_{l=1}^{m-1} C_l - \ln m}{m}$ for positive
integers $m \ge 1$. -/
theorem scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq {m : ℕ} (hm : 1 ≤ m) :
    scaledDerivDeficit (m : ℝ) =
      Real.eulerMascheroniConstant -
        ((∑ l ∈ Finset.Icc 1 (m - 1), eulerUpperSeq l) - Real.log (m : ℝ)) / (m : ℝ) := by
  rw [scaledDerivDeficit_def, scaledLogGammaDeriv_natCast_eq_sum_eulerUpperSeq hm]; ring

/-- Lower bound $\frac{1}{m + 1} < \gamma - \frac{\sum_{l=1}^{m-1} C_l - \ln m}{m}$ for $m \ge 1$.
-/
theorem inv_add_one_lt_eulerMascheroni_sub_sum_eulerUpperSeq {m : ℕ} (hm : 1 ≤ m) :
    1 / ((m : ℝ) + 1) <
      Real.eulerMascheroniConstant -
        ((∑ l ∈ Finset.Icc 1 (m - 1), eulerUpperSeq l) - Real.log (m : ℝ)) / (m : ℝ) := by
  rw [← scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq hm]
  exact inv_add_one_lt_scaledDerivDeficit (Nat.cast_pos.mpr hm)

/-- Upper bound $\gamma - \frac{\sum_{l=1}^{m-1} C_l - \ln m}{m} < \frac{\ln(1 + m)}{m}$ for
$m \ge 1$. -/
theorem eulerMascheroni_sub_sum_eulerUpperSeq_lt_log_div {m : ℕ} (hm : 1 ≤ m) :
    Real.eulerMascheroniConstant -
        ((∑ l ∈ Finset.Icc 1 (m - 1), eulerUpperSeq l) - Real.log (m : ℝ)) / (m : ℝ) <
      Real.log (1 + (m : ℝ)) / (m : ℝ) := by
  rw [← scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq hm]
  exact scaledDerivDeficit_lt_log_div (Nat.cast_pos.mpr hm)

/-- For every positive integer $m \ge 1$, $d(m) = \gamma + 1 - D_m$. -/
theorem scaledDerivDeficit_natCast_eq_harmonicRootDiff {m : ℕ} (hm : 1 ≤ m) :
    scaledDerivDeficit (m : ℝ) = Real.eulerMascheroniConstant + 1 - harmonicRootDiff m := by
  rw [scaledDerivDeficit_natCast_eq_sum_eulerUpperSeq hm, div_sum_Icc_eulerUpperSeq_sub_log_eq hm]
  ring

/-- For every positive integer $m \ge 1$, $h(m) = D_m - \gamma$. -/
theorem scaledLogGammaDeriv_natCast_eq_harmonicRootDiff {m : ℕ} (hm : 1 ≤ m) :
    scaledLogGammaDeriv (m : ℝ) = harmonicRootDiff m - Real.eulerMascheroniConstant := by
  rw [scaledLogGammaDeriv_natCast_eq_sum_eulerUpperSeq hm, div_sum_Icc_eulerUpperSeq_sub_log_eq hm]
  ring

/-! ### Asymptotics of $D_m$, $\sqrt[m]{m!}/m$, $G'(x)$, $x G''(x)$, and bounds via $R(x)$ -/

/-- The sequence $D_m = \sum_{j=1}^m \frac{1}{j} - \ln(\sqrt[m]{m!})$ converges to $\gamma + 1$ as
$m \to \infty$. -/
theorem tendsto_harmonicRootDiff :
    Filter.Tendsto harmonicRootDiff Filter.atTop (nhds (Real.eulerMascheroniConstant + 1)) := by
  have hdef : Tendsto (fun m : ℕ ↦ scaledDerivDeficit (m : ℝ)) atTop (𝓝 0) :=
    tendsto_scaledDerivDeficit.comp tendsto_natCast_atTop_atTop
  have hlim := tendsto_const_nhds (x := Real.eulerMascheroniConstant + 1).sub hdef
  rw [sub_zero] at hlim
  exact hlim.congr' (eventually_ge_atTop 1 |>.mono fun _ hm ↦ by
    linarith [scaledDerivDeficit_natCast_eq_harmonicRootDiff hm])

/-- Stirling-root ratio limit $\lim_{m \to \infty} \frac{m}{\sqrt[m]{m!}} = e$. -/
theorem tendsto_div_factorialRoot :
    Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) / factorialRoot m) Filter.atTop (nhds (Real.exp 1)) := by
  have hlog : Tendsto (fun m : ℕ ↦ harmonicRootDiff m - eulerUpperSeq m) atTop (𝓝 1) := by
    have h := tendsto_harmonicRootDiff.sub tendsto_eulerUpperSeq
    rwa [show Real.eulerMascheroniConstant + 1 - Real.eulerMascheroniConstant = 1 by ring] at h
  refine ((Real.continuous_exp.tendsto 1).comp hlog).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hrel := harmonicRootDiff_eq_eulerUpperSeq_add hm
  rw [← factorialRoot_def] at hrel; dsimp only [Function.comp_def]
  rw [show harmonicRootDiff m - eulerUpperSeq m = Real.log ((m : ℝ) / factorialRoot m) by linarith,
    Real.exp_log (div_pos (Nat.cast_pos.mpr hm) (factorialRoot_pos hm))]

/-- Inverse Stirling-root ratio limit $\lim_{m \to \infty} \frac{\sqrt[m]{m!}}{m} = \frac{1}{e}$. -/
theorem tendsto_factorialRoot_div :
    Filter.Tendsto (fun m : ℕ ↦ factorialRoot m / (m : ℝ))
      Filter.atTop (nhds (1 / Real.exp 1)) := by
  have hinv := tendsto_div_factorialRoot.inv₀ (Real.exp_ne_zero 1)
  rw [← one_div] at hinv
  exact hinv.congr fun m ↦ inv_div (m : ℝ) (factorialRoot m)

private theorem hasDerivAt_logGammaDiv_sub_log_add_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ logGammaDiv y - Real.log (y + 1))
      (deriv logGammaDiv x - 1 / (x + 1)) x := by
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (y + 1)) (1 / (x + 1)) x := by
    simpa only [one_div] using ((hasDerivAt_id' x).add_const 1).log (by linarith : x + 1 ≠ 0)
  exact (differentiableAt_logGammaDiv hx).hasDerivAt.sub hlog

/-- The function $x \mapsto f(x) - \ln(x + 1)$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_logGammaDiv_sub_log_add_one :
    StrictAntiOn (fun x : ℝ ↦ logGammaDiv x - Real.log (x + 1)) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_logGammaDiv_sub_log_add_one hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hx; rw [(hasDerivAt_logGammaDiv_sub_log_add_one hx).deriv]
  have hlt := scaledLogGammaDeriv_lt_div_add_one hx; rw [scaledLogGammaDeriv_def] at hlt
  have hdiv : (x * (deriv logGammaDiv x - 1 / (x + 1))) / x < 0 := by
    refine div_neg_of_neg_of_pos ?_ hx
    have hid : x * (1 / (x + 1)) = x / (x + 1) := by ring
    linarith
  rwa [mul_div_cancel_left₀ _ hx.ne'] at hdiv

/-- The function $x \mapsto \frac{G(x)}{x + 1}$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_gammaRoot_div_add_one :
    StrictAntiOn (fun x : ℝ ↦ gammaRoot x / (x + 1)) (Set.Ioi 0) := by
  intro a ha b hb hab
  have hrew {y : ℝ} (hy : 0 < y) :
      gammaRoot y / (y + 1) = Real.exp (logGammaDiv y - Real.log (y + 1)) := by
    rw [Real.exp_sub, ← gammaRoot_eq_exp_logGammaDiv hy, Real.exp_log (by linarith : 0 < y + 1)]
  change gammaRoot b / (b + 1) < gammaRoot a / (a + 1)
  rw [hrew hb, hrew ha]
  exact Real.exp_lt_exp.mpr (strictAntiOn_logGammaDiv_sub_log_add_one ha hb hab)

/-- Asymptotic limit $\lim_{m \to \infty} \ln\left(\frac{\sqrt[m]{m!}}{m + 1}\right) = -1$. -/
theorem tendsto_log_factorialRoot_div_add_one :
    Filter.Tendsto (fun m : ℕ ↦ Real.log (factorialRoot m / ((m : ℝ) + 1)))
      Filter.atTop (nhds (-1)) := by
  have hrat : Tendsto (fun m : ℕ ↦ (m : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun m : ℕ ↦ 1 - 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    rw [sub_zero] at h1
    exact h1.congr fun m ↦ by field_simp [show (m : ℝ) + 1 ≠ 0 by positivity]; ring
  have hprod : Tendsto (fun m : ℕ ↦ factorialRoot m / ((m : ℝ) + 1)) atTop
      (𝓝 (1 / Real.exp 1)) := by
    have hm := tendsto_factorialRoot_div.mul hrat; rw [mul_one] at hm
    exact hm.congr' (eventually_ge_atTop 1 |>.mono fun m hm1 ↦ by
      field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0), show (m : ℝ) + 1 ≠ 0 by positivity])
  have hlog := (Real.continuousAt_log (by positivity : (1 / Real.exp 1 : ℝ) ≠ 0)).tendsto.comp hprod
  rwa [one_div, Real.log_inv, Real.log_exp] at hlog

private theorem logGammaDiv_natCast_sub_log_add_one {m : ℕ} (hm : 1 ≤ m) :
    logGammaDiv (m : ℝ) - Real.log ((m : ℝ) + 1) =
      Real.log (factorialRoot m / ((m : ℝ) + 1)) := by
  rw [Real.log_div (factorialRoot_pos hm).ne' (by positivity), ← gammaRoot_natCast hm,
    gammaRoot_eq_exp_logGammaDiv (Nat.cast_pos.mpr hm), Real.log_exp]

/-- The sequence $D_m = \sum_{j=1}^m \frac{1}{j} - \ln(\sqrt[m]{m!})$ is strictly increasing for
$m \ge 1$. -/
theorem strictMonoOn_harmonicRootDiff : StrictMonoOn harmonicRootDiff (Set.Ici 1) := by
  have hstep {m : ℕ} (hm : 1 ≤ m) : harmonicRootDiff m < harmonicRootDiff (m + 1) := by
    have hanti_seq : AntitoneOn
        (fun k : ℕ ↦ Real.log (factorialRoot k / ((k : ℝ) + 1))) (Set.Ici 1) := by
      intro j hj k hk hjk
      change Real.log (factorialRoot k / ((k : ℝ) + 1)) ≤
        Real.log (factorialRoot j / ((j : ℝ) + 1))
      rw [← logGammaDiv_natCast_sub_log_add_one hj, ← logGammaDiv_natCast_sub_log_add_one hk]
      exact strictAntiOn_logGammaDiv_sub_log_add_one.antitoneOn
        (Nat.cast_pos.mpr hj) (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hjk)
    have hge_neg_one : -1 ≤ Real.log (factorialRoot (m + 1) / (((m + 1 : ℕ) : ℝ) + 1)) :=
      le_of_tendsto tendsto_log_factorialRoot_div_add_one (eventually_ge_atTop (m + 1) |>.mono
        fun k hk ↦ hanti_seq (by change 1 ≤ m + 1; omega) (by change 1 ≤ k; omega) hk)
    have hgt : Real.log (factorialRoot (m + 1) / (((m + 1 : ℕ) : ℝ) + 1)) <
        Real.log (factorialRoot m / ((m : ℝ) + 1)) := by
      rw [← logGammaDiv_natCast_sub_log_add_one (by omega : 1 ≤ m + 1),
        ← logGammaDiv_natCast_sub_log_add_one hm]
      exact strictAntiOn_logGammaDiv_sub_log_add_one (Nat.cast_pos.mpr hm)
        (Nat.cast_pos.mpr (by omega : 1 ≤ m + 1)) (Nat.cast_lt.mpr (Nat.lt_succ_self m))
    have hsucc := harmonicRootDiff_succ hm; rw [← factorialRoot_def] at hsucc; rw [hsucc]
    linarith [mul_pos (by positivity : 0 < 1 / ((m : ℝ) + 1))
      (by linarith : 0 < 1 + Real.log (factorialRoot m / ((m : ℝ) + 1)))]
  intro a ha b _ hab
  induction hab with
  | refl => exact hstep ha
  | step hle ih =>
    have hm : 1 ≤ _ := le_trans ha (Nat.le_of_succ_le hle)
    exact (ih hm).trans (hstep hm)

/-- Asymptotic limit $\lim_{x \to \infty} (f(x) - \ln(x + 1)) = -1$. -/
theorem tendsto_logGammaDiv_sub_log_add_one :
    Filter.Tendsto (fun x : ℝ ↦ logGammaDiv x - Real.log (x + 1)) Filter.atTop (nhds (-1)) := by
  let D : ℝ → ℝ := fun x ↦ logGammaDiv x - Real.log (x + 1)
  have hD_nat : Tendsto (fun m : ℕ ↦ D (m : ℝ)) atTop (𝓝 (-1)) :=
    tendsto_log_factorialRoot_div_add_one.congr'
      (eventually_ge_atTop 1 |>.mono fun _ hm ↦ (logGammaDiv_natCast_sub_log_add_one hm).symm)
  have hfloor : Tendsto (Nat.floor : ℝ → ℕ) atTop atTop :=
    tendsto_atTop_atTop.mpr fun N ↦ ⟨(N : ℝ), fun _ hx ↦ Nat.le_floor hx⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((hD_nat.comp (tendsto_add_atTop_nat 1)).comp hfloor) (hD_nat.comp hfloor)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
    (eventually_ge_atTop (1 : ℝ) |>.mono fun x hx ↦ ?_)
  · have hm1 : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
    exact strictAntiOn_logGammaDiv_sub_log_add_one.antitoneOn (by linarith : (0 : ℝ) < x)
      (Nat.cast_pos.mpr (by omega : 1 ≤ Nat.floor x + 1))
      (by exact_mod_cast (Nat.lt_floor_add_one x).le)
  · have hm1 : 1 ≤ Nat.floor x := Nat.le_floor (by exact_mod_cast hx)
    exact strictAntiOn_logGammaDiv_sub_log_add_one.antitoneOn (Nat.cast_pos.mpr hm1)
      (by linarith : (0 : ℝ) < x) (Nat.floor_le (by linarith))

/-- For every $x > 0$, $(x + 1) f'(x) > 0$. -/
theorem add_one_mul_deriv_logGammaDiv_pos {x : ℝ} (hx : 0 < x) :
    0 < (x + 1) * deriv logGammaDiv x :=
  mul_pos (by linarith) (deriv_logGammaDiv_pos hx)

/-- Asymptotic limit $\lim_{x \to \infty} (x + 1) f'(x) = 1$. -/
theorem tendsto_add_one_mul_deriv_logGammaDiv :
    Filter.Tendsto (fun x : ℝ ↦ (x + 1) * deriv logGammaDiv x) Filter.atTop (nhds 1) := by
  have hmul := tendsto_add_one_div_self_atTop.mul tendsto_scaledLogGammaDeriv
  rw [mul_one] at hmul
  exact hmul.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ by
    rw [scaledLogGammaDeriv_def]; field_simp [hx.ne'])

private theorem tendsto_exp_logGammaDiv_sub_log_add_one :
    Tendsto (fun x : ℝ ↦ Real.exp (logGammaDiv x - Real.log (x + 1))) atTop
      (𝓝 (1 / Real.exp 1)) := by
  have h := (Real.continuous_exp.tendsto (-1)).comp tendsto_logGammaDiv_sub_log_add_one
  rwa [Real.exp_neg, ← one_div] at h

/-- Asymptotic limit $\lim_{x \to \infty} G'(x) = \frac{1}{e}$. -/
theorem tendsto_deriv_gammaRoot :
    Filter.Tendsto (deriv gammaRoot) Filter.atTop (nhds (1 / Real.exp 1)) := by
  have hmul := tendsto_add_one_mul_deriv_logGammaDiv.mul tendsto_exp_logGammaDiv_sub_log_add_one
  rw [one_mul] at hmul
  refine hmul.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
  have hx1 : 0 < x + 1 := by linarith
  change ((x + 1) * deriv logGammaDiv x) * Real.exp (logGammaDiv x - Real.log (x + 1)) =
    deriv gammaRoot x
  rw [deriv_gammaRoot hx, Real.exp_sub, ← gammaRoot_eq_exp_logGammaDiv hx, Real.exp_log hx1]
  field_simp [hx1.ne']

/-- Asymptotic limit $\lim_{x \to \infty} \frac{G(x)}{x} = \frac{1}{e}$. -/
theorem tendsto_gammaRoot_div :
    Filter.Tendsto (fun x : ℝ ↦ gammaRoot x / x) Filter.atTop (nhds (1 / Real.exp 1)) := by
  have hmul := tendsto_exp_logGammaDiv_sub_log_add_one.mul tendsto_add_one_div_self_atTop
  rw [mul_one] at hmul
  refine hmul.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_)
  have hx1 : 0 < x + 1 := by linarith
  change Real.exp (logGammaDiv x - Real.log (x + 1)) * ((x + 1) / x) = gammaRoot x / x
  rw [Real.exp_sub, ← gammaRoot_eq_exp_logGammaDiv hx, Real.exp_log hx1]
  field_simp [hx.ne', hx1.ne']

/-- Asymptotic limit $\lim_{x \to \infty} x G''(x) = 0$. -/
theorem tendsto_mul_deriv2_gammaRoot :
    Filter.Tendsto (fun x : ℝ ↦ x * deriv (deriv gammaRoot) x) Filter.atTop (nhds 0) := by
  have hmul := tendsto_sq_mul_deriv2_add_sq_deriv_logGammaDiv.mul tendsto_gammaRoot_div
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [deriv2_gammaRoot hx]; field_simp [hx.ne']

/-- The lower-bound ratio factor $R(x) = \frac{1 + x}{x^2} (x - \ln(1 + x))$ for $G'(x)$. -/
def gammaRootRatioFactor (x : ℝ) : ℝ := ((1 + x) / x ^ 2) * (x - Real.log (1 + x))

/-- Definitional unfolding of `gammaRootRatioFactor`. -/
theorem gammaRootRatioFactor_def (x : ℝ) :
    gammaRootRatioFactor x = ((1 + x) / x ^ 2) * (x - Real.log (1 + x)) := (rfl)

/-- For every $x > 0$, $R(x) > 0$. -/
theorem gammaRootRatioFactor_pos {x : ℝ} (hx : 0 < x) : 0 < gammaRootRatioFactor x := by
  rw [gammaRootRatioFactor_def]; exact mul_pos (by positivity) (sub_pos.mpr (log_one_add_lt hx))

/-- For every $x > 0$, $R(x) < 1$. -/
theorem gammaRootRatioFactor_lt_one {x : ℝ} (hx : 0 < x) : gammaRootRatioFactor x < 1 := by
  rw [gammaRootRatioFactor_def]
  have hlt : x - Real.log (1 + x) < x ^ 2 / (1 + x) := by
    have hid : x - x / (1 + x) = x ^ 2 / (1 + x) := by field_simp [show 1 + x ≠ 0 by linarith]; ring
    linarith [div_one_add_lt_log_one_add hx]
  have hmul := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (1 + x) / x ^ 2)
  have h1 : ((1 + x) / x ^ 2) * (x ^ 2 / (1 + x)) = 1 := by
    field_simp [hx.ne', show 1 + x ≠ 0 by linarith]
  linarith

private theorem two_mul_lt_add_two_mul_log_one_add {x : ℝ} (hx : 0 < x) :
    2 * x < (x + 2) * Real.log (1 + x) := by
  let u : ℝ → ℝ := fun y ↦ (y + 2) * Real.log (1 + y) - 2 * y
  have hderiv {y : ℝ} (hy : -1 < y) : HasDerivAt u (Real.log (1 + y) - y / (1 + y)) y := by
    have hy1 : 1 + y ≠ 0 := by linarith
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 / (1 + y)) y := by
      simpa only [one_div] using ((hasDerivAt_id' y).const_add 1).log hy1
    have h3 : HasDerivAt (fun z : ℝ ↦ 2 * z) 2 y := by simpa using (hasDerivAt_id' y).const_mul 2
    exact ((((hasDerivAt_id' y).add_const 2).mul h2).sub h3).congr_deriv (by field_simp [hy1]; ring)
  have hmono : StrictMonoOn u (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun y hy ↦ (hderiv (by linarith [mem_Ici.mp hy])).continuousAt.continuousWithinAt)
      fun y hy ↦ by
        rw [interior_Ici, mem_Ioi] at hy; rw [(hderiv (by linarith)).deriv]
        exact sub_pos.mpr (div_one_add_lt_log_one_add hy)
  have hu0 : u 0 < u x := hmono Set.self_mem_Ici hx.le hx
  dsimp only [u] at hu0; rw [add_zero, Real.log_one, mul_zero, mul_zero, sub_zero] at hu0
  linarith

private theorem hasDerivAt_gammaRootRatioFactor {x : ℝ} (hx : 0 < x) :
    HasDerivAt gammaRootRatioFactor (((x + 2) * Real.log (1 + x) - 2 * x) / x ^ 3) x := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := by simpa using (hasDerivAt_id' x).const_add 1
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
    simpa only [one_div] using h1.log hx1
  have hden := ((hasDerivAt_id' x).pow 2).congr_deriv (show 2 * x ^ (2 - 1) * 1 = 2 * x by ring)
  refine (((h1.mul ((hasDerivAt_id' x).sub hlog)).div hden
      (pow_ne_zero 2 hx.ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun y ↦ by
      dsimp only [Pi.div_def, Pi.mul_def, Pi.sub_def, Pi.pow_def]
      rw [gammaRootRatioFactor_def]; ring
  · dsimp only [Pi.mul_def, Pi.sub_def, Pi.pow_def]; field_simp [hx.ne', hx1]; ring

/-- The ratio factor $R(x) = \frac{1 + x}{x^2}(x - \ln(1 + x))$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_gammaRootRatioFactor :
    StrictMonoOn gammaRootRatioFactor (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun _ hx ↦ (hasDerivAt_gammaRootRatioFactor hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hx; rw [(hasDerivAt_gammaRootRatioFactor hx).deriv]
  exact div_pos (by linarith [two_mul_lt_add_two_mul_log_one_add hx]) (by positivity)

/-- Asymptotic limit $\lim_{x \to \infty} R(x) = 1$. -/
theorem tendsto_gammaRootRatioFactor :
    Filter.Tendsto gammaRootRatioFactor Filter.atTop (nhds 1) := by
  have h2 : Tendsto (fun x : ℝ ↦ 1 - Real.log (1 + x) / x) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub tendsto_log_one_add_div_atTop
  have hmul := tendsto_one_add_div_self_atTop.mul h2; rw [mul_one] at hmul
  exact hmul.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ by
    rw [gammaRootRatioFactor_def]; field_simp [hx.ne'])

/-- Strict lower derivative bound $\frac{G(x)}{x + 1} R(x) < G'(x)$ for $x > 0$. -/
theorem gammaRoot_div_add_one_mul_ratio_lt_deriv_gammaRoot {x : ℝ} (hx : 0 < x) :
    gammaRoot x / (x + 1) * gammaRootRatioFactor x < deriv gammaRoot x := by
  have hlt := one_sub_log_div_lt_scaledLogGammaDeriv hx; rw [scaledLogGammaDeriv_def] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt (div_pos (gammaRoot_pos hx) hx)
  rw [deriv_gammaRoot hx, gammaRootRatioFactor_def]
  have hid1 : (x * deriv logGammaDiv x) * (gammaRoot x / x) = deriv logGammaDiv x * gammaRoot x :=
    by field_simp [hx.ne']
  have hid2 : (1 - Real.log (1 + x) / x) * (gammaRoot x / x) =
      gammaRoot x / (x + 1) * (((1 + x) / x ^ 2) * (x - Real.log (1 + x))) := by
    field_simp [hx.ne', show x + 1 ≠ 0 by linarith, show 1 + x ≠ 0 by linarith]; ring
  linarith

/-- Strict upper derivative bound $G'(x) < \frac{G(x)}{x + 1}$ for $x > 0$. -/
theorem deriv_gammaRoot_lt_gammaRoot_div_add_one {x : ℝ} (hx : 0 < x) :
    deriv gammaRoot x < gammaRoot x / (x + 1) := by
  have hlt := scaledLogGammaDeriv_lt_div_add_one hx; rw [scaledLogGammaDeriv_def] at hlt
  have hmul := mul_lt_mul_of_pos_right hlt (div_pos (gammaRoot_pos hx) hx)
  rw [deriv_gammaRoot hx]
  have hid1 : (x * deriv logGammaDiv x) * (gammaRoot x / x) = deriv logGammaDiv x * gammaRoot x :=
    by field_simp [hx.ne']
  have hid2 : (x / (x + 1)) * (gammaRoot x / x) = gammaRoot x / (x + 1) := by
    field_simp [hx.ne', show x + 1 ≠ 0 by linarith]
  linarith

/-- Lower derivative bound $\frac{G(x)}{x + 1} R(x) \le G'(x)$ for $x > 0$. -/
theorem gammaRoot_div_add_one_mul_ratio_le_deriv_gammaRoot {x : ℝ} (hx : 0 < x) :
    gammaRoot x / (x + 1) * gammaRootRatioFactor x ≤ deriv gammaRoot x :=
  (gammaRoot_div_add_one_mul_ratio_lt_deriv_gammaRoot hx).le

/-- Upper derivative bound $G'(x) \le \frac{G(x)}{x + 1}$ for $x > 0$. -/
theorem deriv_gammaRoot_le_gammaRoot_div_add_one {x : ℝ} (hx : 0 < x) :
    deriv gammaRoot x ≤ gammaRoot x / (x + 1) :=
  (deriv_gammaRoot_lt_gammaRoot_div_add_one hx).le

private theorem hasDerivAt_logGammaDiv_sub_rpow_log {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun y : ℝ ↦ logGammaDiv y - (1 / y * Real.log (1 + y) + Real.log (1 + y)))
      (deriv logGammaDiv x - (1 - Real.log (1 + x) / x) / x) x := by
  have hx1 : 1 + x ≠ 0 := by linarith
  have hinv : HasDerivAt (fun y : ℝ ↦ 1 / y) (-1 / x ^ 2) x := by
    simpa only [one_div, neg_div] using hasDerivAt_inv hx.ne'
  have hlog : HasDerivAt (fun y : ℝ ↦ Real.log (1 + y)) (1 / (1 + x)) x := by
    simpa only [one_div] using ((hasDerivAt_id' x).const_add 1).log hx1
  exact ((differentiableAt_logGammaDiv hx).hasDerivAt.sub ((hinv.mul hlog).add hlog)).congr_deriv
    (by field_simp [hx.ne', hx1]; ring)

/-- The function $x \mapsto \frac{G(x)}{(x + 1) (1 + x)^{1/x}}$ is strictly increasing on
$(0, \infty)$. -/
theorem strictMonoOn_gammaRoot_div_add_one_mul_rpow :
    StrictMonoOn (fun x : ℝ ↦ gammaRoot x / ((x + 1) * (1 + x) ^ (1 / x))) (Set.Ioi 0) := by
  have hmono_log : StrictMonoOn
      (fun x : ℝ ↦ logGammaDiv x - (1 / x * Real.log (1 + x) + Real.log (1 + x)))
      (Set.Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun _ hx ↦ (hasDerivAt_logGammaDiv_sub_rpow_log hx).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ioi, mem_Ioi] at hx; rw [(hasDerivAt_logGammaDiv_sub_rpow_log hx).deriv]
        have hlt := one_sub_log_div_lt_scaledLogGammaDeriv hx; rw [scaledLogGammaDeriv_def] at hlt
        rw [show deriv logGammaDiv x - (1 - Real.log (1 + x) / x) / x =
          (x * deriv logGammaDiv x - (1 - Real.log (1 + x) / x)) / x by field_simp [hx.ne']]
        exact div_pos (by linarith) hx
  intro a ha b hb hab
  have hrew {y : ℝ} (hy : 0 < y) :
      gammaRoot y / ((y + 1) * (1 + y) ^ (1 / y)) =
        Real.exp (logGammaDiv y - (1 / y * Real.log (1 + y) + Real.log (1 + y))) := by
    have hy1 : 0 < 1 + y := by linarith
    rw [Real.exp_sub, Real.exp_add, ← gammaRoot_eq_exp_logGammaDiv hy, Real.exp_log hy1,
      Real.rpow_def_of_pos hy1 (1 / y), mul_comm (1 / y), mul_comm _ (1 + y), add_comm 1 y]
  change gammaRoot a / ((a + 1) * (1 + a) ^ (1 / a)) <
    gammaRoot b / ((b + 1) * (1 + b) ^ (1 / b))
  rw [hrew ha, hrew hb]
  exact Real.exp_lt_exp.mpr (hmono_log ha hb hab)

/-! ### Section 3: Rescaled derivative $A(x) = e G'(x)$, remainder $a(x)$, and $x^2 G''(x)$ -/

/-- The rescaled derivative $A(x) = e G'(x)$. -/
def rescaledGammaRootDeriv (x : ℝ) : ℝ := Real.exp 1 * deriv gammaRoot x

/-- Definitional unfolding of `rescaledGammaRootDeriv`. -/
theorem rescaledGammaRootDeriv_def (x : ℝ) :
    rescaledGammaRootDeriv x = Real.exp 1 * deriv gammaRoot x := (rfl)

/-- Asymptotic limit $\lim_{x \to \infty} A(x) = 1$. -/
theorem tendsto_rescaledGammaRootDeriv :
    Filter.Tendsto rescaledGammaRootDeriv Filter.atTop (nhds 1) := by
  have h := tendsto_deriv_gammaRoot.const_mul (Real.exp 1)
  rw [mul_one_div_cancel (Real.exp_ne_zero 1)] at h
  exact h.congr fun x ↦ (rescaledGammaRootDeriv_def x).symm

/-- The first-order asymptotic remainder $a(x) = (A(x) - 1) x$. -/
def rescaledDerivRemainder (x : ℝ) : ℝ := (rescaledGammaRootDeriv x - 1) * x

/-- Definitional unfolding of `rescaledDerivRemainder`. -/
theorem rescaledDerivRemainder_def (x : ℝ) :
    rescaledDerivRemainder x = (rescaledGammaRootDeriv x - 1) * x := (rfl)

/-- Decomposition $A(x) = 1 + \frac{a(x)}{x}$ for $x > 0$. -/
theorem rescaledGammaRootDeriv_eq_one_add_div {x : ℝ} (hx : 0 < x) :
    rescaledGammaRootDeriv x = 1 + rescaledDerivRemainder x / x := by
  rw [rescaledDerivRemainder_def, mul_div_cancel_right₀ _ hx.ne']; ring

/-- First derivative $a'(x) = e (x G''(x) + G'(x)) - 1$ on $(0, \infty)$. -/
theorem deriv_rescaledDerivRemainder {x : ℝ} (hx : 0 < x) :
    deriv rescaledDerivRemainder x =
      Real.exp 1 * (x * deriv (deriv gammaRoot) x + deriv gammaRoot x) - 1 := by
  have hdA : HasDerivAt rescaledGammaRootDeriv (Real.exp 1 * deriv (deriv gammaRoot) x) x :=
    ((differentiableAt_deriv_gammaRoot hx).hasDerivAt.const_mul (Real.exp 1)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (rescaledGammaRootDeriv_def y).symm)
  exact (((hdA.sub_const 1).mul (hasDerivAt_id' x)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (rescaledDerivRemainder_def y).symm)
    |>.congr_deriv (by rw [rescaledGammaRootDeriv_def]; ring)).deriv

/-- Asymptotic limit $\lim_{x \to \infty} a'(x) = 0$. -/
theorem tendsto_deriv_rescaledDerivRemainder :
    Filter.Tendsto (deriv rescaledDerivRemainder) Filter.atTop (nhds 0) := by
  have hsum := ((tendsto_mul_deriv2_gammaRoot.add tendsto_deriv_gammaRoot).const_mul
    (Real.exp 1)).sub_const 1
  rw [zero_add, mul_one_div_cancel (Real.exp_ne_zero 1), sub_self] at hsum
  exact hsum.congr' (eventually_gt_atTop 0 |>.mono fun _ hx ↦
    (deriv_rescaledDerivRemainder hx).symm)

/-- Algebraic relation $x g(x) - x = x^2 \psi'(x) - x - 1$ for $x > 0$. -/
theorem mul_trigammaTail_sub_eq {x : ℝ} (hx : 0 < x) :
    x * trigammaTail x - x = x ^ 2 * deriv Real.digamma x - x - 1 := by
  rw [trigammaTail_eq_mul_deriv_digamma_sub hx]; field_simp [hx.ne']; ring

/-- Strict lower estimate $-\frac{1}{2} + \frac{x^2}{6 (x + 1/14)^3} < x g(x) - x$ for $x > 0$. -/
theorem neg_half_add_lt_mul_trigammaTail_sub {x : ℝ} (hx : 0 < x) :
    -1 / 2 + x ^ 2 / (6 * (x + 1 / 14) ^ 3) < x * trigammaTail x - x := by
  rw [mul_trigammaTail_sub_eq hx]; linarith [half_add_lt_sq_mul_deriv_digamma_sub hx]

/-- Strict upper estimate $x g(x) - x < -\frac{1}{2} + \frac{1}{6 x}$ for $x > 0$. -/
theorem mul_trigammaTail_sub_lt_neg_half_add {x : ℝ} (hx : 0 < x) :
    x * trigammaTail x - x < -1 / 2 + 1 / (6 * x) := by
  rw [mul_trigammaTail_sub_eq hx]; linarith [sq_mul_deriv_digamma_sub_lt_half_add hx]

/-- Asymptotic limit $\lim_{x \to \infty} (x g(x) - x) = -\frac{1}{2}$. -/
theorem tendsto_mul_trigammaTail_sub :
    Filter.Tendsto (fun x : ℝ ↦ x * trigammaTail x - x) Filter.atTop (nhds (-1 / 2)) := by
  have h := tendsto_sq_mul_deriv_digamma_sub.sub_const 1
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num] at h
  exact h.congr' (eventually_gt_atTop 0 |>.mono fun _ hx ↦ (mul_trigammaTail_sub_eq hx).symm)

/-- Second-derivative identity $x^2 G''(x) = (g(x) + d(x)^2 - 1) G(x)$ for $x > 0$. -/
theorem sq_mul_deriv2_gammaRoot_eq {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv gammaRoot) x =
      (trigammaTail x + scaledDerivDeficit x ^ 2 - 1) * gammaRoot x := by
  rw [deriv2_gammaRoot hx, ← mul_assoc, sq_mul_deriv2_add_sq_deriv_logGammaDiv_eq_trigammaTail hx,
    scaledDerivDeficit_def, scaledLogGammaDeriv_def]

/-- Factored second-derivative identity
$x^2 G''(x) = (x g(x) - x + x d(x)^2) \frac{G(x)}{x}$ for $x > 0$. -/
theorem sq_mul_deriv2_gammaRoot_eq_div {x : ℝ} (hx : 0 < x) :
    x ^ 2 * deriv (deriv gammaRoot) x =
      (x * trigammaTail x - x + x * scaledDerivDeficit x ^ 2) * (gammaRoot x / x) := by
  rw [sq_mul_deriv2_gammaRoot_eq hx]; field_simp [hx.ne']; ring

/-- Deficit-form sign criterion: for $x > 0$, $G''(x) < 0$ if and only if $g(x) + d(x)^2 < 1$. -/
theorem deriv2_gammaRoot_neg_iff_deficit {x : ℝ} (hx : 0 < x) :
    deriv (deriv gammaRoot) x < 0 ↔ trigammaTail x + scaledDerivDeficit x ^ 2 < 1 := by
  rw [deriv2_gammaRoot_neg_iff_trigammaTail hx, scaledDerivDeficit_def, scaledLogGammaDeriv_def]

/-- Scaled sign criterion: for $x > 0$, $G''(x) < 0$ if and only if
$x g(x) - x + x d(x)^2 < 0$. -/
theorem deriv2_gammaRoot_neg_iff_mul_trigammaTail {x : ℝ} (hx : 0 < x) :
    deriv (deriv gammaRoot) x < 0 ↔
      x * trigammaTail x - x + x * scaledDerivDeficit x ^ 2 < 0 := by
  rw [deriv2_gammaRoot_neg_iff_deficit hx]
  exact ⟨fun h ↦ by nlinarith, fun h ↦ by by_contra! hge; nlinarith⟩

/-- Asymptotic limit $\lim_{x \to \infty} x d(x)^2 = 0$. -/
theorem tendsto_mul_scaledDerivDeficit_sq :
    Filter.Tendsto (fun x : ℝ ↦ x * scaledDerivDeficit x ^ 2) Filter.atTop (nhds 0) := by
  have hlog2 : Tendsto (fun y : ℝ ↦ Real.log y ^ 2 / y) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hcomp : Tendsto (fun x : ℝ ↦ Real.log (1 + x) ^ 2 / (1 + x)) atTop (𝓝 0) :=
    hlog2.comp (tendsto_atTop_add_const_left atTop 1 tendsto_id)
  have hub_lim : Tendsto (fun x : ℝ ↦ Real.log (1 + x) ^ 2 / x) atTop (𝓝 0) := by
    have hm := hcomp.mul tendsto_one_add_div_self_atTop; rw [zero_mul] at hm
    exact hm.congr' (eventually_gt_atTop 0 |>.mono fun x hx ↦ by
      field_simp [hx.ne', show 1 + x ≠ 0 by linarith])
  refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun _ _ ↦ by positivity)
    (eventually_gt_atTop 0 |>.mono fun x hx ↦ ?_) hub_lim
  calc
    x * scaledDerivDeficit x ^ 2
      ≤ x * (Real.log (1 + x) / x) ^ 2 :=
        mul_le_mul_of_nonneg_left (scaledDerivDeficit_sq_lt_log_div_sq hx).le hx.le
    _ = Real.log (1 + x) ^ 2 / x := by field_simp [hx.ne']

/-- Asymptotic limit $\lim_{x \to \infty} x^2 G''(x) = -\frac{1}{2 e}$. -/
theorem tendsto_sq_mul_deriv2_gammaRoot :
    Filter.Tendsto (fun x : ℝ ↦ x ^ 2 * deriv (deriv gammaRoot) x)
      Filter.atTop (nhds (-1 / (2 * Real.exp 1))) := by
  have h1 := (tendsto_mul_trigammaTail_sub.add tendsto_mul_scaledDerivDeficit_sq).mul
    tendsto_gammaRoot_div
  rw [add_zero, show (-1 / 2 : ℝ) * (1 / Real.exp 1) = -1 / (2 * Real.exp 1) by ring] at h1
  exact h1.congr' (eventually_gt_atTop 0 |>.mono fun _ hx ↦
    (sq_mul_deriv2_gammaRoot_eq_div hx).symm)

/-- Asymptotic limit $\lim_{x \to \infty} a(x) = \frac{1}{2}$. -/
theorem tendsto_rescaledDerivRemainder :
    Filter.Tendsto rescaledDerivRemainder Filter.atTop (nhds (1 / 2)) := by
  have hlhop : Tendsto (fun x : ℝ ↦ (rescaledGammaRootDeriv x - 1) / x⁻¹) atTop
      (𝓝 (1 / 2)) := by
    refine HasDerivAt.lhopital_zero_atTop_on_Ioi (a := (0 : ℝ))
      (f' := fun x ↦ Real.exp 1 * deriv (deriv gammaRoot) x) (g' := fun x ↦ -(x ^ 2)⁻¹)
      (fun x hx ↦ ?_) (fun _ hx ↦ hasDerivAt_inv (mem_Ioi.mp hx).ne')
      (fun _ hx ↦ neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero 2 (mem_Ioi.mp hx).ne')))
      (by simpa using tendsto_rescaledGammaRootDeriv.sub_const 1) tendsto_inv_atTop_zero ?_
    · exact (((differentiableAt_deriv_gammaRoot hx).hasDerivAt.const_mul (Real.exp 1)).sub_const
        1).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
          change Real.exp 1 * deriv gammaRoot y - 1 = rescaledGammaRootDeriv y - 1
          rw [rescaledGammaRootDeriv_def])
    · have hmul := tendsto_sq_mul_deriv2_gammaRoot.const_mul (-Real.exp 1)
      rw [show -Real.exp 1 * (-1 / (2 * Real.exp 1)) = 1 / 2 by
        have he := Real.exp_ne_zero 1; field_simp [he]] at hmul
      exact hmul.congr' (eventually_gt_atTop 0 |>.mono fun _ hx ↦ by field_simp [hx.ne'])
  exact hlhop.congr' (eventually_gt_atTop 0 |>.mono fun _ _ ↦ by
    rw [rescaledDerivRemainder_def, div_inv_eq_mul])

end Papers.arxiv_2106_01983
