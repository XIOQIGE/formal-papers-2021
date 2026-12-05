module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanja Krunić, Marko Nedeljkov, "Shadow wave
   solutions for a scalar two-flux conservation law with Rankine-Hugoniot deficit",
   arXiv:2105.14297 (v1), https://arxiv.org/abs/2105.14297. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14297.Overcompressive

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp Boundary Analysis and Counterexamples for Scalar Two-Flux Shadow Waves

This module establishes, under standard Lean axioms, four concrete boundary analyses and
counterexamples on smooth scalar fluxes clarifying the exact hypotheses needed for stationary
shadow wave existence, power-growth asymptotics, prefactor tables, and centered rarefaction waves
in the two-flux conservation law
$$\partial_t u + \partial_x \bigl(H(x) f_r(u) + (1 - H(x)) f_l(u)\bigr) = 0.$$

1. **Pointwise versus uniform convex-concave flux separation**: Smooth fluxes `errata1LeftFlux`
   ($f_l(u) = e^{-u} + \sqrt{u^2 + 1}$) and `errata1RightFlux`
   ($f_r(u) = -e^{-u} - \sqrt{(u - 10)^2 + 1} + 5$) satisfy convex-type and concave-type geometry,
   pointwise dominance $f_r(u) < f_l(u)$ on $\mathbb{R}$, linear power asymptotics
   ($\nu_1 = \nu_2 = 1$, $\chi = -1$), and strict overcompressibility at $(u_0, u_1) = (1, 11)$,
   while $\kappa = f_l(1) - f_r(11) < 0$, classical Rankine--Hugoniot pairs exist, no stationary
   `ShadowWaveNet` solution exists, and no four-state net `shadowProfile 0 ε 1 11 (u₀ε ε) (u₁ε ε)`
   with arbitrary intermediate states solves the conservation law on `upperHalfPlane`.
2. **Power-growth exponent sign for concave-type fluxes**: Every concave-type flux $f_r$ is bounded
   above by $f_r(\theta_r)$ and admits no positive-exponent power growth ($\nu > 0$); in particular
   `example2RightFlux` ($f_r(u) = 1 / \sqrt{u^2 + 1}$) satisfies `HasPowerGrowthAtTop` with
   $\nu = -1$ and fails it for every $\nu \ge 0$.
3. **Asymptotic prefactor formulas and unit-exponent boundary**: We check the equal-exponent
   prefactor denominator $1 + (c_2 / c_1)^{1 / \nu_1}$ against $(1 + c_2 / c_1)^{1 / \nu_1}$ at
   $\nu_1 = 3 / 2$, and show that evaluating the asymmetric singular-shock prefactor formulas at
   the boundary $\nu_1 = \nu_2 = 1$ gives asymptotic mass $\kappa (1 + c_1 / c_2) \neq \kappa$ and
   exponents $\alpha = \beta = 1$ with no minor component.
4. **Inflection-point obstruction to pure centered rarefaction waves**: For `example1LeftFlux` and
   `example1RightFlux` ($f_r(u) = -(1 + 2 u^2) / (1 + u^2)$, $\theta_r = 0$, inflection point at
   $u = -1 / \sqrt{3}$) and right state $u_r = -2 < \theta_r$, no continuous self-similar profile
   $w(x / t)$ on the first quadrant with $\lim_{\xi \to 0^+} w(\xi) = 0$ and
   $\lim_{\xi \to +\infty} w(\xi) = -2$ solves the distributional conservation law.

## Main declarations

* `Papers.arxiv_2105_14297.errata1LeftFlux`, `Papers.arxiv_2105_14297.errata1RightFlux`,
  `Papers.arxiv_2105_14297.isPointwiseSeparatedFluxPair_errata1`,
  `Papers.arxiv_2105_14297.rhDeficit_errata1_neg`,
  `Papers.arxiv_2105_14297.exists_isRankineHugoniotPair_errata1`,
  `Papers.arxiv_2105_14297.not_exists_stationary_shadowWave_errata1`,
  `Papers.arxiv_2105_14297.not_exists_fourState_solution_errata1`,
  `Papers.arxiv_2105_14297.errata1_pointwiseSeparation_counterexample`.
* `Papers.arxiv_2105_14297.not_hasPowerGrowthAtTop_pos_of_isConcaveTypeFlux`,
  `Papers.arxiv_2105_14297.hasPowerGrowthAtTop_neg_one_example2RightFlux`,
  `Papers.arxiv_2105_14297.not_hasPowerGrowthAtTop_nonneg_example2RightFlux`.
* `Papers.arxiv_2105_14297.equalExponent_prefactor_system`,
  `Papers.arxiv_2105_14297.table1_equalExponent_denom_counterexample`,
  `Papers.arxiv_2105_14297.table1_unitExponent_boundary_counterexample`.
* `Papers.arxiv_2105_14297.convexFluxMin_example1LeftFlux`,
  `Papers.arxiv_2105_14297.concaveFluxMax_example1RightFlux`,
  `Papers.arxiv_2105_14297.not_exists_centered_forwardRarefaction_example1_neg_two`,
  `Papers.arxiv_2105_14297.errata4_subcase_ii_rarefaction_counterexample`.

## Source correspondence

Source file: `KrunicNedeljkovShadowWaves.tex` (`arXiv:2105.14297v1`):
* Section 1.1 (``), lines 313, 318--319 (Definition 1.1 ``, Assumption 1);
* Section 2.1 (``), lines 416--445, 511, 580, 587, 600--621, 625--654
  (Theorem 2.1 ``, Table 1 ``, Example 2.1 ``, Example 2.2
  ``);
* Section 2.2 (``), lines 711--759 (Subcase ii and Table 2 ``).

## Formalization Notes

1. **Pointwise Assumption 1 vs. positive deficit (`arXiv:2105.14297v1`, lines 318--319, 416--445,
   511)**: Pointwise dominance $f_l(u) > f_r(u)$ permits $f_l(\theta_l) < f_r(\theta_r)$ when
   $\theta_l \neq \theta_r$. At $(u_0, u_1) = (1, 11)$, `errata1LeftFlux` and `errata1RightFlux`
   satisfy Assumption 1 and Theorem 2.1's local hypotheses with $\kappa < 0$ and no four-state
   stationary shadow profile solution; `IsUniformlySeparatedFluxPair` restores $\kappa > 0$.
2. **Exponent range $\nu_1, \nu_2 \ge 0$ vs. Example 2.2 (`arXiv:2105.14297v1`, lines 424,
   645--654)**: Concave-type boundedness $f_r(u) \le f_r(\theta_r)$ precludes $\chi = 1, \nu_2 > 0$;
   Example 2.2's $f_r(u) = 1 / \sqrt{u^2 + 1}$ has $\nu_2 = -1 < 0$.
3. **Table 1 rows 4--6 (`arXiv:2105.14297v1`, lines 580, 587, 612--614)**: Row 6 prints denominator
   $(1 + c_2 / c_1)^{1 / \nu_1}$ instead of $1 + (c_2 / c_1)^{1 / \nu_1}$, and rows 4--5 include
   $\nu_1 = \nu_2 = 1$, where the asymmetric formula gives mass $\kappa (1 + c_1 / c_2) \neq \kappa$
   and $\alpha = \beta = 1$.
4. **Section 2.2 Subcase ii / Table 2 (`arXiv:2105.14297v1`, lines 313, 717--759)**: Because
   Example 2.1's concave-type flux $f_r(u) = -(1 + 2 u^2) / (1 + u^2)$ has an inflection point at
   $u = -1 / \sqrt{3}$, connecting $\theta_r = 0$ to $u_r = -2$ cannot be achieved by a pure
   centered rarefaction wave $\overrightarrow{R}(\theta_r, u_r)$ without monotonicity of $f_r'$ on
   $[u_r, \theta_r]$.
-/

public section
noncomputable section
namespace Papers.arxiv_2105_14297

open Filter MeasureTheory Set TopologicalSpace
open scoped Topology

/-! ### 1. Pointwise Flux Separation vs. Positive Rankine--Hugoniot Deficit -/

/-- Smooth convex-type left flux $f_l(u) = e^{-u} + \sqrt{u^2 + 1}$. -/
def errata1LeftFlux (u : ℝ) : ℝ := Real.exp (-u) + Real.sqrt (u ^ 2 + 1)

/-- Unfolding identity for `errata1LeftFlux`. -/
theorem errata1LeftFlux_def (u : ℝ) :
    errata1LeftFlux u = Real.exp (-u) + Real.sqrt (u ^ 2 + 1) := by rfl

/-- Smooth concave-type right flux $f_r(u) = -e^{-u} - \sqrt{(u - 10)^2 + 1} + 5$. -/
def errata1RightFlux (u : ℝ) : ℝ := -Real.exp (-u) - Real.sqrt ((u - 10) ^ 2 + 1) + 5

/-- Unfolding identity for `errata1RightFlux`. -/
theorem errata1RightFlux_def (u : ℝ) :
    errata1RightFlux u = -Real.exp (-u) - Real.sqrt ((u - 10) ^ 2 + 1) + 5 := by rfl

private lemma hasDerivAt_sqrt_quad (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sqrt (x ^ 2 + 1)) (u / Real.sqrt (u ^ 2 + 1)) u := by
  have hd : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).add_const (1 : ℝ)
  exact (hd.sqrt (by positivity)).congr_deriv
    (by field_simp [show Real.sqrt (u ^ 2 + 1) ≠ 0 by positivity])

private lemma hasDerivAt_errata1LeftFlux (u : ℝ) :
    HasDerivAt errata1LeftFlux (-Real.exp (-u) + u / Real.sqrt (u ^ 2 + 1)) u := by
  have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-u)) u :=
    ((hasDerivAt_neg u).exp).congr_deriv (by ring)
  have heq : errata1LeftFlux = fun x ↦ Real.exp (-x) + Real.sqrt (x ^ 2 + 1) :=
    funext errata1LeftFlux_def
  rw [heq]; exact hexp.add (hasDerivAt_sqrt_quad u)

private lemma hasDerivAt_errata1RightFlux (u : ℝ) :
    HasDerivAt errata1RightFlux
      (Real.exp (-u) - (u - 10) / Real.sqrt ((u - 10) ^ 2 + 1)) u := by
  have hexp : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-u)) u :=
    (((hasDerivAt_neg u).exp).neg).congr_deriv (by ring)
  have hq : HasDerivAt (fun x : ℝ ↦ (x - 10) ^ 2 + 1) (2 * (u - 10)) u := by
    simpa using (((hasDerivAt_id u).sub_const (10 : ℝ)).pow 2).add_const (1 : ℝ)
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt ((x - 10) ^ 2 + 1))
      ((u - 10) / Real.sqrt ((u - 10) ^ 2 + 1)) u :=
    (hq.sqrt (by positivity)).congr_deriv
      (by field_simp [show Real.sqrt ((u - 10) ^ 2 + 1) ≠ 0 by positivity])
  have heq : errata1RightFlux = fun x ↦ -Real.exp (-x) - Real.sqrt ((x - 10) ^ 2 + 1) + 5 :=
    funext errata1RightFlux_def
  rw [heq]; exact ((hexp.sub hsqrt).add_const 5).congr_deriv (by ring)

private lemma contDiff_errata1LeftFlux : ContDiff ℝ 1 errata1LeftFlux := by
  rw [show errata1LeftFlux = fun u ↦ Real.exp (-u) + Real.sqrt (u ^ 2 + 1) from
    funext errata1LeftFlux_def]
  exact (Real.contDiff_exp.comp contDiff_id.neg).add
    (((contDiff_id.pow 2).add contDiff_const).sqrt (fun _ ↦ by positivity))

private lemma contDiff_errata1RightFlux : ContDiff ℝ 1 errata1RightFlux := by
  rw [show errata1RightFlux = fun u ↦ -Real.exp (-u) - Real.sqrt ((u - 10) ^ 2 + 1) + 5 from
    funext errata1RightFlux_def]
  exact ((Real.contDiff_exp.comp contDiff_id.neg).neg.sub
    ((((contDiff_id.sub contDiff_const).pow 2).add contDiff_const).sqrt
      (fun _ ↦ by positivity))).add contDiff_const

private lemma strictMono_div_sqrt_quad :
    StrictMono (fun u : ℝ ↦ u / Real.sqrt (u ^ 2 + 1)) := by
  refine strictMono_of_deriv_pos fun u ↦ ?_
  have hs_ne : Real.sqrt (u ^ 2 + 1) ≠ 0 := by positivity
  have hd : HasDerivAt (fun x : ℝ ↦ x / Real.sqrt (x ^ 2 + 1))
      ((1 * Real.sqrt (u ^ 2 + 1) - u * (u / Real.sqrt (u ^ 2 + 1))) /
        Real.sqrt (u ^ 2 + 1) ^ 2) u := (hasDerivAt_id' u).div (hasDerivAt_sqrt_quad u) hs_ne
  rw [hd.deriv]
  have hnum : 1 * Real.sqrt (u ^ 2 + 1) - u * (u / Real.sqrt (u ^ 2 + 1)) =
      1 / Real.sqrt (u ^ 2 + 1) := by
    field_simp [hs_ne]; rw [Real.sq_sqrt (by positivity)]; ring
  rw [hnum]; positivity

private lemma exp_neg_one_lt_inv_sqrt_two : Real.exp (-1) < (Real.sqrt 2)⁻¹ := by
  have hlt : Real.sqrt 2 < Real.exp 1 :=
    ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).mpr (by norm_num)).trans_le
      (by linarith [Real.add_one_le_exp (1 : ℝ)])
  rw [Real.exp_neg]; exact inv_strictAnti₀ (by positivity) hlt

/-- Strict overcompressibility $f_l'(1) > 0 > f_r'(11)$ for `(errata1LeftFlux, errata1RightFlux)`
at $(u_0, u_1) = (1, 11)$. -/
theorem strict_overcompressive_errata1 :
    0 < deriv errata1LeftFlux 1 ∧ deriv errata1RightFlux 11 < 0 := by
  refine ⟨?_, ?_⟩
  · rw [(hasDerivAt_errata1LeftFlux 1).deriv]; norm_num; linarith [exp_neg_one_lt_inv_sqrt_two]
  · rw [(hasDerivAt_errata1RightFlux 11).deriv]; norm_num
    linarith [Real.exp_lt_exp.mpr (by norm_num : (-11 : ℝ) < -1), exp_neg_one_lt_inv_sqrt_two]

/-- Overcompressibility `IsOvercompressive errata1LeftFlux errata1RightFlux 1 11`. -/
theorem isOvercompressive_errata1 :
    IsOvercompressive errata1LeftFlux errata1RightFlux 1 11 :=
  isOvercompressive_iff.mpr ⟨strict_overcompressive_errata1.1.le,
    strict_overcompressive_errata1.2.le⟩

/-- `errata1LeftFlux` is a whole-line convex-type flux. -/
theorem isConvexTypeFlux_errata1LeftFlux : IsConvexTypeFlux errata1LeftFlux := by
  set g : ℝ → ℝ := fun u ↦ -Real.exp (-u) + u / Real.sqrt (u ^ 2 + 1)
  have hg_eq : deriv errata1LeftFlux = g := funext fun u ↦ (hasDerivAt_errata1LeftFlux u).deriv
  have hg_mono : StrictMono g :=
    StrictMono.add (fun _ _ hab ↦ neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hab)))
      strictMono_div_sqrt_quad
  have hg_cont : Continuous g := hg_eq ▸ contDiff_errata1LeftFlux.continuous_deriv le_rfl
  have hg0 : g 0 < 0 := by simp [g]
  have hg1 : 0 < g 1 := hg_eq ▸ strict_overcompressive_errata1.1
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc zero_le_one hg_cont.continuousOn ⟨hg0.le, hg1.le⟩
  exact isConvexTypeFlux_of_deriv_sign contDiff_errata1LeftFlux θ
    (fun u hu ↦ by rw [hg_eq, ← hθ]; exact hg_mono hu)
    (fun u hu ↦ by rw [hg_eq, ← hθ]; exact hg_mono hu)

/-- `errata1RightFlux` is a whole-line concave-type flux. -/
theorem isConcaveTypeFlux_errata1RightFlux : IsConcaveTypeFlux errata1RightFlux := by
  set g : ℝ → ℝ := fun u ↦ Real.exp (-u) - (u - 10) / Real.sqrt ((u - 10) ^ 2 + 1)
  have hg_eq : deriv errata1RightFlux = g := funext fun u ↦ (hasDerivAt_errata1RightFlux u).deriv
  have hg_anti : StrictAnti g := fun a b hab ↦ by
    dsimp [g]
    have h1 : Real.exp (-b) < Real.exp (-a) := Real.exp_lt_exp.mpr (neg_lt_neg hab)
    have h2 := strictMono_div_sqrt_quad (by linarith : a - 10 < b - 10)
    linarith
  have hg_cont : Continuous g := hg_eq ▸ contDiff_errata1RightFlux.continuous_deriv le_rfl
  have hg10 : 0 < g 10 := by dsimp [g]; rw [sub_self, zero_div, sub_zero]; positivity
  have hg11 : g 11 < 0 := hg_eq ▸ strict_overcompressive_errata1.2
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (by norm_num : (10 : ℝ) ≤ 11)
    hg_cont.continuousOn ⟨hg11.le, hg10.le⟩
  exact isConcaveTypeFlux_of_deriv_sign contDiff_errata1RightFlux θ
    (fun u hu ↦ by rw [hg_eq, ← hθ]; exact hg_anti hu)
    (fun u hu ↦ by rw [hg_eq, ← hθ]; exact hg_anti hu)

/-- `(errata1LeftFlux, errata1RightFlux)` satisfies `IsPointwiseSeparatedFluxPair` on $\mathbb{R}$.
-/
theorem isPointwiseSeparatedFluxPair_errata1 :
    IsPointwiseSeparatedFluxPair errata1LeftFlux errata1RightFlux := by
  refine isPointwiseSeparatedFluxPair_iff.mpr
    ⟨isConvexTypeFlux_errata1LeftFlux, isConcaveTypeFlux_errata1RightFlux, fun u ↦ ?_⟩
  rw [errata1LeftFlux_def, errata1RightFlux_def]
  have hs1 : |u| ≤ Real.sqrt (u ^ 2 + 1) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have hs2 : |10 - u| ≤ Real.sqrt ((u - 10) ^ 2 + 1) := by
    rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
  have htri : (10 : ℝ) ≤ |u| + |10 - u| := by
    have h := abs_add_le u (10 - u); ring_nf at h ⊢; norm_num at h; exact h
  linarith [Real.exp_pos (-u)]

private lemma tendsto_sqrt_quad_div_atTop :
    Tendsto (fun u : ℝ ↦ Real.sqrt (u ^ 2 + 1) / u) atTop (𝓝 1) := by
  have h_inv : Tendsto (fun u : ℝ ↦ 1 + (u ^ 2)⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)))
  have h_sqrt : Tendsto (fun u : ℝ ↦ Real.sqrt (1 + (u ^ 2)⁻¹)) atTop (𝓝 1) := by
    simpa only [Real.sqrt_one, Function.comp_def] using (Real.continuous_sqrt.tendsto 1).comp h_inv
  refine h_sqrt.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun u (hu : 0 < u) ↦ ?_)
  dsimp only; rw [show 1 + (u ^ 2)⁻¹ = (u ^ 2 + 1) / u ^ 2 by field_simp [hu.ne'],
    Real.sqrt_div (by positivity), Real.sqrt_sq hu.le]

/-- `errata1LeftFlux` has positive linear power growth ($\nu_1 = 1$) as $u \to +\infty$. -/
theorem hasPowerGrowthAtTop_errata1LeftFlux : HasPowerGrowthAtTop errata1LeftFlux 1 := by
  refine hasPowerGrowthAtTop_iff.mpr ⟨1, zero_lt_one, ?_⟩
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u) * u⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
  have hsum : Tendsto (fun u : ℝ ↦ Real.exp (-u) * u⁻¹ + Real.sqrt (u ^ 2 + 1) / u)
      atTop (𝓝 1) := by simpa using hexp.add tendsto_sqrt_quad_div_atTop
  refine hsum.congr' (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun u _ ↦ ?_)
  dsimp only; rw [errata1LeftFlux_def, Real.rpow_eq_pow, Real.rpow_one, add_div]; ring

/-- `errata1RightFlux` has signed linear power growth ($\chi = -1$, $\nu_2 = 1$) as
$u \to +\infty$. -/
theorem hasSignedPowerGrowthAtTop_errata1RightFlux :
    HasSignedPowerGrowthAtTop errata1RightFlux (-1) 1 := by
  rw [hasSignedPowerGrowthAtTop_neg_one_iff]
  refine hasPowerGrowthAtTop_iff.mpr ⟨1, zero_lt_one, ?_⟩
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u) * u⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
  have hq1 : Tendsto (fun u : ℝ ↦ Real.sqrt ((u - 10) ^ 2 + 1) / (u - 10)) atTop (𝓝 1) :=
    tendsto_sqrt_quad_div_atTop.comp (tendsto_atTop_add_const_right atTop (-10 : ℝ) tendsto_id)
  have hq2 : Tendsto (fun u : ℝ ↦ 1 - 10 * u⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.const_mul (10 : ℝ))
  have hq3 : Tendsto (fun u : ℝ ↦ 5 * u⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_zero.const_mul (5 : ℝ)
  have htot : Tendsto (fun u : ℝ ↦ Real.exp (-u) * u⁻¹ +
      (Real.sqrt ((u - 10) ^ 2 + 1) / (u - 10)) * (1 - 10 * u⁻¹) - 5 * u⁻¹) atTop (𝓝 1) := by
    simpa using (hexp.add (hq1.mul hq2)).sub hq3
  refine htot.congr' (Eventually.mono (eventually_gt_atTop (10 : ℝ)) fun u (hu : 10 < u) ↦ ?_)
  dsimp only [Pi.neg_apply]; rw [errata1RightFlux_def, Real.rpow_eq_pow, Real.rpow_one]
  field_simp [show u ≠ 0 by linarith, show u - 10 ≠ 0 by linarith]; ring

/-- Negative Rankine--Hugoniot deficit $\kappa = f_l(1) - f_r(11) < 0$ for `errata1LeftFlux` and
`errata1RightFlux`. -/
theorem rhDeficit_errata1_neg : rhDeficit errata1LeftFlux errata1RightFlux 1 11 < 0 := by
  rw [rhDeficit_def, errata1LeftFlux_def, errata1RightFlux_def]
  have he1 : Real.exp (-1 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have he11 : Real.exp (-11 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs2 : Real.sqrt 2 < 3 / 2 :=
    (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3 / 2)).mpr (by norm_num)
  norm_num; linarith

/-- Classical Rankine--Hugoniot pairs $(u^-, u^+)$ with $f_l(u^-) = f_r(u^+)$ exist for
`errata1LeftFlux` and `errata1RightFlux` despite strict pointwise dominance $f_r(u) < f_l(u)$. -/
theorem exists_isRankineHugoniotPair_errata1 :
    ∃ uMinus uPlus : ℝ, IsRankineHugoniotPair errata1LeftFlux errata1RightFlux uMinus uPlus := by
  have hlt : errata1LeftFlux 1 < errata1RightFlux 11 := by
    have h := rhDeficit_errata1_neg; rw [rhDeficit_def] at h; linarith
  have hgt := (isPointwiseSeparatedFluxPair_iff.mp isPointwiseSeparatedFluxPair_errata1).2.2 11
  obtain ⟨uMinus, _, hu⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 11)
    isConvexTypeFlux_errata1LeftFlux.continuous.continuousOn
    (show errata1RightFlux 11 ∈ Icc (errata1LeftFlux 1) (errata1LeftFlux 11) from ⟨hlt.le, hgt.le⟩)
  exact ⟨uMinus, 11, isRankineHugoniotPair_iff.mpr hu⟩

/-- No stationary `ShadowWaveNet` with outer states $(u_0, u_1) = (1, 11)$ solves the conservation
law for `errata1LeftFlux` and `errata1RightFlux` on `upperHalfPlane`. -/
theorem not_exists_stationary_shadowWave_errata1 :
    ¬ ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = 1 ∧ W.u₁ = 11 ∧
      IsDistributionalNetSolution upperHalfPlane errata1LeftFlux errata1RightFlux W.eval :=
  not_exists_stationary_shadowWave_of_rhDeficit_neg rhDeficit_errata1_neg

private def errata1QuadTestFunction : TestFunction upperHalfPlane ℝ ⊤ :=
  let ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let η : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hsub : Function.support (fun p : ℝ × ℝ ↦ p.1 ^ 2 * ψ p.1 * η p.2) ⊆
      Icc ((-2 : ℝ), (3 / 8 : ℝ)) ((2 : ℝ), (5 / 8 : ℝ)) := fun p hp ↦ by
    have hp1 : p.1 ∈ Function.support ψ := fun hz ↦ hp (by simp [hz])
    have hp2 : p.2 ∈ Function.support η := fun hz ↦ hp (by simp [hz])
    rw [ψ.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hp1
    rw [η.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at hp2; norm_num at hp2
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  { toFun := fun p : ℝ × ℝ ↦ p.1 ^ 2 * ψ p.1 * η p.2
    contDiff' := ((contDiff_fst.pow 2).mul
      ((ψ.contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst)).mul
        ((η.contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd)
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
    tsupport_subset' := fun p hp ↦ by
      have hmem := closure_minimal hsub isClosed_Icc hp
      change p ∈ upperHalfPlane; rw [mem_upperHalfPlane]; linarith [hmem.1.2] }

private lemma errata1QuadTestFunction_zero (t : ℝ) : errata1QuadTestFunction (0, t) = 0 := by
  change (0 : ℝ) ^ 2 * _ * _ = 0; ring

private lemma errata1QuadTestFunction_ray {ε x t : ℝ} (hε : 0 < ε) (hε1 : ε < 1)
    (hx : x = -ε * t ∨ x = ε * t) :
    errata1QuadTestFunction (x, t) =
      ε ^ 2 * (t ^ 2 * (⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩ :
        ContDiffBump ((1 : ℝ) / 2)) t) := by
  set ψ : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  set η : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  change x ^ 2 * ψ x * η t = ε ^ 2 * (t ^ 2 * η t)
  have hx_sq : x ^ 2 = ε ^ 2 * t ^ 2 := by rcases hx with rfl | rfl <;> ring
  by_cases ht : t ∈ Metric.closedBall ((1 : ℝ) / 2) (1 / 8 : ℝ)
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at ht; norm_num at ht
    have hx_ball : x ∈ Metric.closedBall (0 : ℝ) ψ.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
      rcases hx with rfl | rfl
      · rw [abs_mul, abs_neg, abs_of_pos hε, abs_of_nonneg (by linarith)]; nlinarith
      · rw [abs_mul, abs_of_pos hε, abs_of_nonneg (by linarith)]; nlinarith
    rw [ψ.one_of_mem_closedBall hx_ball, hx_sq]; ring
  · simp [image_eq_zero_of_notMem_tsupport (by rwa [η.tsupport_eq] : t ∉ tsupport η)]

private lemma errata1QuadMoment_pos :
    0 < ∫ t in Ioi (0 : ℝ),
      t ^ 2 * (⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩ : ContDiffBump ((1 : ℝ) / 2)) t := by
  set η : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ 2 * η t) (Ioi 0) :=
    (((continuous_pow 2).mul η.continuous).integrable_of_hasCompactSupport
      (η.hasCompactSupport.mul_left)).integrableOn
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun t _ ↦ mul_nonneg (sq_nonneg t) η.nonneg)) hint).mpr ?_
  rw [Measure.restrict_apply' measurableSet_Ioi]
  have hsub : Metric.ball ((1 : ℝ) / 2) (1 / 8 : ℝ) ⊆
      Function.support (fun t : ℝ ↦ t ^ 2 * η t) ∩ Ioi (0 : ℝ) := fun t ht ↦ by
    have hdist := Metric.mem_ball.mp ht; rw [Real.dist_eq, abs_lt] at hdist; norm_num at hdist
    have ht_pos : 0 < t := by linarith
    exact ⟨mul_ne_zero (pow_ne_zero 2 ht_pos.ne') (η.pos_of_mem_ball ht).ne', ht_pos⟩
  have hvol : 0 < volume (Metric.ball ((1 : ℝ) / 2) (1 / 8 : ℝ)) := by
    rw [Real.volume_ball]; positivity
  exact hvol.trans_le (measure_mono hsub)

private lemma neg_two_mul_sqrt_le_mul_log {ε : ℝ} (hε : 0 < ε) :
    -2 * Real.sqrt ε ≤ ε * Real.log ε := by
  set s := Real.sqrt ε
  have hs : 0 < s := Real.sqrt_pos.mpr hε
  have hs_sq : s ^ 2 = ε := Real.sq_sqrt hε.le
  have hlog : Real.log ε = 2 * Real.log s := by rw [← hs_sq, Real.log_pow]; norm_num
  have hexp_bound : -Real.log s ≤ s⁻¹ := by
    have h1 := Real.add_one_le_exp (-Real.log s)
    rw [Real.exp_neg, Real.exp_log hs] at h1; linarith
  have hmul := mul_le_mul_of_nonneg_left hexp_bound (by positivity : 0 ≤ 2 * s ^ 2)
  rw [show 2 * s ^ 2 * s⁻¹ = 2 * s by field_simp [hs.ne']] at hmul
  rw [hlog, ← hs_sq]; linarith

/-- Unconditional four-state nonexistence: no stationary four-state profile net
`shadowProfile 0 ε 1 11 (u₀ε ε) (u₁ε ε)` with arbitrary intermediate states
$u_{0,\varepsilon}, u_{1,\varepsilon}$ solves the conservation law for `errata1LeftFlux` and
`errata1RightFlux` on `upperHalfPlane`. -/
theorem not_exists_fourState_solution_errata1 :
    ¬ ∃ u₀ε u₁ε : ℝ → ℝ,
      IsDistributionalNetSolution upperHalfPlane errata1LeftFlux errata1RightFlux
        (fun ε ↦ shadowProfile 0 ε 1 11 (u₀ε ε) (u₁ε ε)) := by
  rintro ⟨u₀ε, u₁ε, hsol⟩
  set κ := rhDeficit errata1LeftFlux errata1RightFlux 1 11
  have hκ_neg : κ < 0 := rhDeficit_errata1_neg
  have hmass := tendsto_mass_of_isDistributionalNetSolution hsol
  set φ := errata1QuadTestFunction
  set η : ContDiffBump ((1 : ℝ) / 2) := ⟨1 / 16, 1 / 8, by norm_num, by norm_num⟩
  set J := ∫ t in Ioi (0 : ℝ), t ^ 2 * η t
  have hJ_pos : 0 < J := errata1QuadMoment_pos
  have hres := isDistributionalNetSolution_iff.mp hsol φ
  have hres_eq : (fun ε ↦ conservationResidual upperHalfPlane errata1LeftFlux errata1RightFlux
      (shadowProfile 0 ε 1 11 (u₀ε ε) (u₁ε ε)) φ) =ᶠ[𝓝[>] 0]
      fun ε ↦ (ε ^ 3 * (u₀ε ε + u₁ε ε - 12) +
        ε ^ 2 * (errata1LeftFlux (u₀ε ε) - errata1RightFlux (u₁ε ε) - κ)) * J := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)]
      with ε (hε : 0 < ε) hε_mem
    rw [conservationResidual_shadowProfile_eq_integral hε]
    have hcongr : EqOn (fun t : ℝ ↦
          (ε * (u₀ε ε - 1) + errata1LeftFlux (u₀ε ε) - errata1LeftFlux 1) * φ (-ε * t, t) +
          (errata1RightFlux (u₁ε ε) - errata1LeftFlux (u₀ε ε)) * φ (0, t) +
          (ε * (u₁ε ε - 11) + errata1RightFlux 11 - errata1RightFlux (u₁ε ε)) * φ (ε * t, t))
        (fun t : ℝ ↦ (ε ^ 3 * (u₀ε ε + u₁ε ε - 12) +
          ε ^ 2 * (errata1LeftFlux (u₀ε ε) - errata1RightFlux (u₁ε ε) - κ)) * (t ^ 2 * η t))
        (Ioi 0) := fun t _ ↦ by
      dsimp only [φ, η, κ]
      rw [errata1QuadTestFunction_ray hε hε_mem.2 (Or.inl rfl), errata1QuadTestFunction_zero t,
        errata1QuadTestFunction_ray hε hε_mem.2 (Or.inr rfl), rhDeficit_def]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul]
  have hcomb_zero : Tendsto (fun ε ↦ ε ^ 3 * (u₀ε ε + u₁ε ε - 12) +
      ε ^ 2 * (errata1LeftFlux (u₀ε ε) - errata1RightFlux (u₁ε ε) - κ)) (𝓝[>] 0) (𝓝 0) := by
    have h0 := (hres.congr' hres_eq).div_const J; rw [zero_div] at h0
    exact h0.congr fun _ ↦ mul_div_cancel_right₀ _ hJ_pos.ne'
  have hε_lim : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hε3_term : Tendsto (fun ε ↦ ε ^ 3 * (u₀ε ε + u₁ε ε - 12)) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun ε ↦ ε ^ 2 * (ε * (u₀ε ε + u₁ε ε)) - 12 * ε ^ 3) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hε_lim.pow 2).mul hmass).sub ((hε_lim.pow 3).const_mul 12)
    exact hp.congr fun _ ↦ by ring
  have hflux_diff_zero : Tendsto (fun ε ↦
      ε ^ 2 * (errata1LeftFlux (u₀ε ε) - errata1RightFlux (u₁ε ε))) (𝓝[>] 0) (𝓝 0) := by
    have hp : Tendsto (fun ε ↦ (ε ^ 3 * (u₀ε ε + u₁ε ε - 12) +
        ε ^ 2 * (errata1LeftFlux (u₀ε ε) - errata1RightFlux (u₁ε ε) - κ)) -
        ε ^ 3 * (u₀ε ε + u₁ε ε - 12) + (ε ^ 2) * κ) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcomb_zero.sub hε3_term).add ((hε_lim.pow 2).mul_const κ)
    exact hp.congr fun _ ↦ by ring
  have hexp_sum_lim : Tendsto (fun ε ↦
      ε ^ 2 * (errata1LeftFlux (u₀ε ε) - errata1RightFlux (u₁ε ε)) + 5 * ε ^ 2)
      (𝓝[>] 0) (𝓝 0) := by simpa using hflux_diff_zero.add ((hε_lim.pow 2).const_mul 5)
  have hev_lower : ∀ᶠ ε : ℝ in 𝓝[>] 0, -8 * Real.sqrt ε ≤ ε * (u₀ε ε + u₁ε ε) := by
    filter_upwards [self_mem_nhdsWithin, hexp_sum_lim.eventually (Iio_mem_nhds zero_lt_one)]
      with ε (hε : 0 < ε) hlt_one
    have hdiff_ge : Real.exp (-u₀ε ε) + Real.exp (-u₁ε ε) - 5 ≤
        errata1LeftFlux (u₀ε ε) - errata1RightFlux (u₁ε ε) := by
      rw [errata1LeftFlux_def, errata1RightFlux_def]
      linarith [Real.sqrt_nonneg (u₀ε ε ^ 2 + 1), Real.sqrt_nonneg ((u₁ε ε - 10) ^ 2 + 1)]
    have hexp_lt : ε ^ 2 * Real.exp (-u₀ε ε) + ε ^ 2 * Real.exp (-u₁ε ε) < 1 := by
      linarith [mul_le_mul_of_nonneg_left hdiff_ge (sq_nonneg ε)]
    have h_log_bound : ∀ w : ℝ, ε ^ 2 * Real.exp (-w) < 1 → 2 * Real.log ε < w := fun w hw ↦ by
      have hexp_gt : ε ^ 2 < Real.exp w := by
        have hm := mul_lt_mul_of_pos_right hw (Real.exp_pos w)
        rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, one_mul] at hm
      have hlog := Real.log_lt_log (by positivity) hexp_gt
      rw [Real.log_pow, Real.log_exp] at hlog; norm_num at hlog; exact hlog
    have h0_pos : 0 < ε ^ 2 * Real.exp (-u₀ε ε) := by positivity
    have h1_pos : 0 < ε ^ 2 * Real.exp (-u₁ε ε) := by positivity
    have hu0 := h_log_bound (u₀ε ε) (by linarith)
    have hu1 := h_log_bound (u₁ε ε) (by linarith)
    have hsum_gt : 4 * (ε * Real.log ε) < ε * (u₀ε ε + u₁ε ε) := by
      linarith [mul_lt_mul_of_pos_left (by linarith : 4 * Real.log ε < u₀ε ε + u₁ε ε) hε]
    linarith [neg_two_mul_sqrt_le_mul_log hε]
  have hsqrt_zero : Tendsto (fun ε : ℝ ↦ -8 * Real.sqrt ε) (𝓝[>] 0) (𝓝 0) := by
    have hc := (Real.continuous_sqrt.tendsto 0).const_mul (-8)
    rw [Real.sqrt_zero, mul_zero] at hc
    exact tendsto_nhdsWithin_of_tendsto_nhds hc
  linarith [le_of_tendsto_of_tendsto hsqrt_zero hmass hev_lower]

/-- Combined counterexample package for `(errata1LeftFlux, errata1RightFlux)` at
$(u_0, u_1) = (1, 11)$: pointwise separation, linear power growth, and strict overcompressibility
all hold, while $\kappa < 0$, classical Rankine--Hugoniot pairs exist, and no stationary shadow wave
or general four-state profile net solves the conservation law. -/
theorem errata1_pointwiseSeparation_counterexample :
    IsPointwiseSeparatedFluxPair errata1LeftFlux errata1RightFlux ∧
      HasPowerGrowthAtTop errata1LeftFlux 1 ∧
      HasSignedPowerGrowthAtTop errata1RightFlux (-1) 1 ∧
      IsOvercompressive errata1LeftFlux errata1RightFlux 1 11 ∧
      rhDeficit errata1LeftFlux errata1RightFlux 1 11 < 0 ∧
      (∃ uMinus uPlus : ℝ, IsRankineHugoniotPair errata1LeftFlux errata1RightFlux uMinus uPlus) ∧
      (¬ ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = 1 ∧ W.u₁ = 11 ∧
        IsDistributionalNetSolution upperHalfPlane errata1LeftFlux errata1RightFlux W.eval) ∧
      (¬ ∃ u₀ε u₁ε : ℝ → ℝ,
        IsDistributionalNetSolution upperHalfPlane errata1LeftFlux errata1RightFlux
          (fun ε ↦ shadowProfile 0 ε 1 11 (u₀ε ε) (u₁ε ε))) :=
  ⟨isPointwiseSeparatedFluxPair_errata1, hasPowerGrowthAtTop_errata1LeftFlux,
    hasSignedPowerGrowthAtTop_errata1RightFlux, isOvercompressive_errata1,
    rhDeficit_errata1_neg, exists_isRankineHugoniotPair_errata1,
    not_exists_stationary_shadowWave_errata1, not_exists_fourState_solution_errata1⟩

/-! ### 2. Concave-Type Power-Growth Exponent Sign Bounds -/

/-- No whole-line concave-type flux $f_r$ satisfies `HasPowerGrowthAtTop fᵣ ν` with positive
exponent $\nu > 0$. -/
theorem not_hasPowerGrowthAtTop_pos_of_isConcaveTypeFlux {fᵣ : ℝ → ℝ} {ν : ℝ}
    (hfᵣ : IsConcaveTypeFlux fᵣ) (hν : 0 < ν) : ¬ HasPowerGrowthAtTop fᵣ ν := by
  intro hpg
  obtain ⟨c, hc_pos, hlim⟩ := hasPowerGrowthAtTop_iff.mp hpg
  set M := fᵣ (concaveFluxMax fᵣ)
  have h_upper : Tendsto (fun u : ℝ ↦ M * (u ^ ν)⁻¹) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_atTop hν).inv_tendsto_atTop).const_mul M
  have hev : ∀ᶠ u : ℝ in atTop, fᵣ u / u ^ ν ≤ M * (u ^ ν)⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u (hu : 0 < u)
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right (hfᵣ.le_max u) (inv_nonneg.mpr (Real.rpow_pos_of_pos hu ν).le)
  linarith [le_of_tendsto_of_tendsto hlim h_upper hev]

/-- The decaying concave-type flux `example2RightFlux` ($f_r(u) = 1 / \sqrt{u^2 + 1}$) satisfies
`HasPowerGrowthAtTop example2RightFlux (-1)`. -/
theorem hasPowerGrowthAtTop_neg_one_example2RightFlux :
    HasPowerGrowthAtTop example2RightFlux (-1) :=
  hasSignedPowerGrowthAtTop_one_iff.mp example2_deltaShockWave.2.2.2.2.1

/-- `example2RightFlux` ($f_r(u) = 1 / \sqrt{u^2 + 1}$) fails `HasPowerGrowthAtTop` for every
nonnegative exponent $\nu \ge 0$. -/
theorem not_hasPowerGrowthAtTop_nonneg_example2RightFlux :
    ∀ ν : ℝ, 0 ≤ ν → ¬ HasPowerGrowthAtTop example2RightFlux ν := by
  intro ν hν hpg
  obtain ⟨c, hc_pos, hlim⟩ := hasPowerGrowthAtTop_iff.mp hpg
  have hzero : Tendsto (fun u : ℝ ↦ example2RightFlux u / u ^ ν) atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun u hu ↦ by
        rw [example2RightFlux_def]
        exact div_nonneg (by positivity) (Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) ν).le)
      (Eventually.mono (eventually_ge_atTop (1 : ℝ)) fun u hu ↦ ?_)
      tendsto_inv_atTop_zero
    rw [example2RightFlux_def]
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hu_le_sqrt : u ≤ Real.sqrt (u ^ 2 + 1) :=
      (Real.sqrt_sq hu_pos.le).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
    calc
      1 / Real.sqrt (u ^ 2 + 1) / u ^ ν ≤ 1 / Real.sqrt (u ^ 2 + 1) / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one (Real.one_le_rpow hu hν)
      _ = (Real.sqrt (u ^ 2 + 1))⁻¹ := by rw [div_one, one_div]
      _ ≤ u⁻¹ := inv_anti₀ hu_pos hu_le_sqrt
  linarith [tendsto_nhds_unique hlim hzero]

/-! ### 3. Equal-Exponent Prefactor Denominator & Unit-Exponent Boundary Analysis -/

/-- Exact algebraic solution of the equal-exponent prefactor system $\xi_0 + \xi_1 = \kappa$ and
$c_1 \xi_0^{\nu_1} - c_2 \xi_1^{\nu_1} = 0$ with denominator $1 + (c_2 / c_1)^{1 / \nu_1}$. -/
theorem equalExponent_prefactor_system {κ c₁ c₂ ν₁ : ℝ} (hκ : 0 < κ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hν₁ : 0 < ν₁) :
    let r : ℝ := (c₂ / c₁) ^ (1 / ν₁)
    let ξ₀ : ℝ := κ * r / (1 + r)
    let ξ₁ : ℝ := κ / (1 + r)
    ξ₀ + ξ₁ = κ ∧ c₁ * ξ₀ ^ ν₁ - c₂ * ξ₁ ^ ν₁ = 0 := by
  dsimp only
  set r : ℝ := (c₂ / c₁) ^ (1 / ν₁)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (div_pos hc₂ hc₁) (1 / ν₁)
  refine ⟨by field_simp [show 1 + r ≠ 0 by positivity]; ring, ?_⟩
  have hr_pow : r ^ ν₁ = c₂ / c₁ := by
    dsimp [r]; rw [← Real.rpow_mul (div_pos hc₂ hc₁).le, one_div_mul_cancel hν₁.ne', Real.rpow_one]
  rw [show κ * r / (1 + r) = r * (κ / (1 + r)) by ring,
    Real.mul_rpow hr_pos.le (by positivity : 0 < κ / (1 + r)).le, hr_pow]
  field_simp [hc₁.ne']; ring

/-- Concrete check at $(\nu_1, c_1, c_2, \kappa) = (3 / 2, 1, 1, 1)$ showing that the denominator
$(1 + c_2 / c_1)^{1 / \nu_1}$ violates $\xi_0 + \xi_1 = \kappa$, whereas
$1 + (c_2 / c_1)^{1 / \nu_1}$ solves both prefactor equations. -/
theorem table1_equalExponent_denom_counterexample :
    let ν₁ : ℝ := 3 / 2
    let c₁ : ℝ := 1
    let c₂ : ℝ := 1
    let κ : ℝ := 1
    let ξ₀_tab : ℝ := κ * (c₂ / c₁) ^ (1 / ν₁) / (1 + c₂ / c₁) ^ (1 / ν₁)
    let ξ₁_tab : ℝ := κ / (1 + c₂ / c₁) ^ (1 / ν₁)
    let ξ₀ : ℝ := κ * (c₂ / c₁) ^ (1 / ν₁) / (1 + (c₂ / c₁) ^ (1 / ν₁))
    let ξ₁ : ℝ := κ / (1 + (c₂ / c₁) ^ (1 / ν₁))
    ξ₀_tab + ξ₁_tab ≠ κ ∧ ξ₀ + ξ₁ = κ ∧ c₁ * ξ₀ ^ ν₁ - c₂ * ξ₁ ^ ν₁ = 0 := by
  dsimp only
  have hsol := equalExponent_prefactor_system (κ := 1) (c₁ := 1) (c₂ := 1) (ν₁ := 3 / 2)
    zero_lt_one zero_lt_one zero_lt_one (by norm_num)
  dsimp only at hsol
  refine ⟨?_, hsol.1, hsol.2⟩
  have hpow_lt : (2 : ℝ) ^ (2 / 3 : ℝ) < 2 := by
    have h := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (2 / 3 : ℝ) < 1)
    rwa [Real.rpow_one] at h
  have hpow_pos : 0 < (2 : ℝ) ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  rw [show (1 : ℝ) * (1 / 1) ^ (1 / (3 / 2 : ℝ)) / (1 + 1 / 1) ^ (1 / (3 / 2 : ℝ)) +
      1 / (1 + 1 / 1) ^ (1 / (3 / 2 : ℝ)) = 2 / (2 : ℝ) ^ (2 / 3 : ℝ) by norm_num; ring]
  intro heq
  linarith [(div_eq_one_iff_eq hpow_pos.ne').mp heq]

/-- Boundary evaluation of the asymmetric singular-shock prefactor formulas ($\alpha = 1$,
$\beta = 1 / \nu_2$, $\xi_0 = \kappa$, $\xi_1 = (c_1 / c_2 \cdot \kappa)^{1 / \nu_2}$) at
$\nu_1 = \nu_2 = 1$ for any $\kappa, c_1, c_2 > 0$: the intermediate mass converges to
$\kappa (1 + c_1 / c_2) \neq \kappa$, and the resulting `ShadowWaveNet` has $\alpha = \beta = 1$,
so it is not a singular shock wave and cannot solve the PDE for deficit $\kappa$. -/
theorem table1_unitExponent_boundary_counterexample {κ c₁ c₂ : ℝ} (hκ : 0 < κ) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂) :
    let α : ℝ := 1
    let β : ℝ := 1 / (1 : ℝ)
    let ξ₀ : ℝ := κ
    let ξ₁ : ℝ := (c₁ / c₂ * κ) ^ (1 / (1 : ℝ))
    Tendsto (fun ε : ℝ ↦ ε * (ξ₀ * ε ^ (-α) + ξ₁ * ε ^ (-β))) (𝓝[>] 0)
      (𝓝 (κ * (1 + c₁ / c₂))) ∧
      κ * (1 + c₁ / c₂) ≠ κ ∧
      ∀ u₀ u₁ : ℝ, ∃ W : ShadowWaveNet, W.IsStationary ∧ W.u₀ = u₀ ∧ W.u₁ = u₁ ∧
        W.α = α ∧ W.β = β ∧ W.u₀ε = (fun ε ↦ ξ₀ * ε ^ (-α)) ∧ W.u₁ε = (fun ε ↦ ξ₁ * ε ^ (-β)) ∧
        ¬ W.IsSingularShockWave ∧
        ∀ fₗ fᵣ : ℝ → ℝ, rhDeficit fₗ fᵣ u₀ u₁ = κ →
          ¬ IsDistributionalNetSolution upperHalfPlane fₗ fᵣ W.eval := by
  dsimp only
  set ξ₁ : ℝ := (c₁ / c₂ * κ) ^ (1 / (1 : ℝ))
  have hξ₁_eq : ξ₁ = c₁ / c₂ * κ := by dsimp [ξ₁]; rw [div_one, Real.rpow_one]
  have hξ₁_pos : 0 < ξ₁ := by rw [hξ₁_eq]; positivity
  have hlim : Tendsto (fun ε : ℝ ↦ ε * (κ * ε ^ (-1 : ℝ) + ξ₁ * ε ^ (-(1 / (1 : ℝ)))))
      (𝓝[>] 0) (𝓝 (κ * (1 + c₁ / c₂))) := by
    refine (tendsto_const_nhds (x := κ * (1 + c₁ / c₂))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [div_one, hξ₁_eq, Real.rpow_neg_one]; field_simp [hε.ne', hc₂.ne']
  have hne : κ * (1 + c₁ / c₂) ≠ κ := by
    have hpos : 0 < κ * (c₁ / c₂) := by positivity
    linarith
  refine ⟨hlim, hne, fun u₀ u₁ ↦ ?_⟩
  have hs₀ : HasFilterPowerScale (fun ε : ℝ ↦ κ * ε ^ (-1 : ℝ)) 1 := by
    simpa only [Real.rpow_eq_pow] using hasFilterPowerScale_const_mul_rpow (ξ := κ) (α := 1) hκ
  have hs₁ : HasFilterPowerScale (fun ε : ℝ ↦ ξ₁ * ε ^ (-(1 / (1 : ℝ)))) (1 / (1 : ℝ)) := by
    simpa only [Real.rpow_eq_pow] using
      hasFilterPowerScale_const_mul_rpow (ξ := ξ₁) (α := 1 / (1 : ℝ)) hξ₁_pos
  let W : ShadowWaveNet := ⟨0, u₀, u₁, fun ε ↦ κ * ε ^ (-1 : ℝ),
    fun ε ↦ ξ₁ * ε ^ (-(1 / (1 : ℝ))), 1, 1 / (1 : ℝ), zero_le_one, by positivity, hs₀, hs₁⟩
  have hnot_sing : ¬ W.IsSingularShockWave := by
    rw [W.isSingularShockWave_iff]; simp [W, isMinorExponent_iff]
  refine ⟨W, ShadowWaveNet.isStationary_iff.mpr rfl, rfl, rfl, rfl, rfl, rfl, rfl, hnot_sing,
    fun fₗ fᵣ hdef hsol ↦ ?_⟩
  have hmass := tendsto_mass_of_isDistributionalNetSolution hsol
  rw [hdef] at hmass
  exact hne (tendsto_nhds_unique hlim hmass)

/-! ### 4. Inflection-Point Obstruction to Centered Forward Rarefaction Waves -/

private lemma contDiff_example1LeftFlux : ContDiff ℝ 1 example1LeftFlux := by
  rw [show example1LeftFlux = fun u : ℝ ↦ (1 + 2 * u ^ 2) / (1 + u ^ 2) from
    funext example1LeftFlux_def]
  exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).div
    (contDiff_const.add (contDiff_id.pow 2)) fun _ ↦ by positivity

private lemma hasDerivAt_example1LeftFlux' (u : ℝ) :
    HasDerivAt example1LeftFlux (2 * u / (1 + u ^ 2) ^ 2) u := by
  have hpos : 1 + u ^ 2 ≠ 0 := by positivity
  have heq : example1LeftFlux = fun x : ℝ ↦ 2 - (1 + x ^ 2)⁻¹ := by
    ext x; rw [example1LeftFlux_def]; field_simp [show 1 + x ^ 2 ≠ 0 by positivity]; ring
  rw [heq]
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * u) u := by
    simpa using ((hasDerivAt_id u).pow 2).const_add (1 : ℝ)
  exact ((hd.inv hpos).const_sub (2 : ℝ)).congr_deriv (by field_simp [hpos])

private lemma example1RightFlux_eq_neg : example1RightFlux = -example1LeftFlux := by
  ext u; rw [Pi.neg_apply, example1RightFlux_def, example1LeftFlux_def]; ring

private lemma contDiff_example1RightFlux : ContDiff ℝ 1 example1RightFlux := by
  rw [example1RightFlux_eq_neg]; exact contDiff_example1LeftFlux.neg

private lemma hasDerivAt_example1RightFlux (u : ℝ) :
    HasDerivAt example1RightFlux (-2 * u / (1 + u ^ 2) ^ 2) u := by
  have hd := (hasDerivAt_example1LeftFlux' u).neg
  rw [← example1RightFlux_eq_neg] at hd; exact hd.congr_deriv (by ring)

/-- The canonical minimum point $\theta_l$ of `example1LeftFlux` equals $0$. -/
theorem convexFluxMin_example1LeftFlux : convexFluxMin example1LeftFlux = 0 :=
  convexFluxMin_eq_of_deriv_sign contDiff_example1LeftFlux 0
    (fun u hu ↦ by
      rw [(hasDerivAt_example1LeftFlux' u).deriv]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity))
    (fun u hu ↦ by rw [(hasDerivAt_example1LeftFlux' u).deriv]; positivity)

/-- The canonical maximum point $\theta_r$ of `example1RightFlux` equals $0$. -/
theorem concaveFluxMax_example1RightFlux : concaveFluxMax example1RightFlux = 0 :=
  concaveFluxMax_eq_of_deriv_sign contDiff_example1RightFlux 0
    (fun u hu ↦ by
      rw [(hasDerivAt_example1RightFlux u).deriv]; exact div_pos (by linarith) (by positivity))
    (fun u hu ↦ by
      rw [(hasDerivAt_example1RightFlux u).deriv]
      exact div_neg_of_neg_of_pos (by linarith) (by positivity))

private lemma locallyIntegrableOn_of_contOn {ω : Opens (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g ω) : LocallyIntegrableOn g ω volume := by
  rw [locallyIntegrableOn_iff ω.isOpen.isLocallyClosed]
  exact fun _ hsub hK ↦ (hg.mono hsub).integrableOn_compact hK

private lemma hasDerivAt_fst_tf {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) (x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ φ (y, t))
      ((TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ : TestFunction ω ℝ ⊤) (x, t)) x := by
  have hf := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := (x, t))).hasFDerivAt
  rw [TestFunction.lineDerivCLM_apply_of_le le_top,
    ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv]
  exact hf.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x t))

private lemma hasDerivAt_snd_tf {ω : Opens (ℝ × ℝ)} (φ : TestFunction ω ℝ ⊤) (x t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ φ (x, s))
      ((TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ : TestFunction ω ℝ ⊤) (x, t)) t := by
  have hf := ((φ.contDiff.differentiable (by simp)).differentiableAt (x := (x, t))).hasFDerivAt
  rw [TestFunction.lineDerivCLM_apply_of_le le_top,
    ((φ.contDiff.differentiable (by simp)).differentiableAt).lineDeriv_eq_fderiv]
  exact hf.comp_hasDerivAt t ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

private lemma integral_eq_intervalIntegral_of_zero_outside {g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hg : ∀ x ∉ Icc a b, g x = 0) : ∫ x : ℝ, g x = ∫ x in a..b, g x := by
  rw [intervalIntegral.integral_of_le hab, setIntegral_congr_set Ioc_ae_eq_Icc]
  exact (setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun x hx ↦ hg x hx)).symm

private def rarefactionTimeBump : ContDiffBump ((3 : ℝ) / 2) :=
  ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

private lemma rarefactionTimeBump_zero_of_notMem {t : ℝ} (ht : t ∉ Icc (5 / 4 : ℝ) (7 / 4 : ℝ)) :
    rarefactionTimeBump t = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  rw [rarefactionTimeBump.tsupport_eq, Metric.mem_closedBall, Real.dist_eq, abs_le]
  intro hm
  exact ht ⟨by dsimp [rarefactionTimeBump] at hm; linarith,
    by dsimp [rarefactionTimeBump] at hm; linarith⟩

private lemma rarefactionTimeBump_deriv_zero_outside {t : ℝ} (ht : t ∉ Icc (1 : ℝ) 2) :
    deriv rarefactionTimeBump t = 0 := by
  have hev : (rarefactionTimeBump : ℝ → ℝ) =ᶠ[𝓝 t] 0 := by
    rcases lt_or_ge t (5 / 4) with hlt | hge
    · filter_upwards [Iio_mem_nhds hlt] with s (hs : s < 5 / 4)
      exact rarefactionTimeBump_zero_of_notMem fun h ↦ by linarith [h.1]
    · have hgt : 7 / 4 < t := by
        by_contra hle; push Not at hle; exact ht ⟨by linarith, by linarith⟩
      filter_upwards [Ioi_mem_nhds hgt] with s (hs : 7 / 4 < s)
      exact rarefactionTimeBump_zero_of_notMem fun h ↦ by linarith [h.2]
  exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const t (0 : ℝ))).deriv

private lemma rarefactionTimeBump_integral_pos :
    0 < ∫ t in Ioi (0 : ℝ), rarefactionTimeBump t := by
  refine (integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr
      (ae_of_all _ fun _ _ ↦ rarefactionTimeBump.nonneg))
    rarefactionTimeBump.integrable.integrableOn).mpr ?_
  rw [Measure.restrict_apply' measurableSet_Ioi, rarefactionTimeBump.support_eq]
  have hsub : Metric.ball ((3 : ℝ) / 2) (1 / 4 : ℝ) ⊆
      Metric.ball ((3 : ℝ) / 2) rarefactionTimeBump.rOut ∩ Ioi (0 : ℝ) := fun t ht ↦ by
    have hd := Metric.mem_ball.mp ht; rw [Real.dist_eq, abs_lt] at hd
    exact ⟨ht, by rw [mem_Ioi]; linarith⟩
  have hvol : 0 < volume (Metric.ball ((3 : ℝ) / 2) (1 / 4 : ℝ)) := by
    rw [Real.volume_ball]; positivity
  exact hvol.trans_le (measure_mono hsub)

private lemma rarefactionTimeBump_moment_deriv :
    ∫ t in Ioi (0 : ℝ), t * deriv rarefactionTimeBump t =
      -(∫ t in Ioi (0 : ℝ), rarefactionTimeBump t) := by
  set η := rarefactionTimeBump
  have h_i1 : ∫ t in Ioi (0 : ℝ), η t = ∫ t in (1 : ℝ)..2, η t := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦
      rarefactionTimeBump_zero_of_notMem fun hm ↦ ht (by rw [mem_Ioi]; linarith [hm.1]))]
    exact integral_eq_intervalIntegral_of_zero_outside one_le_two fun t ht ↦
      rarefactionTimeBump_zero_of_notMem fun hm ↦ ht ⟨by linarith [hm.1], by linarith [hm.2]⟩
  have h_i2 : ∫ t in Ioi (0 : ℝ), t * deriv η t = ∫ t in (1 : ℝ)..2, t * deriv η t := by
    rw [setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ by
      rw [rarefactionTimeBump_deriv_zero_outside fun hm ↦ ht (by rw [mem_Ioi]; linarith [hm.1]),
        mul_zero])]
    exact integral_eq_intervalIntegral_of_zero_outside one_le_two fun t ht ↦ by
      rw [rarefactionTimeBump_deriv_zero_outside ht, mul_zero]
  rw [h_i1, h_i2]
  have hη_cd : ContDiff ℝ 1 η := η.contDiff
  have hd_prod : ∀ t : ℝ, HasDerivAt (fun s ↦ s * η s) (η t + t * deriv η t) t := fun t ↦
    ((hasDerivAt_id' t).mul ((hη_cd.differentiable one_ne_zero t).hasDerivAt)).congr_deriv (by ring)
  have hη_dcont : Continuous (deriv η) := hη_cd.continuous_deriv le_rfl
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (1 : ℝ)) (b := 2)
    (fun t _ ↦ hd_prod t) ((η.continuous.add (continuous_id.mul hη_dcont)).intervalIntegrable 1 2)
  rw [rarefactionTimeBump_zero_of_notMem (by norm_num : (1 : ℝ) ∉ Icc (5 / 4) (7 / 4)),
    rarefactionTimeBump_zero_of_notMem (by norm_num : (2 : ℝ) ∉ Icc (5 / 4) (7 / 4)),
    mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add (f := η) (g := fun t ↦ t * deriv η t)
      (η.continuous.intervalIntegrable 1 2)
      ((continuous_id.mul hη_dcont).intervalIntegrable 1 2)] at hftc
  linarith

private def mkRayTestFunction {ψ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsupp : ∀ ξ : ℝ, ξ ∉ Ioo a b → ψ ξ = 0) :
    TestFunction firstQuadrant ℝ ⊤ :=
  let η := rarefactionTimeBump
  let F : ℝ × ℝ → ℝ := fun p ↦ ψ (p.1 / p.2) * η p.2
  have hsub : Function.support F ⊆
      Icc (a * (5 / 4), (5 / 4 : ℝ)) (b * (7 / 4), (7 / 4 : ℝ)) := fun p hp ↦ by
    have hp_η : p.2 ∈ Icc (5 / 4 : ℝ) (7 / 4 : ℝ) := by
      by_contra hnot
      exact hp (by dsimp [F]; rw [rarefactionTimeBump_zero_of_notMem hnot, mul_zero])
    have hp2_pos : 0 < p.2 := by linarith [hp_η.1]
    have hp_ψ : p.1 / p.2 ∈ Ioo a b := by
      by_contra hnot; exact hp (by dsimp [F]; rw [hsupp _ hnot, zero_mul])
    have hx_lo : a * p.2 ≤ p.1 := (le_div_iff₀ hp2_pos).mp hp_ψ.1.le
    have hx_hi : p.1 ≤ b * p.2 := (div_le_iff₀ hp2_pos).mp hp_ψ.2.le
    exact ⟨⟨by nlinarith [hp_η.1], hp_η.1⟩, ⟨by nlinarith [hp_η.2, ha.trans_le hab], hp_η.2⟩⟩
  { toFun := F
    contDiff' := contDiff_iff_contDiffAt.mpr fun p ↦ by
      by_cases hp2 : 0 < p.2
      · exact (hψ.contDiffAt.comp p (contDiffAt_fst.div contDiffAt_snd hp2.ne')).mul
          (((η.contDiff (n := (⊤ : ℕ∞))).contDiffAt).comp p contDiffAt_snd)
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
          (by linarith : p.2 < 5 / 4)] with q (hq : q.2 < 5 / 4)
        change ψ (q.1 / q.2) * η q.2 = 0
        rw [rarefactionTimeBump_zero_of_notMem (fun h ↦ by linarith [h.1]), mul_zero]
    hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact isCompact_Icc hsub
    tsupport_subset' := fun p hp ↦ by
      have hmem := closure_minimal hsub isClosed_Icc hp
      change p ∈ firstQuadrant; rw [mem_firstQuadrant]
      exact ⟨by nlinarith [hmem.1.1], by linarith [hmem.1.2]⟩ }

private lemma deriv_zero_outside_Icc {ψ : ℝ → ℝ} {a b ξ : ℝ}
    (hsupp : ∀ x : ℝ, x ∉ Ioo a b → ψ x = 0) (hξ : ξ ∉ Icc a b) : deriv ψ ξ = 0 := by
  have hev : ψ =ᶠ[𝓝 ξ] 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hξ] with y hy
    exact hsupp y fun hioo ↦ hy (Ioo_subset_Icc_self hioo)
  exact (hev.hasDerivAt_iff.mpr (hasDerivAt_const ξ (0 : ℝ))).deriv

private lemma rarefaction_ray_weak_ode {wExt : ℝ → ℝ} (hwExt : Continuous wExt)
    (hres : conservationResidual firstQuadrant example1LeftFlux example1RightFlux
      (fun p ↦ wExt (p.1 / p.2)) = 0)
    {ψ : ℝ → ℝ} {a b : ℝ} (ha : 0 < a) (hab : a < b) (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (hsupp : ∀ ξ : ℝ, ξ ∉ Ioo a b → ψ ξ = 0) :
    ∫ ξ in a..b, (example1RightFlux (wExt ξ) - ξ * wExt ξ) * deriv ψ ξ =
      ∫ ξ in a..b, wExt ξ * ψ ξ := by
  set u : ℝ × ℝ → ℝ := fun p ↦ wExt (p.1 / p.2)
  have hu_cont : ContinuousOn u firstQuadrant :=
    hwExt.continuousOn.comp (continuousOn_fst.div continuousOn_snd fun _ hp ↦ hp.2.ne')
      (mapsTo_univ _ _)
  have hfu_cont : ContinuousOn (fun p : ℝ × ℝ ↦
      twoFlux example1LeftFlux example1RightFlux p.1 (u p)) firstQuadrant :=
    (contDiff_example1RightFlux.continuous.continuousOn.comp hu_cont (mapsTo_univ _ _)).congr
      fun (p : ℝ × ℝ) hp ↦ twoFlux_of_ge hp.1.le
  have hu_loc := locallyIntegrableOn_of_contOn hu_cont
  have hfu_loc := locallyIntegrableOn_of_contOn hfu_cont
  set φ : TestFunction firstQuadrant ℝ ⊤ := mkRayTestFunction ha hab.le hψ hsupp
  set φ_t : TestFunction firstQuadrant ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ
  set φ_x : TestFunction firstQuadrant ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ
  have hzero : conservationResidual firstQuadrant example1LeftFlux example1RightFlux u φ = 0 := by
    rw [hres]; rfl
  rw [conservationResidual_apply hu_loc hfu_loc φ] at hzero
  have hint_t : Integrable (fun p : ℝ × ℝ ↦ φ_t p * u p) volume := by
    simpa [smul_eq_mul] using φ_t.integrable_smul hu_loc
  have hint_x : Integrable (fun p : ℝ × ℝ ↦
      φ_x p * twoFlux example1LeftFlux example1RightFlux p.1 (u p)) volume := by
    simpa [smul_eq_mul] using φ_x.integrable_smul hfu_loc
  have hsum_int : ∫ p : ℝ × ℝ,
      (φ_t p * u p + φ_x p * twoFlux example1LeftFlux example1RightFlux p.1 (u p)) = 0 := by
    rw [integral_add hint_t hint_x]; linarith
  have hprod : Integrable (fun p : ℝ × ℝ ↦
      φ_t p * u p + φ_x p * twoFlux example1LeftFlux example1RightFlux p.1 (u p))
      (volume.prod volume) := by rw [← Measure.volume_eq_prod]; exact hint_t.add hint_x
  have hfub : (∫ p : ℝ × ℝ,
      (φ_t p * u p + φ_x p * twoFlux example1LeftFlux example1RightFlux p.1 (u p))) =
      ∫ t in Ioi (0 : ℝ), ∫ x : ℝ,
        (φ_t (x, t) * u (x, t) +
          φ_x (x, t) * twoFlux example1LeftFlux example1RightFlux x (u (x, t))) := by
    rw [Measure.volume_eq_prod, integral_prod_symm _ hprod]; symm
    refine setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ fun t ht ↦ ?_)
    have hz : ∀ x : ℝ, φ_t (x, t) * u (x, t) +
        φ_x (x, t) * twoFlux example1LeftFlux example1RightFlux x (u (x, t)) = 0 := fun x ↦ by
      have hnot : (x, t) ∉ (firstQuadrant : Set (ℝ × ℝ)) := fun hm ↦ ht hm.2
      simp [φ_t.zero_on_compl hnot, φ_x.zero_on_compl hnot]
    simp [hz]
  rw [hfub] at hsum_int
  set η := rarefactionTimeBump
  have hη_cd : ContDiff ℝ 1 η := η.contDiff
  have hψ_cd1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
  have hψ_diff : Differentiable ℝ ψ := hψ_cd1.differentiable one_ne_zero
  have hη_diff : Differentiable ℝ η := hη_cd.differentiable one_ne_zero
  set A : ℝ → ℝ := fun ξ ↦ (example1RightFlux (wExt ξ) - ξ * wExt ξ) * deriv ψ ξ
  set B : ℝ → ℝ := fun ξ ↦ wExt ξ * ψ ξ
  have hA_supp : ∀ ξ ∉ Icc a b, A ξ = 0 := fun ξ hξ ↦ by
    simp [A, deriv_zero_outside_Icc hsupp hξ]
  have hB_supp : ∀ ξ ∉ Icc a b, B ξ = 0 := fun ξ hξ ↦ by
    simp [B, hsupp ξ fun hm ↦ hξ (Ioo_subset_Icc_self hm)]
  have hA_int : Integrable A volume :=
    (((contDiff_example1RightFlux.continuous.comp hwExt).sub (continuous_id.mul hwExt)).mul
      (hψ_cd1.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hne ↦ by
        by_contra hnot; exact hne (hA_supp ξ hnot))
  have hB_int : Integrable B volume :=
    (hwExt.mul hψ.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun ξ hne ↦ by
        by_contra hnot; exact hne (hB_supp ξ hnot))
  have hslice : ∀ t ∈ Ioi (0 : ℝ),
      (∫ x : ℝ, (φ_t (x, t) * u (x, t) +
        φ_x (x, t) * twoFlux example1LeftFlux example1RightFlux x (u (x, t)))) =
        η t * (∫ ξ : ℝ, A ξ) + (t * deriv η t) * (∫ ξ : ℝ, B ξ) := fun t (ht : 0 < t) ↦ by
    have hpt : ∀ x : ℝ,
        φ_t (x, t) * u (x, t) +
          φ_x (x, t) * twoFlux example1LeftFlux example1RightFlux x (u (x, t)) =
          (t⁻¹ * η t) * A (x / t) + deriv η t * B (x / t) := fun x ↦ by
      rcases le_or_gt x 0 with hx | hx
      · have hnot : (x, t) ∉ (firstQuadrant : Set (ℝ × ℝ)) := fun hm ↦ by linarith [hm.1]
        have hdiv_not : x / t ∉ Icc a b := fun hm ↦ by
          linarith [div_nonpos_of_nonpos_of_nonneg hx ht.le, hm.1]
        simp [φ_t.zero_on_compl hnot, φ_x.zero_on_compl hnot, hA_supp _ hdiv_not,
          hB_supp _ hdiv_not]
      · have hd_x : φ_x (x, t) = deriv ψ (x / t) * t⁻¹ * η t :=
          (hasDerivAt_fst_tf φ x t).unique
            ((((hψ_diff (x / t)).hasDerivAt.comp x
              ((hasDerivAt_id' x).div_const t)).mul_const (η t)).congr_deriv (by ring))
        have hd_t : φ_t (x, t) =
            deriv ψ (x / t) * (-x / t ^ 2) * η t + ψ (x / t) * deriv η t :=
          (hasDerivAt_snd_tf φ x t).unique
            (((hψ_diff (x / t)).hasDerivAt.comp t
              (((hasDerivAt_const t x).div (hasDerivAt_id' t) ht.ne').congr_deriv (by ring))).mul
              (hη_diff t).hasDerivAt)
        rw [hd_x, hd_t, twoFlux_of_ge hx.le]; dsimp only [u, A, B]; field_simp [ht.ne']; ring
    rw [integral_congr_ae (ae_of_all _ hpt),
      integral_add ((hA_int.comp_div ht.ne').const_mul _) ((hB_int.comp_div ht.ne').const_mul _),
      integral_const_mul, integral_const_mul, Measure.integral_comp_div A t,
      Measure.integral_comp_div B t, abs_of_pos ht, smul_eq_mul, smul_eq_mul]
    field_simp [ht.ne']
  rw [setIntegral_congr_fun measurableSet_Ioi hslice] at hsum_int
  have hη_int : IntegrableOn η (Ioi 0) := η.integrable.integrableOn
  have hdη_int : IntegrableOn (fun t : ℝ ↦ t * deriv η t) (Ioi 0) :=
    ((continuous_id.mul (hη_cd.continuous_deriv le_rfl)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (1 : ℝ)) (b := 2))
        fun t hne ↦ by
          by_contra hnot
          exact hne (by
            change t * deriv η t = 0
            rw [rarefactionTimeBump_deriv_zero_outside hnot, mul_zero]))).integrableOn
  rw [integral_add (hη_int.mul_const _) (hdη_int.mul_const _), integral_mul_const,
    integral_mul_const, rarefactionTimeBump_moment_deriv] at hsum_int
  have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), η t := rarefactionTimeBump_integral_pos
  have heq_whole : ∫ ξ : ℝ, A ξ = ∫ ξ : ℝ, B ξ := by
    have hmul : (∫ t in Ioi (0 : ℝ), η t) * ((∫ ξ : ℝ, A ξ) - ∫ ξ : ℝ, B ξ) = 0 := by
      dsimp only [η] at hsum_int ⊢; linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hI_pos.ne')
  rwa [integral_eq_intervalIntegral_of_zero_outside hab.le hA_supp,
    integral_eq_intervalIntegral_of_zero_outside hab.le hB_supp] at heq_whole

private lemma rarefaction_aux_const {wExt : ℝ → ℝ} (hwExt : Continuous wExt)
    (hres : conservationResidual firstQuadrant example1LeftFlux example1RightFlux
      (fun p ↦ wExt (p.1 / p.2)) = 0) :
    let W : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, wExt s
    let H : ℝ → ℝ := fun ξ ↦ example1RightFlux (wExt ξ) - ξ * wExt ξ + W ξ
    ∀ p q : ℝ, 0 < p → p < q → H p = H q := by
  intro W H p q hp hpq
  have hW_deriv : ∀ ξ : ℝ, HasDerivAt W (wExt ξ) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hwExt.intervalIntegrable 0 ξ)
      hwExt.aestronglyMeasurable.stronglyMeasurableAtFilter hwExt.continuousAt
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun ξ ↦ (hW_deriv ξ).continuousAt
  have hH_cont : Continuous H :=
    ((contDiff_example1RightFlux.continuous.comp hwExt).sub (continuous_id.mul hwExt)).add hW_cont
  have hH_orth : ∀ (ψ : ℝ → ℝ) (a b : ℝ), 0 < a → a < b → ContDiff ℝ (⊤ : ℕ∞) ψ →
      (∀ ξ : ℝ, ξ ∉ Ioo a b → ψ ξ = 0) → ∫ ξ : ℝ, H ξ * deriv ψ ξ = 0 := by
    intro ψ a b ha hab hψ hsupp
    have hψ_cd1 : ContDiff ℝ 1 ψ := hψ.of_le (by simp)
    have hψ_dcont : Continuous (deriv ψ) := hψ_cd1.continuous_deriv le_rfl
    have hode := rarefaction_ray_weak_ode hwExt hres ha hab hψ hsupp
    have hd_prod : ∀ ξ : ℝ, HasDerivAt (fun x ↦ W x * ψ x)
        (wExt ξ * ψ ξ + W ξ * deriv ψ ξ) ξ := fun ξ ↦
      (hW_deriv ξ).mul ((hψ_cd1.differentiable one_ne_zero ξ).hasDerivAt)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
      (fun ξ _ ↦ hd_prod ξ)
      (((hwExt.mul hψ.continuous).add (hW_cont.mul hψ_dcont)).intervalIntegrable a b)
    rw [hsupp a (by simp), hsupp b (by simp), mul_zero, mul_zero, sub_self,
      intervalIntegral.integral_add (f := fun x ↦ wExt x * ψ x) (g := fun x ↦ W x * deriv ψ x)
        ((hwExt.mul hψ.continuous).intervalIntegrable a b)
        ((hW_cont.mul hψ_dcont).intervalIntegrable a b)] at hftc
    rw [integral_eq_intervalIntegral_of_zero_outside hab.le fun ξ hξ ↦ by
      rw [deriv_zero_outside_Icc hsupp hξ, mul_zero]]
    have hsplit : (fun ξ : ℝ ↦ H ξ * deriv ψ ξ) =
        fun ξ ↦ (example1RightFlux (wExt ξ) - ξ * wExt ξ) * deriv ψ ξ + W ξ * deriv ψ ξ := by
      ext ξ; dsimp [H]; ring
    rw [hsplit, intervalIntegral.integral_add
      (f := fun ξ ↦ (example1RightFlux (wExt ξ) - ξ * wExt ξ) * deriv ψ ξ)
      (g := fun ξ ↦ W ξ * deriv ψ ξ)
      ((((contDiff_example1RightFlux.continuous.comp hwExt).sub
        (continuous_id.mul hwExt)).mul hψ_dcont).intervalIntegrable a b)
      ((hW_cont.mul hψ_dcont).intervalIntegrable a b), hode]
    linarith
  by_contra hne
  set μ : ℝ := |H p - H q| / 2
  have hμ_pos : 0 < μ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := p)) (μ / 2)
    (half_pos hμ_pos)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp (hH_cont.continuousAt (x := q)) (μ / 2)
    (half_pos hμ_pos)
  set δ : ℝ := min (p / 2) (min δ₁ δ₂)
  have hδ_pos : 0 < δ := lt_min (half_pos hp) (lt_min hδ₁_pos hδ₂_pos)
  have hδ_p : δ ≤ p / 2 := min_le_left _ _
  have hδ_1 : δ ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  set βp : ContDiffBump p := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  set βq : ContDiffBump q := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  set kp : ℝ → ℝ := βp.normed volume
  set kq : ℝ → ℝ := βq.normed volume
  set ψ : ℝ → ℝ := fun ξ ↦ ∫ s in (0 : ℝ)..ξ, (kp s - kq s)
  have hk_cd : ContDiff ℝ (⊤ : ℕ∞) (fun s : ℝ ↦ kp s - kq s) :=
    (βp.contDiff_normed (n := (⊤ : ℕ∞))).sub (βq.contDiff_normed (n := (⊤ : ℕ∞)))
  have hψ_deriv : ∀ ξ : ℝ, HasDerivAt ψ (kp ξ - kq ξ) ξ := fun ξ ↦
    intervalIntegral.integral_hasDerivAt_right (hk_cd.continuous.intervalIntegrable 0 ξ)
      hk_cd.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hk_cd.continuous.continuousAt
  have hderiv_ψ : deriv ψ = fun s ↦ kp s - kq s := funext fun ξ ↦ (hψ_deriv ξ).deriv
  have hψ_cd : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    contDiff_infty_iff_deriv.mpr ⟨fun ξ ↦ (hψ_deriv ξ).differentiableAt, hderiv_ψ ▸ hk_cd⟩
  have hkp_zero : ∀ s : ℝ, |s - p| ≥ δ → kp s = 0 := fun s hs ↦ by
    by_contra hnz
    have hm : s ∈ Function.support kp := hnz
    rw [βp.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hm; dsimp [βp] at hm; linarith
  have hkq_zero : ∀ s : ℝ, |s - q| ≥ δ → kq s = 0 := fun s hs ↦ by
    by_contra hnz
    have hm : s ∈ Function.support kq := hnz
    rw [βq.support_normed_eq, Metric.mem_ball, Real.dist_eq] at hm; dsimp [βq] at hm; linarith
  have hψ_supp : ∀ ξ : ℝ, ξ ∉ Ioo (p - δ) (q + δ) → ψ ξ = 0 := fun ξ hξ ↦ by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hξ
    rcases hξ with hle | hge
    · dsimp [ψ]
      have hz_on : EqOn (fun s : ℝ ↦ kp s - kq s) (fun _ ↦ (0 : ℝ)) (uIcc 0 ξ) := fun s hs ↦ by
        have hs_le : s ≤ p - δ := hs.2.trans (max_le (by linarith) hle)
        dsimp only
        rw [hkp_zero s (by rw [abs_of_nonpos (by linarith)]; linarith),
          hkq_zero s (by rw [abs_of_nonpos (by linarith)]; linarith), sub_self]
      rw [intervalIntegral.integral_congr hz_on, intervalIntegral.integral_zero]
    · dsimp [ψ]
      rw [intervalIntegral.integral_sub βp.integrable_normed.intervalIntegrable
        βq.integrable_normed.intervalIntegrable]
      have hint_one : ∀ (k : ℝ → ℝ), (∫ s : ℝ, k s) = 1 →
          (∀ s : ℝ, s ∉ Ioc 0 ξ → k s = 0) → (∫ s in (0 : ℝ)..ξ, k s) = 1 := fun k h1 hout ↦ by
        rw [intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ ξ),
          setIntegral_eq_integral_of_ae_compl_eq_zero (ae_of_all _ hout), h1]
      have hp_one := hint_one kp βp.integral_normed fun s hs ↦ by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
        exact hkp_zero s (hs.elim (fun _ ↦ by rw [abs_of_nonpos (by linarith)]; linarith)
          (fun _ ↦ by rw [abs_of_nonneg (by linarith)]; linarith))
      have hq_one := hint_one kq βq.integral_normed fun s hs ↦ by
        rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
        exact hkq_zero s (hs.elim (fun _ ↦ by rw [abs_of_nonpos (by linarith)]; linarith)
          (fun _ ↦ by rw [abs_of_nonneg (by linarith)]; linarith))
      rw [hp_one, hq_one, sub_self]
  have horth := hH_orth ψ (p - δ) (q + δ) (by linarith) (by linarith) hψ_cd hψ_supp
  rw [hderiv_ψ] at horth
  have hHkp_int : Integrable (fun ξ : ℝ ↦ H ξ * kp ξ) volume :=
    (hH_cont.mul βp.continuous_normed).integrable_of_hasCompactSupport
      (βp.hasCompactSupport_normed.mul_left)
  have hHkq_int : Integrable (fun ξ : ℝ ↦ H ξ * kq ξ) volume :=
    (hH_cont.mul βq.continuous_normed).integrable_of_hasCompactSupport
      (βq.hasCompactSupport_normed.mul_left)
  have heq_int : ∫ ξ : ℝ, H ξ * kp ξ = ∫ ξ : ℝ, H ξ * kq ξ := by
    rw [show (fun ξ : ℝ ↦ H ξ * (kp ξ - kq ξ)) = fun ξ ↦ H ξ * kp ξ - H ξ * kq ξ from
      funext fun _ ↦ by ring, integral_sub hHkp_int hHkq_int] at horth
    linarith
  have happrox : ∀ (c : ℝ) (β : ContDiffBump c), β.rOut = δ →
      (∀ ξ : ℝ, dist ξ c < δ → dist (H ξ) (H c) < μ / 2) →
      Integrable (fun ξ : ℝ ↦ H ξ * β.normed volume ξ) volume →
      |(∫ ξ : ℝ, H ξ * β.normed volume ξ) - H c| ≤ μ / 2 :=
      fun c β hrOut hclose hint_c ↦ by
    have hdiff_eq : (∫ ξ : ℝ, H ξ * β.normed volume ξ) - H c =
        ∫ ξ : ℝ, (H ξ - H c) * β.normed volume ξ := by
      calc
        (∫ ξ : ℝ, H ξ * β.normed volume ξ) - H c =
            (∫ ξ : ℝ, H ξ * β.normed volume ξ) - ∫ ξ : ℝ, H c * β.normed volume ξ := by
          rw [integral_const_mul, β.integral_normed, mul_one]
        _ = ∫ ξ : ℝ, (H ξ * β.normed volume ξ - H c * β.normed volume ξ) :=
          (integral_sub hint_c (β.integrable_normed.const_mul (H c))).symm
        _ = ∫ ξ : ℝ, (H ξ - H c) * β.normed volume ξ :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
    rw [hdiff_eq]
    have hnorm : |∫ ξ : ℝ, (H ξ - H c) * β.normed volume ξ| ≤
        ∫ ξ : ℝ, ‖(H ξ - H c) * β.normed volume ξ‖ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (f := fun ξ : ℝ ↦ (H ξ - H c) * β.normed volume ξ)
    refine hnorm.trans ((integral_mono
      ((hint_c.sub (β.integrable_normed.const_mul (H c))).congr
        (ae_of_all _ fun _ ↦ by simp only [Pi.sub_apply]; ring)).norm
      (β.integrable_normed.const_mul (μ / 2)) fun ξ ↦ ?_).trans_eq ?_)
    · dsimp only; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (β.nonneg_normed ξ)]
      by_cases hball : dist ξ c < δ
      · have hd := hclose ξ hball; rw [Real.dist_eq] at hd
        exact mul_le_mul_of_nonneg_right hd.le (β.nonneg_normed ξ)
      · have hz : β.normed volume ξ = 0 := by
          by_contra hnz
          have hm : ξ ∈ Function.support (β.normed volume) := hnz
          rw [β.support_normed_eq, hrOut, Metric.mem_ball] at hm; exact hball hm
        simp [hz]
    · rw [integral_const_mul, β.integral_normed, mul_one]
  have hp_est : |(∫ ξ : ℝ, H ξ * kp ξ) - H p| ≤ μ / 2 :=
    happrox p βp rfl (fun _ hξ ↦ hδ₁ (hξ.trans_le hδ_1)) hHkp_int
  have hq_est : |(∫ ξ : ℝ, H ξ * kq ξ) - H q| ≤ μ / 2 :=
    happrox q βq rfl (fun _ hξ ↦ hδ₂ (hξ.trans_le hδ_2)) hHkq_int
  rw [heq_int] at hp_est
  have htri : |H p - H q| ≤
      |(∫ ξ : ℝ, H ξ * kq ξ) - H p| + |(∫ ξ : ℝ, H ξ * kq ξ) - H q| := by
    calc
      |H p - H q| ≤ |H p - ∫ ξ : ℝ, H ξ * kq ξ| + |(∫ ξ : ℝ, H ξ * kq ξ) - H q| :=
        abs_sub_le (H p) (∫ ξ : ℝ, H ξ * kq ξ) (H q)
      _ = |(∫ ξ : ℝ, H ξ * kq ξ) - H p| + |(∫ ξ : ℝ, H ξ * kq ξ) - H q| := by
        rw [abs_sub_comm (H p)]
  have h2μ : |H p - H q| = 2 * μ := by dsimp [μ]; ring
  linarith

private lemma hasDerivAt_zero_of_rarefaction_noncharacteristic {wExt : ℝ → ℝ}
    (hwExt : Continuous wExt)
    (hres : conservationResidual firstQuadrant example1LeftFlux example1RightFlux
      (fun p ↦ wExt (p.1 / p.2)) = 0)
    {ξ : ℝ} (hξ : 0 < ξ) (hne : deriv example1RightFlux (wExt ξ) ≠ ξ) :
    HasDerivAt wExt 0 ξ := by
  set W : ℝ → ℝ := fun x ↦ ∫ s in (0 : ℝ)..x, wExt s
  set H : ℝ → ℝ := fun x ↦ example1RightFlux (wExt x) - x * wExt x + W x
  have hconst_pair := rarefaction_aux_const hwExt hres
  have hH_eq_H1 : ∀ x > (0 : ℝ), H x = H 1 := fun x hx ↦ by
    rcases lt_trichotomy x 1 with hlt | rfl | hgt
    · exact hconst_pair x 1 hx hlt
    · rfl
    · exact (hconst_pair 1 x zero_lt_one hgt).symm
  set g : ℝ → ℝ := fun x ↦ example1RightFlux (wExt x) - x * wExt x
  have hg_deriv : HasDerivAt g (-wExt ξ) ξ := by
    have hW_d : HasDerivAt W (wExt ξ) ξ :=
      intervalIntegral.integral_hasDerivAt_right (hwExt.intervalIntegrable 0 ξ)
        hwExt.aestronglyMeasurable.stronglyMeasurableAtFilter hwExt.continuousAt
    have hd_sub := ((hasDerivAt_const ξ (H 1)).sub hW_d).congr_deriv (zero_sub (wExt ξ))
    refine hd_sub.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hξ] with x (hx : 0 < x)
    have hHx := hH_eq_H1 x hx; dsimp [g, H] at hHx ⊢; linarith
  set y₀ : ℝ := wExt ξ
  set D : ℝ := deriv example1RightFlux y₀
  set S : ℝ → ℝ := fun y ↦
    if y = y₀ then D else (y - y₀)⁻¹ * (example1RightFlux y - example1RightFlux y₀)
  have hS_tendsto : Tendsto S (𝓝 y₀) (𝓝 D) := by
    have hSy₀ : S y₀ = D := ite_eq_left rfl
    rw [← hSy₀]
    change ContinuousAt S y₀
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, hSy₀]
    have hd_slope := hasDerivAt_iff_tendsto_slope.mp
      ((hasDerivAt_example1RightFlux y₀).congr_deriv (hasDerivAt_example1RightFlux y₀).deriv.symm)
    refine hd_slope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ y₀)
    simp [S, slope_def_module, smul_eq_mul, ite_eq_right hy]
  have hS_ident : ∀ y : ℝ, example1RightFlux y - example1RightFlux y₀ = S y * (y - y₀) := fun y ↦ by
    dsimp [S]; by_cases hy : y = y₀
    · rw [ite_eq_left hy, hy, sub_self, sub_self, mul_zero]
    · rw [ite_eq_right hy]; field_simp [sub_ne_zero.mpr hy]
  have hg_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (ξ + h) - g ξ)) (𝓝[≠] 0) (𝓝 (-y₀)) := by
    simpa [smul_eq_mul, y₀] using hasDerivAt_iff_tendsto_slope_zero.mp hg_deriv
  have hw_nhds : Tendsto (fun h : ℝ ↦ wExt (ξ + h)) (𝓝[≠] 0) (𝓝 y₀) := by
    have hc : Tendsto (fun h : ℝ ↦ wExt (ξ + h)) (𝓝 0) (𝓝 (wExt (ξ + 0))) :=
      (hwExt.comp ((continuous_const (y := ξ)).add continuous_id)).tendsto 0
    rw [add_zero] at hc
    exact tendsto_nhdsWithin_of_tendsto_nhds hc
  have hprod_zero : Tendsto (fun h : ℝ ↦ (S (wExt (ξ + h)) - ξ) * (h⁻¹ * (wExt (ξ + h) - y₀)))
      (𝓝[≠] 0) (𝓝 0) := by
    have hsum : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (ξ + h) - g ξ) + wExt (ξ + h))
        (𝓝[≠] 0) (𝓝 0) := by simpa using hg_slope.add hw_nhds
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    dsimp only [g, y₀]
    have hdiff := hS_ident (wExt (ξ + h)); dsimp only [y₀] at hdiff
    rw [show example1RightFlux (wExt (ξ + h)) - (ξ + h) * wExt (ξ + h) -
        (example1RightFlux (wExt ξ) - ξ * wExt ξ) =
        (example1RightFlux (wExt (ξ + h)) - example1RightFlux (wExt ξ) -
          ξ * (wExt (ξ + h) - wExt ξ)) - h * wExt (ξ + h) by ring, hdiff]
    field_simp [hh]; ring
  have hS_sub : Tendsto (fun h : ℝ ↦ S (wExt (ξ + h)) - ξ) (𝓝[≠] 0) (𝓝 (D - ξ)) :=
    (hS_tendsto.comp hw_nhds).sub tendsto_const_nhds
  have hslope_zero : Tendsto (fun h : ℝ ↦ h⁻¹ * (wExt (ξ + h) - wExt ξ)) (𝓝[≠] 0) (𝓝 0) := by
    have hdiv := hprod_zero.div hS_sub (sub_ne_zero.mpr hne); rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hS_sub.eventually_ne (sub_ne_zero.mpr hne)] with h hh_ne
    exact mul_div_cancel_left₀ _ hh_ne
  exact hasDerivAt_iff_tendsto_slope_zero.mpr (by simpa [smul_eq_mul] using hslope_zero)

/-- Inflection-point obstruction for `example1LeftFlux` and `example1RightFlux`
($f_r(u) = -(1 + 2 u^2) / (1 + u^2)$, $\theta_r = 0$, $u_r = -2 < 0$): no continuous self-similar
profile $w$ on $(0, \infty)$ with $\lim_{\xi \to 0^+} w(\xi) = 0$ and
$\lim_{\xi \to +\infty} w(\xi) = -2$ solves $\partial_t(w(x / t)) + \partial_x f(x, w(x / t)) = 0$
in $\mathcal{D}'((0, \infty) \times (0, \infty))$. -/
theorem not_exists_centered_forwardRarefaction_example1_neg_two :
    ¬ ∃ w : ℝ → ℝ, ContinuousOn w (Set.Ioi 0) ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧
      Tendsto w atTop (𝓝 (-2)) ∧
      conservationResidual firstQuadrant example1LeftFlux example1RightFlux
        (fun p ↦ w (p.1 / p.2)) = 0 := by
  rintro ⟨w, hw_cont, hw_zero, hw_top, hres⟩
  set wExt : ℝ → ℝ := fun ξ ↦ if 0 < ξ then w ξ else 0
  have hwExt_eq : ∀ {ξ : ℝ}, 0 < ξ → wExt ξ = w ξ := fun hξ ↦ ite_eq_left hξ
  have hwExt_cont : Continuous wExt := by
    rw [continuous_iff_continuousAt]; intro ξ
    rcases lt_trichotomy ξ 0 with hlt | rfl | hgt
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [Iio_mem_nhds hlt] with x (hx : x < 0)
      exact (ite_eq_right (not_lt.mpr hx.le)).symm
    · rw [ContinuousAt, show wExt 0 = 0 from ite_eq_right (lt_irrefl 0), Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hw_zero ε hε
      filter_upwards [Metric.ball_mem_nhds 0 hδ_pos] with x hx
      by_cases hx_pos : 0 < x
      · rw [hwExt_eq hx_pos]; exact hδ hx_pos hx
      · rw [show wExt x = 0 from ite_eq_right hx_pos, dist_self]; exact hε
    · refine (hw_cont.continuousAt (Ioi_mem_nhds hgt)).congr ?_
      filter_upwards [Ioi_mem_nhds hgt] with x (hx : 0 < x); exact (hwExt_eq hx).symm
  have hres_ext : conservationResidual firstQuadrant example1LeftFlux example1RightFlux
      (fun p ↦ wExt (p.1 / p.2)) = 0 := by
    have heq_on : EqOn (fun p : ℝ × ℝ ↦ wExt (p.1 / p.2)) (fun p ↦ w (p.1 / p.2))
        firstQuadrant := fun p hp ↦ hwExt_eq (div_pos hp.1 hp.2)
    have hfu_eq_on : EqOn
        (fun p : ℝ × ℝ ↦ twoFlux example1LeftFlux example1RightFlux p.1 (wExt (p.1 / p.2)))
        (fun p ↦ twoFlux example1LeftFlux example1RightFlux p.1 (w (p.1 / p.2)))
        firstQuadrant := fun p hp ↦ congrArg (twoFlux example1LeftFlux example1RightFlux p.1)
          (heq_on hp)
    have hu_cont1 : ContinuousOn (fun p : ℝ × ℝ ↦ wExt (p.1 / p.2)) firstQuadrant :=
      hwExt_cont.continuousOn.comp (continuousOn_fst.div continuousOn_snd fun _ hp ↦ hp.2.ne')
        (mapsTo_univ _ _)
    have hfu_cont1 : ContinuousOn
        (fun p : ℝ × ℝ ↦ twoFlux example1LeftFlux example1RightFlux p.1 (wExt (p.1 / p.2)))
        firstQuadrant :=
      (contDiff_example1RightFlux.continuous.continuousOn.comp hu_cont1 (mapsTo_univ _ _)).congr
        fun (p : ℝ × ℝ) hp ↦ twoFlux_of_ge hp.1.le
    have hu_loc1 := locallyIntegrableOn_of_contOn hu_cont1
    have hu_loc2 := locallyIntegrableOn_of_contOn (hu_cont1.congr heq_on.symm)
    have hfu_loc1 := locallyIntegrableOn_of_contOn hfu_cont1
    have hfu_loc2 := locallyIntegrableOn_of_contOn (hfu_cont1.congr hfu_eq_on.symm)
    rw [← hres]; ext φ
    rw [conservationResidual_apply hu_loc1 hfu_loc1 φ,
      conservationResidual_apply hu_loc2 hfu_loc2 φ]
    set φ_t : TestFunction firstQuadrant ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((0 : ℝ), (1 : ℝ)) φ
    set φ_x : TestFunction firstQuadrant ℝ ⊤ := TestFunction.lineDerivCLM ℝ ((1 : ℝ), (0 : ℝ)) φ
    have hc1 : (∫ p : ℝ × ℝ, φ_t p * wExt (p.1 / p.2)) = ∫ p : ℝ × ℝ, φ_t p * w (p.1 / p.2) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by
        by_cases hp : p ∈ (firstQuadrant : Set (ℝ × ℝ))
        · exact congrArg (φ_t p * ·) (heq_on hp)
        · simp [φ_t.zero_on_compl hp])
    have hc2 : (∫ p : ℝ × ℝ,
        φ_x p * twoFlux example1LeftFlux example1RightFlux p.1 (wExt (p.1 / p.2))) =
        ∫ p : ℝ × ℝ, φ_x p * twoFlux example1LeftFlux example1RightFlux p.1 (w (p.1 / p.2)) :=
      integral_congr_ae (ae_of_all _ fun p ↦ by
        by_cases hp : p ∈ (firstQuadrant : Set (ℝ × ℝ))
        · exact congrArg (φ_x p * ·) (hfu_eq_on hp)
        · simp [φ_x.zero_on_compl hp])
    rw [hc1, hc2]
  obtain ⟨a, ha_pos, ha_gt⟩ : ∃ a : ℝ, 0 < a ∧ -1 / 2 < wExt a := by
    obtain ⟨a, ha_gt, ha_pos⟩ :=
      ((hw_zero.eventually (Ioi_mem_nhds (by norm_num : (-1 / 2 : ℝ) < 0))).and
        self_mem_nhdsWithin).exists
    exact ⟨a, ha_pos, by rwa [hwExt_eq ha_pos]⟩
  obtain ⟨b, hab, hb_lt⟩ : ∃ b : ℝ, a < b ∧ wExt b < -3 / 2 := by
    obtain ⟨b, hb_lt, hb_gt⟩ :=
      ((hw_top.eventually (Iio_mem_nhds (by norm_num : (-2 : ℝ) < -3 / 2))).and
        (eventually_gt_atTop a)).exists
    exact ⟨b, hb_gt, by rwa [hwExt_eq (ha_pos.trans hb_gt)]⟩
  set S₁ : Set ℝ := {ξ ∈ Icc a b | wExt ξ = -1}
  have hS₁_closed : IsClosed S₁ := isClosed_Icc.inter (isClosed_singleton.preimage hwExt_cont)
  have hS₁_bdd : BddAbove S₁ := ⟨b, fun _ hx ↦ hx.1.2⟩
  have hS₁_ne : S₁.Nonempty := by
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hab.le hwExt_cont.continuousOn
      (show (-1 : ℝ) ∈ Icc (wExt b) (wExt a) from ⟨by linarith, by linarith⟩)
    exact ⟨x, hx_mem, hx_eq⟩
  set ξ₁ : ℝ := sSup S₁
  have hξ₁_mem : ξ₁ ∈ S₁ := hS₁_closed.csSup_mem hS₁_ne hS₁_bdd
  have hξ₁_lt_b : ξ₁ < b := lt_of_le_of_ne hξ₁_mem.1.2 fun heq ↦ by
    rw [heq] at hξ₁_mem; linarith [hξ₁_mem.2, hb_lt]
  set S₂ : Set ℝ := {ξ ∈ Icc ξ₁ b | wExt ξ = -3 / 2}
  have hS₂_closed : IsClosed S₂ := isClosed_Icc.inter (isClosed_singleton.preimage hwExt_cont)
  have hS₂_bdd : BddBelow S₂ := ⟨ξ₁, fun _ hx ↦ hx.1.1⟩
  have hS₂_ne : S₂.Nonempty := by
    obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc' hξ₁_lt_b.le hwExt_cont.continuousOn
      (show (-3 / 2 : ℝ) ∈ Icc (wExt b) (wExt ξ₁) from ⟨by linarith, by linarith [hξ₁_mem.2]⟩)
    exact ⟨x, hx_mem, hx_eq⟩
  set ξ₂ : ℝ := sInf S₂
  have hξ₂_mem : ξ₂ ∈ S₂ := hS₂_closed.csInf_mem hS₂_ne hS₂_bdd
  have hξ₁_lt_ξ₂ : ξ₁ < ξ₂ := lt_of_le_of_ne hξ₂_mem.1.1 fun heq ↦ by
    rw [← heq] at hξ₂_mem; linarith [hξ₁_mem.2, hξ₂_mem.2]
  set Φ : ℝ → ℝ := fun ξ ↦ deriv example1RightFlux (wExt ξ) - ξ
  have hΦ_cont : Continuous Φ :=
    ((contDiff_example1RightFlux.continuous_deriv le_rfl).comp hwExt_cont).sub continuous_id
  rcases lt_or_ge ξ₁ (2 / 5 : ℝ) with hξ₁_small | hξ₁_large
  · have hΦ₁_pos : 0 < Φ ξ₁ := by
      dsimp [Φ]; rw [hξ₁_mem.2, (hasDerivAt_example1RightFlux (-1)).deriv]; norm_num; linarith
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (hΦ_cont.continuousAt.eventually (Ioi_mem_nhds hΦ₁_pos))
    set δ : ℝ := min (r / 2) ((b - ξ₁) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hξ₁_lt_b))
    have hd_zero : ∀ x ∈ Ioo ξ₁ (ξ₁ + δ), HasDerivAt wExt 0 x := fun x hx ↦ by
      have hx_pos : 0 < x := (ha_pos.trans_le hξ₁_mem.1.1).trans hx.1
      have hdist : dist x ξ₁ < r := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
        linarith [hx.2, min_le_left (r / 2) ((b - ξ₁) / 2)]
      exact hasDerivAt_zero_of_rarefaction_noncharacteristic hwExt_cont hres_ext hx_pos
        (sub_ne_zero.mp (hr hdist).ne')
    obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope wExt (fun _ ↦ (0 : ℝ))
      (by linarith : ξ₁ < ξ₁ + δ) hwExt_cont.continuousOn hd_zero
    have hw_eq : wExt (ξ₁ + δ) = -1 := by
      linarith [(div_eq_zero_iff.mp hc_eq.symm).resolve_right (by linarith), hξ₁_mem.2]
    have hmem_S₁ : ξ₁ + δ ∈ S₁ :=
      ⟨⟨by linarith [hξ₁_mem.1.1],
        by linarith [min_le_right (r / 2) ((b - ξ₁) / 2), hξ₁_lt_b]⟩, hw_eq⟩
    linarith [le_csSup hS₁_bdd hmem_S₁]
  · have hΦ₂_neg : Φ ξ₂ < 0 := by
      dsimp [Φ]; rw [hξ₂_mem.2, (hasDerivAt_example1RightFlux (-3 / 2)).deriv]; norm_num; linarith
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp
      (hΦ_cont.continuousAt.eventually (Iio_mem_nhds hΦ₂_neg))
    set δ : ℝ := min (r / 2) ((ξ₂ - ξ₁) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (half_pos (sub_pos.mpr hξ₁_lt_ξ₂))
    have hd_zero : ∀ x ∈ Ioo (ξ₂ - δ) ξ₂, HasDerivAt wExt 0 x := fun x hx ↦ by
      have hx_pos : 0 < x := by
        linarith [ha_pos, hξ₁_mem.1.1, hx.1, min_le_right (r / 2) ((ξ₂ - ξ₁) / 2)]
      have hdist : dist x ξ₂ < r := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
        linarith [hx.1, min_le_left (r / 2) ((ξ₂ - ξ₁) / 2)]
      exact hasDerivAt_zero_of_rarefaction_noncharacteristic hwExt_cont hres_ext hx_pos
        (sub_ne_zero.mp (hr hdist).ne)
    obtain ⟨_, _, hc_eq⟩ := exists_hasDerivAt_eq_slope wExt (fun _ ↦ (0 : ℝ))
      (by linarith : ξ₂ - δ < ξ₂) hwExt_cont.continuousOn hd_zero
    have hw_eq : wExt (ξ₂ - δ) = -3 / 2 := by
      linarith [(div_eq_zero_iff.mp hc_eq.symm).resolve_right (by linarith), hξ₂_mem.2]
    have hmem_S₂ : ξ₂ - δ ∈ S₂ :=
      ⟨⟨by linarith [min_le_right (r / 2) ((ξ₂ - ξ₁) / 2), hξ₁_lt_ξ₂],
        by linarith [hξ₂_mem.1.2]⟩, hw_eq⟩
    linarith [csInf_le hS₂_bdd hmem_S₂]

/-- Combined verification for the non-overcompressive forward-rarefaction regime on
`(example1LeftFlux, example1RightFlux)` with $(u_l, u_r) = (1, -2)$: uniform convex-concave flux
separation holds with $u_l \ge \theta_l = 0$ and $u_r = -2 < 0 = \theta_r$, yet no continuous
centered forward rarefaction wave connects $\theta_r = 0$ to $u_r = -2$ on `firstQuadrant`. -/
theorem errata4_subcase_ii_rarefaction_counterexample :
    IsUniformlySeparatedFluxPair example1LeftFlux example1RightFlux ∧
      convexFluxMin example1LeftFlux = 0 ∧
      concaveFluxMax example1RightFlux = 0 ∧
      convexFluxMin example1LeftFlux ≤ 1 ∧
      (-2 : ℝ) < concaveFluxMax example1RightFlux ∧
      ¬ ∃ w : ℝ → ℝ, ContinuousOn w (Set.Ioi 0) ∧ Tendsto w (𝓝[>] 0) (𝓝 0) ∧
        Tendsto w atTop (𝓝 (-2)) ∧
        conservationResidual firstQuadrant example1LeftFlux example1RightFlux
          (fun p ↦ w (p.1 / p.2)) = 0 :=
  ⟨example1_deltaShockWave.1, convexFluxMin_example1LeftFlux, concaveFluxMax_example1RightFlux,
    by rw [convexFluxMin_example1LeftFlux]; norm_num,
    by rw [concaveFluxMax_example1RightFlux]; norm_num,
    not_exists_centered_forwardRarefaction_example1_neg_two⟩

end Papers.arxiv_2105_14297
end
