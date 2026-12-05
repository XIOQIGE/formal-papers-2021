module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuguang Gao, Khaled Alshehri, John R.
   Birge, "On Efficient Aggregation of Distributed Energy Resources", arXiv:2103.14254,
   https://arxiv.org/abs/2103.14254. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_14254.Assumptions
public import Papers.arxiv_2103_14254.DirectModel
public import Papers.arxiv_2103_14254.EfficientModel
public import Mathlib.Data.Matrix.Mul

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Verified Source Discrepancy Counterexamples

Constructs concrete Lean 4 counterexamples on genuine participant utility and generator cost
carriers (`IsProsumerUtility`, `IsGeneratorCost`, strict box feasibility, and positive line
capacities) for the three verified statement discrepancies in *On Efficient Aggregation of
Distributed Energy Resources* (`arXiv:2103.14254`,
`{direct_model,efficient_model,appendix}.tex`):

1. **Unstated price positivity (`lem:prosdirect`, `lem:geneopt`, `lem:prosopt`, `lem:aggopt`,
   `prop:equi`)**: Using explicit square-root utility and cost functions on `[0, 1]` with
   `C = 1 / 2`, nonpositive wholesale or marginal prices (`lam = -1`, `p = 0`, `p = -1`) admit
   no interior or one-sided derivative root, and optimal single-agent responses occur at the lower
   box boundary (`C - Z` or `yLo`) or zero prosumer sale (`x = 0`).
2. **Network congestion boundary behavior and negative nodal price (`prop:compeq`,
   `appendix.tex` line 26, `prop:equi1`)**: On a 3-node, 1-line network satisfying every standing
   assumption including `IsDirectDispatchStrictBoxFeasible`, transmission congestion forces the
   unique direct and aggregated optimal dispatches onto the lower box boundaries at node 2
   (`wStar 2 0 = C 2 0 - Z`, `yStar 2 0 = yLo 2 0`) and forces every KKT multiplier tuple to have
   `lam 2 = -1 < 0`, so no derivative of `u 2 0` or `c 2 0` matches `lam 2`.

3. **Plain feasibility vs. strict box feasibility (`assum:exist`, `assum:exist1`,
   `prop:compeq`, `appendix.tex` line 26, `prop:equi1`)**: Plain dispatch feasibility alone
   permits 1-node uncongested singleton feasible sets sitting on either lower box boundaries
   (`erratum_boundary_lower_singleton`, forcing `w* = C - Z`, `y* = yLo`, and `lam 0 ≤ 0`) or
   upper box boundaries (`erratum_boundary_upper_singleton`, forcing `w* = C` with infinite
   right-hand marginal utility so no concave supergradient, finite derivative, or KKT tuple
   exists).

## Main declarations

- `Papers.arxiv_2103_14254.erratum_directProsumer_nonpos`
- `Papers.arxiv_2103_14254.erratum_directGenerator_nonpos`
- `Papers.arxiv_2103_14254.erratum_aggProsumer_p_nonpos`
- `Papers.arxiv_2103_14254.erratum_aggProsumer_lam_nonpos`
- `Papers.arxiv_2103_14254.erratum_congestion_counterexample`
- `Papers.arxiv_2103_14254.erratum_boundary_lower_singleton`
- `Papers.arxiv_2103_14254.erratum_boundary_upper_singleton`

## Source correspondence

- ``, ``: `erratum_directProsumer_nonpos`
- ``, ``: `erratum_directGenerator_nonpos`
- ``, ``, ``:
  `erratum_aggProsumer_p_nonpos`, `erratum_aggProsumer_lam_nonpos`
- ``, `appendix.tex` line 26, ``:
  `erratum_congestion_counterexample`
- ``, ``, ``, `appendix.tex` line 26,
  ``: `erratum_boundary_lower_singleton`, `erratum_boundary_upper_singleton`

## Formalization Notes

All seven theorems in this module are formal counterexamples on genuine carriers demonstrating
the need for explicit positive-price hypotheses (`0 < lam`, `0 < p`), strict box feasibility
(`IsDirectDispatchStrictBoxFeasible`), and uncongested-network or KKT boundary-multiplier
accounting in the single-agent and competitive-equilibrium results.
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators

namespace Papers.arxiv_2103_14254

/-! ### Private Square-Root Utility and Cost Helpers -/

section SqrtHelpers

private noncomputable def erratumSqrtUtility (Z z : ℝ) : ℝ :=
  2 * Real.sqrt z - z / Real.sqrt Z

private noncomputable def erratumSqrtGenCost (yLo yHi y : ℝ) : ℝ :=
  Real.sqrt (yHi - yLo) - erratumSqrtUtility (yHi - yLo) (yHi - y)

private lemma hasDerivAt_erratumSqrtUtility {Z z : ℝ} (hZ : 0 < Z) (hz : z ≠ 0) :
    HasDerivAt (erratumSqrtUtility Z) (1 / Real.sqrt z - 1 / Real.sqrt Z) z := by
  have h1 : HasDerivAt (fun t ↦ 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt z))) z :=
    (Real.hasDerivAt_sqrt hz).const_mul 2
  have h2 : HasDerivAt (fun t ↦ t / Real.sqrt Z) (1 / Real.sqrt Z) z :=
    (hasDerivAt_id z).div_const (Real.sqrt Z)
  have h_eq : 2 * (1 / (2 * Real.sqrt z)) - 1 / Real.sqrt Z =
      1 / Real.sqrt z - 1 / Real.sqrt Z := by
    have hsqrt_ne : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.2 hZ).ne'
    rcases eq_or_ne (Real.sqrt z) 0 with hs | hs
    · simp [hs]
    · field_simp
  exact h_eq ▸ h1.sub h2

private lemma deriv_erratumSqrtUtility {Z z : ℝ} (hZ : 0 < Z) (hz : z ≠ 0) :
    deriv (erratumSqrtUtility Z) z = 1 / Real.sqrt z - 1 / Real.sqrt Z :=
  (hasDerivAt_erratumSqrtUtility hZ hz).deriv

private lemma deriv_smul_erratumSqrtUtility {a Z z : ℝ} (hZ : 0 < Z) (hz : z ≠ 0) :
    deriv (a • erratumSqrtUtility Z) z = a * (1 / Real.sqrt z - 1 / Real.sqrt Z) := by
  have hd : HasDerivAt (fun t ↦ a * erratumSqrtUtility Z t)
      (a * (1 / Real.sqrt z - 1 / Real.sqrt Z)) z :=
    (hasDerivAt_erratumSqrtUtility hZ hz).const_mul a
  exact hd.deriv

private lemma isProsumerUtility_erratumSqrtUtility {Z : ℝ} (hZ : 0 < Z) :
    IsProsumerUtility Z (erratumSqrtUtility Z) := by
  rw [isProsumerUtility_iff]
  have hcont : Continuous (erratumSqrtUtility Z) :=
    (continuous_const.mul Real.continuous_sqrt).sub (continuous_id.div_const _)
  have hderiv : ∀ z ∈ Ioo 0 Z,
      HasDerivAt (erratumSqrtUtility Z) (1 / Real.sqrt z - 1 / Real.sqrt Z) z := fun z hz ↦
    hasDerivAt_erratumSqrtUtility hZ hz.1.ne'
  have hdiff : DifferentiableOn ℝ (erratumSqrtUtility Z) (Ioo 0 Z) := fun z hz ↦
    (hderiv z hz).differentiableAt.differentiableWithinAt
  have hanti : StrictAntiOn (deriv (erratumSqrtUtility Z)) (Ioo 0 Z) := by
    intro x hx y hy hxy
    rw [deriv_erratumSqrtUtility hZ hx.1.ne', deriv_erratumSqrtUtility hZ hy.1.ne']
    have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.2 hx.1
    have hsq_lt : Real.sqrt x < Real.sqrt y := Real.sqrt_lt_sqrt hx.1.le hxy
    linarith [one_div_lt_one_div_of_lt hsq_pos hsq_lt]
  have hmono : MonotoneOn (erratumSqrtUtility Z) (Icc 0 Z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 Z) hcont.continuousOn ?_ ?_
    · rwa [interior_Icc]
    · intro z hz
      rw [interior_Icc] at hz
      rw [deriv_erratumSqrtUtility hZ hz.1.ne']
      have hsq_pos : 0 < Real.sqrt z := Real.sqrt_pos.2 hz.1
      have hsq_lt : Real.sqrt z < Real.sqrt Z := Real.sqrt_lt_sqrt hz.1.le hz.2
      linarith [one_div_lt_one_div_of_lt hsq_pos hsq_lt]
  have hconc : StrictConcaveOn ℝ (Icc 0 Z) (erratumSqrtUtility Z) :=
    StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc 0 Z) hcont.continuousOn
      (by rwa [interior_Icc])
  have htend0 : Tendsto (deriv (erratumSqrtUtility Z)) (𝓝[>] 0) atTop := by
    have heq : deriv (erratumSqrtUtility Z) =ᶠ[𝓝[>] 0]
        fun z ↦ (Real.sqrt z)⁻¹ - (Real.sqrt Z)⁻¹ := by
      filter_upwards [Ioo_mem_nhdsGT hZ] with z hz
      rw [deriv_erratumSqrtUtility hZ hz.1.ne', one_div, one_div]
    rw [tendsto_congr' heq]
    have hsqrt_gt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hlim : Tendsto Real.sqrt (𝓝 (0 : ℝ)) (𝓝 (Real.sqrt 0)) :=
          Real.continuous_sqrt.continuousAt.tendsto
        rw [Real.sqrt_zero] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun _ hz ↦ Real.sqrt_pos.2 hz
    exact (tendsto_inv_nhdsGT_zero.comp hsqrt_gt).atTop_add tendsto_const_nhds
  have htendZ : Tendsto (deriv (erratumSqrtUtility Z)) (𝓝[<] Z) (𝓝 0) := by
    have heq : deriv (erratumSqrtUtility Z) =ᶠ[𝓝[<] Z]
        fun z ↦ 1 / Real.sqrt z - 1 / Real.sqrt Z := by
      filter_upwards [Ioo_mem_nhdsLT hZ] with z hz
      exact deriv_erratumSqrtUtility hZ hz.1.ne'
    rw [tendsto_congr' heq]
    have hcontAt : ContinuousAt (fun z ↦ 1 / Real.sqrt z - 1 / Real.sqrt Z) Z := by
      have hsq_ne : Real.sqrt Z ≠ 0 := (Real.sqrt_pos.2 hZ).ne'
      exact ((continuousAt_const.div Real.continuous_sqrt.continuousAt hsq_ne).sub
        continuousAt_const)
    have hval : 1 / Real.sqrt Z - 1 / Real.sqrt Z = 0 := sub_self _
    simpa [hval] using hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  exact ⟨hZ, hmono, hconc, hcont.continuousOn, hdiff, htend0, htendZ⟩

private lemma hasDerivAt_erratumSqrtGenCost {yLo yHi y : ℝ} (h : yLo < yHi) (hy : y < yHi) :
    HasDerivAt (erratumSqrtGenCost yLo yHi)
      (1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) y := by
  have hsub : HasDerivAt (fun t ↦ yHi - t) (-1) y := by
    simpa using (hasDerivAt_id y).const_sub yHi
  have hutil := hasDerivAt_erratumSqrtUtility (sub_pos.2 h) (sub_pos.2 hy).ne'
  have hcomp := hutil.comp y hsub
  have hneg : HasDerivAt (erratumSqrtGenCost yLo yHi)
      (0 - (1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) * -1) y :=
    (hasDerivAt_const y (Real.sqrt (yHi - yLo))).sub hcomp
  convert hneg using 1
  ring

private lemma deriv_erratumSqrtGenCost {yLo yHi y : ℝ} (h : yLo < yHi) (hy : y < yHi) :
    deriv (erratumSqrtGenCost yLo yHi) y =
      1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo) :=
  (hasDerivAt_erratumSqrtGenCost h hy).deriv

private lemma deriv_smul_erratumSqrtGenCost {a yLo yHi y : ℝ} (h : yLo < yHi) (hy : y < yHi) :
    deriv (a • erratumSqrtGenCost yLo yHi) y =
      a * (1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) := by
  have hd : HasDerivAt (fun t ↦ a * erratumSqrtGenCost yLo yHi t)
      (a * (1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo))) y :=
    (hasDerivAt_erratumSqrtGenCost h hy).const_mul a
  exact hd.deriv

private lemma isGeneratorCost_erratumSqrtGenCost {yLo yHi : ℝ} (h : yLo < yHi) :
    IsGeneratorCost yLo yHi (erratumSqrtGenCost yLo yHi) := by
  have hu := isProsumerUtility_erratumSqrtUtility (sub_pos.2 h)
  rw [isGeneratorCost_iff]
  have hcont : Continuous (erratumSqrtGenCost yLo yHi) := by
    refine continuous_const.sub ?_
    exact ((continuous_const.mul (continuous_const.sub continuous_id).sqrt).sub
      ((continuous_const.sub continuous_id).div_const _))
  have hderiv : ∀ y ∈ Ioo yLo yHi,
      HasDerivAt (erratumSqrtGenCost yLo yHi)
        (1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo)) y := fun y hy ↦
    hasDerivAt_erratumSqrtGenCost h hy.2
  have hdiff : DifferentiableOn ℝ (erratumSqrtGenCost yLo yHi) (Ioo yLo yHi) := fun y hy ↦
    (hderiv y hy).differentiableAt.differentiableWithinAt
  have hmono : MonotoneOn (erratumSqrtGenCost yLo yHi) (Icc yLo yHi) := by
    intro y₁ hy₁ y₂ hy₂ hle
    have h1 : yHi - y₂ ∈ Icc 0 (yHi - yLo) := ⟨by linarith [hy₂.2], by linarith [hy₂.1]⟩
    have h2 : yHi - y₁ ∈ Icc 0 (yHi - yLo) := ⟨by linarith [hy₁.2], by linarith [hy₁.1]⟩
    have hu_le := hu.monotoneOn h1 h2 (by linarith)
    dsimp only [erratumSqrtGenCost]
    linarith
  have hstrict : StrictMonoOn (deriv (erratumSqrtGenCost yLo yHi)) (Ioo yLo yHi) := by
    intro x hx y hy hxy
    rw [deriv_erratumSqrtGenCost h hx.2, deriv_erratumSqrtGenCost h hy.2]
    have hsq_pos : 0 < Real.sqrt (yHi - y) := Real.sqrt_pos.2 (sub_pos.2 hy.2)
    have hsq_lt : Real.sqrt (yHi - y) < Real.sqrt (yHi - x) :=
      Real.sqrt_lt_sqrt (sub_pos.2 hy.2).le (by linarith)
    linarith [one_div_lt_one_div_of_lt hsq_pos hsq_lt]
  have hconv : StrictConvexOn ℝ (Icc yLo yHi) (erratumSqrtGenCost yLo yHi) :=
    StrictMonoOn.strictConvexOn_of_deriv (convex_Icc yLo yHi) hcont.continuousOn
      (by rwa [interior_Icc])
  have htend0 : Tendsto (deriv (erratumSqrtGenCost yLo yHi)) (𝓝[>] yLo) (𝓝 0) := by
    have heq : deriv (erratumSqrtGenCost yLo yHi) =ᶠ[𝓝[>] yLo]
        fun y ↦ 1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo) := by
      filter_upwards [Ioo_mem_nhdsGT h] with y hy
      exact deriv_erratumSqrtGenCost h hy.2
    rw [tendsto_congr' heq]
    have hcontAt : ContinuousAt (fun y ↦ 1 / Real.sqrt (yHi - y) - 1 / Real.sqrt (yHi - yLo))
        yLo := by
      have hsq_ne : Real.sqrt (yHi - yLo) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 h)).ne'
      exact ((continuousAt_const.div
        (continuousAt_const.sub continuousAt_id).sqrt hsq_ne).sub continuousAt_const)
    have hval : 1 / Real.sqrt (yHi - yLo) - 1 / Real.sqrt (yHi - yLo) = 0 := sub_self _
    simpa [hval] using hcontAt.tendsto.mono_left nhdsWithin_le_nhds
  have htendHi : Tendsto (deriv (erratumSqrtGenCost yLo yHi)) (𝓝[<] yHi) atTop := by
    have heq : deriv (erratumSqrtGenCost yLo yHi) =ᶠ[𝓝[<] yHi]
        fun y ↦ (Real.sqrt (yHi - y))⁻¹ - (Real.sqrt (yHi - yLo))⁻¹ := by
      filter_upwards [Ioo_mem_nhdsLT h] with y hy
      rw [deriv_erratumSqrtGenCost h hy.2, one_div, one_div]
    rw [tendsto_congr' heq]
    have hsub_gt : Tendsto (fun y ↦ yHi - y) (𝓝[<] yHi) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hlim : Tendsto (fun y ↦ yHi - y) (𝓝 yHi) (𝓝 (yHi - yHi)) :=
          (continuous_const.sub continuous_id).continuousAt.tendsto
        rw [sub_self] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun _ hy ↦ sub_pos.2 hy
    have hsqrt_gt : Tendsto (fun y ↦ Real.sqrt (yHi - y)) (𝓝[<] yHi) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have hlim : Tendsto (fun y ↦ Real.sqrt (yHi - y)) (𝓝 yHi) (𝓝 (Real.sqrt (yHi - yHi))) :=
          ((continuous_const.sub continuous_id).sqrt).continuousAt.tendsto
        rw [sub_self, Real.sqrt_zero] at hlim
        exact hlim.mono_left nhdsWithin_le_nhds
      · exact eventually_nhdsWithin_of_forall fun _ hy ↦ Real.sqrt_pos.2 (sub_pos.2 hy)
    exact (tendsto_inv_nhdsGT_zero.comp hsqrt_gt).atTop_add tendsto_const_nhds
  exact ⟨h, hmono, hconv, hcont.continuousOn, hdiff, htend0, htendHi⟩

private lemma isProsumerUtility_smul {a Z : ℝ} {u : ℝ → ℝ} (ha : 0 < a)
    (hu : IsProsumerUtility Z u) : IsProsumerUtility Z (a • u) := by
  have hderiv_eq : deriv (a • u) = fun z ↦ a * deriv u z := by
    ext z
    change deriv (fun t ↦ a * u t) z = a * deriv u z
    exact deriv_const_mul_field a
  have hmono : MonotoneOn (a • u) (Icc 0 Z) := fun _ hx _ hy hxy ↦
    mul_le_mul_of_nonneg_left (hu.monotoneOn hx hy hxy) ha.le
  have hconc : StrictConcaveOn ℝ (Icc 0 Z) (a • u) := by
    refine ⟨hu.strictConcaveOn.1, fun x hx y hy hxy b₁ b₂ hb₁ hb₂ hsum ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have hlt := hu.strictConcaveOn.2 hx hy hxy hb₁ hb₂ hsum
    simp only [smul_eq_mul] at hlt
    nlinarith
  rw [isProsumerUtility_iff]
  refine ⟨hu.z_pos, hmono, hconc, continuousOn_const.mul hu.continuousOn,
    hu.differentiableOn.const_mul a, ?_, ?_⟩
  · rw [hderiv_eq]
    exact hu.tendsto_deriv_nhdsGT.const_mul_atTop ha
  · rw [hderiv_eq]
    simpa only [mul_zero] using hu.tendsto_deriv_nhdsLT.const_mul a

private lemma isGeneratorCost_smul {a yLo yHi : ℝ} {c : ℝ → ℝ} (ha : 0 < a)
    (hc : IsGeneratorCost yLo yHi c) : IsGeneratorCost yLo yHi (a • c) := by
  have hderiv_eq : deriv (a • c) = fun y ↦ a * deriv c y := by
    ext y
    change deriv (fun t ↦ a * c t) y = a * deriv c y
    exact deriv_const_mul_field a
  have hmono : MonotoneOn (a • c) (Icc yLo yHi) := fun _ hx _ hy hxy ↦
    mul_le_mul_of_nonneg_left (hc.monotoneOn hx hy hxy) ha.le
  have hconv : StrictConvexOn ℝ (Icc yLo yHi) (a • c) := by
    refine ⟨hc.strictConvexOn.1, fun x hx y hy hxy b₁ b₂ hb₁ hb₂ hsum ↦ ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    have hlt := hc.strictConvexOn.2 hx hy hxy hb₁ hb₂ hsum
    simp only [smul_eq_mul] at hlt
    nlinarith
  rw [isGeneratorCost_iff]
  refine ⟨hc.lt, hmono, hconv, continuousOn_const.mul hc.continuousOn,
    hc.differentiableOn.const_mul a, ?_, ?_⟩
  · rw [hderiv_eq]
    simpa only [mul_zero] using hc.tendsto_deriv_nhdsGT.const_mul a
  · rw [hderiv_eq]
    exact hc.tendsto_deriv_nhdsLT.const_mul_atTop ha

end SqrtHelpers

/-! ### Erratum 1: Unstated Price Positivity in Single-Agent Optimality -/

section NonpositivePriceErrata

/-- Nonpositive-price counterexample for the direct prosumer problem: there exists a valid
prosumer utility `u₀` on `[0, 1]` with `C = 1 / 2 ∈ [0, 1)` such that at `lam = -1`, no point
`z ∈ [0, 1]` admits derivative `-1` within `[0, 1]`, and the unique maximizer of
`directProsumerNetPayoff (1 / 2) (-1) u₀` on `[C - 1, C]` is `-1 / 2 = C - 1`. -/
theorem erratum_directProsumer_nonpos :
    let C : ℝ := 1 / 2
    ∃ u₀ : ℝ → ℝ, IsProsumerUtility 1 u₀ ∧ 0 ≤ C ∧ C < 1 ∧
      (¬ ∃ z ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u₀ (-1) (Icc 0 1) z) ∧
      IsMaxOn (directProsumerNetPayoff C (-1) u₀) (Icc (C - 1) C) (-(1 / 2 : ℝ)) ∧
      (∀ w ∈ Icc (C - 1) C,
        IsMaxOn (directProsumerNetPayoff C (-1) u₀) (Icc (C - 1) C) w ↔
          w = -(1 / 2 : ℝ)) ∧
      (-(1 / 2 : ℝ) = C - 1) := by
  let u₀ : ℝ → ℝ := erratumSqrtUtility 1
  have hu₀ : IsProsumerUtility 1 u₀ := isProsumerUtility_erratumSqrtUtility one_pos
  refine ⟨u₀, hu₀, by norm_num, by norm_num, ?_, ?_, ?_, by norm_num⟩
  · rintro ⟨z, hz, hd⟩
    have hnonneg := hasDerivWithinAt_nonneg_of_isProsumerUtility hu₀ hd hz
    linarith
  · exact (isMaxOn_directProsumerNetPayoff_of_nonpos hu₀ (C := 1 / 2) (by norm_num)
      ⟨by norm_num, by norm_num⟩).2 (by norm_num)
  · intro w hw
    rw [isMaxOn_directProsumerNetPayoff_of_nonpos hu₀ (by norm_num) hw]
    norm_num

/-- Nonpositive-price counterexample for the direct generator problem: there exists a valid
generator cost `c₀` on `[0, 1]` such that at `lam = -1`, no point `y ∈ [0, 1]` admits derivative
`-1` within `[0, 1]`, and the unique maximizer of `directGeneratorPayoff (-1) c₀` on `[0, 1]`
is `0 = yLo`. -/
theorem erratum_directGenerator_nonpos :
    let yLo : ℝ := 0
    let yHi : ℝ := 1
    ∃ c₀ : ℝ → ℝ, IsGeneratorCost yLo yHi c₀ ∧
      (¬ ∃ y ∈ Icc yLo yHi, HasDerivWithinAt c₀ (-1) (Icc yLo yHi) y) ∧
      IsMaxOn (directGeneratorPayoff (-1) c₀) (Icc yLo yHi) 0 ∧
      (∀ y ∈ Icc yLo yHi,
        IsMaxOn (directGeneratorPayoff (-1) c₀) (Icc yLo yHi) y ↔ y = 0) ∧
      ((0 : ℝ) = yLo) := by
  let c₀ : ℝ → ℝ := erratumSqrtGenCost 0 1
  have hc₀ : IsGeneratorCost 0 1 c₀ := isGeneratorCost_erratumSqrtGenCost zero_lt_one
  refine ⟨c₀, hc₀, ?_, ?_, ?_, rfl⟩
  · rintro ⟨y, hy, hd⟩
    have hnonneg := hasDerivWithinAt_nonneg_of_isGeneratorCost hc₀ hd hy
    linarith
  · exact (isMaxOn_directGeneratorPayoff_of_nonpos hc₀ (by norm_num)
      ⟨le_rfl, zero_le_one⟩).2 rfl
  · intro y hy
    exact isMaxOn_directGeneratorPayoff_of_nonpos hc₀ (by norm_num) hy

/-- Nonpositive marginal-price counterexample for the two-part pricing prosumer problem: there
exists a valid prosumer utility `u₀` on `[0, 1]` with `C = 1 / 2 ∈ [0, 1)` such that at
`lam = 1`, `p = 0` has no interior root `z₂ ∈ (0, 1)` of `deriv u₀ z₂ = 0` (and every feasible
maximizer at `P = 0` satisfies `x = 0`), while `p = -1` has no point `z₂ ∈ [0, 1]` with
`HasDerivWithinAt u₀ (-1) (Icc 0 1) z₂`. -/
theorem erratum_aggProsumer_p_nonpos :
    let C : ℝ := 1 / 2
    ∃ u₀ : ℝ → ℝ, IsProsumerUtility 1 u₀ ∧ 0 ≤ C ∧ C < 1 ∧
      (¬ ∃ z₂ ∈ Ioo (0 : ℝ) 1, deriv u₀ z₂ = 0) ∧
      (∀ x d : ℝ, IsAggProsumerFeasible 1 C x d →
        IsMaxOn (fun q : ℝ × ℝ ↦ aggProsumerPayoff C 0 0 1 u₀ q.1 q.2)
          (aggProsumerFeasibleSet 1 C) (x, d) → x = 0) ∧
      (¬ ∃ z₂ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u₀ (-1) (Icc 0 1) z₂) := by
  let u₀ : ℝ → ℝ := erratumSqrtUtility 1
  have hu₀ : IsProsumerUtility 1 u₀ := isProsumerUtility_erratumSqrtUtility one_pos
  refine ⟨u₀, hu₀, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rintro ⟨z₂, hz₂, hdz⟩
    linarith [hu₀.deriv_pos hz₂]
  · intro x d hf hmax
    exact eq_zero_of_isMaxOn_aggProsumerPayoff_of_p_zero hu₀ (by norm_num) (by norm_num)
      one_pos le_rfl hmax hf
  · rintro ⟨z₂, hz₂, hd⟩
    have hnonneg := hasDerivWithinAt_nonneg_of_isProsumerUtility hu₀ hd hz₂
    linarith

/-- Nonpositive wholesale-price counterexample for the two-part pricing prosumer and aggregator
problems: there exists a valid prosumer utility `u₀` on `[0, 1]` with `C = 1 / 2 ∈ [0, 1)` such
that at `lam = -1`, no point `z₁ ∈ [0, 1]` admits derivative `-1` within `[0, 1]`. -/
theorem erratum_aggProsumer_lam_nonpos :
    let C : ℝ := 1 / 2
    ∃ u₀ : ℝ → ℝ, IsProsumerUtility 1 u₀ ∧ 0 ≤ C ∧ C < 1 ∧
      (¬ ∃ z₁ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt u₀ (-1) (Icc 0 1) z₁) ∧
      (¬ ∃ z₁ ∈ Ioo (0 : ℝ) 1, deriv u₀ z₁ = -1) := by
  let u₀ : ℝ → ℝ := erratumSqrtUtility 1
  have hu₀ : IsProsumerUtility 1 u₀ := isProsumerUtility_erratumSqrtUtility one_pos
  refine ⟨u₀, hu₀, by norm_num, by norm_num, ?_, ?_⟩
  · rintro ⟨z₁, hz₁, hd⟩
    have hnonneg := hasDerivWithinAt_nonneg_of_isProsumerUtility hu₀ hd hz₁
    linarith
  · rintro ⟨z₁, hz₁, hdz⟩
    linarith [hu₀.deriv_pos hz₁]

end NonpositivePriceErrata

/-! ### Erratum 2: Network Congestion Counterexample -/

section CongestionErratum

private lemma isDirectDispatchOpt_of_isDirectDispatchKKT
    {Node Line : Type*} [Fintype Node] [Fintype Line]
    {Pros Gen : Node → Type*} [∀ i, Fintype (Pros i)] [∀ i, Fintype (Gen i)]
    {Z : ℝ} {C : ∀ i, Pros i → ℝ} {u : ∀ i, Pros i → ℝ → ℝ}
    {yLo yHi : ∀ i, Gen i → ℝ} {c : ∀ i, Gen i → ℝ → ℝ}
    {B : Matrix Line Node ℝ} {f : Line → ℝ}
    {hStar : Node → ℝ} {wStar : ∀ i, Pros i → ℝ} {yStar : ∀ i, Gen i → ℝ}
    {lam : Node → ℝ} {γ : ℝ} {ν : Line → ℝ}
    {μLo : ∀ i, Pros i → ℝ} {κLo : ∀ i, Gen i → ℝ}
    (hu : ∀ i j, IsProsumerUtility Z (u i j))
    (hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j))
    (hkkt : IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo) :
    IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar := by
  rw [isDirectDispatchKKT_iff] at hkkt
  obtain ⟨hfeas, hw_lt, hy_lt, hν, hlam_eq, hμ, hκ, hstat_u, hstat_c⟩ := hkkt
  rw [isDirectDispatchOpt_iff]
  refine ⟨hfeas, fun h' w' y' hf' ↦ ?_⟩
  rw [isDirectDispatchFeasible_iff] at hfeas hf'
  have hu_bound : ∀ i j,
      u i j (C i j - w' i j) - u i j (C i j - wStar i j) ≤
        -lam i * (w' i j - wStar i j) := fun i j ↦ by
    rcases eq_or_ne (wStar i j) (C i j - Z) with hw_eq | hw_ne
    · have hst := hstat_u i j
      rw [ite_eq_left hw_eq] at hst
      have hz' : C i j - w' i j ∈ Icc 0 Z :=
        ⟨by linarith [(hf'.2.2.2.1 i j).2], by linarith [(hf'.2.2.2.1 i j).1]⟩
      have hzStar : C i j - wStar i j ∈ Icc 0 Z :=
        ⟨by linarith [(hfeas.2.2.2.1 i j).2], by linarith [(hfeas.2.2.2.1 i j).1]⟩
      have hmono := (hu i j).monotoneOn hz' hzStar
        (by linarith [(hf'.2.2.2.1 i j).1, hw_eq])
      have hmul : 0 ≤ -lam i * (w' i j - wStar i j) := by
        rw [← hst, zero_sub, neg_neg]
        exact mul_nonneg (hμ i j).1 (by linarith [(hf'.2.2.2.1 i j).1, hw_eq])
      linarith
    · have hμ0 : μLo i j = 0 :=
        (mul_eq_zero.1 (hμ i j).2).resolve_right (sub_ne_zero.2 hw_ne.symm)
      have hst := hstat_u i j
      rw [ite_eq_right hw_ne, hμ0, sub_zero] at hst
      let zStar : ℝ := C i j - wStar i j
      let z' : ℝ := C i j - w' i j
      have hzStar : zStar ∈ Ioo 0 Z :=
        ⟨sub_pos.2 (hw_lt i j),
          by linarith [lt_of_le_of_ne (hfeas.2.2.2.1 i j).1 hw_ne.symm]⟩
      have hz' : z' ∈ Icc 0 Z :=
        ⟨by linarith [(hf'.2.2.2.1 i j).2], by linarith [(hf'.2.2.2.1 i j).1]⟩
      have hd_u : HasDerivAt (u i j) (lam i) zStar :=
        hst ▸ ((hu i j).differentiableAt hzStar).hasDerivAt
      rcases lt_trichotomy z' zStar with hlt | heq | hgt
      · have hslope := (hu i j).strictConcaveOn.lt_slope_of_hasDerivAt hz'
          (Ioo_subset_Icc_self hzStar) hlt hd_u
        rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hlt)] at hslope
        dsimp only [z', zStar] at hslope
        linarith
      · have hweq : w' i j = wStar i j := by dsimp only [z', zStar] at heq; linarith
        simp [hweq]
      · have hslope := (hu i j).strictConcaveOn.slope_lt_of_hasDerivAt
          (Ioo_subset_Icc_self hzStar) hz' hgt hd_u
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hgt)] at hslope
        dsimp only [z', zStar] at hslope
        linarith
  have hc_bound : ∀ i j,
      -(c i j (y' i j)) - (-(c i j (yStar i j))) ≤
        -lam i * (y' i j - yStar i j) := fun i j ↦ by
    rcases eq_or_ne (yStar i j) (yLo i j) with hy_eq | hy_ne
    · have hst := hstat_c i j
      rw [ite_eq_left hy_eq] at hst
      have hmono := (hc i j).monotoneOn (hfeas.2.2.2.2 i j) (hf'.2.2.2.2 i j)
        (by linarith [(hf'.2.2.2.2 i j).1, hy_eq])
      have hmul : 0 ≤ -lam i * (y' i j - yStar i j) := by
        rw [← hst, zero_sub, neg_neg]
        exact mul_nonneg (hκ i j).1 (by linarith [(hf'.2.2.2.2 i j).1, hy_eq])
      linarith
    · have hκ0 : κLo i j = 0 :=
        (mul_eq_zero.1 (hκ i j).2).resolve_right (sub_ne_zero.2 hy_ne.symm)
      have hst := hstat_c i j
      rw [ite_eq_right hy_ne, hκ0, sub_zero] at hst
      have hyStar : yStar i j ∈ Ioo (yLo i j) (yHi i j) :=
        ⟨lt_of_le_of_ne (hfeas.2.2.2.2 i j).1 hy_ne.symm, hy_lt i j⟩
      have hd_c : HasDerivAt (c i j) (lam i) (yStar i j) :=
        hst ▸ ((hc i j).differentiableAt hyStar).hasDerivAt
      rcases lt_trichotomy (y' i j) (yStar i j) with hlt | heq | hgt
      · have hslope := (hc i j).strictConvexOn.slope_lt_of_hasDerivAt (hf'.2.2.2.2 i j)
          (Ioo_subset_Icc_self hyStar) hlt hd_c
        rw [slope_def_field, div_lt_iff₀ (sub_pos.2 hlt)] at hslope
        linarith
      · simp [heq]
      · have hslope := (hc i j).strictConvexOn.lt_slope_of_hasDerivAt
          (Ioo_subset_Icc_self hyStar) (hf'.2.2.2.2 i j) hgt hd_c
        rw [slope_def_field, lt_div_iff₀ (sub_pos.2 hgt)] at hslope
        linarith
  have hnode : ∀ i,
      ((∑ j, u i j (C i j - w' i j)) - ∑ j, c i j (y' i j)) -
        ((∑ j, u i j (C i j - wStar i j)) - ∑ j, c i j (yStar i j)) ≤
        lam i * (h' i - hStar i) := fun i ↦ by
    have hsu : ∑ j, (u i j (C i j - w' i j) - u i j (C i j - wStar i j)) ≤
        ∑ j, -lam i * (w' i j - wStar i j) :=
      Finset.sum_le_sum fun j _ ↦ hu_bound i j
    have hsc : ∑ j, (-(c i j (y' i j)) - -(c i j (yStar i j))) ≤
        ∑ j, -lam i * (y' i j - yStar i j) :=
      Finset.sum_le_sum fun j _ ↦ hc_bound i j
    simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsu hsc
    have hb₁ := hfeas.1 i
    have hb₂ := hf'.1 i
    have hlin : -lam i * (∑ j, w' i j - ∑ j, wStar i j) +
        -lam i * (∑ j, y' i j - ∑ j, yStar i j) = lam i * (h' i - hStar i) := by
      rw [hb₁, hb₂]; ring
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hnode i
  rw [Finset.sum_sub_distrib, ← socialWelfareB_def, ← socialWelfareB_def] at hsum
  have hdual : ∑ i, lam i * (h' i - hStar i) ≤ 0 := by
    have hexpand : ∑ i, lam i * (h' i - hStar i) =
        γ * (∑ i, h' i - ∑ i, hStar i) +
          ∑ l, ν l * ((B *ᵥ h') l - (B *ᵥ hStar) l) := by
      calc ∑ i, lam i * (h' i - hStar i)
          = ∑ i, (γ * (h' i - hStar i) + ∑ l, ν l * (B l i * (h' i - hStar i))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [hlam_eq i, add_mul, Finset.sum_mul]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ by ring
        _ = γ * (∑ i, h' i - ∑ i, hStar i) +
              ∑ l, ν l * ((B *ᵥ h') l - (B *ᵥ hStar) l) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
              Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [← Finset.mul_sum]
            congr 1
            simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
    rw [hexpand, hf'.2.1, hfeas.2.1, sub_self, mul_zero, zero_add]
    refine Finset.sum_nonpos fun l _ ↦ ?_
    have hcomp := (hν l).2
    have hline_le := mul_nonpos_of_nonneg_of_nonpos (hν l).1 (sub_nonpos.2 (hf'.2.2.1 l))
    linarith
  linarith

private noncomputable def congU (i : Fin 3) (_ : Fin 1) : ℝ → ℝ :=
  if i = 0 then (3 / (1 / Real.sqrt 8 - 1 / Real.sqrt 10)) • erratumSqrtUtility 10
  else if i = 1 then (1 / (1 - 1 / Real.sqrt 10)) • erratumSqrtUtility 10
  else erratumSqrtUtility 10

private noncomputable def congC (i : Fin 3) (_ : Fin 1) : ℝ → ℝ :=
  if i = 0 then (3 / (1 / Real.sqrt 8 - 1 / Real.sqrt 10)) • erratumSqrtGenCost 0 10
  else if i = 1 then (1 / (1 / Real.sqrt 3 - 1 / Real.sqrt 10)) • erratumSqrtGenCost 0 10
  else erratumSqrtGenCost 0 10

private lemma deriv_congU_zero : deriv (congU 0 0) 8 = 3 := by
  have hs0 : 0 < (1 / Real.sqrt 8 - 1 / Real.sqrt 10 : ℝ) := by
    have hpos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have hlt : Real.sqrt 8 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [one_div_lt_one_div_of_lt hpos hlt]
  have hfun : congU 0 0 =
      (3 / (1 / Real.sqrt 8 - 1 / Real.sqrt 10)) • erratumSqrtUtility 10 := by
    simp [congU]
  rw [hfun, deriv_smul_erratumSqrtUtility (by norm_num) (by norm_num)]
  exact div_mul_cancel₀ 3 hs0.ne'

private lemma deriv_congU_one : deriv (congU 1 0) 1 = 1 := by
  have hs1 : 0 < (1 - 1 / Real.sqrt 10 : ℝ) := by
    have hpos : 0 < Real.sqrt 1 := Real.sqrt_pos.2 one_pos
    have hlt : Real.sqrt 1 < Real.sqrt 10 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hinv := one_div_lt_one_div_of_lt hpos hlt
    rw [Real.sqrt_one, div_one] at hinv
    linarith
  have hfun : congU 1 0 = (1 / (1 - 1 / Real.sqrt 10)) • erratumSqrtUtility 10 := by
    simp [congU]
  rw [hfun, deriv_smul_erratumSqrtUtility (by norm_num) one_ne_zero, Real.sqrt_one, div_one]
  exact div_mul_cancel₀ 1 hs1.ne'

private lemma deriv_congC_zero : deriv (congC 0 0) 2 = 3 := by
  have hs0 : 0 < (1 / Real.sqrt 8 - 1 / Real.sqrt 10 : ℝ) := by
    have hpos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have hlt : Real.sqrt 8 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [one_div_lt_one_div_of_lt hpos hlt]
  have hfun : congC 0 0 =
      (3 / (1 / Real.sqrt 8 - 1 / Real.sqrt 10)) • erratumSqrtGenCost 0 10 := by
    simp [congC]
  rw [hfun, deriv_smul_erratumSqrtGenCost (by norm_num) (by norm_num)]
  norm_num only
  exact div_mul_cancel₀ 3 hs0.ne'

private lemma deriv_congC_one : deriv (congC 1 0) 7 = 1 := by
  have hs1 : 0 < (1 / Real.sqrt 3 - 1 / Real.sqrt 10 : ℝ) := by
    have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
    have hlt : Real.sqrt 3 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith [one_div_lt_one_div_of_lt hpos hlt]
  have hfun : congC 1 0 =
      (1 / (1 / Real.sqrt 3 - 1 / Real.sqrt 10)) • erratumSqrtGenCost 0 10 := by
    simp [congC]
  rw [hfun, deriv_smul_erratumSqrtGenCost (by norm_num) (by norm_num)]
  norm_num only
  exact div_mul_cancel₀ 1 hs1.ne'

private lemma isProsumerUtility_congU : ∀ i j, IsProsumerUtility 10 (congU i j) := by
  intro i j
  have hu10 : IsProsumerUtility 10 (erratumSqrtUtility 10) :=
    isProsumerUtility_erratumSqrtUtility (by norm_num)
  fin_cases i
  · have ha : 0 < 3 / (1 / Real.sqrt 8 - 1 / Real.sqrt 10) := by
      have hpos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
      have hlt : Real.sqrt 8 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact div_pos (by norm_num) (by linarith [one_div_lt_one_div_of_lt hpos hlt])
    simpa [congU] using isProsumerUtility_smul ha hu10
  · have ha : 0 < 1 / (1 - 1 / Real.sqrt 10) := by
      have hpos : 0 < Real.sqrt 1 := Real.sqrt_pos.2 one_pos
      have hlt : Real.sqrt 1 < Real.sqrt 10 := Real.sqrt_lt_sqrt zero_le_one (by norm_num)
      have hinv := one_div_lt_one_div_of_lt hpos hlt
      rw [Real.sqrt_one, div_one] at hinv
      exact div_pos one_pos (by linarith)
    simpa [congU] using isProsumerUtility_smul ha hu10
  · simpa [congU] using hu10

private lemma isGeneratorCost_congC : ∀ i j, IsGeneratorCost 0 10 (congC i j) := by
  intro i j
  have hc10 : IsGeneratorCost 0 10 (erratumSqrtGenCost 0 10) :=
    isGeneratorCost_erratumSqrtGenCost (by norm_num)
  fin_cases i
  · have ha : 0 < 3 / (1 / Real.sqrt 8 - 1 / Real.sqrt 10) := by
      have hpos : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
      have hlt : Real.sqrt 8 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact div_pos (by norm_num) (by linarith [one_div_lt_one_div_of_lt hpos hlt])
    simpa [congC] using isGeneratorCost_smul ha hc10
  · have ha : 0 < 1 / (1 / Real.sqrt 3 - 1 / Real.sqrt 10) := by
      have hpos : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
      have hlt : Real.sqrt 3 < Real.sqrt 10 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact div_pos one_pos (by linarith [one_div_lt_one_div_of_lt hpos hlt])
    simpa [congC] using isGeneratorCost_smul ha hc10
  · simpa [congC] using hc10

/-- Network congestion counterexample to boundary-avoidance and positive-price claims for the
benchmark and aggregated economic dispatch models: on a 3-node, 1-line network satisfying all
standing utility, cost, capacity, line-limit, and strict-box-feasibility assumptions, the unique
optimal direct and aggregated dispatches hit the lower box boundaries at node 2 (`wStar 2 0 =
C 2 0 - Z`, `yStar 2 0 = yLo 2 0`) and every KKT multiplier tuple forces `lam 2 = -1 < 0`, so no
derivative of `u 2 0` or `c 2 0` within `[0, Z]` equals `lam 2`. -/
theorem erratum_congestion_counterexample :
    let Z : ℝ := 10
    let C : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 5
    let yLo : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ _ ↦ 0
    let yHi : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ _ ↦ 10
    let B : Matrix (Fin 1) (Fin 3) ℝ :=
      Matrix.of fun _ i ↦ if i = 0 then 1 else if i = 2 then -1 else 0
    let f : Fin 1 → ℝ := fun _ ↦ 1
    let wStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 0 then -8 else if i = 1 then 4 else -5
    let yStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 0 then 2 else if i = 1 then 7 else 0
    let hStar : Fin 3 → ℝ := fun i ↦ if i = 0 then 6 else if i = 1 then -11 else 5
    let xStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i j ↦ max (wStar i j) 0
    let dStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i j ↦ max (-wStar i j) 0
    ∃ (u : ∀ _ : Fin 3, Fin 1 → ℝ → ℝ) (c : ∀ _ : Fin 3, Fin 1 → ℝ → ℝ),
      (∀ i j, IsProsumerUtility Z (u i j)) ∧
      (∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j)) ∧
      (∀ i j, 0 ≤ C i j ∧ C i j < Z) ∧
      (∀ l, 0 < f l) ∧
      IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f ∧
      (IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar ∧
        ∀ h' w' y', IsDirectDispatchOpt Z C u yLo yHi c B f h' w' y' →
          h' = hStar ∧ w' = wStar ∧ y' = yStar) ∧
      IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar ∧
      (∃ lam γ ν μLo κLo,
        IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo) ∧
      (∃ lam γ ν αHi αLo βHi βLo κLo,
        IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
          lam γ ν αHi αLo βHi βLo κLo) ∧
      wStar 2 0 = C 2 0 - Z ∧
      yStar 2 0 = yLo 2 0 ∧
      (∀ lam γ ν μLo κLo,
        IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo →
          lam 2 = -1 ∧ lam 2 < 0 ∧
          (¬ ∃ z ∈ Icc (0 : ℝ) Z, HasDerivWithinAt (u 2 0) (lam 2) (Icc 0 Z) z) ∧
          (¬ ∃ y ∈ Icc (0 : ℝ) Z, HasDerivWithinAt (c 2 0) (lam 2) (Icc 0 Z) y)) ∧
      (∀ lam γ ν αHi αLo βHi βLo κLo,
        IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
          lam γ ν αHi αLo βHi βLo κLo →
          lam 2 = -1 ∧ lam 2 < 0 ∧
          (¬ ∃ z ∈ Icc (0 : ℝ) Z, HasDerivWithinAt (u 2 0) (lam 2) (Icc 0 Z) z) ∧
          (¬ ∃ y ∈ Icc (0 : ℝ) Z, HasDerivWithinAt (c 2 0) (lam 2) (Icc 0 Z) y)) := by
  let Z : ℝ := 10
  let C : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 0 then 0 else 5
  let yLo : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ _ ↦ 0
  let yHi : ∀ _ : Fin 3, Fin 1 → ℝ := fun _ _ ↦ 10
  let B : Matrix (Fin 1) (Fin 3) ℝ :=
    Matrix.of fun _ i ↦ if i = 0 then 1 else if i = 2 then -1 else 0
  let f : Fin 1 → ℝ := fun _ ↦ 1
  let wStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 0 then -8 else if i = 1 then 4 else -5
  let yStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 0 then 2 else if i = 1 then 7 else 0
  let hStar : Fin 3 → ℝ := fun i ↦ if i = 0 then 6 else if i = 1 then -11 else 5
  let xStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i j ↦ max (wStar i j) 0
  let dStar : ∀ _ : Fin 3, Fin 1 → ℝ := fun i j ↦ max (-wStar i j) 0
  have hu : ∀ i j, IsProsumerUtility Z (congU i j) := isProsumerUtility_congU
  have hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (congC i j) := isGeneratorCost_congC
  have hC_bound : ∀ i j, 0 ≤ C i j ∧ C i j < Z := fun i j ↦ by
    fin_cases i <;> simp [C, Z] <;> norm_num
  have hC_le : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z := fun i j ↦ ⟨(hC_bound i j).1, (hC_bound i j).2.le⟩
  have hf_pos : ∀ l, 0 < f l := fun _ ↦ one_pos
  have hstrict : IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f := by
    rw [isDirectDispatchStrictBoxFeasible_iff]
    refine ⟨fun _ ↦ 0, fun _ _ ↦ -1, fun _ _ ↦ 1, ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · rw [isDirectDispatchFeasible_iff]
      refine ⟨fun i ↦ ?_, by simp, fun l ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
      · simp
      · fin_cases l
        simp [B, f, Matrix.mulVec, dotProduct]
      · fin_cases i <;> simp [C, Z] <;> norm_num
      · simp [yLo, yHi]
    · fin_cases i <;> simp [C, Z] <;> norm_num
    · simp [yLo, yHi]
  have hfeasStar : IsDirectDispatchFeasible Z C yLo yHi B f hStar wStar yStar := by
    rw [isDirectDispatchFeasible_iff]
    refine ⟨fun i ↦ ?_, ?_, fun l ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> simp [hStar, wStar, yStar] <;> norm_num
    · simp [hStar, Fin.sum_univ_three]; norm_num
    · fin_cases l
      simp [B, hStar, f, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · fin_cases i <;> simp [wStar, C, Z] <;> norm_num
    · fin_cases i <;> simp [yStar, yLo, yHi] <;> norm_num
  let lam₀ : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else if i = 1 then 1 else -1
  let γ₀ : ℝ := 1
  let ν₀ : Fin 1 → ℝ := ![2]
  let μLo₀ : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 2 then 1 else 0
  let κLo₀ : ∀ _ : Fin 3, Fin 1 → ℝ := fun i _ ↦ if i = 2 then 1 else 0
  have hkkt₀ : IsDirectDispatchKKT Z C congU yLo yHi congC B f hStar wStar yStar
      lam₀ γ₀ ν₀ μLo₀ κLo₀ := by
    rw [isDirectDispatchKKT_iff]
    refine ⟨hfeasStar, fun i j ↦ ?_, fun i j ↦ ?_, fun l ↦ ?_, fun i ↦ ?_,
      fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · fin_cases i <;> simp [wStar, C]; norm_num
    · fin_cases i <;> simp [yStar, yHi] <;> norm_num
    · fin_cases l
      refine ⟨by simp [ν₀], ?_⟩
      simp [ν₀, B, hStar, f, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num
    · fin_cases i <;> simp [lam₀, γ₀, ν₀, B] <;> norm_num
    · fin_cases i <;> simp [μLo₀, wStar, C, Z]; norm_num
    · fin_cases i <;> simp [κLo₀, yStar, yLo]
    · fin_cases i <;> fin_cases j
      · rw [ite_eq_right (by dsimp only [wStar, C, Z]; norm_num)]
        change deriv (congU 0 0) (0 - -8) - 0 = 3
        rw [show (0 - -8 : ℝ) = 8 by norm_num, deriv_congU_zero, sub_zero]
      · rw [ite_eq_right (by dsimp only [wStar, C, Z]; norm_num)]
        change deriv (congU 1 0) (5 - 4) - 0 = 1
        rw [show (5 - 4 : ℝ) = 1 by norm_num, deriv_congU_one, sub_zero]
      · rw [ite_eq_left (by dsimp only [wStar, C, Z]; norm_num)]
        dsimp only [μLo₀, lam₀]; norm_num
    · fin_cases i <;> fin_cases j
      · rw [ite_eq_right (by dsimp only [yStar, yLo]; norm_num)]
        change deriv (congC 0 0) 2 - 0 = 3
        rw [deriv_congC_zero, sub_zero]
      · rw [ite_eq_right (by dsimp only [yStar, yLo]; norm_num)]
        change deriv (congC 1 0) 7 - 0 = 1
        rw [deriv_congC_one, sub_zero]
      · rw [ite_eq_left (by dsimp only [yStar, yLo]; norm_num)]
        dsimp only [κLo₀, lam₀]; norm_num
  have hopt₀ : IsDirectDispatchOpt Z C congU yLo yHi congC B f hStar wStar yStar :=
    isDirectDispatchOpt_of_isDirectDispatchKKT hu hc hkkt₀
  have huniq : ∀ h' w' y', IsDirectDispatchOpt Z C congU yLo yHi congC B f h' w' y' →
      h' = hStar ∧ w' = wStar ∧ y' = yStar := by
    obtain ⟨sol, _, hsol_uniq⟩ := existsUnique_isDirectDispatchOpt hu hc hstrict.feasible
    intro h' w' y' hopt'
    have h1 := hsol_uniq (h', w', y') hopt'
    have h2 := hsol_uniq (hStar, wStar, yStar) hopt₀
    have heq := h1.trans h2.symm
    exact ⟨congrArg Prod.fst heq, congrArg (fun p ↦ p.2.1) heq,
      congrArg (fun p ↦ p.2.2) heq⟩
  have hopt_agg : IsAggDispatchOpt Z C congU yLo yHi congC B f hStar xStar dStar yStar :=
    isAggDispatchOpt_posPart_negPart_of_isDirectDispatchOpt hC_le hopt₀
  have hkkt_agg : IsAggDispatchKKT Z C congU yLo yHi congC B f hStar xStar dStar yStar
      lam₀ γ₀ ν₀ (fun _ _ ↦ 0) (fun _ _ ↦ 0) μLo₀ (fun _ _ ↦ 0) κLo₀ :=
    isAggDispatchKKT_of_isDirectDispatchKKT hC_bound hkkt₀
  have hlam2_of_eqs : ∀ (lam : Fin 3 → ℝ) (γ : ℝ) (ν : Fin 1 → ℝ) (κLo : ∀ _ : Fin 3, Fin 1 → ℝ),
      (∀ i, lam i = γ + ∑ l, ν l * B l i) →
      (∀ i j, 0 ≤ κLo i j ∧ κLo i j * (yLo i j - yStar i j) = 0) →
      (∀ i j, (if yStar i j = yLo i j then 0 else deriv (congC i j) (yStar i j)) -
        κLo i j = lam i) →
      lam 2 = -1 := by
    intro lam γ ν κLo hlam_eq hκ hstat_c
    have hκ0 : κLo 0 0 = 0 := by
      have hc0 := (hκ 0 0).2
      have hne : yLo 0 0 - yStar 0 0 ≠ 0 := by simp [yLo, yStar]
      exact (mul_eq_zero.1 hc0).resolve_right hne
    have hκ1 : κLo 1 0 = 0 := by
      have hc1 := (hκ 1 0).2
      have hne : yLo 1 0 - yStar 1 0 ≠ 0 := by simp [yLo, yStar]
      exact (mul_eq_zero.1 hc1).resolve_right hne
    have hlam0 : lam 0 = 3 := by
      have hst := hstat_c 0 0
      have hne : yStar 0 0 ≠ yLo 0 0 := by simp [yStar, yLo]
      rw [ite_eq_right hne, hκ0, sub_zero, show yStar 0 0 = 2 by simp [yStar],
        deriv_congC_zero] at hst
      exact hst.symm
    have hlam1 : lam 1 = 1 := by
      have hst := hstat_c 1 0
      have hne : yStar 1 0 ≠ yLo 1 0 := by simp [yStar, yLo]
      rw [ite_eq_right hne, hκ1, sub_zero, show yStar 1 0 = 7 by simp [yStar],
        deriv_congC_one] at hst
      exact hst.symm
    have he0 := hlam_eq 0
    have he1 := hlam_eq 1
    have he2 := hlam_eq 2
    simp only [B, Matrix.of_apply, Fin.sum_univ_one] at he0 he1 he2
    norm_num at he0 he1 he2
    linarith
  refine ⟨congU, congC, hu, hc, hC_bound, hf_pos, hstrict, ⟨hopt₀, huniq⟩, hopt_agg,
    ⟨lam₀, γ₀, ν₀, μLo₀, κLo₀, hkkt₀⟩,
    ⟨lam₀, γ₀, ν₀, fun _ _ ↦ 0, fun _ _ ↦ 0, μLo₀, fun _ _ ↦ 0, κLo₀, hkkt_agg⟩,
    by dsimp only [wStar, C, Z]; norm_num, by dsimp only [yStar, yLo]; norm_num, ?_, ?_⟩
  · intro lam γ ν μLo κLo hkkt
    rw [isDirectDispatchKKT_iff] at hkkt
    obtain ⟨_, _, _, _, hlam_eq, _, hκ, _, hstat_c⟩ := hkkt
    have hlam2 : lam 2 = -1 := hlam2_of_eqs lam γ ν κLo hlam_eq hκ hstat_c
    refine ⟨hlam2, by linarith, ?_, ?_⟩
    · rintro ⟨z, hz, hd⟩
      have hnonneg := hasDerivWithinAt_nonneg_of_isProsumerUtility (hu 2 0) hd hz
      linarith
    · rintro ⟨y, hy, hd⟩
      have hy' : y ∈ Icc (yLo 2 0) (yHi 2 0) := by simpa [yLo, yHi, Z] using hy
      have hnonneg := hasDerivWithinAt_nonneg_of_isGeneratorCost (hc 2 0) hd hy'
      linarith
  · intro lam γ ν αHi αLo βHi βLo κLo hkkt
    rw [isAggDispatchKKT_iff] at hkkt
    obtain ⟨_, _, _, _, hlam_eq, _, _, _, _, hκ, _, _, hstat_c⟩ := hkkt
    have hlam2 : lam 2 = -1 := hlam2_of_eqs lam γ ν κLo hlam_eq hκ hstat_c
    refine ⟨hlam2, by linarith, ?_, ?_⟩
    · rintro ⟨z, hz, hd⟩
      have hnonneg := hasDerivWithinAt_nonneg_of_isProsumerUtility (hu 2 0) hd hz
      linarith
    · rintro ⟨y, hy, hd⟩
      have hy' : y ∈ Icc (yLo 2 0) (yHi 2 0) := by simpa [yLo, yHi, Z] using hy
      have hnonneg := hasDerivWithinAt_nonneg_of_isGeneratorCost (hc 2 0) hd hy'
      linarith

end CongestionErratum

/-! ### Erratum 3: Boundary Singletons Under Plain Dispatch Feasibility -/

section BoundarySingletonErrata

/-- Lower-boundary singleton counterexample under plain dispatch feasibility (`assum:exist`,
`assum:exist1`): on an uncongested 1-node, 1-line network with `0 < C < Z`, `0 < yLo < yHi`,
positive line capacity, nonempty prosumers and generators, and regular square-root utility and
cost, the feasible set is a singleton `(h*, w*, y*) = (0, -1 / 2, 1 / 2)` hitting both lower box
boundaries (`w* = C - Z` and `y* = yLo`). Strict box feasibility fails, and every direct or
aggregated KKT multiplier tuple forces `lam 0 ≤ 0` with no interior marginal-utility or
marginal-cost root. -/
theorem erratum_boundary_lower_singleton :
    let Z : ℝ := 1
    let C : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let yLo : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let yHi : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let f : Fin 1 → ℝ := fun _ ↦ 1
    let hStar : Fin 1 → ℝ := fun _ ↦ 0
    let wStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ -(1 / 2)
    let yStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1 / 2
    let xStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (wStar i j) 0
    let dStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (-wStar i j) 0
    ∃ (u : ∀ _ : Fin 1, Fin 1 → ℝ → ℝ) (c : ∀ _ : Fin 1, Fin 1 → ℝ → ℝ),
      (∀ i j, IsProsumerUtility Z (u i j)) ∧
      (∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j)) ∧
      (∀ i j, 0 < C i j ∧ C i j < Z) ∧
      (∀ i j, 0 < yLo i j ∧ yLo i j < yHi i j) ∧
      (∀ l, 0 < f l) ∧
      (∀ l, (B *ᵥ hStar) l < f l) ∧
      ¬ IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f ∧
      IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar ∧
      (∀ h' w' y', IsDirectDispatchFeasible Z C yLo yHi B f h' w' y' →
        h' = hStar ∧ w' = wStar ∧ y' = yStar) ∧
      IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar ∧
      (∀ h' x' d' y', IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y' →
        h' = hStar ∧ x' 0 0 - d' 0 0 = C 0 0 - Z ∧ y' = yStar) ∧
      wStar 0 0 = C 0 0 - Z ∧
      yStar 0 0 = yLo 0 0 ∧
      (∃ lam γ ν μLo κLo,
        IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo) ∧
      (∀ lam γ ν μLo κLo,
        IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo →
          lam 0 ≤ 0 ∧
          (¬ ∃ z ∈ Ioo (0 : ℝ) Z, deriv (u 0 0) z = lam 0) ∧
          (¬ ∃ y ∈ Ioo (yLo 0 0) (yHi 0 0), deriv (c 0 0) y = lam 0)) ∧
      (∃ lam γ ν αHi αLo βHi βLo κLo,
        IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
          lam γ ν αHi αLo βHi βLo κLo) ∧
      (∀ lam γ ν αHi αLo βHi βLo κLo,
        IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
          lam γ ν αHi αLo βHi βLo κLo →
          lam 0 ≤ 0 ∧
          (¬ ∃ z ∈ Ioo (0 : ℝ) Z, deriv (u 0 0) z = lam 0) ∧
          (¬ ∃ y ∈ Ioo (yLo 0 0) (yHi 0 0), deriv (c 0 0) y = lam 0)) := by
  let Z : ℝ := 1
  let C : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let yLo : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let yHi : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let f : Fin 1 → ℝ := fun _ ↦ 1
  let hStar : Fin 1 → ℝ := fun _ ↦ 0
  let wStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ -(1 / 2)
  let yStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 1 / 2
  let xStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (wStar i j) 0
  let dStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (-wStar i j) 0
  let u : ∀ _ : Fin 1, Fin 1 → ℝ → ℝ := fun _ _ ↦ erratumSqrtUtility 1
  let c : ∀ _ : Fin 1, Fin 1 → ℝ → ℝ := fun _ _ ↦ erratumSqrtGenCost (1 / 2) 1
  have hu : ∀ i j, IsProsumerUtility Z (u i j) := fun _ _ ↦
    isProsumerUtility_erratumSqrtUtility one_pos
  have hc : ∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j) := fun _ _ ↦
    isGeneratorCost_erratumSqrtGenCost (by norm_num)
  have hC_pos : ∀ i j, 0 < C i j ∧ C i j < Z := fun _ _ ↦ by
    dsimp only [C, Z]; norm_num
  have hC_le : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z := fun i j ↦
    ⟨(hC_pos i j).1.le, (hC_pos i j).2.le⟩
  have hC_bound : ∀ i j, 0 ≤ C i j ∧ C i j < Z := fun i j ↦
    ⟨(hC_pos i j).1.le, (hC_pos i j).2⟩
  have hy_pos : ∀ i j, 0 < yLo i j ∧ yLo i j < yHi i j := fun _ _ ↦ by
    dsimp only [yLo, yHi]; norm_num
  have hf_pos : ∀ l, 0 < f l := fun _ ↦ one_pos
  have huncong : ∀ l, (B *ᵥ hStar) l < f l := fun l ↦ by
    simp [B, f]
  have hfeasStar : IsDirectDispatchFeasible Z C yLo yHi B f hStar wStar yStar := by
    rw [isDirectDispatchFeasible_iff]
    refine ⟨fun i ↦ ?_, by simp [hStar], fun l ↦ (huncong l).le, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simp [hStar, wStar, yStar]
    · dsimp only [wStar, C, Z]; exact ⟨by norm_num, by norm_num⟩
    · dsimp only [yStar, yLo, yHi]; exact ⟨le_rfl, by norm_num⟩
  have huniq : ∀ h' w' y', IsDirectDispatchFeasible Z C yLo yHi B f h' w' y' →
      h' = hStar ∧ w' = wStar ∧ y' = yStar := by
    intro h' w' y' hf'
    rw [isDirectDispatchFeasible_iff] at hf'
    have hh0 : h' 0 = 0 := by simpa using hf'.2.1
    have hb0 : h' 0 = -y' 0 0 - w' 0 0 := by simpa using hf'.1 0
    have hw_lo : C 0 0 - Z ≤ w' 0 0 := (hf'.2.2.2.1 0 0).1
    dsimp only [C, Z] at hw_lo
    have hy_lo : (1 / 2 : ℝ) ≤ y' 0 0 := by simpa [yLo] using (hf'.2.2.2.2 0 0).1
    have hw0 : w' 0 0 = -(1 / 2) := by linarith
    have hy0 : y' 0 0 = 1 / 2 := by linarith
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ funext fun j ↦ ?_,
      funext fun i ↦ funext fun j ↦ ?_⟩
    · fin_cases i; exact hh0
    · fin_cases i; fin_cases j; exact hw0
    · fin_cases i; fin_cases j; exact hy0
  have hnot_strict : ¬ IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f := by
    rw [isDirectDispatchStrictBoxFeasible_iff]
    rintro ⟨h₀, w₀, y₀, hf₀, hw₀, _⟩
    obtain ⟨_, hw_eq, _⟩ := huniq h₀ w₀ y₀ hf₀
    have hlt := (hw₀ 0 0).1
    rw [hw_eq] at hlt
    dsimp only [wStar, C, Z] at hlt
    linarith
  have hopt_dir : IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar := by
    rw [isDirectDispatchOpt_iff]
    refine ⟨hfeasStar, fun h' w' y' hf' ↦ ?_⟩
    obtain ⟨_, rfl, rfl⟩ := huniq h' w' y' hf'
    exact le_rfl
  have hopt_agg : IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar :=
    isAggDispatchOpt_posPart_negPart_of_isDirectDispatchOpt hC_le hopt_dir
  have huniq_agg : ∀ h' x' d' y', IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y' →
      h' = hStar ∧ x' 0 0 - d' 0 0 = C 0 0 - Z ∧ y' = yStar := by
    intro h' x' d' y' hf'
    obtain ⟨hh, hw, hy⟩ := huniq h' (fun i j ↦ x' i j - d' i j) y'
      (isDirectDispatchFeasible_of_isAggDispatchFeasible hf')
    have hw0 : x' 0 0 - d' 0 0 = wStar 0 0 := congrFun (congrFun hw 0) 0
    refine ⟨hh, ?_, hy⟩
    rw [hw0]
    dsimp only [wStar, C, Z]
    norm_num
  have hkkt₀ : IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar 0 0 0 0 0 := by
    rw [isDirectDispatchKKT_iff]
    refine ⟨hfeasStar, fun _ _ ↦ by dsimp only [wStar, C]; norm_num,
      fun _ _ ↦ by dsimp only [yStar, yHi]; norm_num,
      fun _ ↦ ⟨le_rfl, zero_mul _⟩, fun _ ↦ by simp,
      fun _ _ ↦ ⟨le_rfl, zero_mul _⟩, fun _ _ ↦ ⟨le_rfl, zero_mul _⟩,
      fun _ _ ↦ ?_, fun _ _ ↦ ?_⟩
    · rw [ite_eq_left (by dsimp only [wStar, C, Z]; norm_num)]; simp
    · rw [ite_eq_left rfl]; simp
  have hkkt_agg₀ : IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
      0 0 0 (fun _ _ ↦ 0) (fun _ _ ↦ 0) 0 (fun _ _ ↦ 0) 0 :=
    isAggDispatchKKT_of_isDirectDispatchKKT hC_bound hkkt₀
  refine ⟨u, c, hu, hc, hC_pos, hy_pos, hf_pos, huncong, hnot_strict, hopt_dir, huniq,
    hopt_agg, huniq_agg, by dsimp only [wStar, C, Z]; norm_num,
    rfl, ⟨0, 0, 0, 0, 0, hkkt₀⟩, ?_,
    ⟨0, 0, 0, fun _ _ ↦ 0, fun _ _ ↦ 0, 0, fun _ _ ↦ 0, 0, hkkt_agg₀⟩, ?_⟩
  · intro lam γ ν μLo κLo hkkt
    rw [isDirectDispatchKKT_iff] at hkkt
    obtain ⟨_, _, _, _, _, hμ, _, hstat_u, _⟩ := hkkt
    have hst := hstat_u 0 0
    rw [ite_eq_left (by norm_num)] at hst
    have hlam0 : lam 0 ≤ 0 := by linarith [(hμ 0 0).1]
    refine ⟨hlam0, ?_, ?_⟩
    · rintro ⟨z, hz, hdz⟩
      linarith [(hu 0 0).deriv_pos hz]
    · rintro ⟨y, hy, hdy⟩
      linarith [(hc 0 0).deriv_pos hy]
  · intro lam γ ν αHi αLo βHi βLo κLo hkkt
    rw [isAggDispatchKKT_iff] at hkkt
    obtain ⟨_, _, _, _, _, _, _, _, _, hκ, _, _, hstat_c⟩ := hkkt
    have hst := hstat_c 0 0
    rw [ite_eq_left rfl] at hst
    have hlam0 : lam 0 ≤ 0 := by linarith [(hκ 0 0).1]
    refine ⟨hlam0, ?_, ?_⟩
    · rintro ⟨z, hz, hdz⟩
      linarith [(hu 0 0).deriv_pos hz]
    · rintro ⟨y, hy, hdy⟩
      linarith [(hc 0 0).deriv_pos hy]

/-- Upper-boundary singleton counterexample under plain dispatch feasibility (`assum:exist`,
`assum:exist1`): on an uncongested 1-node, 1-line network with one prosumer (`C = 0`, `Z = 1`),
no conventional generators (`Gen 0 = Empty`), positive line capacity, and regular square-root
utility, the feasible set is a singleton `(h*, w*) = (0, 0)` hitting the upper prosumer box
boundary `w* 0 0 = C 0 0` (`C - w* = 0`). Strict box feasibility fails, `u 0 0` admits neither
a finite one-sided derivative nor a concave supergradient at `0`, and no direct or aggregated
KKT multiplier tuple exists. -/
theorem erratum_boundary_upper_singleton :
    let Z : ℝ := 1
    let C : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 0
    let yLo : ∀ _ : Fin 1, Empty → ℝ := fun _ j ↦ Empty.elim j
    let yHi : ∀ _ : Fin 1, Empty → ℝ := fun _ j ↦ Empty.elim j
    let B : Matrix (Fin 1) (Fin 1) ℝ := 0
    let f : Fin 1 → ℝ := fun _ ↦ 1
    let hStar : Fin 1 → ℝ := fun _ ↦ 0
    let wStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 0
    let yStar : ∀ _ : Fin 1, Empty → ℝ := fun _ j ↦ Empty.elim j
    let xStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (wStar i j) 0
    let dStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (-wStar i j) 0
    ∃ (u : ∀ _ : Fin 1, Fin 1 → ℝ → ℝ) (c : ∀ _ : Fin 1, Empty → ℝ → ℝ),
      (∀ i j, IsProsumerUtility Z (u i j)) ∧
      (∀ i j, IsGeneratorCost (yLo i j) (yHi i j) (c i j)) ∧
      (∀ i j, 0 ≤ C i j ∧ C i j < Z) ∧
      (∀ l, 0 < f l) ∧
      (∀ l, (B *ᵥ hStar) l < f l) ∧
      ¬ IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f ∧
      IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar ∧
      (∀ h' w' y', IsDirectDispatchFeasible Z C yLo yHi B f h' w' y' →
        h' = hStar ∧ w' = wStar ∧ y' = yStar) ∧
      IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar ∧
      (∀ h' x' d' y', IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y' →
        h' = hStar ∧ x' = xStar ∧ d' = dStar ∧ y' = yStar) ∧
      wStar 0 0 = C 0 0 ∧
      (¬ ∃ m : ℝ, HasDerivWithinAt (u 0 0) m (Icc 0 Z) (C 0 0 - wStar 0 0)) ∧
      (¬ ∃ m : ℝ, ∀ z ∈ Icc (0 : ℝ) Z,
        u 0 0 z ≤ u 0 0 (C 0 0 - wStar 0 0) + m * (z - (C 0 0 - wStar 0 0))) ∧
      (¬ ∃ lam γ ν μLo κLo,
        IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo) ∧
      (¬ ∃ lam γ ν αHi αLo βHi βLo κLo,
        IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
          lam γ ν αHi αLo βHi βLo κLo) := by
  let Z : ℝ := 1
  let C : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 0
  let yLo : ∀ _ : Fin 1, Empty → ℝ := fun _ j ↦ Empty.elim j
  let yHi : ∀ _ : Fin 1, Empty → ℝ := fun _ j ↦ Empty.elim j
  let B : Matrix (Fin 1) (Fin 1) ℝ := 0
  let f : Fin 1 → ℝ := fun _ ↦ 1
  let hStar : Fin 1 → ℝ := fun _ ↦ 0
  let wStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun _ _ ↦ 0
  let yStar : ∀ _ : Fin 1, Empty → ℝ := fun _ j ↦ Empty.elim j
  let xStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (wStar i j) 0
  let dStar : ∀ _ : Fin 1, Fin 1 → ℝ := fun i j ↦ max (-wStar i j) 0
  let u : ∀ _ : Fin 1, Fin 1 → ℝ → ℝ := fun _ _ ↦ erratumSqrtUtility 1
  let c : ∀ _ : Fin 1, Empty → ℝ → ℝ := fun _ j ↦ Empty.elim j
  have hu : ∀ i j, IsProsumerUtility Z (u i j) := fun _ _ ↦
    isProsumerUtility_erratumSqrtUtility one_pos
  have hc : ∀ i (j : Empty), IsGeneratorCost (yLo i j) (yHi i j) (c i j) := fun _ j ↦
    Empty.elim j
  have hC_bound : ∀ i j, 0 ≤ C i j ∧ C i j < Z := fun _ _ ↦ ⟨le_rfl, one_pos⟩
  have hC_le : ∀ i j, 0 ≤ C i j ∧ C i j ≤ Z := fun _ _ ↦ ⟨le_rfl, zero_le_one⟩
  have hf_pos : ∀ l, 0 < f l := fun _ ↦ one_pos
  have huncong : ∀ l, (B *ᵥ hStar) l < f l := fun l ↦ by
    simp [B, f]
  have hfeasStar : IsDirectDispatchFeasible Z C yLo yHi B f hStar wStar yStar := by
    rw [isDirectDispatchFeasible_iff]
    refine ⟨fun i ↦ ?_, by simp [hStar], fun l ↦ (huncong l).le, fun _ _ ↦ ?_, fun _ j ↦
      Empty.elim j⟩
    · simp [hStar, wStar]
    · dsimp only [wStar, C, Z]; exact ⟨by norm_num, le_rfl⟩
  have huniq : ∀ h' w' y', IsDirectDispatchFeasible Z C yLo yHi B f h' w' y' →
      h' = hStar ∧ w' = wStar ∧ y' = yStar := by
    intro h' w' y' hf'
    rw [isDirectDispatchFeasible_iff] at hf'
    have hh0 : h' 0 = 0 := by simpa using hf'.2.1
    have hb0 : h' 0 = -(∑ j : Empty, y' 0 j) - ∑ j : Fin 1, w' 0 j := hf'.1 0
    have hw0 : w' 0 0 = 0 := by
      simp only [Finset.univ_eq_empty, Finset.sum_empty, neg_zero, zero_sub,
        Fin.sum_univ_one] at hb0
      linarith
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ funext fun j ↦ ?_,
      funext fun i ↦ funext fun j ↦ Empty.elim j⟩
    · fin_cases i; exact hh0
    · fin_cases i; fin_cases j; exact hw0
  have hnot_strict : ¬ IsDirectDispatchStrictBoxFeasible Z C yLo yHi B f := by
    rw [isDirectDispatchStrictBoxFeasible_iff]
    rintro ⟨h₀, w₀, y₀, hf₀, hw₀, _⟩
    obtain ⟨_, hw_eq, _⟩ := huniq h₀ w₀ y₀ hf₀
    have hlt := (hw₀ 0 0).2
    rw [hw_eq] at hlt
    exact lt_irrefl (0 : ℝ) hlt
  have hopt_dir : IsDirectDispatchOpt Z C u yLo yHi c B f hStar wStar yStar := by
    rw [isDirectDispatchOpt_iff]
    refine ⟨hfeasStar, fun h' w' y' hf' ↦ ?_⟩
    obtain ⟨_, rfl, rfl⟩ := huniq h' w' y' hf'
    exact le_rfl
  have hopt_agg : IsAggDispatchOpt Z C u yLo yHi c B f hStar xStar dStar yStar :=
    isAggDispatchOpt_posPart_negPart_of_isDirectDispatchOpt hC_le hopt_dir
  have huniq_agg : ∀ h' x' d' y', IsAggDispatchFeasible Z C yLo yHi B f h' x' d' y' →
      h' = hStar ∧ x' = xStar ∧ d' = dStar ∧ y' = yStar := by
    intro h' x' d' y' hf'
    have hh : h' = hStar :=
      (huniq h' (fun i j ↦ x' i j - d' i j) y'
        (isDirectDispatchFeasible_of_isAggDispatchFeasible hf')).1
    have hhw : (fun i j ↦ x' i j - d' i j) = wStar :=
      (huniq h' (fun i j ↦ x' i j - d' i j) y'
        (isDirectDispatchFeasible_of_isAggDispatchFeasible hf')).2.1
    rw [isAggDispatchFeasible_iff] at hf'
    have hx_feas := (isAggProsumerFeasible_iff Z (C 0 0) (x' 0 0) (d' 0 0)).1 (hf'.2.2.2.1 0 0)
    have hx0 : x' 0 0 = 0 := le_antisymm (by simpa [C] using hx_feas.1.2) hx_feas.1.1
    have hw0 : x' 0 0 - d' 0 0 = 0 := congrFun (congrFun hhw 0) 0
    have hd0 : d' 0 0 = 0 := by linarith
    refine ⟨hh, funext fun i ↦ funext fun j ↦ ?_, funext fun i ↦ funext fun j ↦ ?_,
      funext fun i ↦ funext fun j ↦ Empty.elim j⟩
    · fin_cases i; fin_cases j; simpa [xStar, wStar] using hx0
    · fin_cases i; fin_cases j; simpa [dStar, wStar] using hd0
  have hno_supergrad : ∀ m : ℝ, ∃ z ∈ Icc (0 : ℝ) 1,
      m * z < erratumSqrtUtility 1 z := by
    intro m
    let t : ℝ := 1 / (|m| + 2)
    have hden : (0 : ℝ) < |m| + 2 := by positivity
    have ht_pos : 0 < t := one_div_pos.2 hden
    have ht_lt1 : t < 1 := (div_lt_one hden).2 (by linarith [abs_nonneg m])
    refine ⟨t ^ 2, ⟨sq_nonneg t, by nlinarith⟩, ?_⟩
    have hsqrt : Real.sqrt (t ^ 2) = t := Real.sqrt_sq ht_pos.le
    have hu_val : erratumSqrtUtility 1 (t ^ 2) = 2 * t - t ^ 2 := by
      dsimp only [erratumSqrtUtility]
      rw [hsqrt, Real.sqrt_one, div_one]
    have hmt : (m + 1) * t < 1 := by
      have h1 : m + 1 < |m| + 2 := by linarith [le_abs_self m]
      calc (m + 1) * t < (|m| + 2) * t := mul_lt_mul_of_pos_right h1 ht_pos
        _ = 1 := by dsimp only [t]; field_simp
    have h2 : (m + 1) * t ^ 2 < t := by
      calc (m + 1) * t ^ 2 = ((m + 1) * t) * t := by ring
        _ < 1 * t := mul_lt_mul_of_pos_right hmt ht_pos
        _ = t := one_mul t
    rw [hu_val]
    linarith
  have hno_deriv : ¬ ∃ m : ℝ, HasDerivWithinAt (u 0 0) m (Icc 0 Z) (C 0 0 - wStar 0 0) := by
    rintro ⟨m, hm⟩
    have h0 : C 0 0 - wStar 0 0 = 0 := by dsimp only [C, wStar]; ring
    rw [h0] at hm
    rw [hasDerivWithinAt_iff_tendsto_slope] at hm
    have hle_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc (0 : ℝ) Z \ {0}] 0 :=
      le_inf nhdsWithin_le_nhds (le_principal_iff.2 (mem_of_superset (Ioo_mem_nhdsGT one_pos)
        fun z hz ↦ ⟨⟨hz.1.le, hz.2.le⟩, hz.1.ne'⟩))
    have hlt_ev : ∀ᶠ z in 𝓝[>] (0 : ℝ), slope (u 0 0) 0 z < m + 1 :=
      (hm.mono_left hle_nhds).eventually (gt_mem_nhds (lt_add_one m))
    obtain ⟨δ, hδ0, hδ⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hlt_ev
    let t : ℝ := min (1 / 2) (min (Real.sqrt δ / 2) (1 / (|m + 1| + 2)))
    have ht_pos : 0 < t := lt_min (by norm_num) (lt_min (half_pos (Real.sqrt_pos.2 hδ0))
      (one_div_pos.2 (by positivity)))
    have ht_lt_sqrt_δ : t < Real.sqrt δ :=
      (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self (Real.sqrt_pos.2 hδ0)))
    have hz_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
    have hz_lt_δ : t ^ 2 < δ := by
      have hsq := mul_self_lt_mul_self ht_pos.le ht_lt_sqrt_δ
      rwa [← sq, Real.mul_self_sqrt hδ0.le] at hsq
    have hslope_lt : slope (u 0 0) 0 (t ^ 2) < m + 1 := hδ ⟨hz_pos, hz_lt_δ⟩
    have hu0 : u 0 0 0 = 0 := by dsimp only [u, erratumSqrtUtility]; simp
    rw [slope_def_field, sub_zero, hu0, sub_zero, div_lt_iff₀ hz_pos] at hslope_lt
    have hden : (0 : ℝ) < |m + 1| + 2 := by positivity
    have ht_le : t ≤ 1 / (|m + 1| + 2) := (min_le_right _ _).trans (min_le_right _ _)
    have hmt : (m + 2) * t < 1 := by
      have h1 : m + 2 ≤ |m + 1| + 1 := by linarith [le_abs_self (m + 1)]
      calc (m + 2) * t ≤ (|m + 1| + 1) * t := mul_le_mul_of_nonneg_right h1 ht_pos.le
        _ ≤ (|m + 1| + 1) * (1 / (|m + 1| + 2)) :=
          mul_le_mul_of_nonneg_left ht_le (by positivity)
        _ < 1 := by rw [mul_one_div, div_lt_one hden]; linarith
    have h2 : (m + 2) * t ^ 2 < t := by
      calc (m + 2) * t ^ 2 = ((m + 2) * t) * t := by ring
        _ < 1 * t := mul_lt_mul_of_pos_right hmt ht_pos
        _ = t := one_mul t
    have hu_val : u 0 0 (t ^ 2) = 2 * t - t ^ 2 := by
      dsimp only [u, erratumSqrtUtility]
      rw [Real.sqrt_sq ht_pos.le, Real.sqrt_one, div_one]
    rw [hu_val] at hslope_lt
    linarith
  have hno_super : ¬ ∃ m : ℝ, ∀ z ∈ Icc (0 : ℝ) Z,
      u 0 0 z ≤ u 0 0 (C 0 0 - wStar 0 0) + m * (z - (C 0 0 - wStar 0 0)) := by
    rintro ⟨m, hm⟩
    obtain ⟨z, hz, hlt⟩ := hno_supergrad m
    have hbound := hm z hz
    have h0 : C 0 0 - wStar 0 0 = 0 := by dsimp only [C, wStar]; ring
    have hu0 : u 0 0 0 = 0 := by dsimp only [u, erratumSqrtUtility]; simp
    rw [h0, hu0, sub_zero, zero_add] at hbound
    dsimp only [u] at hbound
    linarith
  have hno_kkt_dir : ¬ ∃ lam γ ν μLo κLo,
      IsDirectDispatchKKT Z C u yLo yHi c B f hStar wStar yStar lam γ ν μLo κLo := by
    rintro ⟨lam, γ, ν, μLo, κLo, hkkt⟩
    rw [isDirectDispatchKKT_iff] at hkkt
    have hw_lt := hkkt.2.1 0 0
    dsimp only [wStar, C] at hw_lt
    exact lt_irrefl (0 : ℝ) hw_lt
  have hno_kkt_agg : ¬ ∃ lam γ ν αHi αLo βHi βLo κLo,
      IsAggDispatchKKT Z C u yLo yHi c B f hStar xStar dStar yStar
        lam γ ν αHi αLo βHi βLo κLo := by
    rintro ⟨lam, γ, ν, αHi, αLo, βHi, βLo, κLo, hkkt⟩
    rw [isAggDispatchKKT_iff] at hkkt
    have hw_lt := hkkt.2.1 0 0
    dsimp only [xStar, dStar, wStar, C] at hw_lt
    norm_num at hw_lt
  exact ⟨u, c, hu, hc, hC_bound, hf_pos, huncong, hnot_strict, hopt_dir, huniq,
    hopt_agg, huniq_agg, rfl, hno_deriv, hno_super, hno_kkt_dir, hno_kkt_agg⟩

end BoundarySingletonErrata

end Papers.arxiv_2103_14254
