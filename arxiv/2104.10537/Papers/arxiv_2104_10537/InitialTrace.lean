module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Neumann, Michael Oberguggenberger,
   Manas R. Sahoo, Abhrojyoti Sen, "Initial-boundary value problem for 1D pressureless gas
   dynamics", arXiv:2104.10537, https://arxiv.org/abs/2104.10537, DOI:
   https://doi.org/10.1016/j.jde.2022.01.058. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2104_10537.SolutionMeasures

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Quadratic Variational Rate and Initial Velocity, Mass, and Density Traces

This module establishes the quadratic variational convergence rate at Lebesgue differentiation
points together with the initial-time ($t \searrow 0$) trace properties of the generalized
velocity $u(x, t)$, mass potential $m(x, t)$, and Radon density measure
$\rho(\cdot, t) = \partial_x m(\cdot, t)$ for the one-dimensional pressureless gas dynamics
initial-boundary value problem (`arXiv:2104.10537v1`) under standard Lean axioms.

## Main declarations

- `tendsto_sub_div_of_quadratic_variational`, `ae_hasDerivAt_primitive_Ioi`: quadratic variational
  convergence rate $(z(p) - z_0) / p \to -g_1(z_0) / g_2(z_0)$ as $p \searrow 0$ at Lebesgue
  differentiation points of $g_1$ and $g_2 > 0$, and almost-everywhere differentiability of
  primitives $z \mapsto \int_0^z g(\eta)\,d\eta$ on $(0, \infty)$.
- `tendsto_initPotentialFun_nhdsGT_zero_time`,
  `eventually_initPotential_lt_bdryPotential_nhdsGT_zero_time`,
  `tendsto_massPotential_nhdsGT_zero_time`,
  `tendsto_integral_densityMeasure_nhdsGT_zero_time`,
  `tendsto_velocity_nhdsGT_zero_time_of_hasDerivAt`,
  `ae_tendsto_velocity_nhdsGT_zero_time`,
  `exists_admissible_initialTrace_witness`: small-time potential dominance $F(x, t) < G(x, t)$,
  pointwise mass convergence $m(x, t) \to \int_0^x \rho_0(y)\,dy$, distributional convergence of
  `densityMeasure` to $\rho_0$ on $(0, \infty)$, almost-everywhere initial velocity trace
  $u(x, t) \to u_0(x)$ as $t \searrow 0$, and an active joint non-vacuity witness.

## Source correspondence

- `IBV_PGD_ArXiv18_04_21.tex` (`arXiv:2104.10537v1`):
  - Theorem `` (initial trace, lines 1251, 1257--1268):
    `tendsto_initPotentialFun_nhdsGT_zero_time`,
    `eventually_initPotential_lt_bdryPotential_nhdsGT_zero_time`,
    `tendsto_massPotential_nhdsGT_zero_time`,
    `tendsto_integral_densityMeasure_nhdsGT_zero_time`,
    `tendsto_velocity_nhdsGT_zero_time_of_hasDerivAt`,
    `ae_tendsto_velocity_nhdsGT_zero_time`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set Filter Function
open scoped Topology ENNReal NNReal

namespace Papers.arxiv_2104_10537

/-! ### 0. Quadratic Variational and Lebesgue Differentiation Helpers -/

section VariationalHelpers

private lemma moment_integral_eq_sub_integral_primitive {g : ℝ → ℝ} {z₀ z : ℝ}
    (hg : IntervalIntegrable g volume z₀ z) :
    (∫ η in z₀..z, (η - z₀) * g η) =
      (z - z₀) * (∫ η in z₀..z, g η) - ∫ s in z₀..z, ∫ η in z₀..s, g η := by
  have hf : AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s - z₀) z₀ z :=
    (((contDiff_id : ContDiff ℝ 1 id).sub
      contDiff_const).contDiffOn).absolutelyContinuousOnInterval
  have hG : AbsolutelyContinuousOnInterval (fun s ↦ ∫ η in z₀..s, g η) z₀ z :=
    hg.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
  have hff' : ∀ᵐ s, s ∈ Set.uIoc z₀ z → HasDerivAt (fun u : ℝ ↦ u - z₀) 1 s :=
    Filter.Eventually.of_forall fun s _ ↦ (hasDerivAt_id s).sub_const z₀
  have hGG' : ∀ᵐ s, s ∈ Set.uIoc z₀ z →
      HasDerivAt (fun u ↦ ∫ η in z₀..u, g η) (g s) s := by
    filter_upwards [hg.ae_hasDerivAt_integral] with s hs hmem
    exact hs (Set.uIoc_subset_uIcc hmem) z₀ Set.left_mem_uIcc
  have hibp := hf.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hG hff' hGG'
  simpa using hibp

private lemma moment_integral_quadratic_approx {g : ℝ → ℝ}
    (hg : ∀ u ≥ 0, ∀ v ≥ 0, IntervalIntegrable g volume u v) {z₀ : ℝ} (hz₀ : 0 < z₀)
    (hderiv : HasDerivAt (fun z ↦ ∫ η in (0 : ℝ)..z, g η) (g z₀) z₀) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ z in 𝓝 z₀,
      |(∫ η in z₀..z, (η - z₀) * g η) - (1 / 2) * g z₀ * (z - z₀) ^ 2| ≤
        ε * (z - z₀) ^ 2 := by
  let G₀ : ℝ → ℝ := fun z ↦ ∫ η in z₀..z, g η
  have hG₀_deriv : HasDerivAt G₀ (g z₀) z₀ := by
    have heq : G₀ =ᶠ[𝓝 z₀] fun z ↦ (∫ η in (0 : ℝ)..z, g η) - ∫ η in (0 : ℝ)..z₀, g η := by
      filter_upwards [Ioi_mem_nhds hz₀] with z hz
      dsimp only [G₀]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hg 0 le_rfl z₀ hz₀.le) (hg z₀ hz₀.le z hz.le)]
    exact (hderiv.sub_const _).congr_of_eventuallyEq heq
  have ho : ∀ᶠ w in 𝓝 z₀, |G₀ w - g z₀ * (w - z₀)| ≤ (ε / 2) * |w - z₀| := by
    filter_upwards [hG₀_deriv.isLittleO.bound (half_pos hε)] with w hw
    simpa [G₀, Real.norm_eq_abs, mul_comm (w - z₀) (g z₀)] using hw
  rcases Metric.eventually_nhds_iff.mp ho with ⟨δ, hδ_pos, hδ⟩
  filter_upwards [Metric.ball_mem_nhds z₀ (lt_min hδ_pos hz₀)] with z hz
  have hz_dist : |z - z₀| < min δ z₀ := by simpa [Metric.mem_ball, Real.dist_eq] using hz
  have hz_nn : 0 ≤ z := by linarith [abs_lt.mp (hz_dist.trans_le (min_le_right δ z₀))]
  let R : ℝ → ℝ := fun s ↦ G₀ s - g z₀ * (s - z₀)
  have hG₀_cont : ContinuousOn G₀ (Set.uIcc z₀ z) :=
    intervalIntegral.continuousOn_primitive_interval' (hg z₀ hz₀.le z hz_nn) Set.left_mem_uIcc
  have hR_int : IntervalIntegrable R volume z₀ z :=
    (hG₀_cont.sub
      ((by fun_prop : Continuous fun s : ℝ ↦ g z₀ * (s - z₀)).continuousOn)).intervalIntegrable
  have hlin : (∫ s in z₀..z, g z₀ * (s - z₀)) = (1 / 2) * g z₀ * (z - z₀) ^ 2 := by
    have hd : ∀ s ∈ Set.uIcc z₀ z,
        HasDerivAt (fun u : ℝ ↦ (1 / 2) * g z₀ * (u - z₀) ^ 2) (g z₀ * (s - z₀)) s := fun s _ ↦
      ((((hasDerivAt_id s).sub_const z₀).pow 2).const_mul ((1 / 2) * g z₀)).congr_deriv
        (by simp only [id_eq]; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun s : ℝ ↦ g z₀ * (s - z₀)).intervalIntegrable z₀ z)]
    ring
  have hid := moment_integral_eq_sub_integral_primitive (hg z₀ hz₀.le z hz_nn)
  change (∫ η in z₀..z, (η - z₀) * g η) = (z - z₀) * G₀ z - ∫ s in z₀..z, G₀ s at hid
  have hsplit : (∫ s in z₀..z, G₀ s) = (1 / 2) * g z₀ * (z - z₀) ^ 2 + ∫ s in z₀..z, R s := by
    have heq : G₀ = fun s ↦ g z₀ * (s - z₀) + R s := by ext s; simp [R]
    rw [heq, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun s : ℝ ↦ g z₀ * (s - z₀)).intervalIntegrable z₀ z) hR_int,
      hlin]
  have hdiff : (∫ η in z₀..z, (η - z₀) * g η) - (1 / 2) * g z₀ * (z - z₀) ^ 2 =
      (z - z₀) * R z - ∫ s in z₀..z, R s := by
    have hGz : G₀ z = g z₀ * (z - z₀) + R z := by simp [R]
    rw [hid, hsplit, hGz]; ring
  have hRz : |(z - z₀) * R z| ≤ (ε / 2) * (z - z₀) ^ 2 := by
    have h1 := hδ (y := z) (by rw [Real.dist_eq]; exact hz_dist.trans_le (min_le_left δ z₀))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)).trans_eq (by rw [← sq_abs]; ring)
  have hRint : |∫ s in z₀..z, R s| ≤ (ε / 2) * (z - z₀) ^ 2 := by
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (ε / 2) * |z - z₀|)
      fun s hs ↦ ?_).trans_eq (by rw [← sq_abs]; ring)
    have hs_cc := Set.uIoc_subset_uIcc hs
    have hs_le : |s - z₀| ≤ |z - z₀| := by
      rcases le_total z₀ z with hle | hge
      · rw [Set.uIcc_of_le hle] at hs_cc
        rw [abs_of_nonneg (sub_nonneg.mpr hs_cc.1), abs_of_nonneg (sub_nonneg.mpr hle)]
        linarith [hs_cc.2]
      · rw [Set.uIcc_of_ge hge] at hs_cc
        rw [abs_of_nonpos (sub_nonpos.mpr hs_cc.2), abs_of_nonpos (sub_nonpos.mpr hge)]
        linarith [hs_cc.1]
    rw [Real.norm_eq_abs]
    exact (hδ (by rw [Real.dist_eq]; exact (hs_le.trans_lt hz_dist).trans_le (min_le_left δ z₀))
      ).trans (mul_le_mul_of_nonneg_left hs_le (half_pos hε).le)
  rw [hdiff]
  linarith [abs_sub ((z - z₀) * R z) (∫ s in z₀..z, R s)]

private lemma quad_squeeze_arith {α c δ ε h p : ℝ} (hα : 0 < α) (hδ0 : 0 < δ) (hε : 0 < ε)
    (hp : 0 < p) (hδ1 : δ ≤ α / 8) (hδ2 : δ * (2 + 3 * c ^ 2) ≤ (α / 8) * ε ^ 2)
    (hq : (1 / 2) * α * (h + c * p) ^ 2 ≤ δ * (p ^ 2 + h ^ 2) + δ * (p ^ 2 + (-c * p) ^ 2)) :
    |h / p + c| < ε := by
  set r := h / p
  have hr_eq : h = r * p := (div_mul_cancel₀ h hp.ne').symm
  rw [hr_eq] at hq
  have hp2 : 0 < p ^ 2 := sq_pos_of_pos hp
  have hr_ineq : (1 / 2) * α * (r + c) ^ 2 ≤ δ * (2 + c ^ 2 + r ^ 2) :=
    le_of_mul_le_mul_right (by nlinarith [hq]) hp2
  have hr2 : r ^ 2 ≤ 2 * (r + c) ^ 2 + 2 * c ^ 2 := by
    nlinarith [sq_nonneg (r + 2 * c), sq_nonneg c]
  have h1 : (α / 4) * (r + c) ^ 2 ≤ (α / 8) * ε ^ 2 := by
    nlinarith [hr_ineq, hr2, hδ1, hδ2, hδ0, sq_nonneg (r + c)]
  have h2 : (α / 8) * ε ^ 2 < (α / 4) * ε ^ 2 := by nlinarith [hα, sq_pos_of_pos hε]
  exact abs_lt_of_sq_lt_sq (by nlinarith [hα]) hε.le

/-- Quadratic variational convergence rate at an interior Lebesgue differentiation point `z₀ > 0`
of `g₁` and `g₂` with `g₂ z₀ > 0`: if `z p → z₀` as `p → 0⁺` and `z p` minimizes
`w ↦ p * ∫ η in z₀..w, g₁ η + ∫ η in z₀..w, (η - z₀) * g₂ η` over `w ≥ 0`, then
`(z p - z₀) / p → -g₁ z₀ / g₂ z₀` as `p → 0⁺`. -/
theorem tendsto_sub_div_of_quadratic_variational {g₁ g₂ : ℝ → ℝ}
    (hg₁ : ∀ u ≥ 0, ∀ v ≥ 0, IntervalIntegrable g₁ volume u v)
    (hg₂ : ∀ u ≥ 0, ∀ v ≥ 0, IntervalIntegrable g₂ volume u v)
    {z₀ : ℝ} (hz₀ : 0 < z₀) (hg₂_pos : 0 < g₂ z₀)
    (hd₁ : HasDerivAt (fun z ↦ ∫ η in (0 : ℝ)..z, g₁ η) (g₁ z₀) z₀)
    (hd₂ : HasDerivAt (fun z ↦ ∫ η in (0 : ℝ)..z, g₂ η) (g₂ z₀) z₀)
    {z : ℝ → ℝ} (hz_lim : Tendsto z (𝓝[>] 0) (𝓝 z₀))
    (hopt : ∀ᶠ p in 𝓝[>] 0, 0 ≤ z p ∧ ∀ w ≥ 0,
      p * (∫ η in z₀..z p, g₁ η) + (∫ η in z₀..z p, (η - z₀) * g₂ η) ≤
        p * (∫ η in z₀..w, g₁ η) + (∫ η in z₀..w, (η - z₀) * g₂ η)) :
    Tendsto (fun p ↦ (z p - z₀) / p) (𝓝[>] 0) (𝓝 (-g₁ z₀ / g₂ z₀)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let α := g₂ z₀
  let c := g₁ z₀ / α
  have hαc : g₁ z₀ = α * c := by
    dsimp only [α, c]
    rw [mul_comm, div_mul_cancel₀ (g₁ z₀) hg₂_pos.ne']
  have hden : 0 < 2 + 3 * c ^ 2 := by positivity
  let δ := min (α / 8) ((α / 8) * ε ^ 2 / (2 + 3 * c ^ 2))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hd₁_shift : HasDerivAt (fun w ↦ ∫ η in z₀..w, g₁ η) (g₁ z₀) z₀ := by
    have heq : (fun w ↦ ∫ η in z₀..w, g₁ η) =ᶠ[𝓝 z₀]
        fun w ↦ (∫ η in (0 : ℝ)..w, g₁ η) - ∫ η in (0 : ℝ)..z₀, g₁ η := by
      filter_upwards [Ioi_mem_nhds hz₀] with w hw
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hg₁ 0 le_rfl z₀ hz₀.le) (hg₁ z₀ hz₀.le w hw.le)]
    exact (hd₁.sub_const _).congr_of_eventuallyEq heq
  have hev₁ : ∀ᶠ w in 𝓝 z₀,
      |(∫ η in z₀..w, g₁ η) - g₁ z₀ * (w - z₀)| ≤ (δ / 2) * |w - z₀| := by
    filter_upwards [hd₁_shift.isLittleO.bound (half_pos hδ_pos)] with w hw
    simpa [Real.norm_eq_abs, mul_comm (w - z₀) (g₁ z₀)] using hw
  have hev₂ := moment_integral_quadratic_approx hg₂ hz₀ hd₂ (half_pos hδ_pos)
  let U : Set ℝ := {w | 0 ≤ w ∧
    |(∫ η in z₀..w, g₁ η) - g₁ z₀ * (w - z₀)| ≤ (δ / 2) * |w - z₀| ∧
    |(∫ η in z₀..w, (η - z₀) * g₂ η) - (1 / 2) * α * (w - z₀) ^ 2| ≤ (δ / 2) * (w - z₀) ^ 2}
  have hU : U ∈ 𝓝 z₀ := by
    filter_upwards [Ici_mem_nhds hz₀, hev₁, hev₂] with w hw0 hw1 hw2 using ⟨hw0, hw1, hw2⟩
  let w_comp : ℝ → ℝ := fun p ↦ z₀ - c * p
  have hw_lim : Tendsto w_comp (𝓝[>] 0) (𝓝 z₀) := by
    have hw0 : w_comp 0 = z₀ := by simp [w_comp]
    rw [← hw0]
    exact ((by fun_prop : Continuous w_comp).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hopt, hz_lim.eventually hU, hw_lim.eventually hU]
    with p hp hopt_p hzU hwU
  have h_err : ∀ w ∈ U,
      |(p * (∫ η in z₀..w, g₁ η) + ∫ η in z₀..w, (η - z₀) * g₂ η) -
        (p * g₁ z₀ * (w - z₀) + (1 / 2) * α * (w - z₀) ^ 2)| ≤
      δ * (p ^ 2 + (w - z₀) ^ 2) := fun w hw ↦ by
    set R₁ := (∫ η in z₀..w, g₁ η) - g₁ z₀ * (w - z₀)
    set R₂ := (∫ η in z₀..w, (η - z₀) * g₂ η) - (1 / 2) * α * (w - z₀) ^ 2
    rw [show (p * (∫ η in z₀..w, g₁ η) + ∫ η in z₀..w, (η - z₀) * g₂ η) -
        (p * g₁ z₀ * (w - z₀) + (1 / 2) * α * (w - z₀) ^ 2) = p * R₁ + R₂ by
      dsimp only [R₁, R₂]; ring]
    have hqR₁ : |p * R₁| ≤ (δ / 2) * (p * |w - z₀|) := by
      rw [abs_mul, abs_of_pos hp]; linarith [mul_le_mul_of_nonneg_left hw.2.1 hp.le]
    have hqR₂ : |R₂| ≤ (δ / 2) * (w - z₀) ^ 2 := hw.2.2
    have hprod : p * |w - z₀| ≤ p ^ 2 + (w - z₀) ^ 2 := by
      nlinarith [sq_nonneg (p - |w - z₀|), sq_abs (w - z₀)]
    linarith [abs_add_le (p * R₁) R₂, hqR₁, hqR₂,
      mul_le_mul_of_nonneg_left hprod (half_pos hδ_pos).le, mul_nonneg hδ_pos.le (sq_nonneg p)]
  have hineq := hopt_p.2 (w_comp p) hwU.1
  have herr_z := (abs_le.mp (h_err (z p) hzU)).1
  have herr_w := (abs_le.mp (h_err (w_comp p) hwU)).2
  have hw_sub : w_comp p - z₀ = -c * p := by dsimp only [w_comp]; ring
  rw [hw_sub] at herr_w
  have hqid : p * g₁ z₀ * (z p - z₀) + (1 / 2) * α * (z p - z₀) ^ 2 -
      (p * g₁ z₀ * (-c * p) + (1 / 2) * α * (-c * p) ^ 2) =
      (1 / 2) * α * ((z p - z₀) + c * p) ^ 2 := by rw [hαc]; ring
  have hdist : dist ((z p - z₀) / p) (-g₁ z₀ / g₂ z₀) = |(z p - z₀) / p + c| := by
    rw [Real.dist_eq]; dsimp only [c, α]; congr 1; ring
  rw [hdist]
  exact quad_squeeze_arith hg₂_pos hδ_pos hε hp (min_le_left _ _)
    ((le_div_iff₀ hden).mp (min_le_right _ _)) (by linarith)

/-- Lebesgue differentiation on `(0, ∞)` for locally interval-integrable functions on `[0, ∞)`:
for almost every `x > 0`, `z ↦ ∫ η in 0..z, g η` has derivative `g x` at `x`. -/
theorem ae_hasDerivAt_primitive_Ioi {g : ℝ → ℝ}
    (hg : ∀ R ≥ 0, IntervalIntegrable g volume 0 R) :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      HasDerivAt (fun z ↦ ∫ η in (0 : ℝ)..z, g η) (g x) x := by
  have hall : ∀ᵐ x ∂volume, ∀ n : ℕ, x ∈ Set.uIcc (0 : ℝ) (n + 1) →
      ∀ c ∈ Set.uIcc (0 : ℝ) (n + 1), HasDerivAt (fun z ↦ ∫ η in c..z, g η) (g x) x :=
    ae_all_iff.mpr fun n ↦ (hg (n + 1) (by positivity)).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_mem measurableSet_Ioi, ae_restrict_of_ae hall] with x hx hderiv
  let n : ℕ := ⌊x⌋₊
  have hx_mem : x ∈ Set.uIcc (0 : ℝ) (n + 1) := by
    rw [Set.uIcc_of_le (by positivity)]; exact ⟨hx.le, (Nat.lt_floor_add_one x).le⟩
  exact hderiv n hx_mem 0 Set.left_mem_uIcc

end VariationalHelpers

/-! ### 1. Initial-Condition Verification as `t → 0⁺` -/

section InitialTrace

variable {ρ₀ u₀ ρ_b u_b : ℝ → ℝ}
  (hρ₀_meas : Measurable ρ₀) (hu₀_meas : Measurable u₀)
  (hρ₀_pos : ∀ x ≥ 0, 0 < ρ₀ x)
  (hρ₀_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R))
  (hu₀_bdd : Bornology.IsBounded (u₀ '' Set.Ici 0))
  (hρb_meas : Measurable ρ_b) (hub_meas : Measurable u_b)
  (hρb_pos : ∀ t ≥ 0, 0 < ρ_b t) (hub_pos : ∀ t ≥ 0, 0 < u_b t)
  (hρb_bdd : ∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R))
  (hub_bdd : Bornology.IsBounded (u_b '' Set.Ici 0))

include hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd in
/-- Small-time limit of `initPotentialFun`: for `y ≥ 0` and `x ∈ ℝ`,
`F(y, x, t) → ∫ η in 0..y, (η - x) * ρ₀ η` as `t → 0⁺`. -/
theorem tendsto_initPotentialFun_nhdsGT_zero_time {y : ℝ} (hy : 0 ≤ y) (x : ℝ) :
    Tendsto (fun t ↦ initPotentialFun ρ₀ u₀ y x t) (𝓝[>] 0)
      (𝓝 (∫ η in (0 : ℝ)..y, (η - x) * ρ₀ η)) := by
  have hcont : Continuous (fun t ↦ initPotentialFun ρ₀ u₀ y x t) :=
    (continuousOn_initPotentialFun hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd).comp_continuous
      (continuous_const.prodMk (continuous_const.prodMk continuous_id)) fun _ ↦ hy
  have h0 : initPotentialFun ρ₀ u₀ y x 0 = ∫ η in (0 : ℝ)..y, (η - x) * ρ₀ η := by
    simp [initPotentialFun_apply]
  rw [← h0]
  exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

include hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd
  hub_bdd

/-- For every interior point `x > 0`, the initial potential strictly dominates the boundary
potential (`F(x, t) < G(x, t)`) eventually as `t → 0⁺`. -/
theorem eventually_initPotential_lt_bdryPotential_nhdsGT_zero_time {x : ℝ} (hx : 0 < x) :
    ∀ᶠ t in 𝓝[>] 0, initPotential ρ₀ u₀ x t < bdryPotential ρ_b u_b x t := by
  have hF : Tendsto (fun t ↦ initPotential ρ₀ u₀ x t) (𝓝[>] 0) (𝓝 (initPotential ρ₀ u₀ x 0)) :=
    (((continuous_initPotential hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd).comp
      (continuous_const.prodMk continuous_id)).continuousAt (x := 0)).tendsto.mono_left
      nhdsWithin_le_nhds
  have hG : Tendsto (fun t ↦ bdryPotential ρ_b u_b x t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_bdryPotential_nhdsGT_zero_time hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx.le
  have hneg := initPotential_zero_time_neg (u₀ := u₀) hρ₀_meas hρ₀_pos hρ₀_bdd hx
  filter_upwards [(hG.sub hF).eventually
    (lt_mem_nhds (by linarith : 0 < 0 - initPotential ρ₀ u₀ x 0))] with t ht
  linarith [Set.mem_Ioi.mp ht]

/-- Pointwise initial-mass trace: for every `x ≥ 0`,
`massPotential ρ₀ u₀ ρ_b u_b x t → ∫ y in 0..x, ρ₀ y` as `t → 0⁺`. -/
theorem tendsto_massPotential_nhdsGT_zero_time {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun t ↦ massPotential ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0)
      (𝓝 (∫ y in (0 : ℝ)..x, ρ₀ y)) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp only [intervalIntegral.integral_same]
    have hc := continuousOn_primitive_Ici
      fun _ hτ ↦ intervalIntegrable_zero_rhob_mul_ub hρb_meas hub_meas hρb_bdd hub_bdd hτ
    have h0 : Tendsto (fun t ↦ -∫ η in (0 : ℝ)..t, ρ_b η * u_b η) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((hc 0 le_rfl).mono Set.Ioi_subset_Ici_self).tendsto.neg
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (massPotential_zero_eq ht.le hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).symm
  · have hc := continuousOn_primitive_Ici
      fun _ hy ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hy
    have hy_lim := tendsto_yMin_nhdsGT_zero_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx
    have hcomp : Tendsto (fun t ↦ ∫ y in (0 : ℝ)..yMin ρ₀ u₀ x t, ρ₀ y) (𝓝[>] 0)
        (𝓝 (∫ y in (0 : ℝ)..x, ρ₀ y)) :=
      (hc x hx).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy_lim
        (Filter.Eventually.of_forall fun t ↦
          yMin_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd x t))
    refine hcomp.congr' ?_
    filter_upwards [eventually_initPotential_lt_bdryPotential_nhdsGT_zero_time hρ₀_meas hu₀_meas
      hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx_pos] with t hlt
    exact (massPotential_of_pos_of_le hx_pos hlt.le).symm

/-- Distributional initial-density trace on `(0, ∞)`: for every `C¹` test function `φ` with
compact support contained in `(0, ∞)`,
`∫ x, φ x ∂(densityMeasure t) → ∫ x in Ioi 0, φ x * ρ₀ x` as `t → 0⁺`. -/
theorem tendsto_integral_densityMeasure_nhdsGT_zero_time {φ : ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 1 φ) (hφ_supp : HasCompactSupport φ)
    (hφ_pos : tsupport φ ⊆ Set.Ioi 0) :
    Tendsto (fun t ↦ ∫ x, φ x ∂densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) (𝓝[>] 0)
      (𝓝 (∫ x in Set.Ioi 0, φ x * ρ₀ x)) := by
  have hderiv_cont : Continuous (deriv φ) := hφ_diff.continuous_deriv_one
  have hsupp_deriv : tsupport (deriv φ) ⊆ tsupport φ := tsupport_deriv_subset
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mp
    hφ_supp.isCompact.isBounded
  set B := max 1 (R + 1)
  have hB_pos : (0 : ℝ) < B := by positivity
  have htsupp_Ioo : tsupport φ ⊆ Set.Ioo 0 B := fun x hx ↦ by
    have hball := hR_sub hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hball
    exact ⟨hφ_pos hx, lt_of_le_of_lt ((le_abs_self x).trans hball)
      ((lt_add_one R).trans_le (le_max_right 1 (R + 1)))⟩
  have hφ_out : ∀ x ∉ Set.Ioc (0 : ℝ) B, φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ hx ⟨(htsupp_Ioo hm).1, (htsupp_Ioo hm).2.le⟩
  have hdφ_out : ∀ x ∉ Set.Ioc (0 : ℝ) B, deriv φ x = 0 := fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦
      hx ⟨(htsupp_Ioo (hsupp_deriv hm)).1, (htsupp_Ioo (hsupp_deriv hm)).2.le⟩
  obtain ⟨Cφ, hCφ0, hCφ⟩ : ∃ C ≥ 0, ∀ x, |deriv φ x| ≤ C := by
    obtain ⟨M, hM⟩ := (HasCompactSupport.of_support_subset_isCompact hφ_supp
      ((subset_tsupport _).trans hsupp_deriv)).exists_bound_of_continuous hderiv_cont
    exact ⟨max 0 M, le_max_left 0 M, fun x ↦ by
      simpa [Real.norm_eq_abs] using (hM x).trans (le_max_right 0 M)⟩
  rcases exists_abs_u₀_le hu₀_bdd with ⟨M₀, hM₀_nn, hu₀_bound⟩
  set Cm := max (∫ η in (0 : ℝ)..1, ρ_b η * u_b η) (∫ η in (0 : ℝ)..(B + M₀), ρ₀ η)
  have hm_bound : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ x ≤ B,
      |massPotential ρ₀ u₀ ρ_b u_b x t| ≤ Cm := fun t ht x hxB ↦ by
    have hbox := massPotential_mem_Icc_of_mem_box hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd zero_le_one hxB ht.1.le ht.2.le
    have hyB_nn := yMax_nonneg hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd B t
    have hyB_le : yMax ρ₀ u₀ B t ≤ B + M₀ := by
      have hm := initArgmin_subset_Icc hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hu₀_bound B t
        (yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd B t)
      rw [abs_of_pos ht.1] at hm
      have htM : t * M₀ ≤ M₀ := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right ht.2.le hM₀_nn
      exact hm.2.trans (max_le (by positivity) (by linarith))
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hyB_nn)
      (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hyB_nn (add_nonneg hB_pos.le hM₀_nn))
    have hnn : 0 ≤ ∫ η in yMax ρ₀ u₀ B t..(B + M₀), ρ₀ η :=
      intervalIntegral.integral_nonneg hyB_le fun η hη ↦ (hρ₀_pos η (hyB_nn.trans hη.1)).le
    have hm_lo : -Cm ≤ massPotential ρ₀ u₀ ρ_b u_b x t := by
      have h1 : (∫ η in (0 : ℝ)..1, ρ_b η * u_b η) ≤ Cm := le_max_left _ _
      linarith [hbox.1]
    have hm_hi : massPotential ρ₀ u₀ ρ_b u_b x t ≤ Cm := by
      have h2 : (∫ η in (0 : ℝ)..(B + M₀), ρ₀ η) ≤ Cm := le_max_right _ _
      linarith [hbox.2, hadj, hnn]
    exact abs_le.mpr ⟨hm_lo, hm_hi⟩
  have heq_meas : ∀ t : ℝ,
      (∫ x, φ x ∂densityMeasure hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t) =
      -∫ x, deriv φ x * massPotential ρ₀ u₀ ρ_b u_b x t := fun t ↦ by
    rw [← integral_interiorMassMeasure_eq_neg_integral_deriv_mul hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd
      hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd t hφ_diff hφ_supp hφ_pos,
      interiorMassMeasure_def, ← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx0 : x ∈ Set.Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem hx0]
    · simp [Set.indicator_of_notMem hx0, hφ_out x fun h ↦ hx0 h.1]
  let lim_fn : ℝ → ℝ := fun x ↦ deriv φ x * ∫ y in (0 : ℝ)..max 0 x, ρ₀ y
  have hdom : Tendsto (fun t ↦ ∫ x, deriv φ x * massPotential ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0)
      (𝓝 (∫ x, lim_fn x)) := by
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      ((Set.Ioc 0 B).indicator fun _ ↦ Cφ * Cm) ?_ ?_
      ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc)
      ?_
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have hm_meas := (measurable_massPotential_prod_Ici hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
        hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd).comp
        (((continuous_id.prodMk continuous_const).subtype_mk fun _ ↦
          ⟨trivial, ht.1.le⟩).measurable)
      exact (hderiv_cont.measurable.mul hm_meas).aestronglyMeasurable
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      refine Filter.Eventually.of_forall fun x ↦ ?_
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) B
      · rw [Real.norm_eq_abs, abs_mul, Set.indicator_of_mem hx]
        exact mul_le_mul (hCφ x) (hm_bound t ht x hx.2) (abs_nonneg _) hCφ0
      · simp [hdφ_out x hx, Set.indicator_of_notMem hx]
    · refine Filter.Eventually.of_forall fun x ↦ ?_
      rcases le_or_gt 0 x with hx0 | hx_neg
      · dsimp only [lim_fn]; rw [max_eq_right hx0]
        exact tendsto_const_nhds.mul (tendsto_massPotential_nhdsGT_zero_time hρ₀_meas hu₀_meas
          hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx0)
      · simp [lim_fn, hdφ_out x fun h ↦ hx_neg.not_gt h.1]
  have hibp : -(∫ x, lim_fn x) = ∫ x in Set.Ioi 0, φ x * ρ₀ x := by
    have hρB := intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hB_pos.le
    have hf_ac : AbsolutelyContinuousOnInterval φ 0 B :=
      hφ_diff.contDiffOn.absolutelyContinuousOnInterval
    have hG_ac : AbsolutelyContinuousOnInterval (fun x ↦ ∫ y in (0 : ℝ)..x, ρ₀ y) 0 B :=
      hρB.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc
    have hff' : ∀ᵐ x, x ∈ Set.uIoc 0 B → HasDerivAt φ (deriv φ x) x :=
      Filter.Eventually.of_forall fun x _ ↦
        (hφ_diff.differentiable one_ne_zero).differentiableAt.hasDerivAt
    have hGG' : ∀ᵐ x, x ∈ Set.uIoc 0 B →
        HasDerivAt (fun z ↦ ∫ y in (0 : ℝ)..z, ρ₀ y) (ρ₀ x) x := by
      filter_upwards [hρB.ae_hasDerivAt_integral] with x hx hm
      exact hx (Set.uIoc_subset_uIcc hm) 0 Set.left_mem_uIcc
    have hparts := hf_ac.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hG_ac hff' hGG'
    have hφ0 : φ 0 = 0 := hφ_out 0 (by simp)
    have hφB : φ B = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ (htsupp_Ioo hm).2.ne rfl
    rw [hφ0, hφB, zero_mul, zero_mul, sub_self, zero_sub, intervalIntegral.integral_of_le
      hB_pos.le, intervalIntegral.integral_of_le hB_pos.le] at hparts
    have hlhs : (∫ x, lim_fn x) = ∫ x in Set.Ioc (0 : ℝ) B,
        deriv φ x * ∫ y in (0 : ℝ)..x, ρ₀ y := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) B
      · simp [Set.indicator_of_mem hx, lim_fn, max_eq_right hx.1.le]
      · simp [Set.indicator_of_notMem hx, lim_fn, hdφ_out x hx]
    have hrhs : (∫ x in Set.Ioc (0 : ℝ) B, φ x * ρ₀ x) = ∫ x in Set.Ioi 0, φ x * ρ₀ x := by
      rw [← MeasureTheory.integral_indicator measurableSet_Ioc,
        ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      by_cases hxB : x ∈ Set.Ioc (0 : ℝ) B
      · simp [Set.indicator_of_mem hxB, Set.indicator_of_mem (Set.mem_Ioi.mpr hxB.1)]
      · by_cases hx0 : x ∈ Set.Ioi (0 : ℝ) <;>
          simp [Set.indicator_of_notMem hxB, hx0, hφ_out x hxB]
    linarith
  simpa [heq_meas, hibp] using hdom.neg

/-- Deterministic initial-velocity trace at any interior Lebesgue differentiation point `x₀ > 0`
where the primitives of `ρ₀` and `u₀ * ρ₀` have derivatives `ρ₀ x₀` and `u₀ x₀ * ρ₀ x₀`:
`velocity ρ₀ u₀ ρ_b u_b x₀ t → u₀ x₀` as `t → 0⁺`. -/
theorem tendsto_velocity_nhdsGT_zero_time_of_hasDerivAt {x₀ : ℝ} (hx₀ : 0 < x₀)
    (hd_ρ : HasDerivAt (fun y ↦ ∫ η in (0 : ℝ)..y, ρ₀ η) (ρ₀ x₀) x₀)
    (hd_uρ : HasDerivAt (fun y ↦ ∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η) (u₀ x₀ * ρ₀ x₀) x₀) :
    Tendsto (fun t ↦ velocity ρ₀ u₀ ρ_b u_b x₀ t) (𝓝[>] 0) (𝓝 (u₀ x₀)) := by
  have hvar : ∀ y : ℝ → ℝ, (∀ t, y t ∈ initArgmin ρ₀ u₀ x₀ t) →
      ∀ᶠ t in 𝓝[>] 0, 0 ≤ y t ∧ ∀ w ≥ 0,
        t * (∫ η in x₀..y t, u₀ η * ρ₀ η) + (∫ η in x₀..y t, (η - x₀) * ρ₀ η) ≤
          t * (∫ η in x₀..w, u₀ η * ρ₀ η) + (∫ η in x₀..w, (η - x₀) * ρ₀ η) := fun y hy ↦ by
    refine Filter.Eventually.of_forall fun t ↦ ⟨(hy t).1, fun w hw ↦ ?_⟩
    have hmin : initPotentialFun ρ₀ u₀ (y t) x₀ t ≤ initPotentialFun ρ₀ u₀ w x₀ t :=
      (hy t).2.trans_le (initPotential_le hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hw x₀ t)
    have hsplit : ∀ z ≥ 0, initPotentialFun ρ₀ u₀ z x₀ t - initPotentialFun ρ₀ u₀ x₀ x₀ t =
        t * (∫ η in x₀..z, u₀ η * ρ₀ η) + ∫ η in x₀..z, (η - x₀) * ρ₀ η := fun z hz ↦ by
      rw [initPotentialFun_sub_eq_intervalIntegral hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hx₀.le hz
        x₀ t]
      have h1 : IntervalIntegrable (fun η ↦ t * (u₀ η * ρ₀ η)) volume x₀ z :=
        (intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hx₀.le hz).const_mul t
      have h2 := (intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hx₀.le hz).continuousOn_mul
        ((by fun_prop : Continuous fun η : ℝ ↦ η - x₀).continuousOn)
      have heq : (fun η ↦ (t * u₀ η + η - x₀) * ρ₀ η) =
          fun η ↦ t * (u₀ η * ρ₀ η) + (η - x₀) * ρ₀ η := by ext η; ring
      rw [heq, intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    linarith [hsplit (y t) (hy t).1, hsplit w hw]
  have hρ_x₀ : 0 < ρ₀ x₀ := hρ₀_pos x₀ hx₀.le
  have hratio : -(u₀ x₀ * ρ₀ x₀) / ρ₀ x₀ = -u₀ x₀ := by
    rw [neg_div, mul_div_cancel_right₀ _ hρ_x₀.ne']
  have hmin_lim := tendsto_sub_div_of_quadratic_variational (g₁ := fun η ↦ u₀ η * ρ₀ η) (g₂ := ρ₀)
    (fun _ hu _ hv ↦ intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hu hv)
    (fun _ hu _ hv ↦ intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hu hv) hx₀ hρ_x₀ hd_uρ hd_ρ
    (tendsto_yMin_nhdsGT_zero_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₀.le)
    (hvar (yMin ρ₀ u₀ x₀) fun t ↦ yMin_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      x₀ t)
  have hmax_lim := tendsto_sub_div_of_quadratic_variational (g₁ := fun η ↦ u₀ η * ρ₀ η) (g₂ := ρ₀)
    (fun _ hu _ hv ↦ intervalIntegrable_u₀_mul_ρ₀ hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hu hv)
    (fun _ hu _ hv ↦ intervalIntegrable_ρ₀ hρ₀_meas hρ₀_bdd hu hv) hx₀ hρ_x₀ hd_uρ hd_ρ
    (tendsto_yMax_nhdsGT_zero_time hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₀.le)
    (hvar (yMax ρ₀ u₀ x₀) fun t ↦ yMax_mem_initArgmin hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
      x₀ t)
  rw [hratio] at hmin_lim hmax_lim
  have hlow : Tendsto (fun t ↦ (x₀ - yMax ρ₀ u₀ x₀ t) / t) (𝓝[>] 0) (𝓝 (u₀ x₀)) := by
    simpa [← neg_div, neg_sub] using hmax_lim.neg
  have hhigh : Tendsto (fun t ↦ (x₀ - yMin ρ₀ u₀ x₀ t) / t) (𝓝[>] 0) (𝓝 (u₀ x₀)) := by
    simpa [← neg_div, neg_sub] using hmin_lim.neg
  have hev_lt := eventually_initPotential_lt_bdryPotential_nhdsGT_zero_time hρ₀_meas hu₀_meas
    hρ₀_pos hρ₀_bdd hu₀_bdd hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx₀
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hev_lt] with t ht hlt
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₀.ne' ht hlt).1
  · filter_upwards [self_mem_nhdsWithin, hev_lt] with t ht hlt
    exact (velocity_squeeze_of_init_lt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd hx₀.ne' ht hlt).2

/-- Almost-everywhere initial-velocity trace on `(0, ∞)`: for Lebesgue-almost-every `x > 0`,
`velocity ρ₀ u₀ ρ_b u_b x t → u₀ x` as `t → 0⁺`. -/
theorem ae_tendsto_velocity_nhdsGT_zero_time :
    ∀ᵐ x ∂(volume.restrict (Set.Ioi 0)),
      Tendsto (fun t ↦ velocity ρ₀ u₀ ρ_b u_b x t) (𝓝[>] 0) (𝓝 (u₀ x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_hasDerivAt_primitive_Ioi (fun _ hR ↦ intervalIntegrable_ρ₀_zero hρ₀_meas hρ₀_bdd hR),
    ae_hasDerivAt_primitive_Ioi (fun _ hR ↦
      intervalIntegrable_u₀_mul_ρ₀_zero hρ₀_meas hu₀_meas hρ₀_bdd hu₀_bdd hR)] with x hx h1 h2
  exact tendsto_velocity_nhdsGT_zero_time_of_hasDerivAt hρ₀_meas hu₀_meas hρ₀_pos hρ₀_bdd hu₀_bdd
    hρb_meas hub_meas hρb_pos hub_pos hρb_bdd hub_bdd hx h1 h2

end InitialTrace

/-! ### 2. Active Initial-Trace Non-Vacuity Witness -/

section InitialWitness

/-- Active non-vacuity witness jointly satisfying all standing initial-boundary hypotheses together
with an interior Lebesgue differentiation point `x₀ > 0` on distinct initial and boundary
velocities `u₀ x₀ ≠ u_b 0`. -/
theorem exists_admissible_initialTrace_witness :
    ∃ (ρ₀ u₀ ρ_b u_b : ℝ → ℝ) (x₀ : ℝ),
      0 < x₀ ∧ u₀ x₀ ≠ u_b 0 ∧
      Measurable ρ₀ ∧ Measurable u₀ ∧ (∀ z ≥ 0, 0 < ρ₀ z) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ₀ '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u₀ '' Set.Ici 0) ∧
      Measurable ρ_b ∧ Measurable u_b ∧ (∀ s ≥ 0, 0 < ρ_b s) ∧ (∀ s ≥ 0, 0 < u_b s) ∧
      (∀ R ≥ 0, Bornology.IsBounded (ρ_b '' Set.Icc 0 R)) ∧
      Bornology.IsBounded (u_b '' Set.Ici 0) ∧
      HasDerivAt (fun y ↦ ∫ η in (0 : ℝ)..y, ρ₀ η) (ρ₀ x₀) x₀ ∧
      HasDerivAt (fun y ↦ ∫ η in (0 : ℝ)..y, u₀ η * ρ₀ η) (u₀ x₀ * ρ₀ x₀) x₀ := by
  let c1 : ℝ → ℝ := fun _ ↦ 1
  let c2 : ℝ → ℝ := fun _ ↦ 2
  have hb1_Icc : ∀ R ≥ 0, Bornology.IsBounded (c1 '' Set.Icc 0 R) := fun _ _ ↦
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq, c1]⟩
  have hb1_Ici : Bornology.IsBounded (c1 '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨1, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq, c1]⟩
  have hb2_Ici : Bornology.IsBounded (c2 '' Set.Ici 0) :=
    Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)) |>.mpr
      ⟨2, by rintro _ ⟨_, _, rfl⟩; norm_num [Metric.mem_closedBall, Real.dist_eq, c2]⟩
  have hd1 : HasDerivAt (fun y ↦ ∫ _ in (0 : ℝ)..y, (1 : ℝ)) 1 1 :=
    intervalIntegral.integral_hasDerivAt_right intervalIntegrable_const
      stronglyMeasurable_const.stronglyMeasurableAtFilter continuousAt_const
  have hd2 : HasDerivAt (fun y ↦ ∫ _ in (0 : ℝ)..y, (2 : ℝ) * 1) (2 * 1) 1 :=
    intervalIntegral.integral_hasDerivAt_right intervalIntegrable_const
      stronglyMeasurable_const.stronglyMeasurableAtFilter continuousAt_const
  exact ⟨c1, c2, c1, c1, 1, zero_lt_one, by norm_num [c1, c2], measurable_const, measurable_const,
    fun _ _ ↦ zero_lt_one, hb1_Icc, hb2_Ici, measurable_const, measurable_const,
    fun _ _ ↦ zero_lt_one, fun _ _ ↦ zero_lt_one, hb1_Icc, hb1_Ici, hd1, hd2⟩

end InitialWitness

end Papers.arxiv_2104_10537
