module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "Isochronicity in 1 DOF",
   arXiv:2112.15063, https://arxiv.org/abs/2112.15063, DOI:
   https://doi.org/10.1134/s1560354722020010. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2112_15063.PoissonLieSeries

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc

/-!
# Polar Level Radius, Reality Symmetry, and Real-Analyticity

Foundation for the analytic area-period proof in D. Treschev, *Isochronicity in 1 DOF*
(`arXiv:2112.15063v1`): polar level-curve radius `polarRadius`, enclosed action area
`polarActionArea`, reality symmetry `star (c (β₁, β₂)) = c (β₂, β₁)` from real-valuedness,
real-valuedness of `sigmaSum`, and real-analyticity of `H` at `(0, 0)`, proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2112_15063.polarRadius`, `Papers.arxiv_2112_15063.polarActionArea`
- `Papers.arxiv_2112_15063.conj_coeff_eq_swap_of_real_series`
- `Papers.arxiv_2112_15063.sigmaSum_im_eq_zero`
- `Papers.arxiv_2112_15063.exists_contDiffAt_two_of_convergent_series`
- `Papers.arxiv_2112_15063.analyticOnNhd_prod_of_differentiableAt_slices`
- `Papers.arxiv_2112_15063.eqOn_ball_of_real_slice_eq_zero`

## Source correspondence

From `main.tex` (`arXiv:2112.15063v1`):
- §1.2 (`\label{H2=zz}`–`\label{eq_conj}`, lines 181–231): polar level radius, action area,
  reality symmetry, and analyticity of the convergent planar Hamiltonian series.
-/

public section

namespace Papers.arxiv_2112_15063

open Complex Filter Finset MeasureTheory Set
open scoped ContDiff Nat Topology

/-! ### 1. Polar Level Radius, Action Area, and Slice Analyticity Utilities -/

/-- Polar level-curve radius `R(ρ, θ)` solving `H(√2 R cos θ, √2 R sin θ) = 2π ρ ^ 2` near `0`,
taking the infimal nonnegative solution for `ρ ≥ 0` and supremal nonpositive solution for
`ρ < 0`. -/
@[expose] noncomputable def polarRadius (H : ℝ × ℝ → ℝ) (ρ θ : ℝ) : ℝ :=
  if 0 ≤ ρ then
    sInf {R : ℝ | 0 ≤ R ∧
      H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) = 2 * Real.pi * ρ ^ 2}
  else
    sSup {R : ℝ | R ≤ 0 ∧
      H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) = 2 * Real.pi * ρ ^ 2}

/-- Definitional equation for `polarRadius`. -/
theorem polarRadius_def (H : ℝ × ℝ → ℝ) :
    polarRadius H = fun ρ θ ↦
      if 0 ≤ ρ then
        sInf {R : ℝ | 0 ≤ R ∧
          H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) = 2 * Real.pi * ρ ^ 2}
      else
        sSup {R : ℝ | R ≤ 0 ∧
          H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) = 2 * Real.pi * ρ ^ 2} :=
  rfl

/-- Evaluation formula for `polarRadius`. -/
@[simp, grind =]
theorem polarRadius_apply (H : ℝ × ℝ → ℝ) (ρ θ : ℝ) :
    polarRadius H ρ θ =
      if 0 ≤ ρ then
        sInf {R : ℝ | 0 ≤ R ∧
          H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) = 2 * Real.pi * ρ ^ 2}
      else
        sSup {R : ℝ | R ≤ 0 ∧
          H (Real.sqrt 2 * R * Real.cos θ, Real.sqrt 2 * R * Real.sin θ) = 2 * Real.pi * ρ ^ 2} :=
  rfl

/-- Polar action area `A(ρ) = ∫ θ in 0..2π, R(ρ, θ) ^ 2` enclosed by the level curve
`H = 2π ρ ^ 2`. -/
@[expose] noncomputable def polarActionArea (H : ℝ × ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..(2 * Real.pi), polarRadius H ρ θ ^ 2

/-- Definitional equation for `polarActionArea`. -/
theorem polarActionArea_def (H : ℝ × ℝ → ℝ) :
    polarActionArea H = fun ρ ↦ ∫ θ in (0 : ℝ)..(2 * Real.pi), polarRadius H ρ θ ^ 2 := rfl

/-- Evaluation formula for `polarActionArea`. -/
@[simp, grind =]
theorem polarActionArea_apply (H : ℝ × ℝ → ℝ) (ρ : ℝ) :
    polarActionArea H ρ = ∫ θ in (0 : ℝ)..(2 * Real.pi), polarRadius H ρ θ ^ 2 := rfl

private noncomputable def hHigherSeries (c : ℕ × ℕ → ℂ) (q : ℂ × ℂ) : ℂ :=
  ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, c β.1 * q.1 ^ β.1.1 * q.2 ^ β.1.2

private noncomputable def hComplexSeries (c : ℕ × ℕ → ℂ) (q : ℂ × ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ) * q.1 * q.2 + hHigherSeries c q

private noncomputable def toComplexCoordsC (p : ℂ × ℂ) : ℂ × ℂ :=
  ((p.1 + Complex.I * p.2) / (Real.sqrt 2 : ℝ),
   (p.1 - Complex.I * p.2) / (Real.sqrt 2 : ℝ))

private lemma toComplexCoordsC_ofReal (x y : ℝ) :
    toComplexCoordsC ((x : ℂ), (y : ℂ)) = toComplexCoords (x, y) := by
  simp [toComplexCoordsC, toComplexCoords_def]

/-- Norm bound `‖(toComplexCoords p).1‖ ≤ ‖p‖` and `‖(toComplexCoords p).2‖ ≤ ‖p‖` on `ℝ × ℝ`. -/
theorem norm_toComplexCoords_le (p : ℝ × ℝ) :
    ‖(toComplexCoords p).1‖ ≤ ‖p‖ ∧ ‖(toComplexCoords p).2‖ ≤ ‖p‖ := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have h1 : ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ≤ Real.sqrt 2 * ‖p‖ := by
    have hsq : ‖(p.1 : ℂ) + Complex.I * (p.2 : ℂ)‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      have hre : ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)).re = p.1 := by simp
      have him : ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)).im = p.2 := by simp
      rw [Complex.sq_norm, Complex.normSq_apply, hre, him]; ring
    have hp1_sq : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg p.1) (Real.norm_eq_abs p.1 ▸ norm_fst_le p) 2
    have hp2_sq : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg p.2) (Real.norm_eq_abs p.2 ▸ norm_snd_le p) 2
    have hle : p.1 ^ 2 + p.2 ^ 2 ≤ (Real.sqrt 2 * ‖p‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt zero_le_two]; linarith
    nlinarith [norm_nonneg ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)), mul_nonneg hs2.le (norm_nonneg p)]
  have h2 : ‖(p.1 : ℂ) - Complex.I * (p.2 : ℂ)‖ ≤ Real.sqrt 2 * ‖p‖ := by
    have hconj : (p.1 : ℂ) - Complex.I * (p.2 : ℂ) =
        star ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) := by
      apply Complex.ext <;> simp
    rw [hconj, norm_star]; exact h1
  rw [toComplexCoords_def]
  refine ⟨?_, ?_⟩
  · simpa [norm_div, Complex.norm_real, Real.norm_of_nonneg hs2.le] using
      (div_le_div_of_nonneg_right h1 hs2.le).trans_eq (by field_simp [hs2.ne'])
  · simpa [norm_div, Complex.norm_real, Real.norm_of_nonneg hs2.le] using
      (div_le_div_of_nonneg_right h2 hs2.le).trans_eq (by field_simp [hs2.ne'])

private lemma summable_hHigherSeries {c : ℕ × ℕ → ℂ} {r : ℝ}
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    {q : ℂ × ℂ} (hq1 : ‖q.1‖ ≤ r) (hq2 : ‖q.2‖ ≤ r) :
    Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ c β.1 * q.1 ^ β.1.1 * q.2 ^ β.1.2 := by
  have hr : 0 ≤ r := (norm_nonneg q.1).trans hq1
  refine .of_norm_bounded hconv fun β ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc, pow_add]
  gcongr

/-- Hartogs-type joint analyticity on a product of open sets `U ×ˢ V ⊆ ℂ × ℂ` from joint
continuity and separate complex differentiability in each coordinate. -/
theorem analyticOnNhd_prod_of_differentiableAt_slices {f : ℂ × ℂ → ℂ}
    {U V : Set ℂ} (hf : ContinuousOn f (U ×ˢ V)) (hU : IsOpen U) (hV : IsOpen V)
    (h1 : ∀ z ∈ U, ∀ w ∈ V, DifferentiableAt ℂ (fun ζ ↦ f (ζ, w)) z)
    (h2 : ∀ z ∈ U, ∀ w ∈ V, DifferentiableAt ℂ (fun w' ↦ f (z, w')) w) :
    AnalyticOnNhd ℂ f (U ×ˢ V) := by
  let e : (Fin 2 → ℂ) ≃L[ℂ] ℂ × ℂ :=
    { toLinearEquiv :=
        { toFun := fun z ↦ (z 0, z 1)
          invFun := fun q i ↦ if i = 0 then q.1 else q.2
          left_inv := fun z ↦ by ext i; fin_cases i <;> simp
          right_inv := fun q ↦ by simp
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      continuous_toFun := (continuous_apply 0).prodMk (continuous_apply 1)
      continuous_invFun := continuous_pi fun i ↦ by
        fin_cases i <;> simp [continuous_fst, continuous_snd] }
  let S : Set (Fin 2 → ℂ) := e ⁻¹' (U ×ˢ V)
  have hS_open : IsOpen S := (hU.prod hV).preimage e.continuous
  have hg_cont : ContinuousOn (f ∘ e) S := hf.comp e.continuous.continuousOn (mapsTo_preimage _ _)
  have hg_an : AnalyticOnNhd ℂ (f ∘ e) S := by
    refine hg_cont.analyticOnNhd_of_differentiableAt_update hS_open fun y hy i ↦ ?_
    have hy' : (y 0, y 1) ∈ U ×ˢ V := hy
    fin_cases i
    · simpa [Function.comp_def, e] using h1 (y 0) hy'.1 (y 1) hy'.2
    · simpa [Function.comp_def, e] using h2 (y 0) hy'.1 (y 1) hy'.2
  intro q hq
  have hcomp : f = (f ∘ e) ∘ e.symm := by ext x; simp
  rw [hcomp]
  exact (hg_an (e.symm q) (by simpa [S] using hq)).comp (e.symm.analyticAt q)

private lemma analyticOnNhd_hHigherSeries {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) :
    AnalyticOnNhd ℂ (hHigherSeries c) (Metric.ball (0 : ℂ × ℂ) r) := by
  let F : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℂ × ℂ → ℂ := fun β q ↦ c β.1 * q.1 ^ β.1.1 * q.2 ^ β.1.2
  have hF_le : ∀ β (q : ℂ × ℂ), q ∈ Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r →
      ‖F β q‖ ≤ ‖c β.1‖ * r ^ (β.1.1 + β.1.2) := fun β q hq ↦ by
    have hq1 : ‖q.1‖ ≤ r :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hq.1 : ‖q.1‖ < r).le
    have hq2 : ‖q.2‖ ≤ r :=
      (by simpa [Metric.mem_ball, dist_zero_right] using hq.2 : ‖q.2‖ < r).le
    dsimp only [F]; rw [norm_mul, norm_mul, norm_pow, norm_pow, mul_assoc, pow_add]; gcongr
  have hcont : ContinuousOn (hHigherSeries c) (Metric.ball (0 : ℂ) r ×ˢ Metric.ball (0 : ℂ) r) :=
    continuousOn_tsum (fun β ↦ by fun_prop) hconv hF_le
  have han := analyticOnNhd_prod_of_differentiableAt_slices hcont Metric.isOpen_ball
    Metric.isOpen_ball
    (fun z hz w hw ↦ (differentiableOn_tsum_of_summable_norm hconv (fun β ↦ by fun_prop)
      Metric.isOpen_ball fun β ζ hζ ↦ hF_le β (ζ, w) ⟨hζ, hw⟩).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz))
    (fun z hz w hw ↦ (differentiableOn_tsum_of_summable_norm hconv (fun β ↦ by fun_prop)
      Metric.isOpen_ball fun β w' hw' ↦ hF_le β (z, w') ⟨hz, hw'⟩).differentiableAt
      (Metric.isOpen_ball.mem_nhds hw))
  intro q hq
  have hq_lt : ‖q‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hq
  exact han q ⟨by simpa [Metric.mem_ball, dist_zero_right] using (norm_fst_le q).trans_lt hq_lt,
    by simpa [Metric.mem_ball, dist_zero_right] using (norm_snd_le q).trans_lt hq_lt⟩

private lemma analyticOnNhd_hComplexSeries {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) :
    AnalyticOnNhd ℂ (hComplexSeries c) (Metric.ball (0 : ℂ × ℂ) r) :=
  ((analyticOnNhd_const.mul analyticOnNhd_fst).mul analyticOnNhd_snd).add
    (analyticOnNhd_hHigherSeries hr hconv)

private lemma frequently_ofReal_ne_zero : ∃ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z.im = 0 := by
  have htend : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
    · simpa [Function.comp_def] using
        (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Complex.ofReal_ne_zero]
      positivity
  exact htend.frequently (Frequently.of_forall fun n ↦ Complex.ofReal_im _)

/-- Identity theorem on `Metric.ball 0 δ`: a complex-analytic function on `Metric.ball 0 δ` that
vanishes on the real interval `(-δ, δ)` vanishes on the entire disk. -/
theorem eqOn_ball_of_real_slice_eq_zero {f : ℂ → ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hf : AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) δ))
    (hreal : ∀ t : ℝ, |t| < δ → f t = 0) :
    ∀ z ∈ Metric.ball (0 : ℂ) δ, f z = 0 := by
  intro z hz
  refine hf.eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_ball (0 : ℂ) δ).isPreconnected (Metric.mem_ball_self hδ) ?_ hz
  have hball : Metric.ball (0 : ℂ) δ ∈ 𝓝[≠] (0 : ℂ) :=
    nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ)
  refine (frequently_ofReal_ne_zero.and_eventually hball).mono fun w ⟨hw_im, hw_b⟩ ↦ ?_
  have hw_eq : ((w.re : ℝ) : ℂ) = w := Complex.ext rfl hw_im.symm
  have hre_lt : |w.re| < δ :=
    (abs_re_le_norm w).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw_b)
  rw [← hw_eq]
  exact hreal w.re hre_lt

/-- Orthogonality integral `∫ θ in 0..2π, exp (m * I * θ) = if m = 0 then 2π else 0`
for `m : ℤ`. -/
theorem integral_exp_int_mul_I (m : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp ((m : ℂ) * Complex.I * (θ : ℂ))) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  split_ifs with hm
  · subst hm; simp
  · have hc : (m : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.I_ne_zero
    rw [integral_exp_mul_complex hc,
      show (m : ℂ) * Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, zero_div]

private lemma fourier_extract_hHigherSeries {d : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖d β.1‖ * r ^ (β.1.1 + β.1.2))
    (hzero : ∀ q ∈ Metric.ball (0 : ℂ × ℂ) (r / 4), hHigherSeries d q = 0) :
    ∀ β₁ β₂ : ℕ, 3 ≤ β₁ + β₂ → d (β₁, β₂) = 0 := by
  intro β₁ β₂ hβ
  let ρ : ℝ := r / 8
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_lt : ρ < r / 4 := by dsimp [ρ]; linarith
  have hρ_le_r : ρ ≤ r := by dsimp [ρ]; linarith
  let F : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℝ → ℝ → ℂ := fun β θ₁ θ₂ ↦
    d β.1 * ((ρ : ℂ) * Complex.exp (Complex.I * θ₁)) ^ β.1.1 *
      ((ρ : ℂ) * Complex.exp (Complex.I * θ₂)) ^ β.1.2 *
      Complex.exp (-((β₁ : ℂ) * Complex.I * θ₁)) *
      Complex.exp (-((β₂ : ℂ) * Complex.I * θ₂))
  have hnorm_exp : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := fun x ↦ by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x
  have hnorm_exp_neg : ∀ (k : ℕ) (x : ℝ), ‖Complex.exp (-((k : ℂ) * Complex.I * (x : ℂ)))‖ = 1 :=
    fun k x ↦ by
      have hrew : -((k : ℂ) * Complex.I * (x : ℂ)) = ((-(k * x) : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hrew, Complex.norm_exp_ofReal_mul_I]
  let B : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℝ := fun β ↦ ‖d β.1‖ * ρ ^ (β.1.1 + β.1.2)
  have hB_sum : Summable B := by
    refine .of_nonneg_of_le (fun β ↦ by positivity) (fun β ↦ ?_) hconv
    dsimp [B]; gcongr
  have hF_le : ∀ β θ₁ θ₂, ‖F β θ₁ θ₂‖ ≤ B β := fun β θ₁ θ₂ ↦ by
    dsimp only [F, B]
    simp only [norm_mul, norm_pow, hnorm_exp, Complex.norm_real,
      Real.norm_of_nonneg hρ_pos.le, mul_one]
    have hexp1 : ‖Complex.exp (-((β₁ : ℂ) * Complex.I * (θ₁ : ℂ)))‖ = 1 := hnorm_exp_neg β₁ θ₁
    have hexp2 : ‖Complex.exp (-((β₂ : ℂ) * Complex.I * (θ₂ : ℂ)))‖ = 1 := hnorm_exp_neg β₂ θ₂
    rw [hexp1, hexp2, mul_one, mul_one, mul_assoc, ← pow_add]
  have hinner_zero : ∀ θ₁ : ℝ,
      (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), ∑' β, F β θ₁ θ₂) = 0 := fun θ₁ ↦ by
    have hpt : ∀ θ₂ : ℝ, ∑' β, F β θ₁ θ₂ = 0 := fun θ₂ ↦ by
      let q : ℂ × ℂ := ((ρ : ℂ) * Complex.exp (Complex.I * θ₁),
        (ρ : ℂ) * Complex.exp (Complex.I * θ₂))
      have hq_mem : q ∈ Metric.ball (0 : ℂ × ℂ) (r / 4) := by
        simp only [Metric.mem_ball, dist_zero_right, q, Prod.norm_def, max_lt_iff, norm_mul,
          hnorm_exp, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
        exact ⟨hρ_lt, hρ_lt⟩
      have hrew : (fun β ↦ F β θ₁ θ₂) = fun β ↦
          (d β.1 * q.1 ^ β.1.1 * q.2 ^ β.1.2) *
            (Complex.exp (-((β₁ : ℂ) * Complex.I * θ₁)) *
              Complex.exp (-((β₂ : ℂ) * Complex.I * θ₂))) := by
        ext β; dsimp [F, q]; ring
      rw [hrew, tsum_mul_right, show (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
        d β.1 * q.1 ^ β.1.1 * q.2 ^ β.1.2) = hHigherSeries d q from rfl, hzero q hq_mem, zero_mul]
    simp [hpt]
  have hinner_hasSum : ∀ θ₁ : ℝ,
      HasSum (fun β ↦ ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F β θ₁ θ₂) 0 := fun θ₁ ↦ by
    rw [← hinner_zero θ₁]
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun β _ ↦ B β) (fun β ↦ (by fun_prop : Continuous (F β θ₁)).aestronglyMeasurable)
      (fun β ↦ ae_of_all _ fun θ₂ _ ↦ hF_le β θ₁ θ₂)
      (ae_of_all _ fun _ _ ↦ hB_sum) intervalIntegrable_const
      (ae_of_all _ fun θ₂ _ ↦ (Summable.of_norm_bounded hB_sum fun β ↦ hF_le β θ₁ θ₂).hasSum)
  have hF_eval : ∀ β θ₁,
      (∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F β θ₁ θ₂) =
        if β.1.2 = β₂ then
          ((2 * Real.pi : ℝ) : ℂ) * d β.1 * (ρ : ℂ) ^ (β.1.1 + β.1.2) *
            Complex.exp ((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * Complex.I * θ₁)
        else 0 := fun β θ₁ ↦ by
    have hrew : (fun θ₂ : ℝ ↦ F β θ₁ θ₂) = fun θ₂ : ℝ ↦
        (d β.1 * (ρ : ℂ) ^ (β.1.1 + β.1.2) *
          Complex.exp ((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * Complex.I * θ₁)) *
        Complex.exp ((((β.1.2 : ℤ) - (β₂ : ℤ) : ℤ) : ℂ) * Complex.I * θ₂) := by
      ext θ₂
      dsimp only [F]
      rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      have he1 : Complex.exp ((β.1.1 : ℂ) * (Complex.I * ↑θ₁)) *
          Complex.exp (-((β₁ : ℂ) * Complex.I * ↑θ₁)) =
          Complex.exp ((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * Complex.I * ↑θ₁) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have he2 : Complex.exp ((β.1.2 : ℂ) * (Complex.I * ↑θ₂)) *
          Complex.exp (-((β₂ : ℂ) * Complex.I * ↑θ₂)) =
          Complex.exp ((((β.1.2 : ℤ) - (β₂ : ℤ) : ℤ) : ℂ) * Complex.I * ↑θ₂) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc
        d β.1 * ((ρ : ℂ) ^ β.1.1 * Complex.exp ((β.1.1 : ℂ) * (I * ↑θ₁))) *
            ((ρ : ℂ) ^ β.1.2 * Complex.exp ((β.1.2 : ℂ) * (I * ↑θ₂))) *
            Complex.exp (-((β₁ : ℂ) * I * ↑θ₁)) * Complex.exp (-((β₂ : ℂ) * I * ↑θ₂))
          = d β.1 * ((ρ : ℂ) ^ β.1.1 * (ρ : ℂ) ^ β.1.2) *
              (Complex.exp ((β.1.1 : ℂ) * (I * ↑θ₁)) * Complex.exp (-((β₁ : ℂ) * I * ↑θ₁))) *
              (Complex.exp ((β.1.2 : ℂ) * (I * ↑θ₂)) * Complex.exp (-((β₂ : ℂ) * I * ↑θ₂))) := by
            ring
        _ = d β.1 * (ρ : ℂ) ^ (β.1.1 + β.1.2) *
              Complex.exp ((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * I * ↑θ₁) *
              Complex.exp ((((β.1.2 : ℤ) - (β₂ : ℤ) : ℤ) : ℂ) * I * ↑θ₂) := by
            rw [← pow_add, he1, he2]
    rw [hrew, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
    by_cases h1 : β.1.2 = β₂
    · have h2 : (β.1.2 : ℤ) - (β₂ : ℤ) = 0 := sub_eq_zero.mpr (by exact_mod_cast h1)
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
        ite_eq_left_iff.mpr fun hc ↦ absurd h2 hc]
      ring
    · have h2 : (β.1.2 : ℤ) - (β₂ : ℤ) ≠ 0 := fun hc ↦ h1 (Int.ofNat.inj (sub_eq_zero.mp hc))
      rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
        ite_eq_right_iff.mpr fun hc ↦ absurd hc h2, mul_zero]
  let G : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} → ℝ → ℂ := fun β θ₁ ↦
    ∫ θ₂ in (0 : ℝ)..(2 * Real.pi), F β θ₁ θ₂
  have hG_le : ∀ β θ₁, ‖G β θ₁‖ ≤ (2 * Real.pi) * B β := fun β θ₁ ↦ by
    dsimp only [G]
    rw [hF_eval]
    split_ifs
    · rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg Real.two_pi_pos.le, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hρ_pos.le]
      have hexp1 : ‖Complex.exp ((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * Complex.I * ↑θ₁)‖ = 1 := by
        have hrw : (((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * Complex.I * ↑θ₁ =
            (((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℝ) * θ₁ : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [hrw, Complex.norm_exp_ofReal_mul_I]
      rw [hexp1, mul_one, mul_assoc]
    · simp only [norm_zero]; exact mul_nonneg Real.two_pi_pos.le (by dsimp [B]; positivity)
  have hG_cont : ∀ β, Continuous (G β) := fun β ↦ by
    have hfun : G β = fun θ₁ : ℝ ↦ if β.1.2 = β₂ then
        ((2 * Real.pi : ℝ) : ℂ) * d β.1 * (ρ : ℂ) ^ (β.1.1 + β.1.2) *
          Complex.exp ((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * Complex.I * (θ₁ : ℂ))
      else 0 := funext (hF_eval β)
    rw [hfun]
    split_ifs <;> fun_prop
  have houter_hasSum :
      HasSum (fun β ↦ ∫ θ₁ in (0 : ℝ)..(2 * Real.pi), G β θ₁)
        (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), (0 : ℂ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun β _ ↦ (2 * Real.pi) * B β)
      (fun β ↦ (hG_cont β).aestronglyMeasurable)
      (fun β ↦ ae_of_all _ fun θ₁ _ ↦ hG_le β θ₁)
      (ae_of_all _ fun _ _ ↦ hB_sum.mul_left (2 * Real.pi))
      intervalIntegrable_const
      (ae_of_all _ fun θ₁ _ ↦ hinner_hasSum θ₁)
  have hG_int : ∀ β, (∫ θ₁ in (0 : ℝ)..(2 * Real.pi), G β θ₁) =
      if β = ⟨(β₁, β₂), hβ⟩ then
        ((2 * Real.pi : ℝ) : ℂ) ^ 2 * d (β₁, β₂) * (ρ : ℂ) ^ (β₁ + β₂)
      else 0 := fun β ↦ by
    have hfun : G β = fun θ₁ : ℝ ↦ if β.1.2 = β₂ then
        ((2 * Real.pi : ℝ) : ℂ) * d β.1 * (ρ : ℂ) ^ (β.1.1 + β.1.2) *
          Complex.exp ((((β.1.1 : ℤ) - (β₁ : ℤ) : ℤ) : ℂ) * Complex.I * (θ₁ : ℂ))
      else 0 := funext (hF_eval β)
    rw [hfun]
    by_cases h2 : β.1.2 = β₂
    · simp only [h2, ↓reduceIte, intervalIntegral.integral_const_mul, integral_exp_int_mul_I]
      by_cases h1 : ((β.1.1 : ℤ) - (β₁ : ℤ)) = 0
      · have hb1 : β.1.1 = β₁ := Int.ofNat.inj (sub_eq_zero.mp h1)
        have hbeq : β = ⟨(β₁, β₂), hβ⟩ := Subtype.ext (Prod.ext hb1 h2)
        rw [ite_eq_left_iff.mpr fun hc ↦ absurd h1 hc,
          ite_eq_left_iff.mpr fun hc ↦ absurd hbeq hc, hbeq]
        ring
      · have hbne : β ≠ ⟨(β₁, β₂), hβ⟩ := fun hc ↦
          h1 (sub_eq_zero.mpr (by exact_mod_cast congrArg (·.1.1) hc))
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
          ite_eq_right_iff.mpr fun hc ↦ absurd hc hbne, mul_zero]
    · have hbne : β ≠ ⟨(β₁, β₂), hβ⟩ := fun hc ↦ h2 (congrArg (·.1.2) hc)
      simp [h2, hbne]
  have htsum := houter_hasSum.tsum_eq
  simp only [intervalIntegral.integral_zero, hG_int, tsum_ite_eq] at htsum
  have hpi_ne : ((2 * Real.pi : ℝ) : ℂ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
  have hρ_ne : (ρ : ℂ) ^ (β₁ + β₂) ≠ 0 :=
    pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
  exact (mul_eq_zero.mp ((mul_eq_zero.mp htsum).resolve_right hρ_ne)).resolve_left hpi_ne

/-! ### 2. Reality Symmetry and Analyticity of Convergent Planar Hamiltonians -/

/-- From a real-valued planar Hamiltonian `H` agreeing with
`π (x ^ 2 + y ^ 2) + ∑_{|β| ≥ 3} c_β z^{β₁} z̄^{β₂}` on `Metric.ball 0 r`, the complex Taylor
coefficients satisfy `star (c (β₁, β₂)) = c (β₂, β₁)` for all `3 ≤ β₁ + β₂`. -/
theorem conj_coeff_eq_swap_of_real_series {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    ∀ β₁ β₂ : ℕ, 3 ≤ β₁ + β₂ → star (c (β₁, β₂)) = c (β₂, β₁) := by
  let c' : ℕ × ℕ → ℂ := fun β ↦ star (c (β.2, β.1))
  let swapSub : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ≃ {β : ℕ × ℕ // 3 ≤ β.1 + β.2} :=
    { toFun := fun β ↦ ⟨(β.1.2, β.1.1), by lia⟩
      invFun := fun β ↦ ⟨(β.1.2, β.1.1), by lia⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hconv' : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ‖c' β.1‖ * r ^ (β.1.1 + β.1.2) :=
    ((Equiv.summable_iff swapSub).mpr hconv).congr fun β ↦ by simp [c', swapSub, add_comm]
  have h_real_eq : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      hComplexSeries c (toComplexCoords p) = hComplexSeries c' (toComplexCoords p) :=
    fun p hp ↦ by
    have h2 : hComplexSeries c (toComplexCoords p) = ((H p : ℝ) : ℂ) := by
      rw [hH p hp, hComplexSeries, hHigherSeries, ← H2_real_eq p]
    have hconj_coord : (toComplexCoords p).2 = star (toComplexCoords p).1 := by
      rw [toComplexCoords_def]
      apply Complex.ext <;> simp [div_eq_mul_inv]
    have hnorm := norm_toComplexCoords_le p
    have hpr : ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hsum := summable_hHigherSeries hconv (hnorm.1.trans hpr.le) (hnorm.2.trans hpr.le)
    have hstar : star (hComplexSeries c (toComplexCoords p)) =
        hComplexSeries c' (toComplexCoords p) := by
      simp only [hComplexSeries, hHigherSeries, star_add, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      have hsum_star := hsum.hasSum.map (starRingEnd ℂ) continuous_star
      rw [← hsum_star.tsum_eq]
      congr 1
      · rw [hconj_coord]; simp; ring
      · rw [← Equiv.tsum_eq swapSub]
        refine tsum_congr fun β ↦ ?_
        simp only [Function.comp_apply, swapSub, Equiv.coe_fn_mk, c', map_mul, map_pow,
          hconj_coord, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
    calc
      hComplexSeries c (toComplexCoords p) = ((H p : ℝ) : ℂ) := h2
      _ = star ((H p : ℝ) : ℂ) := by simp
      _ = star (hComplexSeries c (toComplexCoords p)) := by rw [h2]
      _ = hComplexSeries c' (toComplexCoords p) := hstar
  let Φ : ℂ × ℂ → ℂ := fun p ↦
    hComplexSeries c (toComplexCoordsC p) - hComplexSeries c' (toComplexCoordsC p)
  have hto_an : ∀ p : ℂ × ℂ, AnalyticAt ℂ toComplexCoordsC p := fun p ↦ by
    have h1 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (q.1 + Complex.I * q.2) * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹)
        p := (analyticAt_fst.add (analyticAt_const.mul analyticAt_snd)).mul analyticAt_const
    have h2 : AnalyticAt ℂ (fun q : ℂ × ℂ ↦ (q.1 - Complex.I * q.2) * (((Real.sqrt 2 : ℝ) : ℂ))⁻¹)
        p := (analyticAt_fst.sub (analyticAt_const.mul analyticAt_snd)).mul analyticAt_const
    exact (h1.prod h2).congr
      (Eventually.of_forall fun q ↦ by simp [toComplexCoordsC, div_eq_mul_inv])
  have htc_ball : ∀ p ∈ Metric.ball (0 : ℂ × ℂ) (r / 2),
      toComplexCoordsC p ∈ Metric.ball (0 : ℂ × ℂ) r := fun p hp ↦ by
    have hp2 : ‖p‖ < r / 2 := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hp1 : ‖p.1‖ < r / 2 := (norm_fst_le p).trans_lt hp2
    have hp2' : ‖p.2‖ < r / 2 := (norm_snd_le p).trans_lt hp2
    have h1 : ‖p.1 + Complex.I * p.2‖ < r :=
      (norm_add_le _ _).trans_lt (by simpa [norm_mul, Complex.norm_I] using
        (add_lt_add hp1 hp2').trans_eq (by ring))
    have h2 : ‖p.1 - Complex.I * p.2‖ < r :=
      (norm_sub_le _ _).trans_lt (by simpa [norm_mul, Complex.norm_I] using
        (add_lt_add hp1 hp2').trans_eq (by ring))
    simp only [Metric.mem_ball, dist_zero_right, toComplexCoordsC, Prod.norm_def, max_lt_iff,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le]
    exact ⟨(div_le_self (norm_nonneg _) hs2_ge).trans_lt h1,
      (div_le_self (norm_nonneg _) hs2_ge).trans_lt h2⟩
  have hΦ_an : AnalyticOnNhd ℂ Φ (Metric.ball (0 : ℂ × ℂ) (r / 2)) := fun p hp ↦
    ((analyticOnNhd_hComplexSeries hr hconv _ (htc_ball p hp)).comp (hto_an p)).sub
      ((analyticOnNhd_hComplexSeries hr hconv' _ (htc_ball p hp)).comp (hto_an p))
  have hΦ_zero : ∀ x ∈ Metric.ball (0 : ℂ) (r / 2), ∀ y ∈ Metric.ball (0 : ℂ) (r / 2),
      Φ (x, y) = 0 := by
    have h1 : ∀ x : ℝ, |x| < r / 2 → ∀ y ∈ Metric.ball (0 : ℂ) (r / 2), Φ ((x : ℂ), y) = 0 := by
      intro x hx y hy
      exact eqOn_ball_of_real_slice_eq_zero (f := fun z ↦ Φ ((x : ℂ), z)) (half_pos hr)
        (fun z hz ↦ (hΦ_an ((x : ℂ), z) (by
          simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
            Complex.norm_real, Real.norm_eq_abs]
          exact ⟨hx, by simpa [Metric.mem_ball, dist_zero_right] using hz⟩)).comp
          (f := fun w : ℂ ↦ ((x : ℂ), w)) (analyticAt_const.prod analyticAt_id))
        (fun t ht ↦ by
          have hmem : ((x, t) : ℝ × ℝ) ∈ Metric.ball (0 : ℝ × ℝ) r := by
            simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff,
              Real.norm_eq_abs]
            exact ⟨hx.trans (half_lt_self hr), ht.trans (half_lt_self hr)⟩
          dsimp only [Φ]
          rw [toComplexCoordsC_ofReal, sub_eq_zero]
          exact h_real_eq (x, t) hmem) y hy
    intro x hx y hy
    exact eqOn_ball_of_real_slice_eq_zero (f := fun z ↦ Φ (z, y)) (half_pos hr)
      (fun z hz ↦ (hΦ_an (z, y) (by
        simp only [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
        exact ⟨by simpa [Metric.mem_ball, dist_zero_right] using hz,
          by simpa [Metric.mem_ball, dist_zero_right] using hy⟩)).comp
        (f := fun w : ℂ ↦ (w, y)) (analyticAt_id.prod analyticAt_const))
      (fun t ht ↦ h1 t ht y hy) x hx
  have hdiff_conv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      ‖(c β.1 - c' β.1)‖ * r ^ (β.1.1 + β.1.2) := by
    refine .of_nonneg_of_le (fun _ ↦ by positivity) (fun β ↦ ?_) (hconv.add hconv')
    calc
      ‖c β.1 - c' β.1‖ * r ^ (β.1.1 + β.1.2)
        ≤ (‖c β.1‖ + ‖c' β.1‖) * r ^ (β.1.1 + β.1.2) := by gcongr; exact norm_sub_le _ _
      _ = ‖c β.1‖ * r ^ (β.1.1 + β.1.2) + ‖c' β.1‖ * r ^ (β.1.1 + β.1.2) := add_mul _ _ _
  have hΔ_zero : ∀ q ∈ Metric.ball (0 : ℂ × ℂ) (r / 4),
      hHigherSeries (fun β ↦ c β - c' β) q = 0 := fun q hq ↦ by
    have hq_lt : ‖q‖ < r / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hq
    let p := fromComplexCoords q
    have hs2_ge : (1 : ℝ) ≤ Real.sqrt 2 := by
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
    have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
    have hp1 : p.1 ∈ Metric.ball (0 : ℂ) (r / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [p]
      rw [fromComplexCoords_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hs2_pos.le]
      refine (div_le_self (norm_nonneg _) hs2_ge).trans_lt ?_
      exact (norm_add_le _ _).trans_lt
        (((add_lt_add ((norm_fst_le q).trans_lt hq_lt) ((norm_snd_le q).trans_lt hq_lt))).trans_eq
          (by ring))
    have hp2 : p.2 ∈ Metric.ball (0 : ℂ) (r / 2) := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [p]
      rw [fromComplexCoords_def, norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hs2_pos.le]
      refine (div_le_self (norm_nonneg _) hs2_ge).trans_lt ?_
      exact (norm_sub_le _ _).trans_lt
        (((add_lt_add ((norm_fst_le q).trans_lt hq_lt) ((norm_snd_le q).trans_lt hq_lt))).trans_eq
          (by ring))
    have htc : toComplexCoordsC p = q := by
      simpa [toComplexCoordsC, p] using toComplexCoords_fromComplexCoords q
    have h0 := hΦ_zero p.1 hp1 p.2 hp2
    simp only [Φ, htc, hComplexSeries] at h0
    have hq1_le : ‖q.1‖ ≤ r := ((norm_fst_le q).trans hq_lt.le).trans (by linarith)
    have hq2_le : ‖q.2‖ ≤ r := ((norm_snd_le q).trans hq_lt.le).trans (by linarith)
    have hs1 := summable_hHigherSeries hconv hq1_le hq2_le
    have hs2 := summable_hHigherSeries hconv' hq1_le hq2_le
    have hsub : hHigherSeries (fun β ↦ c β - c' β) q =
        hHigherSeries c q - hHigherSeries c' q := by
      dsimp only [hHigherSeries]
      rw [← hs1.tsum_sub hs2]
      refine tsum_congr fun β ↦ by ring
    rw [hsub]; linear_combination h0
  intro β₁ β₂ hβ
  have heq0 := fourier_extract_hHigherSeries hr hdiff_conv hΔ_zero β₂ β₁ (by lia)
  have hsub0 : c (β₂, β₁) - star (c (β₁, β₂)) = 0 := by simpa [c'] using heq0
  exact (sub_eq_zero.mp hsub0).symm

/-- Under the reality symmetry `star (c (β₁, β₂)) = c (β₂, β₁)` for `3 ≤ β₁ + β₂`, every
Taylor-monomial sum `sigmaSum c d k` has zero imaginary part. -/
theorem sigmaSum_im_eq_zero {c : ℕ × ℕ → ℂ}
    (hconj : ∀ β₁ β₂ : ℕ, 3 ≤ β₁ + β₂ → star (c (β₁, β₂)) = c (β₂, β₁)) (d k : ℕ) :
    (sigmaSum c d k).im = 0 := by
  suffices hst : star (sigmaSum c d k) = sigmaSum c d k by
    have := congrArg Complex.im hst
    simp only [Complex.star_def, Complex.conj_im] at this
    linarith
  rw [sigmaSum_apply, star_mul, star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal,
    mul_comm _ (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ k)]
  refine congrArg (((2 * Real.pi : ℝ) : ℂ)⁻¹ ^ k * ·) ?_
  rw [map_sum]
  let inv : (Fin k → ℕ × ℕ) ≃ (Fin k → ℕ × ℕ) :=
    { toFun := fun β j ↦ ((β j).2, (β j).1)
      invFun := fun β j ↦ ((β j).2, (β j).1)
      left_inv := fun β ↦ by ext j <;> simp
      right_inv := fun β ↦ by ext j <;> simp }
  refine Finset.sum_equiv inv (fun β ↦ ?_) (fun β hβ ↦ ?_)
  · simp only [mem_sigmaIndexSet_iff, inv, Equiv.coe_fn_mk]
    exact ⟨fun ⟨h3, h1, h2⟩ ↦ ⟨fun j ↦ by have := h3 j; lia, h2, h1⟩,
      fun ⟨h3, h1, h2⟩ ↦ ⟨fun j ↦ by have := h3 j; lia, h2, h1⟩⟩
  · rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h3 := (mem_sigmaIndexSet_iff.mp hβ).1 j
    simpa [Complex.star_def, inv] using hconj (β j).1 (β j).2 h3

private noncomputable def toComplexCoordsCLM : (ℝ × ℝ) →L[ℝ] (ℂ × ℂ) :=
  ((Real.sqrt 2)⁻¹ • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) +
      (Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ))))).prod
  ((Real.sqrt 2)⁻¹ • (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) -
      (Complex.I • (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)))))

private lemma toComplexCoordsCLM_apply (p : ℝ × ℝ) :
    toComplexCoordsCLM p = toComplexCoords p := by
  rw [toComplexCoords_def]
  refine Prod.ext ?_ ?_ <;>
  · simp only [toComplexCoordsCLM, ContinuousLinearMap.prod_apply, smul_apply, add_apply,
      sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', Complex.ofRealCLM_apply, Complex.real_smul,
      Complex.ofReal_inv]
    ring

private lemma norm_hHigherSeries_le_sq {c : ℕ × ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    {p : ℝ × ℝ} (hp : ‖p‖ ≤ r) :
    ‖hHigherSeries c (toComplexCoords p)‖ ≤
      (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * (‖p‖ / r) ^ 2 := by
  have hn := norm_toComplexCoords_le p
  have hsum := summable_hHigherSeries hconv (hn.1.trans hp) (hn.2.trans hp)
  have hterm : ∀ β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
      ‖c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2‖ ≤
        (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * (‖p‖ / r) ^ 2 := fun β ↦ by
    rw [norm_mul, norm_mul, norm_pow, norm_pow]
    have hpow1 : ‖(toComplexCoords p).1‖ ^ β.1.1 * ‖(toComplexCoords p).2‖ ^ β.1.2 ≤
        ‖p‖ ^ (β.1.1 + β.1.2) := by
      rw [pow_add]; gcongr
      · exact hn.1
      · exact hn.2
    obtain ⟨m, hm⟩ : ∃ m, β.1.1 + β.1.2 = m + 2 := ⟨β.1.1 + β.1.2 - 2, by have := β.2; lia⟩
    have hpow2 : ‖p‖ ^ (β.1.1 + β.1.2) ≤ r ^ (β.1.1 + β.1.2) * (‖p‖ / r) ^ 2 := by
      rw [hm, pow_add, pow_add _ m 2]
      have hm_le : ‖p‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg p) hp m
      calc
        ‖p‖ ^ m * ‖p‖ ^ 2 ≤ r ^ m * ‖p‖ ^ 2 := by gcongr
        _ = r ^ m * r ^ 2 * (‖p‖ / r) ^ 2 := by field_simp [hr.ne']
    calc
      ‖c β.1‖ * ‖(toComplexCoords p).1‖ ^ β.1.1 * ‖(toComplexCoords p).2‖ ^ β.1.2
        = ‖c β.1‖ * (‖(toComplexCoords p).1‖ ^ β.1.1 * ‖(toComplexCoords p).2‖ ^ β.1.2) := by
          ring
      _ ≤ ‖c β.1‖ * ‖p‖ ^ (β.1.1 + β.1.2) := by gcongr
      _ ≤ ‖c β.1‖ * (r ^ (β.1.1 + β.1.2) * (‖p‖ / r) ^ 2) := by gcongr
      _ = (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * (‖p‖ / r) ^ 2 := by ring
  have hbound : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦
      (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * (‖p‖ / r) ^ 2 :=
    hconv.mul_right ((‖p‖ / r) ^ 2)
  refine (norm_tsum_le_tsum_norm hsum.norm).trans ?_
  calc
    (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
        ‖c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2‖)
      ≤ ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          (‖c β.1‖ * r ^ (β.1.1 + β.1.2)) * (‖p‖ / r) ^ 2 :=
        hsum.norm.tsum_le_tsum hterm hbound
    _ = (∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, ‖c β.1‖ * r ^ (β.1.1 + β.1.2)) *
          (‖p‖ / r) ^ 2 := tsum_mul_right

/-- Under `hconv` and `hH`, `H` is real-analytic on `Metric.ball 0 r`, and in particular
`ContDiffAt ℝ 2 H 0` and `fderiv ℝ H 0 = 0`. -/
theorem exists_contDiffAt_two_of_convergent_series {H : ℝ × ℝ → ℝ} {c : ℕ × ℕ → ℂ} {r : ℝ}
    (hr : 0 < r)
    (hconv : Summable fun β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2} ↦ ‖c β.1‖ * r ^ (β.1.1 + β.1.2))
    (hH : ∀ p ∈ Metric.ball (0 : ℝ × ℝ) r,
      ((H p : ℝ) : ℂ) = ((Real.pi * (p.1 ^ 2 + p.2 ^ 2) : ℝ) : ℂ) +
        ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2) :
    AnalyticOnNhd ℝ H (Metric.ball (0 : ℝ × ℝ) r) ∧ ContDiffAt ℝ 2 H 0 ∧ fderiv ℝ H 0 = 0 := by
  have hHon : AnalyticOnNhd ℝ H (Metric.ball (0 : ℝ × ℝ) r) := fun p hp ↦ by
    have hLp : toComplexCoordsCLM p ∈ Metric.ball (0 : ℂ × ℂ) r := by
      rw [toComplexCoordsCLM_apply, Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      have hn := norm_toComplexCoords_le p
      have hpr : ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
      exact ⟨hn.1.trans_lt hpr, hn.2.trans_lt hpr⟩
    have hc_an : AnalyticAt ℝ (fun q : ℝ × ℝ ↦ (hComplexSeries c (toComplexCoordsCLM q)).re) p :=
      Complex.reCLM.analyticAt _ |>.comp
        (((analyticOnNhd_hComplexSeries hr hconv (toComplexCoordsCLM p) hLp).restrictScalars
          (𝕜 := ℝ)).comp (toComplexCoordsCLM.analyticAt p))
    refine hc_an.congr ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hp] with q hq
    have h1 := congrArg Complex.re (hH q hq)
    rw [Complex.ofReal_re] at h1
    rw [toComplexCoordsCLM_apply, hComplexSeries, hHigherSeries, ← H2_real_eq q, ← h1]
  have hH0 : AnalyticAt ℝ H 0 := hHon 0 (Metric.mem_ball_self hr)
  have hcd2 : ContDiffAt ℝ 2 H 0 := hH0.contDiffAt (n := 2)
  have hfderiv0 : HasFDerivAt H (0 : (ℝ × ℝ) →L[ℝ] ℝ) 0 := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hH0_val : H 0 = 0 := by
      have h0 := congrArg Complex.re (hH 0 (Metric.mem_ball_self hr))
      have hz0 : toComplexCoords 0 = (0, 0) := by simp [toComplexCoords_def]
      have h3 : ∀ β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
          c β.1 * (0 : ℂ) ^ β.1.1 * (0 : ℂ) ^ β.1.2 = 0 := fun β ↦ by
        have : β.1.1 ≠ 0 ∨ β.1.2 ≠ 0 := by have := β.2; lia
        rcases this with h1 | h2
        · simp [zero_pow h1]
        · simp [zero_pow h2]
      simpa [hz0, h3] using h0
    simp only [zero_add, hH0_val, sub_zero, zero_apply]
    let S : ℝ := ∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2}, ‖c β.1‖ * r ^ (β.1.1 + β.1.2)
    have hS_nn : 0 ≤ S := tsum_nonneg fun β ↦ by positivity
    let C : ℝ := 2 * Real.pi + S / r ^ 2
    have hbig : (fun p : ℝ × ℝ ↦ H p) =O[𝓝 0] fun p : ℝ × ℝ ↦ ‖p‖ ^ 2 := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr] with p hp
      have hpr : ‖p‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hp
      have hre := congrArg Complex.re (hH p hp)
      rw [Complex.ofReal_re, Complex.add_re, Complex.ofReal_re] at hre
      have hre_le : ‖H p‖ ≤ |Real.pi * (p.1 ^ 2 + p.2 ^ 2)| +
          ‖hHigherSeries c (toComplexCoords p)‖ := by
        rw [Real.norm_eq_abs, hre]
        have hrem : |(∑' β : {β : ℕ × ℕ // 3 ≤ β.1 + β.2},
            c β.1 * (toComplexCoords p).1 ^ β.1.1 * (toComplexCoords p).2 ^ β.1.2).re| ≤
            ‖hHigherSeries c (toComplexCoords p)‖ :=
          Complex.abs_re_le_norm (hHigherSeries c (toComplexCoords p))
        exact (abs_add_le _ _).trans (add_le_add le_rfl hrem)
      have hq1 : |Real.pi * (p.1 ^ 2 + p.2 ^ 2)| ≤ 2 * Real.pi * ‖p‖ ^ 2 := by
        have hnn : 0 ≤ Real.pi * (p.1 ^ 2 + p.2 ^ 2) := by positivity
        rw [abs_of_nonneg hnn]
        have hp1 : p.1 ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg p.1) (Real.norm_eq_abs p.1 ▸ norm_fst_le p) 2
        have hp2 : p.2 ^ 2 ≤ ‖p‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg p.2) (Real.norm_eq_abs p.2 ▸ norm_snd_le p) 2
        nlinarith [Real.pi_pos]
      have hq2 := norm_hHigherSeries_le_sq hr hconv hpr.le
      rw [div_pow] at hq2
      have hnorm2 : ‖‖p‖ ^ 2‖ = ‖p‖ ^ 2 := by simp
      rw [hnorm2]
      calc
        ‖H p‖ ≤ 2 * Real.pi * ‖p‖ ^ 2 + S * (‖p‖ ^ 2 / r ^ 2) := hre_le.trans (add_le_add hq1 hq2)
        _ = C * ‖p‖ ^ 2 := by dsimp [C]; ring
    refine hbig.trans_isLittleO ?_
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hε] with p hp
    have hp_lt : ‖p‖ < ε := by simpa [Metric.mem_ball, dist_zero_right] using hp
    have hnorm2 : ‖‖p‖ ^ 2‖ = ‖p‖ ^ 2 := by simp
    rw [hnorm2, sq]
    exact mul_le_mul_of_nonneg_right hp_lt.le (norm_nonneg p)
  exact ⟨hHon, hcd2, hfderiv0.fderiv⟩

end Papers.arxiv_2112_15063
