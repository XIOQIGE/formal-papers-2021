module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Akanksha Saxena, J. P. Jaiswal, and K. R. Pardasani,
"Broadening the convergence domain of Seventh-order method satisfying Lipschitz and Hölder
conditions", arXiv:2112.04080v1, https://arxiv.org/abs/2112.04080v1. Original paper copyright (c)
2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2112_04080.LipschitzConvergence

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Examples and Concrete Applications (Section 4)

This module formalizes the scalar nonlinear equations from Section 1 (`\label{eqn:14}`) and
Section 4 (`Example 4.1` with Table 1 / `\label{tab:1}`, and `Example 4.2` with compiled
Table 2 / `\label{tab:5}`), verifies their exact derivatives, unboundedness of higher
derivatives, root locations, and convergence-radius intervals, applies `lip_local_convergence`
directly as joint non-vacuity witnesses, and provides a non-Lipschitz fractional Hölder
(`q = 1 / 2`) application of `holder_local_convergence`.

## Main declarations

- **Logarithmic motivating equation and Example 4.1**:
  - `ex1Fun`, `ex1FirstDeriv`, `ex1SecondDeriv`, `ex1ThirdDeriv`.
  - `hasDerivAt_ex1Fun`, `hasDerivAt_ex1FirstDeriv`, `hasDerivAt_ex1SecondDeriv`.
  - `ex1ThirdDeriv_unbounded`: unboundedness of the third derivative on `(-1 / 2, 5 / 2)`.
  - `ex1_lip_local_convergence`: application of `lip_local_convergence` on `(-1 / 2, 5 / 2)`
    with `ψ₀ = ψ = 97`, and `ex1_lip_local_convergence_paper_const` on `(0, 2)` with
    `ψ₀ = ψ = 96.6628`.
  - `ex1_table1_radii`: verified bounds for `ρ₁, ρ₂, ρ₃, ρ` matching Table 1 (`\label{tab:1}`).
- **Planck radiation law (Example 4.2)**:
  - `planckFun`, `planckRoot`, `planckRoot_spec`.
  - `planck_lip_local_convergence`: application of `lip_local_convergence` on `(3, 8)` with
    `κ₀ = 17 / 100`, `κ = 26 / 100`.
  - `planck_table5_radii`: verified bounds for `ρ₁, ρ₂, ρ₃, ρ` at `(0.0608658, 0.094888)`
    matching compiled Table 2 (`\label{tab:5}`).
- **Fractional Hölder witness (`q = 1 / 2`)**:
  - `holderFracFun`, `holderFrac_local_convergence`: application of `holder_local_convergence`
    at `q = 1 / 2`, `κ₀ = κ = 1`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2112.04080v1`):
- Section 1, Eq. (1.5) and Section 4, Example 4.1 (Table 1): `ex1Fun`, `ex1FirstDeriv`,
  `ex1SecondDeriv`, `ex1ThirdDeriv`, `ex1ThirdDeriv_unbounded`, `ex1_lip_local_convergence`,
  `ex1_table1_radii`.
- Section 4, Example 4.2 (Table 2): `planckFun`, `planckRoot`, `planck_lip_local_convergence`,
  `planck_table5_radii`.

## Formalization notes

See `Counterexamples.lean` and `README.md#formalization-notes` for the `f(0) = 0` root and the
`96.6628` vs. `96.662907...` endpoint bound in Example 4.1, and for the domain specification in
Example 4.2.
-/

@[expose] public section

open Set Metric Filter Topology Real

namespace Papers.arxiv_2112_04080.SeventhOrderConvergence

/-! ### 1. Positive-Part Power Derivative and Scalar Scaling Helpers -/

/-- Continuous linear equivalence `v ↦ c * v` on `ℝ` for `c ≠ 0`. -/
private noncomputable def scaleEquiv (c : ℝ) (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ where
  toFun := fun v ↦ c * v
  invFun := fun v ↦ c⁻¹ * v
  map_add' := fun x y ↦ mul_add c x y
  map_smul' := fun r x ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
  left_inv := fun x ↦ by field_simp
  right_inv := fun x ↦ by field_simp
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private lemma scaleEquiv_coe_eq (c : ℝ) (hc : c ≠ 0) :
    (scaleEquiv c hc : ℝ →L[ℝ] ℝ) = c • ContinuousLinearMap.id ℝ ℝ := by
  ext
  simp [scaleEquiv, smul_eq_mul]

private lemma norm_comp_scaleEquiv_symm (c : ℝ) (hc : c ≠ 0) (d : ℝ) :
    ‖((scaleEquiv c hc).symm : ℝ →L[ℝ] ℝ).comp (d • ContinuousLinearMap.id ℝ ℝ)‖ =
      |d| / |c| := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs]
    change |c⁻¹ * (d * v)| ≤ |d| / |c| * |v|
    rw [abs_mul, abs_mul, abs_inv]
    rw [show |c|⁻¹ * (|d| * |v|) = |d| / |c| * |v| by ring]
  · have h1 := ContinuousLinearMap.unit_le_opNorm
      (((scaleEquiv c hc).symm : ℝ →L[ℝ] ℝ).comp (d • ContinuousLinearMap.id ℝ ℝ))
      (1 : ℝ) (by norm_num)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs,
      mul_one] at h1
    change |c⁻¹ * d| ≤ _ at h1
    rw [abs_mul, abs_inv] at h1
    calc |d| / |c| = |c|⁻¹ * |d| := by ring
      _ ≤ _ := h1

/-- Derivative of `t ↦ (max t 0) ^ p` for `1 < p` at every `u : ℝ`. -/
theorem hasDerivAt_posPart_rpow {p : ℝ} (hp : 1 < p) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ p) (p * (max u 0) ^ (p - 1)) u := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp
  by_cases hu0 : u = 0
  · subst hu0
    rw [max_self, Real.zero_rpow hp1_pos.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hnorm : Tendsto (fun t : ℝ ↦ ‖t‖ ^ (p - 1)) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ ‖t‖ ^ (p - 1)) :=
        continuous_norm.rpow_const fun _ ↦ Or.inr hp1_pos.le
      have h0 : Tendsto (fun t : ℝ ↦ ‖t‖ ^ (p - 1)) (𝓝[≠] 0) (𝓝 (‖(0 : ℝ)‖ ^ (p - 1))) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa [Real.zero_rpow hp1_pos.ne'] using h0
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hnorm
    filter_upwards [self_mem_nhdsWithin] with t _
    rw [zero_add, max_self, Real.zero_rpow (by linarith), sub_zero, smul_eq_mul, norm_mul,
      norm_inv, Real.norm_of_nonneg (Real.rpow_nonneg (le_max_right t 0) p)]
    by_cases hle : t ≤ 0
    · rw [max_eq_right hle, Real.zero_rpow (by linarith), mul_zero]
      exact Real.rpow_nonneg (norm_nonneg _) _
    · have hpos : 0 < t := lt_of_not_ge hle
      rw [max_eq_left hpos.le, Real.norm_eq_abs, abs_of_pos hpos, inv_mul_eq_div,
        ← Real.rpow_sub_one hpos.ne']
  · rcases lt_or_gt_of_ne hu0 with hu | hu
    · have hev : (fun t : ℝ ↦ (max t 0) ^ p) =ᶠ[𝓝 u] (fun _ : ℝ ↦ (0 : ℝ)) := by
        filter_upwards [Iio_mem_nhds hu] with t ht
        rw [max_eq_right ht.le, Real.zero_rpow (by linarith)]
      have h0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 u := hasDerivAt_const u 0
      have hval : p * (max u 0) ^ (p - 1) = 0 := by
        rw [max_eq_right hu.le, Real.zero_rpow hp1_pos.ne', mul_zero]
      rw [hval]
      exact h0.congr_of_eventuallyEq hev
    · have hev : (fun t : ℝ ↦ (max t 0) ^ p) =ᶠ[𝓝 u] (fun t : ℝ ↦ t ^ p) := by
        filter_upwards [Ioi_mem_nhds hu] with t ht
        rw [max_eq_left ht.le]
      have hpow : HasDerivAt (fun t : ℝ ↦ t ^ p) (p * u ^ (p - 1)) u := by
        simpa using (hasDerivAt_id u).rpow_const (p := p) (Or.inl hu.ne')
      rw [max_eq_left hu.le]
      exact hpow.congr_of_eventuallyEq hev

/-! ### 2. Logarithmic Motivating Example (Example 4.1) -/

/-- Scalar function `f(x) = x³ log(x²) + x⁵ - x⁴` (`x ≠ 0`), `0` (`x = 0`). -/
noncomputable def ex1Fun (x : ℝ) : ℝ :=
  if x = 0 then 0 else x ^ 3 * Real.log (x ^ 2) + x ^ 5 - x ^ 4

/-- First derivative `f'(x) = 3 x² log(x²) + 5 x⁴ - 4 x³ + 2 x²` (`x ≠ 0`), `0` (`x = 0`). -/
noncomputable def ex1FirstDeriv (x : ℝ) : ℝ :=
  if x = 0 then 0 else 3 * x ^ 2 * Real.log (x ^ 2) + 5 * x ^ 4 - 4 * x ^ 3 + 2 * x ^ 2

/-- Second derivative `f''(x) = 6 x log(x²) + 20 x³ - 12 x² + 10 x` (`x ≠ 0`), `0` (`x = 0`). -/
noncomputable def ex1SecondDeriv (x : ℝ) : ℝ :=
  if x = 0 then 0 else 6 * x * Real.log (x ^ 2) + 20 * x ^ 3 - 12 * x ^ 2 + 10 * x

/-- Third derivative `f'''(x) = 6 log(x²) + 60 x² - 24 x + 22` for `x ≠ 0`. -/
noncomputable def ex1ThirdDeriv (x : ℝ) : ℝ :=
  6 * Real.log (x ^ 2) + 60 * x ^ 2 - 24 * x + 22

theorem ex1Fun_def (x : ℝ) :
    ex1Fun x = if x = 0 then 0 else x ^ 3 * Real.log (x ^ 2) + x ^ 5 - x ^ 4 := rfl

theorem ex1FirstDeriv_def (x : ℝ) :
    ex1FirstDeriv x =
      if x = 0 then 0 else 3 * x ^ 2 * Real.log (x ^ 2) + 5 * x ^ 4 - 4 * x ^ 3 + 2 * x ^ 2 := rfl

theorem ex1SecondDeriv_def (x : ℝ) :
    ex1SecondDeriv x =
      if x = 0 then 0 else 6 * x * Real.log (x ^ 2) + 20 * x ^ 3 - 12 * x ^ 2 + 10 * x := rfl

theorem ex1ThirdDeriv_def (x : ℝ) :
    ex1ThirdDeriv x = 6 * Real.log (x ^ 2) + 60 * x ^ 2 - 24 * x + 22 := rfl

@[simp] theorem ex1Fun_zero : ex1Fun 0 = 0 := by simp [ex1Fun]

@[simp] theorem ex1Fun_one : ex1Fun 1 = 0 := by norm_num [ex1Fun]

@[simp] theorem ex1FirstDeriv_zero : ex1FirstDeriv 0 = 0 := by simp [ex1FirstDeriv]

@[simp] theorem ex1FirstDeriv_one : ex1FirstDeriv 1 = 3 := by norm_num [ex1FirstDeriv]

@[simp] theorem ex1SecondDeriv_zero : ex1SecondDeriv 0 = 0 := by simp [ex1SecondDeriv]

theorem ex1Fun_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ex1Fun x = x ^ 3 * Real.log (x ^ 2) + x ^ 5 - x ^ 4 := by
  simp [ex1Fun, hx]

theorem ex1FirstDeriv_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ex1FirstDeriv x = 3 * x ^ 2 * Real.log (x ^ 2) + 5 * x ^ 4 - 4 * x ^ 3 + 2 * x ^ 2 := by
  simp [ex1FirstDeriv, hx]

theorem ex1SecondDeriv_eq_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    ex1SecondDeriv x = 6 * x * Real.log (x ^ 2) + 20 * x ^ 3 - 12 * x ^ 2 + 10 * x := by
  simp [ex1SecondDeriv, hx]

/-- Exact first derivative of `ex1Fun` at every `x : ℝ`. -/
theorem hasDerivAt_ex1Fun (x : ℝ) : HasDerivAt ex1Fun (ex1FirstDeriv x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [ex1FirstDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hcont : Continuous (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2) + t ^ 4 - t ^ 3) :=
      ((Real.continuous_mul_log.comp (continuous_pow 2)).add (continuous_pow 4)).sub
        (continuous_pow 3)
    have hlim : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2) + t ^ 4 - t ^ 3)
        (𝓝[≠] 0) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t ^ 2 * Real.log (t ^ 2) + t ^ 4 - t ^ 3)
          (𝓝[≠] 0) (𝓝 (0 ^ 2 * Real.log (0 ^ 2) + 0 ^ 4 - 0 ^ 3)) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [zero_add, ex1Fun_zero, sub_zero, ex1Fun_eq_of_ne_zero ht0, smul_eq_mul]
    field_simp
  · have hne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2)) ((2 * x ^ (2 - 1)) / (x ^ 2)) x :=
      hpow2.log hne
    have hpow3 : HasDerivAt (fun t : ℝ ↦ t ^ 3) (3 * x ^ (3 - 1)) x := hasDerivAt_pow 3 x
    have hpow4 : HasDerivAt (fun t : ℝ ↦ t ^ 4) (4 * x ^ (4 - 1)) x := hasDerivAt_pow 4 x
    have hpow5 : HasDerivAt (fun t : ℝ ↦ t ^ 5) (5 * x ^ (5 - 1)) x := hasDerivAt_pow 5 x
    have hfull := ((hpow3.mul hlog).add hpow5).sub hpow4
    have heq_val : 3 * x ^ (3 - 1) * Real.log (x ^ 2) + x ^ 3 * ((2 * x ^ (2 - 1)) / (x ^ 2)) +
        5 * x ^ (5 - 1) - 4 * x ^ (4 - 1) = ex1FirstDeriv x := by
      rw [ex1FirstDeriv_eq_of_ne_zero hx]
      field_simp
      ring
    have hev : (fun t : ℝ ↦ t ^ 3 * Real.log (t ^ 2) + t ^ 5 - t ^ 4) =ᶠ[𝓝 x] ex1Fun := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact (ex1Fun_eq_of_ne_zero ht).symm
    rw [← heq_val]
    exact hfull.congr_of_eventuallyEq hev.symm

/-- Exact second derivative of `ex1Fun` at every `x : ℝ`. -/
theorem hasDerivAt_ex1FirstDeriv (x : ℝ) : HasDerivAt ex1FirstDeriv (ex1SecondDeriv x) x := by
  by_cases hx : x = 0
  · subst hx
    rw [ex1SecondDeriv_zero, hasDerivAt_iff_tendsto_slope_zero]
    have hlog_lim : Tendsto (fun t : ℝ ↦ |t| * Real.log |t|) (𝓝[≠] 0) (𝓝 0) := by
      have hcont : Continuous (fun t : ℝ ↦ |t| * Real.log |t|) :=
        Real.continuous_mul_log.comp continuous_abs
      have h0 : Tendsto (fun t : ℝ ↦ |t| * Real.log |t|) (𝓝[≠] 0) (𝓝 (|0| * Real.log |0|)) :=
        (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    have hfirst_lim : Tendsto (fun t : ℝ ↦ 3 * t * Real.log (t ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have h6 : Tendsto (fun t : ℝ ↦ 6 * ‖|t| * Real.log |t|‖) (𝓝[≠] 0) (𝓝 0) := by
        simpa using (hlog_lim.norm.const_mul 6)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h6
      filter_upwards [self_mem_nhdsWithin] with t _
      have hsq : Real.log (t ^ 2) = 2 * Real.log |t| := by
        rw [← sq_abs t, Real.log_pow]; ring
      rw [hsq, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
      norm_num
      linarith [abs_nonneg (Real.log |t|)]
    have hpoly : Tendsto (fun t : ℝ ↦ 5 * t ^ 3 - 4 * t ^ 2 + 2 * t) (𝓝[≠] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ 5 * t ^ 3 - 4 * t ^ 2 + 2 * t) := by fun_prop
      have h0 : Tendsto (fun t : ℝ ↦ 5 * t ^ 3 - 4 * t ^ 2 + 2 * t)
          (𝓝[≠] 0) (𝓝 (5 * 0 ^ 3 - 4 * 0 ^ 2 + 2 * 0)) :=
        (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    have hsum : Tendsto (fun t : ℝ ↦ 3 * t * Real.log (t ^ 2) + (5 * t ^ 3 - 4 * t ^ 2 + 2 * t))
        (𝓝[≠] 0) (𝓝 0) := by
      simpa using hfirst_lim.add hpoly
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rw [zero_add, ex1FirstDeriv_zero, sub_zero, ex1FirstDeriv_eq_of_ne_zero ht0, smul_eq_mul]
    field_simp
    ring
  · have hne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
    have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2)) ((2 * x ^ (2 - 1)) / (x ^ 2)) x :=
      hpow2.log hne
    have h1 : HasDerivAt (fun t : ℝ ↦ 3 * t ^ 2) (6 * x) x :=
      (hpow2.const_mul 3).congr_deriv (by ring)
    have hmul := h1.mul hlog
    have h5 : HasDerivAt (fun t : ℝ ↦ 5 * t ^ 4) (20 * x ^ 3) x :=
      ((hasDerivAt_pow 4 x).const_mul 5).congr_deriv (by ring)
    have h4 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3) (12 * x ^ 2) x :=
      ((hasDerivAt_pow 3 x).const_mul 4).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (4 * x) x :=
      (hpow2.const_mul 2).congr_deriv (by ring)
    have hfull := ((hmul.add h5).sub h4).add h2
    have heq_val : 6 * x * Real.log (x ^ 2) + 3 * x ^ 2 * ((2 * x ^ (2 - 1)) / (x ^ 2)) +
        20 * x ^ 3 - 12 * x ^ 2 + 4 * x = ex1SecondDeriv x := by
      rw [ex1SecondDeriv_eq_of_ne_zero hx]
      field_simp
      ring
    have hev :
        (fun t : ℝ ↦ 3 * t ^ 2 * Real.log (t ^ 2) + 5 * t ^ 4 - 4 * t ^ 3 + 2 * t ^ 2) =ᶠ[𝓝 x]
        ex1FirstDeriv := by
      filter_upwards [isOpen_ne.mem_nhds hx] with t ht
      exact (ex1FirstDeriv_eq_of_ne_zero ht).symm
    rw [← heq_val]
    exact hfull.congr_of_eventuallyEq hev.symm

/-- Exact third derivative of `ex1Fun` away from `x = 0`. -/
theorem hasDerivAt_ex1SecondDeriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt ex1SecondDeriv (ex1ThirdDeriv x) x := by
  have hne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hpow2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x ^ (2 - 1)) x := hasDerivAt_pow 2 x
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (t ^ 2)) ((2 * x ^ (2 - 1)) / (x ^ 2)) x :=
    hpow2.log hne
  have h1 : HasDerivAt (fun t : ℝ ↦ 6 * t) 6 x := by
    simpa using (hasDerivAt_id x).const_mul 6
  have hmul := h1.mul hlog
  have h20 : HasDerivAt (fun t : ℝ ↦ 20 * t ^ 3) (60 * x ^ 2) x :=
    ((hasDerivAt_pow 3 x).const_mul 20).congr_deriv (by ring)
  have h12 : HasDerivAt (fun t : ℝ ↦ 12 * t ^ 2) (24 * x) x :=
    (hpow2.const_mul 12).congr_deriv (by ring)
  have h10 : HasDerivAt (fun t : ℝ ↦ 10 * t) 10 x := by
    simpa using (hasDerivAt_id x).const_mul 10
  have hfull := ((hmul.add h20).sub h12).add h10
  have heq_val : 6 * Real.log (x ^ 2) + 6 * x * ((2 * x ^ (2 - 1)) / (x ^ 2)) +
      60 * x ^ 2 - 24 * x + 10 = ex1ThirdDeriv x := by
    rw [ex1ThirdDeriv]
    field_simp
    ring
  have hev : (fun t : ℝ ↦ 6 * t * Real.log (t ^ 2) + 20 * t ^ 3 - 12 * t ^ 2 + 10 * t) =ᶠ[𝓝 x]
      ex1SecondDeriv := by
    filter_upwards [isOpen_ne.mem_nhds hx] with t ht
    exact (ex1SecondDeriv_eq_of_ne_zero ht).symm
  rw [← heq_val]
  exact hfull.congr_of_eventuallyEq hev.symm

/-- The third derivative `ex1ThirdDeriv` is unbounded on `(-1 / 2, 5 / 2)`. -/
theorem ex1ThirdDeriv_unbounded :
    ∀ M : ℝ, ∃ x ∈ Ioo (-1 / 2 : ℝ) (5 / 2), x ≠ 0 ∧ M < |ex1ThirdDeriv x| := by
  intro M
  set c := Real.exp (-((|M| + 100) / 12))
  set x := min (1 / 4 : ℝ) c
  have hc_pos : 0 < c := Real.exp_pos _
  have hx_pos : 0 < x := lt_min (by norm_num) hc_pos
  have hx_lt : x < 5 / 2 := (min_le_left _ _).trans_lt (by norm_num)
  have hx_gt : -1 / 2 < x := by linarith
  have hx_le1 : x ≤ 1 / 4 := min_le_left _ _
  have hx_lec : x ≤ c := min_le_right _ _
  have hlog : Real.log (x ^ 2) ≤ -((|M| + 100) / 6) := by
    have hlogx : Real.log x ≤ -((|M| + 100) / 12) := by
      calc Real.log x ≤ Real.log c := Real.log_le_log hx_pos hx_lec
        _ = -((|M| + 100) / 12) := Real.log_exp _
    rw [Real.log_pow]
    linarith
  have hpoly : 60 * x ^ 2 - 24 * x + 22 ≤ 30 := by
    have hsq : x ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hval : ex1ThirdDeriv x ≤ -|M| - 70 := by
    rw [ex1ThirdDeriv]
    linarith
  have hneg : ex1ThirdDeriv x ≤ 0 := by linarith [abs_nonneg M]
  have habs : |M| + 70 ≤ |ex1ThirdDeriv x| := by
    rw [abs_of_nonpos hneg]
    linarith
  exact ⟨x, ⟨hx_gt, hx_lt⟩, hx_pos.ne', by linarith [le_abs_self M]⟩

/-- Bound `|ex1SecondDeriv x| ≤ 3 * 97` on `(-1 / 2, 5 / 2)`. -/
lemma abs_ex1SecondDeriv_le_291 {x : ℝ} (hx : x ∈ Ioo (-1 / 2 : ℝ) (5 / 2)) :
    |ex1SecondDeriv x| ≤ 3 * 97 := by
  by_cases hx0 : x = 0
  · subst hx0; rw [ex1SecondDeriv_zero, abs_zero]; norm_num
  · rw [ex1SecondDeriv_eq_of_ne_zero hx0]
    by_cases hx1 : |x| ≤ 1
    · have hax_pos : 0 < |x| := abs_pos.mpr hx0
      have hlog_neg : Real.log |x| ≤ 0 := Real.log_nonpos hax_pos.le hx1
      have hmul_log : |x| * (-Real.log |x|) ≤ 1 / Real.exp 1 := by
        have hle := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos (Real.exp_pos 1) hax_pos))
        rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hax_pos.ne', Real.log_exp]
          at hle
        have hneg : -Real.log |x| ≤ (Real.exp 1 * |x|)⁻¹ := by linarith
        have hmul := mul_le_mul_of_nonneg_left hneg hax_pos.le
        rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hax_pos.ne', one_mul] at hmul
        simpa [one_div] using hmul
      have hlog_term : |6 * x * Real.log (x ^ 2)| ≤ 6 := by
        have hsq : Real.log (x ^ 2) = 2 * Real.log |x| := by
          rw [← sq_abs x, Real.log_pow]; ring
        rw [hsq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
          abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonpos hlog_neg]
        have he2 : 1 / Real.exp 1 ≤ 1 / 2 :=
          one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
        nlinarith
      have hpoly : |20 * x ^ 3 - 12 * x ^ 2 + 10 * x| ≤ 42 := by
        have h1 : |20 * x ^ 3| ≤ 20 := by
          rw [abs_mul, abs_of_pos (by norm_num), abs_pow]
          have : |x| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
          linarith
        have h2 : |12 * x ^ 2| ≤ 12 := by
          rw [abs_mul, abs_of_pos (by norm_num), abs_pow]
          have : |x| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx1
          linarith
        have h3 : |10 * x| ≤ 10 := by
          rw [abs_mul, abs_of_pos (by norm_num)]
          linarith
        calc |20 * x ^ 3 - 12 * x ^ 2 + 10 * x|
            ≤ |20 * x ^ 3 - 12 * x ^ 2| + |10 * x| := abs_add_le _ _
          _ ≤ (|20 * x ^ 3| + |12 * x ^ 2|) + |10 * x| := by
            gcongr; exact abs_sub _ _
          _ ≤ 42 := by linarith
      calc |6 * x * Real.log (x ^ 2) + 20 * x ^ 3 - 12 * x ^ 2 + 10 * x|
          = |6 * x * Real.log (x ^ 2) + (20 * x ^ 3 - 12 * x ^ 2 + 10 * x)| := by ring_nf
        _ ≤ |6 * x * Real.log (x ^ 2)| + |20 * x ^ 3 - 12 * x ^ 2 + 10 * x| := abs_add_le _ _
        _ ≤ 6 + 42 := add_le_add hlog_term hpoly
        _ ≤ 3 * 97 := by norm_num
    · rw [not_le] at hx1
      have hx_gt1 : 1 < x := by
        rcases le_or_gt 0 x with hx_nn | hx_neg
        · rwa [abs_of_nonneg hx_nn] at hx1
        · exfalso; rw [abs_of_neg hx_neg] at hx1; linarith [hx.1]
      have hlogx : Real.log x ≤ (5 / 2 : ℝ) / Real.exp 1 := by
        have hx_le : x ≤ 5 / 2 := hx.2.le
        have h1 := Real.log_le_log (by linarith) hx_le
        have h2 := Real.log_le_sub_one_of_pos
          (div_pos (by norm_num : (0 : ℝ) < 5 / 2) (Real.exp_pos 1))
        rw [Real.log_div (by norm_num) (Real.exp_pos 1).ne', Real.log_exp] at h2
        linarith
      have hlogx_ub : Real.log x ≤ 23 / 25 := by
        have hdiv : (5 / 2 : ℝ) / Real.exp 1 ≤ (5 / 2 : ℝ) / 2.7182818283 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.exp_one_gt_d9.le
        linarith [show (5 / 2 : ℝ) / 2.7182818283 ≤ 23 / 25 by norm_num]
      have hlog_term : 0 ≤ 6 * x * Real.log (x ^ 2) ∧ 6 * x * Real.log (x ^ 2) ≤ 27.6 := by
        have hsq : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; ring
        rw [hsq]
        have h3 : 0 ≤ Real.log x := Real.log_nonneg hx_gt1.le
        refine ⟨by positivity, ?_⟩
        have h2 : x ≤ 5 / 2 := hx.2.le
        nlinarith
      have hpoly : 0 ≤ 20 * x ^ 3 - 12 * x ^ 2 + 10 * x ∧
          20 * x ^ 3 - 12 * x ^ 2 + 10 * x ≤ 262.5 := by
        have hx_le : x ≤ 5 / 2 := hx.2.le
        have h1 : 0 ≤ (20 * x - 12) * x ^ 2 := by nlinarith
        have h2 : (20 * x - 12) * x ^ 2 ≤ (20 * (5 / 2) - 12) * (5 / 2) ^ 2 := by
          have ha : 20 * x - 12 ≤ 20 * (5 / 2) - 12 := by linarith
          have hb : x ^ 2 ≤ (5 / 2 : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul ha hb (sq_nonneg x) (by norm_num)
        constructor
        · nlinarith
        · linarith
      have hsum_nn : 0 ≤ 6 * x * Real.log (x ^ 2) + 20 * x ^ 3 - 12 * x ^ 2 + 10 * x := by
        linarith
      rw [abs_of_nonneg hsum_nn]
      linarith

/-- Bound `|ex1SecondDeriv x| ≤ 3 * 96.6628` on `(0, 2)`. -/
lemma abs_ex1SecondDeriv_le_paper {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 2) :
    |ex1SecondDeriv x| ≤ 3 * 96.6628 := by
  by_cases hx1 : x ≤ 1
  · rw [ex1SecondDeriv_eq_of_ne_zero hx.1.ne']
    have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx1
    have hmul_log : x * (-Real.log x) ≤ 1 / Real.exp 1 := by
      have hle := Real.log_le_sub_one_of_pos (div_pos one_pos (mul_pos (Real.exp_pos 1) hx.1))
      rw [one_div, Real.log_inv, Real.log_mul (Real.exp_pos 1).ne' hx.1.ne', Real.log_exp] at hle
      have hneg : -Real.log x ≤ (Real.exp 1 * x)⁻¹ := by linarith
      have hmul := mul_le_mul_of_nonneg_left hneg hx.1.le
      rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hx.1.ne', one_mul] at hmul
      simpa [one_div] using hmul
    have hlog_term : |6 * x * Real.log (x ^ 2)| ≤ 6 := by
      have hsq : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; ring
      rw [hsq, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6), abs_of_pos hx.1,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonpos hlog_neg]
      have he2 : 1 / Real.exp 1 ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le
      nlinarith
    have hpoly : |20 * x ^ 3 - 12 * x ^ 2 + 10 * x| ≤ 42 := by
      have hx3 : x ^ 3 ≤ 1 := by nlinarith [hx.1]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith [hx.1]
      rw [abs_le]
      constructor <;> nlinarith [hx.1]
    calc |6 * x * Real.log (x ^ 2) + 20 * x ^ 3 - 12 * x ^ 2 + 10 * x|
        = |6 * x * Real.log (x ^ 2) + (20 * x ^ 3 - 12 * x ^ 2 + 10 * x)| := by ring_nf
      _ ≤ |6 * x * Real.log (x ^ 2)| + |20 * x ^ 3 - 12 * x ^ 2 + 10 * x| := abs_add_le _ _
      _ ≤ 6 + 42 := add_le_add hlog_term hpoly
      _ ≤ 3 * 96.6628 := by norm_num
  · rw [not_le] at hx1
    rw [ex1SecondDeriv_eq_of_ne_zero hx.1.ne']
    have hlogx : Real.log x ≤ 0.7 :=
      (Real.log_le_log hx.1 hx.2.le).trans (Real.log_two_lt_d9.le.trans (by norm_num))
    have hsq : Real.log (x ^ 2) = 2 * Real.log x := by rw [Real.log_pow]; ring
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hsum_nn : 0 ≤ 6 * x * Real.log (x ^ 2) + 20 * x ^ 3 - 12 * x ^ 2 + 10 * x := by
      rw [hsq]; nlinarith [hx.1]
    rw [abs_of_nonneg hsum_nn, hsq]
    nlinarith [hx.2]

/-- Local convergence of the Xiao--Yin method for `ex1Fun` around `x* = 1` on `(-1 / 2, 5 / 2)`
with valid Lipschitz constants `ψ₀ = ψ = 97`. -/
theorem ex1_lip_local_convergence {x₀ : ℝ}
    (hx₀ : x₀ ∈ ball (1 : ℝ) (lipRho 97 97) \ {(1 : ℝ)}) :
    let x := seventhOrderSeq ex1Fun x₀
    (∀ n : ℕ, IsSeventhOrderStepWellDefined ex1Fun (x n) ∧
      x n ∈ ball (1 : ℝ) (lipRho 97 97) ∧
      ‖x (n + 1) - 1‖ ≤ lipEta4 97 97 ‖x n - 1‖ * ‖x n - 1‖) ∧
      Tendsto x atTop (𝓝 (1 : ℝ)) := by
  let D : Set ℝ := Ioo (-1 / 2 : ℝ) (5 / 2)
  have hD_open : IsOpen D := isOpen_Ioo
  have hD_conv : Convex ℝ D := convex_Ioo _ _
  have hDiff : DifferentiableOn ℝ ex1Fun D :=
    fun z _ ↦ (hasDerivAt_ex1Fun z).differentiableAt.differentiableWithinAt
  have hx_star : (1 : ℝ) ∈ D := by norm_num [D]
  have hderiv1 : fderiv ℝ ex1Fun 1 = (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [(hasDerivAt_ex1Fun 1).hasFDerivAt.fderiv, ex1FirstDeriv_one]
    simp [smul_eq_mul]
  let A : ℝ ≃L[ℝ] ℝ := scaleEquiv (3 : ℝ) (by norm_num)
  have hA : fderiv ℝ ex1Fun 1 = (A : ℝ →L[ℝ] ℝ) := by
    rw [hderiv1, scaleEquiv_coe_eq]
  have hLip : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ ex1Fun x - fderiv ℝ ex1Fun y)‖ ≤ 97 * ‖x - y‖ := by
    intro x hx y hy
    have hmv : |ex1FirstDeriv x - ex1FirstDeriv y| ≤ (3 * 97 : ℝ) * |x - y| := by
      have hderiv' : ∀ z ∈ D, HasDerivWithinAt ex1FirstDeriv (ex1SecondDeriv z) D z :=
        fun z _ ↦ (hasDerivAt_ex1FirstDeriv z).hasDerivWithinAt
      have hbound : ∀ z ∈ D, ‖ex1SecondDeriv z‖ ≤ 3 * 97 :=
        fun z hz ↦ abs_ex1SecondDeriv_le_291 hz
      simpa [Real.dist_eq] using
        hD_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv' hbound hy hx
    have hfx : fderiv ℝ ex1Fun x = (ex1FirstDeriv x) • ContinuousLinearMap.id ℝ ℝ := by
      ext; rw [(hasDerivAt_ex1Fun x).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    have hfy : fderiv ℝ ex1Fun y = (ex1FirstDeriv y) • ContinuousLinearMap.id ℝ ℝ := by
      ext; rw [(hasDerivAt_ex1Fun y).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    rw [hfx, hfy, ← sub_smul, norm_comp_scaleEquiv_symm (3 : ℝ) (by norm_num),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), Real.norm_eq_abs]
    linarith
  have hLip0 : ∀ x ∈ D,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ ex1Fun x - fderiv ℝ ex1Fun 1)‖ ≤ 97 * ‖x - 1‖ :=
    fun x hx ↦ hLip x hx 1 hx_star
  have hBall : ball (1 : ℝ) (lipRho 97 97) ⊆ D := by
    have hc := lipRho_chain (by norm_num : (0 : ℝ) < 97) le_rfl
    have hrho1 : lipRho1 97 97 < 1 / 2 := by rw [lipRho1_def]; norm_num
    have hrho_lt : lipRho 97 97 < 1 / 2 :=
      hc.2.1.trans (hc.2.2.1.trans (hc.2.2.2.1.trans hrho1))
    intro z hz
    rw [mem_ball, Real.dist_eq, abs_lt] at hz
    exact ⟨by linarith, by linarith⟩
  have hmain := lip_local_convergence hD_open hD_conv hDiff hx_star ex1Fun_one hA
    (by norm_num) le_rfl hLip0 hLip hBall hx₀
  refine ⟨fun n ↦ ?_, hmain.2.1⟩
  rcases hmain.1 n with ⟨hw, hxn, _, _, _, _, _, _, _, _, _, hnext, _⟩
  exact ⟨hw, hxn, hnext⟩

/-- Local convergence of `ex1Fun` around `x* = 1` on `(0, 2)` using the paper's constant
`ψ₀ = ψ = 96.6628`. -/
theorem ex1_lip_local_convergence_paper_const {x₀ : ℝ}
    (hx₀ : x₀ ∈ ball (1 : ℝ) (lipRho 96.6628 96.6628) \ {(1 : ℝ)}) :
    let x := seventhOrderSeq ex1Fun x₀
    (∀ n : ℕ, IsSeventhOrderStepWellDefined ex1Fun (x n) ∧
      x n ∈ ball (1 : ℝ) (lipRho 96.6628 96.6628) ∧
      ‖x (n + 1) - 1‖ ≤ lipEta4 96.6628 96.6628 ‖x n - 1‖ * ‖x n - 1‖) ∧
      Tendsto x atTop (𝓝 (1 : ℝ)) := by
  let D : Set ℝ := Ioo (0 : ℝ) 2
  have hD_open : IsOpen D := isOpen_Ioo
  have hD_conv : Convex ℝ D := convex_Ioo _ _
  have hDiff : DifferentiableOn ℝ ex1Fun D :=
    fun z _ ↦ (hasDerivAt_ex1Fun z).differentiableAt.differentiableWithinAt
  have hx_star : (1 : ℝ) ∈ D := by norm_num [D]
  have hderiv1 : fderiv ℝ ex1Fun 1 = (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [(hasDerivAt_ex1Fun 1).hasFDerivAt.fderiv, ex1FirstDeriv_one]
    simp [smul_eq_mul]
  let A : ℝ ≃L[ℝ] ℝ := scaleEquiv (3 : ℝ) (by norm_num)
  have hA : fderiv ℝ ex1Fun 1 = (A : ℝ →L[ℝ] ℝ) := by
    rw [hderiv1, scaleEquiv_coe_eq]
  have hLip : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ ex1Fun x - fderiv ℝ ex1Fun y)‖ ≤ 96.6628 * ‖x - y‖ := by
    intro x hx y hy
    have hmv : |ex1FirstDeriv x - ex1FirstDeriv y| ≤ (3 * 96.6628 : ℝ) * |x - y| := by
      have hderiv' : ∀ z ∈ D, HasDerivWithinAt ex1FirstDeriv (ex1SecondDeriv z) D z :=
        fun z _ ↦ (hasDerivAt_ex1FirstDeriv z).hasDerivWithinAt
      have hbound : ∀ z ∈ D, ‖ex1SecondDeriv z‖ ≤ 3 * 96.6628 :=
        fun z hz ↦ abs_ex1SecondDeriv_le_paper hz
      simpa [Real.dist_eq] using
        hD_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv' hbound hy hx
    have hfx : fderiv ℝ ex1Fun x = (ex1FirstDeriv x) • ContinuousLinearMap.id ℝ ℝ := by
      ext; rw [(hasDerivAt_ex1Fun x).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    have hfy : fderiv ℝ ex1Fun y = (ex1FirstDeriv y) • ContinuousLinearMap.id ℝ ℝ := by
      ext; rw [(hasDerivAt_ex1Fun y).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    rw [hfx, hfy, ← sub_smul, norm_comp_scaleEquiv_symm (3 : ℝ) (by norm_num),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), Real.norm_eq_abs]
    linarith
  have hLip0 : ∀ x ∈ D,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ ex1Fun x - fderiv ℝ ex1Fun 1)‖ ≤ 96.6628 * ‖x - 1‖ :=
    fun x hx ↦ hLip x hx 1 hx_star
  have hBall : ball (1 : ℝ) (lipRho 96.6628 96.6628) ⊆ D := by
    have hc := lipRho_chain (by norm_num : (0 : ℝ) < 96.6628) le_rfl
    have hrho1 : lipRho1 96.6628 96.6628 < 1 / 2 := by rw [lipRho1_def]; norm_num
    have hrho_lt : lipRho 96.6628 96.6628 < 1 / 2 :=
      hc.2.1.trans (hc.2.2.1.trans (hc.2.2.2.1.trans hrho1))
    intro z hz
    rw [mem_ball, Real.dist_eq, abs_lt] at hz
    exact ⟨by linarith, by linarith⟩
  have hmain := lip_local_convergence hD_open hD_conv hDiff hx_star ex1Fun_one hA
    (by norm_num) le_rfl hLip0 hLip hBall hx₀
  refine ⟨fun n ↦ ?_, hmain.2.1⟩
  rcases hmain.1 n with ⟨hw, hxn, _, _, _, _, _, _, _, _, _, hnext, _⟩
  exact ⟨hw, hxn, hnext⟩

/-- Numerical radius bounds for `ψ₀ = ψ = 96.6628`:
`ρ₁ ∈ (0.00295578, 0.00295579)`, `ρ₂ ∈ (0.00246893, 0.00246895)`,
`ρ₃ ∈ (0.00217352, 0.00217354)`, and `ρ ∈ (0.00208130, 0.00208132)`. -/
theorem ex1_table1_radii :
    lipRho1 96.6628 96.6628 ∈ Ioo 0.00295578 0.00295579 ∧
      lipRho2 96.6628 96.6628 ∈ Ioo 0.00246893 0.00246895 ∧
      lipRho3 96.6628 96.6628 ∈ Ioo 0.00217352 0.00217354 ∧
      lipRho 96.6628 96.6628 ∈ Ioo 0.00208130 0.00208132 := by
  have hψ : (0 : ℝ) < 96.6628 := by norm_num
  have hr1 : lipRho1 96.6628 96.6628 ∈ Ioo 0.00295578 0.00295579 := by
    rw [lipRho1_def]; constructor <;> norm_num
  have hr2 : lipRho2 96.6628 96.6628 ∈ Ioo 0.00246893 0.00246895 := by
    constructor
    · refine lipRho2_gt_of_lt_one hψ le_rfl (by norm_num) (by linarith [hr1.1]) ?_
      rw [lipEta2_def, lipP_def, lipEta1_def]; norm_num
    · refine lipRho2_lt_of_one_lt hψ le_rfl (by norm_num) (by linarith [hr1.1]) ?_
      rw [lipEta2_def, lipP_def, lipEta1_def]; norm_num
  have hr3 : lipRho3 96.6628 96.6628 ∈ Ioo 0.00217352 0.00217354 := by
    constructor
    · refine lipRho3_gt_of_lt_one hψ le_rfl (by norm_num) (by linarith [hr2.1]) ?_
      rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
    · refine lipRho3_lt_of_one_lt hψ le_rfl (by norm_num) (by linarith [hr2.1]) ?_
      rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
  have hr4 : lipRho 96.6628 96.6628 ∈ Ioo 0.00208130 0.00208132 := by
    rw [lipRho_eq_rho4 hψ le_rfl]
    constructor
    · refine lipRho4_gt_of_lt_one hψ le_rfl (by norm_num) (by linarith [hr3.1]) ?_
      rw [lipEta4_def, lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
    · refine lipRho4_lt_of_one_lt hψ le_rfl (by norm_num) (by linarith [hr3.1]) ?_
      rw [lipEta4_def, lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
  exact ⟨hr1, hr2, hr3, hr4⟩

/-! ### 3. Planck's Radiation Law Problem (Example 4.2) -/

/-- Planck's radiation law equation `f(x) = e^{-x} - 1 + x / 5`. -/
noncomputable def planckFun (x : ℝ) : ℝ :=
  Real.exp (-x) - 1 + x / 5

theorem planckFun_def (x : ℝ) : planckFun x = Real.exp (-x) - 1 + x / 5 := rfl

/-- Derivative of `planckFun` at `x`: `1 / 5 - e^{-x}`. -/
theorem hasDerivAt_planckFun (x : ℝ) : HasDerivAt planckFun (1 / 5 - Real.exp (-x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x) * 1) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  have hlin : HasDerivAt (fun t : ℝ ↦ t / 5) (1 / 5) x := by
    simpa using (hasDerivAt_id x).div_const 5
  exact ((hexp.sub (hasDerivAt_const x 1)).add hlin).congr_deriv (by ring)

/-- Second derivative of `planckFun` at `x`: `e^{-x}`. -/
theorem hasDerivAt_planckDeriv (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 1 / 5 - Real.exp (-t)) (Real.exp (-x)) x := by
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x) * 1) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
  exact ((hasDerivAt_const x (1 / 5 : ℝ)).sub hexp).congr_deriv (by ring)

private lemma exp_small_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y ≤ 1 / 10) :
    1 + y + y ^ 2 / 2 + y ^ 3 / 6 ≤ Real.exp y ∧
      Real.exp y ≤ 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 * (5 / 96) := by
  have hlo := Real.sum_le_exp_of_nonneg hy0 4
  have h := Real.exp_bound (x := y) (by rw [abs_of_nonneg hy0]; linarith) (n := 4) (by norm_num)
  rw [abs_of_nonneg hy0] at h
  have hsum : (∑ m ∈ Finset.range 4, y ^ m / (m.factorial : ℝ)) =
      1 + y + y ^ 2 / 2 + y ^ 3 / 6 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at hlo h
  have hsub := (abs_sub_le_iff.mp h).1
  norm_num [Nat.factorial] at hsub
  exact ⟨hlo, by linarith⟩

private lemma exp_neg_near_five_bounds {x : ℝ} (hx0 : 4.965114 ≤ x) (hx1 : x ≤ 4.965115) :
    Real.exp (-4.965115) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ Real.exp (-4.965114) :=
  ⟨Real.exp_le_exp.mpr (by linarith), Real.exp_le_exp.mpr (by linarith)⟩

private lemma exp_neg_4965114_le : Real.exp (-4.965114) ≤ 0.00697716 := by
  have hsplit : Real.exp (-4.965114) = Real.exp (5 - 4.965114) / (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, ← Real.exp_sub]
    ring_nf
  rw [hsplit]
  have hy := (exp_small_bounds (y := (5 - 4.965114 : ℝ)) (by norm_num) (by norm_num)).2
  have he : (2.7182818283 : ℝ) ^ 5 < (Real.exp 1) ^ 5 :=
    pow_lt_pow_left₀ Real.exp_one_gt_d9 (by norm_num) (by norm_num)
  have hdiv : Real.exp (5 - 4.965114) / (Real.exp 1) ^ 5 ≤
      (1 + (5 - 4.965114) + (5 - 4.965114) ^ 2 / 2 + (5 - 4.965114) ^ 3 / 6 +
        (5 - 4.965114) ^ 4 * (5 / 96)) / (2.7182818283 : ℝ) ^ 5 :=
    div_le_div₀ (by positivity) hy (by positivity) he.le
  linarith [show ((1 + (5 - 4.965114) + (5 - 4.965114) ^ 2 / 2 + (5 - 4.965114) ^ 3 / 6 +
      (5 - 4.965114) ^ 4 * (5 / 96)) / (2.7182818283 : ℝ) ^ 5 : ℝ) ≤ 0.00697716 by norm_num]

private lemma exp_neg_4965115_ge : (0.00697714 : ℝ) ≤ Real.exp (-4.965115) := by
  have hsplit : Real.exp (-4.965115) = Real.exp (5 - 4.965115) / (Real.exp 1) ^ 5 := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one, ← Real.exp_sub]
    ring_nf
  rw [hsplit]
  have hy := (exp_small_bounds (y := (5 - 4.965115 : ℝ)) (by norm_num) (by norm_num)).1
  have he : (Real.exp 1) ^ 5 < (2.7182818286 : ℝ) ^ 5 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hdiv : (1 + (5 - 4.965115) + (5 - 4.965115) ^ 2 / 2 +
      (5 - 4.965115) ^ 3 / 6) / (2.7182818286 : ℝ) ^ 5 ≤
      Real.exp (5 - 4.965115) / (Real.exp 1) ^ 5 :=
    div_le_div₀ (Real.exp_pos _).le hy (pow_pos (Real.exp_pos 1) 5) he.le
  linarith [show (0.00697714 : ℝ) ≤ (1 + (5 - 4.965115) + (5 - 4.965115) ^ 2 / 2 +
      (5 - 4.965115) ^ 3 / 6) / (2.7182818286 : ℝ) ^ 5 by norm_num]

/-- Continuity of `planckFun`. -/
@[continuity, fun_prop]
theorem continuous_planckFun : Continuous planckFun := by
  change Continuous (fun x : ℝ ↦ Real.exp (-x) - 1 + x / 5)
  fun_prop

/-- Existence of a root of `planckFun` in `[4.965114, 4.965115]`. -/
theorem exists_planckRoot :
    ∃ x ∈ Icc (4.965114 : ℝ) 4.965115, planckFun x = 0 :=
  intermediate_value_Icc (by norm_num : (4.965114 : ℝ) ≤ 4.965115)
    continuous_planckFun.continuousOn
    ⟨by rw [planckFun_def]; linarith [exp_neg_4965114_le],
      by rw [planckFun_def]; linarith [exp_neg_4965115_ge]⟩

/-- Exact root `x* ∈ (4.965114, 4.965115)` of `planckFun`. -/
noncomputable def planckRoot : ℝ :=
  Classical.choose exists_planckRoot

/-- Properties of `planckRoot`: `x* ∈ (4.965114, 4.965115)`, `planckFun x* = 0`, and
`f'(x*) ∈ (0.19302284, 0.19302286)`. -/
theorem planckRoot_spec :
    planckRoot ∈ Ioo 4.965114 4.965115 ∧
      planckFun planckRoot = 0 ∧
      1 / 5 - Real.exp (-planckRoot) ∈ Ioo 0.19302284 0.19302286 := by
  have hspec := Classical.choose_spec exists_planckRoot
  change planckRoot ∈ Icc 4.965114 4.965115 ∧ planckFun planckRoot = 0 at hspec
  have hmem : planckRoot ∈ Ioo 4.965114 4.965115 := by
    refine ⟨lt_of_le_of_ne hspec.1.1 ?_, lt_of_le_of_ne hspec.1.2 ?_⟩
    · rintro h
      have h0 := hspec.2
      rw [← h, planckFun_def] at h0
      linarith [exp_neg_4965114_le]
    · rintro h
      have h0 := hspec.2
      rw [h, planckFun_def] at h0
      linarith [exp_neg_4965115_ge]
  have hexp_lt1 : Real.exp (-planckRoot) < Real.exp (-4.965114) :=
    Real.exp_lt_exp.mpr (by linarith [hmem.1])
  have hexp_lt2 : Real.exp (-4.965115) < Real.exp (-planckRoot) :=
    Real.exp_lt_exp.mpr (by linarith [hmem.2])
  have hderiv_b : 1 / 5 - Real.exp (-planckRoot) ∈ Ioo 0.19302284 0.19302286 :=
    ⟨by linarith [hexp_lt1, exp_neg_4965114_le],
      by linarith [hexp_lt2, exp_neg_4965115_ge]⟩
  exact ⟨hmem, hspec.2, hderiv_b⟩

/-- Local convergence of the Xiao--Yin method for `planckFun` on `D = (3, 8)` with
`κ₀ = 17 / 100` and `κ = 26 / 100`. -/
theorem planck_lip_local_convergence {x₀ : ℝ}
    (hx₀ : x₀ ∈ ball planckRoot (lipRho (17 / 100) (26 / 100)) \ {planckRoot}) :
    let x := seventhOrderSeq planckFun x₀
    (∀ n : ℕ, IsSeventhOrderStepWellDefined planckFun (x n) ∧
      x n ∈ ball planckRoot (lipRho (17 / 100) (26 / 100)) ∧
      ‖x (n + 1) - planckRoot‖ ≤
        lipEta4 (17 / 100) (26 / 100) ‖x n - planckRoot‖ * ‖x n - planckRoot‖) ∧
      Tendsto x atTop (𝓝 planckRoot) := by
  let D : Set ℝ := Ioo (3 : ℝ) 8
  have hD_open : IsOpen D := isOpen_Ioo
  have hD_conv : Convex ℝ D := convex_Ioo _ _
  have hDiff : DifferentiableOn ℝ planckFun D :=
    fun z _ ↦ (hasDerivAt_planckFun z).differentiableAt.differentiableWithinAt
  obtain ⟨hx_Ioo, hx_root, hx_deriv⟩ := planckRoot_spec
  have hx_star : planckRoot ∈ D := ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩
  let fp := 1 / 5 - Real.exp (-planckRoot)
  have hfp_pos : 0 < fp := by dsimp [fp]; linarith [hx_deriv.1]
  have hderiv_star : fderiv ℝ planckFun planckRoot = fp • ContinuousLinearMap.id ℝ ℝ := by
    ext
    rw [(hasDerivAt_planckFun planckRoot).hasFDerivAt.fderiv]
    simp [fp, smul_eq_mul]
  let A : ℝ ≃L[ℝ] ℝ := scaleEquiv fp hfp_pos.ne'
  have hA : fderiv ℝ planckFun planckRoot = (A : ℝ →L[ℝ] ℝ) := by
    rw [hderiv_star, scaleEquiv_coe_eq]
  have hexp3 : Real.exp (-3 : ℝ) ≤ 0.049788 := by
    have h1 : Real.exp (-3 : ℝ) = (Real.exp (-1 : ℝ)) ^ 3 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h1]
    have h2 : (Real.exp (-1 : ℝ)) ^ 3 ≤ (0.3678794412 : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 3
    linarith [show (0.3678794412 : ℝ) ^ 3 ≤ 0.049788 by norm_num]
  have hnorm_diff : ∀ x y : ℝ,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ planckFun x - fderiv ℝ planckFun y)‖ =
        |Real.exp (-y) - Real.exp (-x)| / fp := by
    intro x y
    have hfx : fderiv ℝ planckFun x = (1 / 5 - Real.exp (-x)) • ContinuousLinearMap.id ℝ ℝ := by
      ext; rw [(hasDerivAt_planckFun x).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    have hfy : fderiv ℝ planckFun y = (1 / 5 - Real.exp (-y)) • ContinuousLinearMap.id ℝ ℝ := by
      ext; rw [(hasDerivAt_planckFun y).hasFDerivAt.fderiv]; simp [smul_eq_mul]
    have hsub : (1 / 5 - Real.exp (-x)) - (1 / 5 - Real.exp (-y)) =
        Real.exp (-y) - Real.exp (-x) := by ring
    rw [hfx, hfy, ← sub_smul, hsub, norm_comp_scaleEquiv_symm fp hfp_pos.ne',
      abs_of_pos hfp_pos]
  have hLip : ∀ x ∈ D, ∀ y ∈ D,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ planckFun x - fderiv ℝ planckFun y)‖ ≤
        (26 / 100 : ℝ) * ‖x - y‖ := by
    intro x hx y hy
    rw [hnorm_diff, Real.norm_eq_abs]
    have hmv : |(1 / 5 - Real.exp (-x)) - (1 / 5 - Real.exp (-y))| ≤ 0.049788 * |x - y| := by
      have hderiv' : ∀ z ∈ D, HasDerivWithinAt (fun t : ℝ ↦ 1 / 5 - Real.exp (-t))
          (Real.exp (-z)) D z := fun z _ ↦ (hasDerivAt_planckDeriv z).hasDerivWithinAt
      have hbound : ∀ z ∈ D, ‖Real.exp (-z)‖ ≤ 0.049788 := fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (Real.exp_le_exp.mpr (by linarith [hz.1])).trans hexp3
      simpa [Real.dist_eq] using
        hD_conv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv' hbound hy hx
    have heq : |(1 / 5 - Real.exp (-x)) - (1 / 5 - Real.exp (-y))| =
        |Real.exp (-y) - Real.exp (-x)| := by ring_nf
    rw [heq] at hmv
    rw [div_le_iff₀ hfp_pos]
    have hfp_ge : 0.19302284 ≤ fp := hx_deriv.1.le
    calc |Real.exp (-y) - Real.exp (-x)|
        ≤ 0.049788 * |x - y| := hmv
      _ ≤ (26 / 100 * 0.19302284) * |x - y| := by gcongr; norm_num
      _ ≤ 26 / 100 * |x - y| * fp := by
        nlinarith [abs_nonneg (x - y)]
  have hLip0 : ∀ x ∈ D,
      ‖(A.symm : ℝ →L[ℝ] ℝ).comp (fderiv ℝ planckFun x - fderiv ℝ planckFun planckRoot)‖ ≤
        (17 / 100 : ℝ) * ‖x - planckRoot‖ := by
    intro x hx
    rw [hnorm_diff, Real.norm_eq_abs, div_le_iff₀ hfp_pos]
    have hfp_ge : 0.19302284 ≤ fp := hx_deriv.1.le
    by_cases hx35 : 7 / 2 ≤ x
    · have hexp35 : Real.exp (-7 / 2 : ℝ) ≤ 0.0312 := by
        have hsplit : Real.exp (-7 / 2 : ℝ) =
            (Real.exp (-1 : ℝ)) ^ 3 * Real.exp (-1 / 2 : ℝ) := by
          rw [← Real.exp_nat_mul, ← Real.exp_add]; ring_nf
        have h1 : (Real.exp (-1 : ℝ)) ^ 3 ≤ (0.3678794412 : ℝ) ^ 3 :=
          pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_neg_one_lt_d9.le 3
        have h2 : Real.exp (-1 / 2 : ℝ) ≤ 0.61 := by
          have hb := Real.exp_bound (x := (-1 / 2 : ℝ)) (by norm_num) (n := 4) (by norm_num)
          have hsum : (∑ m ∈ Finset.range 4, (-1 / 2 : ℝ) ^ m / (m.factorial : ℝ)) = 29 / 48 := by
            simp [Finset.sum_range_succ, Nat.factorial]; ring
          rw [hsum] at hb
          have hsub := (abs_sub_le_iff.mp hb).1
          norm_num [Nat.factorial] at hsub
          linarith
        rw [hsplit]
        nlinarith [Real.exp_pos (-1 / 2 : ℝ), Real.exp_pos (-1 : ℝ)]
      have hconv : Convex ℝ (Ici (7 / 2 : ℝ)) := convex_Ici _
      have hderiv' : ∀ z ∈ Ici (7 / 2 : ℝ), HasDerivWithinAt
          (fun t : ℝ ↦ 1 / 5 - Real.exp (-t)) (Real.exp (-z)) (Ici (7 / 2 : ℝ)) z :=
        fun z _ ↦ (hasDerivAt_planckDeriv z).hasDerivWithinAt
      have hbound : ∀ z ∈ Ici (7 / 2 : ℝ), ‖Real.exp (-z)‖ ≤ 0.0312 := fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact (Real.exp_le_exp.mpr (by linarith [show (7 / 2 : ℝ) ≤ z from hz])).trans hexp35
      have hroot_mem : planckRoot ∈ Ici (7 / 2 : ℝ) := by
        change (7 / 2 : ℝ) ≤ planckRoot
        linarith [hx_Ioo.1]
      have hmv := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv' hbound hroot_mem hx35
      have heq : |(1 / 5 - Real.exp (-x)) - (1 / 5 - Real.exp (-planckRoot))| =
          |Real.exp (-planckRoot) - Real.exp (-x)| := by ring_nf
      rw [Real.norm_eq_abs, Real.norm_eq_abs, heq] at hmv
      calc |Real.exp (-planckRoot) - Real.exp (-x)|
          ≤ 0.0312 * |x - planckRoot| := hmv
        _ ≤ (17 / 100 * 0.19302284) * |x - planckRoot| := by gcongr; norm_num
        _ ≤ 17 / 100 * |x - planckRoot| * fp := by nlinarith [abs_nonneg (x - planckRoot)]
    · rw [not_le] at hx35
      have hdist : 1.465114 ≤ |x - planckRoot| := by
        rw [abs_of_neg (by linarith [hx_Ioo.1])]
        linarith [hx_Ioo.1]
      have hnum : |Real.exp (-planckRoot) - Real.exp (-x)| ≤ 0.04282 := by
        have hpos : 0 ≤ Real.exp (-x) - Real.exp (-planckRoot) := by
          linarith [Real.exp_le_exp.mpr (by linarith [hx_Ioo.1] : -planckRoot ≤ -x)]
        rw [abs_sub_comm, abs_of_nonneg hpos]
        have hx_le3 : Real.exp (-x) ≤ 0.049788 :=
          (Real.exp_le_exp.mpr (by linarith [hx.1])).trans hexp3
        have hr_ge : 0.00697714 ≤ Real.exp (-planckRoot) :=
          exp_neg_4965115_ge.trans (Real.exp_le_exp.mpr (by linarith [hx_Ioo.2]))
        linarith
      calc |Real.exp (-planckRoot) - Real.exp (-x)|
          ≤ 0.04282 := hnum
        _ ≤ 17 / 100 * 1.465114 * 0.19302284 := by norm_num
        _ ≤ 17 / 100 * |x - planckRoot| * fp := by
          have h1 : 17 / 100 * 1.465114 ≤ 17 / 100 * |x - planckRoot| := by linarith
          nlinarith [abs_nonneg (x - planckRoot)]
  have hBall : ball planckRoot (lipRho (17 / 100) (26 / 100)) ⊆ D := by
    have hc := lipRho_chain
      (by norm_num : (0 : ℝ) < 17 / 100) (by norm_num : (17 / 100 : ℝ) ≤ 26 / 100)
    have hrho1 : lipRho1 (17 / 100) (26 / 100) < 1.46 := by
      rw [lipRho1_def]; norm_num
    have hrho_lt : lipRho (17 / 100) (26 / 100) < 1.46 :=
      hc.2.1.trans (hc.2.2.1.trans (hc.2.2.2.1.trans hrho1))
    intro z hz
    rw [mem_ball, Real.dist_eq, abs_lt] at hz
    exact ⟨by linarith [hx_Ioo.1], by linarith [hx_Ioo.2]⟩
  have hmain := lip_local_convergence hD_open hD_conv hDiff hx_star hx_root hA
    (by norm_num) (by norm_num) hLip0 hLip hBall hx₀
  refine ⟨fun n ↦ ?_, hmain.2.1⟩
  rcases hmain.1 n with ⟨hw, hxn, _, _, _, _, _, _, _, _, _, hnext, _⟩
  exact ⟨hw, hxn, hnext⟩

/-- Numerical radius bounds for `κ₀ = 0.0608658` and `κ = 0.094888`:
`ρ₁ ∈ (4.04771, 4.04773)`, `ρ₂ ∈ (2.99796, 2.99798)`,
`ρ₃ ∈ (2.58568, 2.58570)`, and `ρ ∈ (2.45971, 2.45973)`. -/
theorem planck_table5_radii :
    lipRho1 0.0608658 0.094888 ∈ Ioo 4.04771 4.04773 ∧
      lipRho2 0.0608658 0.094888 ∈ Ioo 2.99796 2.99798 ∧
      lipRho3 0.0608658 0.094888 ∈ Ioo 2.58568 2.58570 ∧
      lipRho 0.0608658 0.094888 ∈ Ioo 2.45971 2.45973 := by
  have hκ₀ : (0 : ℝ) < 0.0608658 := by norm_num
  have hκ₀κ : (0.0608658 : ℝ) ≤ 0.094888 := by norm_num
  have hr1 : lipRho1 0.0608658 0.094888 ∈ Ioo 4.04771 4.04773 := by
    rw [lipRho1_def]; constructor <;> norm_num
  have hr2 : lipRho2 0.0608658 0.094888 ∈ Ioo 2.99796 2.99798 := by
    constructor
    · refine lipRho2_gt_of_lt_one hκ₀ hκ₀κ (by norm_num) (by linarith [hr1.1]) ?_
      rw [lipEta2_def, lipP_def, lipEta1_def]; norm_num
    · refine lipRho2_lt_of_one_lt hκ₀ hκ₀κ (by norm_num) (by linarith [hr1.1]) ?_
      rw [lipEta2_def, lipP_def, lipEta1_def]; norm_num
  have hr3 : lipRho3 0.0608658 0.094888 ∈ Ioo 2.58568 2.58570 := by
    constructor
    · refine lipRho3_gt_of_lt_one hκ₀ hκ₀κ (by norm_num) (by linarith [hr2.1]) ?_
      rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
    · refine lipRho3_lt_of_one_lt hκ₀ hκ₀κ (by norm_num) (by linarith [hr2.1]) ?_
      rw [lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
  have hr4 : lipRho 0.0608658 0.094888 ∈ Ioo 2.45971 2.45973 := by
    rw [lipRho_eq_rho4 hκ₀ hκ₀κ]
    constructor
    · refine lipRho4_gt_of_lt_one hκ₀ hκ₀κ (by norm_num) (by linarith [hr3.1]) ?_
      rw [lipEta4_def, lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
    · refine lipRho4_lt_of_one_lt hκ₀ hκ₀κ (by norm_num) (by linarith [hr3.1]) ?_
      rw [lipEta4_def, lipEta3_def, lipEta2_def, lipP_def, lipEta1_def]; norm_num
  exact ⟨hr1, hr2, hr3, hr4⟩

/-! ### 4. Fractional Hölder Witness (`q = 1 / 2`) -/

/-- Non-Lipschitz `C^{1, 1/2}` scalar function `T(x) = x - (2 / 3) (max x 0)^{3/2}` on `ℝ`. -/
noncomputable def holderFracFun (x : ℝ) : ℝ :=
  x - (2 / 3 : ℝ) * (max x 0) ^ (3 / 2 : ℝ)

theorem holderFracFun_def (x : ℝ) :
    holderFracFun x = x - (2 / 3 : ℝ) * (max x 0) ^ (3 / 2 : ℝ) := rfl

/-- Local convergence of `holderFracFun` at `x* = 0` under genuine fractional Hölder exponent
`q = 1 / 2` and `κ₀ = κ = 1`. -/
theorem holderFrac_local_convergence {x₀ : ℝ}
    (hx₀ : x₀ ∈ ball (0 : ℝ) (holderRho 1 1 (1 / 2)) \ {(0 : ℝ)}) :
    let x := seventhOrderSeq holderFracFun x₀
    (∀ n : ℕ, IsSeventhOrderStepWellDefined holderFracFun (x n) ∧
      x n ∈ ball (0 : ℝ) (holderRho 1 1 (1 / 2)) ∧
      ‖x (n + 1) - 0‖ ≤
        holderMu4 1 1 (1 / 2) ‖x n - 0‖ * ‖x n - 0‖) ∧
      Tendsto x atTop (𝓝 (0 : ℝ)) := by
  have hderiv : ∀ x : ℝ, HasDerivAt holderFracFun (1 - (max x 0) ^ (1 / 2 : ℝ)) x := by
    intro x
    have hpow := (hasDerivAt_posPart_rpow (p := (3 / 2 : ℝ)) (by norm_num) x).const_mul (2 / 3 : ℝ)
    have heq : (2 / 3 : ℝ) * (3 / 2 * (max x 0) ^ ((3 / 2 : ℝ) - 1)) = (max x 0) ^ (1 / 2 : ℝ) := by
      rw [show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num]; ring
    rw [heq] at hpow
    exact (hasDerivAt_id x).sub hpow
  have hDiff : DifferentiableOn ℝ holderFracFun Set.univ :=
    fun z _ ↦ (hderiv z).differentiableAt.differentiableWithinAt
  have hx0_eq : holderFracFun 0 = 0 := by norm_num [holderFracFun]
  have hA : fderiv ℝ holderFracFun 0 = (ContinuousLinearEquiv.refl ℝ ℝ : ℝ →L[ℝ] ℝ) := by
    ext
    rw [(hderiv 0).hasFDerivAt.fderiv]
    norm_num
  have hHolder : ∀ x ∈ (Set.univ : Set ℝ), ∀ y ∈ (Set.univ : Set ℝ),
      ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ).comp
        (fderiv ℝ holderFracFun x - fderiv ℝ holderFracFun y)‖ ≤ 1 * ‖x - y‖ ^ (1 / 2 : ℝ) := by
    intro x _ y _
    have hnorm : ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ).comp
        (fderiv ℝ holderFracFun x - fderiv ℝ holderFracFun y)‖ =
        |(max y 0) ^ (1 / 2 : ℝ) - (max x 0) ^ (1 / 2 : ℝ)| := by
      have hfx : fderiv ℝ holderFracFun x =
          (1 - (max x 0) ^ (1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by
        ext; rw [(hderiv x).hasFDerivAt.fderiv]; simp [smul_eq_mul]
      have hfy : fderiv ℝ holderFracFun y =
          (1 - (max y 0) ^ (1 / 2 : ℝ)) • ContinuousLinearMap.id ℝ ℝ := by
        ext; rw [(hderiv y).hasFDerivAt.fderiv]; simp [smul_eq_mul]
      rw [hfx, hfy, ← sub_smul]
      have hsub : (1 - (max x 0) ^ (1 / 2 : ℝ)) - (1 - (max y 0) ^ (1 / 2 : ℝ)) =
          (max y 0) ^ (1 / 2 : ℝ) - (max x 0) ^ (1 / 2 : ℝ) := by ring
      rw [hsub]
      apply le_antisymm
      · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
        simp [smul_eq_mul]
      · have h1 := ContinuousLinearMap.unit_le_opNorm
          (((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ).comp
            (((max y 0) ^ (1 / 2 : ℝ) - (max x 0) ^ (1 / 2 : ℝ)) •
              ContinuousLinearMap.id ℝ ℝ)) (1 : ℝ) (by norm_num)
        simpa using h1
    rw [hnorm, one_mul, Real.norm_eq_abs]
    have hsqrt : |(max y 0) ^ (1 / 2 : ℝ) - (max x 0) ^ (1 / 2 : ℝ)| ≤ |x - y| ^ (1 / 2 : ℝ) := by
      have h12 : ∀ u : ℝ, u ^ (1 / 2 : ℝ) = Real.sqrt u := fun u ↦ (Real.sqrt_eq_rpow u).symm
      rw [h12, h12, h12]
      have hsq : |Real.sqrt (max y 0) - Real.sqrt (max x 0)| ^ 2 ≤ |x - y| := by
        have hdiff_abs : |Real.sqrt (max y 0) - Real.sqrt (max x 0)| ^ 2 ≤
            |(Real.sqrt (max y 0)) ^ 2 - (Real.sqrt (max x 0)) ^ 2| := by
          rw [sq_abs, sq_sub_sq, abs_mul, sq]
          have hle : |Real.sqrt (max y 0) - Real.sqrt (max x 0)| ≤
              Real.sqrt (max y 0) + Real.sqrt (max x 0) := by
            rw [abs_le]
            constructor <;> linarith [Real.sqrt_nonneg (max y 0), Real.sqrt_nonneg (max x 0)]
          have hadd_abs : |Real.sqrt (max y 0) + Real.sqrt (max x 0)| =
              Real.sqrt (max y 0) + Real.sqrt (max x 0) :=
            abs_of_nonneg (by positivity)
          rw [hadd_abs]
          calc (Real.sqrt (max y 0) - Real.sqrt (max x 0)) *
                (Real.sqrt (max y 0) - Real.sqrt (max x 0))
              = |Real.sqrt (max y 0) - Real.sqrt (max x 0)| *
                  |Real.sqrt (max y 0) - Real.sqrt (max x 0)| := by rw [← sq, ← sq, sq_abs]
            _ ≤ (Real.sqrt (max y 0) + Real.sqrt (max x 0)) *
                  |Real.sqrt (max y 0) - Real.sqrt (max x 0)| :=
                mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        rw [Real.sq_sqrt (le_max_right _ _), Real.sq_sqrt (le_max_right _ _)] at hdiff_abs
        have hmax_le : |max y 0 - max x 0| ≤ |x - y| := by
          rw [abs_sub_comm]
          have hxy : max x 0 ≤ max y 0 + |x - y| :=
            max_le (by linarith [le_max_left y 0, le_abs_self (x - y)]) (by positivity)
          have hyx : max y 0 ≤ max x 0 + |x - y| :=
            max_le (by linarith [le_max_left x 0, neg_le_abs (x - y)]) (by positivity)
          exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
        exact hdiff_abs.trans hmax_le
      calc |Real.sqrt (max y 0) - Real.sqrt (max x 0)|
          = Real.sqrt (|Real.sqrt (max y 0) - Real.sqrt (max x 0)| ^ 2) :=
            (Real.sqrt_sq (abs_nonneg _)).symm
        _ ≤ Real.sqrt |x - y| := Real.sqrt_le_sqrt hsq
    exact hsqrt
  have hHolder0 : ∀ x ∈ (Set.univ : Set ℝ),
      ‖((ContinuousLinearEquiv.refl ℝ ℝ).symm : ℝ →L[ℝ] ℝ).comp
        (fderiv ℝ holderFracFun x - fderiv ℝ holderFracFun 0)‖ ≤ 1 * ‖x - 0‖ ^ (1 / 2 : ℝ) :=
    fun x hx ↦ hHolder x hx 0 (mem_univ 0)
  have hmain := holder_local_convergence isOpen_univ convex_univ hDiff (mem_univ 0) hx0_eq hA
    (by norm_num) le_rfl (by norm_num) (by norm_num) hHolder0 hHolder (subset_univ _) hx₀
  refine ⟨fun n ↦ ?_, hmain.2.1⟩
  rcases hmain.1 n with ⟨hw, hxn, _, _, _, _, _, _, _, _, _, hnext, _⟩
  exact ⟨hw, hxn, hnext⟩

end Papers.arxiv_2112_04080.SeventhOrderConvergence
