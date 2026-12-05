module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jordi Penalva, Mathieu Desroches, Antonio
   E. Teruel, Catalina Vich, "Slow passage through a Hopf-like bifurcation in piecewise linear
   systems: application to elliptic bursting", arXiv:2111.12416,
   https://arxiv.org/abs/2111.12416, DOI: https://doi.org/10.1063/5.0101778. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_12416.TwoRegions
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Horizontal-Slice Distances and Unswitched Maximal Delay (`Lemma 2` and `Theorem 1`)

This module formalizes Section 2 (`\label{lema:dist}` Lemma 2 and the unswitched `\label{thm:du}`
Theorem 1 bounds) of Penalva, Desroches, Teruel, and Vich (`arXiv:2111.12416v1`) under standard
Lean axioms (switched-flow Theorem 1 appears in `Papers.arxiv_2111_12416.TwoRegionsSwitched`
and Appendix B appears in `Papers.arxiv_2111_12416.TwoRegionsWayInOut`):

1. **Horizontal slice planes and slice distances
   (`\eqref{def:distance1}`–`\eqref{def:distance2}`)**: horizontal planes
   $\pi(z_0, t) = \{z = z_0 + \varepsilon t\}$, intersection points `twoRegionSlicePointR` and
   `twoRegionSlicePointL` with the canonical slow manifolds $\mathcal{S}_\varepsilon^r$ and
   $\mathcal{S}_\varepsilon^a$, and horizontal slice distances `twoRegionDistR` ($d_R$) and
   `twoRegionDistL` ($d_L$) along the zone solutions `twoRegionSolR`/`twoRegionSolL` (agreeing
   with `twoRegionFlow` under half-space confinement).
2. **Lemma 2 (`\label{lema:dist}`, `\eqref{eq:dist_2d}`–`\eqref{eq:dist_2dD}`) and modulation
   bounds**: exact polar formulas for $d_R, d_L$, exact cosine identities for $C(t), D(t)$, tight
   bounds $1 - \frac{k}{2} \le C(t) \le 1 + \frac{k}{2} < 2$ and
   $1 - \frac{m}{2} \le D(t) \le 1 + \frac{m}{2} < 2$, and counterexamples at $k = \frac{31}{16}$
   and $m = \frac{31}{16}$ disproving $\frac{1}{16} < |C(t)|, |D(t)|$ on $[15/8, 2)$.
3. **Theorem 1 (`\label{thm:du}`, `\eqref{eq:zd2d}`) along unswitched `twoRegionSolR`**: sharp
   bounds, exact agreement with `\eqref{eq:zd2d}` for $0 < k < 15/8$, and
   $z_d(\varepsilon) \to 0$ as $\varepsilon \to 0^+$.

## Main declarations

* `Papers.arxiv_2111_12416.twoRegionSlicePlane`, `twoRegionSlicePointR`, `twoRegionSlicePointL`,
  `twoRegionDistR`, `twoRegionDistL`, `dist_horizontal_three`.
* `Papers.arxiv_2111_12416.twoRegionDistR_eq`, `twoRegionModR_eq_cos`, `twoRegionModR_bounds`,
  `twoRegionModR_erratum_counterexample`, `twoRegionDistL_eq`, `twoRegionModL_eq_cos`,
  `twoRegionModL_bounds`, `twoRegionModL_erratum_counterexample`.
* `Papers.arxiv_2111_12416.twoRegionMaxDelay_bounds`, `twoRegionMaxDelay`,
  `tendsto_twoRegionMaxDelay_nhdsGT_zero`, `twoRegionDistR_log_bounds`,
  `exists_twoRegionDistR_eq_of_lt_initial`.

## Source correspondence & errata

Corresponds to Section 2 (lines 224–342) of `PDTV.tex`
(`arXiv:2111.12416v1`):

* `\eqref{eq:dist_2d}`–`\eqref{eq:dist_2dD}` (`PDTV.tex:244,250,274`): $C(t) = 1 +
  \frac{k}{2}\cos(\sqrt{4-k^2}\,t + \theta_1 + \theta_2)$ and $D(t) = 1 -
  \frac{m}{2}\cos(\sqrt{4-m^2}\,t + \theta_{L,1} + \theta_{L,2})$ fall below $1/16$ on
  $[15/8, 2)$ (`twoRegionModR_erratum_counterexample`, `twoRegionModL_erratum_counterexample`).
-/

public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_2111_12416

/-! ### Private Euclidean, trigonometric, and logarithmic helpers -/

private theorem euclideanThree_ext {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i; exacts [h0, h1, h2]

/-- Horizontal-slice Euclidean distance between two points sharing their third coordinate. -/
theorem dist_horizontal_three {u v : EuclideanSpace ℝ (Fin 3)} (hz : u 2 = v 2) :
    dist u v = Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have h0 : ‖(u - v) 0‖ ^ 2 = (u 0 - v 0) ^ 2 := by simp [Real.norm_eq_abs]
  have h1 : ‖(u - v) 1‖ ^ 2 = (u 1 - v 1) ^ 2 := by simp [Real.norm_eq_abs]
  have h2 : ‖(u - v) 2‖ ^ 2 = 0 := by simp [hz]
  rw [h0, h1, h2, add_zero]

private theorem four_sub_sq_pos_of_abs {s : ℝ} (hs : |s| < 2) : 0 < 4 - s ^ 2 := by
  have hsq : s ^ 2 < 2 ^ 2 := sq_lt_sq.2 (by simpa using hs); linarith

private theorem abs_lt_two_of_pos_lt_two {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) : |s| < 2 :=
  abs_lt.2 ⟨by linarith, hs2⟩

private theorem linear_comb_cos_sin_eq_polar (A B φ : ℝ) :
    A * Real.cos φ + B * Real.sin φ =
      Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (Complex.arg (⟨A, -B⟩ : ℂ) + φ) := by
  let w : ℂ := ⟨A, -B⟩
  have hnorm : ‖w‖ = Real.sqrt (A ^ 2 + B ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : A * A + (-B) * (-B) = A ^ 2 + B ^ 2 := by ring
    rw [hsq]
  have hcos : ‖w‖ * Real.cos w.arg = A := Complex.norm_mul_cos_arg w
  have hsin : ‖w‖ * Real.sin w.arg = -B := Complex.norm_mul_sin_arg w
  calc A * Real.cos φ + B * Real.sin φ
      = (‖w‖ * Real.cos w.arg) * Real.cos φ - (‖w‖ * Real.sin w.arg) * Real.sin φ := by
          rw [hcos, hsin]; ring
    _ = ‖w‖ * (Real.cos w.arg * Real.cos φ - Real.sin w.arg * Real.sin φ) := by ring
    _ = Real.sqrt (A ^ 2 + B ^ 2) * Real.cos (w.arg + φ) := by rw [← Real.cos_add, hnorm]

private theorem cos_sq_add_cos_sq_eq (θ₁ θ₂ φ : ℝ) :
    Real.cos (θ₁ + φ) ^ 2 + Real.cos (θ₂ + φ) ^ 2 =
      1 + Real.cos (θ₁ - θ₂) * Real.cos (2 * φ + θ₁ + θ₂) := by
  have h1 : Real.cos (θ₁ + φ) ^ 2 = (1 + Real.cos (2 * (θ₁ + φ))) / 2 := by
    linarith [Real.cos_two_mul (θ₁ + φ)]
  have h2 : Real.cos (θ₂ + φ) ^ 2 = (1 + Real.cos (2 * (θ₂ + φ))) / 2 := by
    linarith [Real.cos_two_mul (θ₂ + φ)]
  have ha : 2 * (θ₁ + φ) = (2 * φ + θ₁ + θ₂) + (θ₁ - θ₂) := by ring
  have hb : 2 * (θ₂ + φ) = (2 * φ + θ₁ + θ₂) - (θ₁ - θ₂) := by ring
  rw [h1, h2, ha, hb, Real.cos_add (2 * φ + θ₁ + θ₂) (θ₁ - θ₂),
    Real.cos_sub (2 * φ + θ₁ + θ₂) (θ₁ - θ₂)]
  ring

private theorem cos_arg_sub_of_norm_eq {w₁ w₂ : ℂ} {R : ℝ}
    (hR : 0 < R) (h1 : ‖w₁‖ = R) (h2 : ‖w₂‖ = R) :
    Real.cos (w₁.arg - w₂.arg) = (w₁.re * w₂.re + w₁.im * w₂.im) / R ^ 2 := by
  have hsq : Real.cos (w₁.arg - w₂.arg) * R ^ 2 = w₁.re * w₂.re + w₁.im * w₂.im := by
    rw [Real.cos_sub]
    calc (Real.cos w₁.arg * Real.cos w₂.arg + Real.sin w₁.arg * Real.sin w₂.arg) * R ^ 2
        = (R * Real.cos w₁.arg) * (R * Real.cos w₂.arg) +
            (R * Real.sin w₁.arg) * (R * Real.sin w₂.arg) := by ring
      _ = (‖w₁‖ * Real.cos w₁.arg) * (‖w₂‖ * Real.cos w₂.arg) +
            (‖w₁‖ * Real.sin w₁.arg) * (‖w₂‖ * Real.sin w₂.arg) := by rw [h1, h2]
      _ = w₁.re * w₂.re + w₁.im * w₂.im := by
          rw [Complex.norm_mul_cos_arg, Complex.norm_mul_cos_arg,
            Complex.norm_mul_sin_arg, Complex.norm_mul_sin_arg]
  exact (eq_div_iff (pow_ne_zero 2 hR.ne')).2 hsq

private theorem right_quad_coeffs_algebra {s u v : ℝ} (hs : |s| < 2) :
    let D := Real.sqrt (4 - s ^ 2)
    let a := -u
    let b := (s * u - 2 * v) / D
    let c := -s * u + v
    let d := ((s ^ 2 - 2) * u - s * v) / D
    let Q := (4 / (4 - s ^ 2)) * (u ^ 2 - s * u * v + v ^ 2)
    a ^ 2 + b ^ 2 = Q ∧ c ^ 2 + d ^ 2 = Q ∧ a * c + b * d = (s / 2) * Q := by
  intro D a b c d Q
  have hΔ : 0 < 4 - s ^ 2 := four_sub_sq_pos_of_abs hs
  have hΔ_ne : 4 - s ^ 2 ≠ 0 := hΔ.ne'
  have hD_sq : D ^ 2 = 4 - s ^ 2 := Real.sq_sqrt hΔ.le
  refine ⟨?_, ?_, ?_⟩
  · dsimp [a, b, Q]; rw [div_pow, hD_sq]; field_simp [hΔ_ne]; ring
  · dsimp [c, d, Q]; rw [div_pow, hD_sq]; field_simp [hΔ_ne]; ring
  · dsimp [a, b, c, d, Q]; rw [div_mul_div_comm, ← sq, hD_sq]; field_simp [hΔ_ne]; ring

private theorem quad_form_pos_of_abs_lt_two {s u v : ℝ} (hs : |s| < 2) (huv : ¬(v = 0 ∧ u = 0)) :
    0 < (4 / (4 - s ^ 2)) * (u ^ 2 - s * u * v + v ^ 2) := by
  have hΔ : 0 < 4 - s ^ 2 := four_sub_sq_pos_of_abs hs
  have hquad : 0 < u ^ 2 - s * u * v + v ^ 2 := by
    have h4 : 4 * (u ^ 2 - s * u * v + v ^ 2) = (2 * u - s * v) ^ 2 + (4 - s ^ 2) * v ^ 2 := by
      ring
    by_cases hv : v = 0
    · have hu : u ≠ 0 := fun h ↦ huv ⟨hv, h⟩
      subst hv
      nlinarith [sq_pos_of_ne_zero hu]
    · have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
      nlinarith [sq_nonneg (2 * u - s * v)]
  exact mul_pos (div_pos (by norm_num) hΔ) hquad

private theorem tendsto_mul_log_const_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun ε : ℝ ↦ ε * Real.log (c * ε)) (𝓝[>] 0) (𝓝 0) := by
  have hmul : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ c * ε) (𝓝 0) (𝓝 (c * 0)) :=
      tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hlog : Tendsto (fun ε : ℝ ↦ (c * ε) * Real.log (c * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝 0) (𝓝 (0 * Real.log 0)) :=
      Real.continuous_mul_log.tendsto 0
    rw [zero_mul] at h0
    exact h0.comp hmul
  have hscale : Tendsto (fun ε : ℝ ↦ c⁻¹ * ((c * ε) * Real.log (c * ε))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul hlog
  refine hscale.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε _
  field_simp [hc.ne']

/-- Logarithmic exit-time bounds deduced from `ϑ * exp(k/2 * t) * sqrt C = δ` when
`1 - k/2 ≤ C < 2`. -/
theorem twoRegionDistR_log_bounds {k ε ϑ C t δ : ℝ}
    (hk0 : 0 < k) (_hk2 : k < 2) (hε : 0 < ε) (hδ : 0 < δ) (hϑ : 0 < ϑ) (hC0 : 0 < C)
    (hC_lo : 1 - k / 2 ≤ C) (hC_hi : C < 2)
    (hd : ϑ * Real.exp (k / 2 * t) * Real.sqrt C = δ) :
    -(2 * ε / k) * Real.log (Real.sqrt 2 * ϑ / δ) < ε * t ∧
      ε * t ≤ -(2 * ε / k) * Real.log (Real.sqrt (1 - k / 2) * ϑ / δ) ∧
      (1 / 16 < C → ε * t < -(2 * ε / k) * Real.log (ϑ / (4 * δ))) := by
  have hsq1 : ϑ ^ 2 * Real.exp (k * t) * C = δ ^ 2 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hd
    have hexp2 : Real.exp ((2 : ℕ) * (k / 2 * t)) = Real.exp (k * t) := by
      push_cast; congr 1; ring
    rw [mul_pow, mul_pow, Real.sq_sqrt hC0.le, ← Real.exp_nat_mul, hexp2] at hsq
    exact hsq
  have hexp_pos : 0 < Real.exp (k * t) := Real.exp_pos _
  have hpos_prod : 0 < ϑ ^ 2 * Real.exp (k * t) := mul_pos (sq_pos_of_pos hϑ) hexp_pos
  have h_lo_exp : ((Real.sqrt 2 * ϑ / δ) ^ 2)⁻¹ < Real.exp (k * t) := by
    have h1 : δ ^ 2 < ϑ ^ 2 * Real.exp (k * t) * 2 := by nlinarith
    have h2 : (Real.sqrt 2 * ϑ / δ) ^ 2 = 2 * ϑ ^ 2 / δ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2, inv_div, div_lt_iff₀ (by positivity)]
    linarith
  have h_lo : -(2 * ε / k) * Real.log (Real.sqrt 2 * ϑ / δ) < ε * t := by
    have hlog := Real.log_lt_log (inv_pos.2 (sq_pos_of_pos (by positivity))) h_lo_exp
    rw [Real.log_inv, Real.log_pow, Real.log_exp] at hlog
    have hscale : ε / k * (-((2 : ℕ) * Real.log (Real.sqrt 2 * ϑ / δ))) < ε / k * (k * t) :=
      mul_lt_mul_of_pos_left hlog (div_pos hε hk0)
    have hcancel : ε / k * (k * t) = ε * t := by field_simp [hk0.ne']
    have hring : ε / k * -(2 * Real.log (Real.sqrt 2 * ϑ / δ)) =
        -(2 * ε / k) * Real.log (Real.sqrt 2 * ϑ / δ) := by ring
    push_cast at hscale
    linarith
  have h1k : 0 < 1 - k / 2 := by linarith
  have h_hi_exp : Real.exp (k * t) ≤ ((Real.sqrt (1 - k / 2) * ϑ / δ) ^ 2)⁻¹ := by
    have h1 : ϑ ^ 2 * Real.exp (k * t) * (1 - k / 2) ≤ δ ^ 2 := by nlinarith
    have h2 : (Real.sqrt (1 - k / 2) * ϑ / δ) ^ 2 = (1 - k / 2) * ϑ ^ 2 / δ ^ 2 := by
      rw [div_pow, mul_pow, Real.sq_sqrt h1k.le]
    rw [h2, inv_div, le_div_iff₀ (by positivity)]
    linarith
  have h_hi : ε * t ≤ -(2 * ε / k) * Real.log (Real.sqrt (1 - k / 2) * ϑ / δ) := by
    have hlog := Real.log_le_log hexp_pos h_hi_exp
    rw [Real.log_inv, Real.log_pow, Real.log_exp] at hlog
    have hscale : ε / k * (k * t) ≤
        ε / k * (-((2 : ℕ) * Real.log (Real.sqrt (1 - k / 2) * ϑ / δ))) :=
      mul_le_mul_of_nonneg_left hlog (div_pos hε hk0).le
    have hcancel : ε / k * (k * t) = ε * t := by field_simp [hk0.ne']
    have hring : ε / k * -(2 * Real.log (Real.sqrt (1 - k / 2) * ϑ / δ)) =
        -(2 * ε / k) * Real.log (Real.sqrt (1 - k / 2) * ϑ / δ) := by ring
    push_cast at hscale
    linarith
  refine ⟨h_lo, h_hi, fun hC16 ↦ ?_⟩
  have h_hi16_exp : Real.exp (k * t) < ((ϑ / (4 * δ)) ^ 2)⁻¹ := by
    have h1 : ϑ ^ 2 * Real.exp (k * t) * (1 / 16) < δ ^ 2 := by nlinarith
    have h2 : (ϑ / (4 * δ)) ^ 2 = ϑ ^ 2 / (16 * δ ^ 2) := by ring
    rw [h2, inv_div, lt_div_iff₀ (by positivity)]
    linarith
  have hlog := Real.log_lt_log hexp_pos h_hi16_exp
  rw [Real.log_inv, Real.log_pow, Real.log_exp] at hlog
  have hscale : ε / k * (k * t) < ε / k * (-((2 : ℕ) * Real.log (ϑ / (4 * δ)))) :=
    mul_lt_mul_of_pos_left hlog (div_pos hε hk0)
  have hcancel : ε / k * (k * t) = ε * t := by field_simp [hk0.ne']
  have hring : ε / k * -(2 * Real.log (ϑ / (4 * δ))) =
      -(2 * ε / k) * Real.log (ϑ / (4 * δ)) := by ring
  push_cast at hscale
  linarith

/-! ### 1. Horizontal slice planes (`\eqref{def:distance1}`–`\eqref{def:distance2}`) -/

/-- Horizontal slice plane `\pi(z_0, t) = \{z = z_0 + \varepsilon t\}` along the slow drift. -/
@[expose] def twoRegionSlicePlane (z₀ ε t : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  { u | u 2 = z₀ + ε * t }

/-- Definitional expansion of `twoRegionSlicePlane`. -/
theorem twoRegionSlicePlane_def (z₀ ε t : ℝ) :
    twoRegionSlicePlane z₀ ε t = { u | u 2 = z₀ + ε * t } := rfl

/-- Membership characterization for `twoRegionSlicePlane`. -/
@[simp, grind =]
theorem mem_twoRegionSlicePlane {z₀ ε t : ℝ} {u : EuclideanSpace ℝ (Fin 3)} :
    u ∈ twoRegionSlicePlane z₀ ε t ↔ u 2 = z₀ + ε * t := Iff.rfl

/-- Horizontal slice point `(\hat{x}(t), \hat{y}(t), \hat{z}(t))` on `\mathcal{S}_\varepsilon^r`
at height `z_0 + \varepsilon t`. -/
@[expose] noncomputable def twoRegionSlicePointR (k z₀ ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z₀ + ε * t + k * ε, k * (z₀ + ε * t + k * ε) - ε, z₀ + ε * t]

/-- Horizontal slice point `(\hat{x}(t), \hat{y}(t), \hat{z}(t))` on `\mathcal{S}_\varepsilon^a`
at height `z_0 + \varepsilon t`. -/
@[expose] noncomputable def twoRegionSlicePointL (m z₀ ε t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z₀ + ε * t - m * ε, -m * (z₀ + ε * t - m * ε) - ε, z₀ + ε * t]

/-- `twoRegionSlicePointR k z₀ ε t` always lies in `twoRegionSlicePlane z₀ ε t`. -/
theorem twoRegionSlicePointR_mem_slicePlane (k z₀ ε t : ℝ) :
    twoRegionSlicePointR k z₀ ε t ∈ twoRegionSlicePlane z₀ ε t := rfl

/-- `twoRegionSlicePointL m z₀ ε t` always lies in `twoRegionSlicePlane z₀ ε t`. -/
theorem twoRegionSlicePointL_mem_slicePlane (m z₀ ε t : ℝ) :
    twoRegionSlicePointL m z₀ ε t ∈ twoRegionSlicePlane z₀ ε t := rfl

/-- When `0 ≤ z₀ + ε * t + k * ε`, `twoRegionSlicePointR k z₀ ε t` lies on
`twoRegionSlowRepelling k ε`. -/
theorem twoRegionSlicePointR_mem_slowRepelling {k z₀ ε t : ℝ} (hx : 0 ≤ z₀ + ε * t + k * ε) :
    twoRegionSlicePointR k z₀ ε t ∈ twoRegionSlowRepelling k ε := by
  set r := z₀ + ε * t + k * ε
  have hpt : twoRegionSlicePointR k z₀ ε t =
      twoRegionFlow 0 k ε 0 (WithLp.toLp 2 ![r, k * r - ε, r - k * ε]) := by
    rw [Flow.map_zero_apply]
    apply euclideanThree_ext
    · simp [twoRegionSlicePointR, r]
    · simp [twoRegionSlicePointR, r]
    · simp [twoRegionSlicePointR, r]
  rw [hpt]
  refine (twoRegionFlow_eq_affineDriftCurve_right (m := 0) (k := k) (ε := ε) (r := r) (t := 0)
    fun s hs ↦ ?_).2
  rw [Set.uIcc_self, Set.mem_singleton_iff] at hs
  subst hs
  simpa [r] using hx

/-- When `z₀ + ε * t - m * ε ≤ 0`, `twoRegionSlicePointL m z₀ ε t` lies on
`twoRegionSlowAttracting m ε`. -/
theorem twoRegionSlicePointL_mem_slowAttracting {m z₀ ε t : ℝ} (hx : z₀ + ε * t - m * ε ≤ 0) :
    twoRegionSlicePointL m z₀ ε t ∈ twoRegionSlowAttracting m ε := by
  set r := z₀ + ε * t - m * ε
  have hpt : twoRegionSlicePointL m z₀ ε t =
      twoRegionFlow m 0 ε 0 (WithLp.toLp 2 ![r, -m * r - ε, r + m * ε]) := by
    rw [Flow.map_zero_apply]
    apply euclideanThree_ext
    · simp [twoRegionSlicePointL, r]
    · simp [twoRegionSlicePointL, r]
    · simp [twoRegionSlicePointL, r]
  rw [hpt]
  refine (twoRegionFlow_eq_affineDriftCurve_left (m := m) (k := 0) (ε := ε) (r := r) (t := 0)
    fun s hs ↦ ?_).2
  rw [Set.uIcc_self, Set.mem_singleton_iff] at hs
  subst hs
  simpa [r] using hx

/-- Horizontal-slice distance `d_R(t, p)` (`\eqref{def:distance1}`) from the right-zone trajectory
`twoRegionSolR k ε t p` to `twoRegionSlicePointR k (p 2) ε t`. -/
@[expose] noncomputable def twoRegionDistR (k ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dist (twoRegionSolR k ε t p) (twoRegionSlicePointR k (p 2) ε t)

/-- Horizontal-slice distance `d_L(t, p)` (`\eqref{def:distance2}`) from the left-zone trajectory
`twoRegionSolL m ε t p` to `twoRegionSlicePointL m (p 2) ε t`. -/
@[expose] noncomputable def twoRegionDistL (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dist (twoRegionSolL m ε t p) (twoRegionSlicePointL m (p 2) ε t)

/-- Whenever `twoRegionSolR k ε s p` stays in `{0 ≤ x}` on `Set.uIcc 0 t`, `twoRegionDistR k ε t p`
equals the Euclidean distance from `twoRegionFlow m k ε t p` to `twoRegionSlicePointR`. -/
theorem twoRegionDistR_eq_dist_twoRegionFlow_of_mem {m k ε t : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hmem : ∀ s ∈ Set.uIcc 0 t, 0 ≤ (twoRegionSolR k ε s p) 0) :
    twoRegionDistR k ε t p =
      dist (twoRegionFlow m k ε t p) (twoRegionSlicePointR k (p 2) ε t) := by
  rw [twoRegionDistR, twoRegionFlow_eq_twoRegionSolR_of_mem hk0 hk2 hmem]

/-- Whenever `twoRegionSolL m ε s p` stays in `{x ≤ 0}` on `Set.uIcc 0 t`, `twoRegionDistL m ε t p`
equals the Euclidean distance from `twoRegionFlow m k ε t p` to `twoRegionSlicePointL`. -/
theorem twoRegionDistL_eq_dist_twoRegionFlow_of_mem {m k ε t : ℝ} (hm0 : 0 < m) (hm2 : m < 2)
    {p : EuclideanSpace ℝ (Fin 3)} (hmem : ∀ s ∈ Set.uIcc 0 t, (twoRegionSolL m ε s p) 0 ≤ 0) :
    twoRegionDistL m ε t p =
      dist (twoRegionFlow m k ε t p) (twoRegionSlicePointL m (p 2) ε t) := by
  rw [twoRegionDistL, twoRegionFlow_eq_twoRegionSolL_of_mem hm0 hm2 hmem]

private theorem twoRegionSolL_apply_coords (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    (twoRegionSolL m ε t p) 0 = (twoRegionSolR (-m) ε t p) 0 ∧
      (twoRegionSolL m ε t p) 1 = (twoRegionSolR (-m) ε t p) 1 ∧
      (twoRegionSolL m ε t p) 2 = (twoRegionSolR (-m) ε t p) 2 := by
  have h4 : 4 - (-m) ^ 2 = 4 - m ^ 2 := by ring
  refine ⟨?_, ?_, rfl⟩
  · change p 2 + ε * t - m * ε + Real.exp (-m / 2 * t) *
        ((p 0 - p 2 + m * ε) * Real.cos (Dynamics.focusFreq m * t) +
          ((-m * (p 2 - m * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - m ^ 2)) *
            Real.sin (Dynamics.focusFreq m * t)) =
      p 2 + ε * t + -m * ε + Real.exp (-m / 2 * t) *
        ((p 0 - p 2 - -m * ε) * Real.cos (Dynamics.focusFreq (-m) * t) +
          ((-m * (p 2 + -m * ε + p 0) - 2 * (p 1 + ε)) / Real.sqrt (4 - (-m) ^ 2)) *
            Real.sin (Dynamics.focusFreq (-m) * t))
    rw [Dynamics.focusFreq_neg, h4]
    congr 1; · ring
    (congr 1; ring)
  · change -m * (p 2 + ε * t - m * ε) - ε + Real.exp (-m / 2 * t) *
        ((m * (p 2 - m * ε) + (p 1 + ε)) * Real.cos (Dynamics.focusFreq m * t) +
          ((m ^ 2 * (p 2 - m * ε) + m * (p 1 + ε) + 2 * (p 0 - p 2 + m * ε)) /
            Real.sqrt (4 - m ^ 2)) * Real.sin (Dynamics.focusFreq m * t)) =
      -m * (p 2 + ε * t + -m * ε) - ε + Real.exp (-m / 2 * t) *
        ((- -m * (p 2 + -m * ε) + (p 1 + ε)) * Real.cos (Dynamics.focusFreq (-m) * t) +
          (((-m) ^ 2 * (p 2 + -m * ε) - -m * (p 1 + ε) + 2 * (p 0 - p 2 - -m * ε)) /
            Real.sqrt (4 - (-m) ^ 2)) * Real.sin (Dynamics.focusFreq (-m) * t))
    rw [Dynamics.focusFreq_neg, h4]
    simp only [neg_mul, neg_neg, neg_sq]
    ring

private theorem twoRegionDistL_eq_twoRegionDistR_neg (m ε t : ℝ) (p : EuclideanSpace ℝ (Fin 3)) :
    twoRegionDistL m ε t p = twoRegionDistR (-m) ε t p := by
  have hc := twoRegionSolL_apply_coords m ε t p
  have hsol : twoRegionSolL m ε t p = twoRegionSolR (-m) ε t p :=
    euclideanThree_ext hc.1 hc.2.1 hc.2.2
  have hpt : twoRegionSlicePointL m (p 2) ε t = twoRegionSlicePointR (-m) (p 2) ε t := by
    apply euclideanThree_ext <;> simp [twoRegionSlicePointL, twoRegionSlicePointR, sub_eq_add_neg]
  rw [twoRegionDistL, twoRegionDistR, hsol, hpt]

/-! ### 2. Lemma 2 (`\label{lema:dist}`, `\eqref{eq:dist_2d}`–`\eqref{eq:dist_2dD}`) and erratum -/

/-- Squared oscillation amplitude `\vartheta_R^2` for initial condition
`(0, y_0, z_0)` in the right region. -/
@[expose] noncomputable def twoRegionAmpRSq (k ε y₀ z₀ : ℝ) : ℝ :=
  (4 / (4 - k ^ 2)) * ((y₀ + ε) ^ 2 + (z₀ + k * ε) * (z₀ - k * y₀))

/-- Oscillation amplitude `\vartheta_R = \sqrt{\vartheta_R^2}` for `(0, y_0, z_0)`. -/
@[expose] noncomputable def twoRegionAmpR (k ε y₀ z₀ : ℝ) : ℝ :=
  Real.sqrt (twoRegionAmpRSq k ε y₀ z₀)

/-- First quadrature phase angle `\theta_1` for `(0, y_0, z_0)`. -/
noncomputable def twoRegionPhaseR1 (k ε y₀ z₀ : ℝ) : ℝ :=
  Complex.arg (⟨-(z₀ + k * ε),
    -(k * (z₀ + k * ε) - 2 * (y₀ + ε)) / Real.sqrt (4 - k ^ 2)⟩ : ℂ)

/-- Second quadrature phase angle `\theta_2` for `(0, y_0, z_0)`. -/
noncomputable def twoRegionPhaseR2 (k ε y₀ z₀ : ℝ) : ℝ :=
  Complex.arg (⟨-k * (z₀ + k * ε) + (y₀ + ε),
    -((k ^ 2 - 2) * (z₀ + k * ε) - k * (y₀ + ε)) / Real.sqrt (4 - k ^ 2)⟩ : ℂ)

/-- Trigonometric modulation factor `C(t)` for `(0, y_0, z_0)`, normalized
to `1` at the degenerate equilibrium point `\mathbf{p}^r = (0, -\varepsilon, -k\varepsilon)`. -/
noncomputable def twoRegionModR (k ε y₀ z₀ t : ℝ) : ℝ :=
  if y₀ = -ε ∧ z₀ = -k * ε then 1
  else
    Real.cos (twoRegionPhaseR1 k ε y₀ z₀ + Dynamics.focusFreq k * t) ^ 2 +
      Real.cos (twoRegionPhaseR2 k ε y₀ z₀ + Dynamics.focusFreq k * t) ^ 2

/-- Characterizes `WithLp.toLp 2 ![0, y₀, z₀] = twoRegionPointR k ε`. -/
theorem eq_twoRegionPointR_iff (k ε y₀ z₀ : ℝ) :
    (WithLp.toLp 2 ![0, y₀, z₀] : EuclideanSpace ℝ (Fin 3)) = twoRegionPointR k ε ↔
      y₀ = -ε ∧ z₀ = -k * ε := by
  refine ⟨fun h ↦ ?_, fun ⟨hy, hz⟩ ↦ euclideanThree_ext rfl hy hz⟩
  have h1 : y₀ = -ε := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) h
  have h2 : z₀ = -k * ε := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) h
  exact ⟨h1, h2⟩

/-- Nonnegativity of `twoRegionAmpRSq k ε y₀ z₀` for `|k| < 2`. -/
theorem twoRegionAmpRSq_nonneg {k : ℝ} (hk : |k| < 2) (ε y₀ z₀ : ℝ) :
    0 ≤ twoRegionAmpRSq k ε y₀ z₀ := by
  have hΔ : 0 < 4 - k ^ 2 := four_sub_sq_pos_of_abs hk
  have hid : (y₀ + ε) ^ 2 + (z₀ + k * ε) * (z₀ - k * y₀) =
      (z₀ + k * ε) ^ 2 - k * (z₀ + k * ε) * (y₀ + ε) + (y₀ + ε) ^ 2 := by ring
  have hquad : 0 ≤ (z₀ + k * ε) ^ 2 - k * (z₀ + k * ε) * (y₀ + ε) + (y₀ + ε) ^ 2 := by
    have h4 : 4 * ((z₀ + k * ε) ^ 2 - k * (z₀ + k * ε) * (y₀ + ε) + (y₀ + ε) ^ 2) =
        (2 * (z₀ + k * ε) - k * (y₀ + ε)) ^ 2 + (4 - k ^ 2) * (y₀ + ε) ^ 2 := by ring
    nlinarith [sq_nonneg (2 * (z₀ + k * ε) - k * (y₀ + ε)), sq_nonneg (y₀ + ε)]
  rw [twoRegionAmpRSq, hid]
  exact mul_nonneg (div_nonneg (by norm_num) hΔ.le) hquad

/-- Strict positivity of `twoRegionAmpRSq k ε y₀ z₀` away from `\mathbf{p}^r` for `|k| < 2`. -/
theorem twoRegionAmpRSq_pos {k : ℝ} (hk : |k| < 2) {ε y₀ z₀ : ℝ}
    (hne : ¬(y₀ = -ε ∧ z₀ = -k * ε)) :
    0 < twoRegionAmpRSq k ε y₀ z₀ := by
  have hid : twoRegionAmpRSq k ε y₀ z₀ =
      (4 / (4 - k ^ 2)) * ((z₀ + k * ε) ^ 2 - k * (z₀ + k * ε) * (y₀ + ε) + (y₀ + ε) ^ 2) := by
    rw [twoRegionAmpRSq]; ring
  rw [hid]
  refine quad_form_pos_of_abs_lt_two hk fun ⟨hv, hu⟩ ↦ hne ⟨?_, ?_⟩ <;> linarith

/-- Polar coordinate representation `\eqref{eq:x0}` of `twoRegionSolR k ε t (0, y_0, z_0)`
for `|k| < 2`. -/
theorem twoRegionSolR_eq_polar {k : ℝ} (hk : |k| < 2) (ε y₀ z₀ t : ℝ) :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, y₀, z₀]
    let zt := z₀ + ε * t
    let ϑ := twoRegionAmpR k ε y₀ z₀
    let θ₁ := twoRegionPhaseR1 k ε y₀ z₀
    let θ₂ := twoRegionPhaseR2 k ε y₀ z₀
    twoRegionSolR k ε t p =
      WithLp.toLp 2
        ![zt + k * ε + ϑ * Real.exp (k / 2 * t) * Real.cos (θ₁ + Dynamics.focusFreq k * t),
          k * (zt + k * ε) - ε +
            ϑ * Real.exp (k / 2 * t) * Real.cos (θ₂ + Dynamics.focusFreq k * t),
          zt] := by
  intro p zt ϑ θ₁ θ₂
  set u := z₀ + k * ε
  set v := y₀ + ε
  set D := Real.sqrt (4 - k ^ 2)
  set aR := -u
  set bR := (k * u - 2 * v) / D
  set cR := -k * u + v
  set dR := ((k ^ 2 - 2) * u - k * v) / D
  have hquad := right_quad_coeffs_algebra (u := u) (v := v) hk
  have hQ : (4 / (4 - k ^ 2)) * (u ^ 2 - k * u * v + v ^ 2) = twoRegionAmpRSq k ε y₀ z₀ := by
    rw [twoRegionAmpRSq]; dsimp [u, v]; ring
  have hR1 : Real.sqrt (aR ^ 2 + bR ^ 2) = ϑ := by
    dsimp [ϑ, twoRegionAmpR]; rw [hquad.1, hQ]
  have hR2 : Real.sqrt (cR ^ 2 + dR ^ 2) = ϑ := by
    dsimp [ϑ, twoRegionAmpR]; rw [hquad.2.1, hQ]
  have hθ₁ : Complex.arg (⟨aR, -bR⟩ : ℂ) = θ₁ := by
    dsimp [θ₁, twoRegionPhaseR1, aR, bR, u, v, D]; congr 2; ring
  have hθ₂ : Complex.arg (⟨cR, -dR⟩ : ℂ) = θ₂ := by
    dsimp [θ₂, twoRegionPhaseR2, cR, dR, u, v, D]; congr 2; ring
  apply euclideanThree_ext
  · have hlin := linear_comb_cos_sin_eq_polar aR bR (Dynamics.focusFreq k * t)
    rw [hR1, hθ₁] at hlin
    have hcoeff0 :
        (0 - z₀ - k * ε) * Real.cos (Dynamics.focusFreq k * t) +
          ((k * (z₀ + k * ε + 0) - 2 * (y₀ + ε)) / D) * Real.sin (Dynamics.focusFreq k * t) =
        aR * Real.cos (Dynamics.focusFreq k * t) + bR * Real.sin (Dynamics.focusFreq k * t) := by
      dsimp [aR, bR, u, v]; ring
    have hcoord0 : (twoRegionSolR k ε t p) 0 =
        zt + k * ε +
          Real.exp (k / 2 * t) *
            ((0 - z₀ - k * ε) * Real.cos (Dynamics.focusFreq k * t) +
              ((k * (z₀ + k * ε + 0) - 2 * (y₀ + ε)) / D) *
                Real.sin (Dynamics.focusFreq k * t)) := rfl
    rw [hcoord0, hcoeff0, hlin]
    change zt + k * ε + Real.exp (k / 2 * t) * (ϑ * Real.cos (θ₁ + Dynamics.focusFreq k * t)) =
      zt + k * ε + ϑ * Real.exp (k / 2 * t) * Real.cos (θ₁ + Dynamics.focusFreq k * t)
    ring
  · have hlin := linear_comb_cos_sin_eq_polar cR dR (Dynamics.focusFreq k * t)
    rw [hR2, hθ₂] at hlin
    have hcoeff1 :
        (-k * (z₀ + k * ε) + (y₀ + ε)) * Real.cos (Dynamics.focusFreq k * t) +
          ((k ^ 2 * (z₀ + k * ε) - k * (y₀ + ε) + 2 * (0 - z₀ - k * ε)) / D) *
            Real.sin (Dynamics.focusFreq k * t) =
        cR * Real.cos (Dynamics.focusFreq k * t) + dR * Real.sin (Dynamics.focusFreq k * t) := by
      dsimp [cR, dR, u, v]; ring
    have hcoord1 : (twoRegionSolR k ε t p) 1 =
        k * (zt + k * ε) - ε +
          Real.exp (k / 2 * t) *
            ((-k * (z₀ + k * ε) + (y₀ + ε)) * Real.cos (Dynamics.focusFreq k * t) +
              ((k ^ 2 * (z₀ + k * ε) - k * (y₀ + ε) + 2 * (0 - z₀ - k * ε)) / D) *
                Real.sin (Dynamics.focusFreq k * t)) := rfl
    rw [hcoord1, hcoeff1, hlin]
    change k * (zt + k * ε) - ε +
        Real.exp (k / 2 * t) * (ϑ * Real.cos (θ₂ + Dynamics.focusFreq k * t)) =
      k * (zt + k * ε) - ε +
        ϑ * Real.exp (k / 2 * t) * Real.cos (θ₂ + Dynamics.focusFreq k * t)
    ring
  · rfl

/-- Cosine identity: for `0 < k < 2` and `(0, y_0, z_0) ≠ \mathbf{p}^r`,
`C(t) = 1 + (k / 2) * cos(\sqrt{4 - k^2} * t + \theta_1 + \theta_2)`. -/
theorem twoRegionModR_eq_cos {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) {ε y₀ z₀ : ℝ}
    (hne : ¬(y₀ = -ε ∧ z₀ = -k * ε)) (t : ℝ) :
    twoRegionModR k ε y₀ z₀ t =
      1 + (k / 2) *
        Real.cos (Real.sqrt (4 - k ^ 2) * t +
          twoRegionPhaseR1 k ε y₀ z₀ + twoRegionPhaseR2 k ε y₀ z₀) := by
  have hk_abs : |k| < 2 := abs_lt_two_of_pos_lt_two hk0 hk2
  rw [twoRegionModR, ite_eq_right (fun h ↦ False.elim (hne h)), cos_sq_add_cos_sq_eq]
  set u := z₀ + k * ε
  set v := y₀ + ε
  set D := Real.sqrt (4 - k ^ 2)
  set aR := -u
  set bR := (k * u - 2 * v) / D
  set cR := -k * u + v
  set dR := ((k ^ 2 - 2) * u - k * v) / D
  let w₁ : ℂ := ⟨aR, -bR⟩
  let w₂ : ℂ := ⟨cR, -dR⟩
  have hquad := right_quad_coeffs_algebra (u := u) (v := v) hk_abs
  have hQ : (4 / (4 - k ^ 2)) * (u ^ 2 - k * u * v + v ^ 2) = twoRegionAmpRSq k ε y₀ z₀ := by
    rw [twoRegionAmpRSq]; dsimp [u, v]; ring
  have hQpos : 0 < twoRegionAmpRSq k ε y₀ z₀ := twoRegionAmpRSq_pos hk_abs hne
  set R := twoRegionAmpR k ε y₀ z₀
  have hRpos : 0 < R := Real.sqrt_pos.2 hQpos
  have hw₁_norm : ‖w₁‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : aR * aR + (-bR) * (-bR) = aR ^ 2 + bR ^ 2 := by ring
    rw [hsq, hquad.1, hQ]; rfl
  have hw₂_norm : ‖w₂‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : cR * cR + (-dR) * (-dR) = cR ^ 2 + dR ^ 2 := by ring
    rw [hsq, hquad.2.1, hQ]; rfl
  have hw₁_arg : w₁.arg = twoRegionPhaseR1 k ε y₀ z₀ := by
    dsimp [w₁, twoRegionPhaseR1, aR, bR, u, v, D]; congr 2; ring
  have hw₂_arg : w₂.arg = twoRegionPhaseR2 k ε y₀ z₀ := by
    dsimp [w₂, twoRegionPhaseR2, cR, dR, u, v, D]; congr 2; ring
  have hcos_sub :
      Real.cos (twoRegionPhaseR1 k ε y₀ z₀ - twoRegionPhaseR2 k ε y₀ z₀) = k / 2 := by
    rw [← hw₁_arg, ← hw₂_arg, cos_arg_sub_of_norm_eq hRpos hw₁_norm hw₂_norm]
    have hdot : w₁.re * w₂.re + w₁.im * w₂.im = aR * cR + bR * dR := by dsimp [w₁, w₂]; ring
    rw [hdot, hquad.2.2, hQ, show R ^ 2 = twoRegionAmpRSq k ε y₀ z₀ from Real.sq_sqrt hQpos.le]
    field_simp [hQpos.ne']
  have hfreq : 2 * (Dynamics.focusFreq k * t) = D * t := by
    rw [Dynamics.focusFreq_def]; dsimp [D]; ring
  rw [hcos_sub, hfreq, add_assoc]

/-- Tight bounds on `twoRegionModR k ε y₀ z₀ t`: for `0 < k < 2`,
`1 - k / 2 ≤ C(t) ≤ 1 + k / 2 < 2`; when `0 < k < 15 / 8`, `1 / 16 < C(t) < 2`. -/
theorem twoRegionModR_bounds {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) (ε y₀ z₀ t : ℝ) :
    1 - k / 2 ≤ twoRegionModR k ε y₀ z₀ t ∧
      twoRegionModR k ε y₀ z₀ t ≤ 1 + k / 2 ∧
      twoRegionModR k ε y₀ z₀ t < 2 ∧
      (k < 15 / 8 → 1 / 16 < twoRegionModR k ε y₀ z₀ t) := by
  by_cases heq : y₀ = -ε ∧ z₀ = -k * ε
  · dsimp [twoRegionModR]; split_ifs
    refine ⟨by linarith, by linarith, by norm_num, fun _ ↦ by norm_num⟩
  · rw [twoRegionModR_eq_cos hk0 hk2 heq t]
    set c := Real.cos (Real.sqrt (4 - k ^ 2) * t +
      twoRegionPhaseR1 k ε y₀ z₀ + twoRegionPhaseR2 k ε y₀ z₀)
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hk2pos : 0 < k / 2 := half_pos hk0
    refine ⟨by nlinarith, by nlinarith, by nlinarith, fun hk15 ↦ by nlinarith⟩

private theorem hasDerivAt_twoRegionSolR_counterexample_x {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (t : ℝ) :
    HasDerivAt
      (fun s ↦ (twoRegionSolR k 1 s (WithLp.toLp 2 ![0, -1, 0])) 0)
      (1 + Real.exp (k / 2 * t) * (2 * k / Real.sqrt (4 - k ^ 2)) *
        Real.sin (Dynamics.focusFreq k * t)) t := by
  have hΔ : 0 < 4 - k ^ 2 := four_sub_sq_pos_of_abs (abs_lt_two_of_pos_lt_two hk0 hk2)
  set D := Real.sqrt (4 - k ^ 2)
  have hD : D ≠ 0 := (Real.sqrt_pos.2 hΔ).ne'
  have hDsq : D ^ 2 = 4 - k ^ 2 := Real.sq_sqrt hΔ.le
  set ξ := Dynamics.focusFreq k
  have hξ : ξ = D / 2 := Dynamics.focusFreq_def k
  have hfn : (fun s : ℝ ↦ (twoRegionSolR k 1 s (WithLp.toLp 2 ![0, -1, 0])) 0) =
      (fun s : ℝ ↦ s + k + Real.exp (k / 2 * s) *
        (-k * Real.cos (ξ * s) + (k ^ 2 / D) * Real.sin (ξ * s))) := by
    funext s
    change 0 + 1 * s + k * 1 + Real.exp (k / 2 * s) *
        ((0 - 0 - k * 1) * Real.cos (ξ * s) +
          ((k * (0 + k * 1 + 0) - 2 * (-1 + 1)) / D) * Real.sin (ξ * s)) = _
    ring
  rw [hfn]
  have h1 : HasDerivAt (fun s : ℝ ↦ s + k) 1 t := (hasDerivAt_id t).add_const k
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (k / 2 * s)) (Real.exp (k / 2 * t) * (k / 2)) t := by
    simpa using ((hasDerivAt_id t).const_mul (k / 2)).exp
  have h3a : HasDerivAt (fun s : ℝ ↦ -k * Real.cos (ξ * s))
      (-k * (-Real.sin (ξ * t) * ξ)) t := by
    simpa using (((hasDerivAt_id t).const_mul ξ).cos).const_mul (-k)
  have h3b : HasDerivAt (fun s : ℝ ↦ (k ^ 2 / D) * Real.sin (ξ * s))
      ((k ^ 2 / D) * (Real.cos (ξ * t) * ξ)) t := by
    simpa using (((hasDerivAt_id t).const_mul ξ).sin).const_mul (k ^ 2 / D)
  refine (h1.add (h2.mul (h3a.add h3b))).congr_deriv ?_
  rw [hξ]
  dsimp
  field_simp [hD]
  linear_combination Real.exp (k * t / 2) * k * Real.sin (t * D / 2) * hDsq

private theorem twoRegionSolR_x_pos_of_mem_Ioc {k s : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (hs0 : 0 < s) (hs_pi : s ≤ Real.pi / Dynamics.focusFreq k) :
    0 < (twoRegionSolR k 1 s (WithLp.toLp 2 ![0, -1, 0])) 0 := by
  let f : ℝ → ℝ := fun r ↦ (twoRegionSolR k 1 r (WithLp.toLp 2 ![0, -1, 0])) 0
  let f' : ℝ → ℝ := fun r ↦
    1 + Real.exp (k / 2 * r) * (2 * k / Real.sqrt (4 - k ^ 2)) *
      Real.sin (Dynamics.focusFreq k * r)
  have hf0 : f 0 = 0 := by
    change (twoRegionSolR k 1 0 (WithLp.toLp 2 ![0, -1, 0])) 0 = 0
    rw [twoRegionSolR_zero]; rfl
  have hderiv : ∀ r, HasDerivAt f (f' r) r :=
    hasDerivAt_twoRegionSolR_counterexample_x hk0 hk2
  have hcont : ContinuousOn f (Set.Icc 0 s) :=
    (continuous_iff_continuousAt.2 fun r ↦ (hderiv r).continuousAt).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' hs0 hcont (fun r _ ↦ hderiv r)
  have hΔ : 0 < 4 - k ^ 2 := four_sub_sq_pos_of_abs (abs_lt_two_of_pos_lt_two hk0 hk2)
  have hξ_pos : 0 < Dynamics.focusFreq k := by
    rw [Dynamics.focusFreq_def]; exact div_pos (Real.sqrt_pos.2 hΔ) two_pos
  have hc_nonneg : 0 ≤ Dynamics.focusFreq k * c := mul_nonneg hξ_pos.le hc.1.le
  have hc_pi : Dynamics.focusFreq k * c ≤ Real.pi := by
    calc Dynamics.focusFreq k * c
        ≤ Dynamics.focusFreq k * s := mul_le_mul_of_nonneg_left hc.2.le hξ_pos.le
      _ ≤ Dynamics.focusFreq k * (Real.pi / Dynamics.focusFreq k) :=
          mul_le_mul_of_nonneg_left hs_pi hξ_pos.le
      _ = Real.pi := mul_div_cancel₀ _ hξ_pos.ne'
  have hsin : 0 ≤ Real.sin (Dynamics.focusFreq k * c) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hc_nonneg hc_pi
  have hterm : 0 ≤ Real.exp (k / 2 * c) * (2 * k / Real.sqrt (4 - k ^ 2)) *
      Real.sin (Dynamics.focusFreq k * c) := by positivity
  have hfc : 1 ≤ f' c := by dsimp [f']; linarith
  have hslope1 : 1 ≤ (f s - f 0) / (s - 0) := by linarith
  rw [hf0, sub_zero, sub_zero, le_div_iff₀ hs0] at hslope1
  linarith

/-- Explicit erratum counterexample (`PDTV.tex`, lines 240–244 and 274): at `k = 31 / 16 ∈ (0, 2)`
(with `ε = 1`, `y_0 = -1`, `z_0 = 0`), there exists `t > 0` with the trajectory remaining in
`{x > 0}` on `(0, t]` where `C(t) = 1 / 32 < 1 / 16`. -/
theorem twoRegionModR_erratum_counterexample :
    ∃ t : ℝ, 0 < t ∧
      (∀ s ∈ Set.Ioc 0 t,
        0 < (twoRegionSolR (31 / 16) 1 s (WithLp.toLp 2 ![0, -1, 0])) 0) ∧
      twoRegionModR (31 / 16) 1 (-1) 0 t = 1 / 32 ∧
      twoRegionModR (31 / 16) 1 (-1) 0 t < 1 / 16 := by
  have hk0 : (0 : ℝ) < 31 / 16 := by norm_num
  have hk2 : (31 : ℝ) / 16 < 2 := by norm_num
  have hne : ¬((-1 : ℝ) = -1 ∧ (0 : ℝ) = -(31 / 16) * 1) := by norm_num
  set D := Real.sqrt (4 - ((31 : ℝ) / 16) ^ 2)
  have hD : 0 < D := Real.sqrt_pos.2 (by norm_num)
  let w₁ : ℂ := ⟨-((0 : ℝ) + (31 / 16) * 1),
    -((31 / 16) * (0 + (31 / 16) * 1) - 2 * (-1 + 1)) / D⟩
  let w₂ : ℂ := ⟨-(31 / 16) * (0 + (31 / 16) * 1) + (-1 + 1),
    -((((31 : ℝ) / 16) ^ 2 - 2) * (0 + (31 / 16) * 1) - (31 / 16) * (-1 + 1)) / D⟩
  have hw₁_re : w₁.re < 0 := by dsimp [w₁]; norm_num
  have hw₁_im : w₁.im < 0 := by
    dsimp [w₁]; exact div_neg_of_neg_of_pos (by norm_num) hD
  have hw₂_re : w₂.re < 0 := by dsimp [w₂]; norm_num
  have hw₂_im : w₂.im < 0 := by
    dsimp [w₂]; exact div_neg_of_neg_of_pos (by norm_num) hD
  have harg₁_lt : w₁.arg < -(Real.pi / 2) := by
    by_contra h
    rcases Complex.neg_pi_div_two_le_arg_iff.1 (not_lt.1 h) with hr | hi
    · linarith
    · linarith
  have harg₂_lt : w₂.arg < -(Real.pi / 2) := by
    by_contra h
    rcases Complex.neg_pi_div_two_le_arg_iff.1 (not_lt.1 h) with hr | hi
    · linarith
    · linarith
  set Φ := twoRegionPhaseR1 (31 / 16) 1 (-1) 0 + twoRegionPhaseR2 (31 / 16) 1 (-1) 0
  have hΦ_eq : Φ = w₁.arg + w₂.arg := rfl
  have hΦ_lo : -2 * Real.pi < Φ := by
    linarith [Complex.neg_pi_lt_arg w₁, Complex.neg_pi_lt_arg w₂]
  have hΦ_hi : Φ < -Real.pi := by linarith
  set t := (-Real.pi - Φ) / D
  have ht_pos : 0 < t := div_pos (by linarith) hD
  have ht_lt : t < Real.pi / Dynamics.focusFreq (31 / 16) := by
    have h1 : D * t < Real.pi := by
      rw [show D * t = -Real.pi - Φ by dsimp [t]; field_simp [hD.ne']]
      linarith
    have hξ : Dynamics.focusFreq (31 / 16) = D / 2 := Dynamics.focusFreq_def _
    have hξ_pos : 0 < Dynamics.focusFreq (31 / 16) := by rw [hξ]; exact half_pos hD
    rw [lt_div_iff₀ hξ_pos, hξ]
    linarith
  have harg : D * t + Φ = -Real.pi := by dsimp [t]; field_simp [hD.ne']; ring
  have hval : twoRegionModR (31 / 16) 1 (-1) 0 t = 1 / 32 := by
    rw [twoRegionModR_eq_cos hk0 hk2 hne t, add_assoc, harg, Real.cos_neg, Real.cos_pi]
    norm_num
  refine ⟨t, ht_pos, fun s hs ↦ ?_, hval, by rw [hval]; norm_num⟩
  exact twoRegionSolR_x_pos_of_mem_Ioc hk0 hk2 hs.1 (hs.2.trans ht_lt.le)

private theorem right_polar_dist_formula {s : ℝ} (hs : |s| < 2) (ε y₀ z₀ t : ℝ) :
    twoRegionDistR s ε t (WithLp.toLp 2 ![0, y₀, z₀]) =
      twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t) * Real.sqrt (twoRegionModR s ε y₀ z₀ t) := by
  set p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, y₀, z₀]
  have hpolar := twoRegionSolR_eq_polar hs ε y₀ z₀ t
  rw [twoRegionDistR, dist_horizontal_three
    (show (twoRegionSolR s ε t p) 2 = (twoRegionSlicePointR s (p 2) ε t) 2 from rfl)]
  have hd0 : (twoRegionSolR s ε t p) 0 - (twoRegionSlicePointR s (p 2) ε t) 0 =
      twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t) *
        Real.cos (twoRegionPhaseR1 s ε y₀ z₀ + Dynamics.focusFreq s * t) := by
    have h0 : (twoRegionSolR s ε t p) 0 =
        z₀ + ε * t + s * ε + twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t) *
          Real.cos (twoRegionPhaseR1 s ε y₀ z₀ + Dynamics.focusFreq s * t) :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) hpolar
    have hs0 : (twoRegionSlicePointR s (p 2) ε t) 0 = z₀ + ε * t + s * ε := rfl
    rw [h0, hs0]; ring
  have hd1 : (twoRegionSolR s ε t p) 1 - (twoRegionSlicePointR s (p 2) ε t) 1 =
      twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t) *
        Real.cos (twoRegionPhaseR2 s ε y₀ z₀ + Dynamics.focusFreq s * t) := by
    have h1 : (twoRegionSolR s ε t p) 1 =
        s * (z₀ + ε * t + s * ε) - ε + twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t) *
          Real.cos (twoRegionPhaseR2 s ε y₀ z₀ + Dynamics.focusFreq s * t) :=
      congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) hpolar
    have hs1 : (twoRegionSlicePointR s (p 2) ε t) 1 = s * (z₀ + ε * t + s * ε) - ε := rfl
    rw [h1, hs1]; ring
  rw [hd0, hd1]
  by_cases heq : y₀ = -ε ∧ z₀ = -s * ε
  · have hamp : twoRegionAmpR s ε y₀ z₀ = 0 := by
      rw [twoRegionAmpR, twoRegionAmpRSq, heq.1, heq.2]
      have hz : -ε + ε = 0 := by ring
      simp [hz]
    simp [hamp]
  · have hmod :
        Real.cos (twoRegionPhaseR1 s ε y₀ z₀ + Dynamics.focusFreq s * t) ^ 2 +
          Real.cos (twoRegionPhaseR2 s ε y₀ z₀ + Dynamics.focusFreq s * t) ^ 2 =
        twoRegionModR s ε y₀ z₀ t := by
      rw [twoRegionModR, ite_eq_right (fun h ↦ False.elim (heq h))]
    have hsq :
        (twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t) *
            Real.cos (twoRegionPhaseR1 s ε y₀ z₀ + Dynamics.focusFreq s * t)) ^ 2 +
          (twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t) *
            Real.cos (twoRegionPhaseR2 s ε y₀ z₀ + Dynamics.focusFreq s * t)) ^ 2 =
        (twoRegionAmpR s ε y₀ z₀ * Real.exp (s / 2 * t)) ^ 2 * twoRegionModR s ε y₀ z₀ t := by
      rw [← hmod]; ring
    rw [hsq, Real.sqrt_mul (sq_nonneg _), twoRegionAmpR,
      Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]

/-- Lemma 2 (`\label{lema:dist}`, `\eqref{eq:dist_2d}`): for `0 < k < 2` and `p = (0, y_0, z_0)`,
`d_R(t, p) = \vartheta_R * \exp((k / 2) * t) * \sqrt{C(t)}`, and when `p ≠ \mathbf{p}^r`,
`d_R(t, p) = d_R(0, p) * \exp((k / 2) * t) * (\sqrt{C(t)} / \sqrt{C(0)})`. -/
theorem twoRegionDistR_eq {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) (ε y₀ z₀ t : ℝ) :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, y₀, z₀]
    twoRegionDistR k ε t p =
      twoRegionAmpR k ε y₀ z₀ * Real.exp (k / 2 * t) * Real.sqrt (twoRegionModR k ε y₀ z₀ t) ∧
    (p ≠ twoRegionPointR k ε →
      twoRegionDistR k ε t p =
        twoRegionDistR k ε 0 p * Real.exp (k / 2 * t) *
          (Real.sqrt (twoRegionModR k ε y₀ z₀ t) / Real.sqrt (twoRegionModR k ε y₀ z₀ 0))) := by
  intro p
  have hk_abs : |k| < 2 := abs_lt_two_of_pos_lt_two hk0 hk2
  refine ⟨right_polar_dist_formula hk_abs ε y₀ z₀ t, fun _ ↦ ?_⟩
  have hC0_pos : 0 < twoRegionModR k ε y₀ z₀ 0 := by
    linarith [(twoRegionModR_bounds hk0 hk2 ε y₀ z₀ 0).1]
  have hsqrt0 : Real.sqrt (twoRegionModR k ε y₀ z₀ 0) ≠ 0 := (Real.sqrt_pos.2 hC0_pos).ne'
  rw [right_polar_dist_formula hk_abs ε y₀ z₀ t, right_polar_dist_formula hk_abs ε y₀ z₀ 0]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hsqrt0]

/-- Squared oscillation amplitude `\vartheta_L^2` for `(0, y_0, z_0)`
in the left region. -/
@[expose] noncomputable def twoRegionAmpLSq (m ε y₀ z₀ : ℝ) : ℝ :=
  (4 / (4 - m ^ 2)) * ((y₀ + ε) ^ 2 + (z₀ - m * ε) * (z₀ + m * y₀))

/-- Oscillation amplitude `\vartheta_L = \sqrt{\vartheta_L^2}` for `(0, y_0, z_0)`. -/
@[expose] noncomputable def twoRegionAmpL (m ε y₀ z₀ : ℝ) : ℝ :=
  Real.sqrt (twoRegionAmpLSq m ε y₀ z₀)

/-- First left-region quadrature phase angle. -/
noncomputable def twoRegionPhaseL1 (m ε y₀ z₀ : ℝ) : ℝ :=
  Complex.arg (⟨-(z₀ - m * ε),
    -(-m * (z₀ - m * ε) - 2 * (y₀ + ε)) / Real.sqrt (4 - m ^ 2)⟩ : ℂ)

/-- Second left-region quadrature phase angle. -/
noncomputable def twoRegionPhaseL2 (m ε y₀ z₀ : ℝ) : ℝ :=
  Complex.arg (⟨m * (z₀ - m * ε) + (y₀ + ε),
    -((m ^ 2 - 2) * (z₀ - m * ε) + m * (y₀ + ε)) / Real.sqrt (4 - m ^ 2)⟩ : ℂ)

/-- Left-region trigonometric modulation factor `D(t)`, normalized to `1`
at `\mathbf{p}^a = (0, -\varepsilon, m\varepsilon)`. -/
noncomputable def twoRegionModL (m ε y₀ z₀ t : ℝ) : ℝ :=
  if y₀ = -ε ∧ z₀ = m * ε then 1
  else
    Real.cos (twoRegionPhaseL1 m ε y₀ z₀ + Dynamics.focusFreq m * t) ^ 2 +
      Real.cos (twoRegionPhaseL2 m ε y₀ z₀ + Dynamics.focusFreq m * t) ^ 2

/-- Characterizes `WithLp.toLp 2 ![0, y₀, z₀] = twoRegionPointA m ε`. -/
theorem eq_twoRegionPointA_iff (m ε y₀ z₀ : ℝ) :
    (WithLp.toLp 2 ![0, y₀, z₀] : EuclideanSpace ℝ (Fin 3)) = twoRegionPointA m ε ↔
      y₀ = -ε ∧ z₀ = m * ε := by
  refine ⟨fun h ↦ ?_, fun ⟨hy, hz⟩ ↦ euclideanThree_ext rfl hy hz⟩
  have h1 : y₀ = -ε := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 1) h
  have h2 : z₀ = m * ε := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 2) h
  exact ⟨h1, h2⟩

private theorem twoRegionAmpLSq_eq_neg (m ε y₀ z₀ : ℝ) :
    twoRegionAmpLSq m ε y₀ z₀ = twoRegionAmpRSq (-m) ε y₀ z₀ := by
  rw [twoRegionAmpLSq, twoRegionAmpRSq]; ring

private theorem twoRegionModL_eq_neg (m ε y₀ z₀ t : ℝ) :
    twoRegionModL m ε y₀ z₀ t = twoRegionModR (-m) ε y₀ z₀ t := by
  have h4 : 4 - (-m) ^ 2 = 4 - m ^ 2 := by ring
  have hp1 : twoRegionPhaseL1 m ε y₀ z₀ = twoRegionPhaseR1 (-m) ε y₀ z₀ := by
    dsimp [twoRegionPhaseL1, twoRegionPhaseR1]; rw [h4]; congr 2 <;> ring
  have hp2 : twoRegionPhaseL2 m ε y₀ z₀ = twoRegionPhaseR2 (-m) ε y₀ z₀ := by
    dsimp [twoRegionPhaseL2, twoRegionPhaseR2]; rw [h4]; congr 2 <;> ring
  simp only [twoRegionModL, twoRegionModR, neg_neg, hp1, hp2, Dynamics.focusFreq_neg]

/-- Cosine identity: for `0 < m < 2` and `(0, y_0, z_0) ≠ \mathbf{p}^a`,
`D(t) = 1 - (m / 2) * cos(\sqrt{4 - m^2} * t + \theta_{L,1} + \theta_{L,2})`. -/
theorem twoRegionModL_eq_cos {m : ℝ} (hm0 : 0 < m) (hm2 : m < 2) {ε y₀ z₀ : ℝ}
    (hne : ¬(y₀ = -ε ∧ z₀ = m * ε)) (t : ℝ) :
    twoRegionModL m ε y₀ z₀ t =
      1 - (m / 2) *
        Real.cos (Real.sqrt (4 - m ^ 2) * t +
          twoRegionPhaseL1 m ε y₀ z₀ + twoRegionPhaseL2 m ε y₀ z₀) := by
  have hm_abs : |-m| < 2 := by rw [abs_neg]; exact abs_lt_two_of_pos_lt_two hm0 hm2
  rw [twoRegionModL, ite_eq_right (fun h ↦ False.elim (hne h)), cos_sq_add_cos_sq_eq]
  set u := z₀ - m * ε
  set v := y₀ + ε
  set D := Real.sqrt (4 - m ^ 2)
  set aL := -u
  set bL := (-m * u - 2 * v) / D
  set cL := m * u + v
  set dL := ((m ^ 2 - 2) * u + m * v) / D
  let w₁ : ℂ := ⟨aL, -bL⟩
  let w₂ : ℂ := ⟨cL, -dL⟩
  have hquad := right_quad_coeffs_algebra (s := -m) (u := u) (v := v) hm_abs
  have h4 : 4 - (-m) ^ 2 = 4 - m ^ 2 := by ring
  have hQ : (4 / (4 - (-m) ^ 2)) * (u ^ 2 - (-m) * u * v + v ^ 2) = twoRegionAmpLSq m ε y₀ z₀ := by
    rw [twoRegionAmpLSq]; dsimp [u, v]; ring
  have hQpos : 0 < twoRegionAmpLSq m ε y₀ z₀ := by
    rw [twoRegionAmpLSq_eq_neg]
    exact twoRegionAmpRSq_pos hm_abs (by simpa [neg_mul] using hne)
  set R := twoRegionAmpL m ε y₀ z₀
  have hRpos : 0 < R := Real.sqrt_pos.2 hQpos
  have hw₁_norm : ‖w₁‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : aL * aL + (-bL) * (-bL) = aL ^ 2 + bL ^ 2 := by ring
    have hb_eq : bL = (-m * u - 2 * v) / Real.sqrt (4 - (-m) ^ 2) := by dsimp [bL, D]; rw [h4]
    rw [hsq, hb_eq, hquad.1, hQ]; rfl
  have hw₂_norm : ‖w₂‖ = R := by
    rw [Complex.norm_def, Complex.normSq_apply]
    have hsq : cL * cL + (-dL) * (-dL) = cL ^ 2 + dL ^ 2 := by ring
    have hd_eq : dL = (((-m) ^ 2 - 2) * u - (-m) * v) / Real.sqrt (4 - (-m) ^ 2) := by
      dsimp [dL, D]; rw [h4]; congr 1; ring
    have hc_eq : cL = -(-m) * u + v := by dsimp [cL]; ring
    rw [hsq, hc_eq, hd_eq, hquad.2.1, hQ]; rfl
  have hw₁_arg : w₁.arg = twoRegionPhaseL1 m ε y₀ z₀ := by
    dsimp [w₁, twoRegionPhaseL1, aL, bL, u, v, D]; congr 2; ring
  have hw₂_arg : w₂.arg = twoRegionPhaseL2 m ε y₀ z₀ := by
    dsimp [w₂, twoRegionPhaseL2, cL, dL, u, v, D]; congr 2; ring
  have hcos_sub :
      Real.cos (twoRegionPhaseL1 m ε y₀ z₀ - twoRegionPhaseL2 m ε y₀ z₀) = -(m / 2) := by
    rw [← hw₁_arg, ← hw₂_arg, cos_arg_sub_of_norm_eq hRpos hw₁_norm hw₂_norm]
    have hdot : w₁.re * w₂.re + w₁.im * w₂.im = aL * cL + bL * dL := by dsimp [w₁, w₂]; ring
    have hb_eq : bL = (-m * u - 2 * v) / Real.sqrt (4 - (-m) ^ 2) := by dsimp [bL, D]; rw [h4]
    have hc_eq : cL = -(-m) * u + v := by dsimp [cL]; ring
    have hd_eq : dL = (((-m) ^ 2 - 2) * u - (-m) * v) / Real.sqrt (4 - (-m) ^ 2) := by
      dsimp [dL, D]; rw [h4]; congr 1; ring
    rw [hdot, hb_eq, hc_eq, hd_eq, hquad.2.2, hQ,
      show R ^ 2 = twoRegionAmpLSq m ε y₀ z₀ from Real.sq_sqrt hQpos.le]
    field_simp [hQpos.ne']
  have hfreq : 2 * (Dynamics.focusFreq m * t) = D * t := by
    rw [Dynamics.focusFreq_def]; dsimp [D]; ring
  rw [hcos_sub, hfreq, add_assoc]
  ring

/-- Tight bounds on `twoRegionModL m ε y₀ z₀ t`: for `0 < m < 2`,
`1 - m / 2 ≤ D(t) ≤ 1 + m / 2 < 2`; when `0 < m < 15 / 8`, `1 / 16 < D(t) < 2`. -/
theorem twoRegionModL_bounds {m : ℝ} (hm0 : 0 < m) (hm2 : m < 2) (ε y₀ z₀ t : ℝ) :
    1 - m / 2 ≤ twoRegionModL m ε y₀ z₀ t ∧
      twoRegionModL m ε y₀ z₀ t ≤ 1 + m / 2 ∧
      twoRegionModL m ε y₀ z₀ t < 2 ∧
      (m < 15 / 8 → 1 / 16 < twoRegionModL m ε y₀ z₀ t) := by
  by_cases heq : y₀ = -ε ∧ z₀ = m * ε
  · dsimp [twoRegionModL]; split_ifs
    refine ⟨by linarith, by linarith, by norm_num, fun _ ↦ by norm_num⟩
  · rw [twoRegionModL_eq_cos hm0 hm2 heq t]
    set c := Real.cos (Real.sqrt (4 - m ^ 2) * t +
      twoRegionPhaseL1 m ε y₀ z₀ + twoRegionPhaseL2 m ε y₀ z₀)
    have hc1 : -1 ≤ c := Real.neg_one_le_cos _
    have hc2 : c ≤ 1 := Real.cos_le_one _
    have hm2pos : 0 < m / 2 := half_pos hm0
    refine ⟨by nlinarith, by nlinarith, by nlinarith, fun hm15 ↦ by nlinarith⟩

private theorem twoRegionSolL_neg_coords_of_counterexample {k s : ℝ} :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
    (twoRegionSolL k 1 (-s) p) 0 = -(twoRegionSolR k 1 s p) 0 ∧
      (twoRegionSolL k 1 (-s) p) 1 = (twoRegionSolR k 1 s p) 1 := by
  intro p
  have hp0 : p 0 = 0 := rfl
  have hp1 : p 1 = -1 := rfl
  have hp2 : p 2 = 0 := rfl
  refine ⟨?_, ?_⟩
  · change p 2 + 1 * (-s) - k * 1 + Real.exp (-k / 2 * (-s)) *
        ((p 0 - p 2 + k * 1) * Real.cos (Dynamics.focusFreq k * (-s)) +
          ((-k * (p 2 - k * 1 + p 0) - 2 * (p 1 + 1)) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * (-s))) =
      -(p 2 + 1 * s + k * 1 + Real.exp (k / 2 * s) *
        ((p 0 - p 2 - k * 1) * Real.cos (Dynamics.focusFreq k * s) +
          ((k * (p 2 + k * 1 + p 0) - 2 * (p 1 + 1)) / Real.sqrt (4 - k ^ 2)) *
            Real.sin (Dynamics.focusFreq k * s)))
    have hexp : (-k : ℝ) / 2 * (-s) = k / 2 * s := by ring
    simp only [hp0, hp1, hp2, hexp, mul_neg, Real.cos_neg, Real.sin_neg]
    ring
  · change -k * (p 2 + 1 * (-s) - k * 1) - 1 + Real.exp (-k / 2 * (-s)) *
        ((k * (p 2 - k * 1) + (p 1 + 1)) * Real.cos (Dynamics.focusFreq k * (-s)) +
          ((k ^ 2 * (p 2 - k * 1) + k * (p 1 + 1) + 2 * (p 0 - p 2 + k * 1)) /
            Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * (-s))) =
      k * (p 2 + 1 * s + k * 1) - 1 + Real.exp (k / 2 * s) *
        ((-k * (p 2 + k * 1) + (p 1 + 1)) * Real.cos (Dynamics.focusFreq k * s) +
          ((k ^ 2 * (p 2 + k * 1) - k * (p 1 + 1) + 2 * (p 0 - p 2 - k * 1)) /
            Real.sqrt (4 - k ^ 2)) * Real.sin (Dynamics.focusFreq k * s))
    have hexp : (-k : ℝ) / 2 * (-s) = k / 2 * s := by ring
    simp only [hp0, hp1, hp2, hexp, mul_neg, Real.cos_neg, Real.sin_neg]
    ring

private theorem twoRegionModL_neg_eq_twoRegionModR {k s : ℝ} (hk0 : 0 < k) (hk2 : k < 2) :
    twoRegionModL k 1 (-1) 0 (-s) = twoRegionModR k 1 (-1) 0 s := by
  let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, -1, 0]
  have hc := twoRegionSolL_neg_coords_of_counterexample (k := k) (s := s)
  have hdist : twoRegionDistL k 1 (-s) p = twoRegionDistR k 1 s p := by
    rw [twoRegionDistL, twoRegionDistR,
      dist_horizontal_three (show (twoRegionSolL k 1 (-s) p) 2 =
        (twoRegionSlicePointL k (p 2) 1 (-s)) 2 from rfl),
      dist_horizontal_three (show (twoRegionSolR k 1 s p) 2 =
        (twoRegionSlicePointR k (p 2) 1 s) 2 from rfl)]
    have hp2 : p 2 = 0 := rfl
    have hs0 : (twoRegionSlicePointL k (p 2) 1 (-s)) 0 =
        -(twoRegionSlicePointR k (p 2) 1 s) 0 := by
      simp [twoRegionSlicePointL, twoRegionSlicePointR, hp2]; ring
    have hs1 : (twoRegionSlicePointL k (p 2) 1 (-s)) 1 =
        (twoRegionSlicePointR k (p 2) 1 s) 1 := by
      simp [twoRegionSlicePointL, twoRegionSlicePointR, hp2]; ring
    rw [hc.1, hc.2, hs0, hs1]
    congr 1; ring
  have hk_abs : |k| < 2 := abs_lt_two_of_pos_lt_two hk0 hk2
  have hneg_abs : |-k| < 2 := by simpa using hk_abs
  have hamp_pos : 0 < twoRegionAmpR k 1 (-1) 0 := by
    rw [twoRegionAmpR]
    exact Real.sqrt_pos.2 (twoRegionAmpRSq_pos hk_abs (by intro ⟨_, hz⟩; linarith))
  have hL_eq : twoRegionDistL k 1 (-s) p =
      twoRegionAmpR k 1 (-1) 0 * Real.exp (k / 2 * s) *
        Real.sqrt (twoRegionModL k 1 (-1) 0 (-s)) := by
    rw [twoRegionDistL_eq_twoRegionDistR_neg, right_polar_dist_formula hneg_abs 1 (-1) 0 (-s),
      ← twoRegionModL_eq_neg]
    have hamp_neg : twoRegionAmpR (-k) 1 (-1) 0 = twoRegionAmpR k 1 (-1) 0 := by
      rw [twoRegionAmpR, twoRegionAmpR, twoRegionAmpRSq, twoRegionAmpRSq]
      congr 1; ring
    rw [hamp_neg, show (-k : ℝ) / 2 * -s = k / 2 * s by ring]
  have hR_eq := (twoRegionDistR_eq hk0 hk2 1 (-1) 0 s).1
  change twoRegionDistR k 1 s p = _ at hR_eq
  rw [hL_eq, hR_eq] at hdist
  have hfactor : twoRegionAmpR k 1 (-1) 0 * Real.exp (k / 2 * s) ≠ 0 := by positivity
  have hsqrt : Real.sqrt (twoRegionModL k 1 (-1) 0 (-s)) =
      Real.sqrt (twoRegionModR k 1 (-1) 0 s) := mul_left_cancel₀ hfactor hdist
  have hL_nonneg : 0 ≤ twoRegionModL k 1 (-1) 0 (-s) := by
    have hb := (twoRegionModL_bounds hk0 hk2 1 (-1) 0 (-s)).1
    linarith
  have hR_nonneg : 0 ≤ twoRegionModR k 1 (-1) 0 s := by
    have hb := (twoRegionModR_bounds hk0 hk2 1 (-1) 0 s).1
    linarith
  exact (Real.sqrt_inj hL_nonneg hR_nonneg).1 hsqrt

/-- Explicit erratum counterexample (`PDTV.tex`, lines 246–250): at `m = 31 / 16 ∈ (0, 2)`
(with `ε = 1`, `y_0 = -1`, `z_0 = 0`), there exists `t < 0` with the trajectory remaining in
`{x < 0}` on `[t, 0)` where `D(t) = 1 / 32 < 1 / 16`. -/
theorem twoRegionModL_erratum_counterexample :
    ∃ t : ℝ, t < 0 ∧
      (∀ s ∈ Set.Ico t 0,
        (twoRegionSolL (31 / 16) 1 s (WithLp.toLp 2 ![0, -1, 0])) 0 < 0) ∧
      twoRegionModL (31 / 16) 1 (-1) 0 t = 1 / 32 ∧
      twoRegionModL (31 / 16) 1 (-1) 0 t < 1 / 16 := by
  obtain ⟨tR, htR_pos, hR_mem, hR_val, hR_lt⟩ := twoRegionModR_erratum_counterexample
  have hm0 : (0 : ℝ) < 31 / 16 := by norm_num
  have hm2 : (31 : ℝ) / 16 < 2 := by norm_num
  refine ⟨-tR, neg_lt_zero.2 htR_pos, fun s hs ↦ ?_, ?_, ?_⟩
  · have hmem : -s ∈ Set.Ioc 0 tR := ⟨neg_pos.2 hs.2, neg_le.1 hs.1⟩
    have hpos := hR_mem (-s) hmem
    have hc := (twoRegionSolL_neg_coords_of_counterexample (k := 31 / 16) (s := -s)).1
    rw [neg_neg] at hc
    linarith
  · rw [twoRegionModL_neg_eq_twoRegionModR hm0 hm2, hR_val]
  · rw [twoRegionModL_neg_eq_twoRegionModR hm0 hm2]
    exact hR_lt

/-- Lemma 2 (`\label{lema:dist}`, `\eqref{eq:dist_2dD}`): for `0 < m < 2` and `p = (0, y_0, z_0)`,
`d_L(t, p) = \vartheta_L * \exp((-m / 2) * t) * \sqrt{D(t)}`, and when `p ≠ \mathbf{p}^a`,
`d_L(t, p) = d_L(0, p) * \exp((-m / 2) * t) * (\sqrt{D(t)} / \sqrt{D(0)})`. -/
theorem twoRegionDistL_eq {m : ℝ} (hm0 : 0 < m) (hm2 : m < 2) (ε y₀ z₀ t : ℝ) :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, y₀, z₀]
    twoRegionDistL m ε t p =
      twoRegionAmpL m ε y₀ z₀ * Real.exp (-m / 2 * t) * Real.sqrt (twoRegionModL m ε y₀ z₀ t) ∧
    (p ≠ twoRegionPointA m ε →
      twoRegionDistL m ε t p =
        twoRegionDistL m ε 0 p * Real.exp (-m / 2 * t) *
          (Real.sqrt (twoRegionModL m ε y₀ z₀ t) / Real.sqrt (twoRegionModL m ε y₀ z₀ 0))) := by
  intro p
  have hm_abs : |-m| < 2 := by rw [abs_neg]; exact abs_lt_two_of_pos_lt_two hm0 hm2
  have hformula : ∀ s : ℝ, twoRegionDistL m ε s p =
      twoRegionAmpL m ε y₀ z₀ * Real.exp (-m / 2 * s) * Real.sqrt (twoRegionModL m ε y₀ z₀ s) := by
    intro s
    rw [twoRegionDistL_eq_twoRegionDistR_neg, right_polar_dist_formula hm_abs ε y₀ z₀ s,
      twoRegionAmpL, twoRegionAmpR, twoRegionAmpLSq_eq_neg, twoRegionModL_eq_neg]
  refine ⟨hformula t, fun _ ↦ ?_⟩
  have hD0_pos : 0 < twoRegionModL m ε y₀ z₀ 0 := by
    linarith [(twoRegionModL_bounds hm0 hm2 ε y₀ z₀ 0).1]
  have hsqrt0 : Real.sqrt (twoRegionModL m ε y₀ z₀ 0) ≠ 0 := (Real.sqrt_pos.2 hD0_pos).ne'
  rw [hformula t, hformula 0]
  simp only [mul_zero, Real.exp_zero, mul_one]
  field_simp [hsqrt0]

/-! ### 3. Theorem 1 (`\label{thm:du}`, `\eqref{eq:zd2d}`): Maximal delay (`\varepsilon \to 0^+`) -/

/-- Exact squared amplitude `\vartheta_R(\mathbf{p}^a)^2` at
`\mathbf{p}^a = (0, -\varepsilon, m\varepsilon)`. -/
theorem twoRegionAmpRSq_pointA (m k ε : ℝ) :
    twoRegionAmpRSq k ε (-ε) (m * ε) = 4 * (m + k) ^ 2 * ε ^ 2 / (4 - k ^ 2) := by
  rw [twoRegionAmpRSq]
  ring

/-- Exact amplitude `\vartheta_R(\mathbf{p}^a) = \frac{2(m + k)\varepsilon}{\sqrt{4 - k^2}}`
for `0 < k < 2`, `0 ≤ m + k`, and `0 ≤ ε`. -/
theorem twoRegionAmpR_pointA {m k ε : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (hmk : 0 ≤ m + k) (hε : 0 ≤ ε) :
    twoRegionAmpR k ε (-ε) (m * ε) = 2 * (m + k) * ε / Real.sqrt (4 - k ^ 2) := by
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  rw [twoRegionAmpR, twoRegionAmpRSq_pointA, Real.sqrt_div (by positivity)]
  have hnum : Real.sqrt (4 * (m + k) ^ 2 * ε ^ 2) = 2 * (m + k) * ε := by
    have hsq : 4 * (m + k) ^ 2 * ε ^ 2 = (2 * (m + k) * ε) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  rw [hnum]

/-- Theorem 1 (`\label{thm:du}`, `\eqref{eq:zd2d}`): for `0 < m`, `0 < k < 2`, and `ε > 0`, any
exit time `t_d` satisfying `d_R(t_d, \mathbf{p}^a) = 1` yields `z_d = m * ε + ε * t_d` satisfying
the sharp lower and upper bounds; when `0 < k < 15 / 8`, the strict upper bound of `\eqref{eq:zd2d}`
holds verbatim. -/
theorem twoRegionMaxDelay_bounds {m k ε t_d : ℝ} (hm0 : 0 < m) (hk0 : 0 < k) (hk2 : k < 2)
    (hε : 0 < ε) (hd : twoRegionDistR k ε t_d (twoRegionPointA m ε) = 1) :
    let z_d := m * ε + ε * t_d;
    -(2 * ε / k) * Real.log (2 * Real.sqrt 2 * (m + k) / Real.sqrt (4 - k ^ 2) * ε) + m * ε <
        z_d ∧
      z_d ≤
        -(2 * ε / k) * Real.log (Real.sqrt 2 * (m + k) / Real.sqrt (2 + k) * ε) + m * ε ∧
      (k < 15 / 8 →
        z_d < -(2 * ε / k) * Real.log ((m + k) / (2 * Real.sqrt (4 - k ^ 2)) * ε) + m * ε) := by
  intro z_d
  have hmk : 0 < m + k := by linarith
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
  have h2k : 0 < 2 + k := by linarith
  have h2k_sub : 0 < 2 - k := by linarith
  have hD_fac : Real.sqrt (4 - k ^ 2) = Real.sqrt (2 - k) * Real.sqrt (2 + k) := by
    rw [← Real.sqrt_mul h2k_sub.le]; congr 1; ring
  have hamp := twoRegionAmpR_pointA hk0 hk2 hmk.le hε.le
  have hamp_pos : 0 < twoRegionAmpR k ε (-ε) (m * ε) := by rw [hamp]; positivity
  have hdist : twoRegionAmpR k ε (-ε) (m * ε) * Real.exp (k / 2 * t_d) *
      Real.sqrt (twoRegionModR k ε (-ε) (m * ε) t_d) = 1 := by
    have h1 := (twoRegionDistR_eq hk0 hk2 ε (-ε) (m * ε) t_d).1
    have hpt : (WithLp.toLp 2 ![0, -ε, m * ε] : EuclideanSpace ℝ (Fin 3)) =
        twoRegionPointA m ε := rfl
    rw [hpt, hd] at h1
    exact h1.symm
  have hmod := twoRegionModR_bounds hk0 hk2 ε (-ε) (m * ε) t_d
  have hmod_pos : 0 < twoRegionModR k ε (-ε) (m * ε) t_d := by linarith [hmod.1]
  have hb :=
    twoRegionDistR_log_bounds hk0 hk2 hε zero_lt_one hamp_pos hmod_pos hmod.1 hmod.2.2.1 hdist
  have harg1 : Real.sqrt 2 * twoRegionAmpR k ε (-ε) (m * ε) / 1 =
      2 * Real.sqrt 2 * (m + k) / Real.sqrt (4 - k ^ 2) * ε := by
    rw [hamp]; ring
  have harg2 : Real.sqrt (1 - k / 2) * twoRegionAmpR k ε (-ε) (m * ε) / 1 =
      Real.sqrt 2 * (m + k) / Real.sqrt (2 + k) * ε := by
    rw [hamp, hD_fac, show 1 - k / 2 = (2 - k) / 2 by ring, Real.sqrt_div h2k_sub.le]
    field_simp [h2k_sub.ne', h2k.ne', Real.sqrt_ne_zero'.2 (by norm_num : (0 : ℝ) < 2)]
    rw [show Real.sqrt 2 ^ 2 = 2 from Real.sq_sqrt (by norm_num)]
  have harg3 : twoRegionAmpR k ε (-ε) (m * ε) / (4 * 1) =
      (m + k) / (2 * Real.sqrt (4 - k ^ 2)) * ε := by
    rw [hamp]; ring
  rw [harg1] at hb
  rw [harg2] at hb
  rw [harg3] at hb
  refine ⟨by dsimp [z_d]; linarith [hb.1], by dsimp [z_d]; linarith [hb.2.1], fun hk15 ↦ ?_⟩
  dsimp [z_d]
  linarith [hb.2.2 (hmod.2.2.2 hk15)]

/-- Minimal positive exit time `t_d(\varepsilon) > 0` where `d_R(t_d, \mathbf{p}^a) = 1`. -/
noncomputable def twoRegionMaxDelayTime (m k ε : ℝ) : ℝ :=
  sInf { t : ℝ | 0 < t ∧ twoRegionDistR k ε t (twoRegionPointA m ε) = 1 }

/-- Maximal delay `z_d(\varepsilon) = m\varepsilon + \varepsilon t_d(\varepsilon)`. -/
noncomputable def twoRegionMaxDelay (m k ε : ℝ) : ℝ :=
  m * ε + ε * twoRegionMaxDelayTime m k ε

private theorem continuous_twoRegionDistR {k : ℝ} (hk0 : 0 < k) (hk2 : k < 2) (ε : ℝ)
    (p : EuclideanSpace ℝ (Fin 3)) :
    Continuous (fun t : ℝ ↦ twoRegionDistR k ε t p) := by
  have hsol : Continuous (fun t : ℝ ↦ twoRegionSolR k ε t p) :=
    continuous_iff_continuousAt.2 fun t ↦ (hasDerivAt_twoRegionSolR hk0 hk2 ε p t).continuousAt
  have hpt : Continuous (fun t : ℝ ↦ twoRegionSlicePointR k (p 2) ε t) :=
    (PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i ↦ by fin_cases i <;> dsimp [twoRegionSlicePointR] <;> fun_prop)
  exact hsol.dist hpt

/-- Existence and minimality of a positive exit time `t > 0` satisfying `twoRegionDistR k ε t p = δ`
whenever `0 < \vartheta_R` and `\sqrt{2}\,\vartheta_R < \delta`. -/
theorem exists_twoRegionDistR_eq_of_lt_initial {k ε δ y₀ z₀ : ℝ} (hk0 : 0 < k) (hk2 : k < 2)
    (hδ : 0 < δ) (hϑ : 0 < twoRegionAmpR k ε y₀ z₀)
    (hinit : Real.sqrt 2 * twoRegionAmpR k ε y₀ z₀ < δ) :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, y₀, z₀]
    0 < sInf { t : ℝ | 0 < t ∧ twoRegionDistR k ε t p = δ } ∧
      twoRegionDistR k ε (sInf { t : ℝ | 0 < t ∧ twoRegionDistR k ε t p = δ }) p = δ ∧
      ∀ t : ℝ, 0 < t → twoRegionDistR k ε t p = δ →
        sInf { t : ℝ | 0 < t ∧ twoRegionDistR k ε t p = δ } ≤ t := by
  intro p
  set ϑ := twoRegionAmpR k ε y₀ z₀
  set f : ℝ → ℝ := fun t ↦ twoRegionDistR k ε t p
  have hf_cont : Continuous f := continuous_twoRegionDistR hk0 hk2 ε p
  have hf_eq : ∀ t : ℝ, f t = ϑ * Real.exp (k / 2 * t) * Real.sqrt (twoRegionModR k ε y₀ z₀ t) :=
    fun t ↦ (twoRegionDistR_eq hk0 hk2 ε y₀ z₀ t).1
  have hf0_lt : f 0 < δ := by
    rw [hf_eq 0]
    simp only [mul_zero, Real.exp_zero, mul_one]
    have hC0 : Real.sqrt (twoRegionModR k ε y₀ z₀ 0) ≤ Real.sqrt 2 :=
      Real.sqrt_le_sqrt (twoRegionModR_bounds hk0 hk2 ε y₀ z₀ 0).2.2.1.le
    calc ϑ * Real.sqrt (twoRegionModR k ε y₀ z₀ 0)
        ≤ ϑ * Real.sqrt 2 := mul_le_mul_of_nonneg_left hC0 hϑ.le
      _ = Real.sqrt 2 * ϑ := mul_comm _ _
      _ < δ := hinit
  have h1k : 0 < 1 - k / 2 := by linarith
  set c₀ := ϑ * Real.sqrt (1 - k / 2)
  have hc₀ : 0 < c₀ := mul_pos hϑ (Real.sqrt_pos.2 h1k)
  set T := max 1 (2 / k * Real.log ((δ + 1) / c₀))
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hfT_gt : δ < f T := by
    rw [hf_eq T]
    have hCT : Real.sqrt (1 - k / 2) ≤ Real.sqrt (twoRegionModR k ε y₀ z₀ T) :=
      Real.sqrt_le_sqrt (twoRegionModR_bounds hk0 hk2 ε y₀ z₀ T).1
    have hlog_le : 2 / k * Real.log ((δ + 1) / c₀) ≤ T := le_max_right _ _
    have hexp_ge : (δ + 1) / c₀ ≤ Real.exp (k / 2 * T) := by
      have hkT : Real.log ((δ + 1) / c₀) ≤ k / 2 * T := by
        have hmul := mul_le_mul_of_nonneg_left hlog_le (half_pos hk0).le
        have hcancel : k / 2 * (2 / k * Real.log ((δ + 1) / c₀)) = Real.log ((δ + 1) / c₀) := by
          field_simp [hk0.ne']
        linarith
      calc (δ + 1) / c₀ = Real.exp (Real.log ((δ + 1) / c₀)) :=
            (Real.exp_log (div_pos (by linarith) hc₀)).symm
        _ ≤ Real.exp (k / 2 * T) := Real.exp_le_exp.2 hkT
    have hprod : δ + 1 ≤ ϑ * Real.exp (k / 2 * T) * Real.sqrt (twoRegionModR k ε y₀ z₀ T) := by
      calc δ + 1 = c₀ * ((δ + 1) / c₀) := by field_simp [hc₀.ne']
        _ ≤ c₀ * Real.exp (k / 2 * T) := mul_le_mul_of_nonneg_left hexp_ge hc₀.le
        _ = ϑ * Real.exp (k / 2 * T) * Real.sqrt (1 - k / 2) := by dsimp [c₀]; ring
        _ ≤ ϑ * Real.exp (k / 2 * T) * Real.sqrt (twoRegionModR k ε y₀ z₀ T) :=
            mul_le_mul_of_nonneg_left hCT (mul_nonneg hϑ.le (Real.exp_pos _).le)
    linarith
  set S : Set ℝ := { t : ℝ | 0 < t ∧ f t = δ }
  have hS_ne : S.Nonempty := by
    obtain ⟨t, ht_mem, hft⟩ :=
      intermediate_value_Icc hT_pos.le hf_cont.continuousOn ⟨hf0_lt.le, hfT_gt.le⟩
    have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0] at hft; linarith
    exact ⟨t, ⟨lt_of_le_of_ne ht_mem.1 ht_ne.symm, hft⟩⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.le⟩
  have hS_eq : Set.Ici (0 : ℝ) ∩ (f ⁻¹' {δ}) = S := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, S]
    refine ⟨fun ⟨ht0, hft⟩ ↦ ⟨lt_of_le_of_ne ht0 fun h0 ↦ by rw [← h0] at hft; linarith, hft⟩,
      fun ⟨ht0, hft⟩ ↦ ⟨ht0.le, hft⟩⟩
  have hS_closed : IsClosed S :=
    hS_eq ▸ isClosed_Ici.inter (isClosed_singleton.preimage hf_cont)
  have hmem : sInf S ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  exact ⟨hmem.1, hmem.2, fun t ht0 hft ↦ csInf_le hS_bdd ⟨ht0, hft⟩⟩

/-- Existence and minimality of `twoRegionMaxDelayTime m k ε` for small `ε > 0`. -/
theorem exists_twoRegionMaxDelayTime {m k ε : ℝ} (hm0 : 0 < m) (hk0 : 0 < k) (hk2 : k < 2)
    (hε0 : 0 < ε) (hε_hi : ε < Real.sqrt (4 - k ^ 2) / (2 * Real.sqrt 2 * (m + k))) :
    0 < twoRegionMaxDelayTime m k ε ∧
      twoRegionDistR k ε (twoRegionMaxDelayTime m k ε) (twoRegionPointA m ε) = 1 ∧
      ∀ t : ℝ, 0 < t → twoRegionDistR k ε t (twoRegionPointA m ε) = 1 →
        twoRegionMaxDelayTime m k ε ≤ t := by
  have hmk : 0 < m + k := by linarith
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
  have hamp := twoRegionAmpR_pointA hk0 hk2 hmk.le hε0.le
  have hamp_pos : 0 < twoRegionAmpR k ε (-ε) (m * ε) := by rw [hamp]; positivity
  have hinit : Real.sqrt 2 * twoRegionAmpR k ε (-ε) (m * ε) < 1 := by
    calc Real.sqrt 2 * twoRegionAmpR k ε (-ε) (m * ε)
        = (2 * Real.sqrt 2 * (m + k) / Real.sqrt (4 - k ^ 2)) * ε := by rw [hamp]; ring
      _ < (2 * Real.sqrt 2 * (m + k) / Real.sqrt (4 - k ^ 2)) *
            (Real.sqrt (4 - k ^ 2) / (2 * Real.sqrt 2 * (m + k))) :=
          mul_lt_mul_of_pos_left hε_hi (by positivity)
      _ = 1 := by field_simp [hD.ne', hmk.ne']
  exact exists_twoRegionDistR_eq_of_lt_initial hk0 hk2 zero_lt_one hamp_pos hinit

/-- Theorem 1: the maximal delay `z_d(\varepsilon)` tends to `0` as
`\varepsilon \to 0^+`. -/
theorem tendsto_twoRegionMaxDelay_nhdsGT_zero {m k : ℝ} (hm0 : 0 < m) (hk0 : 0 < k) (hk2 : k < 2) :
    Tendsto (twoRegionMaxDelay m k) (𝓝[>] 0) (𝓝 0) := by
  have hmk : 0 < m + k := by linarith
  have hΔ : 0 < 4 - k ^ 2 := by nlinarith
  have hD : 0 < Real.sqrt (4 - k ^ 2) := Real.sqrt_pos.2 hΔ
  have h2k : 0 < 2 + k := by linarith
  set ε₀ := Real.sqrt (4 - k ^ 2) / (2 * Real.sqrt 2 * (m + k))
  have hε₀ : 0 < ε₀ := by positivity
  set c₁ := 2 * Real.sqrt 2 * (m + k) / Real.sqrt (4 - k ^ 2)
  set c₂ := Real.sqrt 2 * (m + k) / Real.sqrt (2 + k)
  have hc₁ : 0 < c₁ := by positivity
  have hc₂ : 0 < c₂ := by positivity
  have hb : Tendsto (fun ε : ℝ ↦ m * ε) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun ε : ℝ ↦ m * ε) (𝓝 0) (𝓝 (m * 0)) := tendsto_const_nhds.mul tendsto_id
    rw [mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h_lo_lim : Tendsto (fun ε : ℝ ↦
      -(2 * ε / k) * Real.log (c₁ * ε) + m * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ -(2 / k) * (ε * Real.log (c₁ * ε)) + m * ε) (𝓝[>] 0) (𝓝 0) := by
      have ha := (tendsto_const_nhds (x := -(2 / k))).mul (tendsto_mul_log_const_nhdsGT_zero hc₁)
      simpa only [mul_zero, add_zero] using ha.add hb
    refine h1.congr fun ε ↦ by ring
  have h_hi_lim : Tendsto (fun ε : ℝ ↦
      -(2 * ε / k) * Real.log (c₂ * ε) + m * ε) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ -(2 / k) * (ε * Real.log (c₂ * ε)) + m * ε) (𝓝[>] 0) (𝓝 0) := by
      have ha := (tendsto_const_nhds (x := -(2 / k))).mul (tendsto_mul_log_const_nhdsGT_zero hc₂)
      simpa only [mul_zero, add_zero] using ha.add hb
    refine h1.congr fun ε ↦ by ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lo_lim h_hi_lim ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hd := (exists_twoRegionMaxDelayTime hm0 hk0 hk2 hε.1 hε.2).2.1
    exact (twoRegionMaxDelay_bounds hm0 hk0 hk2 hε.1 hd).1.le
  · filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
    have hd := (exists_twoRegionMaxDelayTime hm0 hk0 hk2 hε.1 hε.2).2.1
    exact (twoRegionMaxDelay_bounds hm0 hk0 hk2 hε.1 hd).2.1

/-- Asymptotic `IsBigO` corollary of Theorem 1: `twoRegionMaxDelay m k ε = O(1)` as
`\varepsilon \to 0^+`. -/
theorem isBigO_one_twoRegionMaxDelay_nhdsGT_zero {m k : ℝ}
    (hm0 : 0 < m) (hk0 : 0 < k) (hk2 : k < 2) :
    (fun ε : ℝ ↦ twoRegionMaxDelay m k ε) =O[𝓝[>] 0] (fun _ : ℝ ↦ (1 : ℝ)) :=
  (tendsto_twoRegionMaxDelay_nhdsGT_zero hm0 hk0 hk2).isBigO_one ℝ

end Papers.arxiv_2111_12416
