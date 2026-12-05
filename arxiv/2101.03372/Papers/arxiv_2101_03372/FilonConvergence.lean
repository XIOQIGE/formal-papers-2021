module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raffaele D'Ambrosio, Carmela Scalone, "On
   the numerical solution of stochastic oscillators driven by time-varying and random forces",
   arXiv:2101.03372, https://arxiv.org/abs/2101.03372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2101_03372.Convergence
public import Papers.arxiv_2101_03372.FilonError

import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Full Filon–Trigonometric Mean-Square Convergence (Theorem 1 and Remark 1)

Completion of the Section 4 (`\label{convergence}`) mean-square convergence analysis of
R. D'Ambrosio and C. Scalone, *On the numerical solution of stochastic oscillators driven by
time-varying and random forces* (`arXiv:2101.03372v1`), establishing global mean-square error
bounds for the full Filon–trigonometric stochastic integrator.

## Main declarations

* `Papers.«arxiv-2101.03372».filonDiscrStateL2`, `Papers.«arxiv-2101.03372».filonDiscrPosL2`,
  `Papers.«arxiv-2101.03372».filonDiscrVelL2`: full Filon–trigonometric numerical scheme combining
  `\eqref{semidiscr}` with composite Filon quadrature on each subinterval.
* `Papers.«arxiv-2101.03372».theorem1_filon_ms_error`,
  `Papers.«arxiv-2101.03372».theorem1_filon_convergence`: Theorem 1, frequency-uniform global
  mean-square error bounds in position and velocity under piecewise-quadratic approximation of
  $g(t)$.
* `Papers.«arxiv-2101.03372».remark1_smooth_filon_convergence`: Remark 1, frequency-uniform
  $O(h_1^6)$ mean-square error bound for $C^3$ forcing $g(t)$.
-/

public section

namespace Papers.arxiv_2101_03372

open MeasureTheory ProbabilityTheory Set
open scoped NNReal RealInnerProductSpace

noncomputable section

/-! ### Theorem 1 and Remark 1: Full Filon–Trigonometric Convergence -/

section Theorem1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Full Filon–trigonometric stochastic integrator (combining `\eqref{semidiscr}` with
`filonOscSinQuad` and `filonOscCosQuad` using $r$ double-panels per step $[mh, (m+1)h]$). -/
def filonDiscrStateL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (r n : ℕ) : Lp ℝ 2 P × Lp ℝ 2 P :=
  fullyDiscrStateL2 hW ω ε X₀ V₀ h
    (fun m ↦ filonOscSinQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) ω r)
    (fun m ↦ filonOscCosQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) ω r) n

/-- Position component of `filonDiscrStateL2`. -/
def filonDiscrPosL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (r n : ℕ) : Lp ℝ 2 P :=
  (filonDiscrStateL2 hW ω ε X₀ V₀ g h r n).1

/-- Velocity component of `filonDiscrStateL2`. -/
def filonDiscrVelL2 (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (r n : ℕ) : Lp ℝ 2 P :=
  (filonDiscrStateL2 hW ω ε X₀ V₀ g h r n).2

theorem filonDiscrStateL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (r n : ℕ) :
    filonDiscrStateL2 hW ω ε X₀ V₀ g h r n =
      fullyDiscrStateL2 hW ω ε X₀ V₀ h
        (fun m ↦ filonOscSinQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) ω r)
        (fun m ↦ filonOscCosQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) ω r) n := by
  rfl

theorem filonDiscrPosL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (r n : ℕ) :
    filonDiscrPosL2 hW ω ε X₀ V₀ g h r n = (filonDiscrStateL2 hW ω ε X₀ V₀ g h r n).1 := by rfl

theorem filonDiscrVelL2_def (hW : IsPreBrownianReal W P) (ω ε X₀ V₀ : ℝ) (g : ℝ → ℝ) (h : ℝ≥0)
    (r n : ℕ) :
    filonDiscrVelL2 hW ω ε X₀ V₀ g h r n = (filonDiscrStateL2 hW ω ε X₀ V₀ g h r n).2 := by rfl

private lemma norm_add_sq_le_two_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 := norm_add_sq_real x y
  have h2 := abs_real_inner_le_norm x y
  have h3 : 2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    have : ⟪x, y⟫ ≤ ‖x‖ * ‖y‖ := (le_abs_self _).trans h2
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  linarith

private lemma norm_lpConst_le_of_abs_le (hW : IsPreBrownianReal W P) {d B : ℝ}
    (hB : 0 ≤ B) (hd : |d| ≤ B) :
    ‖lpConstOfPreBrownian hW d‖ ≤ B := by
  have hsq : ‖lpConstOfPreBrownian hW d‖ ^ 2 ≤ B ^ 2 := by
    have h0 := norm_lpConst_add_wienerIntegralL2_sq hW 0 d 0
    simp only [map_zero, add_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at h0
    rw [h0, ← sq_abs]
    nlinarith [abs_nonneg d]
  nlinarith [norm_nonneg (lpConstOfPreBrownian hW d)]

/-- **Theorem 1 (general mean-square error bound, Section 4)**: suppose $\omega > 0$, $h > 0$,
$1 \le r$, $nh \le T$, and on each subinterval $[mh, (m+1)h]$ ($m < n$) the forcing $g$ is
approximated within $\delta_m \le \delta$ by piecewise quadratic functions on the $r$ Filon
double-panels. Then the global mean-square errors in position and velocity satisfy
$$
  \mathbb{E}|X_n - X_{t_n}|^2
    \le 8\omega^{-2} T \varepsilon^2 + \frac{81}{2}\omega^{-2} T^2 \delta^2,
  \qquad
  \mathbb{E}|V_n - V_{t_n}|^2 \le 8 T \varepsilon^2 + \frac{81}{2} T^2 \delta^2.
$$ -/
theorem theorem1_filon_ms_error (hW : IsPreBrownianReal W P)
    {ω ε δ T : ℝ} {h : ℝ≥0} {r n : ℕ} (X₀ V₀ : ℝ) {g : ℝ → ℝ}
    (hω : 0 < ω) (hh : 0 < h) (hr : 1 ≤ r) (hδ : 0 ≤ δ) (hnT : (n : ℝ) * (h : ℝ) ≤ T)
    (hg : Continuous g)
    (happrox : ∀ m < n, ∃ δₘ : ℝ, δₘ ≤ δ ∧ ∀ p < r, ∃ c₀ c₁ c₂ : ℝ,
      ∀ x ∈ Set.Icc
        (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p))
        (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p) +
          2 * ((h : ℝ) / (2 * (r : ℝ)))),
        |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δₘ) :
    ‖filonDiscrPosL2 hW ω ε X₀ V₀ g h r n - exactPositionL2 hW ω ε X₀ V₀ g (n * h)‖ ^ 2 ≤
        8 * ω⁻¹ ^ 2 * T * ε ^ 2 + (81 / 2) * ω⁻¹ ^ 2 * T ^ 2 * δ ^ 2 ∧
      ‖filonDiscrVelL2 hW ω ε X₀ V₀ g h r n - exactVelocityL2 hW ω ε X₀ V₀ g (n * h)‖ ^ 2 ≤
        8 * T * ε ^ 2 + (81 / 2) * T ^ 2 * δ ^ 2 := by
  have hT_nonneg : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) h.coe_nonneg).trans hnT
  let qS : ℕ → ℝ := fun m ↦
    filonOscSinQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) ω r
  let qC : ℕ → ℝ := fun m ↦
    filonOscCosQuad g ((m : ℝ) * (h : ℝ)) (((m + 1 : ℕ) : ℝ) * (h : ℝ)) ω r
  let eS : ℕ → ℝ := fun m ↦
    qS m - ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
      Real.sin ((((m + 1 : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s
  let eC : ℕ → ℝ := fun m ↦
    qC m - ∫ s in ((m : ℝ) * (h : ℝ))..(((m + 1 : ℕ) : ℝ) * (h : ℝ)),
      Real.cos ((((m + 1 : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s
  have herr_m : ∀ m < n, |eS m| ≤ (9 / 4) * (h : ℝ) * δ ∧ |eC m| ≤ (9 / 4) * (h : ℝ) * δ := by
    intro m hm
    obtain ⟨δₘ, hδₘ_le, hquad_m⟩ := happrox m hm
    have hab : (m : ℝ) * (h : ℝ) < ((m + 1 : ℕ) : ℝ) * (h : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) < h from hh]
    have hwid : ((m + 1 : ℕ) : ℝ) * (h : ℝ) - (m : ℝ) * (h : ℝ) = (h : ℝ) := by push_cast; ring
    have hδₘ0 : 0 ≤ δₘ := by
      have hmem : filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) 0 ∈
          Set.Icc (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) 0)
            (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) 0 +
              2 * ((h : ℝ) / (2 * (r : ℝ)))) :=
        ⟨le_rfl, le_add_of_nonneg_right (by have : 0 < (h : ℝ) := hh; positivity)⟩
      obtain ⟨c₀', c₁', c₂', hc'⟩ := hquad_m 0 (lt_of_lt_of_le Nat.zero_lt_one hr)
      exact (abs_nonneg _).trans (hc' _ hmem)
    have hs := abs_filonOscSinQuad_sub_integral_le hab hω.ne' hr hδₘ0 hg.continuousOn
      (by simpa only [hwid] using hquad_m)
    have hc := abs_filonOscCosQuad_sub_integral_le hab hω.ne' hr hδₘ0 hg.continuousOn
      (by simpa only [hwid] using hquad_m)
    rw [hwid, abs_sub_comm] at hs hc
    exact ⟨hs.trans (by gcongr), hc.trans (by gcongr)⟩
  have hunroll := fullyDiscrStateL2_eq_unrolled hW hω.ne' ε X₀ V₀ h qS qC n
  -- Position error bound
  have hpos_det_sub :
      (Real.cos (n * (h : ℝ) * ω) * X₀ + ω⁻¹ * Real.sin (n * (h : ℝ) * ω) * V₀ +
          ω⁻¹ * ∑ m ∈ Finset.range n,
            (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) -
        detPosition ω X₀ V₀ g ((n * h : ℝ≥0) : ℝ) =
      ω⁻¹ * ∑ m ∈ Finset.range n,
        (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
          Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m) := by
    have hT_coe : ((n * h : ℝ≥0) : ℝ) = (n : ℝ) * (h : ℝ) := by simp
    rw [hT_coe, detPosition_def, detPositionForce_eq_sum_subintervals ω (h : ℝ) hg n]
    rw [← Finset.sum_range_reflect (fun m ↦
      Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
        Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m) n]
    rw [← Finset.sum_range_reflect (fun m ↦
      Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
        Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) n]
    have hrefl : ∀ j ∈ Finset.range n,
        Real.cos (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * eS (n - 1 - j) +
          Real.sin (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * eC (n - 1 - j) =
        (Real.cos (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * qS (n - 1 - j) +
          Real.sin (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * qC (n - 1 - j)) -
        (Real.cos (j * (h : ℝ) * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * (h : ℝ))..(((n - j : ℕ) : ℝ) * (h : ℝ)),
              Real.sin ((((n - j : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s) +
          Real.sin (j * (h : ℝ) * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * (h : ℝ))..(((n - j : ℕ) : ℝ) * (h : ℝ)),
              Real.cos ((((n - j : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s)) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hi1 : n - 1 - (n - 1 - j) = j := by omega
      have hi2 : n - 1 - j + 1 = n - j := by omega
      have hi3 : n - 1 - j = n - j - 1 := by omega
      rw [hi1]
      dsimp only [eS, eC]
      rw [hi2, hi3]
      ring
    rw [Finset.sum_congr rfl hrefl, Finset.sum_sub_distrib]
    ring
  have hd1_abs :
      |ω⁻¹ * ∑ m ∈ Finset.range n,
        (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
          Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m)| ≤
      (9 / 2) * ω⁻¹ * T * δ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hω)]
    have hsum_abs : |∑ m ∈ Finset.range n,
        (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
          Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m)| ≤
        (9 / 2) * T * δ := by
      calc |∑ m ∈ Finset.range n,
              (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
                Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m)|
          ≤ ∑ m ∈ Finset.range n,
              |Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
                Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _m ∈ Finset.range n, ((9 / 2) * (h : ℝ) * δ) := by
            refine Finset.sum_le_sum fun m hm ↦ ?_
            obtain ⟨hs_m, hc_m⟩ := herr_m m (Finset.mem_range.mp hm)
            calc |Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
                    Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m|
                ≤ |Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω)| * |eS m| +
                    |Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω)| * |eC m| := by
                  rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
              _ ≤ 1 * ((9 / 4) * (h : ℝ) * δ) + 1 * ((9 / 4) * (h : ℝ) * δ) := by
                  gcongr
                  · exact Real.abs_cos_le_one _
                  · exact Real.abs_sin_le_one _
              _ = (9 / 2) * (h : ℝ) * δ := by ring
        _ = (9 / 2) * ((n : ℝ) * (h : ℝ)) * δ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (9 / 2) * T * δ := by gcongr
    calc ω⁻¹ * |∑ m ∈ Finset.range n, _|
        ≤ ω⁻¹ * ((9 / 2) * T * δ) := mul_le_mul_of_nonneg_left hsum_abs (by positivity)
      _ = (9 / 2) * ω⁻¹ * T * δ := by ring
  -- Velocity error bound
  have hvel_det_sub :
      (-ω * Real.sin (n * (h : ℝ) * ω) * X₀ + Real.cos (n * (h : ℝ) * ω) * V₀ +
          ∑ m ∈ Finset.range n,
            (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
              Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m)) -
        detVelocity ω X₀ V₀ g ((n * h : ℝ≥0) : ℝ) =
      ∑ m ∈ Finset.range n,
        (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
          Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m) := by
    have hT_coe : ((n * h : ℝ≥0) : ℝ) = (n : ℝ) * (h : ℝ) := by simp
    rw [hT_coe, detVelocity_def, detVelocityForce_eq_sum_subintervals ω (h : ℝ) hg n]
    rw [← Finset.sum_range_reflect (fun m ↦
      -Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
        Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m) n]
    rw [← Finset.sum_range_reflect (fun m ↦
      -Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qS m +
        Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * qC m) n]
    have hrefl : ∀ j ∈ Finset.range n,
        -Real.sin (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * eS (n - 1 - j) +
          Real.cos (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * eC (n - 1 - j) =
        (-Real.sin (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * qS (n - 1 - j) +
          Real.cos (((n - 1 - (n - 1 - j) : ℕ) : ℝ) * (h : ℝ) * ω) * qC (n - 1 - j)) -
        (-Real.sin (j * (h : ℝ) * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * (h : ℝ))..(((n - j : ℕ) : ℝ) * (h : ℝ)),
              Real.sin ((((n - j : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s) +
          Real.cos (j * (h : ℝ) * ω) *
            (∫ s in (((n - j - 1 : ℕ) : ℝ) * (h : ℝ))..(((n - j : ℕ) : ℝ) * (h : ℝ)),
              Real.cos ((((n - j : ℕ) : ℝ) * (h : ℝ) - s) * ω) * g s)) := by
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      have hi1 : n - 1 - (n - 1 - j) = j := by omega
      have hi2 : n - 1 - j + 1 = n - j := by omega
      have hi3 : n - 1 - j = n - j - 1 := by omega
      rw [hi1]
      dsimp only [eS, eC]
      rw [hi2, hi3]
      ring
    rw [Finset.sum_congr rfl hrefl, Finset.sum_sub_distrib]
    ring
  have hd2_abs :
      |∑ m ∈ Finset.range n,
        (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
          Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m)| ≤
      (9 / 2) * T * δ := by
    calc |∑ m ∈ Finset.range n,
            (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
              Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m)|
        ≤ ∑ m ∈ Finset.range n,
            |-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
              Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ Finset.range n, ((9 / 2) * (h : ℝ) * δ) := by
          refine Finset.sum_le_sum fun m hm ↦ ?_
          obtain ⟨hs_m, hc_m⟩ := herr_m m (Finset.mem_range.mp hm)
          calc |-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
                  Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m|
              ≤ |-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω)| * |eS m| +
                  |Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω)| * |eC m| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ 1 * ((9 / 4) * (h : ℝ) * δ) + 1 * ((9 / 4) * (h : ℝ) * δ) := by
                rw [abs_neg]
                gcongr
                · exact Real.abs_sin_le_one _
                · exact Real.abs_cos_le_one _
            _ = (9 / 2) * (h : ℝ) * δ := by ring
      _ = (9 / 2) * ((n : ℝ) * (h : ℝ)) * δ := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (9 / 2) * T * δ := by gcongr
  have hlp_sub : ∀ a b : ℝ,
      lpConstOfPreBrownian hW a - lpConstOfPreBrownian hW b = lpConstOfPreBrownian hW (a - b) := by
    intro a b
    let _ : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
    simp only [lpConstOfPreBrownian_def]
    apply Lp.ext
    filter_upwards [Lp.coeFn_const 2 P a, Lp.coeFn_const 2 P b, Lp.coeFn_const 2 P (a - b),
      Lp.coeFn_sub (Lp.const 2 P a) (Lp.const 2 P b)] with ω h1 h2 h3 h4
    change (Lp.const 2 P a - Lp.const 2 P b) ω = (Lp.const 2 P (a - b)) ω
    simp only [h4, Pi.sub_apply, h1, h2, h3, Function.const_apply]
  refine ⟨?_, ?_⟩
  · have hdecomp : filonDiscrPosL2 hW ω ε X₀ V₀ g h r n - exactPositionL2 hW ω ε X₀ V₀ g (n * h) =
        lpConstOfPreBrownian hW (ω⁻¹ * ∑ m ∈ Finset.range n,
          (Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
            Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m)) +
        ((ε * ω⁻¹) • (∑ m ∈ Finset.range n,
            Real.sin (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
          stochPositionL2 hW ω ε (n * h)) := by
      have hlhs : filonDiscrPosL2 hW ω ε X₀ V₀ g h r n =
          (fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC n).1 := rfl
      rw [hlhs, hunroll, exactPositionL2_def, add_sub_add_comm, ← hpos_det_sub, ← hlp_sub]
    rw [hdecomp]
    have hdet_n := norm_lpConst_le_of_abs_le hW (by positivity) hd1_abs
    have hst_n := norm_stochPosition_error_sq_le hW ω ε h n hnT
    calc ‖lpConstOfPreBrownian hW _ + _‖ ^ 2
        ≤ 2 * ‖lpConstOfPreBrownian hW _‖ ^ 2 + 2 * ‖_‖ ^ 2 := norm_add_sq_le_two_mul _ _
      _ ≤ 2 * ((9 / 2) * ω⁻¹ * T * δ) ^ 2 + 2 * (4 * ω⁻¹ ^ 2 * T * ε ^ 2) := by
          gcongr
      _ = 8 * ω⁻¹ ^ 2 * T * ε ^ 2 + (81 / 2) * ω⁻¹ ^ 2 * T ^ 2 * δ ^ 2 := by ring
  · have hdecomp : filonDiscrVelL2 hW ω ε X₀ V₀ g h r n - exactVelocityL2 hW ω ε X₀ V₀ g (n * h) =
        lpConstOfPreBrownian hW (∑ m ∈ Finset.range n,
          (-Real.sin (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eS m +
            Real.cos (((n - 1 - m : ℕ) : ℝ) * (h : ℝ) * ω) * eC m)) +
        (ε • (∑ m ∈ Finset.range n,
            Real.cos (((n - m : ℕ) : ℝ) * (h : ℝ) * ω) • wienerStepL2 hW h m) -
          stochVelocityL2 hW ω ε (n * h)) := by
      have hlhs : filonDiscrVelL2 hW ω ε X₀ V₀ g h r n =
          (fullyDiscrStateL2 hW ω ε X₀ V₀ h qS qC n).2 := rfl
      rw [hlhs, hunroll, exactVelocityL2_def, add_sub_add_comm, ← hvel_det_sub, ← hlp_sub]
    rw [hdecomp]
    have hdet_n := norm_lpConst_le_of_abs_le hW (by positivity) hd2_abs
    have hst_n := norm_stochVelocity_error_sq_le hW ω ε h n hnT
    calc ‖lpConstOfPreBrownian hW _ + _‖ ^ 2
        ≤ 2 * ‖lpConstOfPreBrownian hW _‖ ^ 2 + 2 * ‖_‖ ^ 2 := norm_add_sq_le_two_mul _ _
      _ ≤ 2 * ((9 / 2) * T * δ) ^ 2 + 2 * (4 * T * ε ^ 2) := by gcongr
      _ = 8 * T * ε ^ 2 + (81 / 2) * T ^ 2 * δ ^ 2 := by ring

/-- **Theorem 1 (order-$h^2$ / $h^4$ convergence rates, Section 4)**: under the hypotheses of
`theorem1_filon_ms_error` together with $h / \varepsilon \ge c_0 > 0$ and quadratic
interpolation accuracy $\delta \le K h^2$, the position bound holds with
$C = 8 \omega^{-2} T c_0^{-2}$ (independent of $h$, $\varepsilon$, and $n$, decaying as
$\omega^{-2}$ for large $\omega$) and $D = \frac{81}{2} K^2 T^2$ (independent of $\omega$, $h$,
$\varepsilon$, and $n$):
$$
  \mathbb{E}|X_n - X_{t_n}|^2 \le C h^2 + D \omega^{-2} h^4, \qquad
  \mathbb{E}|V_n - V_{t_n}|^2 \le 8 T \varepsilon^2 + \frac{81}{2} T^2 \delta^2.
$$ -/
theorem theorem1_filon_convergence (hW : IsPreBrownianReal W P)
    {ω ε δ K c₀ T : ℝ} {h : ℝ≥0} {r n : ℕ} (X₀ V₀ : ℝ) {g : ℝ → ℝ}
    (hω : 0 < ω) (hh : 0 < h) (hr : 1 ≤ r) (hδ : 0 ≤ δ)
    (hc₀ : 0 < c₀) (hε : 0 < ε) (hratio : c₀ ≤ (h : ℝ) / ε)
    (hδK : δ ≤ K * (h : ℝ) ^ 2) (hnT : (n : ℝ) * (h : ℝ) ≤ T)
    (hg : Continuous g)
    (happrox : ∀ m < n, ∃ δₘ : ℝ, δₘ ≤ δ ∧ ∀ p < r, ∃ c₀ c₁ c₂ : ℝ,
      ∀ x ∈ Set.Icc
        (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p))
        (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p) +
          2 * ((h : ℝ) / (2 * (r : ℝ)))),
        |g x - (c₀ + c₁ * x + c₂ * x ^ 2)| ≤ δₘ) :
    ‖filonDiscrPosL2 hW ω ε X₀ V₀ g h r n - exactPositionL2 hW ω ε X₀ V₀ g (n * h)‖ ^ 2 ≤
        (8 * ω⁻¹ ^ 2 * T * c₀⁻¹ ^ 2) * (h : ℝ) ^ 2 +
          ((81 / 2) * K ^ 2 * T ^ 2) * ω⁻¹ ^ 2 * (h : ℝ) ^ 4 ∧
      ‖filonDiscrVelL2 hW ω ε X₀ V₀ g h r n - exactVelocityL2 hW ω ε X₀ V₀ g (n * h)‖ ^ 2 ≤
        8 * T * ε ^ 2 + (81 / 2) * T ^ 2 * δ ^ 2 := by
  have hT_nonneg : 0 ≤ T := (mul_nonneg (Nat.cast_nonneg n) h.coe_nonneg).trans hnT
  obtain ⟨hpos, hvel⟩ := theorem1_filon_ms_error hW (ε := ε) X₀ V₀ hω hh hr hδ hnT hg happrox
  have hε_le : ε ≤ c₀⁻¹ * (h : ℝ) := by
    have hmul : c₀ * ε ≤ (h : ℝ) := (le_div_iff₀ hε).mp hratio
    rw [inv_mul_eq_div, le_div_iff₀' hc₀]
    linarith
  refine ⟨?_, hvel⟩
  calc ‖filonDiscrPosL2 hW ω ε X₀ V₀ g h r n - exactPositionL2 hW ω ε X₀ V₀ g (n * h)‖ ^ 2
      ≤ 8 * ω⁻¹ ^ 2 * T * ε ^ 2 + (81 / 2) * ω⁻¹ ^ 2 * T ^ 2 * δ ^ 2 := hpos
    _ ≤ 8 * ω⁻¹ ^ 2 * T * (c₀⁻¹ * (h : ℝ)) ^ 2 +
          (81 / 2) * ω⁻¹ ^ 2 * T ^ 2 * (K * (h : ℝ) ^ 2) ^ 2 := by gcongr
    _ = (8 * ω⁻¹ ^ 2 * T * c₀⁻¹ ^ 2) * (h : ℝ) ^ 2 +
          ((81 / 2) * K ^ 2 * T ^ 2) * ω⁻¹ ^ 2 * (h : ℝ) ^ 4 := by ring

/-- **Remark 1 (Section 4)**: for $C^3$ forcing $g$ with $|g^{(3)}| \le M$ on $[0, T]$, using
sub-step $h_1 = h / (2r)$ in the composite Filon rule yields the frequency-uniform $O(h_1^6)$
mean-square error bound
$$
  \mathbb{E}|X_n - X_{t_n}|^2 \le 8\omega^{-2} T \varepsilon^2 + 18 \omega^{-2} T^2 M^2 h_1^6.
$$ -/
theorem remark1_smooth_filon_convergence (hW : IsPreBrownianReal W P)
    {ω ε M T : ℝ} {h : ℝ≥0} {r n : ℕ} (X₀ V₀ : ℝ) {g : ℝ → ℝ}
    (hω : 0 < ω) (hh : 0 < h) (hr : 1 ≤ r) (hM : 0 ≤ M) (hnT : (n : ℝ) * (h : ℝ) ≤ T)
    (hg : ContDiff ℝ 3 g)
    (hB : ∀ s ∈ Set.Icc (0 : ℝ) T, |iteratedDeriv 3 g s| ≤ M) :
    ‖filonDiscrPosL2 hW ω ε X₀ V₀ g h r n - exactPositionL2 hW ω ε X₀ V₀ g (n * h)‖ ^ 2 ≤
      8 * ω⁻¹ ^ 2 * T * ε ^ 2 +
        18 * ω⁻¹ ^ 2 * T ^ 2 * M ^ 2 * ((h : ℝ) / (2 * (r : ℝ))) ^ 6 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hr)
  set h₁ := (h : ℝ) / (2 * (r : ℝ))
  have hh₁ : 0 < h₁ := div_pos hh (by positivity)
  set δ := (2 / 3) * M * h₁ ^ 3
  have hmain := (theorem1_filon_ms_error hW (ε := ε) (δ := δ) X₀ V₀ hω hh hr (by positivity) hnT
    hg.continuous fun m hm ↦ ?_).1
  · calc ‖filonDiscrPosL2 hW ω ε X₀ V₀ g h r n - exactPositionL2 hW ω ε X₀ V₀ g (n * h)‖ ^ 2
        ≤ 8 * ω⁻¹ ^ 2 * T * ε ^ 2 + (81 / 2) * ω⁻¹ ^ 2 * T ^ 2 * δ ^ 2 := hmain
      _ = 8 * ω⁻¹ ^ 2 * T * ε ^ 2 + 18 * ω⁻¹ ^ 2 * T ^ 2 * M ^ 2 * h₁ ^ 6 := by
          dsimp only [δ]; ring
  · refine ⟨δ, le_rfl, fun p hp ↦ ?_⟩
    have hsub : Set.Icc
        (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p))
        (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p) +
          2 * ((h : ℝ) / (2 * (r : ℝ)))) ⊆
        Set.Icc (0 : ℝ) T := by
      refine Set.Icc_subset_Icc ?_ ?_
      · rw [filonNode_def]; positivity
      · simp only [filonNode_def]; push_cast
        have hp1 : (p + 1 : ℝ) ≤ r := by exact_mod_cast hp
        have hm1 : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
        have hstep : 2 * (r : ℝ) * ((h : ℝ) / (2 * (r : ℝ))) = (h : ℝ) := by
          field_simp [hr_pos.ne']
        have h1 : (m : ℝ) * (h : ℝ) + 2 * (p + 1 : ℝ) * ((h : ℝ) / (2 * (r : ℝ))) ≤
            (m : ℝ) * (h : ℝ) + 2 * (r : ℝ) * ((h : ℝ) / (2 * (r : ℝ))) := by gcongr
        have h2 : (m : ℝ) * (h : ℝ) + 2 * (p : ℝ) * ((h : ℝ) / (2 * (r : ℝ))) +
            2 * ((h : ℝ) / (2 * (r : ℝ))) ≤ ((m + 1 : ℕ) : ℝ) * (h : ℝ) := by
          push_cast; linarith [h1, hstep]
        have h3 : ((m + 1 : ℕ) : ℝ) * (h : ℝ) ≤ (n : ℝ) * (h : ℝ) :=
          mul_le_mul_of_nonneg_right hm1 h.coe_nonneg
        linarith [h2, h3, hnT]
    exact exists_quad_approx_of_contDiffOn_three hh₁ hM hg.contDiffOn
      fun s hs ↦ by
        have heq : iteratedDerivWithin 3 g
            (Set.Icc
              (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p))
              (filonNode ((m : ℝ) * (h : ℝ)) ((h : ℝ) / (2 * (r : ℝ))) (2 * p) +
                2 * ((h : ℝ) / (2 * (r : ℝ))))) s =
            iteratedDeriv 3 g s := by
          simp only [iteratedDerivWithin, iteratedDeriv]
          rw [iteratedFDerivWithin_eq_iteratedFDeriv
            (uniqueDiffOn_Icc (by linarith)) hg.contDiffAt hs]
        rw [heq]; exact hB s (hsub hs)

end Theorem1

end

end Papers.arxiv_2101_03372
