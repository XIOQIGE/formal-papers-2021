module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. G. Bostrem, E. G. Ekomasov, J. Kishine,
   A. S. Ovchinnikov, V. E. Sinitsyn, "Dark discrete breather modes in monoaxial chiral
   helimagnet with easy-plane anisotropy", arXiv:2112.04341 (v1),
   https://arxiv.org/abs/2112.04341, DOI: https://doi.org/10.1103/PhysRevB.104.214420. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2112_04341.BrightLattices
public import Papers.arxiv_2112_04341.DarkLattices
public import Papers.arxiv_2112_04341.Duffing
public import Papers.arxiv_2112_04341.SpinModel

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Continuum Reduction, Four-Regime Classification, and Boundary Shooting Analysis

This module formalizes the continuum Duffing limit (Appendix A), the four-regime breather
classification and amplitude cutoffs (Sec. II, Figs. 1-4, Fig. 13), and the open-chain discrete
shooting recursion and boundary compatibility analysis (Sec. III) of `arXiv:2112.04341v1`.

## Main declarations

* `ChiralHelimagnetParams.topCoeffsOfFreq`, `ChiralHelimagnetParams.topCoeffs`,
  `ChiralHelimagnetParams.botCoeffsOfFreq`, `ChiralHelimagnetParams.botCoeffs`,
  `exists_effectiveFreq`: upper and lower band-edge Duffing coefficients and surjectivity of
  `effectiveFreq`.
* `genEq1Residual`, `isAmplitudeSystem_static_iff_genEq1Residual`, `appendixA_top_limit`,
  `appendixA_bot_limit`: static discrete amplitude residual and exact
  `O(ε³)` long-wavelength continuum limits to the cubic Duffing equation (Appendix A).
* `duffingFirstIntegral_at_zero`, `duffingFirstIntegral_at_nontrivial_equilibrium`,
  `duffing_phase_portrait_bright`, `duffing_phase_portrait_dark`: equilibrium levels and phase
  portrait structure of the cubic Duffing ODE (Fig. 13).
* `topBright_params_iff`, `topBright_cutoff_iff`, `topDark_params_iff`, `topDark_cutoff_iff`,
  `botBright_params_iff`, `botBright_cutoff_iff`, `botDark_params_iff`, `botDark_cutoff_iff`,
  `crNb3S6_only_dark_regimes`, `crNb3S6_botDark_exists`: four-regime parameter classification,
  amplitude cutoffs, and CrNb3S6 specialization.
* `StaticEdgeLeft`, `StaticInterior`, `BoundaryCond`, `shootingA`, `shootingNext`,
  `shootingNext_at_zero`, `shootingNext_solves_static`: open-chain edge equations, repaired
  Eq. (19) shooting recursion, and proof that the recursion solves `StaticInterior`.
* `topDark_boundary_contradiction`, `topDark_boundary_sqrt_gt_one`, `botDark_boundary_bounds`,
  `exists_botDark_boundary`, `botDark_boundary_crNb3S6`: top-dark boundary incompatibility for
  `B > 0` and repaired bottom-dark boundary existence.
* `edgeDerivativeApprox`, `edgeFirstIntegral_coeff`, `edgeFirstIntegral_const_coeff_eq_iff`:
  edge derivative approximation and exact first-integral expansion.

## Source correspondence

* `DarkBreathers.tex`: Sec. II (`\label{alphaDef}`, Figs. 1-4), Sec. III (Eq. (18)-(19)), Fig.
  13, and Appendix A.

## Formalization Notes

* `DarkBreathers.tex:250-257`: Eq. (19) omits the factor `sₙ` multiplying the square root in the
  numerator of `s_{n+1}` and misplaces the closing parenthesis inside the square root in `Aₙ`;
  `shootingA` and `shootingNext` use the repaired formulas verified in
  `shootingNext_solves_static`.
* `DarkBreathers.tex:307`: reverses the inequality for `√(1 - s_L²)` in the bottom-dark boundary
  estimate when dividing by the negative factor `1 - 2B - W`; `botDark_boundary_bounds` and
  `exists_botDark_boundary` give the sharp lower bound.
* `DarkBreathers.tex:342`: prints `2 (1 + W) / W` instead of `((1 + W) / W)²` in the edge
  first-integral expansion; `edgeFirstIntegral_coeff` and `edgeFirstIntegral_const_coeff_eq_iff`
  prove the exact polynomial identity and show equality holds iff `q₀ = 0`.
-/

public section

namespace Papers.arxiv_2112_04341

open Filter Real Topology

/-! ### Duffing Coefficients at Upper and Lower Band Edges -/

namespace ChiralHelimagnetParams

/-- Upper band-edge Duffing coefficients `(α, β)` as a function of the
dimensionless frequency `Ω`: `α = (Ω - Ω(π)) / W` and `β = -Ω(π) / (2 W)`. -/
noncomputable def topCoeffsOfFreq (p : ChiralHelimagnetParams) (Ω : ℝ) : ℝ × ℝ :=
  ((Ω - p.omegaTop) / p.W, -(p.omegaTop / (2 * p.W)))

theorem topCoeffsOfFreq_def (p : ChiralHelimagnetParams) (Ω : ℝ) :
    p.topCoeffsOfFreq Ω = ((Ω - p.omegaTop) / p.W, -(p.omegaTop / (2 * p.W))) := by rfl

/-- Upper band-edge Duffing coefficients `(α, β)` evaluated at the physical
frequency `ω` via `Ω = p.effectiveFreq ω`. -/
noncomputable def topCoeffs (p : ChiralHelimagnetParams) (ω : ℝ) : ℝ × ℝ :=
  p.topCoeffsOfFreq (p.effectiveFreq ω)

theorem topCoeffs_def (p : ChiralHelimagnetParams) (ω : ℝ) :
    p.topCoeffs ω = p.topCoeffsOfFreq (p.effectiveFreq ω) := by rfl

theorem topCoeffs_eq (p : ChiralHelimagnetParams) (ω : ℝ) :
    p.topCoeffs ω = ((p.effectiveFreq ω - p.omegaTop) / p.W, -(p.omegaTop / (2 * p.W))) := by rfl

/-- Lower band-edge Duffing coefficients `(α, β)` as a function of the
dimensionless frequency `Ω`: `α = (Ω(0) - Ω) / W` and `β = Ω(0) / (2 W)`. -/
noncomputable def botCoeffsOfFreq (p : ChiralHelimagnetParams) (Ω : ℝ) : ℝ × ℝ :=
  ((p.omegaBot - Ω) / p.W, p.omegaBot / (2 * p.W))

theorem botCoeffsOfFreq_def (p : ChiralHelimagnetParams) (Ω : ℝ) :
    p.botCoeffsOfFreq Ω = ((p.omegaBot - Ω) / p.W, p.omegaBot / (2 * p.W)) := by rfl

/-- Lower band-edge Duffing coefficients `(α, β)` evaluated at the physical
frequency `ω` via `Ω = p.effectiveFreq ω`. -/
noncomputable def botCoeffs (p : ChiralHelimagnetParams) (ω : ℝ) : ℝ × ℝ :=
  p.botCoeffsOfFreq (p.effectiveFreq ω)

theorem botCoeffs_def (p : ChiralHelimagnetParams) (ω : ℝ) :
    p.botCoeffs ω = p.botCoeffsOfFreq (p.effectiveFreq ω) := by rfl

theorem botCoeffs_eq (p : ChiralHelimagnetParams) (ω : ℝ) :
    p.botCoeffs ω = ((p.omegaBot - p.effectiveFreq ω) / p.W, p.omegaBot / (2 * p.W)) := by rfl

end ChiralHelimagnetParams

/-- Every dimensionless frequency `Ω : ℝ` is realized by a physical frequency `ω : ℝ` via
`p.effectiveFreq ω = Ω`. -/
theorem exists_effectiveFreq (p : ChiralHelimagnetParams) (Ω : ℝ) :
    ∃ ω : ℝ, p.effectiveFreq ω = Ω := by
  refine ⟨(2 * p.J * p.S * Ω + p.H) / p.hbar, ?_⟩
  rw [ChiralHelimagnetParams.effectiveFreq_def]
  field_simp [p.hbar_pos.ne', p.J_pos.ne', p.S_pos.ne']
  ring

/-! ### Static Discrete Residual, Appendix A Continuum Limit, and Phase Portraits -/

/-- Residual of the static discrete amplitude equation (`\label{GenEq1}` at `cos(k a + δ) = 1`)
for three consecutive site amplitudes `(sₙ₋₁, sₙ, sₙ₊₁) = (sm, s0, sp)`. -/
noncomputable def genEq1Residual (p : ChiralHelimagnetParams) (Ω sm s0 sp : ℝ) : ℝ :=
  Ω * s0 -
    (s0 * (√(1 - sp ^ 2) + √(1 - sm ^ 2)) - 2 * p.B * s0 * √(1 - s0 ^ 2) -
      √(1 - s0 ^ 2) * (sm + sp) * p.W)

theorem genEq1Residual_def (p : ChiralHelimagnetParams) (Ω sm s0 sp : ℝ) :
    genEq1Residual p Ω sm s0 sp =
      Ω * s0 -
        (s0 * (√(1 - sp ^ 2) + √(1 - sm ^ 2)) - 2 * p.B * s0 * √(1 - s0 ^ 2) -
          √(1 - s0 ^ 2) * (sm + sp) * p.W) := by rfl

/-- When `cos(k a + δ) = 1`, a time-independent amplitude profile `s : ℤ → ℝ` satisfies the
coupled discrete system `IsAmplitudeSystem` if and only if
`genEq1Residual` vanishes at every site. -/
theorem isAmplitudeSystem_static_iff_genEq1Residual (p : ChiralHelimagnetParams) {k ω : ℝ}
    (hcos : Real.cos (k * p.a + p.delta) = 1) (s : ℤ → ℝ) :
    IsAmplitudeSystem p k ω (fun n _ ↦ s n) ↔
      ∀ n : ℤ, genEq1Residual p (p.effectiveFreq ω) (s (n - 1)) (s n) (s (n + 1)) = 0 := by
  have hsin : Real.sin (k * p.a + p.delta) = 0 := by
    have hpyth := Real.cos_sq_add_sin_sq (k * p.a + p.delta)
    rw [hcos, one_pow] at hpyth
    nlinarith [sq_nonneg (Real.sin (k * p.a + p.delta))]
  constructor
  · intro hsys n
    rw [isAmplitudeSystem_def] at hsys
    have h1 := (hsys n 0).1
    rw [hcos, mul_one] at h1
    rw [genEq1Residual_def, sub_eq_zero]
    exact h1
  · intro hres
    rw [isAmplitudeSystem_def]
    intro n τ
    have h1 := hres n
    rw [genEq1Residual_def, sub_eq_zero] at h1
    refine ⟨?_, ?_⟩
    · rw [hcos, mul_one]
      exact h1
    · rw [hsin, mul_zero]
      exact hasDerivAt_const τ (s n)

/-- Variant of `isAmplitudeSystem_static_iff_genEq1Residual` assuming `sin(k a + δ) = 0` and
`0 < cos(k a + δ)` (which forces `cos(k a + δ) = 1`). -/
theorem isAmplitudeSystem_static_iff_genEq1Residual_of_sin_eq_zero
    (p : ChiralHelimagnetParams) {k ω : ℝ}
    (hsin : Real.sin (k * p.a + p.delta) = 0)
    (hcos_pos : 0 < Real.cos (k * p.a + p.delta)) (s : ℤ → ℝ) :
    IsAmplitudeSystem p k ω (fun n _ ↦ s n) ↔
      ∀ n : ℤ, genEq1Residual p (p.effectiveFreq ω) (s (n - 1)) (s n) (s (n + 1)) = 0 := by
  have hcos : Real.cos (k * p.a + p.delta) = 1 := by
    have hpyth := Real.cos_sq_add_sin_sq (k * p.a + p.delta)
    rw [hsin] at hpyth
    nlinarith
  exact isAmplitudeSystem_static_iff_genEq1Residual p hcos s

/-- Deduces `genEq1Residual = 0` everywhere from a static-amplitude solution of `IsAmplitudeSystem`
having a nonzero local spin gradient at some site `n₀` (via `static_amplitude_wavevector`, giving
`sin(k a + δ) = 0`) and `0 < cos(k a + δ)`. -/
theorem static_genEq1Residual_of_isAmplitudeSystem (p : ChiralHelimagnetParams) {k ω : ℝ}
    {s : ℤ → ℝ} (hsys : IsAmplitudeSystem p k ω (fun n _ ↦ s n))
    {n₀ : ℤ} (hgrad : √(1 - s n₀ ^ 2) * (s (n₀ - 1) - s (n₀ + 1)) ≠ 0)
    (hcos_pos : 0 < Real.cos (k * p.a + p.delta)) (n : ℤ) :
    genEq1Residual p (p.effectiveFreq ω) (s (n - 1)) (s n) (s (n + 1)) = 0 := by
  have hsin := static_amplitude_wavevector p hsys hgrad
  exact (isAmplitudeSystem_static_iff_genEq1Residual_of_sin_eq_zero p hsin hcos_pos s).mp hsys n

/-- Specialization of `isAmplitudeSystem_static_iff_genEq1Residual` to the spiral wavevector
`k * p.a = -p.delta`. -/
theorem isAmplitudeSystem_static_neg_delta_iff (p : ChiralHelimagnetParams) {k ω : ℝ}
    (hk : k * p.a = -p.delta) (s : ℤ → ℝ) :
    IsAmplitudeSystem p k ω (fun n _ ↦ s n) ↔
      ∀ n : ℤ, genEq1Residual p (p.effectiveFreq ω) (s (n - 1)) (s n) (s (n + 1)) = 0 := by
  have hcos : Real.cos (k * p.a + p.delta) = 1 := by rw [hk, neg_add_cancel, Real.cos_zero]
  exact isAmplitudeSystem_static_iff_genEq1Residual p hcos s

private lemma tendsto_secondDiff_quot {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ (ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2)
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ x)) := by
  have hdiff0 : Differentiable ℝ ψ := hψ.differentiable (by decide)
  have hdiff1 : Differentiable ℝ (deriv ψ) := hψ.differentiable_deriv_two
  have hd2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ x) x := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (hdiff1 x).hasDerivAt
  let f : ℝ → ℝ := fun t ↦ ψ (x + t) + ψ (x - t) - 2 * ψ x
  let f' : ℝ → ℝ := fun t ↦ deriv ψ (x + t) - deriv ψ (x - t)
  let g : ℝ → ℝ := fun t ↦ t ^ 2
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (f' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ ψ (x + s)) (deriv ψ (x + t)) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := by
        simpa using (hasDerivAt_id t).const_add x
      exact ((hdiff0 (x + t)).hasDerivAt.comp t hp).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun s : ℝ ↦ ψ (x - s)) (-deriv ψ (x - t)) t := by
      have hm : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
        simpa using ((hasDerivAt_id t).const_sub x).congr_deriv (by ring)
      exact ((hdiff0 (x - t)).hasDerivAt.comp t hm).congr_deriv (by ring)
    simpa [f, f', sub_eq_add_neg] using (h1.add h2).sub_const (2 * ψ x)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (2 * t) t := fun t ↦ by
    simpa [g] using hasDerivAt_pow 2 t
  have hf'_deriv0 : HasDerivAt f' (2 * iteratedDeriv 2 ψ x) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ deriv ψ (x + t)) (iteratedDeriv 2 ψ x) 0 := by
      have hp : HasDerivAt (fun t : ℝ ↦ x + t) 1 0 := by
        simpa using (hasDerivAt_id 0).const_add x
      have hd2p : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ x) (x + 0) := by simpa using hd2
      exact (hd2p.comp 0 hp).congr_deriv (mul_one _)
    have h2 : HasDerivAt (fun t : ℝ ↦ deriv ψ (x - t)) (-iteratedDeriv 2 ψ x) 0 := by
      have hm : HasDerivAt (fun t : ℝ ↦ x - t) (-1) 0 := by
        simpa using ((hasDerivAt_id 0).const_sub x).congr_deriv (by ring)
      have hd2m : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ x) (x - 0) := by simpa using hd2
      exact (hd2m.comp 0 hm).congr_deriv (by ring)
    exact (h1.sub h2).congr_deriv (by ring)
  have hf'_lim :
      Tendsto (fun c : ℝ ↦ f' c / (2 * c)) (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ x)) := by
    have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hf'_deriv0
    have hdiv := hslope.div_const 2
    rw [mul_div_cancel_left₀ _ two_ne_zero] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with c _hc
    dsimp [f']
    simp only [zero_add, add_zero, sub_zero, sub_self]
    ring
  rw [Metric.tendsto_nhdsWithin_nhds] at hf'_lim ⊢
  intro η hη
  obtain ⟨r, hr_pos, hr⟩ := hf'_lim η hη
  refine ⟨r, hr_pos, fun {ε} hε_ne hε_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε_dist
  have habs_pos : 0 < |ε| := abs_pos.mpr hε_ne
  have hf_cont : ContinuousOn f (Set.Icc 0 |ε|) :=
    fun t _ ↦ (hf_deriv t).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn g (Set.Icc 0 |ε|) :=
    fun t _ ↦ (hg_deriv t).continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' habs_pos
    hf_cont (fun t _ ↦ hf_deriv t) g (fun t ↦ 2 * t) hg_cont (fun t _ ↦ hg_deriv t)
  have hc_pos : 0 < c := hc_mem.1
  have hc_lt : c < |ε| := hc_mem.2
  have hf_even : f |ε| = f ε := by
    rcases le_total 0 ε with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      dsimp [f]
      ring_nf
  have hg_even : g |ε| = ε ^ 2 := by simp [g, sq_abs]
  have hf0 : f 0 = 0 := by simp [f]; ring
  have hg0 : g 0 = 0 := by simp [g]
  rw [hf_even, hg_even, hf0, hg0, sub_zero, sub_zero] at hc_eq
  have hquot : f ε / ε ^ 2 = f' c / (2 * c) := by
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε_ne
    have h2c : 2 * c ≠ 0 := mul_ne_zero two_ne_zero hc_pos.ne'
    rw [div_eq_div_iff hε2 h2c]
    linarith [hc_eq]
  rw [show (ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2 = f ε / ε ^ 2 from rfl, hquot]
  refine hr hc_pos.ne' ?_
  rw [Real.dist_eq, sub_zero, abs_of_pos hc_pos]
  exact hc_lt.trans hε_dist

private noncomputable def sqrtRem (u : ℝ) : ℝ := √(1 - u) - (1 - u / 2)

private lemma abs_sqrtRem_le {u : ℝ} (hu : |u| ≤ 1 / 2) : |sqrtRem u| ≤ u ^ 2 / 3 := by
  have h1 : -1 / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have h2 : u ≤ 1 / 2 := (abs_le.mp hu).2
  have h1u : 1 / 2 ≤ 1 - u := by linarith
  have hlin : 3 / 4 ≤ 1 - u / 2 := by linarith
  let S : ℝ := √(1 - u) + (1 - u / 2)
  have hS : 3 / 4 ≤ S := by
    have hsq : 0 ≤ √(1 - u) := Real.sqrt_nonneg _
    dsimp [S]
    linarith
  have hS_pos : 0 < S := by linarith
  have hprod : S * sqrtRem u = -(u ^ 2 / 4) := by
    dsimp [S, sqrtRem]
    have hsq : √(1 - u) ^ 2 = 1 - u := Real.sq_sqrt (by linarith)
    calc
      (√(1 - u) + (1 - u / 2)) * (√(1 - u) - (1 - u / 2))
        = √(1 - u) ^ 2 - (1 - u / 2) ^ 2 := by ring
      _ = (1 - u) - (1 - u / 2) ^ 2 := by rw [hsq]
      _ = -(u ^ 2 / 4) := by ring
  have hrem_eq : sqrtRem u = -(u ^ 2 / (4 * S)) := by
    have hne : S ≠ 0 := hS_pos.ne'
    have h1' : S * sqrtRem u = S * (-(u ^ 2 / (4 * S))) := by
      rw [hprod]
      field_simp [hne]
    exact mul_left_cancel₀ hne h1'
  rw [hrem_eq, abs_neg, abs_of_nonneg (div_nonneg (sq_nonneg u) (by linarith))]
  exact div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)

private lemma tendsto_sqrtRem_div_sq {φ : ℝ → ℝ} (hφ : ContinuousAt φ 0) :
    Tendsto (fun ε : ℝ ↦ sqrtRem ((ε * φ ε) ^ 2) / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
  have hu0 : Tendsto (fun ε : ℝ ↦ (ε * φ ε) ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun ε : ℝ ↦ (ε * φ ε) ^ 2) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ε * φ ε) (𝓝 0) (𝓝 (0 * φ 0)) :=
        continuousAt_id.tendsto.mul hφ.tendsto
      simpa using h1.pow 2
    exact ht.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hev_half : ∀ᶠ ε in 𝓝[≠] 0, |(ε * φ ε) ^ 2| ≤ 1 / 2 :=
    (Metric.tendsto_nhds.mp hu0) (1 / 2) (by norm_num) |>.mono fun ε hε ↦ by
      rw [Real.dist_eq, sub_zero] at hε
      exact hε.le
  have hbound : Tendsto (fun ε : ℝ ↦ ε ^ 2 * φ ε ^ 4 / 3) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun ε : ℝ ↦ ε ^ 2 * φ ε ^ 4 / 3) (𝓝 0) (𝓝 0) := by
      simpa using (((continuousAt_id.pow 2).mul (hφ.pow 4)).div_const 3).tendsto
    exact ht.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hsq : Tendsto (fun ε : ℝ ↦ |sqrtRem ((ε * φ ε) ^ 2)| / ε ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ div_nonneg (abs_nonneg _) (sq_nonneg _))
      ?_ hbound
    filter_upwards [hev_half, self_mem_nhdsWithin] with ε hhalf hne
    have hε2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hne
    calc
      |sqrtRem ((ε * φ ε) ^ 2)| / ε ^ 2
        ≤ ((ε * φ ε) ^ 2) ^ 2 / 3 / ε ^ 2 :=
            div_le_div_of_nonneg_right (abs_sqrtRem_le hhalf) (sq_nonneg ε)
      _ = ε ^ 2 * φ ε ^ 4 / 3 := by field_simp [hε2]
  refine hsq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hne
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_ne_zero hne)]

private lemma appendixA_higher_order_terms (p : ChiralHelimagnetParams) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (x : ℝ) :
    Tendsto (fun ε : ℝ ↦ ((ψ (x + ε) ^ 2 + ψ (x - ε) ^ 2 - 2 * ψ x ^ 2) / (2 * p.W)) * ψ x)
        (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦
        (ε ^ 2 / 2) * ψ x ^ 2 * ((ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2))
        (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ ψ x * (sqrtRem ((ε * ψ (x + ε)) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ ψ x * (sqrtRem ((ε * ψ (x - ε)) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ 2 * p.B * ψ x * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ (ψ (x - ε) + ψ (x + ε)) * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2))
        (𝓝[≠] 0) (𝓝 0) := by
  have hcont_ψ : Continuous ψ := hψ.continuous
  have hD2 := tendsto_secondDiff_quot hψ x
  have hp_cont : ContinuousAt (fun ε : ℝ ↦ ψ (x + ε)) 0 :=
    (hcont_ψ.comp (continuous_const.add continuous_id)).continuousAt
  have hm_cont : ContinuousAt (fun ε : ℝ ↦ ψ (x - ε)) 0 :=
    (hcont_ψ.comp (continuous_const.sub continuous_id)).continuousAt
  have h0_cont : ContinuousAt (fun _ : ℝ ↦ ψ x) 0 := continuousAt_const
  have hRp := tendsto_sqrtRem_div_sq hp_cont
  have hRm := tendsto_sqrtRem_div_sq hm_cont
  have hR0 := tendsto_sqrtRem_div_sq h0_cont
  have h_quad :
      Tendsto (fun ε : ℝ ↦ ((ψ (x + ε) ^ 2 + ψ (x - ε) ^ 2 - 2 * ψ x ^ 2) / (2 * p.W)) * ψ x)
        (𝓝[≠] 0) (𝓝 0) := by
    have ht :
        Tendsto (fun ε : ℝ ↦ ((ψ (x + ε) ^ 2 + ψ (x - ε) ^ 2 - 2 * ψ x ^ 2) / (2 * p.W)) * ψ x)
          (𝓝 0) (𝓝 0) := by
      have hsum :
          Tendsto (fun ε : ℝ ↦ ψ (x + ε) ^ 2 + ψ (x - ε) ^ 2) (𝓝 0)
            (𝓝 (ψ (x + 0) ^ 2 + ψ (x - 0) ^ 2)) :=
        (hp_cont.tendsto.pow 2).add (hm_cont.tendsto.pow 2)
      have hsub :
          Tendsto (fun ε : ℝ ↦ ψ (x + ε) ^ 2 + ψ (x - ε) ^ 2 - 2 * ψ x ^ 2) (𝓝 0) (𝓝 0) := by
        have h0 : ψ (x + 0) ^ 2 + ψ (x - 0) ^ 2 - 2 * ψ x ^ 2 = 0 := by
          simp only [add_zero, sub_zero]; ring
        have hsub' := hsum.sub_const (2 * ψ x ^ 2)
        rwa [h0] at hsub'
      simpa using (hsub.div_const (2 * p.W)).mul_const (ψ x)
    exact ht.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have h_err5 :
      Tendsto (fun ε : ℝ ↦ (ε ^ 2 / 2) * ψ x ^ 2 *
          ((ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2)) (𝓝[≠] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun ε : ℝ ↦ (ε ^ 2 / 2) * ψ x ^ 2) (𝓝[≠] 0) (𝓝 0) := by
      have ht : Tendsto (fun ε : ℝ ↦ (ε ^ 2 / 2) * ψ x ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using
          (((continuousAt_id (x := (0 : ℝ))).tendsto.pow 2).div_const 2).mul_const (ψ x ^ 2)
      exact ht.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
    simpa using ht1.mul hD2
  have h_rem_p :
      Tendsto (fun ε : ℝ ↦ ψ x * (sqrtRem ((ε * ψ (x + ε)) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hRp.const_mul (ψ x)).div_const p.W
  have h_rem_m :
      Tendsto (fun ε : ℝ ↦ ψ x * (sqrtRem ((ε * ψ (x - ε)) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hRm.const_mul (ψ x)).div_const p.W
  have h_rem_0 :
      Tendsto (fun ε : ℝ ↦ 2 * p.B * ψ x * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) := by
    simpa using (hR0.const_mul (2 * p.B * ψ x)).div_const p.W
  have h_rem_0m :
      Tendsto (fun ε : ℝ ↦ (ψ (x - ε) + ψ (x + ε)) * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2))
        (𝓝[≠] 0) (𝓝 0) := by
    have hsum : Tendsto (fun ε : ℝ ↦ ψ (x - ε) + ψ (x + ε)) (𝓝[≠] 0) (𝓝 (2 * ψ x)) := by
      have heq : ψ (x - 0) + ψ (x + 0) = 2 * ψ x := by
        simp only [sub_zero, add_zero]; ring
      rw [← heq]
      exact (hm_cont.add hp_cont).tendsto.mono_left nhdsWithin_le_nhds
    simpa using hsum.mul hR0
  exact ⟨h_quad, h_err5, h_rem_p, h_rem_m, h_rem_0, h_rem_0m⟩

/-- **Appendix A upper band-edge continuum limit** (`DarkBreathers.tex:476-492`): for any
twice-continuously differentiable envelope `ψ : ℝ → ℝ`, substituting `sₙ = (-1)^n ε ψ(x)`,
`sₙ±₁ = -(-1)^n ε ψ(x ± ε)`, and `Ω = Ω(π) + W ε² α` into `genEq1Residual` and scaling by
`-(W ε³)⁻¹` yields the cubic Duffing differential expression `ψ''(x) - α ψ(x) + β ψ(x)³`
as `ε → 0`. -/
theorem appendixA_top_limit (p : ChiralHelimagnetParams) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x α : ℝ) :
    let Ω : ℝ → ℝ := fun ε ↦ p.omegaTop + p.W * ε ^ 2 * α
    Tendsto
      (fun ε : ℝ ↦
        -(genEq1Residual p (Ω ε) (-ε * ψ (x - ε)) (ε * ψ x) (-ε * ψ (x + ε))) / (p.W * ε ^ 3))
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ x - α * ψ x + (p.topCoeffs 0).2 * ψ x ^ 3)) := by
  intro Ω
  have hD2 := tendsto_secondDiff_quot hψ x
  obtain ⟨h_quad, h_err5, h_rem_p, h_rem_m, h_rem_0, h_rem_0m⟩ :=
    appendixA_higher_order_terms p hψ x
  have htop2 : (p.topCoeffs 0).2 = -((1 - p.B + p.W) / p.W) := by
    rw [ChiralHelimagnetParams.topCoeffs_eq, ChiralHelimagnetParams.omegaTop_def]
    have hW : p.W ≠ 0 := p.W_pos.ne'
    field_simp [hW]
  have h_rem_p' :
      Tendsto (fun ε : ℝ ↦ ψ x * (sqrtRem ((-ε * ψ (x + ε)) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) := by
    simpa [neg_mul, neg_sq] using h_rem_p
  have h_rem_m' :
      Tendsto (fun ε : ℝ ↦ ψ x * (sqrtRem ((-ε * ψ (x - ε)) ^ 2) / ε ^ 2) / p.W)
        (𝓝[≠] 0) (𝓝 0) := by
    simpa [neg_mul, neg_sq] using h_rem_m
  have hlim :
      Tendsto (fun ε : ℝ ↦
        (ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2 - α * ψ x + (p.topCoeffs 0).2 * ψ x ^ 3 -
          ((ψ (x + ε) ^ 2 + ψ (x - ε) ^ 2 - 2 * ψ x ^ 2) / (2 * p.W)) * ψ x -
          (ε ^ 2 / 2) * ψ x ^ 2 * ((ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2) +
          ψ x * (sqrtRem ((-ε * ψ (x + ε)) ^ 2) / ε ^ 2) / p.W +
          ψ x * (sqrtRem ((-ε * ψ (x - ε)) ^ 2) / ε ^ 2) / p.W -
          2 * p.B * ψ x * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2) / p.W +
          (ψ (x - ε) + ψ (x + ε)) * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2))
        (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ x - α * ψ x + (p.topCoeffs 0).2 * ψ x ^ 3)) := by
    simpa using (((((((hD2.sub_const (α * ψ x)).add_const ((p.topCoeffs 0).2 * ψ x ^ 3)).sub
      h_quad).sub h_err5).add h_rem_p').add h_rem_m').sub h_rem_0).add h_rem_0m
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hne
  have hW : p.W ≠ 0 := p.W_pos.ne'
  have hε : ε ≠ 0 := hne
  have hsp : √(1 - (-ε * ψ (x + ε)) ^ 2) =
      1 - (-ε * ψ (x + ε)) ^ 2 / 2 + sqrtRem ((-ε * ψ (x + ε)) ^ 2) := by
    dsimp [sqrtRem]; ring
  have hsm : √(1 - (-ε * ψ (x - ε)) ^ 2) =
      1 - (-ε * ψ (x - ε)) ^ 2 / 2 + sqrtRem ((-ε * ψ (x - ε)) ^ 2) := by
    dsimp [sqrtRem]; ring
  have hs0 : √(1 - (ε * ψ x) ^ 2) =
      1 - (ε * ψ x) ^ 2 / 2 + sqrtRem ((ε * ψ x) ^ 2) := by
    dsimp [sqrtRem]; ring
  rw [genEq1Residual_def, hsp, hsm, hs0, htop2]
  dsimp only [Ω]
  rw [ChiralHelimagnetParams.omegaTop_def]
  field_simp [hW, hε]
  ring

/-- **Appendix A lower band-edge continuum limit** (`DarkBreathers.tex:214-218`): for any
twice-continuously differentiable envelope `ψ : ℝ → ℝ`, substituting `sₙ = ε ψ(x)`,
`sₙ±₁ = ε ψ(x ± ε)`, and `Ω = Ω(0) - W ε² α` into `genEq1Residual` and scaling by `(W ε³)⁻¹`
yields `ψ''(x) - α ψ(x) + β ψ(x)³` with `(p.botCoeffs 0).2 = Ω(0) / (2 W)`. -/
theorem appendixA_bot_limit (p : ChiralHelimagnetParams) {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (x α : ℝ) :
    let Ω : ℝ → ℝ := fun ε ↦ p.omegaBot - p.W * ε ^ 2 * α
    Tendsto
      (fun ε : ℝ ↦
        genEq1Residual p (Ω ε) (ε * ψ (x - ε)) (ε * ψ x) (ε * ψ (x + ε)) / (p.W * ε ^ 3))
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ x - α * ψ x + (p.botCoeffs 0).2 * ψ x ^ 3)) := by
  intro Ω
  have hD2 := tendsto_secondDiff_quot hψ x
  obtain ⟨h_quad, h_err5, h_rem_p, h_rem_m, h_rem_0, h_rem_0m⟩ :=
    appendixA_higher_order_terms p hψ x
  have hbot2 : (p.botCoeffs 0).2 = (1 - p.B - p.W) / p.W := by
    rw [ChiralHelimagnetParams.botCoeffs_eq, ChiralHelimagnetParams.omegaBot_def]
    have hW : p.W ≠ 0 := p.W_pos.ne'
    field_simp [hW]
  have hlim :
      Tendsto (fun ε : ℝ ↦
        (ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2 - α * ψ x + (p.botCoeffs 0).2 * ψ x ^ 3 +
          ((ψ (x + ε) ^ 2 + ψ (x - ε) ^ 2 - 2 * ψ x ^ 2) / (2 * p.W)) * ψ x -
          (ε ^ 2 / 2) * ψ x ^ 2 * ((ψ (x + ε) + ψ (x - ε) - 2 * ψ x) / ε ^ 2) -
          ψ x * (sqrtRem ((ε * ψ (x + ε)) ^ 2) / ε ^ 2) / p.W -
          ψ x * (sqrtRem ((ε * ψ (x - ε)) ^ 2) / ε ^ 2) / p.W +
          2 * p.B * ψ x * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2) / p.W +
          (ψ (x - ε) + ψ (x + ε)) * (sqrtRem ((ε * ψ x) ^ 2) / ε ^ 2))
        (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 ψ x - α * ψ x + (p.botCoeffs 0).2 * ψ x ^ 3)) := by
    simpa using (((((((hD2.sub_const (α * ψ x)).add_const ((p.botCoeffs 0).2 * ψ x ^ 3)).add
      h_quad).sub h_err5).sub h_rem_p).sub h_rem_m).add h_rem_0).add h_rem_0m
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hne
  have hW : p.W ≠ 0 := p.W_pos.ne'
  have hε : ε ≠ 0 := hne
  have hsp : √(1 - (ε * ψ (x + ε)) ^ 2) =
      1 - (ε * ψ (x + ε)) ^ 2 / 2 + sqrtRem ((ε * ψ (x + ε)) ^ 2) := by
    dsimp [sqrtRem]; ring
  have hsm : √(1 - (ε * ψ (x - ε)) ^ 2) =
      1 - (ε * ψ (x - ε)) ^ 2 / 2 + sqrtRem ((ε * ψ (x - ε)) ^ 2) := by
    dsimp [sqrtRem]; ring
  have hs0 : √(1 - (ε * ψ x) ^ 2) =
      1 - (ε * ψ x) ^ 2 / 2 + sqrtRem ((ε * ψ x) ^ 2) := by
    dsimp [sqrtRem]; ring
  rw [genEq1Residual_def, hsp, hsm, hs0, hbot2]
  dsimp only [Ω]
  rw [ChiralHelimagnetParams.omegaBot_def]
  field_simp [hW, hε]
  ring

/-! ### Phase Portrait Classification (Fig. 13) -/

/-- The zero constant profile `ψ ≡ 0` solves the cubic Duffing equation for all `(α, β)`. -/
theorem solvesDuffing_zero (α β : ℝ) : SolvesDuffing α β (fun _ ↦ 0) := by
  refine solvesDuffing_of_hasDerivAt (ψ' := fun _ ↦ 0) (fun z ↦ hasDerivAt_const z 0)
    (fun z ↦ ?_)
  simpa using hasDerivAt_const z (0 : ℝ)

/-- The Duffing first integral at the trivial equilibrium `ψ ≡ 0` vanishes. -/
theorem duffingFirstIntegral_at_zero (α β z : ℝ) :
    duffingFirstIntegral α β (fun _ ↦ 0) z = 0 := by
  rw [duffingFirstIntegral_def]
  simp

private lemma solvesDuffing_const_of_sq {α β c : ℝ} (hβ : β ≠ 0) (hc : c ^ 2 = α / β)
    (z : ℝ) :
    SolvesDuffing α β (fun _ ↦ c) ∧
      duffingFirstIntegral α β (fun _ ↦ c) z = -(α ^ 2 / (2 * β)) := by
  have hsol : SolvesDuffing α β (fun _ ↦ c) := by
    refine solvesDuffing_of_hasDerivAt (ψ' := fun _ ↦ 0) (fun w ↦ hasDerivAt_const w c)
      (fun w ↦ ?_)
    have hid : α * c - β * c ^ 3 = 0 := by
      calc
        α * c - β * c ^ 3 = c * (α - β * c ^ 2) := by ring
        _ = c * (α - β * (α / β)) := by rw [hc]
        _ = 0 := by field_simp [hβ]; ring
    rw [hid]
    exact hasDerivAt_const w 0
  have hint : duffingFirstIntegral α β (fun _ ↦ c) z = -(α ^ 2 / (2 * β)) := by
    have hd : deriv (fun _ : ℝ ↦ c) z = 0 := (hasDerivAt_const z c).deriv
    rw [duffingFirstIntegral_def, hd]
    calc
      0 ^ 2 - α * c ^ 2 + β / 2 * c ^ 4 = -(α * c ^ 2) + β / 2 * (c ^ 2) ^ 2 := by ring
      _ = -(α * (α / β)) + β / 2 * (α / β) ^ 2 := by rw [hc]
      _ = -(α ^ 2 / (2 * β)) := by field_simp [hβ]; ring
  exact ⟨hsol, hint⟩

/-- When `α * β > 0` (covering both the bright regime `α > 0, β > 0` and the dark regime
`α < 0, β < 0`), the nontrivial equilibrium branches `ψ ≡ ±√(α / β)` solve `SolvesDuffing α β`
and have first integral `-α² / (2 β)` (Fig. 13). -/
theorem duffingFirstIntegral_at_nontrivial_equilibrium {α β : ℝ} (hαβ : 0 < α * β) (z : ℝ) :
    (SolvesDuffing α β (fun _ ↦ √(α / β)) ∧
        duffingFirstIntegral α β (fun _ ↦ √(α / β)) z = -(α ^ 2 / (2 * β))) ∧
      (SolvesDuffing α β (fun _ ↦ -√(α / β)) ∧
        duffingFirstIntegral α β (fun _ ↦ -√(α / β)) z = -(α ^ 2 / (2 * β))) := by
  have hβ_ne : β ≠ 0 := fun h0 ↦ by simp [h0] at hαβ
  have hdiv : 0 ≤ α / β := by
    rw [div_eq_mul_inv]
    have := mul_pos hαβ (inv_pos.mpr (sq_pos_of_ne_zero hβ_ne))
    nlinarith [show α * β * (β ^ 2)⁻¹ = α * β⁻¹ by field_simp [hβ_ne]]
  have hsq_pos : (√(α / β)) ^ 2 = α / β := Real.sq_sqrt hdiv
  have hsq_neg : (-√(α / β)) ^ 2 = α / β := by rw [neg_sq]; exact hsq_pos
  exact ⟨solvesDuffing_const_of_sq hβ_ne hsq_pos z, solvesDuffing_const_of_sq hβ_ne hsq_neg z⟩

/-- **Bright Duffing phase portrait summary** (`α > 0`, `β > 0`, Fig. 13a): trajectories of
first integral `c > 0` are realized by `brightLatticeOne`, the homoclinic separatrix `c = 0` by
`singleBrightBreather` (matching the saddle at `0`), and closed orbits around `(±√(α/β), 0)` with
`-α² / (2 β) < c < 0` by `brightLatticeTwo`. -/
theorem duffing_phase_portrait_bright {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (z0 z : ℝ) :
    duffingFirstIntegral α β (fun _ ↦ 0) z = 0 ∧
      (SolvesDuffing α β (fun _ ↦ √(α / β)) ∧
        duffingFirstIntegral α β (fun _ ↦ √(α / β)) z = -(α ^ 2 / (2 * β))) ∧
      (SolvesDuffing α β (singleBrightBreather α β z0) ∧
        duffingFirstIntegral α β (singleBrightBreather α β z0) z = 0) ∧
      (∀ c > 0, SolvesDuffing α β (brightLatticeOne α β c z0) ∧
        duffingFirstIntegral α β (brightLatticeOne α β c z0) z = c) ∧
      (∀ c, -(α ^ 2 / (2 * β)) < c → c < 0 →
        SolvesDuffing α β (brightLatticeTwo α β c z0) ∧
          duffingFirstIntegral α β (brightLatticeTwo α β c z0) z = c) := by
  refine ⟨duffingFirstIntegral_at_zero α β z,
    (duffingFirstIntegral_at_nontrivial_equilibrium (mul_pos hα hβ) z).1,
    ⟨solvesDuffing_singleBrightBreather hα hβ z0,
      duffingFirstIntegral_singleBrightBreather hα hβ z0 z⟩,
    fun c hc ↦ ⟨solvesDuffing_brightLatticeOne hα hβ hc z0,
      duffingFirstIntegral_brightLatticeOne hα hβ hc z0 z⟩,
    fun c hc_lo hc_hi ↦ ⟨solvesDuffing_brightLatticeTwo hα hβ hc_lo hc_hi z0,
      duffingFirstIntegral_brightLatticeTwo hα hβ hc_lo hc_hi z0 z⟩⟩

/-- **Dark Duffing phase portrait summary** (`α < 0`, `β < 0`, Fig. 13b): periodic closed
orbits around `(0, 0)` with `0 < c < -α² / (2 β)` are realized by `darkLattice`, the heteroclinic
separatrix `c = -α² / (2 β)` by `singleDarkBreather` (matching the saddles `±√(α/β)`), and no
global solution on `ℝ` has `c < 0`. -/
theorem duffing_phase_portrait_dark {α β : ℝ} (hα : α < 0) (hβ : β < 0) (z0 z : ℝ) :
    duffingFirstIntegral α β (fun _ ↦ 0) z = 0 ∧
      (SolvesDuffing α β (fun _ ↦ √(α / β)) ∧
        duffingFirstIntegral α β (fun _ ↦ √(α / β)) z = -(α ^ 2 / (2 * β))) ∧
      (SolvesDuffing α β (singleDarkBreather α β z0) ∧
        duffingFirstIntegral α β (singleDarkBreather α β z0) z = -(α ^ 2 / (2 * β))) ∧
      (∀ c, 0 < c → c < -(α ^ 2 / (2 * β)) →
        SolvesDuffing α β (darkLattice α β c z0) ∧
          duffingFirstIntegral α β (darkLattice α β c z0) z = c) ∧
      (∀ ψ : ℝ → ℝ, SolvesDuffing α β ψ → 0 ≤ duffingFirstIntegral α β ψ z) := by
  refine ⟨duffingFirstIntegral_at_zero α β z,
    (duffingFirstIntegral_at_nontrivial_equilibrium (mul_pos_of_neg_of_neg hα hβ) z).1,
    ⟨solvesDuffing_singleDarkBreather hα hβ z0,
      duffingFirstIntegral_singleDarkBreather hα hβ z0 z⟩,
    fun c hc_lo hc_hi ↦ ⟨solvesDuffing_darkLattice hα hβ hc_lo hc_hi z0,
      duffingFirstIntegral_darkLattice hα hβ hc_lo hc_hi z0 z⟩,
    fun ψ hψ ↦ duffingFirstIntegral_nonneg_of_solvesDuffing hα hβ hψ z⟩

/-! ### Four-Regime Parameter Classification and Amplitude Cutoffs (Figs. 1–4) -/

/-- Upper-band bright regime criterion (`α > 0, β > 0`) in terms of dimensionless `Ω`. -/
theorem topBright_params_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    0 < (p.topCoeffsOfFreq Ω).1 ∧ 0 < (p.topCoeffsOfFreq Ω).2 ↔
      p.omegaTop < Ω ∧ 1 + p.W < p.B := by
  rw [ChiralHelimagnetParams.topCoeffsOfFreq_def]
  have hW : 0 < p.W := p.W_pos
  have h1 : 0 < (Ω - p.omegaTop) / p.W ↔ p.omegaTop < Ω := by
    rw [div_pos_iff_of_pos_right hW, sub_pos]
  have h2 : 0 < -(p.omegaTop / (2 * p.W)) ↔ 1 + p.W < p.B := by
    rw [neg_pos, div_lt_iff₀ (mul_pos two_pos hW), zero_mul,
      ChiralHelimagnetParams.omegaTop_def]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

/-- Upper-band bright regime criterion (`α > 0, β > 0`) in terms of physical frequency `ω`. -/
theorem topBright_params_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    0 < (p.topCoeffs ω).1 ∧ 0 < (p.topCoeffs ω).2 ↔
      p.omegaTop < p.effectiveFreq ω ∧ 1 + p.W < p.B :=
  topBright_params_ofFreq_iff p (p.effectiveFreq ω)

/-- Upper-band bright amplitude-smallness cutoff (`2 α < β`, Fig. 1 `Ω_u`) in terms of `Ω`. -/
theorem topBright_cutoff_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    2 * (p.topCoeffsOfFreq Ω).1 < (p.topCoeffsOfFreq Ω).2 ↔
      Ω < (3 / 2 : ℝ) * (1 - p.B + p.W) := by
  rw [ChiralHelimagnetParams.topCoeffsOfFreq_def, ChiralHelimagnetParams.omegaTop_def]
  dsimp only
  have h2W : 0 < 2 * p.W := mul_pos two_pos p.W_pos
  have hne : p.W ≠ 0 := p.W_pos.ne'
  rw [← mul_lt_mul_iff_right₀ h2W]
  have hid1 : 2 * p.W * (2 * ((Ω - (2 - 2 * p.B + 2 * p.W)) / p.W)) =
      4 * Ω - 8 + 8 * p.B - 8 * p.W := by field_simp [hne]; ring
  have hid2 : 2 * p.W * -((2 - 2 * p.B + 2 * p.W) / (2 * p.W)) =
      -2 + 2 * p.B - 2 * p.W := by field_simp [hne]; ring
  rw [hid1, hid2]
  constructor <;> intro h <;> linarith

/-- Upper-band bright amplitude-smallness cutoff (`2 α < β`, Fig. 1 `Ω_u`) in terms of `ω`. -/
theorem topBright_cutoff_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    2 * (p.topCoeffs ω).1 < (p.topCoeffs ω).2 ↔
      p.effectiveFreq ω < (3 / 2 : ℝ) * (1 - p.B + p.W) :=
  topBright_cutoff_ofFreq_iff p (p.effectiveFreq ω)

/-- Upper-band dark regime criterion (`α < 0, β < 0`) in terms of `Ω`. -/
theorem topDark_params_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    (p.topCoeffsOfFreq Ω).1 < 0 ∧ (p.topCoeffsOfFreq Ω).2 < 0 ↔
      Ω < p.omegaTop ∧ p.B < 1 + p.W := by
  rw [ChiralHelimagnetParams.topCoeffsOfFreq_def]
  have hW : 0 < p.W := p.W_pos
  have h1 : (Ω - p.omegaTop) / p.W < 0 ↔ Ω < p.omegaTop := by
    rw [div_lt_iff₀ hW, zero_mul, sub_lt_zero]
  have h2 : -(p.omegaTop / (2 * p.W)) < 0 ↔ p.B < 1 + p.W := by
    rw [neg_lt_zero, div_pos_iff_of_pos_right (mul_pos two_pos hW),
      ChiralHelimagnetParams.omegaTop_def]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

/-- Upper-band dark regime criterion (`α < 0, β < 0`) in terms of `ω`. -/
theorem topDark_params_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    (p.topCoeffs ω).1 < 0 ∧ (p.topCoeffs ω).2 < 0 ↔
      p.effectiveFreq ω < p.omegaTop ∧ p.B < 1 + p.W :=
  topDark_params_ofFreq_iff p (p.effectiveFreq ω)

/-- Upper-band dark amplitude-smallness cutoff (`β < α`, Fig. 2 / `\label{Omd}`) in terms of `Ω`. -/
theorem topDark_cutoff_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    (p.topCoeffsOfFreq Ω).2 < (p.topCoeffsOfFreq Ω).1 ↔
      1 - p.B + p.W < Ω := by
  rw [ChiralHelimagnetParams.topCoeffsOfFreq_def, ChiralHelimagnetParams.omegaTop_def]
  dsimp only
  have h2W : 0 < 2 * p.W := mul_pos two_pos p.W_pos
  have hne : p.W ≠ 0 := p.W_pos.ne'
  rw [← mul_lt_mul_iff_right₀ h2W]
  have hid1 : 2 * p.W * -((2 - 2 * p.B + 2 * p.W) / (2 * p.W)) =
      -2 + 2 * p.B - 2 * p.W := by field_simp [hne]; ring
  have hid2 : 2 * p.W * ((Ω - (2 - 2 * p.B + 2 * p.W)) / p.W) =
      2 * Ω - 4 + 4 * p.B - 4 * p.W := by field_simp [hne]; ring
  rw [hid1, hid2]
  constructor <;> intro h <;> linarith

/-- Upper-band dark amplitude-smallness cutoff (`β < α`, Fig. 2 / `\label{Omd}`) in terms of `ω`. -/
theorem topDark_cutoff_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    (p.topCoeffs ω).2 < (p.topCoeffs ω).1 ↔
      1 - p.B + p.W < p.effectiveFreq ω :=
  topDark_cutoff_ofFreq_iff p (p.effectiveFreq ω)

/-- Lower-band bright regime criterion (`α > 0, β > 0`) in terms of `Ω`. -/
theorem botBright_params_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    0 < (p.botCoeffsOfFreq Ω).1 ∧ 0 < (p.botCoeffsOfFreq Ω).2 ↔
      Ω < p.omegaBot ∧ p.B < 1 - p.W := by
  rw [ChiralHelimagnetParams.botCoeffsOfFreq_def]
  have hW : 0 < p.W := p.W_pos
  have h1 : 0 < (p.omegaBot - Ω) / p.W ↔ Ω < p.omegaBot := by
    rw [div_pos_iff_of_pos_right hW, sub_pos]
  have h2 : 0 < p.omegaBot / (2 * p.W) ↔ p.B < 1 - p.W := by
    rw [div_pos_iff_of_pos_right (mul_pos two_pos hW),
      ChiralHelimagnetParams.omegaBot_def]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

/-- Lower-band bright regime criterion (`α > 0, β > 0`) in terms of `ω`. -/
theorem botBright_params_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    0 < (p.botCoeffs ω).1 ∧ 0 < (p.botCoeffs ω).2 ↔
      p.effectiveFreq ω < p.omegaBot ∧ p.B < 1 - p.W :=
  botBright_params_ofFreq_iff p (p.effectiveFreq ω)

/-- Lower-band bright amplitude-smallness cutoff (`2 α < β`, Fig. 3 `Ω_d`) in terms of `Ω`. -/
theorem botBright_cutoff_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    2 * (p.botCoeffsOfFreq Ω).1 < (p.botCoeffsOfFreq Ω).2 ↔
      (3 / 2 : ℝ) * (1 - p.B - p.W) < Ω := by
  rw [ChiralHelimagnetParams.botCoeffsOfFreq_def, ChiralHelimagnetParams.omegaBot_def]
  dsimp only
  have h2W : 0 < 2 * p.W := mul_pos two_pos p.W_pos
  have hne : p.W ≠ 0 := p.W_pos.ne'
  rw [← mul_lt_mul_iff_right₀ h2W]
  have hid1 : 2 * p.W * (2 * ((2 - 2 * p.B - 2 * p.W - Ω) / p.W)) =
      8 - 8 * p.B - 8 * p.W - 4 * Ω := by field_simp [hne]; ring
  have hid2 : 2 * p.W * ((2 - 2 * p.B - 2 * p.W) / (2 * p.W)) =
      2 - 2 * p.B - 2 * p.W := by field_simp [hne]
  rw [hid1, hid2]
  constructor <;> intro h <;> linarith

/-- Lower-band bright amplitude-smallness cutoff (`2 α < β`, Fig. 3 `Ω_d`) in terms of `ω`. -/
theorem botBright_cutoff_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    2 * (p.botCoeffs ω).1 < (p.botCoeffs ω).2 ↔
      (3 / 2 : ℝ) * (1 - p.B - p.W) < p.effectiveFreq ω :=
  botBright_cutoff_ofFreq_iff p (p.effectiveFreq ω)

/-- Lower-band dark regime criterion (`α < 0, β < 0`) in terms of `Ω`. -/
theorem botDark_params_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    (p.botCoeffsOfFreq Ω).1 < 0 ∧ (p.botCoeffsOfFreq Ω).2 < 0 ↔
      p.omegaBot < Ω ∧ 1 - p.W < p.B := by
  rw [ChiralHelimagnetParams.botCoeffsOfFreq_def]
  have hW : 0 < p.W := p.W_pos
  have h1 : (p.omegaBot - Ω) / p.W < 0 ↔ p.omegaBot < Ω := by
    rw [div_lt_iff₀ hW, zero_mul, sub_lt_zero]
  have h2 : p.omegaBot / (2 * p.W) < 0 ↔ 1 - p.W < p.B := by
    rw [div_lt_iff₀ (mul_pos two_pos hW), zero_mul,
      ChiralHelimagnetParams.omegaBot_def]
    constructor <;> intro h <;> linarith
  exact and_congr h1 h2

/-- Lower-band dark regime criterion (`α < 0, β < 0`) in terms of `ω`. -/
theorem botDark_params_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    (p.botCoeffs ω).1 < 0 ∧ (p.botCoeffs ω).2 < 0 ↔
      p.omegaBot < p.effectiveFreq ω ∧ 1 - p.W < p.B :=
  botDark_params_ofFreq_iff p (p.effectiveFreq ω)

/-- Lower-band dark amplitude-smallness cutoff (`β < α`, Fig. 4 / Fig. 12 `Ω_u`) in terms of
`Ω`. -/
theorem botDark_cutoff_ofFreq_iff (p : ChiralHelimagnetParams) (Ω : ℝ) :
    (p.botCoeffsOfFreq Ω).2 < (p.botCoeffsOfFreq Ω).1 ↔
      Ω < 1 - p.B - p.W := by
  rw [ChiralHelimagnetParams.botCoeffsOfFreq_def, ChiralHelimagnetParams.omegaBot_def]
  dsimp only
  have h2W : 0 < 2 * p.W := mul_pos two_pos p.W_pos
  have hne : p.W ≠ 0 := p.W_pos.ne'
  rw [← mul_lt_mul_iff_right₀ h2W]
  have hid1 : 2 * p.W * ((2 - 2 * p.B - 2 * p.W) / (2 * p.W)) =
      2 - 2 * p.B - 2 * p.W := by field_simp [hne]
  have hid2 : 2 * p.W * ((2 - 2 * p.B - 2 * p.W - Ω) / p.W) =
      4 - 4 * p.B - 4 * p.W - 2 * Ω := by field_simp [hne]; ring
  rw [hid1, hid2]
  constructor <;> intro h <;> linarith

/-- Lower-band dark amplitude-smallness cutoff (`β < α`, Fig. 4 / Fig. 12 `Ω_u`) in terms of
`ω`. -/
theorem botDark_cutoff_iff (p : ChiralHelimagnetParams) (ω : ℝ) :
    (p.botCoeffs ω).2 < (p.botCoeffs ω).1 ↔
      p.effectiveFreq ω < 1 - p.B - p.W :=
  botDark_cutoff_ofFreq_iff p (p.effectiveFreq ω)

/-- In the physical `CrNb₃S₆` parameter regime (`B = 0.15`, `q₀ = 0.16`), neither top-bright
nor bottom-bright breathers can occur at any frequency `ω`. -/
theorem crNb3S6_only_dark_regimes (ω : ℝ) :
    ¬ (0 < (crNb3S6Params.topCoeffs ω).1 ∧ 0 < (crNb3S6Params.topCoeffs ω).2) ∧
      ¬ (0 < (crNb3S6Params.botCoeffs ω).1 ∧ 0 < (crNb3S6Params.botCoeffs ω).2) := by
  have hW : 1 ≤ crNb3S6Params.W := crNb3S6Params.one_le_W
  have hB : crNb3S6Params.B = 3 / 20 := crNb3S6Witness.1
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htb := (topBright_params_iff crNb3S6Params ω).mp h
    linarith
  · have hbb := (botBright_params_iff crNb3S6Params ω).mp h
    linarith

/-- Non-vacuity witness for bottom-dark breather lattices in `CrNb₃S₆` at `Ω = -7 / 25` (`-0.28`):
there exists `ω : ℝ` realizing `Ω = -7 / 25` in the `(α < 0, β < 0, β < α)` regime such that
the half-separatrix `darkLattice` amplitude stays strictly below `1` everywhere on `ℝ`. -/
theorem crNb3S6_botDark_exists :
    ∃ ω : ℝ,
      crNb3S6Params.effectiveFreq ω = -7 / 25 ∧
        (crNb3S6Params.botCoeffs ω).1 < 0 ∧
        (crNb3S6Params.botCoeffs ω).2 < 0 ∧
        (crNb3S6Params.botCoeffs ω).2 < (crNb3S6Params.botCoeffs ω).1 ∧
        let c := -((crNb3S6Params.botCoeffs ω).1 ^ 2 / (2 * (crNb3S6Params.botCoeffs ω).2)) / 2
        0 < c ∧
          c < -((crNb3S6Params.botCoeffs ω).1 ^ 2 / (2 * (crNb3S6Params.botCoeffs ω).2)) ∧
          ∀ z0 z : ℝ,
            |darkLattice (crNb3S6Params.botCoeffs ω).1
              (crNb3S6Params.botCoeffs ω).2 c z0 z| < 1 := by
  obtain ⟨ω, hω⟩ := exists_effectiveFreq crNb3S6Params (-7 / 25)
  have hw := crNb3S6Witness
  have hW : 1 ≤ crNb3S6Params.W := crNb3S6Params.one_le_W
  have hbot : crNb3S6Params.omegaBot < crNb3S6Params.effectiveFreq ω := by linarith [hw.2.2.2.2.1]
  have hB_gt : 1 - crNb3S6Params.W < crNb3S6Params.B := by linarith [hw.1]
  have hcut : crNb3S6Params.effectiveFreq ω < 1 - crNb3S6Params.B - crNb3S6Params.W := by
    linarith [hw.2.2.2.2.2]
  obtain ⟨hα, hβ⟩ := (botDark_params_iff crNb3S6Params ω).mpr ⟨hbot, hB_gt⟩
  have hβα := (botDark_cutoff_iff crNb3S6Params ω).mpr hcut
  set α := (crNb3S6Params.botCoeffs ω).1
  set β := (crNb3S6Params.botCoeffs ω).2
  set c₀ := -(α ^ 2 / (2 * β))
  have hc₀_pos : 0 < c₀ := neg_pos.mpr (div_neg_of_pos_of_neg (sq_pos_of_neg hα) (by linarith))
  have hc_pos : 0 < c₀ / 2 := half_pos hc₀_pos
  have hc_lt : c₀ / 2 < c₀ := half_lt_self hc₀_pos
  refine ⟨ω, hω, hα, hβ, hβα, hc_pos, hc_lt, fun z0 z ↦ ?_⟩
  exact (abs_darkLattice_lt_one_iff hα hβ hc_pos hc_lt z0).mpr (Or.inl hβα) z

/-! ### Sec. III Shooting Recursion, Open Boundary Conditions, and Edge Expansion -/

/-- Left open-chain boundary equation for `(s₁, s₂)` (`DarkBreathers.tex:241-243`). -/
def StaticEdgeLeft (p : ChiralHelimagnetParams) (Ω s1 s2 : ℝ) : Prop :=
  Ω * s1 = -2 * p.B * s1 * √(1 - s1 ^ 2) + s1 * √(1 - s2 ^ 2) - s2 * √(1 - s1 ^ 2) * p.W

theorem staticEdgeLeft_def (p : ChiralHelimagnetParams) (Ω s1 s2 : ℝ) :
    StaticEdgeLeft p Ω s1 s2 =
      (Ω * s1 = -2 * p.B * s1 * √(1 - s1 ^ 2) + s1 * √(1 - s2 ^ 2) -
        s2 * √(1 - s1 ^ 2) * p.W) := by rfl

/-- Interior static discrete amplitude equation `genEq1Residual p Ω sm s0 sp = 0`. -/
def StaticInterior (p : ChiralHelimagnetParams) (Ω sm s0 sp : ℝ) : Prop :=
  genEq1Residual p Ω sm s0 sp = 0

theorem staticInterior_def (p : ChiralHelimagnetParams) (Ω sm s0 sp : ℝ) :
    StaticInterior p Ω sm s0 sp = (genEq1Residual p Ω sm s0 sp = 0) := by rfl

/-- Right open-chain boundary equation for `(s_{L-1}, s_L)` (`\label{Boundary}`,
`DarkBreathers.tex:262-266`). -/
def BoundaryCond (p : ChiralHelimagnetParams) (Ω sLm1 sL : ℝ) : Prop :=
  Ω * sL = -sLm1 * √(1 - sL ^ 2) * p.W + sL * √(1 - sLm1 ^ 2) - 2 * p.B * sL * √(1 - sL ^ 2)

theorem boundaryCond_def (p : ChiralHelimagnetParams) (Ω sLm1 sL : ℝ) :
    BoundaryCond p Ω sLm1 sL =
      (Ω * sL = -sLm1 * √(1 - sL ^ 2) * p.W + sL * √(1 - sLm1 ^ 2) -
        2 * p.B * sL * √(1 - sL ^ 2)) := by rfl

/-- Open-chain spatial reflection symmetry between the left and right edge equations. -/
theorem staticEdgeLeft_iff_boundaryCond (p : ChiralHelimagnetParams) (Ω s1 s2 : ℝ) :
    StaticEdgeLeft p Ω s1 s2 ↔ BoundaryCond p Ω s2 s1 := by
  rw [staticEdgeLeft_def, boundaryCond_def]
  constructor <;> intro h <;> linarith

/-- Repaired auxiliary quantity `Aₙ` in the Sec. III shooting recursion
(`DarkBreathers.tex:254-257`, fixing the misplaced parenthesis inside the square root). -/
noncomputable def shootingA (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) : ℝ :=
  s_prev * √(1 - s_curr ^ 2) * p.W + s_curr * (Ω - √(1 - s_prev ^ 2) + 2 * p.B * √(1 - s_curr ^ 2))

theorem shootingA_def (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) :
    shootingA p Ω s_prev s_curr =
      s_prev * √(1 - s_curr ^ 2) * p.W +
        s_curr * (Ω - √(1 - s_prev ^ 2) + 2 * p.B * √(1 - s_curr ^ 2)) := by rfl

/-- Repaired Eq. (19) shooting recursion step computing `s_{n+1}` from `(s_{n-1}, s_n)`
(`DarkBreathers.tex:250-252`, restoring the factor `sₙ` multiplying the radical). -/
noncomputable def shootingNext (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) : ℝ :=
  let A := shootingA p Ω s_prev s_curr
  (-A * √((1 - s_curr ^ 2) * (1 + p.q0 ^ 2)) +
      s_curr * √(1 + (1 - s_curr ^ 2) * p.q0 ^ 2 - A ^ 2)) /
    (1 + (1 - s_curr ^ 2) * p.q0 ^ 2)

theorem shootingNext_def (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ) :
    shootingNext p Ω s_prev s_curr =
      let A := shootingA p Ω s_prev s_curr
      (-A * √((1 - s_curr ^ 2) * (1 + p.q0 ^ 2)) +
          s_curr * √(1 + (1 - s_curr ^ 2) * p.q0 ^ 2 - A ^ 2)) /
        (1 + (1 - s_curr ^ 2) * p.q0 ^ 2) := by rfl

/-- At a node `s_curr = 0` with `|s_prev| ≤ 1`, the repaired shooting recursion evaluates to
`-s_prev`, preserves the amplitude bound `|s_next| ≤ 1`, and solves `StaticInterior`. -/
theorem shootingNext_at_zero (p : ChiralHelimagnetParams) (Ω s_prev : ℝ)
    (hprev : |s_prev| ≤ 1) :
    shootingNext p Ω s_prev 0 = -s_prev ∧
      |shootingNext p Ω s_prev 0| ≤ 1 ∧
      StaticInterior p Ω s_prev 0 (shootingNext p Ω s_prev 0) := by
  have hnext : shootingNext p Ω s_prev 0 = -s_prev := by
    rw [shootingNext_def, shootingA_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      Real.sqrt_one, mul_one, zero_mul, add_zero, one_mul]
    rw [← ChiralHelimagnetParams.W_def, ← ChiralHelimagnetParams.W_sq]
    have hW : p.W ≠ 0 := p.W_pos.ne'
    field_simp [hW]
  have hle : |shootingNext p Ω s_prev 0| ≤ 1 := by
    rw [hnext, abs_neg]
    exact hprev
  have hstat : StaticInterior p Ω s_prev 0 (shootingNext p Ω s_prev 0) := by
    rw [staticInterior_def, genEq1Residual_def, hnext]
    simp
  exact ⟨hnext, hle, hstat⟩

/-- **Correctness of the repaired shooting recursion (Eq. 19)**: whenever `|s_curr| ≤ 1`, the
discriminant `1 + (1 - s_curr²) q₀² - A²` is nonnegative, and the radical branch condition
`0 ≤ s_curr A + W √(1 - s_curr²) √(1 + (1 - s_curr²) q₀² - A²)` holds, `s_next = shootingNext`
satisfies `|s_next| ≤ 1` and solves `StaticInterior p Ω s_prev s_curr s_next`. -/
theorem shootingNext_solves_static (p : ChiralHelimagnetParams) (Ω s_prev s_curr : ℝ)
    (hcurr : |s_curr| ≤ 1)
    (hdisc : shootingA p Ω s_prev s_curr ^ 2 ≤ 1 + (1 - s_curr ^ 2) * p.q0 ^ 2)
    (hbranch :
      0 ≤ s_curr * shootingA p Ω s_prev s_curr +
        p.W * √(1 - s_curr ^ 2) *
          √(1 + (1 - s_curr ^ 2) * p.q0 ^ 2 - shootingA p Ω s_prev s_curr ^ 2)) :
    |shootingNext p Ω s_prev s_curr| ≤ 1 ∧
      StaticInterior p Ω s_prev s_curr (shootingNext p Ω s_prev s_curr) := by
  set A := shootingA p Ω s_prev s_curr
  set cy := √(1 - s_curr ^ 2)
  set D := 1 + (1 - s_curr ^ 2) * p.q0 ^ 2
  set R := √(D - A ^ 2)
  have hcurr_sq : s_curr ^ 2 ≤ 1 := by nlinarith [abs_le.mp hcurr]
  have h1y : 0 ≤ 1 - s_curr ^ 2 := sub_nonneg.mpr hcurr_sq
  have hcy_sq : cy ^ 2 = 1 - s_curr ^ 2 := Real.sq_sqrt h1y
  have hD_ge : 1 ≤ D := by
    dsimp [D]
    nlinarith [sq_nonneg p.q0]
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge
  have hD_id : D = s_curr ^ 2 + cy ^ 2 * p.W ^ 2 := by
    dsimp [D]
    rw [hcy_sq, p.W_sq]
    ring
  have hR_sq : R ^ 2 = D - A ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hdisc)
  have hrad_W : √((1 - s_curr ^ 2) * (1 + p.q0 ^ 2)) = cy * p.W := by
    rw [Real.sqrt_mul h1y, ChiralHelimagnetParams.W_def]
  have hnext_eq : shootingNext p Ω s_prev s_curr = (-A * (cy * p.W) + s_curr * R) / D := by
    rw [shootingNext_def, hrad_W]
  have hkey : D ^ 2 - (-A * (cy * p.W) + s_curr * R) ^ 2 = (s_curr * A + p.W * cy * R) ^ 2 := by
    calc
      D ^ 2 - (-A * (cy * p.W) + s_curr * R) ^ 2
        = D ^ 2 - (A ^ 2 * (cy ^ 2 * p.W ^ 2) - 2 * A * cy * p.W * s_curr * R +
            s_curr ^ 2 * R ^ 2) := by ring
      _ = D ^ 2 - (A ^ 2 * (cy ^ 2 * p.W ^ 2) - 2 * A * cy * p.W * s_curr * R +
            s_curr ^ 2 * (D - A ^ 2)) := by rw [hR_sq]
      _ = D * (D - s_curr ^ 2) + A ^ 2 * (s_curr ^ 2 - cy ^ 2 * p.W ^ 2) +
            2 * s_curr * A * p.W * cy * R := by ring
      _ = (s_curr ^ 2 + cy ^ 2 * p.W ^ 2) * (cy ^ 2 * p.W ^ 2) +
            A ^ 2 * (s_curr ^ 2 - cy ^ 2 * p.W ^ 2) +
            2 * s_curr * A * p.W * cy * R := by rw [hD_id]; ring
      _ = s_curr ^ 2 * A ^ 2 + 2 * (s_curr * A) * (p.W * cy * R) +
            p.W ^ 2 * cy ^ 2 * (s_curr ^ 2 + cy ^ 2 * p.W ^ 2 - A ^ 2) := by ring
      _ = s_curr ^ 2 * A ^ 2 + 2 * (s_curr * A) * (p.W * cy * R) +
            p.W ^ 2 * cy ^ 2 * R ^ 2 := by rw [← hD_id, hR_sq]
      _ = (s_curr * A + p.W * cy * R) ^ 2 := by ring
  have h1_sub : 1 - shootingNext p Ω s_prev s_curr ^ 2 =
      ((s_curr * A + p.W * cy * R) / D) ^ 2 := by
    rw [hnext_eq]
    field_simp [hD_pos.ne']
    linear_combination hkey
  have hnext_le : |shootingNext p Ω s_prev s_curr| ≤ 1 := by
    have hsq1 : shootingNext p Ω s_prev s_curr ^ 2 ≤ 1 := by
      have : 0 ≤ 1 - shootingNext p Ω s_prev s_curr ^ 2 := by
        rw [h1_sub]; exact sq_nonneg _
      linarith
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hsqrt_next : √(1 - shootingNext p Ω s_prev s_curr ^ 2) =
      (s_curr * A + p.W * cy * R) / D := by
    rw [h1_sub]
    exact Real.sqrt_sq (div_nonneg hbranch hD_pos.le)
  have hres : StaticInterior p Ω s_prev s_curr (shootingNext p Ω s_prev s_curr) := by
    rw [staticInterior_def, genEq1Residual_def]
    have hA_rewrite :
        Ω * s_curr -
          (s_curr * (√(1 - shootingNext p Ω s_prev s_curr ^ 2) + √(1 - s_prev ^ 2)) -
            2 * p.B * s_curr * cy - cy * (s_prev + shootingNext p Ω s_prev s_curr) * p.W) =
        A + cy * p.W * shootingNext p Ω s_prev s_curr -
          s_curr * √(1 - shootingNext p Ω s_prev s_curr ^ 2) := by
      dsimp [A, cy]
      rw [shootingA_def]
      ring
    rw [show √(1 - s_curr ^ 2) = cy from rfl, hA_rewrite, hsqrt_next, hnext_eq]
    have hW_id : (D - cy ^ 2 * p.W ^ 2) = s_curr ^ 2 := by rw [hD_id]; ring
    field_simp [hD_pos.ne']
    linear_combination A * hW_id
  exact ⟨hnext_le, hres⟩

/-- Non-vacuity witness for `shootingNext_solves_static`: around `crNb3S6Params` with
`s_prev = 0`, `s_curr = 1 / 2`, and `Ω = 1 - crNb3S6Params.B * √3`, all hypotheses of
`shootingNext_solves_static` hold (with `shootingA = 0`) and `shootingNext` yields a nontrivial
nonzero solution of `StaticInterior`. -/
theorem shootingNext_solves_static_witness :
    let p := crNb3S6Params
    let Ω := 1 - p.B * √3
    let s_next := shootingNext p Ω 0 (1 / 2)
    s_next ≠ 0 ∧ |s_next| ≤ 1 ∧ StaticInterior p Ω 0 (1 / 2) s_next := by
  intro p Ω s_next
  have hcurr : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hcy : √(1 - (1 / 2 : ℝ) ^ 2) = √3 / 2 := by
    rw [show (1 - (1 / 2 : ℝ) ^ 2) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hA : shootingA p Ω 0 (1 / 2) = 0 := by
    rw [shootingA_def]
    simp only [zero_mul, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, Real.sqrt_one]
    rw [hcy]
    dsimp [Ω]
    ring
  have hdisc : shootingA p Ω 0 (1 / 2) ^ 2 ≤ 1 + (1 - (1 / 2 : ℝ) ^ 2) * p.q0 ^ 2 := by
    rw [hA, zero_pow two_ne_zero]
    positivity
  have hbranch :
      0 ≤ (1 / 2 : ℝ) * shootingA p Ω 0 (1 / 2) +
        p.W * √(1 - (1 / 2 : ℝ) ^ 2) *
          √(1 + (1 - (1 / 2 : ℝ) ^ 2) * p.q0 ^ 2 - shootingA p Ω 0 (1 / 2) ^ 2) := by
    rw [hA, mul_zero, zero_add, zero_pow two_ne_zero, sub_zero]
    exact mul_nonneg (mul_nonneg p.W_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  obtain ⟨hle, hstat⟩ := shootingNext_solves_static p Ω 0 (1 / 2) hcurr hdisc hbranch
  have hne : s_next ≠ 0 := by
    dsimp [s_next]
    rw [shootingNext_def, hA]
    simp only [neg_zero, zero_mul, zero_add, zero_pow two_ne_zero, sub_zero]
    have hnum_pos : 0 < (1 / 2 : ℝ) * √(1 + (1 - (1 / 2 : ℝ) ^ 2) * p.q0 ^ 2) := by
      refine mul_pos (by norm_num) (Real.sqrt_pos.mpr ?_)
      positivity
    have hden_pos : 0 < 1 + (1 - (1 / 2 : ℝ) ^ 2) * p.q0 ^ 2 := by positivity
    exact (div_pos hnum_pos hden_pos).ne'
  exact ⟨hne, hle, hstat⟩

/-- Exact top-dark boundary radical quotient (`DarkBreathers.tex:286-291`): when
`0 < p.B < (1 + p.W) / 2` and a nonzero edge amplitude `sL` satisfies `BoundaryCond p Ω (-sL) sL`,
`√(1 - sL²) = Ω / (1 - 2 B + W)` and `1 < (1 - B + W) / (1 - 2 B + W)`. -/
theorem topDark_boundary_sqrt_gt_one (p : ChiralHelimagnetParams) {Ω sL : ℝ}
    (hB_pos : 0 < p.B) (hB_hi : p.B < (1 + p.W) / 2) (hs : sL ≠ 0)
    (hbc : BoundaryCond p Ω (-sL) sL) :
    √(1 - sL ^ 2) = Ω / (1 - 2 * p.B + p.W) ∧
      1 < (1 - p.B + p.W) / (1 - 2 * p.B + p.W) := by
  have hden_pos : 0 < 1 - 2 * p.B + p.W := by linarith
  rw [boundaryCond_def] at hbc
  have hid : Ω * sL = (√(1 - sL ^ 2) * (1 - 2 * p.B + p.W)) * sL := by
    rw [hbc, neg_sq]
    ring
  have hOm : Ω = √(1 - sL ^ 2) * (1 - 2 * p.B + p.W) := mul_right_cancel₀ hs hid
  have h1 : √(1 - sL ^ 2) = Ω / (1 - 2 * p.B + p.W) := by
    rw [hOm, mul_div_cancel_right₀ _ hden_pos.ne']
  have h2 : 1 < (1 - p.B + p.W) / (1 - 2 * p.B + p.W) := by
    rw [one_lt_div hden_pos]
    linarith
  exact ⟨h1, h2⟩

/-- **Top-dark open-boundary incompatibility** (`DarkBreathers.tex:280-292`): for
`0 < p.B < 1 + p.W` and `1 - p.B + p.W < Ω`, no nonzero edge spin `sL` with antiparallel neighbor
`s_{L-1} = -s_L` can satisfy `BoundaryCond p Ω (-sL) sL`. -/
theorem topDark_boundary_contradiction (p : ChiralHelimagnetParams) {Ω sL : ℝ}
    (hB_pos : 0 < p.B) (hB_hi : p.B < 1 + p.W) (hOm : 1 - p.B + p.W < Ω) (hs_ne : sL ≠ 0) :
    ¬ BoundaryCond p Ω (-sL) sL := by
  intro hbc
  rw [boundaryCond_def] at hbc
  have hid : Ω * sL = (√(1 - sL ^ 2) * (1 - 2 * p.B + p.W)) * sL := by
    rw [hbc, neg_sq]
    ring
  have hOm_eq : Ω = √(1 - sL ^ 2) * (1 - 2 * p.B + p.W) := mul_right_cancel₀ hs_ne hid
  have hsqrt_nn : 0 ≤ √(1 - sL ^ 2) := Real.sqrt_nonneg _
  have hsqrt_le : √(1 - sL ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    linarith [sq_nonneg sL]
  have hOm_pos : 0 < 1 - p.B + p.W := by linarith
  rcases le_or_gt (1 - 2 * p.B + p.W) 0 with hnonpos | hpos
  · have : Ω ≤ 0 := by rw [hOm_eq]; exact mul_nonpos_of_nonneg_of_nonpos hsqrt_nn hnonpos
    linarith
  · have : Ω ≤ 1 - 2 * p.B + p.W := by
      rw [hOm_eq]
      exact mul_le_of_le_one_left hpos.le hsqrt_le
    linarith

/-- **Bottom-dark open-boundary bounds** (`DarkBreathers.tex:294-310`, repairing the reversed
inequality on line 307): for `0 < p.B`, `sL ≠ 0`, and `Ω < 1 - p.B - p.W`, any ferromagnetic
boundary match `BoundaryCond p Ω sL sL` satisfies `1 - 2 B - W < Ω` and
`(B + W - 1) / (2 B + W - 1) < √(1 - sL²) < 1`. -/
theorem botDark_boundary_bounds (p : ChiralHelimagnetParams) {Ω sL : ℝ}
    (hB_pos : 0 < p.B) (hs_ne : sL ≠ 0) (hOm : Ω < 1 - p.B - p.W)
    (hbc : BoundaryCond p Ω sL sL) :
    1 - 2 * p.B - p.W < Ω ∧
      (p.B + p.W - 1) / (2 * p.B + p.W - 1) < √(1 - sL ^ 2) ∧
      √(1 - sL ^ 2) < 1 := by
  have hW : 1 ≤ p.W := p.one_le_W
  have hden_pos : 0 < 2 * p.B + p.W - 1 := by linarith
  rw [boundaryCond_def] at hbc
  have hid : Ω * sL = (-(√(1 - sL ^ 2) * (2 * p.B + p.W - 1))) * sL := by
    rw [hbc]
    ring
  have hOm_eq : Ω = -(√(1 - sL ^ 2) * (2 * p.B + p.W - 1)) := mul_right_cancel₀ hs_ne hid
  have hsq_pos : 0 < sL ^ 2 := sq_pos_of_ne_zero hs_ne
  have hsqrt_lt : √(1 - sL ^ 2) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow]
    linarith
  have hOm_lo : 1 - 2 * p.B - p.W < Ω := by
    rw [hOm_eq]
    have hmul := mul_lt_mul_of_pos_right hsqrt_lt hden_pos
    linarith
  have hsqrt_gt : (p.B + p.W - 1) / (2 * p.B + p.W - 1) < √(1 - sL ^ 2) := by
    rw [div_lt_iff₀ hden_pos]
    linarith [hOm_eq, hOm]
  exact ⟨hOm_lo, hsqrt_gt, hsqrt_lt⟩

/-- **Existence of bottom-dark boundary solutions** (`DarkBreathers.tex:294-310`): conversely, for
any frequency `1 - 2 B - W < Ω < 1 - B - W` (which in particular forces `B > 0`), there exists
`sL ∈ (0, 1)` solving `BoundaryCond p Ω sL sL` and satisfying
`(B + W - 1) / (2 B + W - 1) < √(1 - sL²) < 1`. -/
theorem exists_botDark_boundary (p : ChiralHelimagnetParams) {Ω : ℝ}
    (hOm_lo : 1 - 2 * p.B - p.W < Ω) (hOm_hi : Ω < 1 - p.B - p.W) :
    ∃ sL : ℝ,
      0 < sL ∧ sL < 1 ∧ BoundaryCond p Ω sL sL ∧
        (p.B + p.W - 1) / (2 * p.B + p.W - 1) < √(1 - sL ^ 2) ∧ √(1 - sL ^ 2) < 1 := by
  have hW : 1 ≤ p.W := p.one_le_W
  have hB_pos : 0 < p.B := by linarith
  have hden_pos : 0 < 2 * p.B + p.W - 1 := by linarith
  have hnum_pos : 0 < p.B + p.W - 1 := by linarith
  let c : ℝ := (-Ω) / (2 * p.B + p.W - 1)
  have hc_gt : (p.B + p.W - 1) / (2 * p.B + p.W - 1) < c := by
    dsimp [c]
    exact div_lt_div_of_pos_right (by linarith) hden_pos
  have hc_pos : 0 < c := (div_pos hnum_pos hden_pos).trans hc_gt
  have hc_lt : c < 1 := by
    dsimp [c]
    rw [div_lt_one hden_pos]
    linarith
  have hc2_lt : c ^ 2 < 1 := by nlinarith
  let sL : ℝ := √(1 - c ^ 2)
  have hsL_pos : 0 < sL := Real.sqrt_pos.mpr (by linarith)
  have hsL_lt : sL < 1 := by
    dsimp [sL]
    rw [Real.sqrt_lt' one_pos, one_pow]
    nlinarith [sq_pos_of_pos hc_pos]
  have hsqrt_sL : √(1 - sL ^ 2) = c := by
    have hsL2 : sL ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by linarith)
    rw [hsL2, show 1 - (1 - c ^ 2) = c ^ 2 by ring, Real.sqrt_sq hc_pos.le]
  have hbc : BoundaryCond p Ω sL sL := by
    rw [boundaryCond_def, hsqrt_sL]
    have hOm_c : Ω = -(c * (2 * p.B + p.W - 1)) := by
      dsimp [c]
      field_simp [hden_pos.ne']
    rw [hOm_c]
    ring
  refine ⟨sL, hsL_pos, hsL_lt, hbc, ?_, ?_⟩
  · rwa [hsqrt_sL]
  · rwa [hsqrt_sL]

/-- Concrete bottom-dark boundary witness for `CrNb₃S₆` at `Ω = -7 / 25` (`-0.28`). -/
theorem botDark_boundary_crNb3S6 :
    ∃ sL : ℝ,
      0 < sL ∧ sL < 1 ∧ BoundaryCond crNb3S6Params (-7 / 25) sL sL ∧
        (crNb3S6Params.B + crNb3S6Params.W - 1) /
          (2 * crNb3S6Params.B + crNb3S6Params.W - 1) < √(1 - sL ^ 2) ∧
        √(1 - sL ^ 2) < 1 := by
  have hw := crNb3S6Witness
  have hB : crNb3S6Params.B = 3 / 20 := hw.1
  have hq : crNb3S6Params.q0 = 4 / 25 := hw.2.1
  have hW_gt : (49 / 50 : ℝ) < crNb3S6Params.W := by
    rw [ChiralHelimagnetParams.W_def, hq]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hOm_lo : 1 - 2 * crNb3S6Params.B - crNb3S6Params.W < (-7 / 25 : ℝ) := by linarith
  have hOm_hi : (-7 / 25 : ℝ) < 1 - crNb3S6Params.B - crNb3S6Params.W := hw.2.2.2.2.2
  exact exists_botDark_boundary crNb3S6Params hOm_lo hOm_hi

/-- Edge-derivative approximation `(dψ/dz̃)|_{L/2}` (`\label{Edge}`, `DarkBreathers.tex:333-337`)
as a cubic polynomial in the edge amplitude `ψ`. -/
noncomputable def edgeDerivativeApprox (p : ChiralHelimagnetParams) (Ω ψ : ℝ) : ℝ :=
  ((1 + p.W - Ω - 2 * p.B) / p.W) * ψ + ((2 * p.B - 1 - p.W) / (2 * p.W)) * ψ ^ 3

theorem edgeDerivativeApprox_def (p : ChiralHelimagnetParams) (Ω ψ : ℝ) :
    edgeDerivativeApprox p Ω ψ =
      ((1 + p.W - Ω - 2 * p.B) / p.W) * ψ + ((2 * p.B - 1 - p.W) / (2 * p.W)) * ψ ^ 3 := by
  rfl

/-- Exact polynomial identity for the Duffing first integral evaluated along the edge derivative
approximation `edgeDerivativeApprox` (`DarkBreathers.tex:342`, repairing the `ψ²` constant
coefficient from `2 (1 + W) / W` to `((1 + W) / W)²`). -/
theorem edgeFirstIntegral_coeff (p : ChiralHelimagnetParams) (Ω ψ : ℝ) :
    let α := (p.topCoeffsOfFreq Ω).1
    let β := (p.topCoeffsOfFreq Ω).2
    edgeDerivativeApprox p Ω ψ ^ 2 - α * ψ ^ 2 + (β / 2) * ψ ^ 4 =
      (α ^ 2 + α * (2 + p.W) / p.W + ((1 + p.W) / p.W) ^ 2) * ψ ^ 2 +
        (2 * ((1 + p.W - Ω - 2 * p.B) / p.W) * ((2 * p.B - 1 - p.W) / (2 * p.W)) +
          β / 2) * ψ ^ 4 +
        ((2 * p.B - 1 - p.W) / (2 * p.W)) ^ 2 * ψ ^ 6 := by
  intro α β
  have hW : p.W ≠ 0 := p.W_pos.ne'
  have hlin : (1 + p.W - Ω - 2 * p.B) / p.W = -(α + (1 + p.W) / p.W) := by
    dsimp [α]
    rw [ChiralHelimagnetParams.topCoeffsOfFreq_def, ChiralHelimagnetParams.omegaTop_def]
    field_simp [hW]
    ring
  rw [edgeDerivativeApprox_def, hlin]
  have hsq : (-(α + (1 + p.W) / p.W)) ^ 2 - α =
      α ^ 2 + α * (2 + p.W) / p.W + ((1 + p.W) / p.W) ^ 2 := by
    field_simp [hW]
    ring
  calc
    (-(α + (1 + p.W) / p.W) * ψ + (2 * p.B - 1 - p.W) / (2 * p.W) * ψ ^ 3) ^ 2 - α * ψ ^ 2 +
        β / 2 * ψ ^ 4
      = ((-(α + (1 + p.W) / p.W)) ^ 2 - α) * ψ ^ 2 +
          (2 * (-(α + (1 + p.W) / p.W)) * ((2 * p.B - 1 - p.W) / (2 * p.W)) + β / 2) * ψ ^ 4 +
          ((2 * p.B - 1 - p.W) / (2 * p.W)) ^ 2 * ψ ^ 6 := by ring
    _ = _ := by rw [hsq, ← hlin]

/-- The printed constant coefficient `2 (1 + W) / W` in `DarkBreathers.tex:342` agrees with
the exact square `((1 + W) / W)²` if and only if the Dzyaloshinskii-Moriya parameter `q₀`
vanishes. -/
theorem edgeFirstIntegral_const_coeff_eq_iff (p : ChiralHelimagnetParams) :
    ((1 + p.W) / p.W) ^ 2 = 2 * ((1 + p.W) / p.W) ↔ p.q0 = 0 := by
  have hW_pos : 0 < p.W := p.W_pos
  have hpos : 0 < (1 + p.W) / p.W := div_pos (by linarith) hW_pos
  constructor
  · intro h
    have hmul : (1 + p.W) / p.W = 2 := by
      have hid : ((1 + p.W) / p.W) * ((1 + p.W) / p.W) = ((1 + p.W) / p.W) * 2 := by
        linarith [sq ((1 + p.W) / p.W)]
      exact mul_left_cancel₀ hpos.ne' hid
    have hW1 : p.W = 1 := by
      rw [div_eq_iff hW_pos.ne'] at hmul
      linarith
    have hWsq : p.W ^ 2 = 1 := by rw [hW1, one_pow]
    rw [p.W_sq] at hWsq
    nlinarith [sq_eq_zero_iff.mp (by linarith : p.q0 ^ 2 = 0)]
  · intro hq
    have hW1 : p.W = 1 := by
      rw [ChiralHelimagnetParams.W_def, hq]
      simp
    rw [hW1]
    norm_num

end Papers.arxiv_2112_04341
