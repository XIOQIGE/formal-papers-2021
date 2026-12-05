module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Koralov, B. Vainberg, "Global Limit
   Theorem for Parabolic Equations with a Potential", arXiv:2106.13307,
   https://arxiv.org/abs/2106.13307, DOI: https://doi.org/10.1137/21m1429370. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
public import TauCeti.Analysis.PDE.HeatKernel.Semigroup

/-!
# Unperturbed Heat Kernel and Space-Time Cones

This module defines the unperturbed Brownian heat kernel `p₀`, the space-time velocity parameter
`θ`, the unit direction `α`, and the interior, exterior, and transition space-time cones from
Sections 1–3 of Koralov and Vainberg, *Global Limit Theorem for Parabolic Equations with a
Potential* (`arXiv:2106.13307`), together with the algebraic exponent identities and compact-support
time cutoff estimates used in the Duhamel expansion and cone-boundary asymptotics.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2106_13307

open InnerProductSpace Laplacian MeasureTheory Real Set
open scoped Convolution RealInnerProductSpace

section UnperturbedHeatKernel

variable {d : ℕ}

/-- The unperturbed fundamental solution `p₀(t, x) = (2πt)^{-d/2} exp(-‖x‖² / (2t))` of the
parabolic equation `∂ₜ u = (1/2) Δ u` on `ℝᵈ`, realized via `TauCeti.heatKernel (t / 2) x`. -/
def p0 (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  TauCeti.heatKernel (t / 2) x

/-- Defining identity of `p0`. -/
theorem p0_def (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p0 t x = TauCeti.heatKernel (t / 2) x :=
  rfl

/-- Explicit Gaussian formula `p₀(t, x) = (2πt)^{-d/2} exp(-‖x‖² / (2t))`. -/
theorem p0_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    p0 t x = (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (2 * t)) := by
  rw [p0_def, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
  have h1 : 4 * Real.pi * (t / 2) = 2 * Real.pi * t := by ring
  have h2 : 4 * (t / 2) = 2 * t := by ring
  rw [h1, h2]

/-- Positivity of `p₀(t, x)` for `t > 0`. -/
theorem p0_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) : 0 < p0 t x :=
  TauCeti.heatKernel_pos (half_pos ht) x

/-- Total spatial mass `∫ x, p₀(t, x) dx = 1` for `t > 0`. -/
@[simp]
theorem integral_p0 {t : ℝ} (ht : 0 < t) :
    ∫ x : EuclideanSpace ℝ (Fin d), p0 t x = 1 :=
  TauCeti.integral_heatKernel (half_pos ht)

/-- Spatial Laplacian `Δ p₀(t, x) = (‖x‖² / t² - d / t) p₀(t, x)`. -/
theorem laplacian_p0 (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    laplacian (p0 t) x = (‖x‖ ^ 2 / t ^ 2 - (d : ℝ) / t) * p0 t x := by
  have hp0 : (p0 t : EuclideanSpace ℝ (Fin d) → ℝ) = TauCeti.heatKernel (t / 2) := rfl
  rw [hp0, TauCeti.laplacian_heatKernel, finrank_euclideanSpace_fin]
  have h1 : 4 * (t / 2) ^ 2 = t ^ 2 := by ring
  have h2 : 2 * (t / 2) = t := by ring
  rw [h1, h2]

/-- Time derivative `∂ₜ p₀(t, x) = (1/2) Δ p₀(t, x)` for `t > 0`. -/
theorem hasDerivAt_p0 {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin d)) :
    HasDerivAt (fun s => p0 s x) ((1 / 2) * laplacian (p0 t) x) t := by
  have ht2 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := by
    simpa using (hasDerivAt_id t).div_const 2
  have hk := TauCeti.hasDerivAt_heatKernel (E := EuclideanSpace ℝ (Fin d)) (half_pos ht) x
  have hp0 : (p0 t : EuclideanSpace ℝ (Fin d) → ℝ) = TauCeti.heatKernel (t / 2) := rfl
  rw [hp0, mul_comm]
  exact hk.comp t ht2

/-- Chapman–Kolmogorov semigroup identity `p₀(t, ·) ⋆ p₀(s, ·) = p₀(t + s, ·)` for `t, s > 0`. -/
theorem p0_convolution_p0 {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    p0 t ⋆ p0 s = (p0 (t + s) : EuclideanSpace ℝ (Fin d) → ℝ) := by
  have hp0 : ∀ r, (p0 r : EuclideanSpace ℝ (Fin d) → ℝ) = TauCeti.heatKernel (r / 2) :=
    fun _ => rfl
  rw [hp0 t, hp0 s, hp0 (t + s),
    TauCeti.heatKernel_convolution_heatKernel (half_pos ht) (half_pos hs), add_div]

end UnperturbedHeatKernel

section ConesAndDirections

variable {d : ℕ}

/-- Space-time velocity ratio `θ(t, z) = ‖z‖ / t`. -/
def velocityParam (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖z‖ / t

/-- Recovering `‖z‖` from `velocityParam t z * t` when `t ≠ 0`. -/
theorem velocityParam_mul_self {t : ℝ} (ht : t ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    velocityParam t z * t = ‖z‖ :=
  div_mul_cancel₀ ‖z‖ ht

/-- Unit direction vector `α(z) = ‖z‖⁻¹ • z` (with `unitDir 0 = 0`). -/
def unitDir (z : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ‖z‖⁻¹ • z

/-- For `z ≠ 0`, `unitDir z` has unit Euclidean norm `‖unitDir z‖ = 1`. -/
theorem norm_unitDir {z : EuclideanSpace ℝ (Fin d)} (hz : z ≠ 0) :
    ‖unitDir z‖ = 1 := by
  rw [unitDir, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

/-- Polar decomposition `‖z‖ • unitDir z = z` for all `z`. -/
theorem norm_smul_unitDir (z : EuclideanSpace ℝ (Fin d)) :
    ‖z‖ • unitDir z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitDir, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hz), one_smul]

/-- Interior space-time cone `C_ε^{int} = {(t, x) : t > 0, θ(t, x - y) ≤ √(2λ₀) - ε}` with vertex
at `y`. -/
def interiorCone (lam0 eps : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {p | 0 < p.1 ∧ velocityParam p.1 (p.2 - y) ≤ Real.sqrt (2 * lam0) - eps}

/-- Antitonicity of `interiorCone` in `ε`. -/
theorem interiorCone_mono {lam0 eps₁ eps₂ : ℝ} (h : eps₁ ≤ eps₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    interiorCone lam0 eps₂ y ⊆ interiorCone lam0 eps₁ y :=
  fun _ hp => ⟨hp.1, hp.2.trans (sub_le_sub_left h _)⟩

/-- Exterior space-time cone `C_ε^{ext} = {(t, x) : t > 0, √(2λ₀) + ε ≤ θ(t, x - y)}` with vertex
at `y`. -/
def exteriorCone (lam0 eps : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {p | 0 < p.1 ∧ Real.sqrt (2 * lam0) + eps ≤ velocityParam p.1 (p.2 - y)}

/-- Antitonicity of `exteriorCone` in `ε`. -/
theorem exteriorCone_mono {lam0 eps₁ eps₂ : ℝ} (h : eps₁ ≤ eps₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    exteriorCone lam0 eps₂ y ⊆ exteriorCone lam0 eps₁ y :=
  fun _ hp => ⟨hp.1, (add_le_add_right h _).trans hp.2⟩

/-- Disjointness of `interiorCone lam0 eps y` and `exteriorCone lam0 eps y` for `ε > 0`. -/
theorem interiorCone_disjoint_exteriorCone {lam0 eps : ℝ} (heps : 0 < eps)
    (y : EuclideanSpace ℝ (Fin d)) :
    Disjoint (interiorCone lam0 eps y) (exteriorCone lam0 eps y) := by
  rw [Set.disjoint_left]
  intro p hpInt hpExt
  linarith [hpInt.2, hpExt.2]

/-- Transition cone region
`C_{ϰ, ε₀} = {(t, x) : t > 0, √(2(λ₀ - ϰ)) + ε₀ ≤ θ(t, x - y) ≤ ε₀⁻¹}` containing a
neighborhood of the critical conical surface `θ = √(2λ₀)`. -/
def transitionCone (lam0 kappa eps0 : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Set (ℝ × EuclideanSpace ℝ (Fin d)) :=
  {p | 0 < p.1 ∧
    Real.sqrt (2 * (lam0 - kappa)) + eps0 ≤ velocityParam p.1 (p.2 - y) ∧
    velocityParam p.1 (p.2 - y) ≤ eps0⁻¹}

/-- Antitonicity of `transitionCone` in `ε₀` for `0 < eps₁ ≤ eps₂`. -/
theorem transitionCone_mono {lam0 kappa eps₁ eps₂ : ℝ} (heps₁ : 0 < eps₁) (h : eps₁ ≤ eps₂)
    (y : EuclideanSpace ℝ (Fin d)) :
    transitionCone lam0 kappa eps₂ y ⊆ transitionCone lam0 kappa eps₁ y := by
  intro _ hp
  refine ⟨hp.1, ?_, hp.2.2.trans (inv_anti₀ heps₁ h)⟩
  exact (add_le_add_right h _).trans hp.2.1

end ConesAndDirections

section DuhamelAlgebraAndCutoffs

variable {d : ℕ}

/-- Section 2 Duhamel exponent splitting identity: for `t ≠ 0`, `t - s ≠ 0`, and `x ≠ y`, with
`θ = velocityParam t (x - y)` and `α = unitDir (x - y)`,
`‖x - z‖² / (2(t - s)) = ‖x - y‖² / (2t) + θ²s / 2 + θ⟪α, y - z⟫ + ‖(θs)α + (y - z)‖² / (2(t - s))`.
-/
theorem duhamel_exponent_split {t s : ℝ} (ht : t ≠ 0) (hts : t - s ≠ 0)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ≠ y) (z : EuclideanSpace ℝ (Fin d)) :
    let θ := velocityParam t (x - y)
    let α := unitDir (x - y)
    ‖x - z‖ ^ 2 / (2 * (t - s)) =
      ‖x - y‖ ^ 2 / (2 * t) + θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ +
        ‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s)) := by
  intro θ α
  have hw : x - y ≠ 0 := sub_ne_zero.mpr hx
  have hnw : ‖x - y‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  have hα : ‖α‖ = 1 := norm_unitDir hw
  have hθ : θ = ‖x - y‖ / t := rfl
  have hα_inner : ⟪α, y - z⟫_ℝ = ‖x - y‖⁻¹ * ⟪x - y, y - z⟫_ℝ := by
    simp only [α, unitDir, real_inner_smul_left]
  have hxz : x - z = (x - y) + (y - z) := (sub_add_sub_cancel x y z).symm
  have hnorm_xz : ‖x - z‖ ^ 2 = ‖x - y‖ ^ 2 + 2 * ⟪x - y, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    rw [hxz, norm_add_sq_real]
  have hnorm_shift : ‖(θ * s) • α + (y - z)‖ ^ 2 =
      (θ * s) ^ 2 + 2 * (θ * s) * ⟪α, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, hα, mul_one, Real.norm_eq_abs, sq_abs,
      real_inner_smul_left]
    ring
  rw [hnorm_xz, hnorm_shift, hα_inner, hθ]
  field_simp
  ring

/-- Section 2 shifted Gaussian square-completion identity (`\label{rr2}`): for `s ≠ 0` and
`‖α‖ = 1`,
`-(θ²s / 2 + θ⟪α, y - z⟫ + ‖y - z‖² / (2s)) = -‖(θs)α + (y - z)‖² / (2s)`. -/
theorem shifted_gaussian_square_completion {s θ : ℝ} (hs : s ≠ 0)
    {α : EuclideanSpace ℝ (Fin d)} (hα : ‖α‖ = 1) (y z : EuclideanSpace ℝ (Fin d)) :
    -(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ + ‖y - z‖ ^ 2 / (2 * s)) =
      -‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * s) := by
  rw [norm_add_sq_real, norm_smul, hα, mul_one, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left]
  field_simp

/-- Section 2 Duhamel kernel factorization (`\label{ib}`): for `s < t` with `0 < t` and `x ≠ y`,
`p₀(t - s, x - z)` factors as `p₀(t, x - y)` times `(t / (t - s))^{d/2}` times the shifted
exponential. -/
theorem p0_sub_eq_mul_exp {t s : ℝ} (ht : 0 < t) (hst : s < t)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ≠ y) (z : EuclideanSpace ℝ (Fin d)) :
    let θ := velocityParam t (x - y)
    let α := unitDir (x - y)
    p0 (t - s) (x - z) =
      p0 t (x - y) * ((t / (t - s)) ^ ((d : ℝ) / 2) *
        Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ +
          ‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s))))) := by
  intro θ α
  have hts : 0 < t - s := sub_pos.mpr hst
  have hsplit := duhamel_exponent_split ht.ne' hts.ne' hx z
  dsimp only at hsplit
  have hpow : (2 * Real.pi * (t - s)) ^ (-(d : ℝ) / 2) =
      (2 * Real.pi * t) ^ (-(d : ℝ) / 2) * (t / (t - s)) ^ ((d : ℝ) / 2) := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.rpow_neg (by positivity),
      Real.div_rpow ht.le hts.le,
      Real.mul_rpow (show 0 ≤ 2 * Real.pi by positivity) hts.le,
      Real.mul_rpow (show 0 ≤ 2 * Real.pi by positivity) ht.le]
    field_simp
  have hexp : Real.exp (-‖x - z‖ ^ 2 / (2 * (t - s))) =
      Real.exp (-‖x - y‖ ^ 2 / (2 * t)) *
        Real.exp (-(θ ^ 2 * s / 2 + θ * ⟪α, y - z⟫_ℝ +
          ‖(θ * s) • α + (y - z)‖ ^ 2 / (2 * (t - s)))) := by
    rw [← Real.exp_add]
    congr 1
    simp only [neg_div]
    linarith [hsplit]
  rw [p0_eq, p0_eq, hpow, hexp]
  ring

/-- Compact-support time cutoff bound (`\label{4}`), non-strict form valid for all `R ≥ 0`: if
`‖z‖ ≤ R`, `‖y‖ ≤ R`, `0 ≤ R`, `‖α‖ = 1`, `0 < θ`, `0 < s`, and
`z = y + (θ * s) • α + √s • u`, then `θ * s ≤ √s * ‖u‖ + 2 * R` and
`s ≤ (‖u‖² + 4 R θ) / θ²`. -/
theorem support_time_cutoff_le {R θ s : ℝ} {y z u α : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z‖ ≤ R) (hy : ‖y‖ ≤ R) (hR : 0 ≤ R) (hα : ‖α‖ = 1) (hθ : 0 < θ) (hs : 0 < s)
    (hzy : z = y + (θ * s) • α + Real.sqrt s • u) :
    θ * s ≤ Real.sqrt s * ‖u‖ + 2 * R ∧ s ≤ (‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2 := by
  have hθs : 0 < θ * s := mul_pos hθ hs
  have hvec : (θ * s) • α = z - y - Real.sqrt s • u := by
    rw [hzy]
    abel
  have hlin : θ * s ≤ Real.sqrt s * ‖u‖ + 2 * R := by
    have hnorm : ‖(θ * s) • α‖ = θ * s := by
      rw [norm_smul, hα, mul_one, Real.norm_eq_abs, abs_of_pos hθs]
    calc θ * s = ‖z - y - Real.sqrt s • u‖ := by rw [← hnorm, hvec]
      _ ≤ ‖z - y‖ + ‖Real.sqrt s • u‖ := norm_sub_le _ _
      _ ≤ (‖z‖ + ‖y‖) + Real.sqrt s * ‖u‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg s)]
          linarith [norm_sub_le z y]
      _ ≤ Real.sqrt s * ‖u‖ + 2 * R := by linarith
  refine ⟨hlin, ?_⟩
  rw [le_div_iff₀ (sq_pos_of_pos hθ)]
  by_cases hcase : θ * s ≤ 2 * R
  · have h1 : s * θ ^ 2 = θ * (θ * s) := by ring
    have h2 : θ * (2 * R) = 2 * R * θ := by ring
    nlinarith [sq_nonneg ‖u‖, mul_nonneg hR hθ.le]
  · push Not at hcase
    have hsub : 0 ≤ θ * s - 2 * R := sub_nonneg.mpr hcase.le
    have hsq : (θ * s - 2 * R) ^ 2 ≤ (Real.sqrt s * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ hsub (by linarith) 2
    have hsq' : (Real.sqrt s * ‖u‖) ^ 2 = s * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs.le]
    rw [hsq'] at hsq
    have hquad : (s * θ ^ 2 - (‖u‖ ^ 2 + 4 * R * θ)) * s ≤ 0 := by
      nlinarith [sq_nonneg R]
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hquad hs)

/-- Compact-support time cutoff bound (`\label{4}`), strict form for `R > 0`: if `‖z‖ ≤ R`,
`‖y‖ ≤ R`, `0 < R`, `‖α‖ = 1`, `0 < θ`, `0 < s`, and `z = y + (θ * s) • α + √s • u`, then
`θ * s ≤ √s * ‖u‖ + 2 * R` and `s < (‖u‖² + 4 R θ) / θ²`. -/
theorem support_time_cutoff_bound {R θ s : ℝ} {y z u α : EuclideanSpace ℝ (Fin d)}
    (hz : ‖z‖ ≤ R) (hy : ‖y‖ ≤ R) (hR : 0 < R) (hα : ‖α‖ = 1) (hθ : 0 < θ) (hs : 0 < s)
    (hzy : z = y + (θ * s) • α + Real.sqrt s • u) :
    θ * s ≤ Real.sqrt s * ‖u‖ + 2 * R ∧ s < (‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2 := by
  obtain ⟨hlin, _⟩ := support_time_cutoff_le hz hy hR.le hα hθ hs hzy
  refine ⟨hlin, ?_⟩
  rw [lt_div_iff₀ (sq_pos_of_pos hθ)]
  by_cases hcase : θ * s ≤ 2 * R
  · have h1 : s * θ ^ 2 = θ * (θ * s) := by ring
    have h2 : θ * (2 * R) = 2 * R * θ := by ring
    nlinarith [sq_nonneg ‖u‖, mul_pos hR hθ]
  · push Not at hcase
    have hsub : 0 ≤ θ * s - 2 * R := sub_nonneg.mpr hcase.le
    have hsq : (θ * s - 2 * R) ^ 2 ≤ (Real.sqrt s * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ hsub (by linarith) 2
    have hsq' : (Real.sqrt s * ‖u‖) ^ 2 = s * ‖u‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs.le]
    rw [hsq'] at hsq
    have hquad : (s * θ ^ 2 - (‖u‖ ^ 2 + 4 * R * θ)) * s < 0 := by
      nlinarith [sq_pos_of_pos hR]
    exact sub_neg.mp (neg_of_mul_neg_left hquad hs.le)

/-- Exterior-cone ratio estimate (`\label{s0t}`): for `0 < R`, `0 ≤ λ₀`, `0 < ε`,
`(t, x) ∈ exteriorCone lam0 eps y`, and `x ≠ y`, the time ratio `s₀ / t` satisfies
`((‖u‖² + 4 R θ) / θ²) / t ≤ (1 / (√(2λ₀) + ε) + 4 R) (1 + ‖u‖²) / ‖x - y‖`. -/
theorem support_time_cutoff_ratio_le {R lam0 eps t : ℝ}
    {x y u : EuclideanSpace ℝ (Fin d)}
    (hR : 0 < R) (hlam : 0 ≤ lam0) (heps : 0 < eps)
    (hcone : (t, x) ∈ exteriorCone lam0 eps y) (hx : x ≠ y) :
    (‖u‖ ^ 2 + 4 * R * velocityParam t (x - y)) / (velocityParam t (x - y)) ^ 2 / t ≤
      (1 / (Real.sqrt (2 * lam0) + eps) + 4 * R) * (1 + ‖u‖ ^ 2) / ‖x - y‖ := by
  obtain ⟨ht, hθ_lb⟩ := hcone
  set θ := velocityParam t (x - y)
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have h2lam : 0 ≤ 2 * lam0 := by positivity
  have hbase_pos : 0 < Real.sqrt (2 * lam0) + eps := by
    linarith [Real.sqrt_nonneg (2 * lam0)]
  have hθ_pos : 0 < θ := lt_of_lt_of_le hbase_pos hθ_lb
  have hθt : θ * t = ‖x - y‖ := velocityParam_mul_self ht.ne' (x - y)
  have hlhs : (‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2 / t = (‖u‖ ^ 2 / θ + 4 * R) / ‖x - y‖ := by
    calc (‖u‖ ^ 2 + 4 * R * θ) / θ ^ 2 / t
        = (‖u‖ ^ 2 + 4 * R * θ) / (θ * (θ * t)) := by ring
      _ = (‖u‖ ^ 2 + 4 * R * θ) / (θ * ‖x - y‖) := by rw [hθt]
      _ = (‖u‖ ^ 2 / θ + 4 * R) / ‖x - y‖ := by field_simp
  rw [hlhs]
  refine div_le_div_of_nonneg_right ?_ hxy_pos.le
  have hinv : ‖u‖ ^ 2 / θ ≤ (1 / (Real.sqrt (2 * lam0) + eps)) * (1 + ‖u‖ ^ 2) := by
    rw [div_eq_mul_inv]
    calc ‖u‖ ^ 2 * θ⁻¹ ≤ (1 + ‖u‖ ^ 2) * (Real.sqrt (2 * lam0) + eps)⁻¹ :=
          mul_le_mul (by linarith) (inv_anti₀ hbase_pos hθ_lb) (inv_nonneg.mpr hθ_pos.le)
            (by positivity)
      _ = (1 / (Real.sqrt (2 * lam0) + eps)) * (1 + ‖u‖ ^ 2) := by ring
  have hR_term : 4 * R ≤ 4 * R * (1 + ‖u‖ ^ 2) := by
    nlinarith [sq_nonneg ‖u‖]
  linarith

end DuhamelAlgebraAndCutoffs

section ConeBoundaryAsymptotics

variable {d : ℕ}

/-- Geometric expansion of `‖x‖ - ‖x - y‖` in the direction `unitDir x`: when `‖y‖ ≤ R` and
`2 R ≤ ‖x - y‖` with `x ≠ y`, `|‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ| ≤ R² / ‖x - y‖`. -/
theorem norm_sub_norm_sub_inner_unitDir_le {R : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hy : ‖y‖ ≤ R) (hR : 2 * R ≤ ‖x - y‖) (hx : x ≠ y) :
    |‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ| ≤ R ^ 2 / ‖x - y‖ := by
  have hR0 : 0 ≤ R := (norm_nonneg y).trans hy
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hx_lb : ‖x - y‖ / 2 ≤ ‖x‖ := by
    have htri : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
    linarith
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (half_pos hxy_pos) hx_lb
  have hsq_sub : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real x y
  have hinner : ⟪unitDir x, y⟫_ℝ = ‖x‖⁻¹ * ⟪x, y⟫_ℝ := by
    rw [unitDir, real_inner_smul_left]
  have hexact : ‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ =
      ((‖x‖ - ‖x - y‖) ^ 2 - ‖y‖ ^ 2) / (2 * ‖x‖) := by
    rw [hinner]
    field_simp
    linarith
  have habs_diff : |‖x‖ - ‖x - y‖| ≤ ‖y‖ := abs_norm_sub_norm_le x (x - y) |> fun h => by
    simpa [sub_sub_cancel] using h
  have hdiff_sq : (‖x‖ - ‖x - y‖) ^ 2 ≤ ‖y‖ ^ 2 := by
    nlinarith [abs_nonneg (‖x‖ - ‖x - y‖), sq_abs (‖x‖ - ‖x - y‖), norm_nonneg y]
  rw [hexact, abs_div, abs_of_pos (by positivity : 0 < 2 * ‖x‖),
    abs_of_nonpos (sub_nonpos.mpr hdiff_sq), neg_sub]
  calc (‖y‖ ^ 2 - (‖x‖ - ‖x - y‖) ^ 2) / (2 * ‖x‖)
      ≤ ‖y‖ ^ 2 / (2 * ‖x‖) :=
        div_le_div_of_nonneg_right (by linarith [sq_nonneg (‖x‖ - ‖x - y‖)]) (by positivity)
    _ ≤ R ^ 2 / (2 * ‖x‖) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg y) hy 2) (by positivity)
    _ ≤ R ^ 2 / ‖x - y‖ :=
        div_le_div_of_nonneg_left (sq_nonneg R) hxy_pos (by linarith)

/-- Section 3 cone-boundary exponent comparison: along the critical cone surface
`‖x - y‖ = √(2λ₀) t` with `λ₀ > 0`, `t > 0`, `‖y‖ ≤ R`, and `2 R ≤ ‖x - y‖`,
`|(λ₀ t - √(2λ₀) ‖x‖) - (-‖x - y‖² / (2t) - √(2λ₀) ⟪unitDir x, y⟫)| ≤ √(2λ₀) R² / ‖x - y‖`. -/
theorem cone_boundary_exponent_bound {lam0 t R : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hlam : 0 < lam0) (ht : 0 < t) (hcone : ‖x - y‖ = Real.sqrt (2 * lam0) * t)
    (hy : ‖y‖ ≤ R) (hR : 2 * R ≤ ‖x - y‖) :
    |(lam0 * t - Real.sqrt (2 * lam0) * ‖x‖) -
        (-‖x - y‖ ^ 2 / (2 * t) - Real.sqrt (2 * lam0) * ⟪unitDir x, y⟫_ℝ)| ≤
      (Real.sqrt (2 * lam0) * R ^ 2) / ‖x - y‖ := by
  have hs_pos : 0 < Real.sqrt (2 * lam0) := Real.sqrt_pos.mpr (by positivity)
  have hxy_pos : 0 < ‖x - y‖ := by
    rw [hcone]
    exact mul_pos hs_pos ht
  have hx : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp hxy_pos)
  have hsq_s : Real.sqrt (2 * lam0) ^ 2 = 2 * lam0 := Real.sq_sqrt (by positivity)
  have hcancel : lam0 * t - Real.sqrt (2 * lam0) * ‖x - y‖ + ‖x - y‖ ^ 2 / (2 * t) = 0 := by
    rw [hcone]
    have h1 : Real.sqrt (2 * lam0) * (Real.sqrt (2 * lam0) * t) =
        Real.sqrt (2 * lam0) ^ 2 * t := by ring
    have h2 : (Real.sqrt (2 * lam0) * t) ^ 2 / (2 * t) =
        Real.sqrt (2 * lam0) ^ 2 * t / 2 := by
      field_simp
    rw [h1, h2, hsq_s]
    ring
  have hdiff :
      (lam0 * t - Real.sqrt (2 * lam0) * ‖x‖) -
        (-‖x - y‖ ^ 2 / (2 * t) - Real.sqrt (2 * lam0) * ⟪unitDir x, y⟫_ℝ) =
      -Real.sqrt (2 * lam0) * (‖x‖ - ‖x - y‖ - ⟪unitDir x, y⟫_ℝ) := by
    linear_combination hcancel
  rw [hdiff, abs_mul, abs_neg, abs_of_pos hs_pos, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (norm_sub_norm_sub_inner_unitDir_le hy hR hx) hs_pos.le

end ConeBoundaryAsymptotics

end Papers.arxiv_2106_13307
