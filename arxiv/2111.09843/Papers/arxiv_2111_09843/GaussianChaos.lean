module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Batygin, Yuri Batygin, "Chaotic
   dynamics driven by particle-core interactions", arXiv:2111.09843 (v1),
   https://arxiv.org/abs/2111.09843, DOI: https://doi.org/10.1063/5.0056306. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_09843.CorePulsation
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Gaussian Beam Resonance Overlap and Onset of Chaos

This module formalizes the quartic polynomial truncation of the Gaussian-beam particle
Hamiltonian, its reduction to a modulated-pendulum Hamiltonian and a slow averaged
breathing-mode Hamiltonian, the equilibrium action calculations and strict positivity of the
breathing equilibrium, the pendulum resonance half-width, and the analytical Chirikov overlap
criterion together with its small-amplitude divergence and transition thresholds under standard
Lean axioms.

## Main Definitions

- `Papers.arxiv_2111_09843.gaussianQuarticHamiltonian`: quartic expansion of the Gaussian-beam
  particle Hamiltonian in canonical Cartesian coordinates.
- `Papers.arxiv_2111_09843.gaussianModulatedPendulum`: modulated-pendulum approximation in
  action-angle coordinates.
- `Papers.arxiv_2111_09843.gaussianSlowResonanceHamiltonian`: slow averaged breathing-mode
  Hamiltonian in canonical coordinates.
- `Papers.arxiv_2111_09843.gaussianPsiEq`: unperturbed intrinsic resonance equilibrium action.
- `Papers.arxiv_2111_09843.gaussianPhiEq`: breathing-mode resonance equilibrium action.
- `Papers.arxiv_2111_09843.gaussianResonanceDist`: signed action-space separation between the
  breathing-mode and intrinsic resonance equilibria.
- `Papers.arxiv_2111_09843.gaussianHalfWidth`: pendulum-approximation resonance half-width.
- `Papers.arxiv_2111_09843.chirikovRatio`: ratio of equilibrium separation to resonance
  half-width.
- `Papers.arxiv_2111_09843.chirikovCriterion`: analytical Chirikov resonance-overlap criterion.
-/

public section

namespace Papers.arxiv_2111_09843

open scoped InnerProductSpace Topology

/-! ## Quartic Expansion and Modulated-Pendulum Reduction -/

/-- Quartic polynomial truncation of the Gaussian-beam particle Hamiltonian in Cartesian
phase-space coordinates `(u, p_u)`. -/
noncomputable def gaussianQuarticHamiltonian (b r : ℝ) (z : ℝ × ℝ) : ℝ :=
  z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (z.1 ^ 2 / r ^ 2 - z.1 ^ 4 / (2 * r ^ 4))

/-- Defining equation for `gaussianQuarticHamiltonian`. -/
theorem gaussianQuarticHamiltonian_def :
    gaussianQuarticHamiltonian = fun b r z ↦
      z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (z.1 ^ 2 / r ^ 2 - z.1 ^ 4 / (2 * r ^ 4)) := by
  rfl

/-- Evaluation lemma for `gaussianQuarticHamiltonian`. -/
@[simp]
theorem gaussianQuarticHamiltonian_apply (b r : ℝ) (z : ℝ × ℝ) :
    gaussianQuarticHamiltonian b r z =
      z.2 ^ 2 / 2 + z.1 ^ 2 / 2 - (b / (1 + b)) * (z.1 ^ 2 / r ^ 2 - z.1 ^ 4 / (2 * r ^ 4)) := by
  rfl

/-- Fréchet derivative of `gaussianQuarticHamiltonian b r` on `ℝ × ℝ`. -/
theorem hasFDerivAt_gaussianQuarticHamiltonian (b r : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (gaussianQuarticHamiltonian b r)
      ((innerSL ℝ (z.1 - (b / (1 + b)) * (2 * z.1 / r ^ 2 - 2 * z.1 ^ 3 / r ^ 4))).coprod
        (innerSL ℝ z.2)) z := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) z.1 z.1 :=
    ((hasDerivAt_pow 2 z.1).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ x ^ 2 / r ^ 2) (2 * z.1 / r ^ 2) z.1 :=
    ((hasDerivAt_pow 2 z.1).div_const (r ^ 2)).congr_deriv (by ring)
  have h4 : HasDerivAt (fun x : ℝ ↦ x ^ 4 / (2 * r ^ 4)) (2 * z.1 ^ 3 / r ^ 4) z.1 :=
    ((hasDerivAt_pow 4 z.1).div_const (2 * r ^ 4)).congr_deriv (by ring)
  have hx : HasDerivAt
      (fun x : ℝ ↦ x ^ 2 / 2 - (b / (1 + b)) * (x ^ 2 / r ^ 2 - x ^ 4 / (2 * r ^ 4)))
      (z.1 - (b / (1 + b)) * (2 * z.1 / r ^ 2 - 2 * z.1 ^ 3 / r ^ 4)) z.1 :=
    (h1.fun_sub ((h2.fun_sub h4).const_mul (b / (1 + b)))).congr_deriv (by ring)
  have hy : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) z.2 z.2 :=
    ((hasDerivAt_pow 2 z.2).div_const 2).congr_deriv (by ring)
  have hsum := (hy.hasFDerivAt.comp z hasFDerivAt_snd).add (hx.hasFDerivAt.comp z hasFDerivAt_fst)
  have hfun : ((fun y : ℝ ↦ y ^ 2 / 2) ∘ Prod.snd +
      (fun x : ℝ ↦ x ^ 2 / 2 - (b / (1 + b)) * (x ^ 2 / r ^ 2 - x ^ 4 / (2 * r ^ 4))) ∘
        Prod.fst) = gaussianQuarticHamiltonian b r := by
    funext w; simp only [gaussianQuarticHamiltonian_apply, Pi.add_apply, Function.comp_apply]; ring
  rw [hfun] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun (w : ℝ × ℝ) ↦ ?_)
  simp [mul_comm]; ring

/-- Hamilton's equations for `gaussianQuarticHamiltonian b r` under `TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_gaussianQuarticHamiltonian (b r : ℝ) (z : ℝ × ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (gaussianQuarticHamiltonian b r) z =
      (z.2, -(z.1 - (b / (1 + b)) * (2 * z.1 / r ^ 2 - 2 * z.1 ^ 3 / r ^ 4))) :=
  TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_gaussianQuarticHamiltonian b r z)

/-- Modulated-pendulum approximation to the quartic Gaussian-beam Hamiltonian in action-angle
variables `(ψ, Ψ)`. -/
noncomputable def gaussianModulatedPendulum (b Δ t ψ Ψ : ℝ) : ℝ :=
  Ψ / (1 + b) + 3 * b * Ψ ^ 2 / (4 * (1 + b)) +
    (b * Ψ / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.cos (2 * ψ)

/-- Defining equation for `gaussianModulatedPendulum`. -/
theorem gaussianModulatedPendulum_def :
    gaussianModulatedPendulum = fun b Δ t ψ Ψ ↦
      Ψ / (1 + b) + 3 * b * Ψ ^ 2 / (4 * (1 + b)) +
        (b * Ψ / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.cos (2 * ψ) := by
  rfl

/-- Evaluation lemma for `gaussianModulatedPendulum`. -/
@[simp]
theorem gaussianModulatedPendulum_apply (b Δ t ψ Ψ : ℝ) :
    gaussianModulatedPendulum b Δ t ψ Ψ =
      Ψ / (1 + b) + 3 * b * Ψ ^ 2 / (4 * (1 + b)) +
        (b * Ψ / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.cos (2 * ψ) := by
  rfl

/-- Exact trigonometric multiplet expansion of the time-modulated cosine factor. -/
theorem gaussianModulatedPendulum_multiplet_trig (b Δ t ψ : ℝ) :
    (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.cos (2 * ψ) =
      Real.cos (2 * ψ) + Δ * Real.cos (2 * ψ - coreOmega b * t) +
        Δ * Real.cos (2 * ψ + coreOmega b * t) := by
  rw [Real.cos_sub, Real.cos_add]; ring

/-- Multiplet decomposition of `gaussianModulatedPendulum` into the primary cosine harmonic
and two sideband harmonics. -/
theorem gaussianModulatedPendulum_multiplet (b Δ t ψ Ψ : ℝ) :
    gaussianModulatedPendulum b Δ t ψ Ψ =
      Ψ / (1 + b) + 3 * b * Ψ ^ 2 / (4 * (1 + b)) +
        (b * Ψ / (1 + b)) *
          (Real.cos (2 * ψ) + Δ * Real.cos (2 * ψ - coreOmega b * t) +
            Δ * Real.cos (2 * ψ + coreOmega b * t)) := by
  rw [gaussianModulatedPendulum_apply, mul_assoc (b * Ψ / (1 + b)),
    gaussianModulatedPendulum_multiplet_trig]

/-- Exact algebraic substitution of action-angle coordinates `(ψ, Ψ)` with `r = 1` and `Δ = 0`
into `gaussianQuarticHamiltonian`, separating into `gaussianModulatedPendulum b 0 t ψ Ψ` and the
quadratic-in-action higher harmonics. -/
theorem gaussianQuarticHamiltonian_actionAngle_eq {b : ℝ} (hb : -1 < b) (t ψ : ℝ)
    {Ψ : ℝ} (hΨ : 0 ≤ Ψ) :
    gaussianQuarticHamiltonian b 1
        (Real.sqrt (2 * Ψ) * Real.sin ψ, Real.sqrt (2 * Ψ) * Real.cos ψ) =
      gaussianModulatedPendulum b 0 t ψ Ψ +
        (b * Ψ ^ 2 / (1 + b)) * (-Real.cos (2 * ψ) + Real.cos (4 * ψ) / 4) := by
  have h1b : 1 + b ≠ 0 := by linarith
  have hsq : Real.sqrt (2 * Ψ) ^ 2 = 2 * Ψ := Real.sq_sqrt (by linarith)
  have hu2 : (Real.sqrt (2 * Ψ) * Real.sin ψ) ^ 2 = 2 * Ψ * Real.sin ψ ^ 2 := by rw [mul_pow, hsq]
  have hp2 : (Real.sqrt (2 * Ψ) * Real.cos ψ) ^ 2 = 2 * Ψ * Real.cos ψ ^ 2 := by rw [mul_pow, hsq]
  have hu4 : (Real.sqrt (2 * Ψ) * Real.sin ψ) ^ 4 = 4 * Ψ ^ 2 * Real.sin ψ ^ 4 := by
    calc (Real.sqrt (2 * Ψ) * Real.sin ψ) ^ 4
        = ((Real.sqrt (2 * Ψ) * Real.sin ψ) ^ 2) ^ 2 := by ring
      _ = (2 * Ψ * Real.sin ψ ^ 2) ^ 2 := by rw [hu2]
      _ = 4 * Ψ ^ 2 * Real.sin ψ ^ 4 := by ring
  have hcos_eq : Real.cos ψ ^ 2 = 1 - Real.sin ψ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq ψ]
  have hcos2 : Real.cos (2 * ψ) = 1 - 2 * Real.sin ψ ^ 2 := by
    rw [Real.cos_two_mul', hcos_eq]; ring
  have hcos4 : Real.cos (4 * ψ) = 2 * (1 - 2 * Real.sin ψ ^ 2) ^ 2 - 1 := by
    rw [show (4 : ℝ) * ψ = 2 * (2 * ψ) by ring, Real.cos_two_mul, hcos2]
  rw [gaussianQuarticHamiltonian_apply, gaussianModulatedPendulum_apply]
  dsimp only
  rw [hu2, hp2, hu4, hcos2, hcos4, hcos_eq]
  field_simp [h1b]; ring

/-- Slow averaged breathing-mode resonance Hamiltonian in canonical coordinates `(φ, Φ)`. -/
noncomputable def gaussianSlowResonanceHamiltonian (b Δ φ Φ : ℝ) : ℝ :=
  (1 / (1 + b) - coreOmega b / 2) * Φ + 3 * b * Φ ^ 2 / (4 * (1 + b)) +
    (b * Δ * Φ / (1 + b)) * Real.cos (2 * φ)

/-- Defining equation for `gaussianSlowResonanceHamiltonian`. -/
theorem gaussianSlowResonanceHamiltonian_def :
    gaussianSlowResonanceHamiltonian = fun b Δ φ Φ ↦
      (1 / (1 + b) - coreOmega b / 2) * Φ + 3 * b * Φ ^ 2 / (4 * (1 + b)) +
        (b * Δ * Φ / (1 + b)) * Real.cos (2 * φ) := by
  rfl

/-- Evaluation lemma for `gaussianSlowResonanceHamiltonian`. -/
@[simp]
theorem gaussianSlowResonanceHamiltonian_apply (b Δ φ Φ : ℝ) :
    gaussianSlowResonanceHamiltonian b Δ φ Φ =
      (1 / (1 + b) - coreOmega b / 2) * Φ + 3 * b * Φ ^ 2 / (4 * (1 + b)) +
        (b * Δ * Φ / (1 + b)) * Real.cos (2 * φ) := by
  rfl

/-- Canonical contact-transformation decomposition relating `gaussianModulatedPendulum` in `(ψ, Ψ)`
with `ψ = φ + ω t / 2` to `gaussianSlowResonanceHamiltonian` plus rapidly oscillating terms. -/
theorem gaussianModulatedPendulum_contact_decomp (b Δ t φ Φ : ℝ) :
    gaussianModulatedPendulum b Δ t (φ + coreOmega b * t / 2) Φ - coreOmega b / 2 * Φ =
      gaussianSlowResonanceHamiltonian b Δ φ Φ +
        (b * Φ / (1 + b)) *
          (Real.cos (2 * φ + coreOmega b * t) + Real.cos (2 * φ + 2 * coreOmega b * t) * Δ) := by
  rw [gaussianModulatedPendulum_apply, gaussianSlowResonanceHamiltonian_apply]
  have h2ψ : 2 * (φ + coreOmega b * t / 2) = 2 * φ + coreOmega b * t := by ring
  have htrig : 2 * Real.cos (coreOmega b * t) * Real.cos (2 * φ + coreOmega b * t) =
      Real.cos (2 * φ) + Real.cos (2 * φ + 2 * coreOmega b * t) := by
    have h1 := Real.cos_sub (2 * φ + coreOmega b * t) (coreOmega b * t)
    have h2 := Real.cos_add (2 * φ + coreOmega b * t) (coreOmega b * t)
    rw [show 2 * φ + coreOmega b * t - coreOmega b * t = 2 * φ by ring] at h1
    rw [show 2 * φ + coreOmega b * t + coreOmega b * t = 2 * φ + 2 * coreOmega b * t by ring] at h2
    linarith
  rw [h2ψ]
  linear_combination (b * Φ / (1 + b)) * Δ * htrig

/-! ## Resonance Equilibria, Separation, and Pendulum Half-Width -/

/-- Unperturbed intrinsic resonance equilibrium action `[Ψ] = 2 * (b - 1) / (3 * b)`. -/
noncomputable def gaussianPsiEq (b : ℝ) : ℝ := 2 * (b - 1) / (3 * b)

/-- Defining equation for `gaussianPsiEq`. -/
theorem gaussianPsiEq_def : gaussianPsiEq = fun b ↦ 2 * (b - 1) / (3 * b) := by rfl

/-- Evaluation lemma for `gaussianPsiEq`. -/
@[simp]
theorem gaussianPsiEq_apply (b : ℝ) : gaussianPsiEq b = 2 * (b - 1) / (3 * b) := by rfl

private theorem hasDerivAt_cos_two (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.cos (2 * u)) (-2 * Real.sin (2 * x)) x :=
  (((hasDerivAt_id x).const_mul 2).cos).congr_deriv (by simp; ring)

private theorem hasDerivAt_resHam_action {f : ℝ → ℝ} (a b c θ x : ℝ) {d : ℝ}
    (hf : ∀ y, f y = a * y + 3 * b * y ^ 2 / (4 * (1 + b)) + c * y * Real.cos (2 * θ))
    (hd : d = a + 3 * b * x / (2 * (1 + b)) + c * Real.cos (2 * θ)) :
    HasDerivAt f d x := by
  have d1 : HasDerivAt (fun y : ℝ ↦ a * y) a x :=
    ((hasDerivAt_id x).const_mul a).congr_deriv (by ring)
  have d2 : HasDerivAt (fun y : ℝ ↦ 3 * b * y ^ 2 / (4 * (1 + b)))
      (3 * b * x / (2 * (1 + b))) x := by
    refine (((hasDerivAt_pow 2 x).const_mul (3 * b)).div_const (4 * (1 + b))).congr_deriv ?_
    rw [div_eq_mul_inv, div_eq_mul_inv, show (4 : ℝ) * (1 + b) = 2 * (2 * (1 + b)) by ring,
      mul_inv]; ring
  have d3 : HasDerivAt (fun y : ℝ ↦ c * y * Real.cos (2 * θ)) (c * Real.cos (2 * θ)) x :=
    (((hasDerivAt_id x).const_mul c).mul_const (Real.cos (2 * θ))).congr_deriv (by ring)
  rw [show f = fun y ↦ a * y + 3 * b * y ^ 2 / (4 * (1 + b)) + c * y * Real.cos (2 * θ) from
    funext hf, hd]
  exact (d1.fun_add d2).fun_add d3

private theorem hasDerivAt_resHam_angle {f : ℝ → ℝ} (a b c θ x : ℝ) {d : ℝ}
    (hf : ∀ u, f u = a * x + 3 * b * x ^ 2 / (4 * (1 + b)) + c * x * Real.cos (2 * u))
    (hd : d = -2 * (c * x) * Real.sin (2 * θ)) :
    HasDerivAt f d θ := by
  rw [show f = fun u ↦ a * x + 3 * b * x ^ 2 / (4 * (1 + b)) + c * x * Real.cos (2 * u) from
    funext hf, hd]
  exact (((hasDerivAt_cos_two θ).const_mul (c * x)).const_add _).congr_deriv (by ring)

private theorem hasFDerivAt_resHam {H : ℝ × ℝ → ℝ} (a b c : ℝ) {d₁ d₂ : ℝ} {z : ℝ × ℝ}
    (hH : ∀ w, H w = a * w.2 + 3 * b * w.2 ^ 2 / (4 * (1 + b)) + c * w.2 * Real.cos (2 * w.1))
    (hd₁ : d₁ = -2 * (c * z.2) * Real.sin (2 * z.1))
    (hd₂ : d₂ = a + 3 * b * z.2 / (2 * (1 + b)) + c * Real.cos (2 * z.1)) :
    HasFDerivAt H ((innerSL ℝ d₁).coprod (innerSL ℝ d₂)) z := by
  have da : HasDerivAt (fun y : ℝ ↦ a * y + 3 * b * y ^ 2 / (4 * (1 + b)))
      (a + 3 * b * z.2 / (2 * (1 + b))) z.2 := by
    have d1 : HasDerivAt (fun y : ℝ ↦ a * y) a z.2 :=
      ((hasDerivAt_id z.2).const_mul a).congr_deriv (by ring)
    have d2 : HasDerivAt (fun y : ℝ ↦ 3 * b * y ^ 2 / (4 * (1 + b)))
        (3 * b * z.2 / (2 * (1 + b))) z.2 := by
      refine (((hasDerivAt_pow 2 z.2).const_mul (3 * b)).div_const (4 * (1 + b))).congr_deriv ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, show (4 : ℝ) * (1 + b) = 2 * (2 * (1 + b)) by ring,
        mul_inv]; ring
    exact d1.fun_add d2
  have db : HasDerivAt (fun y : ℝ ↦ c * y) c z.2 :=
    ((hasDerivAt_id z.2).const_mul c).congr_deriv (by ring)
  have hsum := (da.hasFDerivAt.comp z hasFDerivAt_snd).add
    ((db.hasFDerivAt.comp z hasFDerivAt_snd).mul
      ((hasDerivAt_cos_two z.1).hasFDerivAt.comp z hasFDerivAt_fst))
  have hfun : ((fun y : ℝ ↦ a * y + 3 * b * y ^ 2 / (4 * (1 + b))) ∘ Prod.snd +
      ((fun y : ℝ ↦ c * y) ∘ Prod.snd) * ((fun x : ℝ ↦ Real.cos (2 * x)) ∘ Prod.fst)) = H := by
    funext w; simp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, hH w]
  rw [hfun] at hsum
  refine hsum.congr_fderiv (ContinuousLinearMap.ext fun (w : ℝ × ℝ) ↦ ?_)
  rw [hd₁, hd₂]; simp [mul_comm, mul_left_comm]; ring

private theorem div_linear_eq_zero_iff {b A x : ℝ} (hb : 0 < b) :
    (A + 3 * b * x) / (2 * (1 + b)) = 0 ↔ x = -A / (3 * b) := by
  have hden : 2 * (1 + b) ≠ 0 := by linarith
  have hb0 : b ≠ 0 := hb.ne'
  rw [div_eq_zero_iff, or_iff_left hden]
  constructor
  · intro h; field_simp [hb0]; linarith
  · intro h; rw [h]; field_simp [hb0]; ring

/-- Partial derivative of `gaussianModulatedPendulum` with respect to the action `Ψ`. -/
theorem hasDerivAt_gaussianModulatedPendulum_action (b Δ t ψ Ψ : ℝ) :
    HasDerivAt (fun Ψ' ↦ gaussianModulatedPendulum b Δ t ψ Ψ')
      (1 / (1 + b) + 3 * b * Ψ / (2 * (1 + b)) +
        (b / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.cos (2 * ψ)) Ψ :=
  hasDerivAt_resHam_action (1 / (1 + b)) b
    ((b / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t))) ψ Ψ
    (fun _ ↦ by simp only [gaussianModulatedPendulum_apply]; ring) (by ring)

/-- Partial derivative of `gaussianModulatedPendulum` with respect to the angle `ψ`. -/
theorem hasDerivAt_gaussianModulatedPendulum_angle (b Δ t ψ Ψ : ℝ) :
    HasDerivAt (fun ψ' ↦ gaussianModulatedPendulum b Δ t ψ' Ψ)
      (-2 * (b * Ψ / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.sin (2 * ψ)) ψ :=
  hasDerivAt_resHam_angle (1 / (1 + b)) b
    ((b / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t))) ψ Ψ
    (fun _ ↦ by simp only [gaussianModulatedPendulum_apply]; ring) (by ring)

/-- Fréchet derivative of `gaussianModulatedPendulum b Δ t` on `ℝ × ℝ` in `(ψ, Ψ)`. -/
theorem hasFDerivAt_gaussianModulatedPendulum (b Δ t : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ gaussianModulatedPendulum b Δ t w.1 w.2)
      ((innerSL ℝ (-2 * (b * z.2 / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) *
          Real.sin (2 * z.1))).coprod
        (innerSL ℝ (1 / (1 + b) + 3 * b * z.2 / (2 * (1 + b)) +
          (b / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.cos (2 * z.1)))) z :=
  hasFDerivAt_resHam (1 / (1 + b)) b ((b / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)))
    (fun _ ↦ by simp only [gaussianModulatedPendulum_apply]; ring) (by ring) (by ring)

/-- Hamilton's equations for `gaussianModulatedPendulum b Δ t` under `TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_gaussianModulatedPendulum (b Δ t ψ Ψ : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w : ℝ × ℝ ↦ gaussianModulatedPendulum b Δ t w.1 w.2) (ψ, Ψ) =
      (1 / (1 + b) + 3 * b * Ψ / (2 * (1 + b)) +
          (b / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.cos (2 * ψ),
        2 * (b * Ψ / (1 + b)) * (1 + 2 * Δ * Real.cos (coreOmega b * t)) * Real.sin (2 * ψ)) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_gaussianModulatedPendulum b Δ t (ψ, Ψ))]
  refine Prod.ext rfl ?_; dsimp only; ring

private theorem cos_two_pi_div_two : Real.cos (2 * (Real.pi / 2)) = -1 := by
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.cos_pi]

private theorem sin_two_pi_div_two : Real.sin (2 * (Real.pi / 2)) = 0 := by
  rw [show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]

/-- Equilibrium characterization of the unperturbed modulated pendulum (`Δ = 0`) at `ψ = π / 2`. -/
theorem gaussianModulatedPendulum_eq_iff {b : ℝ} (hb : 0 < b) (t Ψ : ℝ) :
    (deriv (fun Ψ' ↦ gaussianModulatedPendulum b 0 t (Real.pi / 2) Ψ') Ψ = 0 ∧
      deriv (fun ψ' ↦ gaussianModulatedPendulum b 0 t ψ' Ψ) (Real.pi / 2) = 0) ↔
      Ψ = gaussianPsiEq b := by
  have h1b : 1 + b ≠ 0 := by linarith
  have dΨ : deriv (fun Ψ' ↦ gaussianModulatedPendulum b 0 t (Real.pi / 2) Ψ') Ψ =
      (2 * (1 - b) + 3 * b * Ψ) / (2 * (1 + b)) := by
    rw [(hasDerivAt_gaussianModulatedPendulum_action b 0 t (Real.pi / 2) Ψ).deriv,
      cos_two_pi_div_two]
    field_simp [h1b]; ring
  have dψ : deriv (fun ψ' ↦ gaussianModulatedPendulum b 0 t ψ' Ψ) (Real.pi / 2) = 0 := by
    rw [(hasDerivAt_gaussianModulatedPendulum_angle b 0 t (Real.pi / 2) Ψ).deriv,
      sin_two_pi_div_two, mul_zero]
  rw [dΨ, dψ, eq_self_iff_true, and_true, div_linear_eq_zero_iff hb, gaussianPsiEq_apply]; ring_nf

/-- Symplectic equilibrium characterization of `gaussianModulatedPendulum b 0 t` at
`ψ = π / 2`. -/
theorem hamiltonianVectorField_gaussianModulatedPendulum_eq_zero_iff {b : ℝ} (hb : 0 < b)
    (t Ψ : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w : ℝ × ℝ ↦ gaussianModulatedPendulum b 0 t w.1 w.2) (Real.pi / 2, Ψ) =
      (0, 0) ↔ Ψ = gaussianPsiEq b := by
  have h1b : 1 + b ≠ 0 := by linarith
  rw [hamiltonianVectorField_gaussianModulatedPendulum, cos_two_pi_div_two, sin_two_pi_div_two,
    Prod.mk.injEq]
  have hfst : 1 / (1 + b) + 3 * b * Ψ / (2 * (1 + b)) +
      b / (1 + b) * (1 + 2 * 0 * Real.cos (coreOmega b * t)) * -1 =
      (2 * (1 - b) + 3 * b * Ψ) / (2 * (1 + b)) := by field_simp [h1b]; ring
  rw [hfst, mul_zero, eq_self_iff_true, and_true, div_linear_eq_zero_iff hb, gaussianPsiEq_apply]
  ring_nf

/-- For `b > 0`, the intrinsic resonance equilibrium action `[Ψ]` is positive iff `b > 1`. -/
theorem gaussianPsiEq_pos_iff {b : ℝ} (hb : 0 < b) : 0 < gaussianPsiEq b ↔ 1 < b := by
  rw [gaussianPsiEq_apply, div_pos_iff_of_pos_right (by linarith : 0 < 3 * b)]
  constructor <;> intro h <;> linarith

/-- Breathing-mode resonance equilibrium action `[Φ]`. -/
noncomputable def gaussianPhiEq (b Δ : ℝ) : ℝ :=
  (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) / (3 * b)

/-- Defining equation for `gaussianPhiEq`. -/
theorem gaussianPhiEq_def :
    gaussianPhiEq = fun b Δ ↦ (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) / (3 * b) := by rfl

/-- Evaluation lemma for `gaussianPhiEq`. -/
@[simp]
theorem gaussianPhiEq_apply (b Δ : ℝ) :
    gaussianPhiEq b Δ = (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) / (3 * b) := by rfl

/-- Partial derivative of `gaussianSlowResonanceHamiltonian` with respect to action `Φ`. -/
theorem hasDerivAt_gaussianSlowResonanceHamiltonian_action (b Δ φ Φ : ℝ) :
    HasDerivAt (gaussianSlowResonanceHamiltonian b Δ φ)
      ((1 / (1 + b) - coreOmega b / 2) + 3 * b * Φ / (2 * (1 + b)) +
        (b * Δ / (1 + b)) * Real.cos (2 * φ)) Φ :=
  hasDerivAt_resHam_action (1 / (1 + b) - coreOmega b / 2) b (b * Δ / (1 + b)) φ Φ
    (fun _ ↦ by simp only [gaussianSlowResonanceHamiltonian_apply]; ring) (by ring)

/-- Partial derivative of `gaussianSlowResonanceHamiltonian` with respect to angle `φ`. -/
theorem hasDerivAt_gaussianSlowResonanceHamiltonian_angle (b Δ φ Φ : ℝ) :
    HasDerivAt (fun φ' ↦ gaussianSlowResonanceHamiltonian b Δ φ' Φ)
      (-2 * (b * Δ * Φ / (1 + b)) * Real.sin (2 * φ)) φ :=
  hasDerivAt_resHam_angle (1 / (1 + b) - coreOmega b / 2) b (b * Δ / (1 + b)) φ Φ
    (fun _ ↦ by simp only [gaussianSlowResonanceHamiltonian_apply]; ring) (by ring)

/-- Fréchet derivative of `gaussianSlowResonanceHamiltonian b Δ` on `ℝ × ℝ` in `(φ, Φ)`. -/
theorem hasFDerivAt_gaussianSlowResonanceHamiltonian (b Δ : ℝ) (z : ℝ × ℝ) :
    HasFDerivAt (fun w : ℝ × ℝ ↦ gaussianSlowResonanceHamiltonian b Δ w.1 w.2)
      ((innerSL ℝ (-2 * (b * Δ * z.2 / (1 + b)) * Real.sin (2 * z.1))).coprod
        (innerSL ℝ ((1 / (1 + b) - coreOmega b / 2) + 3 * b * z.2 / (2 * (1 + b)) +
          (b * Δ / (1 + b)) * Real.cos (2 * z.1)))) z :=
  hasFDerivAt_resHam (1 / (1 + b) - coreOmega b / 2) b (b * Δ / (1 + b))
    (fun _ ↦ by simp only [gaussianSlowResonanceHamiltonian_apply]; ring) (by ring) (by ring)

/-- Hamilton's equations for `gaussianSlowResonanceHamiltonian b Δ` under
`TauCeti.stdSymplecticForm`. -/
theorem hamiltonianVectorField_gaussianSlowResonanceHamiltonian (b Δ φ Φ : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w : ℝ × ℝ ↦ gaussianSlowResonanceHamiltonian b Δ w.1 w.2) (φ, Φ) =
      ((1 / (1 + b) - coreOmega b / 2) + 3 * b * Φ / (2 * (1 + b)) +
          (b * Δ / (1 + b)) * Real.cos (2 * φ),
        2 * (b * Δ * Φ / (1 + b)) * Real.sin (2 * φ)) := by
  rw [TauCeti.stdSymplecticForm_hamiltonianVectorField
    (hasFDerivAt_gaussianSlowResonanceHamiltonian b Δ (φ, Φ))]
  refine Prod.ext rfl ?_; dsimp only; ring

/-- Equilibrium characterization of `gaussianSlowResonanceHamiltonian b Δ` at `φ = π / 2`. -/
theorem gaussianSlowResonanceHamiltonian_eq_iff {b : ℝ} (hb : 0 < b) (Δ Φ : ℝ) :
    (deriv (gaussianSlowResonanceHamiltonian b Δ (Real.pi / 2)) Φ = 0 ∧
      deriv (fun φ' ↦ gaussianSlowResonanceHamiltonian b Δ φ' Φ) (Real.pi / 2) = 0) ↔
      Φ = gaussianPhiEq b Δ := by
  have h1b : 1 + b ≠ 0 := by linarith
  have dΦ : deriv (gaussianSlowResonanceHamiltonian b Δ (Real.pi / 2)) Φ =
      (2 - (1 + b) * coreOmega b - 2 * b * Δ + 3 * b * Φ) / (2 * (1 + b)) := by
    rw [(hasDerivAt_gaussianSlowResonanceHamiltonian_action b Δ (Real.pi / 2) Φ).deriv,
      cos_two_pi_div_two]
    field_simp [h1b]; ring
  have dφ : deriv (fun φ' ↦ gaussianSlowResonanceHamiltonian b Δ φ' Φ) (Real.pi / 2) = 0 := by
    rw [(hasDerivAt_gaussianSlowResonanceHamiltonian_angle b Δ (Real.pi / 2) Φ).deriv,
      sin_two_pi_div_two, mul_zero]
  rw [dΦ, dφ, eq_self_iff_true, and_true, div_linear_eq_zero_iff hb, gaussianPhiEq_apply]; ring_nf

/-- Symplectic equilibrium characterization of `gaussianSlowResonanceHamiltonian b Δ` at
`φ = π / 2`. -/
theorem hamiltonianVectorField_gaussianSlowResonanceHamiltonian_eq_zero_iff {b : ℝ} (hb : 0 < b)
    (Δ Φ : ℝ) :
    (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w : ℝ × ℝ ↦ gaussianSlowResonanceHamiltonian b Δ w.1 w.2) (Real.pi / 2, Φ) =
      (0, 0) ↔ Φ = gaussianPhiEq b Δ := by
  have h1b : 1 + b ≠ 0 := by linarith
  rw [hamiltonianVectorField_gaussianSlowResonanceHamiltonian, cos_two_pi_div_two,
    sin_two_pi_div_two, Prod.mk.injEq]
  have hfst : (1 / (1 + b) - coreOmega b / 2) + 3 * b * Φ / (2 * (1 + b)) +
      (b * Δ / (1 + b)) * -1 =
      (2 - (1 + b) * coreOmega b - 2 * b * Δ + 3 * b * Φ) / (2 * (1 + b)) := by
    field_simp [h1b]; ring
  rw [hfst, mul_zero, eq_self_iff_true, and_true, div_linear_eq_zero_iff hb, gaussianPhiEq_apply]
  ring_nf

/-- Key frequency lower bound `(1 + b) * coreOmega b > 2` for every `b > 0`. -/
theorem coreOmega_mul_one_add_gt_two {b : ℝ} (hb : 0 < b) : 2 < (1 + b) * coreOmega b := by
  have hb1 : -1 < b := by linarith
  have h1b : 1 + b ≠ 0 := by linarith
  have hsq : ((1 + b) * coreOmega b) ^ 2 = 2 * (1 + b) * (2 + b) := by
    rw [mul_pow, coreOmega_sq hb1]; field_simp [h1b]
  have hpos : 0 < (1 + b) * coreOmega b := mul_pos (by linarith) (coreOmega_pos hb1)
  nlinarith

/-- Strict positivity of the numerator factor `coreOmega b + b * (coreOmega b + 2 * Δ) - 2`
for all `b > 0` and `Δ ≥ 0`. -/
theorem coreOmega_denom_pos {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 ≤ Δ) :
    0 < coreOmega b + b * (coreOmega b + 2 * Δ) - 2 := by
  have hgt := coreOmega_mul_one_add_gt_two hb
  have hΔb : 0 ≤ 2 * b * Δ := by positivity
  linarith

/-- Unconditional strict positivity of the breathing equilibrium action `[Φ]` for all `b > 0`
and `Δ ≥ 0`. -/
theorem gaussianPhiEq_pos {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 ≤ Δ) : 0 < gaussianPhiEq b Δ := by
  rw [gaussianPhiEq_apply]; exact div_pos (coreOmega_denom_pos hb hΔ) (by linarith)

/-- Signed action-space separation `[Φ] - [Ψ]` between the breathing-mode and intrinsic
resonance equilibria. -/
noncomputable def gaussianResonanceDist (b Δ : ℝ) : ℝ :=
  (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) / (3 * b)

/-- Defining equation for `gaussianResonanceDist`. -/
theorem gaussianResonanceDist_def :
    gaussianResonanceDist = fun b Δ ↦
      (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) / (3 * b) := by
  rfl

/-- Evaluation lemma for `gaussianResonanceDist`. -/
@[simp]
theorem gaussianResonanceDist_apply (b Δ : ℝ) :
    gaussianResonanceDist b Δ = (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) / (3 * b) := by
  rfl

/-- Difference of equilibrium actions equals `gaussianResonanceDist b Δ` for `b ≠ 0`. -/
theorem gaussianPhiEq_sub_gaussianPsiEq {b : ℝ} (hb : b ≠ 0) (Δ : ℝ) :
    gaussianPhiEq b Δ - gaussianPsiEq b = gaussianResonanceDist b Δ := by
  simp only [gaussianPhiEq_apply, gaussianPsiEq_apply, gaussianResonanceDist_apply]
  field_simp [hb]; ring

/-- Resonance half-width `δΦ` of the breathing-mode separatrix in the pendulum approximation. -/
noncomputable def gaussianHalfWidth (b Δ : ℝ) : ℝ :=
  Real.sqrt (8 * Δ * gaussianPhiEq b Δ / 3)

/-- Defining equation for `gaussianHalfWidth`. -/
theorem gaussianHalfWidth_def :
    gaussianHalfWidth = fun b Δ ↦ Real.sqrt (8 * Δ * gaussianPhiEq b Δ / 3) := by
  rfl

/-- Evaluation lemma for `gaussianHalfWidth`. -/
@[simp]
theorem gaussianHalfWidth_apply (b Δ : ℝ) :
    gaussianHalfWidth b Δ = Real.sqrt (8 * Δ * gaussianPhiEq b Δ / 3) := by
  rfl

/-- Strict positivity of `gaussianHalfWidth b Δ` for `b > 0` and `Δ > 0`. -/
theorem gaussianHalfWidth_pos {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 < Δ) :
    0 < gaussianHalfWidth b Δ := by
  rw [gaussianHalfWidth_apply]
  exact Real.sqrt_pos.mpr (by have := gaussianPhiEq_pos hb hΔ.le; positivity)

/-- Exact pendulum half-width formula linking the coupling amplitude and anharmonic curvature to
`gaussianHalfWidth b Δ`. -/
theorem gaussianHalfWidth_eq_pendulum {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 ≤ Δ) :
    2 * Real.sqrt ((b * Δ * gaussianPhiEq b Δ / (1 + b)) * (2 * (1 + b) / (3 * b))) =
      gaussianHalfWidth b Δ := by
  have hb0 : b ≠ 0 := hb.ne'
  have h1b : 1 + b ≠ 0 := by linarith
  have hrad : (b * Δ * gaussianPhiEq b Δ / (1 + b)) * (2 * (1 + b) / (3 * b)) =
      2 * Δ * gaussianPhiEq b Δ / 3 := by field_simp [hb0, h1b]
  have hnonneg : 0 ≤ 2 * Δ * gaussianPhiEq b Δ / 3 := by
    have := gaussianPhiEq_pos hb hΔ; positivity
  have h4 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad, gaussianHalfWidth_apply]
  nth_rw 1 [h4]
  rw [← Real.sqrt_mul' 4 hnonneg,
    show 4 * (2 * Δ * gaussianPhiEq b Δ / 3) = 8 * Δ * gaussianPhiEq b Δ / 3 by ring]

/-! ## Chirikov Overlap Criterion and Threshold Analysis -/

/-- Left-hand side of the analytical Chirikov resonance-overlap criterion `([Φ] - [Ψ]) / δΦ`. -/
noncomputable def chirikovRatio (b Δ : ℝ) : ℝ :=
  (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) /
    (2 * Real.sqrt 2 * Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)))

/-- Defining equation for `chirikovRatio`. -/
theorem chirikovRatio_def :
    chirikovRatio = fun b Δ ↦
      (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) /
        (2 * Real.sqrt 2 *
          Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2))) := by rfl

/-- Evaluation lemma for `chirikovRatio`. -/
@[simp]
theorem chirikovRatio_apply (b Δ : ℝ) :
    chirikovRatio b Δ =
      (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) /
        (2 * Real.sqrt 2 *
          Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2))) := by rfl

/-- Analytical Chirikov resonance-overlap criterion for global chaos in a Gaussian beam. -/
def chirikovCriterion (b Δ : ℝ) : Prop := chirikovRatio b Δ ≤ 1 ∧ 1 < b ∧ 0 < Δ

/-- Defining equation for `chirikovCriterion`. -/
theorem chirikovCriterion_def :
    chirikovCriterion = fun b Δ ↦ chirikovRatio b Δ ≤ 1 ∧ 1 < b ∧ 0 < Δ := by rfl

/-- Equivalence characterization for `chirikovCriterion`. -/
@[simp]
theorem chirikovCriterion_iff (b Δ : ℝ) :
    chirikovCriterion b Δ ↔ chirikovRatio b Δ ≤ 1 ∧ 1 < b ∧ 0 < Δ := by rfl

/-- The Chirikov criterion fails whenever `Δ ≤ 0` (the integrable and non-positive domain). -/
theorem not_chirikovCriterion_of_nonpos {b Δ : ℝ} (hΔ : Δ ≤ 0) : ¬ chirikovCriterion b Δ :=
  fun h ↦ absurd h.2.2 (not_lt.mpr hΔ)

/-- At `Δ = 0` (integrable stationary core), the Chirikov criterion does not hold. -/
theorem not_chirikovCriterion_zero (b : ℝ) : ¬ chirikovCriterion b 0 :=
  not_chirikovCriterion_of_nonpos le_rfl

private theorem chirikov_den_sq {b Δ : ℝ}
    (h : 0 ≤ b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)) :
    (2 * Real.sqrt 2 * Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2))) ^ 2 =
      8 * b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) := by
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt h]; ring

/-- Identity equating `chirikovRatio b Δ` with `gaussianResonanceDist b Δ / gaussianHalfWidth b Δ`
for `b > 0` and `Δ > 0`. -/
theorem chirikovRatio_eq_dist_div_halfWidth {b Δ : ℝ} (hb : 0 < b) (hΔ : 0 < Δ) :
    chirikovRatio b Δ = gaussianResonanceDist b Δ / gaussianHalfWidth b Δ := by
  have hb0 : b ≠ 0 := hb.ne'
  have hhw : gaussianHalfWidth b Δ = (2 * Real.sqrt 2 / (3 * b)) *
      Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)) := by
    rw [gaussianHalfWidth_apply, gaussianPhiEq_apply]
    have hfac : 8 * Δ * ((coreOmega b + b * (coreOmega b + 2 * Δ) - 2) / (3 * b)) / 3 =
        (8 / (9 * b ^ 2)) * (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)) := by
      field_simp [hb0]; ring
    rw [hfac, Real.sqrt_mul (by positivity)]
    have hcoeff : Real.sqrt (8 / (9 * b ^ 2)) = 2 * Real.sqrt 2 / (3 * b) := by
      rw [show (8 : ℝ) / (9 * b ^ 2) = (2 / (3 * b)) ^ 2 * 2 by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]; ring
    rw [hcoeff]
  rw [hhw, gaussianResonanceDist_apply, chirikovRatio_apply]
  field_simp [hb0]

/-- Threshold equivalence at `b = 1`: `chirikovRatio 1 Δ ≤ 1` iff `(√3 - 1) / 3 ≤ Δ`. -/
theorem chirikovRatio_one_le_one_iff {Δ : ℝ} (hΔ : 0 < Δ) :
    chirikovRatio 1 Δ ≤ 1 ↔ (Real.sqrt 3 - 1) / 3 ≤ Δ := by
  have hω1 : coreOmega 1 = Real.sqrt 3 := by rw [coreOmega_apply]; norm_num
  have h3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3_gt : 1 < Real.sqrt 3 := by nlinarith [Real.sqrt_nonneg 3]
  let u : ℝ := Real.sqrt 3 - 1
  have hu : 0 < u := sub_pos.mpr h3_gt
  let R : ℝ := Real.sqrt (Δ * (u + Δ))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (mul_pos hΔ (add_pos hu hΔ))
  have hR_sq : R ^ 2 = Δ * (u + Δ) := Real.sq_sqrt (mul_nonneg hΔ.le (add_pos hu hΔ).le)
  have hratio : chirikovRatio 1 Δ = (u + Δ) / (2 * R) := by
    rw [chirikovRatio_apply, hω1]
    have hnum : Real.sqrt 3 + 1 * (Real.sqrt 3 + 2 * Δ - 2) = 2 * (u + Δ) := by
      dsimp only [u]; ring
    have hrad : 1 * Δ * (Real.sqrt 3 + 1 * (Real.sqrt 3 + 2 * Δ) - 2) = 2 * (Δ * (u + Δ)) := by
      dsimp only [u]; ring
    rw [hnum, hrad, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hden : 2 * Real.sqrt 2 * (Real.sqrt 2 * R) = 4 * R := by
      calc 2 * Real.sqrt 2 * (Real.sqrt 2 * R) = 2 * (Real.sqrt 2 * Real.sqrt 2) * R := by ring
        _ = 4 * R := by rw [h2]; ring
    change 2 * (u + Δ) / (2 * Real.sqrt 2 * (Real.sqrt 2 * R)) = (u + Δ) / (2 * R)
    rw [hden]; ring
  rw [hratio, div_le_one (by positivity)]
  constructor
  · intro hle
    have hsq : (u + Δ) ^ 2 ≤ (2 * R) ^ 2 := by nlinarith
    rw [mul_pow, hR_sq] at hsq
    have hfac : 0 ≤ (u + Δ) * (3 * Δ - u) := by linarith
    have hdiff : 0 ≤ 3 * Δ - u := nonneg_of_mul_nonneg_right hfac (by linarith)
    dsimp only [u] at hdiff; linarith
  · intro hge
    have hdiff : 0 ≤ 3 * Δ - u := by dsimp only [u]; linarith
    have hfac : 0 ≤ (u + Δ) * (3 * Δ - u) := mul_nonneg (by linarith) hdiff
    have hsq : (u + Δ) ^ 2 ≤ (2 * R) ^ 2 := by rw [mul_pow, hR_sq]; linarith
    nlinarith

private theorem zero_dist_factor_eq {b : ℝ} (hb : 0 < b) :
    (coreOmega b + b * (coreOmega b - 2)) * ((1 + b) * coreOmega b + 2 * b) =
      -2 * ((b - (3 + Real.sqrt 17) / 2) * (b - (3 - Real.sqrt 17) / 2)) := by
  have h1b : 1 + b ≠ 0 := by linarith
  have hsq : ((1 + b) * coreOmega b) ^ 2 = 2 * (1 + b) * (2 + b) := by
    rw [mul_pow, coreOmega_sq (by linarith)]; field_simp [h1b]
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  calc (coreOmega b + b * (coreOmega b - 2)) * ((1 + b) * coreOmega b + 2 * b)
      = ((1 + b) * coreOmega b) ^ 2 - (2 * b) ^ 2 := by ring
    _ = 2 * (1 + b) * (2 + b) - (2 * b) ^ 2 := by rw [hsq]
    _ = -2 * (b ^ 2 - 3 * b + (9 - Real.sqrt 17 ^ 2) / 4) := by rw [h17]; ring
    _ = -2 * ((b - (3 + Real.sqrt 17) / 2) * (b - (3 - Real.sqrt 17) / 2)) := by ring

/-- Exact zero-separation root in the `Δ → 0` limit for `b > 0`:
`coreOmega b + b * (coreOmega b - 2) = 0 ↔ b = (3 + √17) / 2`. -/
theorem chirikovRatio_zero_dist_root {b : ℝ} (hb : 0 < b) :
    coreOmega b + b * (coreOmega b - 2) = 0 ↔ b = (3 + Real.sqrt 17) / 2 := by
  have h17_gt : 4 < Real.sqrt 17 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num), Real.sqrt_nonneg 17]
  constructor
  · intro h0
    have hfac := zero_dist_factor_eq hb
    rw [h0, zero_mul] at hfac
    have hprod : (b - (3 + Real.sqrt 17) / 2) * (b - (3 - Real.sqrt 17) / 2) = 0 := by linarith
    rcases mul_eq_zero.mp hprod with hr | hr <;> linarith
  · intro hb_eq; subst hb_eq
    have hsum_pos : 0 < (1 + (3 + Real.sqrt 17) / 2) * coreOmega ((3 + Real.sqrt 17) / 2) +
        2 * ((3 + Real.sqrt 17) / 2) := by
      have := coreOmega_pos (by linarith : -1 < (3 + Real.sqrt 17) / 2); positivity
    have hfac := zero_dist_factor_eq hb
    rw [sub_self, zero_mul, mul_zero] at hfac
    exact (mul_eq_zero.mp hfac).resolve_right hsum_pos.ne'

/-- Positivity characterization of the `Δ = 0` equilibrium separation numerator for `b > 0`:
`0 < coreOmega b + b * (coreOmega b - 2) ↔ b < (3 + √17) / 2`. -/
theorem chirikovRatio_zero_dist_pos_iff {b : ℝ} (hb : 0 < b) :
    0 < coreOmega b + b * (coreOmega b - 2) ↔ b < (3 + Real.sqrt 17) / 2 := by
  have hsum_pos : 0 < (1 + b) * coreOmega b + 2 * b := by
    have := coreOmega_pos (by linarith : -1 < b); positivity
  have h17_gt : 4 < Real.sqrt 17 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num), Real.sqrt_nonneg 17]
  have hfac := zero_dist_factor_eq hb
  constructor
  · intro hpos
    have hmul_pos := mul_pos hpos hsum_pos; rw [hfac] at hmul_pos; nlinarith
  · intro hlt
    have hprod_neg : (b - (3 + Real.sqrt 17) / 2) * (b - (3 - Real.sqrt 17) / 2) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hmul_pos : 0 < (coreOmega b + b * (coreOmega b - 2)) * ((1 + b) * coreOmega b + 2 * b) :=
      by rw [hfac]; linarith
    exact pos_of_mul_pos_left hmul_pos hsum_pos.le

/-- Non-positivity characterization of the `Δ = 0` separation numerator for `b > 0`:
`coreOmega b + b * (coreOmega b - 2) ≤ 0 ↔ (3 + √17) / 2 ≤ b`. -/
theorem chirikovRatio_zero_dist_nonpos_iff {b : ℝ} (hb : 0 < b) :
    coreOmega b + b * (coreOmega b - 2) ≤ 0 ↔ (3 + Real.sqrt 17) / 2 ≤ b := by
  rw [← not_lt, chirikovRatio_zero_dist_pos_iff hb, not_lt]

/-- For every `b ≥ (3 + √17) / 2` and `Δ > 0`, `chirikovRatio b Δ < 1 / 2` and
`chirikovCriterion b Δ` holds unconditionally, showing the Eq. (34) overlap curve asymptotes to
the finite threshold `(3 + √17) / 2` rather than `b → ∞` as `Δ → 0⁺`. -/
theorem chirikovRatio_lt_half_of_ge {b Δ : ℝ} (hb : (3 + Real.sqrt 17) / 2 ≤ b)
    (hΔ : 0 < Δ) :
    chirikovRatio b Δ < 1 / 2 ∧ chirikovCriterion b Δ := by
  have h17_gt : 4 < Real.sqrt 17 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num), Real.sqrt_nonneg 17]
  have hb1 : 1 < b := by linarith
  have hb0 : 0 < b := by linarith
  have hc0 : coreOmega b + b * (coreOmega b - 2) ≤ 0 :=
    (chirikovRatio_zero_dist_nonpos_iff hb0).mpr hb
  have hd0 : 0 < (1 + b) * coreOmega b - 2 := by
    have := coreOmega_mul_one_add_gt_two hb0; linarith
  have hrad : 0 < b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) := by
    have := coreOmega_denom_pos hb0 hΔ.le; positivity
  set den : ℝ :=
    2 * Real.sqrt 2 * Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2))
  have hden_pos : 0 < den := by positivity
  have hden_sq : den ^ 2 = 8 * b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) :=
    chirikov_den_sq hrad.le
  set num : ℝ := coreOmega b + b * (coreOmega b + 2 * Δ - 2)
  have hnum_le : num ≤ 2 * b * Δ := by dsimp only [num]; linarith
  have hratio_lt : chirikovRatio b Δ < 1 / 2 := by
    rw [chirikovRatio_apply]
    change num / den < 1 / 2
    rw [div_lt_div_iff₀ hden_pos (by norm_num : (0 : ℝ) < 2), one_mul]
    by_cases hnum_pos : 0 < num
    · have h2num_sq : (num * 2) ^ 2 ≤ (4 * b * Δ) ^ 2 := by nlinarith
      have hden_gt : (4 * b * Δ) ^ 2 < den ^ 2 := by
        rw [hden_sq]
        have hgap : 0 < 8 * b * Δ * ((1 + b) * coreOmega b - 2) := by positivity
        nlinarith [show coreOmega b + b * (coreOmega b + 2 * Δ) - 2 =
          ((1 + b) * coreOmega b - 2) + 2 * b * Δ by ring]
      nlinarith
    · linarith
  exact ⟨hratio_lt, hratio_lt.le.trans (by norm_num), hb1, hΔ⟩

/-- Explicit counterexample at `(b, Δ) = (4, 0.0001)`: `chirikovRatio 4 0.0001 < 0` and
`chirikovCriterion 4 0.0001` holds. -/
theorem chirikovRatio_four_small_delta :
    chirikovRatio 4 0.0001 < 0 ∧ chirikovCriterion 4 0.0001 := by
  have h4_ge : (3 + Real.sqrt 17) / 2 ≤ (4 : ℝ) := by
    have h17_le : Real.sqrt 17 < 5 := by
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num), Real.sqrt_nonneg 17]
    linarith
  have hcrit := (chirikovRatio_lt_half_of_ge h4_ge (by norm_num : (0 : ℝ) < 0.0001)).2
  have hω_sq : coreOmega 4 ^ 2 = 12 / 5 := by rw [coreOmega_sq (by norm_num)]; norm_num
  have hω_pos : 0 < coreOmega 4 := coreOmega_pos (by norm_num)
  have hω_hi : coreOmega 4 < 1.55 := by nlinarith
  have hnum_neg : coreOmega 4 + 4 * (coreOmega 4 + 2 * 0.0001 - 2) < 0 := by linarith
  have hrad : 0 < 4 * 0.0001 * (coreOmega 4 + 4 * (coreOmega 4 + 2 * 0.0001) - 2) := by
    have := coreOmega_denom_pos (by norm_num : (0 : ℝ) < 4) (by norm_num : (0 : ℝ) ≤ 0.0001)
    positivity
  have hden_pos : 0 < 2 * Real.sqrt 2 *
      Real.sqrt (4 * 0.0001 * (coreOmega 4 + 4 * (coreOmega 4 + 2 * 0.0001) - 2)) := by
    positivity
  rw [chirikovRatio_apply]
  exact ⟨div_neg_of_neg_of_pos hnum_neg hden_pos, hcrit⟩

/-- Disproof of the universal small-`Δ` divergence statement (`notes.tex:451`): it is false that
every `b > 1` exits the Chirikov overlap region for sufficiently small `Δ > 0`. -/
theorem not_chirikovCriterion_diverge_all_b :
    ¬ (∀ b : ℝ, 1 < b → ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ¬ chirikovCriterion b Δ) := by
  intro hall
  have h17_le : Real.sqrt 17 < 5 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 17 by norm_num), Real.sqrt_nonneg 17]
  obtain ⟨Δ₀, hΔ₀, hfor⟩ := hall 4 (by norm_num)
  let Δ : ℝ := min (Δ₀ / 2) 1
  have hΔ_pos : 0 < Δ := lt_min (by positivity) (by norm_num)
  have hΔ_lt : Δ < Δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  exact hfor Δ hΔ_pos hΔ_lt (chirikovRatio_lt_half_of_ge (by linarith) hΔ_pos).2

/-- Divergence to `+∞` of `chirikovRatio b Δ` as `Δ → 0⁺` for every `0 < b < (3 + √17) / 2`. -/
theorem tendsto_chirikovRatio_atTop_of_lt {b : ℝ} (hb : 0 < b)
    (hlt : b < (3 + Real.sqrt 17) / 2) :
    Filter.Tendsto (chirikovRatio b) (𝓝[>] 0) Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro M
  let c₀ : ℝ := coreOmega b + b * (coreOmega b - 2)
  have hc₀ : 0 < c₀ := (chirikovRatio_zero_dist_pos_iff hb).mpr hlt
  let d₀ : ℝ := (1 + b) * coreOmega b - 2
  have hd₀ : 0 < d₀ := by have := coreOmega_mul_one_add_gt_two hb; dsimp only [d₀]; linarith
  let M₁ : ℝ := max M 1
  have hM₁ : 0 < M₁ := by positivity
  let Δ₀ : ℝ := min 1 (c₀ ^ 2 / (8 * b * (d₀ + 2 * b) * M₁ ^ 2))
  have hΔ₀ : 0 < Δ₀ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hΔ₀] with Δ hΔ
  have hΔ_pos : 0 < Δ := hΔ.1
  have hΔ_lt₁ : Δ < 1 := lt_of_lt_of_le hΔ.2 (min_le_left _ _)
  have hΔ_lt₂ : Δ < c₀ ^ 2 / (8 * b * (d₀ + 2 * b) * M₁ ^ 2) :=
    lt_of_lt_of_le hΔ.2 (min_le_right _ _)
  have hrad_pos : 0 < b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) := by
    have := coreOmega_denom_pos hb hΔ_pos.le; positivity
  have hden_pos : 0 < 2 * Real.sqrt 2 *
      Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)) := by positivity
  have hden_sq := chirikov_den_sq hrad_pos.le
  have hmul_lt : 8 * b * (d₀ + 2 * b) * M₁ ^ 2 * Δ < c₀ ^ 2 :=
    (lt_div_iff₀' (by positivity : 0 < 8 * b * (d₀ + 2 * b) * M₁ ^ 2)).mp hΔ_lt₂
  have hden_le : 8 * b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2) ≤
      8 * b * (d₀ + 2 * b) * Δ := by
    have hbd : coreOmega b + b * (coreOmega b + 2 * Δ) - 2 ≤ d₀ + 2 * b := by
      dsimp only [d₀]; nlinarith
    calc 8 * b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)
        ≤ 8 * b * Δ * (d₀ + 2 * b) := mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = 8 * b * (d₀ + 2 * b) * Δ := by ring
  have hnum_ge : c₀ ≤ coreOmega b + b * (coreOmega b + 2 * Δ - 2) := by dsimp only [c₀]; nlinarith
  have hsq_le : (M₁ * (2 * Real.sqrt 2 *
        Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)))) ^ 2 ≤
      (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) ^ 2 := by
    calc (M₁ * (2 * Real.sqrt 2 *
            Real.sqrt (b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)))) ^ 2
        = M₁ ^ 2 * (8 * b * Δ * (coreOmega b + b * (coreOmega b + 2 * Δ) - 2)) := by
          rw [mul_pow, hden_sq]
      _ ≤ M₁ ^ 2 * (8 * b * (d₀ + 2 * b) * Δ) := mul_le_mul_of_nonneg_left hden_le (by positivity)
      _ = 8 * b * (d₀ + 2 * b) * M₁ ^ 2 * Δ := by ring
      _ ≤ c₀ ^ 2 := hmul_lt.le
      _ ≤ (coreOmega b + b * (coreOmega b + 2 * Δ - 2)) ^ 2 := by nlinarith
  have hnum_pos : 0 < coreOmega b + b * (coreOmega b + 2 * Δ - 2) := by linarith
  exact (le_max_left M 1).trans ((le_div_iff₀ hden_pos).mpr (by nlinarith))

/-- Absence of Chirikov overlap for sufficiently small pulsation amplitude `Δ > 0` whenever
`0 < b < (3 + √17) / 2`. -/
theorem not_chirikovCriterion_of_small_delta {b : ℝ} (hb : 0 < b)
    (hlt : b < (3 + Real.sqrt 17) / 2) :
    ∃ Δ₀ > 0, ∀ Δ, 0 < Δ → Δ < Δ₀ → ¬ chirikovCriterion b Δ := by
  have hev : ∀ᶠ Δ in 𝓝[>] (0 : ℝ), 1 < chirikovRatio b Δ :=
    (tendsto_chirikovRatio_atTop_of_lt hb hlt) (Filter.eventually_gt_atTop 1)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨ε, hε, hsub⟩
  refine ⟨ε, hε, fun Δ hΔ₀ hΔε hcrit ↦ absurd hcrit.1 (not_le_of_gt (hsub ?_))⟩
  exact ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hΔ₀]; exact hΔε, hΔ₀⟩

/-- Concrete numerical threshold verification (`Δ = 0.01`): at `b = 2.2`, `chirikovRatio`
strictly exceeds `1`. -/
theorem chirikovRatio_2_2_001_gt_one : 1 < chirikovRatio 2.2 0.01 := by
  have hω_pos : 0 < coreOmega 2.2 := coreOmega_pos (by norm_num)
  have hω_sq : coreOmega 2.2 ^ 2 = 21 / 8 := by rw [coreOmega_sq (by norm_num)]; norm_num
  have hω_lo : 1.62 < coreOmega 2.2 := by nlinarith
  have hω_hi : coreOmega 2.2 < 1.63 := by nlinarith
  have hrad_pos : 0 < 2.2 * 0.01 * (coreOmega 2.2 + 2.2 * (coreOmega 2.2 + 2 * 0.01) - 2) := by
    nlinarith
  have hden_pos : 0 < 2 * Real.sqrt 2 *
      Real.sqrt (2.2 * 0.01 * (coreOmega 2.2 + 2.2 * (coreOmega 2.2 + 2 * 0.01) - 2)) := by
    positivity
  have hden_sq := chirikov_den_sq hrad_pos.le
  have hnum_lo : 0.828 < coreOmega 2.2 + 2.2 * (coreOmega 2.2 + 2 * 0.01 - 2) := by linarith
  have hden_hi : 8 * 2.2 * 0.01 * (coreOmega 2.2 + 2.2 * (coreOmega 2.2 + 2 * 0.01) - 2) < 0.574 :=
    by linarith
  rw [chirikovRatio_apply]; exact (one_lt_div hden_pos).mpr (by nlinarith)

/-- At `(b, Δ) = (2.2, 0.01)`, the analytical Chirikov criterion fails. -/
theorem not_chirikovCriterion_2_2_001 : ¬ chirikovCriterion 2.2 0.01 := fun h ↦
  absurd h.1 (not_le_of_gt chirikovRatio_2_2_001_gt_one)

/-- Concrete numerical threshold verification (`Δ = 0.01`): at `b = 2.3`, `chirikovRatio`
is strictly below `1`. -/
theorem chirikovRatio_2_3_001_lt_one : chirikovRatio 2.3 0.01 < 1 := by
  have hω_pos : 0 < coreOmega 2.3 := coreOmega_pos (by norm_num)
  have hω_sq : coreOmega 2.3 ^ 2 = 86 / 33 := by rw [coreOmega_sq (by norm_num)]; norm_num
  have hω_lo : 1.614 < coreOmega 2.3 := by nlinarith
  have hω_hi : coreOmega 2.3 < 1.615 := by nlinarith
  have hrad_pos : 0 < 2.3 * 0.01 * (coreOmega 2.3 + 2.3 * (coreOmega 2.3 + 2 * 0.01) - 2) := by
    nlinarith
  have hden_pos : 0 < 2 * Real.sqrt 2 *
      Real.sqrt (2.3 * 0.01 * (coreOmega 2.3 + 2.3 * (coreOmega 2.3 + 2 * 0.01) - 2)) := by
    positivity
  have hden_sq := chirikov_den_sq hrad_pos.le
  have hnum_pos : 0 < coreOmega 2.3 + 2.3 * (coreOmega 2.3 + 2 * 0.01 - 2) := by linarith
  have hnum_hi : coreOmega 2.3 + 2.3 * (coreOmega 2.3 + 2 * 0.01 - 2) < 0.7755 := by linarith
  have hden_lo : 0.6204 < 8 * 2.3 * 0.01 * (coreOmega 2.3 + 2.3 * (coreOmega 2.3 + 2 * 0.01) - 2) :=
    by linarith
  rw [chirikovRatio_apply]; exact (div_lt_one hden_pos).mpr (by nlinarith)

/-- At `(b, Δ) = (2.3, 0.01)`, the analytical Chirikov criterion holds. -/
theorem chirikovCriterion_2_3_001 : chirikovCriterion 2.3 0.01 :=
  ⟨chirikovRatio_2_3_001_lt_one.le, by norm_num, by norm_num⟩

end Papers.arxiv_2111_09843
