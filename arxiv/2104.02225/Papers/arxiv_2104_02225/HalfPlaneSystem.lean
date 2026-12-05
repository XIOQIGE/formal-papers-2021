module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Boris Khesin and Hanchun Wang,
"The Golden Ratio and Hydrodynamics", arXiv:2104.02225 (v1),
https://arxiv.org/abs/2104.02225. Original paper copyright (c) 2021 Boris Khesin and
Hanchun Wang, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.FluidVortexInstability.HalfPlaneVortex

import PaperLib.Analysis.ODE.CompactExit
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Two Point Vortices in the Upper Half-Plane: Invariants, Instantaneous Stops, and Global Flow

This module formalizes the two-vortex upper half-plane mechanics of Boris Khesin and Hanchun Wang,
*The Golden Ratio and Hydrodynamics* (`arXiv:2104.02225v1`), under standard Lean axioms. Building
on `PaperLib.Analysis.FluidVortexInstability.HalfPlaneVortex` and
`PaperLib.Analysis.ODE.CompactExit`, we establish:

1. The two-vortex Routh–Kirchhoff Hamiltonian $\mathcal{H}(z_1, z_2)$, bridged to
   `TauCeti.PDE.halfPlaneVortexHamiltonian` on `Fin 2`, its coordinate logarithmic-power formula,
   the Noether horizontal impulse $P = \Gamma_1 y_1 + \Gamma_2 y_2$, and the dimensionless
   interaction parameters $W$ (normalized, equal-magnitude unnormalized, and general strength-ratio
   $W(\lambda)$) together with their translation invariance, positive scaling invariance, and
   conservation along trajectories.
2. Exact rational coordinate expressions for the vertical and horizontal velocity components
   $(\dot{x}_j, \dot{y}_j)$ of two vortices in the open upper half-plane, proving that each vortex
   velocity is horizontal if and only if the vortices share a common vertical line $x_1 = x_2$.
3. Characterization of instantaneous stops (cusp points $\dot{z}_1 = 0$) by vertical alignment
   $x_1 = x_2$ together with the height-ratio law
   $y_1 = \bigl(2 \lambda + \sqrt{4 \lambda^2 + 1}\bigr) y_2$ ($\lambda = \Gamma_2 / \Gamma_1$),
   and non-simultaneity of stops via the explicit nonzero horizontal velocity of the companion
   vortex.
4. Global-in-time existence and uniqueness on $\mathbb{R}$ of collision-free and boundary-avoiding
   trajectories for every upper half-plane vortex pair $\Gamma = (\gamma, \gamma)$ and vortex dipole
   $\Gamma = (\gamma, -\gamma)$ with $\gamma \neq 0$.

## Main declarations

* `Papers.arxiv_2104_02225.twoVortexHalfPlaneHamiltonian`,
  `Papers.arxiv_2104_02225.twoVortexHalfPlaneHamiltonian_eq`,
  `Papers.arxiv_2104_02225.twoVortexHalfPlaneHamiltonian_eq_coord_log`,
  `Papers.arxiv_2104_02225.exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_div`,
  `Papers.arxiv_2104_02225.exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_pair`,
  `Papers.arxiv_2104_02225.exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_dipole`: two-vortex
  half-plane Hamiltonian, logarithmic-power coordinate form, and exponential rational evaluations.
* `Papers.arxiv_2104_02225.twoVortexNoetherImpulse`,
  `Papers.arxiv_2104_02225.vortexInteractionParam`,
  `Papers.arxiv_2104_02225.vortexInteractionParam_pair_eq`,
  `Papers.arxiv_2104_02225.vortexInteractionParam_dipole_eq`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam`,
  `Papers.arxiv_2104_02225.generalInteractionParam`,
  `Papers.arxiv_2104_02225.generalInteractionParam_add_ofReal`,
  `Papers.arxiv_2104_02225.generalInteractionParam_smul_pos`,
  `Papers.arxiv_2104_02225.generalInteractionParam_eq_of_trajectory`,
  `Papers.arxiv_2104_02225.vortexInteractionParam_eq_of_trajectory`: Noether impulse and
  dimensionless interaction parameters with rational forms, symmetries, and trajectory conservation.
* `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_im`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_im`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_im_eq_zero_of_re_eq`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_im_eq_zero_iff`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_im_eq_zero_iff`: vertical velocity
  formulas and horizontal-motion criterion along a vertical line $x_1 = x_2$.
* `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_re`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_re`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_re_of_re_eq`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_eq_zero_iff`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_eq_zero_iff`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_of_zero_eq_zero`,
  `Papers.arxiv_2104_02225.not_both_halfPlaneVortexVelocity_eq_zero`: horizontal velocity
  formulas, instantaneous-stop height-ratio characterization, and impossibility of simultaneous
  stops.
* `Papers.arxiv_2104_02225.existsUnique_global_halfPlaneVortexPair_trajectory`,
  `Papers.arxiv_2104_02225.existsUnique_global_halfPlaneVortexDipole_trajectory`: global-in-time
  existence and uniqueness of collision-free upper half-plane trajectories for vortex pairs and
  dipoles.

## Source correspondence

* *Two-vortex half-plane Hamiltonian, Noether integral, and interaction parameters*
  (`goldenhydro2.tex`, lines 404–423, 472–476, 542–550):
  `Papers.arxiv_2104_02225.twoVortexHalfPlaneHamiltonian`,
  `Papers.arxiv_2104_02225.twoVortexHalfPlaneHamiltonian_eq`,
  `Papers.arxiv_2104_02225.twoVortexHalfPlaneHamiltonian_eq_coord_log`,
  `Papers.arxiv_2104_02225.twoVortexNoetherImpulse`,
  `Papers.arxiv_2104_02225.vortexInteractionParam`,
  `Papers.arxiv_2104_02225.unnormalizedInteractionParam`,
  `Papers.arxiv_2104_02225.generalInteractionParam`.
* *Absence of inter-vortex and boundary collisions* (`goldenhydro2.tex`, line 478):
  `Papers.arxiv_2104_02225.existsUnique_global_halfPlaneVortexPair_trajectory`,
  `Papers.arxiv_2104_02225.existsUnique_global_halfPlaneVortexDipole_trajectory`.
* *Horizontal velocity on a common vertical line* (`goldenhydro2.tex`, lines 482–498):
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_im`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_im`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_im_eq_zero_of_re_eq`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_im_eq_zero_iff`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_im_eq_zero_iff`.
* *Instantaneous stop height-ratio relation* (`goldenhydro2.tex`, lines 504–522):
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_re`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_re`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_re_of_re_eq`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_zero_eq_zero_iff`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_eq_zero_iff`,
  `Papers.arxiv_2104_02225.halfPlaneVortexVelocity_one_of_zero_eq_zero`,
  `Papers.arxiv_2104_02225.not_both_halfPlaneVortexVelocity_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2104_02225

open Set TauCeti.PDE

/-! ### Two-vortex half-plane Hamiltonian, Noether impulse, and interaction parameters -/

section HamiltonianAndInvariants

/-- The Routh–Kirchhoff Hamiltonian of two point vortices of strengths $\Gamma_1, \Gamma_2 \in
\mathbb{R}$ at positions $z_1, z_2 \in \mathbb{C}$ in the upper half-plane:
$\mathcal{H}(z_1, z_2) = \frac{1}{4 \pi} \bigl(\Gamma_1^2 \log \|z_1 - \overline{z_1}\| +
\Gamma_2^2 \log \|z_2 - \overline{z_2}\| - 2 \Gamma_1 \Gamma_2 \log \|z_1 - z_2\| +
2 \Gamma_1 \Gamma_2 \log \|z_1 - \overline{z_2}\|\bigr)$. -/
def twoVortexHalfPlaneHamiltonian (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  (1 / (4 * Real.pi)) *
    (Γ₁ ^ 2 * Real.log ‖z₁ - starRingEnd ℂ z₁‖ +
      Γ₂ ^ 2 * Real.log ‖z₂ - starRingEnd ℂ z₂‖ -
      2 * Γ₁ * Γ₂ * Real.log ‖z₁ - z₂‖ +
      2 * Γ₁ * Γ₂ * Real.log ‖z₁ - starRingEnd ℂ z₂‖)

/-- Definitional unfolding of `twoVortexHalfPlaneHamiltonian`. -/
theorem twoVortexHalfPlaneHamiltonian_def (Γ₁ Γ₂ : ℝ) :
    twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ = fun z₁ z₂ ↦
      (1 / (4 * Real.pi)) *
        (Γ₁ ^ 2 * Real.log ‖z₁ - starRingEnd ℂ z₁‖ +
          Γ₂ ^ 2 * Real.log ‖z₂ - starRingEnd ℂ z₂‖ -
          2 * Γ₁ * Γ₂ * Real.log ‖z₁ - z₂‖ +
          2 * Γ₁ * Γ₂ * Real.log ‖z₁ - starRingEnd ℂ z₂‖) := rfl

@[simp, grind =]
theorem twoVortexHalfPlaneHamiltonian_apply (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ =
      (1 / (4 * Real.pi)) *
        (Γ₁ ^ 2 * Real.log ‖z₁ - starRingEnd ℂ z₁‖ +
          Γ₂ ^ 2 * Real.log ‖z₂ - starRingEnd ℂ z₂‖ -
          2 * Γ₁ * Γ₂ * Real.log ‖z₁ - z₂‖ +
          2 * Γ₁ * Γ₂ * Real.log ‖z₁ - starRingEnd ℂ z₂‖) := rfl

private lemma fin2_sum_erase_zero {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ k ∈ Finset.univ.erase (0 : Fin 2), f k = f 1 := by
  rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]

private lemma fin2_sum_erase_one {α : Type*} [AddCommMonoid α] (f : Fin 2 → α) :
    ∑ k ∈ Finset.univ.erase (1 : Fin 2), f k = f 0 := by
  rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]

/-- **Agreement with `halfPlaneVortexHamiltonian` on `Fin 2`.** For all circulations $\Gamma_1,
\Gamma_2$ and positions $z_1, z_2$, `twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂` coincides with
`halfPlaneVortexHamiltonian ![Γ₁, Γ₂] ![z₁, z₂]`. -/
theorem twoVortexHalfPlaneHamiltonian_eq (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ =
      halfPlaneVortexHamiltonian ![Γ₁, Γ₂] ![z₁, z₂] := by
  rw [halfPlaneVortexHamiltonian_eq_sum_erase, twoVortexHalfPlaneHamiltonian_apply]
  simp only [Fin.sum_univ_two, fin2_sum_erase_zero, fin2_sum_erase_one, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  have hconj : ‖z₂ - starRingEnd ℂ z₁‖ = ‖z₁ - starRingEnd ℂ z₂‖ := by
    calc ‖z₂ - starRingEnd ℂ z₁‖
        = ‖starRingEnd ℂ (z₂ - starRingEnd ℂ z₁)‖ := (Complex.norm_conj _).symm
      _ = ‖starRingEnd ℂ z₂ - z₁‖ := by rw [map_sub, Complex.conj_conj]
      _ = ‖z₁ - starRingEnd ℂ z₂‖ := norm_sub_rev _ _
  rw [norm_sub_rev z₂ z₁, hconj]
  ring

private lemma norm_sub_conj_self_of_im_pos {z : ℂ} (hz : 0 < z.im) :
    ‖z - starRingEnd ℂ z‖ = 2 * z.im := by
  rw [Complex.sub_conj, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_I, mul_one]

private lemma norm_sq_sub_eq_coord (z₁ z₂ : ℂ) :
    ‖z₁ - z₂‖ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp only [Complex.sub_re, Complex.sub_im]; ring

private lemma norm_sq_sub_conj_eq_coord (z₁ z₂ : ℂ) :
    ‖z₁ - starRingEnd ℂ z₂‖ ^ 2 = (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring

/-- **Coordinate logarithmic-power formula for the two-vortex half-plane Hamiltonian.** For
distinct vortices $z_1 \neq z_2$ in the open upper half-plane ($\mathrm{Im}\,z_1 > 0$,
$\mathrm{Im}\,z_2 > 0$),
$\mathcal{H}(z_1, z_2) = \frac{1}{4 \pi} \log \bigl((2 y_1)^{\Gamma_1^2} (2 y_2)^{\Gamma_2^2}
\bigl(\frac{(x_1 - x_2)^2 + (y_1 + y_2)^2}{(x_1 - x_2)^2 + (y_1 - y_2)^2}\bigr)^{\Gamma_1
\Gamma_2}\bigr)$. -/
theorem twoVortexHalfPlaneHamiltonian_eq_coord_log (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hy₁ : 0 < z₁.im) (hy₂ : 0 < z₂.im) (hne : z₁ ≠ z₂) :
    twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ =
      (1 / (4 * Real.pi)) *
        Real.log ((2 * z₁.im) ^ (Γ₁ ^ 2) * (2 * z₂.im) ^ (Γ₂ ^ 2) *
          (((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) /
            ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2)) ^ (Γ₁ * Γ₂)) := by
  have h2y₁ : 0 < 2 * z₁.im := by positivity
  have h2y₂ : 0 < 2 * z₂.im := by positivity
  have hDm : 0 < (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
    rw [← norm_sq_sub_eq_coord]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hDp : 0 < (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 := by positivity
  have hlog_m : 2 * Real.log ‖z₁ - z₂‖ =
      Real.log ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) := by
    rw [← norm_sq_sub_eq_coord, Real.log_pow, Nat.cast_ofNat]
  have hlog_p : 2 * Real.log ‖z₁ - starRingEnd ℂ z₂‖ =
      Real.log ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) := by
    rw [← norm_sq_sub_conj_eq_coord, Real.log_pow, Nat.cast_ofNat]
  rw [twoVortexHalfPlaneHamiltonian_apply, norm_sub_conj_self_of_im_pos hy₁,
    norm_sub_conj_self_of_im_pos hy₂,
    Real.log_mul (mul_pos (Real.rpow_pos_of_pos h2y₁ _) (Real.rpow_pos_of_pos h2y₂ _)).ne'
      (Real.rpow_pos_of_pos (div_pos hDp hDm) _).ne',
    Real.log_mul (Real.rpow_pos_of_pos h2y₁ _).ne' (Real.rpow_pos_of_pos h2y₂ _).ne',
    Real.log_rpow h2y₁, Real.log_rpow h2y₂, Real.log_rpow (div_pos hDp hDm),
    Real.log_div hDp.ne' hDm.ne']
  congr 1
  linear_combination -Γ₁ * Γ₂ * hlog_m + Γ₁ * Γ₂ * hlog_p

/-- **Exponential formula for $-4 \pi \mathcal{H}(z_1, z_2) / \Gamma_1^2$.** Whenever $\Gamma_1
\neq 0$, $\mathrm{Im}\,z_1 > 0$, $\mathrm{Im}\,z_2 > 0$, and $z_1 \neq z_2$,
$\exp(-4 \pi \mathcal{H}(z_1, z_2) / \Gamma_1^2) = (2 y_1 (2 y_2)^{(\Gamma_2 / \Gamma_1)^2})^{-1}
\bigl(\frac{(x_1 - x_2)^2 + (y_1 - y_2)^2}{(x_1 - x_2)^2 + (y_1 + y_2)^2}\bigr)^{\Gamma_2 /
\Gamma_1}$. -/
theorem exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_div {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0)
    (Γ₂ : ℝ) {z₁ z₂ : ℂ} (hy₁ : 0 < z₁.im) (hy₂ : 0 < z₂.im) (hne : z₁ ≠ z₂) :
    Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2) =
      ((2 * z₁.im) * (2 * z₂.im) ^ ((Γ₂ / Γ₁) ^ 2))⁻¹ *
        (((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) /
          ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2)) ^ (Γ₂ / Γ₁) := by
  have h2y₁ : 0 < 2 * z₁.im := by positivity
  have h2y₂ : 0 < 2 * z₂.im := by positivity
  have hDm : 0 < (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 := by
    rw [← norm_sq_sub_eq_coord]; exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  have hDp : 0 < (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 := by positivity
  have hlog_m : 2 * Real.log ‖z₁ - z₂‖ =
      Real.log ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) := by
    rw [← norm_sq_sub_eq_coord, Real.log_pow, Nat.cast_ofNat]
  have hlog_p : 2 * Real.log ‖z₁ - starRingEnd ℂ z₂‖ =
      Real.log ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) := by
    rw [← norm_sq_sub_conj_eq_coord, Real.log_pow, Nat.cast_ofNat]
  have hexp_arg : -4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2 =
      -Real.log (2 * z₁.im) + -(Real.log (2 * z₂.im) * (Γ₂ / Γ₁) ^ 2) +
        Real.log (((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) /
          ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2)) * (Γ₂ / Γ₁) := by
    rw [twoVortexHalfPlaneHamiltonian_apply, norm_sub_conj_self_of_im_pos hy₁,
      norm_sub_conj_self_of_im_pos hy₂, Real.log_div hDm.ne' hDp.ne']
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    linear_combination Γ₁ * Γ₂ * hlog_m - Γ₁ * Γ₂ * hlog_p
  rw [hexp_arg, Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log h2y₁, Real.exp_neg,
    ← Real.rpow_def_of_pos h2y₂, ← Real.rpow_def_of_pos (div_pos hDm hDp),
    ← mul_inv (2 * z₁.im) ((2 * z₂.im) ^ ((Γ₂ / Γ₁) ^ 2))]

/-- Rational formula for $\exp(-4 \pi \mathcal{H}(z_1, z_2))$ in the normalized vortex-pair case
$\Gamma_1 = \Gamma_2 = 1$. -/
theorem exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_pair {z₁ z₂ : ℂ}
    (hy₁ : 0 < z₁.im) (hy₂ : 0 < z₂.im) (hne : z₁ ≠ z₂) :
    Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian 1 1 z₁ z₂) =
      ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) /
        (4 * z₁.im * z₂.im * ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2)) := by
  have h := exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_div one_ne_zero 1 hy₁ hy₂ hne
  simp only [one_pow, div_one, Real.rpow_one] at h
  have hy₁' : z₁.im ≠ 0 := hy₁.ne'
  have hy₂' : z₂.im ≠ 0 := hy₂.ne'
  have hDp : (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 ≠ 0 := by positivity
  rw [h]; field_simp; ring

/-- Rational formula for $\exp(-4 \pi \mathcal{H}(z_1, z_2))$ in the normalized vortex-dipole case
$\Gamma_1 = 1$, $\Gamma_2 = -1$. -/
theorem exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_dipole {z₁ z₂ : ℂ}
    (hy₁ : 0 < z₁.im) (hy₂ : 0 < z₂.im) (hne : z₁ ≠ z₂) :
    Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian 1 (-1) z₁ z₂) =
      ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) /
        (4 * z₁.im * z₂.im * ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2)) := by
  have h := exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_div one_ne_zero (-1) hy₁ hy₂ hne
  simp only [one_pow, div_one, even_two.neg_pow, Real.rpow_one, Real.rpow_neg_one, inv_div] at h
  have hy₁' : z₁.im ≠ 0 := hy₁.ne'
  have hy₂' : z₂.im ≠ 0 := hy₂.ne'
  have hDm : (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 ≠ 0 := by
    rw [← norm_sq_sub_eq_coord]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  rw [h]; field_simp; ring

/-- The Noether horizontal-translation first integral $P = \Gamma_1 y_1 + \Gamma_2 y_2$ of two
point vortices in the upper half-plane. -/
def twoVortexNoetherImpulse (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  Γ₁ * z₁.im + Γ₂ * z₂.im

/-- Definitional unfolding of `twoVortexNoetherImpulse`. -/
theorem twoVortexNoetherImpulse_def (Γ₁ Γ₂ : ℝ) :
    twoVortexNoetherImpulse Γ₁ Γ₂ = fun z₁ z₂ ↦ Γ₁ * z₁.im + Γ₂ * z₂.im := rfl

@[simp, grind =]
theorem twoVortexNoetherImpulse_apply (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ = Γ₁ * z₁.im + Γ₂ * z₂.im := rfl

/-- Agreement between `twoVortexNoetherImpulse` and `halfPlaneImpulse` on `Fin 2`. -/
theorem twoVortexNoetherImpulse_eq_halfPlaneImpulse (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ = halfPlaneImpulse ![Γ₁, Γ₂] ![z₁, z₂] := by
  simp [halfPlaneImpulse_apply, Fin.sum_univ_two]

/-- Normalized dimensionless interaction parameter $W = P^2 \exp(-4 \pi \mathcal{H})$ for two
upper half-plane vortices with unit reference circulation $|\Gamma_1| = |\Gamma_2| = 1$. -/
def vortexInteractionParam (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  (twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂) ^ 2 *
    Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂)

/-- Definitional unfolding of `vortexInteractionParam`. -/
theorem vortexInteractionParam_def (Γ₁ Γ₂ : ℝ) :
    vortexInteractionParam Γ₁ Γ₂ = fun z₁ z₂ ↦
      (twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂) ^ 2 *
        Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂) := rfl

@[simp, grind =]
theorem vortexInteractionParam_apply (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    vortexInteractionParam Γ₁ Γ₂ z₁ z₂ =
      (twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂) ^ 2 *
        Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂) := rfl

/-- Explicit rational formula for the normalized vortex-pair interaction parameter
$W = (y_1 + y_2)^2 \frac{(x_1 - x_2)^2 + (y_1 - y_2)^2}{4 y_1 y_2 ((x_1 - x_2)^2 + (y_1 +
y_2)^2)}$ when $\Gamma_1 = \Gamma_2 = 1$. -/
theorem vortexInteractionParam_pair_eq {z₁ z₂ : ℂ}
    (hy₁ : 0 < z₁.im) (hy₂ : 0 < z₂.im) (hne : z₁ ≠ z₂) :
    vortexInteractionParam 1 1 z₁ z₂ =
      (z₁.im + z₂.im) ^ 2 * ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2) /
        (4 * z₁.im * z₂.im * ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2)) := by
  rw [vortexInteractionParam_apply, exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_pair hy₁ hy₂
    hne, twoVortexNoetherImpulse_apply]
  ring

/-- Explicit rational formula for the normalized vortex-dipole interaction parameter
$W = (y_1 - y_2)^2 \frac{(x_1 - x_2)^2 + (y_1 + y_2)^2}{4 y_1 y_2 ((x_1 - x_2)^2 + (y_1 -
y_2)^2)}$ when $\Gamma_1 = 1$, $\Gamma_2 = -1$. -/
theorem vortexInteractionParam_dipole_eq {z₁ z₂ : ℂ}
    (hy₁ : 0 < z₁.im) (hy₂ : 0 < z₂.im) (hne : z₁ ≠ z₂) :
    vortexInteractionParam 1 (-1) z₁ z₂ =
      (z₁.im - z₂.im) ^ 2 * ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) /
        (4 * z₁.im * z₂.im * ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2)) := by
  rw [vortexInteractionParam_apply,
    exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_dipole hy₁ hy₂ hne,
    twoVortexNoetherImpulse_apply]
  ring

/-- Unnormalized equal-magnitude dimensionless interaction parameter
$W = (P / \Gamma_1)^2 \exp(-4 \pi \mathcal{H} / \Gamma_1^2)$ for $\Gamma_1 = \pm \Gamma_2 \neq 0$.
-/
def unnormalizedInteractionParam (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  (twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁) ^ 2 *
    Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2)

/-- Definitional unfolding of `unnormalizedInteractionParam`. -/
theorem unnormalizedInteractionParam_def (Γ₁ Γ₂ : ℝ) :
    unnormalizedInteractionParam Γ₁ Γ₂ = fun z₁ z₂ ↦
      (twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁) ^ 2 *
        Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2) := rfl

@[simp, grind =]
theorem unnormalizedInteractionParam_apply (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    unnormalizedInteractionParam Γ₁ Γ₂ z₁ z₂ =
      (twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁) ^ 2 *
        Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2) := rfl

/-- At $\Gamma_1 = 1$, `unnormalizedInteractionParam` agrees with `vortexInteractionParam`. -/
theorem unnormalizedInteractionParam_one_left (Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    unnormalizedInteractionParam 1 Γ₂ z₁ z₂ = vortexInteractionParam 1 Γ₂ z₁ z₂ := by
  simp [unnormalizedInteractionParam_apply, vortexInteractionParam_apply]

private lemma twoVortexHalfPlaneHamiltonian_mul_left (c Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexHalfPlaneHamiltonian (c * Γ₁) (c * Γ₂) z₁ z₂ =
      c ^ 2 * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ := by
  simp only [twoVortexHalfPlaneHamiltonian_apply]; ring

private lemma twoVortexNoetherImpulse_mul_left (c Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    twoVortexNoetherImpulse (c * Γ₁) (c * Γ₂) z₁ z₂ =
      c * twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ := by
  simp only [twoVortexNoetherImpulse_apply]; ring

/-- Circulation-rescaling invariance for a vortex pair: for every $\gamma \neq 0$,
`unnormalizedInteractionParam γ γ` equals `vortexInteractionParam 1 1`. -/
theorem unnormalizedInteractionParam_pair_eq {γ : ℝ} (hγ : γ ≠ 0) (z₁ z₂ : ℂ) :
    unnormalizedInteractionParam γ γ z₁ z₂ = vortexInteractionParam 1 1 z₁ z₂ := by
  have hH := twoVortexHalfPlaneHamiltonian_mul_left γ 1 1 z₁ z₂
  have hP := twoVortexNoetherImpulse_mul_left γ 1 1 z₁ z₂
  simp only [mul_one] at hH hP
  rw [unnormalizedInteractionParam_apply, vortexInteractionParam_apply, hH, hP,
    mul_div_cancel_left₀ _ hγ]
  congr 2; field_simp

/-- Circulation-rescaling invariance for a vortex dipole: for every $\gamma \neq 0$,
`unnormalizedInteractionParam γ (-γ)` equals `vortexInteractionParam 1 (-1)`. -/
theorem unnormalizedInteractionParam_dipole_eq {γ : ℝ} (hγ : γ ≠ 0) (z₁ z₂ : ℂ) :
    unnormalizedInteractionParam γ (-γ) z₁ z₂ = vortexInteractionParam 1 (-1) z₁ z₂ := by
  have hH := twoVortexHalfPlaneHamiltonian_mul_left γ 1 (-1) z₁ z₂
  have hP := twoVortexNoetherImpulse_mul_left γ 1 (-1) z₁ z₂
  simp only [mul_one, mul_neg] at hH hP
  rw [unnormalizedInteractionParam_apply, vortexInteractionParam_apply, hH, hP,
    mul_div_cancel_left₀ _ hγ]
  congr 2; field_simp

/-- General dimensionless interaction parameter
$W(\lambda) = |P / \Gamma_1|^{1 + \lambda^2} \exp(-4 \pi \mathcal{H} / \Gamma_1^2)$ for arbitrary
strength ratio $\lambda = \Gamma_2 / \Gamma_1$. -/
def generalInteractionParam (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) : ℝ :=
  |twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁| ^ (1 + (Γ₂ / Γ₁) ^ 2) *
    Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2)

/-- Definitional unfolding of `generalInteractionParam`. -/
theorem generalInteractionParam_def (Γ₁ Γ₂ : ℝ) :
    generalInteractionParam Γ₁ Γ₂ = fun z₁ z₂ ↦
      |twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁| ^ (1 + (Γ₂ / Γ₁) ^ 2) *
        Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2) := rfl

@[simp, grind =]
theorem generalInteractionParam_apply (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    generalInteractionParam Γ₁ Γ₂ z₁ z₂ =
      |twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁| ^ (1 + (Γ₂ / Γ₁) ^ 2) *
        Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2) := rfl

/-- When $\Gamma_2 = \Gamma_1 \neq 0$ ($\lambda = 1$), `generalInteractionParam` reduces to
`unnormalizedInteractionParam`. -/
theorem generalInteractionParam_eq_unnormalized_of_eq {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (z₁ z₂ : ℂ) :
    generalInteractionParam Γ₁ Γ₁ z₁ z₂ = unnormalizedInteractionParam Γ₁ Γ₁ z₁ z₂ := by
  rw [generalInteractionParam_apply, unnormalizedInteractionParam_apply, div_self hΓ₁, one_pow,
    show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, sq_abs]

/-- When $\Gamma_2 = -\Gamma_1$ and $\Gamma_1 \neq 0$ ($\lambda = -1$), `generalInteractionParam`
reduces to `unnormalizedInteractionParam`. -/
theorem generalInteractionParam_eq_unnormalized_of_neg {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (z₁ z₂ : ℂ) :
    generalInteractionParam Γ₁ (-Γ₁) z₁ z₂ = unnormalizedInteractionParam Γ₁ (-Γ₁) z₁ z₂ := by
  rw [generalInteractionParam_apply, unnormalizedInteractionParam_apply, neg_div, div_self hΓ₁,
    even_two.neg_pow, one_pow, show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two, sq_abs]

/-- **Horizontal translation invariance of `generalInteractionParam`.** Shifting both vortices by
any real offset $a \in \mathbb{R}$ leaves $W(\lambda)$ unchanged. -/
theorem generalInteractionParam_add_ofReal (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) (a : ℝ) :
    generalInteractionParam Γ₁ Γ₂ (z₁ + Complex.ofReal a) (z₂ + Complex.ofReal a) =
      generalInteractionParam Γ₁ Γ₂ z₁ z₂ := by
  have hP : twoVortexNoetherImpulse Γ₁ Γ₂ (z₁ + Complex.ofReal a) (z₂ + Complex.ofReal a) =
      twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ := by simp [twoVortexNoetherImpulse_apply]
  have hH : twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ (z₁ + Complex.ofReal a) (z₂ + Complex.ofReal a) =
      twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ := by
    rw [twoVortexHalfPlaneHamiltonian_eq, twoVortexHalfPlaneHamiltonian_eq]
    have hvec : (![z₁ + Complex.ofReal a, z₂ + Complex.ofReal a] : Fin 2 → ℂ) =
        fun j ↦ (![z₁, z₂] : Fin 2 → ℂ) j + Complex.ofReal a := by ext j; fin_cases j <;> rfl
    rw [hvec, halfPlaneVortexHamiltonian_add_ofReal]
  rw [generalInteractionParam_apply, generalInteractionParam_apply, hP, hH]

/-- **Positive dilation invariance of `generalInteractionParam` (dimensionlessness).** For every
admissible upper half-plane pair $(z_1, z_2)$, $\Gamma_1 \neq 0$, and scale $c > 0$,
$W(\lambda)(c z_1, c z_2) = W(\lambda)(z_1, z_2)$. -/
theorem generalInteractionParam_smul_pos {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) {c : ℝ} (hc : 0 < c) :
    generalInteractionParam Γ₁ Γ₂ (c • z₁) (c • z₂) = generalInteractionParam Γ₁ Γ₂ z₁ z₂ := by
  have hP : twoVortexNoetherImpulse Γ₁ Γ₂ (c • z₁) (c • z₂) / Γ₁ =
      c * (twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁) := by
    simp only [twoVortexNoetherImpulse_apply, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    ring
  have hvec : (![c • z₁, c • z₂] : Fin 2 → ℂ) = fun j ↦ c • (![z₁, z₂] : Fin 2 → ℂ) j := by
    ext j; fin_cases j <;> rfl
  have hH : twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ (c • z₁) (c • z₂) =
      twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ +
        (Γ₁ ^ 2 + Γ₂ ^ 2) / (4 * Real.pi) * Real.log c := by
    rw [twoVortexHalfPlaneHamiltonian_eq, twoVortexHalfPlaneHamiltonian_eq, hvec,
      halfPlaneVortexHamiltonian_smul_pos ![Γ₁, Γ₂] hz hc, Fin.sum_univ_two]
    simp
  have hexp_arg : -4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ (c • z₁) (c • z₂) / Γ₁ ^ 2 =
      -4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2 -
        Real.log c * (1 + (Γ₂ / Γ₁) ^ 2) := by
    rw [hH]; have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
  rw [generalInteractionParam_apply, generalInteractionParam_apply, hP, abs_mul,
    abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _), hexp_arg, sub_eq_add_neg, Real.exp_add,
    Real.rpow_def_of_pos hc]
  have hcancel : Real.exp (Real.log c * (1 + (Γ₂ / Γ₁) ^ 2)) *
      Real.exp (-(Real.log c * (1 + (Γ₂ / Γ₁) ^ 2))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination
    |twoVortexNoetherImpulse Γ₁ Γ₂ z₁ z₂ / Γ₁| ^ (1 + (Γ₂ / Γ₁) ^ 2) *
      Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian Γ₁ Γ₂ z₁ z₂ / Γ₁ ^ 2) * hcancel

/-- **Conservation of `generalInteractionParam` along half-plane vortex trajectories.** On any
convex time set $J \subseteq \mathbb{R}$, `generalInteractionParam Γ₁ Γ₂ (z t 0) (z t 1)` is
constant along trajectories of `![Γ₁, Γ₂]`. -/
theorem generalInteractionParam_eq_of_trajectory
    {Γ₁ Γ₂ : ℝ} {J : Set ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn ![Γ₁, Γ₂] J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    generalInteractionParam Γ₁ Γ₂ (z t₁ 0) (z t₁ 1) =
      generalInteractionParam Γ₁ Γ₂ (z t₂ 0) (z t₂ 1) := by
  have hvec : ∀ t : ℝ, (![z t 0, z t 1] : Fin 2 → ℂ) = z t := fun t ↦ by
    ext j; fin_cases j <;> rfl
  rw [generalInteractionParam_apply, generalInteractionParam_apply,
    twoVortexNoetherImpulse_eq_halfPlaneImpulse, twoVortexNoetherImpulse_eq_halfPlaneImpulse,
    twoVortexHalfPlaneHamiltonian_eq, twoVortexHalfPlaneHamiltonian_eq, hvec t₁, hvec t₂,
    hz.halfPlaneImpulse_eq hJ ht₁ ht₂, hz.halfPlaneVortexHamiltonian_eq hJ ht₁ ht₂]

/-- Conservation of `vortexInteractionParam` along half-plane vortex trajectories on convex time
sets. -/
theorem vortexInteractionParam_eq_of_trajectory
    {Γ₁ Γ₂ : ℝ} {J : Set ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : IsHalfPlaneVortexTrajectoryOn ![Γ₁, Γ₂] J z) (hJ : Convex ℝ J)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ J) (ht₂ : t₂ ∈ J) :
    vortexInteractionParam Γ₁ Γ₂ (z t₁ 0) (z t₁ 1) =
      vortexInteractionParam Γ₁ Γ₂ (z t₂ 0) (z t₂ 1) := by
  have hvec : ∀ t : ℝ, (![z t 0, z t 1] : Fin 2 → ℂ) = z t := fun t ↦ by
    ext j; fin_cases j <;> rfl
  rw [vortexInteractionParam_apply, vortexInteractionParam_apply,
    twoVortexNoetherImpulse_eq_halfPlaneImpulse, twoVortexNoetherImpulse_eq_halfPlaneImpulse,
    twoVortexHalfPlaneHamiltonian_eq, twoVortexHalfPlaneHamiltonian_eq, hvec t₁, hvec t₂,
    hz.halfPlaneImpulse_eq hJ ht₁ ht₂, hz.halfPlaneVortexHamiltonian_eq hJ ht₁ ht₂]

end HamiltonianAndInvariants

/-! ### Coordinate partial derivatives and horizontal velocity on a common vertical line -/

section CoordinateVelocities

private lemma planarBiotSavartKernel_re_im (w : ℂ) :
    (planarBiotSavartKernel w).re = -w.im / (2 * Real.pi * ‖w‖ ^ 2) ∧
      (planarBiotSavartKernel w).im = w.re / (2 * Real.pi * ‖w‖ ^ 2) := by
  rw [planarBiotSavartKernel_eq_smul, Complex.real_smul]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add, add_zero]
  exact ⟨by ring, by ring⟩

private lemma halfPlaneVortexVelocity_swap (Γ₁ Γ₂ : ℝ) (z₁ z₂ : ℂ) :
    halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1 =
      halfPlaneVortexVelocity ![Γ₂, Γ₁] ![z₂, z₁] 0 := by
  simp only [halfPlaneVortexVelocity_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  abel

private lemma isUpperHalfPlaneVortexConfig_swap {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    IsUpperHalfPlaneVortexConfig ![z₂, z₁] := by
  rw [isUpperHalfPlaneVortexConfig_iff] at hz ⊢
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases j
    · exact hz.1 1
    · exact hz.1 0
  · fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact (hz.2 (by decide : (0 : Fin 2) ≠ 1)).symm
    · exact hz.2 (by decide : (0 : Fin 2) ≠ 1)
    · exact absurd rfl hjk

/-- **Exact vertical velocity formula for the first vortex.** For an admissible upper half-plane
pair $(z_1, z_2)$,
$\dot{y}_1 = \frac{2 \Gamma_2}{\pi} \frac{(x_1 - x_2) y_1 y_2}{((x_1 - x_2)^2 + (y_1 + y_2)^2)
((x_1 - x_2)^2 + (y_1 - y_2)^2)}$. -/
theorem halfPlaneVortexVelocity_zero_im (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0).im =
      (2 * Γ₂ / Real.pi) * ((z₁.re - z₂.re) * z₁.im * z₂.im) /
        (((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) *
          ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2)) := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hne : z₁ ≠ z₂ := hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  have hDm : (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 ≠ 0 := by
    rw [← norm_sq_sub_eq_coord]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hDp : (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 ≠ 0 := by positivity
  have hDm' : (z₁.re - z₂.re) ^ 2 + (z₁.im - -z₂.im) ^ 2 ≠ 0 := by
    simpa only [sub_neg_eq_add] using hDp
  rw [halfPlaneVortexVelocity_eq_sum_erase]
  simp only [fin2_sum_erase_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.sub_im, Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, (planarBiotSavartKernel_re_im _).2,
    norm_sq_sub_eq_coord, Complex.sub_re, Complex.conj_re, Complex.conj_im, sub_self, zero_div,
    mul_zero, zero_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- **Exact vertical velocity formula for the second vortex.** -/
theorem halfPlaneVortexVelocity_one_im (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1).im =
      -(2 * Γ₁ / Real.pi) * ((z₁.re - z₂.re) * z₁.im * z₂.im) /
        (((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) *
          ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2)) := by
  rw [halfPlaneVortexVelocity_swap,
    halfPlaneVortexVelocity_zero_im Γ₂ Γ₁ (isUpperHalfPlaneVortexConfig_swap hz)]
  ring

/-- Symplectic horizontal partial-derivative relation
$\frac{\partial \mathcal{H}}{\partial x_1}(z_1, z_2) = -\Gamma_1 \dot{y}_1$ for
`twoVortexHalfPlaneHamiltonian`. -/
theorem hasDerivAt_twoVortexHalfPlaneHamiltonian_re_zero (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    HasDerivAt
      (fun x : ℝ ↦
        twoVortexHalfPlaneHamiltonian Γ₁ Γ₂
          (Complex.ofReal x + Complex.ofReal z₁.im * Complex.I) z₂)
      (-Γ₁ * (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0).im) z₁.re := by
  refine (hasDerivAt_halfPlaneVortexHamiltonian_re ![Γ₁, Γ₂] hz 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [twoVortexHalfPlaneHamiltonian_eq]; congr 1; ext j; fin_cases j <;> simp

/-- **Horizontal velocity on a vertical line.** Whenever two vortices lie on the same vertical line
$x_1 = x_2$, the velocity of each vortex has vanishing imaginary part ($\dot{y}_j = 0$). -/
theorem halfPlaneVortexVelocity_im_eq_zero_of_re_eq (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hre : z₁.re = z₂.re) (j : Fin 2) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] j).im = 0 := by
  rw [halfPlaneVortexVelocity_apply]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.sub_im,
    Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, (planarBiotSavartKernel_re_im _).2]
  fin_cases j <;> simp [hre]

/-- **Vertical-alignment criterion for horizontal motion of the first vortex.** For an admissible
upper half-plane pair with $\Gamma_2 \neq 0$, the velocity of $z_1$ is horizontal ($\dot{y}_1 = 0$)
if and only if $x_1 = x_2$. -/
theorem halfPlaneVortexVelocity_zero_im_eq_zero_iff (Γ₁ : ℝ) {Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0).im = 0 ↔ z₁.re = z₂.re := by
  refine ⟨fun him ↦ ?_, fun hre ↦ halfPlaneVortexVelocity_im_eq_zero_of_re_eq Γ₁ Γ₂ hre 0⟩
  rw [halfPlaneVortexVelocity_zero_im Γ₁ Γ₂ hz, div_eq_zero_iff] at him
  have hy₁ : z₁.im ≠ 0 := (hz.im_pos 0).ne'
  have hy₂ : z₂.im ≠ 0 := (hz.im_pos 1).ne'
  have hne : z₁ ≠ z₂ := hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  have hDm : (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 ≠ 0 := by
    rw [← norm_sq_sub_eq_coord]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hDp : (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_pos (add_pos (hz.im_pos 0) (hz.im_pos 1)))).ne'
  rcases him with hnum | hden
  · have hcoeff : 2 * Γ₂ / Real.pi ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero hΓ₂) Real.pi_ne_zero
    have hprod : (z₁.re - z₂.re) * z₁.im * z₂.im = 0 := (mul_eq_zero.mp hnum).resolve_left hcoeff
    have hprod' : (z₁.re - z₂.re) * z₁.im = 0 := (mul_eq_zero.mp hprod).resolve_right hy₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod').resolve_right hy₁)
  · exact absurd hden (mul_ne_zero hDp hDm)

/-- **Vertical-alignment criterion for horizontal motion of the second vortex.** For an admissible
upper half-plane pair with $\Gamma_1 \neq 0$, the velocity of $z_2$ is horizontal ($\dot{y}_2 = 0$)
if and only if $x_1 = x_2$. -/
theorem halfPlaneVortexVelocity_one_im_eq_zero_iff {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1).im = 0 ↔ z₁.re = z₂.re := by
  rw [halfPlaneVortexVelocity_swap,
    halfPlaneVortexVelocity_zero_im_eq_zero_iff Γ₂ hΓ₁ (isUpperHalfPlaneVortexConfig_swap hz),
    eq_comm]

/-! ### Horizontal velocity, instantaneous stop height ratio, and non-simultaneity of stops -/

/-- **Exact horizontal velocity formula for the first vortex.** For an admissible upper half-plane
pair $(z_1, z_2)$,
$\dot{x}_1 = \frac{\Gamma_1}{4 \pi y_1} + \frac{\Gamma_2}{4 \pi}\bigl(\frac{2 (y_1 + y_2)}{(x_1 -
x_2)^2 + (y_1 + y_2)^2} - \frac{2 (y_1 - y_2)}{(x_1 - x_2)^2 + (y_1 - y_2)^2}\bigr)$. -/
theorem halfPlaneVortexVelocity_zero_re (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0).re =
      Γ₁ / (4 * Real.pi * z₁.im) +
        (Γ₂ / (4 * Real.pi)) *
          (2 * (z₁.im + z₂.im) / ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) -
            2 * (z₁.im - z₂.im) / ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2)) := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hne : z₁ ≠ z₂ := hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  have hDm : (z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2 ≠ 0 := by
    rw [← norm_sq_sub_eq_coord]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hDp : (z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (add_pos hy₁ (hz.im_pos 1)))).ne'
  rw [halfPlaneVortexVelocity_eq_sum_erase]
  simp only [fin2_sum_erase_zero, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, (planarBiotSavartKernel_re_im _).1,
    norm_sub_conj_self_of_im_pos hy₁, norm_sq_sub_eq_coord, Complex.sub_im, Complex.conj_re,
    Complex.conj_im, sub_neg_eq_add]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hy₁_ne : z₁.im ≠ 0 := hy₁.ne'
  field_simp
  ring

/-- **Exact horizontal velocity formula for the second vortex.** -/
theorem halfPlaneVortexVelocity_one_re (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1).re =
      Γ₂ / (4 * Real.pi * z₂.im) +
        (Γ₁ / (4 * Real.pi)) *
          (2 * (z₁.im + z₂.im) / ((z₁.re - z₂.re) ^ 2 + (z₁.im + z₂.im) ^ 2) +
            2 * (z₁.im - z₂.im) / ((z₁.re - z₂.re) ^ 2 + (z₁.im - z₂.im) ^ 2)) := by
  rw [halfPlaneVortexVelocity_swap,
    halfPlaneVortexVelocity_zero_re Γ₂ Γ₁ (isUpperHalfPlaneVortexConfig_swap hz)]
  have h1 : (z₂.re - z₁.re) ^ 2 = (z₁.re - z₂.re) ^ 2 := by ring
  have h2 : z₂.im + z₁.im = z₁.im + z₂.im := by ring
  have h3 : (z₂.im - z₁.im) ^ 2 = (z₁.im - z₂.im) ^ 2 := by ring
  have h4 : 2 * (z₂.im - z₁.im) = -(2 * (z₁.im - z₂.im)) := by ring
  rw [h1, h2, h3, h4, neg_div, sub_neg_eq_add]

/-- Symplectic vertical partial-derivative relation
$\frac{\partial \mathcal{H}}{\partial y_1}(z_1, z_2) = \Gamma_1 \dot{x}_1$ for
`twoVortexHalfPlaneHamiltonian`. -/
theorem hasDerivAt_twoVortexHalfPlaneHamiltonian_im_zero (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    HasDerivAt
      (fun y : ℝ ↦
        twoVortexHalfPlaneHamiltonian Γ₁ Γ₂
          (Complex.ofReal z₁.re + Complex.ofReal y * Complex.I) z₂)
      (Γ₁ * (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0).re) z₁.im := by
  refine (hasDerivAt_halfPlaneVortexHamiltonian_im ![Γ₁, Γ₂] hz 0).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [twoVortexHalfPlaneHamiltonian_eq]; congr 1; ext j; fin_cases j <;> simp

/-- **Horizontal velocity on a vertical line.** When $x_1 = x_2$ for an admissible upper half-plane
pair, $\dot{x}_1 = \frac{1}{4 \pi} \frac{\Gamma_1 y_1^2 - \Gamma_1 y_2^2 - 4 \Gamma_2 y_1 y_2}{y_1
(y_1^2 - y_2^2)}$. -/
theorem halfPlaneVortexVelocity_zero_re_of_re_eq (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0).re =
      (1 / (4 * Real.pi)) *
        (Γ₁ * z₁.im ^ 2 - Γ₁ * z₂.im ^ 2 - 4 * Γ₂ * z₁.im * z₂.im) /
          (z₁.im * (z₁.im ^ 2 - z₂.im ^ 2)) := by
  have hy₁ : z₁.im ≠ 0 := (hz.im_pos 0).ne'
  have hsum : z₁.im + z₂.im ≠ 0 := (add_pos (hz.im_pos 0) (hz.im_pos 1)).ne'
  have hne_im : z₁.im - z₂.im ≠ 0 := fun him ↦
    hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1) (Complex.ext hre (sub_eq_zero.mp him))
  have hsq : z₁.im ^ 2 - z₂.im ^ 2 = (z₁.im + z₂.im) * (z₁.im - z₂.im) := by ring
  rw [halfPlaneVortexVelocity_zero_re Γ₁ Γ₂ hz, hre, sub_self, zero_pow two_ne_zero, zero_add,
    zero_add, hsq]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

/-- Horizontal velocity of the second vortex when $x_1 = x_2$. -/
theorem halfPlaneVortexVelocity_one_re_of_re_eq (Γ₁ Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) (hre : z₁.re = z₂.re) :
    (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1).re =
      (1 / (4 * Real.pi)) *
        (Γ₂ * z₂.im ^ 2 - Γ₂ * z₁.im ^ 2 - 4 * Γ₁ * z₁.im * z₂.im) /
          (z₂.im * (z₂.im ^ 2 - z₁.im ^ 2)) := by
  rw [halfPlaneVortexVelocity_swap,
    halfPlaneVortexVelocity_zero_re_of_re_eq Γ₂ Γ₁ (isUpperHalfPlaneVortexConfig_swap hz) hre.symm]
  ring

private lemma pos_quadratic_ratio_iff (lam : ℝ) {y₁ y₂ : ℝ} (hy₁ : 0 < y₁) (hy₂ : 0 < y₂) :
    y₁ ^ 2 - y₂ ^ 2 - 4 * lam * y₁ * y₂ = 0 ↔
      y₁ = (2 * lam + √(4 * lam ^ 2 + 1)) * y₂ := by
  have hdisc_pos : 0 < 4 * lam ^ 2 + 1 := by positivity
  have hsq_disc : (√(4 * lam ^ 2 + 1)) ^ 2 = 4 * lam ^ 2 + 1 := Real.sq_sqrt hdisc_pos.le
  have hfac : y₁ ^ 2 - y₂ ^ 2 - 4 * lam * y₁ * y₂ =
      (y₁ - (2 * lam + √(4 * lam ^ 2 + 1)) * y₂) *
        (y₁ - (2 * lam - √(4 * lam ^ 2 + 1)) * y₂) := by
    linear_combination y₂ ^ 2 * hsq_disc
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  refine ⟨fun h ↦ h.elim id fun hneg ↦ ?_, Or.inl⟩
  exfalso
  have hlt : 2 * lam < √(4 * lam ^ 2 + 1) := by
    have habs : |2 * lam| < √(4 * lam ^ 2 + 1) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    exact (le_abs_self (2 * lam)).trans_lt habs
  linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hy₂]

/-- **Instantaneous stop characterization for the first vortex.** For any admissible upper
half-plane pair $(z_1, z_2)$ and nonzero circulation $\Gamma_1 \neq 0$, the first vortex has an
instantaneous stop ($V^{\mathbb{H}}_{(\Gamma_1, \Gamma_2)}(z_1, z_2)_0 = 0$) if and only if the two
vortices lie on a common vertical line $x_1 = x_2$ and their altitudes satisfy
$y_1 = \bigl(2 \lambda + \sqrt{4 \lambda^2 + 1}\bigr) y_2$ where $\lambda = \Gamma_2 / \Gamma_1$. -/
theorem halfPlaneVortexVelocity_zero_eq_zero_iff {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0 = 0 ↔
      z₁.re = z₂.re ∧ z₁.im = (2 * (Γ₂ / Γ₁) + √(4 * (Γ₂ / Γ₁) ^ 2 + 1)) * z₂.im := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hne : z₁ ≠ z₂ := hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  rcases eq_or_ne Γ₂ 0 with rfl | hΓ₂
  · refine ⟨fun h0 ↦ ?_, fun ⟨hre, him⟩ ↦ ?_⟩
    · have hre0 : (halfPlaneVortexVelocity ![Γ₁, 0] ![z₁, z₂] 0).re = 0 := by
        rw [h0]; exact Complex.zero_re
      rw [halfPlaneVortexVelocity_zero_re Γ₁ 0 hz] at hre0
      simp only [zero_div, zero_mul, add_zero] at hre0
      exact absurd hre0 (div_ne_zero hΓ₁ (by positivity))
    · simp only [zero_div, mul_zero, zero_pow two_ne_zero, zero_add, Real.sqrt_one, one_mul] at him
      exact absurd (Complex.ext hre him) hne
  · rw [Complex.ext_iff, Complex.zero_re, Complex.zero_im, and_comm,
      halfPlaneVortexVelocity_zero_im_eq_zero_iff Γ₁ hΓ₂ hz]
    refine and_congr_right fun hre ↦ ?_
    have hne_im : z₁.im - z₂.im ≠ 0 := fun him ↦ hne (Complex.ext hre (sub_eq_zero.mp him))
    have hden : z₁.im * (z₁.im ^ 2 - z₂.im ^ 2) ≠ 0 :=
      mul_ne_zero hy₁.ne' (by
        rw [show z₁.im ^ 2 - z₂.im ^ 2 = (z₁.im + z₂.im) * (z₁.im - z₂.im) by ring]
        exact mul_ne_zero (add_pos hy₁ hy₂).ne' hne_im)
    rw [halfPlaneVortexVelocity_zero_re_of_re_eq Γ₁ Γ₂ hz hre, div_eq_zero_iff]
    have h4pi : (1 : ℝ) / (4 * Real.pi) ≠ 0 := one_div_ne_zero (by positivity)
    have hquad_eq : Γ₁ * z₁.im ^ 2 - Γ₁ * z₂.im ^ 2 - 4 * Γ₂ * z₁.im * z₂.im =
        Γ₁ * (z₁.im ^ 2 - z₂.im ^ 2 - 4 * (Γ₂ / Γ₁) * z₁.im * z₂.im) := by field_simp
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ?_⟩
    · have hnum := (mul_eq_zero.mp (h.resolve_right hden)).resolve_left h4pi
      rw [hquad_eq, mul_eq_zero] at hnum
      exact (pos_quadratic_ratio_iff (Γ₂ / Γ₁) hy₁ hy₂).mp (hnum.resolve_left hΓ₁)
    · rw [hquad_eq, (pos_quadratic_ratio_iff (Γ₂ / Γ₁) hy₁ hy₂).mpr h, mul_zero]
      simp

/-- **Instantaneous stop characterization for the second vortex.** For any admissible upper
half-plane pair $(z_1, z_2)$ and $\Gamma_2 \neq 0$, the second vortex stops instantaneously if and
only if $x_1 = x_2$ and $y_2 = \bigl(2 (\Gamma_1 / \Gamma_2) + \sqrt{4 (\Gamma_1 / \Gamma_2)^2 +
1}\bigr) y_1$. -/
theorem halfPlaneVortexVelocity_one_eq_zero_iff (Γ₁ : ℝ) {Γ₂ : ℝ} (hΓ₂ : Γ₂ ≠ 0) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1 = 0 ↔
      z₁.re = z₂.re ∧ z₂.im = (2 * (Γ₁ / Γ₂) + √(4 * (Γ₁ / Γ₂) ^ 2 + 1)) * z₁.im := by
  rw [halfPlaneVortexVelocity_swap,
    halfPlaneVortexVelocity_zero_eq_zero_iff hΓ₂ Γ₁ (isUpperHalfPlaneVortexConfig_swap hz),
    eq_comm (a := z₂.re)]

/-- **Companion horizontal velocity at an instantaneous stop.** Whenever $\Gamma_1 \neq 0$ and the
first vortex stops instantaneously ($V^{\mathbb{H}}_{(\Gamma_1, \Gamma_2)}(z_1, z_2)_0 = 0$), the
second vortex moves purely horizontally with velocity
$\frac{\Gamma_1^2 + \Gamma_2^2}{4 \pi \Gamma_2 y_2}$. -/
theorem halfPlaneVortexVelocity_one_of_zero_eq_zero {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂])
    (h0 : halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0 = 0) :
    halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1 =
      Complex.ofReal ((Γ₁ ^ 2 + Γ₂ ^ 2) / (4 * Real.pi * Γ₂ * z₂.im)) := by
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hΓ₂ : Γ₂ ≠ 0 := by
    rintro rfl
    have hre0 : (halfPlaneVortexVelocity ![Γ₁, 0] ![z₁, z₂] 0).re = 0 := by
      rw [h0]; exact Complex.zero_re
    rw [halfPlaneVortexVelocity_zero_re Γ₁ 0 hz] at hre0
    simp only [zero_div, zero_mul, add_zero] at hre0
    exact div_ne_zero hΓ₁ (by positivity) hre0
  have hre : z₁.re = z₂.re := ((halfPlaneVortexVelocity_zero_eq_zero_iff hΓ₁ Γ₂ hz).mp h0).1
  have him1 := halfPlaneVortexVelocity_im_eq_zero_of_re_eq Γ₁ Γ₂ hre 1
  have hne : z₁ ≠ z₂ := hz.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  have hne_im : z₁.im - z₂.im ≠ 0 := fun him ↦ hne (Complex.ext hre (sub_eq_zero.mp him))
  have hdiff_sq : z₁.im ^ 2 - z₂.im ^ 2 ≠ 0 := by
    rw [show z₁.im ^ 2 - z₂.im ^ 2 = (z₁.im + z₂.im) * (z₁.im - z₂.im) by ring]
    exact mul_ne_zero (add_pos hy₁ hy₂).ne' hne_im
  have hdiff_sq' : z₂.im ^ 2 - z₁.im ^ 2 ≠ 0 := fun h ↦ hdiff_sq (by linarith)
  have hre0 : (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0).re = 0 := by
    rw [h0]; exact Complex.zero_re
  rw [halfPlaneVortexVelocity_zero_re_of_re_eq Γ₁ Γ₂ hz hre, div_eq_zero_iff] at hre0
  have hquad : Γ₁ * z₁.im ^ 2 - Γ₁ * z₂.im ^ 2 - 4 * Γ₂ * z₁.im * z₂.im = 0 :=
    (mul_eq_zero.mp (hre0.resolve_right (mul_ne_zero hy₁.ne' hdiff_sq))).resolve_left
      (one_div_ne_zero (by positivity))
  apply Complex.ext
  · rw [Complex.ofReal_re, halfPlaneVortexVelocity_one_re_of_re_eq Γ₁ Γ₂ hz hre]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hy₂_ne : z₂.im ≠ 0 := hy₂.ne'
    field_simp
    linear_combination Γ₁ * hquad
  · rw [Complex.ofReal_im, him1]

/-- **Non-simultaneity of instantaneous stops.** In any admissible upper half-plane two-vortex
configuration with $\Gamma_1 \neq 0$, both vortices can never come to an instantaneous stop at the
same instant. -/
theorem not_both_halfPlaneVortexVelocity_eq_zero {Γ₁ : ℝ} (hΓ₁ : Γ₁ ≠ 0) (Γ₂ : ℝ) {z₁ z₂ : ℂ}
    (hz : IsUpperHalfPlaneVortexConfig ![z₁, z₂]) :
    ¬ (halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 0 = 0 ∧
        halfPlaneVortexVelocity ![Γ₁, Γ₂] ![z₁, z₂] 1 = 0) := by
  rintro ⟨h0, h1⟩
  have hy₁ : 0 < z₁.im := hz.im_pos 0
  have hy₂ : 0 < z₂.im := hz.im_pos 1
  have hΓ₂ : Γ₂ ≠ 0 := by
    rintro rfl
    have hre0 : (halfPlaneVortexVelocity ![Γ₁, 0] ![z₁, z₂] 0).re = 0 := by
      rw [h0]; exact Complex.zero_re
    rw [halfPlaneVortexVelocity_zero_re Γ₁ 0 hz] at hre0
    simp only [zero_div, zero_mul, add_zero] at hre0
    exact div_ne_zero hΓ₁ (by positivity) hre0
  rw [halfPlaneVortexVelocity_one_of_zero_eq_zero hΓ₁ Γ₂ hz h0, Complex.ofReal_eq_zero] at h1
  have hnum : 0 < Γ₁ ^ 2 + Γ₂ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hΓ₁) (sq_nonneg _)
  exact div_ne_zero hnum.ne' (mul_ne_zero (mul_ne_zero (by positivity) hΓ₂) hy₂.ne') h1

end CoordinateVelocities

/-! ### Global-in-time collision-free flow existence and uniqueness for vortex pairs and dipoles -/

section GlobalFlow

private def compactTrapSet (δ R : ℝ) : Set (Fin 2 → ℂ) :=
  {z | ‖z‖ ≤ R ∧ δ ≤ (z 0).im ∧ δ ≤ (z 1).im ∧ δ ≤ ‖z 0 - z 1‖}

private lemma isCompact_compactTrapSet (δ R : ℝ) :
    IsCompact (compactTrapSet δ R) := by
  have heq : compactTrapSet δ R =
      Metric.closedBall (0 : Fin 2 → ℂ) R ∩
        {z : Fin 2 → ℂ | δ ≤ (z 0).im ∧ δ ≤ (z 1).im ∧ δ ≤ ‖z 0 - z 1‖} := by
    ext z; simp [compactTrapSet, Metric.mem_closedBall, dist_zero_right]
  have hclosed : IsClosed {z : Fin 2 → ℂ |
      δ ≤ (z 0).im ∧ δ ≤ (z 1).im ∧ δ ≤ ‖z 0 - z 1‖} :=
    (isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply 0))).inter
      ((isClosed_le continuous_const (Complex.continuous_im.comp (continuous_apply 1))).inter
        (isClosed_le continuous_const
          (((continuous_apply 0).sub (continuous_apply 1)).norm)))
  rw [heq]
  exact (isCompact_closedBall (0 : Fin 2 → ℂ) R).inter_right hclosed

private lemma compactTrapSet_subset_upperHalfPlaneConfigSet {δ : ℝ} (hδ : 0 < δ) (R : ℝ) :
    compactTrapSet δ R ⊆ upperHalfPlaneConfigSet (Fin 2) := by
  intro z ⟨_, hy0, hy1, hdist⟩
  rw [mem_upperHalfPlaneConfigSet_iff, isUpperHalfPlaneVortexConfig_iff]
  refine ⟨fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · fin_cases j
    · exact hδ.trans_le hy0
    · exact hδ.trans_le hy1
  · have hne01 : z 0 ≠ z 1 := fun h ↦ by simp [h] at hdist; linarith
    fin_cases j <;> fin_cases k
    · exact absurd rfl hjk
    · exact hne01
    · exact hne01.symm
    · exact absurd rfl hjk

private lemma norm_halfPlaneVortexVelocity_le_of_sep (Γ : Fin 2 → ℝ) {z : Fin 2 → ℂ} {δ : ℝ}
    (hδ : 0 < δ) (hy0 : δ ≤ (z 0).im) (hy1 : δ ≤ (z 1).im) (hdist : δ ≤ ‖z 0 - z 1‖) :
    ‖halfPlaneVortexVelocity Γ z‖ ≤ (|Γ 0| + |Γ 1|) / (Real.pi * δ) := by
  have hy : ∀ j : Fin 2, δ ≤ (z j).im := fun j ↦ by fin_cases j <;> assumption
  have hdir : ∀ j k : Fin 2, ‖planarBiotSavartKernel (z j - z k)‖ ≤ (2 * Real.pi * δ)⁻¹ := by
    intro j k
    rcases eq_or_ne j k with rfl | hjk
    · simp only [sub_self, planarBiotSavartKernel_zero, norm_zero]; positivity
    · rw [norm_planarBiotSavartKernel]
      have hjk_norm : δ ≤ ‖z j - z k‖ := by
        fin_cases j <;> fin_cases k
        · exact absurd rfl hjk
        · exact hdist
        · change δ ≤ ‖z 1 - z 0‖; rwa [norm_sub_rev]
        · exact absurd rfl hjk
      exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
  have himg : ∀ j k : Fin 2,
      ‖planarBiotSavartKernel (z j - starRingEnd ℂ (z k))‖ ≤ (2 * Real.pi * δ)⁻¹ := by
    intro j k; rw [norm_planarBiotSavartKernel]
    have him_le : δ ≤ ‖z j - starRingEnd ℂ (z k)‖ := by
      calc δ ≤ (z j).im + (z k).im := by linarith [hy j, hy k]
        _ = |(z j - starRingEnd ℂ (z k)).im| := by
            simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
            exact (abs_of_pos (by linarith [hy j, hy k])).symm
        _ ≤ ‖z j - starRingEnd ℂ (z k)‖ := Complex.abs_im_le_norm _
    exact inv_anti₀ (by positivity) (by nlinarith [Real.pi_pos])
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
  rw [halfPlaneVortexVelocity_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  have h1 := norm_sub_le
    (Γ 0 • planarBiotSavartKernel (z j - z 0) + Γ 1 • planarBiotSavartKernel (z j - z 1))
    (Γ 0 • planarBiotSavartKernel (z j - starRingEnd ℂ (z 0)) +
      Γ 1 • planarBiotSavartKernel (z j - starRingEnd ℂ (z 1)))
  have h2 := norm_add_le (Γ 0 • planarBiotSavartKernel (z j - z 0))
    (Γ 1 • planarBiotSavartKernel (z j - z 1))
  have h3 := norm_add_le (Γ 0 • planarBiotSavartKernel (z j - starRingEnd ℂ (z 0)))
    (Γ 1 • planarBiotSavartKernel (z j - starRingEnd ℂ (z 1)))
  simp only [norm_smul, Real.norm_eq_abs] at h2 h3
  have hb0 := mul_le_mul_of_nonneg_left (hdir j 0) (abs_nonneg (Γ 0))
  have hb1 := mul_le_mul_of_nonneg_left (hdir j 1) (abs_nonneg (Γ 1))
  have hc0 := mul_le_mul_of_nonneg_left (himg j 0) (abs_nonneg (Γ 0))
  have hc1 := mul_le_mul_of_nonneg_left (himg j 1) (abs_nonneg (Γ 1))
  have hsum : (|Γ 0| + |Γ 1|) * (2 * Real.pi * δ)⁻¹ + (|Γ 0| + |Γ 1|) * (2 * Real.pi * δ)⁻¹ =
      (|Γ 0| + |Γ 1|) / (Real.pi * δ) := by
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; have hδ' : δ ≠ 0 := hδ.ne'; field_simp; ring
  linarith

private lemma isHalfPlaneVortexTrajectoryOn_of_localForwardODESol {Γ : Fin 2 → ℝ}
    {z₀ : Fin 2 → ℂ} {T : ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : ODE.IsLocalForwardODESol (halfPlaneVortexVelocity Γ)
      (upperHalfPlaneConfigSet (Fin 2)) z₀ T z) :
    IsHalfPlaneVortexTrajectoryOn Γ (Icc 0 T) z := by
  rw [ODE.isLocalForwardODESol_iff] at hz
  exact ⟨fun t ht ↦ mem_upperHalfPlaneConfigSet_iff.mp (hz.2.2.1 t ht),
    fun t ht j ↦ (hasDerivWithinAt_pi.mp (hz.2.2.2 t ht)) j⟩

private lemma mem_compactTrapSet_of_sep_on_Icc {Γ : Fin 2 → ℝ} {z₀ : Fin 2 → ℂ}
    {T T_max δ : ℝ} {z : ℝ → Fin 2 → ℂ}
    (hz : ODE.IsLocalForwardODESol (halfPlaneVortexVelocity Γ)
      (upperHalfPlaneConfigSet (Fin 2)) z₀ T z)
    (hTT : T ≤ T_max) (hδ : 0 < δ)
    (hsep : ∀ t ∈ Icc 0 T, δ ≤ (z t 0).im ∧ δ ≤ (z t 1).im ∧ δ ≤ ‖z t 0 - z t 1‖) :
    ∀ t ∈ Icc 0 T,
      z t ∈ compactTrapSet δ (‖z₀‖ + ((|Γ 0| + |Γ 1|) / (Real.pi * δ)) * T_max) := by
  let M := (|Γ 0| + |Γ 1|) / (Real.pi * δ)
  have hM : 0 ≤ M := by positivity
  intro t ht
  obtain ⟨hy0, hy1, hdist⟩ := hsep t ht
  refine ⟨?_, hy0, hy1, hdist⟩
  have hsub_norm : ‖z t - z 0‖ ≤ M * ‖t - 0‖ := by
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun (s : ℝ) (hs : s ∈ Icc 0 t) ↦
        (hz.hasDerivWithinAt ⟨hs.1, hs.2.trans ht.2⟩).mono (Icc_subset_Icc_right ht.2))
      (fun (s : ℝ) (hs : s ∈ Icc 0 t) ↦ ?_)
      (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    obtain ⟨sy0, sy1, sdist⟩ := hsep s ⟨hs.1, hs.2.trans ht.2⟩
    exact norm_halfPlaneVortexVelocity_le_of_sep Γ hδ sy0 sy1 sdist
  rw [hz.apply_zero, sub_zero, Real.norm_of_nonneg ht.1] at hsub_norm
  have hMT : M * t ≤ M * T_max := mul_le_mul_of_nonneg_left (ht.2.trans hTT) hM
  have htri : ‖z t‖ ≤ ‖z₀‖ + ‖z t - z₀‖ := by
    simpa only [add_sub_cancel] using norm_add_le z₀ (z t - z₀)
  linarith

private lemma pair_uniform_sep {γ : ℝ} (hγ : γ ≠ 0) {z₀ : Fin 2 → ℂ}
    (hz₀ : IsUpperHalfPlaneVortexConfig z₀) :
    ∃ δ > 0, ∀ T ≥ 0, ∀ z : ℝ → Fin 2 → ℂ,
      ODE.IsLocalForwardODESol (halfPlaneVortexVelocity ![γ, γ])
        (upperHalfPlaneConfigSet (Fin 2)) z₀ T z →
      ∀ t ∈ Icc 0 T, δ ≤ (z t 0).im ∧ δ ≤ (z t 1).im ∧ δ ≤ ‖z t 0 - z t 1‖ := by
  let S₀ := (z₀ 0).im + (z₀ 1).im
  have hS₀ : 0 < S₀ := add_pos (hz₀.im_pos 0) (hz₀.im_pos 1)
  let W₀ := vortexInteractionParam 1 1 (z₀ 0) (z₀ 1)
  have hW₀ : 0 < W₀ := by
    dsimp only [W₀]
    rw [vortexInteractionParam_pair_eq (hz₀.im_pos 0) (hz₀.im_pos 1)
      (hz₀.pairwise_ne (by decide : (0 : Fin 2) ≠ 1))]
    have hDm : 0 < ((z₀ 0).re - (z₀ 1).re) ^ 2 + ((z₀ 0).im - (z₀ 1).im) ^ 2 := by
      rw [← norm_sq_sub_eq_coord]
      exact sq_pos_of_pos (norm_pos_iff.mpr
        (sub_ne_zero.mpr (hz₀.pairwise_ne (by decide : (0 : Fin 2) ≠ 1))))
    have hy0 := hz₀.im_pos 0; have hy1 := hz₀.im_pos 1
    positivity
  let δ := min (min (S₀ / 4) (S₀ / (16 * W₀))) (√W₀ / 2 * S₀)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun T _ z hz t ht ↦ ?_⟩
  have htraj := isHalfPlaneVortexTrajectoryOn_of_localForwardODESol hz
  have hcfg : IsUpperHalfPlaneVortexConfig (z t) := htraj.config ht
  have hy0 : 0 < (z t 0).im := hcfg.im_pos 0
  have hy1 : 0 < (z t 1).im := hcfg.im_pos 1
  have hne : z t 0 ≠ z t 1 := hcfg.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
  have hS_eq : (z t 0).im + (z t 1).im = S₀ := by
    have himp := htraj.halfPlaneImpulse_eq (convex_Icc 0 T) ht ⟨le_rfl, hz.nonneg⟩
    rw [hz.apply_zero, halfPlaneImpulse_apply, halfPlaneImpulse_apply, Fin.sum_univ_two,
      Fin.sum_univ_two] at himp
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at himp
    exact mul_left_cancel₀ hγ (by linear_combination himp : γ * ((z t 0).im + (z t 1).im) = γ * S₀)
  have hW_eq : vortexInteractionParam 1 1 (z t 0) (z t 1) = W₀ := by
    dsimp only [W₀]
    rw [← unnormalizedInteractionParam_pair_eq hγ (z t 0) (z t 1),
      ← unnormalizedInteractionParam_pair_eq hγ (z₀ 0) (z₀ 1),
      unnormalizedInteractionParam_apply, unnormalizedInteractionParam_apply]
    have hvec : ∀ s : ℝ, (![z s 0, z s 1] : Fin 2 → ℂ) = z s := fun s ↦ by
      ext j; fin_cases j <;> rfl
    have hz0_vec : (![z₀ 0, z₀ 1] : Fin 2 → ℂ) = z₀ := by ext j; fin_cases j <;> rfl
    rw [twoVortexNoetherImpulse_eq_halfPlaneImpulse, twoVortexNoetherImpulse_eq_halfPlaneImpulse,
      twoVortexHalfPlaneHamiltonian_eq, twoVortexHalfPlaneHamiltonian_eq, hvec t, hz0_vec,
      htraj.halfPlaneImpulse_eq (convex_Icc 0 T) ht ⟨le_rfl, hz.nonneg⟩,
      htraj.halfPlaneVortexHamiltonian_eq (convex_Icc 0 T) ht ⟨le_rfl, hz.nonneg⟩, hz.apply_zero]
  rw [vortexInteractionParam_pair_eq hy0 hy1 hne, hS_eq, ← norm_sq_sub_eq_coord] at hW_eq
  have hDp_pos : 0 < ((z t 0).re - (z t 1).re) ^ 2 + S₀ ^ 2 := by positivity
  have hden_pos : 0 < 4 * (z t 0).im * (z t 1).im *
      (((z t 0).re - (z t 1).re) ^ 2 + S₀ ^ 2) := by positivity
  have hrel : S₀ ^ 2 * ‖z t 0 - z t 1‖ ^ 2 =
      W₀ * (4 * (z t 0).im * (z t 1).im * (((z t 0).re - (z t 1).re) ^ 2 + S₀ ^ 2)) :=
    (div_eq_iff hden_pos.ne').mp hW_eq
  have hδ1 : δ ≤ S₀ / 4 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ S₀ / (16 * W₀) := (min_le_left _ _).trans (min_le_right _ _)
  have hδ3 : δ ≤ √W₀ / 2 * S₀ := min_le_right _ _
  by_cases hdiff : S₀ / 2 ≤ |(z t 0).im - (z t 1).im|
  · have hd2 : (S₀ / 2) ^ 2 ≤ ((z t 0).im - (z t 1).im) ^ 2 := by
      rw [← sq_abs ((z t 0).im - (z t 1).im)]; exact sq_le_sq' (by linarith) hdiff
    have hnorm_ge : S₀ / 2 ≤ ‖z t 0 - z t 1‖ := by
      have hsq : (S₀ / 2) ^ 2 ≤ ‖z t 0 - z t 1‖ ^ 2 := by
        rw [norm_sq_sub_eq_coord]; nlinarith [sq_nonneg ((z t 0).re - (z t 1).re)]
      nlinarith [norm_nonneg (z t 0 - z t 1)]
    have h4norm : ((z t 0).re - (z t 1).re) ^ 2 + S₀ ^ 2 ≤ 4 * ‖z t 0 - z t 1‖ ^ 2 := by
      rw [norm_sq_sub_eq_coord]; nlinarith [sq_nonneg ((z t 0).re - (z t 1).re)]
    have hy_prod : S₀ ^ 2 ≤ 16 * W₀ * (z t 0).im * (z t 1).im := by
      have hmul := mul_le_mul_of_nonneg_left h4norm (sq_nonneg S₀)
      rw [show S₀ ^ 2 * (4 * ‖z t 0 - z t 1‖ ^ 2) = 4 * (S₀ ^ 2 * ‖z t 0 - z t 1‖ ^ 2) by ring,
        hrel] at hmul
      have hcancel : (S₀ ^ 2 - 16 * W₀ * (z t 0).im * (z t 1).im) *
          (((z t 0).re - (z t 1).re) ^ 2 + S₀ ^ 2) ≤ 0 := by linarith
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hcancel hDp_pos)
    have hy0_ge : S₀ / (16 * W₀) ≤ (z t 0).im := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [show (z t 1).im ≤ S₀ by linarith]
    have hy1_ge : S₀ / (16 * W₀) ≤ (z t 1).im := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [show (z t 0).im ≤ S₀ by linarith]
    exact ⟨hδ2.trans hy0_ge, hδ2.trans hy1_ge, hδ1.trans (by linarith)⟩
  · push Not at hdiff
    rw [abs_lt] at hdiff
    have hy0_ge : S₀ / 4 ≤ (z t 0).im := by linarith [hdiff.1]
    have hy1_ge : S₀ / 4 ≤ (z t 1).im := by linarith [hdiff.2]
    have hnorm_sq : (√W₀ / 2 * S₀) ^ 2 ≤ ‖z t 0 - z t 1‖ ^ 2 := by
      have hp1 : S₀ ^ 4 / 4 ≤
          4 * (z t 0).im * (z t 1).im * (((z t 0).re - (z t 1).re) ^ 2 + S₀ ^ 2) := by
        have hs2 : S₀ ^ 2 ≤ ((z t 0).re - (z t 1).re) ^ 2 + S₀ ^ 2 :=
          le_add_of_nonneg_left (sq_nonneg _)
        have hy_prod : S₀ ^ 2 / 4 ≤ 4 * (z t 0).im * (z t 1).im := by nlinarith
        nlinarith
      have h1 : W₀ * (S₀ ^ 4 / 4) ≤ S₀ ^ 2 * ‖z t 0 - z t 1‖ ^ 2 := by
        rw [hrel]; exact mul_le_mul_of_nonneg_left hp1 hW₀.le
      have h2 : (√W₀ / 2 * S₀) ^ 2 = W₀ * S₀ ^ 2 / 4 := by
        rw [mul_pow, div_pow, Real.sq_sqrt hW₀.le]; ring
      rw [h2]
      have hcancel : (W₀ * S₀ ^ 2 / 4 - ‖z t 0 - z t 1‖ ^ 2) * S₀ ^ 2 ≤ 0 := by linarith
      exact sub_nonpos.mp (nonpos_of_mul_nonpos_left hcancel (sq_pos_of_pos hS₀))
    have hnorm_ge : √W₀ / 2 * S₀ ≤ ‖z t 0 - z t 1‖ := by
      nlinarith [norm_nonneg (z t 0 - z t 1), Real.sqrt_pos.mpr hW₀]
    exact ⟨hδ1.trans hy0_ge, hδ1.trans hy1_ge, hδ3.trans hnorm_ge⟩

private lemma dipole_im_velocity_bound (γ : ℝ) {w : Fin 2 → ℂ} {B₀ : ℝ}
    (hw : IsUpperHalfPlaneVortexConfig w) (hB₀ : 0 < B₀) (hdist : √B₀ ≤ ‖w 0 - w 1‖)
    (j : Fin 2) :
    ‖(halfPlaneVortexVelocity ![γ, -γ] w j).im‖ ≤ |γ| / (2 * Real.pi * √B₀) := by
  have hw_eq : (![w 0, w 1] : Fin 2 → ℂ) = w := by ext k; fin_cases k <;> rfl
  have hy0 := hw.im_pos 0; have hy1 := hw.im_pos 1
  have hDp : 0 < ((w 0).re - (w 1).re) ^ 2 + ((w 0).im + (w 1).im) ^ 2 := by positivity
  have hDm : 0 < ((w 0).re - (w 1).re) ^ 2 + ((w 0).im - (w 1).im) ^ 2 := by
    rw [← norm_sq_sub_eq_coord]; exact lt_of_lt_of_le (by positivity : 0 < (√B₀) ^ 2)
      (sq_le_sq' (by linarith [Real.sqrt_pos.mpr hB₀, norm_nonneg (w 0 - w 1)]) hdist)
  have h4y : 4 * (w 0).im * (w 1).im ≤
      ((w 0).re - (w 1).re) ^ 2 + ((w 0).im + (w 1).im) ^ 2 := by
    nlinarith [sq_nonneg ((w 0).re - (w 1).re), sq_nonneg ((w 0).im - (w 1).im)]
  have hx_le : |(w 0).re - (w 1).re| * √B₀ ≤
      ((w 0).re - (w 1).re) ^ 2 + ((w 0).im - (w 1).im) ^ 2 := by
    have hx_norm : |(w 0).re - (w 1).re| ≤ ‖w 0 - w 1‖ := by
      simpa only [Complex.sub_re] using Complex.abs_re_le_norm (w 0 - w 1)
    calc |(w 0).re - (w 1).re| * √B₀
        ≤ ‖w 0 - w 1‖ * ‖w 0 - w 1‖ :=
          mul_le_mul hx_norm hdist (Real.sqrt_nonneg _) (norm_nonneg _)
      _ = ((w 0).re - (w 1).re) ^ 2 + ((w 0).im - (w 1).im) ^ 2 := by
          rw [← sq, norm_sq_sub_eq_coord]
  have hprod_le : (2 * |γ| / Real.pi) * (|(w 0).re - (w 1).re| * (w 0).im * (w 1).im) ≤
      (|γ| / (2 * Real.pi * √B₀)) *
        ((((w 0).re - (w 1).re) ^ 2 + ((w 0).im + (w 1).im) ^ 2) *
          (((w 0).re - (w 1).re) ^ 2 + ((w 0).im - (w 1).im) ^ 2)) := by
    have h1 := mul_le_mul h4y hx_le (by positivity) hDp.le
    have hB_pos : 0 < √B₀ := Real.sqrt_pos.mpr hB₀
    conv_rhs => rw [div_mul_eq_mul_div]
    rw [le_div_iff₀ (by positivity)]
    have hrew1 : 2 * |γ| / Real.pi * (|(w 0).re - (w 1).re| * (w 0).im * (w 1).im) *
        (2 * Real.pi * √B₀) =
        |γ| * (4 * (w 0).im * (w 1).im * (|(w 0).re - (w 1).re| * √B₀)) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp; ring
    rw [hrew1]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg γ)
  rw [Real.norm_eq_abs, ← hw_eq]
  have hw' : IsUpperHalfPlaneVortexConfig ![w 0, w 1] := by rwa [hw_eq]
  fin_cases j
  · change |(halfPlaneVortexVelocity ![γ, -γ] ![w 0, w 1] 0).im| ≤ |γ| / (2 * Real.pi * √B₀)
    rw [halfPlaneVortexVelocity_zero_im γ (-γ) hw', abs_div, abs_of_pos (mul_pos hDp hDm),
      div_le_iff₀ (mul_pos hDp hDm), abs_mul, abs_mul, abs_mul, abs_div,
      abs_of_pos Real.pi_pos, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2), abs_neg,
      abs_of_pos hy0, abs_of_pos hy1]
    exact hprod_le
  · change |(halfPlaneVortexVelocity ![γ, -γ] ![w 0, w 1] 1).im| ≤ |γ| / (2 * Real.pi * √B₀)
    rw [halfPlaneVortexVelocity_one_im γ (-γ) hw', abs_div, abs_of_pos (mul_pos hDp hDm),
      div_le_iff₀ (mul_pos hDp hDm), abs_mul, abs_mul, abs_mul, abs_neg, abs_div,
      abs_of_pos Real.pi_pos, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
      abs_of_pos hy0, abs_of_pos hy1]
    exact hprod_le

private lemma dipole_sep_on_Icc {γ : ℝ} (hγ : γ ≠ 0) {z₀ : Fin 2 → ℂ}
    (hz₀ : IsUpperHalfPlaneVortexConfig z₀) {T_max : ℝ} (hT_max : 0 < T_max) :
    ∃ δ > 0, ∀ T ∈ Icc 0 T_max, ∀ z : ℝ → Fin 2 → ℂ,
      ODE.IsLocalForwardODESol (halfPlaneVortexVelocity ![γ, -γ])
        (upperHalfPlaneConfigSet (Fin 2)) z₀ T z →
      ∀ t ∈ Icc 0 T, δ ≤ (z t 0).im ∧ δ ≤ (z t 1).im ∧ δ ≤ ‖z t 0 - z t 1‖ := by
  let E₀ := Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian 1 (-1) (z₀ 0) (z₀ 1))
  have hE₀ : 0 < E₀ := Real.exp_pos _
  let B₀ := E₀⁻¹
  have hB₀ : 0 < B₀ := inv_pos.mpr hE₀
  let My := |γ| / (2 * Real.pi * √B₀)
  let Ymax := max (z₀ 0).im (z₀ 1).im + My * T_max
  have hYmax : 0 < Ymax := by
    have : 0 < max (z₀ 0).im (z₀ 1).im := lt_of_lt_of_le (hz₀.im_pos 0) (le_max_left _ _)
    positivity
  let δ := min √B₀ (B₀ / (4 * Ymax))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun T hT z hz t ht ↦ ?_⟩
  have htraj := isHalfPlaneVortexTrajectoryOn_of_localForwardODESol hz
  have hpoint : ∀ s ∈ Icc 0 T, √B₀ ≤ ‖z s 0 - z s 1‖ ∧ B₀ ≤ 4 * (z s 0).im * (z s 1).im := by
    intro s hs
    have hcfg := htraj.config hs
    have sy0 := hcfg.im_pos 0; have sy1 := hcfg.im_pos 1
    have sne := hcfg.pairwise_ne (by decide : (0 : Fin 2) ≠ 1)
    have hH_eq : twoVortexHalfPlaneHamiltonian 1 (-1) (z s 0) (z s 1) =
        twoVortexHalfPlaneHamiltonian 1 (-1) (z₀ 0) (z₀ 1) := by
      have h1 := twoVortexHalfPlaneHamiltonian_mul_left γ 1 (-1) (z s 0) (z s 1)
      have h2 := twoVortexHalfPlaneHamiltonian_mul_left γ 1 (-1) (z₀ 0) (z₀ 1)
      simp only [mul_one, mul_neg] at h1 h2
      have hvec : ∀ u : ℝ, (![z u 0, z u 1] : Fin 2 → ℂ) = z u := fun u ↦ by
        ext j; fin_cases j <;> rfl
      have hz0_vec : (![z₀ 0, z₀ 1] : Fin 2 → ℂ) = z₀ := by ext j; fin_cases j <;> rfl
      have hcons := htraj.halfPlaneVortexHamiltonian_eq (convex_Icc 0 T) hs ⟨le_rfl, hz.nonneg⟩
      rw [hz.apply_zero, ← hvec s, ← hz0_vec, ← twoVortexHalfPlaneHamiltonian_eq,
        ← twoVortexHalfPlaneHamiltonian_eq, h1, h2] at hcons
      exact mul_left_cancel₀ (pow_ne_zero 2 hγ) hcons
    have hE_eq : Real.exp (-4 * Real.pi * twoVortexHalfPlaneHamiltonian 1 (-1) (z s 0) (z s 1)) =
        E₀ := by rw [hH_eq]
    rw [exp_neg_four_pi_mul_twoVortexHalfPlaneHamiltonian_dipole sy0 sy1 sne,
      ← norm_sq_sub_eq_coord] at hE_eq
    have hDp : 0 < ((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2 := by positivity
    have hDm : 0 < ‖z s 0 - z s 1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr sne))
    have hrel : 4 * (z s 0).im * (z s 1).im * ‖z s 0 - z s 1‖ ^ 2 =
        B₀ * (((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2) := by
      have hmul := (div_eq_iff (by positivity :
        4 * (z s 0).im * (z s 1).im * ‖z s 0 - z s 1‖ ^ 2 ≠ 0)).mp hE_eq
      have h1 := congr_arg (B₀ * ·) hmul
      rw [← mul_assoc, inv_mul_cancel₀ hE₀.ne', one_mul] at h1
      exact h1.symm
    have h4y_le : 4 * (z s 0).im * (z s 1).im ≤
        ((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2 := by
      nlinarith [sq_nonneg ((z s 0).re - (z s 1).re), sq_nonneg ((z s 0).im - (z s 1).im)]
    have hnorm_le : ‖z s 0 - z s 1‖ ^ 2 ≤
        ((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2 := by
      rw [norm_sq_sub_eq_coord]; nlinarith
    have hB_le_norm : B₀ ≤ ‖z s 0 - z s 1‖ ^ 2 := by
      have hle : B₀ * (((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2) ≤
          ‖z s 0 - z s 1‖ ^ 2 *
            (((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2) := by
        linarith [mul_le_mul_of_nonneg_right h4y_le (sq_nonneg ‖z s 0 - z s 1‖)]
      exact le_of_mul_le_mul_right hle hDp
    have hB_le_4y : B₀ ≤ 4 * (z s 0).im * (z s 1).im := by
      have hle : B₀ * (((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2) ≤
          (4 * (z s 0).im * (z s 1).im) *
            (((z s 0).re - (z s 1).re) ^ 2 + ((z s 0).im + (z s 1).im) ^ 2) := by
        linarith [mul_le_mul_of_nonneg_left hnorm_le
          (by positivity : 0 ≤ 4 * (z s 0).im * (z s 1).im)]
      exact le_of_mul_le_mul_right hle hDp
    exact ⟨Real.sqrt_le_iff.mpr ⟨norm_nonneg _, hB_le_norm⟩, hB_le_4y⟩
  have hy_upper : ∀ j : Fin 2, (z t j).im ≤ Ymax := by
    intro j
    have him_deriv : ∀ s ∈ Icc 0 t,
        HasDerivWithinAt (fun u ↦ (z u j).im)
          ((halfPlaneVortexVelocity ![γ, -γ] (z s) j).im) (Icc 0 t) s := fun s hs ↦ by
      have hd := (htraj.hasDerivWithinAt ⟨hs.1, hs.2.trans ht.2⟩ j).mono (Icc_subset_Icc_right ht.2)
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivWithinAt s hd
    have him_bound : ∀ s ∈ Icc 0 t, ‖(halfPlaneVortexVelocity ![γ, -γ] (z s) j).im‖ ≤ My :=
      fun s hs ↦ dipole_im_velocity_bound γ (htraj.config ⟨hs.1, hs.2.trans ht.2⟩) hB₀
        (hpoint s ⟨hs.1, hs.2.trans ht.2⟩).1 j
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le him_deriv him_bound
      (convex_Icc 0 t) (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1)
    rw [Real.norm_eq_abs, hz.apply_zero, sub_zero, Real.norm_of_nonneg ht.1] at hmvt
    have hMy_nonneg : 0 ≤ My := by positivity
    have hMt : My * t ≤ My * T_max := mul_le_mul_of_nonneg_left (ht.2.trans hT.2) hMy_nonneg
    have h0_le : (z₀ j).im ≤ max (z₀ 0).im (z₀ 1).im := by
      fin_cases j
      · exact le_max_left _ _
      · exact le_max_right _ _
    linarith [(abs_le.mp hmvt).2]
  obtain ⟨hdist, hprod⟩ := hpoint t ht
  have hy0_ge : B₀ / (4 * Ymax) ≤ (z t 0).im := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hy_upper 1, (htraj.config ht).im_pos 0]
  have hy1_ge : B₀ / (4 * Ymax) ≤ (z t 1).im := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [hy_upper 0, (htraj.config ht).im_pos 1]
  exact ⟨(min_le_right _ _).trans hy0_ge, (min_le_right _ _).trans hy1_ge,
    (min_le_left _ _).trans hdist⟩

private lemma exists_globalForward_of_bounded_trap {Γ : Fin 2 → ℝ} {z₀ : Fin 2 → ℂ}
    (hz₀ : IsUpperHalfPlaneVortexConfig z₀)
    (hsep : ∀ T_max > (0 : ℝ), ∃ δ > 0, ∀ T ∈ Icc 0 T_max, ∀ z : ℝ → Fin 2 → ℂ,
      ODE.IsLocalForwardODESol (halfPlaneVortexVelocity Γ)
        (upperHalfPlaneConfigSet (Fin 2)) z₀ T z →
      ∀ t ∈ Icc 0 T, δ ≤ (z t 0).im ∧ δ ≤ (z t 1).im ∧ δ ≤ ‖z t 0 - z t 1‖) :
    ∃ z : ℝ → Fin 2 → ℂ,
      ODE.IsGlobalForwardODESol (halfPlaneVortexVelocity Γ)
        (upperHalfPlaneConfigSet (Fin 2)) z₀ z := by
  rcases ODE.exists_globalForwardODESol_or_compact_exit isOpen_upperHalfPlaneConfigSet
    (locallyLipschitzOn_halfPlaneVortexVelocity Γ) hz₀ with
    ⟨z, hz, _⟩ | ⟨T_max, hT_max, z, _, hz_ico, _, hexit⟩
  · exact ⟨z, hz⟩
  · obtain ⟨δ, hδ, hδ_sep⟩ := hsep T_max hT_max
    let R := ‖z₀‖ + ((|Γ 0| + |Γ 1|) / (Real.pi * δ)) * T_max
    obtain ⟨t₀, ht₀, hout⟩ := hexit (compactTrapSet δ R) (isCompact_compactTrapSet δ R)
      (compactTrapSet_subset_upperHalfPlaneConfigSet hδ R)
    have hloc : ODE.IsLocalForwardODESol (halfPlaneVortexVelocity Γ)
        (upperHalfPlaneConfigSet (Fin 2)) z₀ t₀ z :=
      hz_ico.restrict_Icc ht₀.1 ht₀.2
    have hmem := mem_compactTrapSet_of_sep_on_Icc hloc ht₀.2.le hδ
      (hδ_sep t₀ ⟨ht₀.1, ht₀.2.le⟩ z hloc) t₀ ⟨ht₀.1, le_rfl⟩
    exact False.elim (hout t₀ ⟨le_rfl, ht₀.2⟩ hmem)

private lemma halfPlaneVortexVelocity_neg_circ (Γ : Fin 2 → ℝ) :
    halfPlaneVortexVelocity (-Γ) = -halfPlaneVortexVelocity Γ := by
  ext z j
  simp [halfPlaneVortexVelocity_apply, neg_smul, Finset.sum_neg_distrib]
  abel

private lemma existsUnique_global_of_forward_and_backward {Γ : Fin 2 → ℝ} {z₀ : Fin 2 → ℂ}
    (hfwd : ∃ z : ℝ → Fin 2 → ℂ,
      ODE.IsGlobalForwardODESol (halfPlaneVortexVelocity Γ)
        (upperHalfPlaneConfigSet (Fin 2)) z₀ z)
    (hbwd : ∃ z : ℝ → Fin 2 → ℂ,
      ODE.IsGlobalForwardODESol (halfPlaneVortexVelocity (-Γ))
        (upperHalfPlaneConfigSet (Fin 2)) z₀ z) :
    ∃! z : ℝ → Fin 2 → ℂ, IsHalfPlaneVortexTrajectoryOn Γ univ z ∧ z 0 = z₀ := by
  obtain ⟨z_pos, hz_pos⟩ := hfwd
  obtain ⟨z_neg, hz_neg⟩ := hbwd
  let z : ℝ → Fin 2 → ℂ := fun t ↦ if 0 ≤ t then z_pos t else z_neg (-t)
  have hz0 : z 0 = z₀ := by simp [z, hz_pos.apply_zero]
  have hz_cfg : ∀ t : ℝ, IsUpperHalfPlaneVortexConfig (z t) := fun t ↦ by
    by_cases ht : 0 ≤ t
    · rw [show z t = z_pos t from ite_eq_left ht]
      exact mem_upperHalfPlaneConfigSet_iff.mp (hz_pos.mem_domain ht)
    · have hlt : t < 0 := not_le.mp ht
      rw [show z t = z_neg (-t) from ite_eq_right ht]
      exact mem_upperHalfPlaneConfigSet_iff.mp (hz_neg.mem_domain (neg_nonneg.mpr hlt.le))
  have hz_deriv : ∀ t : ℝ, HasDerivAt z (halfPlaneVortexVelocity Γ (z t)) t := by
    intro t
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hev : z =ᶠ[nhds t] fun s ↦ z_neg (-s) := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact ite_eq_right (not_le.mpr hs)
      have hd_neg := (hz_neg.hasDerivAt (neg_pos.mpr hlt)).scomp t (hasDerivAt_neg t)
      rw [halfPlaneVortexVelocity_neg_circ] at hd_neg
      have hd : HasDerivAt (fun s ↦ z_neg (-s)) (halfPlaneVortexVelocity Γ (z_neg (-t))) t :=
        hd_neg.congr_deriv (by simp)
      rw [show z t = z_neg (-t) from ite_eq_right (not_le.mpr hlt)]
      exact hd.congr_of_eventuallyEq hev
    · rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
      have h_right : HasDerivWithinAt z (halfPlaneVortexVelocity Γ (z 0)) (Ici 0) 0 := by
        have heq_r : EqOn z z_pos (Ici 0) := fun s hs ↦ ite_eq_left hs
        rw [hz0, ← hz_pos.apply_zero]
        exact (hz_pos.hasDerivWithinAt le_rfl).congr heq_r (ite_eq_left le_rfl)
      have h_left : HasDerivWithinAt z (halfPlaneVortexVelocity Γ (z 0)) (Iic 0) 0 := by
        have heq_l : EqOn z (fun s ↦ z_neg (-s)) (Iic 0) := fun s hs ↦ by
          rcases hs.eq_or_lt with rfl | hslt
          · simp [z, hz_pos.apply_zero, hz_neg.apply_zero]
          · exact ite_eq_right (not_le.mpr hslt)
        have hmaps : MapsTo Neg.neg (Iic (0 : ℝ)) (Ici (0 : ℝ)) :=
          fun s hs ↦ neg_nonneg.mpr hs
        have hz_neg0 : HasDerivWithinAt z_neg
            (halfPlaneVortexVelocity (-Γ) (z_neg (-0))) (Ici 0) (-0) := by
          simpa only [neg_zero] using hz_neg.hasDerivWithinAt le_rfl
        have hd0 := hz_neg0.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt hmaps
        rw [neg_zero, halfPlaneVortexVelocity_neg_circ, hz_neg.apply_zero] at hd0
        have hd0' : HasDerivWithinAt (fun s ↦ z_neg (-s))
            (halfPlaneVortexVelocity Γ z₀) (Iic 0) 0 := hd0.congr_deriv (by simp)
        rw [hz0]
        exact hd0'.congr heq_l (by simp [z, hz_pos.apply_zero, hz_neg.apply_zero])
      exact h_left.union h_right
    · have hev : z =ᶠ[nhds t] z_pos := by
        filter_upwards [Ioi_mem_nhds hgt] with s (hs : 0 < s)
        exact ite_eq_left hs.le
      rw [show z t = z_pos t from ite_eq_left hgt.le]
      exact (hz_pos.hasDerivAt hgt).congr_of_eventuallyEq hev
  have hz_traj : IsHalfPlaneVortexTrajectoryOn Γ univ z :=
    isHalfPlaneVortexTrajectoryOn_univ_iff.mpr
      ⟨hz_cfg, fun t j ↦ (hasDerivAt_pi.mp (hz_deriv t)) j⟩
  refine ⟨z, ⟨hz_traj, hz0⟩, fun w ⟨hw_traj, hw0⟩ ↦ ?_⟩
  obtain ⟨hw_cfg, hw_d⟩ := isHalfPlaneVortexTrajectoryOn_univ_iff.mp hw_traj
  have hw_pos : ODE.IsGlobalForwardODESol (halfPlaneVortexVelocity Γ)
      (upperHalfPlaneConfigSet (Fin 2)) z₀ w :=
    ⟨hw0, fun t _ ↦ hw_cfg t, fun t _ ↦ (hasDerivAt_pi.mpr (hw_d t)).hasDerivWithinAt⟩
  have hw_neg : ODE.IsGlobalForwardODESol (halfPlaneVortexVelocity (-Γ))
      (upperHalfPlaneConfigSet (Fin 2)) z₀ (fun s ↦ w (-s)) := by
    refine ⟨by simpa using hw0, fun s _ ↦ hw_cfg (-s), fun s _ ↦ ?_⟩
    have hd : HasDerivWithinAt (fun u ↦ w (-u))
        ((-1 : ℝ) • halfPlaneVortexVelocity Γ (w (-s))) (Ici 0) s :=
      ((hasDerivAt_pi.mpr (hw_d (-s))).scomp s (hasDerivAt_neg s)).hasDerivWithinAt
    rw [halfPlaneVortexVelocity_neg_circ]
    exact hd.congr_deriv (by simp)
  have heq_pos := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_halfPlaneVortexVelocity Γ) hw_pos hz_pos
  have heq_neg := ODE.eqOn_Ici_of_locallyLipschitzOn
    (locallyLipschitzOn_halfPlaneVortexVelocity (-Γ)) hw_neg hz_neg
  ext t j
  by_cases ht : 0 ≤ t
  · simp only [z, ite_eq_left ht, heq_pos ht]
  · have hlt : t < 0 := not_le.mp ht
    have hwn := congr_fun (heq_neg (neg_nonneg.mpr hlt.le)) j
    simp only [z, ite_eq_right ht]
    simpa [neg_neg] using hwn

/-- **Global-in-time collision-free flow existence and uniqueness for a half-plane vortex pair.**
For every nonzero circulation $\gamma \neq 0$ and every initial admissible configuration $z_0$ of
two point vortices in the open upper half-plane, there exists a unique global trajectory $z :
\mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$ with circulations $(\gamma, \gamma)$ and $z(0) =
z_0$; in particular, the vortices never collide with each other or with the boundary
$\mathrm{Im}\,z = 0$ in finite forward or backward time. -/
theorem existsUnique_global_halfPlaneVortexPair_trajectory {γ : ℝ} (hγ : γ ≠ 0)
    {z₀ : Fin 2 → ℂ} (hz₀ : IsUpperHalfPlaneVortexConfig z₀) :
    ∃! z : ℝ → Fin 2 → ℂ, IsHalfPlaneVortexTrajectoryOn ![γ, γ] univ z ∧ z 0 = z₀ := by
  have hfwd : ∀ {c : ℝ}, c ≠ 0 → ∃ z : ℝ → Fin 2 → ℂ,
      ODE.IsGlobalForwardODESol (halfPlaneVortexVelocity ![c, c])
        (upperHalfPlaneConfigSet (Fin 2)) z₀ z := fun {c} hc ↦ by
    obtain ⟨δ, hδ, hsep⟩ := pair_uniform_sep hc hz₀
    exact exists_globalForward_of_bounded_trap hz₀ fun _ _ ↦
      ⟨δ, hδ, fun T hT z hz ↦ hsep T hT.1 z hz⟩
  have hneg_vec : -![γ, γ] = ![-γ, -γ] := by ext j; fin_cases j <;> rfl
  refine existsUnique_global_of_forward_and_backward (hfwd hγ) ?_
  rw [hneg_vec]; exact hfwd (neg_ne_zero.mpr hγ)

/-- **Global-in-time collision-free flow existence and uniqueness for a half-plane vortex dipole.**
For every nonzero circulation $\gamma \neq 0$ and every initial admissible configuration $z_0$ of
two point vortices in the open upper half-plane, there exists a unique global trajectory $z :
\mathbb{R} \to \mathrm{Fin}\,2 \to \mathbb{C}$ with opposite circulations $(\gamma, -\gamma)$ and
$z(0) = z_0$; in particular, the dipole vortices never collide with each other or with the boundary
$\mathrm{Im}\,z = 0$ in finite forward or backward time. -/
theorem existsUnique_global_halfPlaneVortexDipole_trajectory {γ : ℝ} (hγ : γ ≠ 0)
    {z₀ : Fin 2 → ℂ} (hz₀ : IsUpperHalfPlaneVortexConfig z₀) :
    ∃! z : ℝ → Fin 2 → ℂ, IsHalfPlaneVortexTrajectoryOn ![γ, -γ] univ z ∧ z 0 = z₀ := by
  have hfwd : ∀ {c : ℝ}, c ≠ 0 → ∃ z : ℝ → Fin 2 → ℂ,
      ODE.IsGlobalForwardODESol (halfPlaneVortexVelocity ![c, -c])
        (upperHalfPlaneConfigSet (Fin 2)) z₀ z := fun {c} hc ↦
    exists_globalForward_of_bounded_trap hz₀ fun T_max hT_max ↦
      dipole_sep_on_Icc hc hz₀ hT_max
  have hneg_vec : -![γ, -γ] = ![-γ, -(-γ)] := by ext j; fin_cases j <;> simp
  refine existsUnique_global_of_forward_and_backward (hfwd hγ) ?_
  rw [hneg_vec]; exact hfwd (neg_ne_zero.mpr hγ)

end GlobalFlow

end Papers.arxiv_2104_02225

end
