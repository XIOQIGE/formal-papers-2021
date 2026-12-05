module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I.
   Azizbayov, "Nonlinear inverse problem for identifying a coefficient of the lowest term in
   hyperbolic equation with nonlocal conditions", arXiv:2110.15578,
   https://arxiv.org/abs/2110.15578. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_15578.ModalReduction

import PaperLib.Analysis.Fourier.SamarskiiIonkinSystem.BesselDecay
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Papers.arxiv_2110_15578.Equivalence
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Coupled Green Mode Bounds and `CondC4` Space-Time Estimates for `arXiv:2110.15578`

This module formalizes the coupled homogeneous Green mode integrals `coupledHomOne` and
`coupledHomTwo`, their closed-form secular evaluations, and the unconditional `rhoOne`/`rhoTwo`
bounds appearing in `(19)` and `(25)`, together with the space-time $L^2$ Bessel decay bounds and
pointwise spatial Samarskii–Ionkin series representation under `CondC4` for Mehdiyeva,
Mehraliyev, and Azizbayov (`arXiv:2110.15578v1`), verified under standard Lean axioms.

## Source correspondence

- Coupled homogeneous integrals and closed-form identities (`lines 318–352, 395–425`):
  `coupledHomOne`, `coupledHomTwo`, `integral_greenMode_mul_harmonicModalHom`,
  `coupledHomOne_eq`, and `coupledHomTwo_eq`.
- Unconditional $\rho_1, \rho_2$ estimates (`lines 515–522, 537–547`):
  `abs_freq_mul_coupledHomOne_le` and `abs_freq_mul_coupledHomTwo_le`.
- `CondC4` space-time Bessel estimates and spatial series (`lines 264–267, 551–602`):
  `abs_samarskiiIonkinCoeff_zero_le`, `sqrt_integral_coeff_zero_sq_le_of_condC4`,
  `condC4_odd_modal_l2_bound`, `condC4_even_modal_l2_bound`, `condC4_spatial_coeff_l1_bound`,
  `condC4_spatial_series_summable`, and `condC4_spatial_series_eq`.
-/

public section

namespace Papers.arxiv_2110_15578

open MeasureTheory Set

/-! ### 1. Coupled Homogeneous Integrals and Closed-Form Identities -/

/-- First coupled homogeneous Green integral $\int_0^T G_{k+1}(t, \tau) H_1(\tau)\,d\tau$ where
$H_1(\tau) = \rho_{k+1}(T)^{-1}(\cos(\lambda_{k+1}\tau) + \delta_2\cos(\lambda_{k+1}(T - \tau)))$.
-/
noncomputable def coupledHomOne (T δ₁ δ₂ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * ((1 / rhoMode δ₁ δ₂ T k) *
    (Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * τ) +
      δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ))))

theorem coupledHomOne_def (T δ₁ δ₂ : ℝ) (k : ℕ) (t : ℝ) :
    coupledHomOne T δ₁ δ₂ k t = ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      ((1 / rhoMode δ₁ δ₂ T k) * (Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * τ) +
        δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)))) := by rfl

/-- Second coupled homogeneous Green integral $\int_0^T G_{k+1}(t, \tau) H_2(\tau)\,d\tau$ where
$H_2(\tau) = \rho_{k+1}(T)^{-1}(\sin(\lambda_{k+1}\tau) - \delta_1\sin(\lambda_{k+1}(T - \tau)))$.
-/
noncomputable def coupledHomTwo (T δ₁ δ₂ : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * ((1 / rhoMode δ₁ δ₂ T k) *
    (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * τ) -
      δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ))))

theorem coupledHomTwo_def (T δ₁ δ₂ : ℝ) (k : ℕ) (t : ℝ) :
    coupledHomTwo T δ₁ δ₂ k t = ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ *
      ((1 / rhoMode δ₁ δ₂ T k) * (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * τ) -
        δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)))) := by rfl

private lemma continuous_greenMode_snd (δ₁ δ₂ T : ℝ) (k : ℕ) (t : ℝ) :
    Continuous (fun τ ↦ greenMode δ₁ δ₂ T k t τ) := by
  have heq : (fun τ ↦ greenMode δ₁ δ₂ T k t τ) = fun τ ↦
      -(1 / (rhoMode δ₁ δ₂ T k * Fourier.samarskiiIonkinFreq (k + 1))) *
        (δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - τ)) *
            Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₁ * δ₂ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (t - τ))) +
        (1 / Fourier.samarskiiIonkinFreq (k + 1)) *
          Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * max 0 (t - τ)) := by
    ext τ; by_cases hle : t ≤ τ
    · rw [greenMode_of_le δ₁ δ₂ T k hle, max_eq_left (sub_nonpos.mpr hle)]; simp
    · rw [greenMode_of_lt δ₁ δ₂ T k (not_le.mp hle),
        max_eq_right (sub_nonneg.mpr (not_le.mp hle).le)]
  rw [heq]; fun_prop

/-- Bilinear decomposition of $\int_0^T G_{k+1}(t, \tau) u_{k+1}^{\mathrm{hom}}(\tau)\,d\tau$
into `coupledHomOne` and `coupledHomTwo`. -/
theorem integral_greenMode_mul_harmonicModalHom (T δ₁ δ₂ c₁ c₂ : ℝ) (k : ℕ) (t : ℝ) :
    ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * harmonicModalHom T δ₁ δ₂ c₁ c₂ k τ =
      c₁ * coupledHomOne T δ₁ δ₂ k t +
        (c₂ / Fourier.samarskiiIonkinFreq (k + 1)) * coupledHomTwo T δ₁ δ₂ k t := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let h₁ : ℝ → ℝ := fun τ ↦ (1 / rhoMode δ₁ δ₂ T k) *
    (Real.cos (lam * τ) + δ₂ * Real.cos (lam * (T - τ)))
  let h₂ : ℝ → ℝ := fun τ ↦ (1 / rhoMode δ₁ δ₂ T k) *
    (Real.sin (lam * τ) - δ₁ * Real.sin (lam * (T - τ)))
  have hcG := continuous_greenMode_snd δ₁ δ₂ T k t
  have hi₁ : IntervalIntegrable (fun τ ↦ c₁ * (greenMode δ₁ δ₂ T k t τ * h₁ τ)) volume 0 T :=
    (continuous_const.mul (hcG.mul (by dsimp [h₁]; fun_prop))).intervalIntegrable 0 T
  have hi₂ : IntervalIntegrable (fun τ ↦ (c₂ / lam) * (greenMode δ₁ δ₂ T k t τ * h₂ τ))
      volume 0 T :=
    (continuous_const.mul (hcG.mul (by dsimp [h₂]; fun_prop))).intervalIntegrable 0 T
  have hcongr : ∫ τ in (0 : ℝ)..T,
      greenMode δ₁ δ₂ T k t τ * harmonicModalHom T δ₁ δ₂ c₁ c₂ k τ =
      ∫ τ in (0 : ℝ)..T, (c₁ * (greenMode δ₁ δ₂ T k t τ * h₁ τ) +
        (c₂ / lam) * (greenMode δ₁ δ₂ T k t τ * h₂ τ)) :=
    intervalIntegral.integral_congr fun τ _ ↦ by
      rw [harmonicModalHom_def]; dsimp only [h₁, h₂, lam]; ring
  rw [hcongr, intervalIntegral.integral_add hi₁ hi₂, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, coupledHomOne_def, coupledHomTwo_def]

private lemma harmonicModalSol_zero_eq_of_bvp {T δ₁ δ₂ : ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂)
    (k : ℕ) {g y y' : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 T))
    (hy' : ∀ s : ℝ, HasDerivAt y (y' s) s)
    (hy'' : ∀ s : ℝ, HasDerivAt y' (g s - Fourier.samarskiiIonkinFreq (k + 1) ^ 2 * y s) s)
    (hy_bc1 : y 0 + δ₁ * y T = 0) (hy_bc2 : y' 0 + δ₂ * y' T = 0)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ = y t := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  have hs : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) T) := uniqueDiffOn_Icc hT
  have hd1 : ∀ s ∈ Set.Icc 0 T, derivWithin y (Set.Icc 0 T) s = y' s :=
    fun s h ↦ (hy' s).hasDerivWithinAt.derivWithin (hs s h)
  have hd2 : ∀ s ∈ Set.Icc 0 T,
      iteratedDerivWithin 2 y (Set.Icc 0 T) s = g s - lam ^ 2 * y s := fun s h ↦ by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDerivWithin_succ, iteratedDerivWithin_one,
      derivWithin_congr hd1 (hd1 s h)]
    exact (hy'' s).hasDerivWithinAt.derivWithin (hs s h)
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy' s).continuousAt
  have hy'_cont : Continuous y' := continuous_iff_continuousAt.mpr fun s ↦ (hy'' s).continuousAt
  have hc2 : ContDiffOn ℝ 2 y (Set.Icc 0 T) := by
    rw [show (2 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) from rfl,
      contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hs]
    refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
    · interval_cases m
      · simpa using hy_cont.continuousOn
      · exact hy'_cont.continuousOn.congr fun s h ↦ by simp [iteratedDerivWithin_one, hd1 s h]
      · exact (hg.sub (continuousOn_const.mul hy_cont.continuousOn)).congr fun s h ↦ hd2 s h
    · interval_cases m
      · intro s _; simpa using (hy' s).differentiableAt.differentiableWithinAt
      · intro s h; rw [iteratedDerivWithin_one]
        exact (hy'' s).differentiableAt.differentiableWithinAt.congr hd1 (hd1 s h)
  have hode : ∀ s ∈ Set.Icc 0 T, iteratedDerivWithin 2 y (Set.Icc 0 T) s + lam ^ 2 * y s = g s :=
    fun s h ↦ by rw [hd2 s h]; ring
  have hbc2 : derivWithin y (Set.Icc 0 T) 0 + δ₂ * derivWithin y (Set.Icc 0 T) T = 0 := by
    rw [hd1 0 ⟨le_rfl, hT.le⟩, hd1 T ⟨hT.le, le_rfl⟩]; exact hy_bc2
  have hsol := ((harmonicModalSol_iff (c₁ := 0) (c₂ := 0) hT hc1 k hg).mp
    ⟨hc2, hode, hy_bc1, hbc2⟩).2 t ht
  have hhom0 : harmonicModalHom T δ₁ δ₂ 0 0 k t = 0 := by rw [harmonicModalHom_def]; ring
  rw [harmonicModalSol_def, hhom0, zero_add] at hsol; exact hsol.symm

private lemma hd_add {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ f s + g s) (f' + g') t := hf.add hg
private lemma hd_sub {f g : ℝ → ℝ} {f' g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun s ↦ f s - g s) (f' - g') t := hf.sub hg
private lemma hd_sub_left (T t : ℝ) : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t :=
  (((hasDerivAt_const t T).sub (hasDerivAt_id' t)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
private lemma hd_cos (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (lam * s)) (-lam * Real.sin (lam * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul lam).cos
private lemma hd_sin (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (lam * s)) (lam * Real.cos (lam * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul lam).sin
private lemma hd_sub_cos (lam T t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (lam * (T - s))) (lam * Real.sin (lam * (T - t))) t :=
  (((hd_sub_left T t).const_mul lam).cos).congr_deriv (by ring)
private lemma hd_sub_sin (lam T t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (lam * (T - s))) (-lam * Real.cos (lam * (T - t))) t :=
  (((hd_sub_left T t).const_mul lam).sin).congr_deriv (by ring)
private lemma hd_id_sin (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * Real.sin (lam * s))
      (Real.sin (lam * t) + lam * t * Real.cos (lam * t)) t :=
  ((hasDerivAt_id' t).mul (hd_sin lam t)).congr_deriv (by ring)
private lemma hd_id_cos (lam t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ s * Real.cos (lam * s))
      (Real.cos (lam * t) - lam * t * Real.sin (lam * t)) t :=
  ((hasDerivAt_id' t).mul (hd_cos lam t)).congr_deriv (by ring)
private lemma hd_sub_sin_mul (lam T t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (T - s) * Real.sin (lam * (T - s)))
      (-Real.sin (lam * (T - t)) - lam * (T - t) * Real.cos (lam * (T - t))) t :=
  ((hd_sub_left T t).mul (hd_sub_sin lam T t)).congr_deriv (by ring)
private lemma hd_sub_cos_mul (lam T t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (T - s) * Real.cos (lam * (T - s)))
      (-Real.cos (lam * (T - t)) + lam * (T - t) * Real.sin (lam * (T - t))) t :=
  ((hd_sub_left T t).mul (hd_sub_cos lam T t)).congr_deriv (by ring)

/-- Exact closed-form evaluation of `λ_{k+1} * coupledHomOne T δ₁ δ₂ k t` on `[0, T]`. -/
theorem coupledHomOne_eq {T δ₁ δ₂ : ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    Fourier.samarskiiIonkinFreq (k + 1) * coupledHomOne T δ₁ δ₂ k t =
      (t * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₂ * (T - t) * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) /
        (2 * rhoMode δ₁ δ₂ T k) -
      (T * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * T) * (δ₁ + δ₂) /
          (2 * rhoMode δ₁ δ₂ T k ^ 2)) *
        (Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₂ * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let rk := rhoMode δ₁ δ₂ T k
  have hlam_ne : lam ≠ 0 := Fourier.samarskiiIonkinFreq_succ_pos k |>.ne'
  have hrk_ne : rk ≠ 0 := rhoMode_ne_zero hc1 T k
  let α : ℝ := T * Real.sin (lam * T) * (δ₁ + δ₂) / (2 * rk ^ 2)
  let g : ℝ → ℝ := fun s ↦ (1 / rk) * (Real.cos (lam * s) + δ₂ * Real.cos (lam * (T - s)))
  let y : ℝ → ℝ := fun s ↦ ((s * Real.sin (lam * s) + δ₂ * ((T - s) * Real.sin (lam * (T - s)))) /
    (2 * rk) - α * (Real.cos (lam * s) + δ₂ * Real.cos (lam * (T - s)))) / lam
  let y' : ℝ → ℝ := fun s ↦ ((Real.sin (lam * s) + lam * s * Real.cos (lam * s) -
    δ₂ * Real.sin (lam * (T - s)) - δ₂ * lam * (T - s) * Real.cos (lam * (T - s))) / (2 * rk) -
    α * (-lam * Real.sin (lam * s) + δ₂ * lam * Real.sin (lam * (T - s)))) / lam
  have hy' : ∀ s : ℝ, HasDerivAt y (y' s) s := fun s ↦ by
    have h1 := hd_add (hd_id_sin lam s) ((hd_sub_sin_mul lam T s).const_mul δ₂)
    have h2 := (hd_add (hd_cos lam s) ((hd_sub_cos lam T s).const_mul δ₂)).const_mul α
    exact (((hd_sub (h1.div_const (2 * rk)) h2).div_const lam)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv (by dsimp [y']; ring)
  have hy'' : ∀ s : ℝ, HasDerivAt y' (g s - lam ^ 2 * y s) s := fun s ↦ by
    have h1 := hd_sub (hd_add (hd_sin lam s) ((hd_id_cos lam s).const_mul lam))
      (hd_add ((hd_sub_sin lam T s).const_mul δ₂) ((hd_sub_cos_mul lam T s).const_mul (δ₂ * lam)))
    have h2 := (hd_add ((hd_sin lam s).const_mul (-lam))
      ((hd_sub_sin lam T s).const_mul (δ₂ * lam))).const_mul α
    refine (((hd_sub (h1.div_const (2 * rk)) h2).div_const lam)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [y']; ring) |>.congr_deriv ?_
    dsimp only [y, g]; field_simp [hlam_ne, hrk_ne]; ring
  have hbc1 : y 0 + δ₁ * y T = 0 := by
    have hrk_def : 1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂ = rk :=
      (rhoMode_def δ₁ δ₂ T k).symm
    calc y 0 + δ₁ * y T
        = ((δ₁ + δ₂) * T * Real.sin (lam * T) / (2 * rk) -
            T * Real.sin (lam * T) * (δ₁ + δ₂) / (2 * rk ^ 2) *
              (1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂)) / lam := by
          dsimp only [y, α]
          simp only [mul_zero, sub_zero, sub_self, Real.cos_zero, Real.sin_zero]
          ring
      _ = 0 := by rw [hrk_def]; field_simp [hlam_ne, hrk_ne]; ring
  have hbc2 : y' 0 + δ₂ * y' T = 0 := by
    dsimp only [y']; simp only [mul_zero, sub_zero, sub_self, Real.cos_zero, Real.sin_zero]
    field_simp [hlam_ne, hrk_ne]; ring
  have hsol := harmonicModalSol_zero_eq_of_bvp hT hc1 k
    (by dsimp only [g]; fun_prop : ContinuousOn g (Set.Icc 0 T)) hy' hy'' hbc1 hbc2 ht
  rw [coupledHomOne_def]; change lam * ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ = _
  rw [hsol]
  change lam * y t =
    (t * Real.sin (lam * t) + δ₂ * (T - t) * Real.sin (lam * (T - t))) / (2 * rk) -
      (T * Real.sin (lam * T) * (δ₁ + δ₂) / (2 * rk ^ 2)) *
        (Real.cos (lam * t) + δ₂ * Real.cos (lam * (T - t)))
  dsimp only [y, α]; field_simp [hlam_ne, hrk_ne]

/-- Exact closed-form evaluation of `λ_{k+1} * coupledHomTwo T δ₁ δ₂ k t` on `[0, T]`. -/
theorem coupledHomTwo_eq {T δ₁ δ₂ : ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (k : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc 0 T) :
    Fourier.samarskiiIonkinFreq (k + 1) * coupledHomTwo T δ₁ δ₂ k t =
      (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) -
          δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) /
        (2 * Fourier.samarskiiIonkinFreq (k + 1) * rhoMode δ₁ δ₂ T k) +
      (-t * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * t) +
          δ₁ * (T - t) * Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) /
        (2 * rhoMode δ₁ δ₂ T k) -
      (T * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * T) * (δ₁ + δ₂) /
          (2 * rhoMode δ₁ δ₂ T k ^ 2)) *
        (Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * t) -
          δ₁ * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * (T - t))) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let rk := rhoMode δ₁ δ₂ T k
  have hlam_ne : lam ≠ 0 := Fourier.samarskiiIonkinFreq_succ_pos k |>.ne'
  have hrk_ne : rk ≠ 0 := rhoMode_ne_zero hc1 T k
  let α : ℝ := T * Real.sin (lam * T) * (δ₁ + δ₂) / (2 * rk ^ 2)
  let c : ℝ := 1 / (2 * lam * rk) - α
  let g : ℝ → ℝ := fun s ↦ (1 / rk) * (Real.sin (lam * s) - δ₁ * Real.sin (lam * (T - s)))
  let y : ℝ → ℝ := fun s ↦ (c * (Real.sin (lam * s) - δ₁ * Real.sin (lam * (T - s))) +
    (-(s * Real.cos (lam * s)) + δ₁ * ((T - s) * Real.cos (lam * (T - s)))) / (2 * rk)) / lam
  let y' : ℝ → ℝ := fun s ↦ (-α * lam * (Real.cos (lam * s) + δ₁ * Real.cos (lam * (T - s))) +
    (lam * s * Real.sin (lam * s) + δ₁ * lam * (T - s) * Real.sin (lam * (T - s))) /
      (2 * rk)) / lam
  have hy' : ∀ s : ℝ, HasDerivAt y (y' s) s := fun s ↦ by
    have h1 := (hd_sub (hd_sin lam s) ((hd_sub_sin lam T s).const_mul δ₁)).const_mul c
    have h2 := hd_add (hd_id_cos lam s).neg ((hd_sub_cos_mul lam T s).const_mul δ₁)
    refine ((hd_add h1 (h2.div_const (2 * rk))).div_const lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [y, Pi.neg_apply]) |>.congr_deriv ?_
    dsimp only [y', c]; field_simp [hlam_ne, hrk_ne]; ring
  have hy'' : ∀ s : ℝ, HasDerivAt y' (g s - lam ^ 2 * y s) s := fun s ↦ by
    have h1 := (hd_add (hd_cos lam s) ((hd_sub_cos lam T s).const_mul δ₁)).const_mul (-α * lam)
    have h2 := hd_add ((hd_id_sin lam s).const_mul lam)
      ((hd_sub_sin_mul lam T s).const_mul (δ₁ * lam))
    refine ((hd_add h1 (h2.div_const (2 * rk))).div_const lam).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ by dsimp only [y']; ring) |>.congr_deriv ?_
    dsimp only [y, g, c]; field_simp [hlam_ne, hrk_ne]; ring
  have hbc1 : y 0 + δ₁ * y T = 0 := by
    dsimp only [y]; simp only [mul_zero, sub_zero, sub_self, Real.cos_zero, Real.sin_zero]
    field_simp [hlam_ne, hrk_ne]; ring
  have hbc2 : y' 0 + δ₂ * y' T = 0 := by
    have hrk_def : 1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂ = rk :=
      (rhoMode_def δ₁ δ₂ T k).symm
    calc y' 0 + δ₂ * y' T
        = (δ₁ + δ₂) * T * Real.sin (lam * T) / (2 * rk) -
            T * Real.sin (lam * T) * (δ₁ + δ₂) / (2 * rk ^ 2) *
              (1 + (δ₁ + δ₂) * Real.cos (lam * T) + δ₁ * δ₂) := by
          dsimp only [y', α]
          simp only [mul_zero, sub_zero, sub_self, Real.cos_zero, Real.sin_zero]
          field_simp [hlam_ne, hrk_ne]; ring
      _ = 0 := by rw [hrk_def]; field_simp [hrk_ne]; ring
  have hsol := harmonicModalSol_zero_eq_of_bvp hT hc1 k
    (by dsimp only [g]; fun_prop : ContinuousOn g (Set.Icc 0 T)) hy' hy'' hbc1 hbc2 ht
  rw [coupledHomTwo_def]; change lam * ∫ τ in (0 : ℝ)..T, greenMode δ₁ δ₂ T k t τ * g τ = _
  rw [hsol]
  change lam * y t =
    (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))) / (2 * lam * rk) +
      (-t * Real.cos (lam * t) + δ₁ * (T - t) * Real.cos (lam * (T - t))) / (2 * rk) -
      (T * Real.sin (lam * T) * (δ₁ + δ₂) / (2 * rk ^ 2)) *
        (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))
  dsimp only [y, c, α]; field_simp [hlam_ne, hrk_ne]; ring

/-! ### 2. Unconditional `rhoOne` and `rhoTwo` Estimates -/

private lemma secular_hom_trig_bound {T δ₁ δ₂ : ℝ} (hc1 : CondC1 δ₁ δ₂) (k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 T) {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    |s * u / (2 * rhoMode δ₁ δ₂ T k) -
        T * Real.sin (Fourier.samarskiiIonkinFreq (k + 1) * T) * (δ₁ + δ₂) * v /
          (2 * rhoMode δ₁ δ₂ T k ^ 2)| ≤
      T / 2 + rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂) := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let rk := rhoMode δ₁ δ₂ T k
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  have hT0 : 0 ≤ T := hs.1.trans hs.2
  have hrk_pos : 0 < rk := rhoMode_pos hc1 T k
  have hrk_ne : rk ≠ 0 := hrk_pos.ne'
  have hinv_sq : 1 / rk ^ 2 ≤ rhoBound δ₁ δ₂ ^ 2 := by
    rw [show 1 / rk ^ 2 = (1 / rk) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) (inv_rhoMode_le_rhoBound hc1 T k) 2
  have hu_le : |u| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg v]) zero_le_one)
  by_cases hge : 1 ≤ rk
  · have h1 : |s * u / (2 * rk)| ≤ T / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * rk), div_le_iff₀ (by positivity),
        abs_mul, abs_of_nonneg hs.1]
      nlinarith [hs.2, abs_nonneg u]
    have hv_le : |v| ≤ 1 := abs_le.mpr (abs_le_of_sq_le_sq' (by linarith [sq_nonneg u]) zero_le_one)
    have hsinv : |Real.sin (lam * T) * v| ≤ 1 := by
      rw [abs_mul]; nlinarith [Real.abs_sin_le_one (lam * T), abs_nonneg (Real.sin (lam * T))]
    have h2 : |T * Real.sin (lam * T) * (δ₁ + δ₂) * v / (2 * rk ^ 2)| ≤
        rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂) := by
      rw [show T * Real.sin (lam * T) * (δ₁ + δ₂) * v / (2 * rk ^ 2) =
        (1 / rk ^ 2) * (T * (δ₁ + δ₂) * (Real.sin (lam * T) * v) / 2) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / rk ^ 2), abs_div,
        (abs_of_pos zero_lt_two : |(2 : ℝ)| = 2), abs_mul,
        abs_of_nonneg (mul_nonneg hT0 (add_nonneg hδ₁ hδ₂))]
      have hnum : T * (δ₁ + δ₂) * |Real.sin (lam * T) * v| / 2 ≤ (T / 2) * (δ₁ + δ₂) := by
        nlinarith [mul_nonneg hT0 (add_nonneg hδ₁ hδ₂)]
      exact (mul_le_mul hinv_sq hnum (by positivity) (by positivity)).trans_eq (by ring)
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  · have hlt : rk < 1 := not_le.mp hge
    let a : ℝ := s * (1 - rk) * rk
    let b : ℝ := T * Real.sin (lam * T) * (δ₁ + δ₂)
    have ha_nn : 0 ≤ a := mul_nonneg (mul_nonneg hs.1 (by linarith)) hrk_pos.le
    have ha_le : a ≤ T * (δ₁ + δ₂) * (-Real.cos (lam * T)) := by
      have h1sub : 1 - rk ≤ (δ₁ + δ₂) * (-Real.cos (lam * T)) := by
        dsimp only [rk]; rw [rhoMode_def]; nlinarith [mul_nonneg hδ₁ hδ₂]
      calc s * (1 - rk) * rk ≤ T * (1 - rk) * 1 := by gcongr; exact hs.2
        _ ≤ T * ((δ₁ + δ₂) * (-Real.cos (lam * T))) := by rw [mul_one]; gcongr
        _ = T * (δ₁ + δ₂) * (-Real.cos (lam * T)) := by ring
    have hab_sq : (a * u - b * v) ^ 2 ≤ (T * (δ₁ + δ₂)) ^ 2 := by
      have hcs : (a * u - b * v) ^ 2 ≤ (a ^ 2 + b ^ 2) * (u ^ 2 + v ^ 2) := by
        nlinarith [sq_nonneg (a * v + b * u)]
      rw [huv, mul_one] at hcs
      have ha2 : a ^ 2 ≤ (T * (δ₁ + δ₂)) ^ 2 * Real.cos (lam * T) ^ 2 :=
        (pow_le_pow_left₀ ha_nn ha_le 2).trans_eq (by ring)
      have hb2 : b ^ 2 = (T * (δ₁ + δ₂)) ^ 2 * Real.sin (lam * T) ^ 2 := by dsimp only [b]; ring
      nlinarith [Real.cos_sq_add_sin_sq (lam * T)]
    have hab_abs : |a * u - b * v| ≤ T * (δ₁ + δ₂) :=
      abs_le.mpr (abs_le_of_sq_le_sq' hab_sq (mul_nonneg hT0 (add_nonneg hδ₁ hδ₂)))
    have h1 : |s * u / 2| ≤ T / 2 := by
      rw [abs_div, (abs_of_pos zero_lt_two : |(2 : ℝ)| = 2), abs_mul, abs_of_nonneg hs.1]
      nlinarith [hs.1, hs.2, hu_le, abs_nonneg u]
    have h2 : |(a * u - b * v) / (2 * rk ^ 2)| ≤ rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * rk ^ 2),
        show |a * u - b * v| / (2 * rk ^ 2) = (1 / rk ^ 2) * (|a * u - b * v| / 2) by ring]
      exact (mul_le_mul hinv_sq (div_le_div_of_nonneg_right hab_abs zero_le_two) (by positivity)
        (by positivity)).trans_eq (by ring)
    change |s * u / (2 * rk) - b * v / (2 * rk ^ 2)| ≤ _
    rw [show s * u / (2 * rk) - b * v / (2 * rk ^ 2) =
      s * u / 2 + (a * u - b * v) / (2 * rk ^ 2) by dsimp only [a]; field_simp [hrk_ne]; ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)

/-- Unconditional `rhoOne` bound for `|λ_{k+1} * coupledHomOne T δ₁ δ₂ k t|` on `[0, T]`. -/
theorem abs_freq_mul_coupledHomOne_le {T δ₁ δ₂ : ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |Fourier.samarskiiIonkinFreq (k + 1) * coupledHomOne T δ₁ δ₂ k t| ≤ rhoOne δ₁ δ₂ T := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let rk := rhoMode δ₁ δ₂ T k
  obtain ⟨hδ₁, hδ₂, _⟩ := condC1_iff.mp hc1
  let A := t * Real.sin (lam * t) / (2 * rk) -
    T * Real.sin (lam * T) * (δ₁ + δ₂) * Real.cos (lam * t) / (2 * rk ^ 2)
  let B := (T - t) * Real.sin (lam * (T - t)) / (2 * rk) -
    T * Real.sin (lam * T) * (δ₁ + δ₂) * Real.cos (lam * (T - t)) / (2 * rk ^ 2)
  have h1 : |A| ≤ T / 2 + rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂) :=
    secular_hom_trig_bound hc1 k ht (by rw [add_comm]; exact Real.cos_sq_add_sin_sq (lam * t))
  have h2 : |B| ≤ T / 2 + rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂) :=
    secular_hom_trig_bound hc1 k ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
      (by rw [add_comm]; exact Real.cos_sq_add_sin_sq (lam * (T - t)))
  have hsplit : lam * coupledHomOne T δ₁ δ₂ k t = A + δ₂ * B := by
    rw [coupledHomOne_eq hT hc1 k ht]; dsimp only [A, B, lam, rk]; ring
  have hbd : |lam * coupledHomOne T δ₁ δ₂ k t| ≤
      (1 + δ₂) * (T / 2 + rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂)) := by
    rw [hsplit]
    have ha := (abs_add_le A (δ₂ * B)).trans_eq (by rw [abs_mul, abs_of_nonneg hδ₂])
    nlinarith
  refine hbd.trans ?_; rw [rhoOne_def]
  have hpoly : (1 + δ₂) * (T / 2) * (δ₁ + δ₂) ≤
      δ₁ * (δ₂ / 2 + T / 2) + δ₂ * (1 / 2 + T / 2 + δ₂ * (1 / 4 + T / 2)) +
        δ₁ * δ₂ * (1 / 2 + T / 2 + δ₂ * (1 / 2 + T / 2)) := by
    nlinarith [mul_nonneg hδ₁ hδ₂, mul_nonneg hδ₂ hδ₂,
      mul_nonneg (mul_nonneg hδ₁ hδ₂) (mul_nonneg hδ₂ hT.le)]
  nlinarith [sq_nonneg (rhoBound δ₁ δ₂)]

private lemma condC1_rhoTwo_poly_le {T δ₁ δ₂ : ℝ} (hT : 0 ≤ T) (hc1 : CondC1 δ₁ δ₂) :
    (T / 2) * (δ₁ + δ₂) * (1 + δ₁) ≤
      δ₁ * (1 / 2 + T / 2) + δ₁ * (1 / 4 + T / 2) + δ₂ * (δ₁ / 2 + T / 2) +
        δ₁ * δ₂ * (1 / 2 + T / 2 + δ₁ * (1 / 2 + T / 2)) := by
  obtain ⟨hδ₁, hδ₂, hlt⟩ := condC1_iff.mp hc1
  have hsq : δ₁ ^ 2 * (T / 2) ≤ δ₁ * (T / 2) + δ₁ ^ 2 * δ₂ * (T / 2) := by
    by_cases hle : δ₁ ≤ 1
    · nlinarith [mul_nonneg (mul_nonneg hδ₁ (sub_nonneg.mpr hle)) hT,
        mul_nonneg (sq_nonneg δ₁) (mul_nonneg hδ₂ hT)]
    · have h1 : 1 < δ₁ := not_le.mp hle
      have h2 : 1 < δ₂ := by nlinarith
      nlinarith [mul_nonneg hδ₁ hT]
  nlinarith [mul_nonneg hδ₁ hδ₂, mul_nonneg (sq_nonneg δ₁) hδ₂]

/-- Unconditional `rhoTwo` bound for `|λ_{k+1} * coupledHomTwo T δ₁ δ₂ k t|` on `[0, T]`. -/
theorem abs_freq_mul_coupledHomTwo_le {T δ₁ δ₂ : ℝ} (hT : 0 < T) (hc1 : CondC1 δ₁ δ₂) (k : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    |Fourier.samarskiiIonkinFreq (k + 1) * coupledHomTwo T δ₁ δ₂ k t| ≤ rhoTwo δ₁ δ₂ T := by
  let lam := Fourier.samarskiiIonkinFreq (k + 1)
  let rk := rhoMode δ₁ δ₂ T k
  obtain ⟨hδ₁, hδ₂, hlt⟩ := condC1_iff.mp hc1
  have hlam_pos : 0 < lam := Fourier.samarskiiIonkinFreq_succ_pos k
  have hrk_pos : 0 < rk := rhoMode_pos hc1 T k
  have hr2 : 0 ≤ rhoBound δ₁ δ₂ ^ 2 := sq_nonneg _
  have hpoly := condC1_rhoTwo_poly_le hT.le hc1
  have hsin_diff : |Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))| ≤ 1 + δ₁ := by
    refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_of_nonneg hδ₁]
    nlinarith [Real.abs_sin_le_one (lam * t), Real.abs_sin_le_one (lam * (T - t))]
  by_cases hge : 1 / 6 ≤ rk
  · have hlam6 : 6 < lam := by
      dsimp only [lam]; rw [Fourier.samarskiiIonkinFreq_succ]
      nlinarith [Nat.cast_nonneg (α := ℝ) k, Real.pi_gt_three]
    have hdenom : 2 < 2 * lam * rk := by nlinarith
    let T1 := (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))) / (2 * lam * rk)
    let T2 := t * (-Real.cos (lam * t)) / (2 * rk) -
      T * Real.sin (lam * T) * (δ₁ + δ₂) * Real.sin (lam * t) / (2 * rk ^ 2)
    let T3 := (T - t) * Real.cos (lam * (T - t)) / (2 * rk) -
      T * Real.sin (lam * T) * (δ₁ + δ₂) * (-Real.sin (lam * (T - t))) / (2 * rk ^ 2)
    have hterm1 : |T1| ≤ (1 + δ₁) / 2 := by
      dsimp only [T1]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * lam * rk),
        div_le_iff₀ (by positivity)]; nlinarith
    have h1 : |T2| ≤ T / 2 + rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂) :=
      secular_hom_trig_bound hc1 k ht (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq (lam * t))
    have h2 : |T3| ≤ T / 2 + rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂) :=
      secular_hom_trig_bound hc1 k ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
        (by rw [neg_sq]; exact Real.cos_sq_add_sin_sq (lam * (T - t)))
    have hsplit : lam * coupledHomTwo T δ₁ δ₂ k t = T1 + T2 + δ₁ * T3 := by
      rw [coupledHomTwo_eq hT hc1 k ht]; dsimp only [T1, T2, T3, lam, rk]; ring
    have hbd : |lam * coupledHomTwo T δ₁ δ₂ k t| ≤ (1 + δ₁) / 2 +
        (1 + δ₁) * (T / 2 + rhoBound δ₁ δ₂ ^ 2 * (T / 2) * (δ₁ + δ₂)) := by
      rw [hsplit]
      have ha := (abs_add_le (T1 + T2) (δ₁ * T3)).trans
        (add_le_add (abs_add_le T1 T2) (by rw [abs_mul, abs_of_nonneg hδ₁]))
      nlinarith
    refine hbd.trans ?_; rw [rhoTwo_def]; nlinarith
  · have hlt_rk : rk < 1 / 6 := not_le.mp hge
    have hsum_gt : 5 / 6 < δ₁ + δ₂ := by
      have hrk_lb : 1 - (δ₁ + δ₂) ≤ rk := by
        dsimp only [rk]; rw [rhoMode_def]
        nlinarith [Real.neg_one_le_cos (lam * T), add_nonneg hδ₁ hδ₂, mul_nonneg hδ₁ hδ₂]
      linarith
    have hcos_lt : Real.cos (lam * T) < -(4 / 5) := by
      have hid : rk = (1 - δ₁) * (1 - δ₂) + (δ₁ + δ₂) * (1 + Real.cos (lam * T)) := by
        dsimp only [rk]; rw [rhoMode_def]; ring
      nlinarith [Real.neg_one_le_cos (lam * T)]
    have hsin_lt : |Real.sin (lam * T)| < 3 / 5 :=
      abs_lt.mpr (abs_lt_of_sq_lt_sq' (by nlinarith [Real.cos_sq_add_sin_sq (lam * T)])
        (by norm_num))
    have hlamT_gt : Real.pi / 2 < lam * T := by
      by_contra hle
      linarith [Real.cos_nonneg_of_neg_pi_div_two_le_of_le
        (by linarith [Real.pi_pos, mul_pos hlam_pos hT]) (not_lt.mp hle)]
    have hinv_lam : 1 / (2 * lam) < T / 3 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith [Real.pi_gt_three]
    have hinv_rk : 1 / rk < (1 / 5) * (δ₁ + δ₂) / rk ^ 2 := by
      rw [div_lt_div_iff₀ hrk_pos (sq_pos_of_pos hrk_pos)]; nlinarith
    have hinv_le : 1 / rk ^ 2 ≤ rhoBound δ₁ δ₂ ^ 2 := by
      rw [show 1 / rk ^ 2 = (1 / rk) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) (inv_rhoMode_le_rhoBound hc1 T k) 2
    have hterm1 : |(Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))) / (2 * lam * rk)| ≤
        (1 / 15) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * lam * rk),
        show |Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))| / (2 * lam * rk) =
          |Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t))| * ((1 / (2 * lam)) * (1 / rk))
          by ring]
      calc _ ≤ (1 + δ₁) * ((T / 3) * ((1 / 5) * (δ₁ + δ₂) / rk ^ 2)) := by gcongr
        _ = (1 / 15) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) := by ring
    have hterm2 : |(-t * Real.cos (lam * t) + δ₁ * (T - t) * Real.cos (lam * (T - t))) /
          (2 * rk)| ≤ (1 / 10) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) := by
      have h1 : |-t * Real.cos (lam * t)| ≤ T := by
        rw [abs_mul, abs_neg, abs_of_nonneg ht.1]
        exact (mul_le_of_le_one_right ht.1 (Real.abs_cos_le_one _)).trans ht.2
      have h2 : |δ₁ * (T - t) * Real.cos (lam * (T - t))| ≤ δ₁ * T := by
        rw [mul_assoc, abs_mul, abs_of_nonneg hδ₁, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (sub_nonneg.mpr ht.2)
          (Real.abs_cos_le_one _)).trans (sub_le_self T ht.1)) hδ₁
      have hnum : |-t * Real.cos (lam * t) + δ₁ * (T - t) * Real.cos (lam * (T - t))| ≤
          T * (1 + δ₁) := (abs_add_le _ _).trans (by linarith)
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * rk),
        show |-t * Real.cos (lam * t) + δ₁ * (T - t) * Real.cos (lam * (T - t))| / (2 * rk) =
          (|-t * Real.cos (lam * t) + δ₁ * (T - t) * Real.cos (lam * (T - t))| / 2) * (1 / rk)
          by ring]
      calc _ ≤ (T * (1 + δ₁) / 2) * ((1 / 5) * (δ₁ + δ₂) / rk ^ 2) := by gcongr
        _ = (1 / 10) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) := by ring
    have hterm3 : |(T * Real.sin (lam * T) * (δ₁ + δ₂) / (2 * rk ^ 2)) *
          (Real.sin (lam * t) - δ₁ * Real.sin (lam * (T - t)))| ≤
        (3 / 10) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) := by
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_of_nonneg hT.le,
        abs_of_nonneg (add_nonneg hδ₁ hδ₂), abs_of_pos (by positivity : 0 < 2 * rk ^ 2)]
      have hfac : T * |Real.sin (lam * T)| * (δ₁ + δ₂) / (2 * rk ^ 2) ≤
          T * (3 / 5) * (δ₁ + δ₂) / (2 * rk ^ 2) := by gcongr
      exact (mul_le_mul hfac hsin_diff (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have htot : |lam * coupledHomTwo T δ₁ δ₂ k t| ≤
        (1 / 2) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) := by
      rw [coupledHomTwo_eq hT hc1 k ht]; dsimp only [lam, rk]
      refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans
        (add_le_add hterm1 hterm2)) hterm3)).trans ?_
      have hnn : 0 ≤ (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) := by positivity
      linarith
    have hrho : (1 / 2) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) ≤
        rhoBound δ₁ δ₂ ^ 2 * ((T / 2) * (δ₁ + δ₂) * (1 + δ₁)) := by
      rw [show (1 / 2) * (1 / rk ^ 2) * T * (δ₁ + δ₂) * (1 + δ₁) =
        (1 / rk ^ 2) * ((T / 2) * (δ₁ + δ₂) * (1 + δ₁)) by ring]
      gcongr
    refine htot.trans (hrho.trans ?_); rw [rhoTwo_def]
    have hadd : 0 ≤ 1 / 2 + T / 2 + δ₁ * (1 / 2 + T / 2) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpoly hr2]

/-! ### 3. `CondC4` Space-Time Bessel Estimates and Spatial Series Representation of `f` -/

/-- Zero-mode Cauchy–Schwarz bound $|c_0(v)| \le 2 \|v\|_{L^2(0, 1)}$. -/
theorem abs_samarskiiIonkinCoeff_zero_le {β : ℝ} {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Set.Icc 0 1))) :
    |Fourier.samarskiiIonkinCoeff β v 0| ≤ 2 * l2NormUnit v := by
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hmem := hv.integral_norm_le_mul_eLpNorm (by norm_num : (1 : ENNReal) ≤ 2)
  have hmeas : ((volume.restrict (Set.Icc (0 : ℝ) 1)) Set.univ ^
      (1 - 1 / (2 : ENNReal).toReal)).toReal = 1 := by
    rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one,
      ENNReal.one_rpow, ENNReal.toReal_one]
  rw [hmeas, one_mul, ← l2NormUnit_def] at hmem
  have hint_eq : ∫ x in (0 : ℝ)..1, v x * 2 = 2 * ∫ x in Set.Icc (0 : ℝ) 1, v x := by
    rw [intervalIntegral.integral_mul_const, mul_comm,
      intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [Fourier.samarskiiIonkinCoeff_zero, hint_eq, abs_mul, abs_of_pos zero_lt_two]
  exact mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hmem) zero_le_two

private lemma rect_memLp_slice_ae {T : ℝ} (hT : 0 ≤ T) {W : ℝ × ℝ → ℝ}
    (hW : MemLp W 2 (volume.restrict (rectDomain T))) :
    (∀ᵐ τ ∂volume.restrict (Set.Icc 0 T),
      τ ∈ Set.Icc 0 T ∧ MemLp (fun x ↦ W (x, τ)) 2 (volume.restrict (Set.Icc 0 1))) ∧
    IntervalIntegrable (fun τ ↦ ∫ x in (0 : ℝ)..1, (W (x, τ)) ^ 2) volume 0 T ∧
    l2NormRect T W ^ 2 = ∫ τ in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (W (x, τ)) ^ 2 := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let ν : Measure ℝ := volume.restrict (Set.Icc 0 T)
  have hprod : volume.restrict (rectDomain T) = μ.prod ν := by
    rw [rectDomain_def, Measure.volume_eq_prod, Measure.prod_restrict]
  have hW' : MemLp W 2 (μ.prod ν) := hprod ▸ hW
  have hW_meas : AEStronglyMeasurable W (μ.prod ν) := hW'.aestronglyMeasurable
  have hW2 : Integrable (fun p : ℝ × ℝ ↦ (W p) ^ 2) (μ.prod ν) :=
    (memLp_two_iff_integrable_sq hW_meas).mp hW'
  have hslice : ∀ᵐ τ ∂ν, τ ∈ Set.Icc 0 T ∧ MemLp (fun x ↦ W (x, τ)) 2 μ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hW_meas.prodMk_right,
      hW2.prod_left_ae] with τ hτ hm hi
    exact ⟨hτ, (memLp_two_iff_integrable_sq hm).mpr hi⟩
  have hslice_eq : (fun τ ↦ ∫ x, (W (x, τ)) ^ 2 ∂μ) =
      fun τ ↦ ∫ x in (0 : ℝ)..1, (W (x, τ)) ^ 2 := by
    ext τ
    rw [intervalIntegral.integral_of_le zero_le_one, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have hint_prod : IntervalIntegrable (fun τ ↦ ∫ x in (0 : ℝ)..1, (W (x, τ)) ^ 2) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT, ← hslice_eq]
    exact hW2.integral_prod_right
  have hl2_sq : l2NormRect T W ^ 2 = ∫ τ in (0 : ℝ)..T, ∫ x in (0 : ℝ)..1, (W (x, τ)) ^ 2 := by
    rw [l2NormRect_def, MemLp.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top hW]
    have hnn : 0 ≤ (∫ a in rectDomain T, ‖W a‖ ^ (2 : ℝ)) ^ (2⁻¹ : ℝ) :=
      Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _
    have hint_nn : 0 ≤ ∫ p in rectDomain T, (W p) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    simp only [ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hnn]
    rw [← one_div, ← Real.sqrt_eq_rpow]
    have hnorm_sq : ∫ p in rectDomain T, ‖W p‖ ^ (2 : ℝ) = ∫ p in rectDomain T, (W p) ^ 2 := by
      congr 1 with p; rw [Real.norm_eq_abs, Real.rpow_two, sq_abs]
    rw [hnorm_sq, Real.sq_sqrt hint_nn, hprod, integral_prod_symm _ hW2, hslice_eq,
      intervalIntegral.integral_of_le hT, Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ⟨hslice, hint_prod, hl2_sq⟩

private lemma continuousOn_samarskiiIonkinCoeff {T β : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (rectDomain T)) (n : ℕ) :
    ContinuousOn (fun τ ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n) (Set.Icc 0 T) := by
  have heq : (fun τ ↦ Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) n) =
      fun τ ↦ ∫ x in (0 : ℝ)..1, f x τ * Fourier.samarskiiIonkinDual β n x :=
    funext fun τ ↦ Fourier.samarskiiIonkinCoeff_def β (fun x ↦ f x τ) n
  rw [heq]
  exact continuousOn_integral_mul_right hf
    (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous.continuousOn

/-- Zero-mode space-time $L^2$ estimate for $f$ satisfying `CondC4 T β f`. -/
theorem sqrt_integral_coeff_zero_sq_le_of_condC4 {T β : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T)
    (hf : CondC4 T β f) :
    Real.sqrt (∫ τ in (0 : ℝ)..T, (Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0) ^ 2) ≤
      2 * l2NormRect T (Function.uncurry f) := by
  obtain ⟨hf_cont, _⟩ := condC4_iff.mp hf
  have hW : MemLp (Function.uncurry f) 2 (volume.restrict (rectDomain T)) :=
    hf_cont.memLp_restrict_of_subset_isCompact (isCompact_rectDomain T)
      (measurableSet_rectDomain T) Subset.rfl 2
  obtain ⟨hslice, hint_prod, hl2_sq⟩ := rect_memLp_slice_ae hT.le hW
  have hc0_int : IntervalIntegrable
      (fun τ ↦ (Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0) ^ 2) volume 0 T :=
    (((continuousOn_samarskiiIonkinCoeff hf_cont 0).pow 2).mono
      (by rw [uIcc_of_le hT.le])).intervalIntegrable
  have hae : (fun τ ↦ (Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0) ^ 2) ≤ᵐ[
      volume.restrict (Set.Icc 0 T)]
      fun τ ↦ 4 * ∫ x in (0 : ℝ)..1, (Function.uncurry f (x, τ)) ^ 2 := by
    filter_upwards [hslice] with τ ⟨_, hτ_mem⟩
    have hτ_mem' : MemLp (fun x ↦ f x τ) 2 (volume.restrict (Set.Icc 0 1)) := hτ_mem
    have hsq : (Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0) ^ 2 ≤
        (2 * l2NormUnit (fun x ↦ f x τ)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _)
        (abs_samarskiiIonkinCoeff_zero_le (β := β) hτ_mem') 2
    rw [l2NormUnit_eq_sqrt_integral_sq hτ_mem'] at hsq
    have hint_nn : 0 ≤ ∫ x in (0 : ℝ)..1, (f x τ) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _
    change (Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) 0) ^ 2 ≤
      4 * ∫ x in (0 : ℝ)..1, (f x τ) ^ 2
    nlinarith [Real.sq_sqrt hint_nn]
  have hmono := intervalIntegral.integral_mono_ae_restrict hT.le hc0_int (hint_prod.const_mul 4) hae
  rw [intervalIntegral.integral_const_mul, ← hl2_sq] at hmono
  exact Real.sqrt_le_iff.mpr ⟨mul_nonneg zero_le_two (l2NormRect_nonneg T _), by linarith⟩

private lemma summable_and_sqrt_tsum_integral_sq_le_of_memLp_rect {T : ℝ} (hT : 0 < T)
    {W : ℝ × ℝ → ℝ} (hW : MemLp W 2 (volume.restrict (rectDomain T)))
    {g : ℕ → ℝ → ℝ} (hg_cont : ∀ k, ContinuousOn (g k) (Set.Icc 0 T))
    (hg_ae : ∀ᵐ τ ∂volume.restrict (Set.Icc 0 T),
      Summable (fun k ↦ (g k τ) ^ 2) ∧
        ∑' k : ℕ, (g k τ) ^ 2 ≤ 8 * ∫ x in (0 : ℝ)..1, (W (x, τ)) ^ 2) :
    Summable (fun k : ℕ ↦ ∫ τ in (0 : ℝ)..T, (g k τ) ^ 2) ∧
      Real.sqrt (∑' k : ℕ, ∫ τ in (0 : ℝ)..T, (g k τ) ^ 2) ≤ 2 * Real.sqrt 2 * l2NormRect T W := by
  obtain ⟨_, hint_prod, hl2_sq⟩ := rect_memLp_slice_ae hT.le hW
  have hg_int : ∀ k, IntervalIntegrable (fun τ ↦ (g k τ) ^ 2) volume 0 T := fun k ↦
    (((hg_cont k).pow 2).mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
  have hsum_ii : ∀ N : ℕ,
      IntervalIntegrable (fun τ ↦ ∑ k ∈ Finset.range N, (g k τ) ^ 2) volume 0 T := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih => simpa only [Finset.sum_range_succ] using ih.add (hg_int N)
  have hsum_int : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ τ in (0 : ℝ)..T, (g k τ) ^ 2 =
      ∫ τ in (0 : ℝ)..T, ∑ k ∈ Finset.range N, (g k τ) ^ 2 := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      simpa only [Finset.sum_range_succ, ih] using
        (intervalIntegral.integral_add (hsum_ii N) (hg_int N)).symm
  have hrange : ∀ N : ℕ, ∑ k ∈ Finset.range N, ∫ τ in (0 : ℝ)..T, (g k τ) ^ 2 ≤
      8 * l2NormRect T W ^ 2 := fun N ↦ by
    rw [hsum_int N]
    have hae : (fun τ ↦ ∑ k ∈ Finset.range N, (g k τ) ^ 2) ≤ᵐ[volume.restrict (Set.Icc 0 T)]
        fun τ ↦ 8 * ∫ x in (0 : ℝ)..1, (W (x, τ)) ^ 2 := by
      filter_upwards [hg_ae] with τ ⟨hsum, hle⟩
      exact (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _) hsum).trans hle
    have hmono := intervalIntegral.integral_mono_ae_restrict hT.le (hsum_ii N)
      (hint_prod.const_mul 8) hae
    rw [intervalIntegral.integral_const_mul, ← hl2_sq] at hmono; exact hmono
  have hG_nn : ∀ k : ℕ, 0 ≤ ∫ τ in (0 : ℝ)..T, (g k τ) ^ 2 := fun k ↦
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  refine ⟨summable_of_sum_range_le hG_nn hrange, Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (by positivity) (l2NormRect_nonneg T W), ?_⟩⟩
  have htsum := Real.tsum_le_of_sum_range_le hG_nn hrange
  have hsq : (2 * Real.sqrt 2 * l2NormRect T W) ^ 2 = 8 * l2NormRect T W ^ 2 := by
    calc (2 * Real.sqrt 2 * l2NormRect T W) ^ 2
        = 4 * (Real.sqrt 2) ^ 2 * l2NormRect T W ^ 2 := by ring
      _ = 8 * l2NormRect T W ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; ring
  linarith

/-- Odd-mode space-time $L^2$ Bessel estimate under `CondC4 T β f`. -/
theorem condC4_odd_modal_l2_bound {T β : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T) (hf : CondC4 T β f) :
    Summable (fun k : ℕ ↦ ∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2) ∧
    Real.sqrt (∑' k : ℕ, ∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormRect T
        (fun p ↦ iteratedDerivWithin 2 (fun x ↦ f x p.2) (Set.Icc 0 1) p.1) := by
  obtain ⟨hf_cont, hf_xC1, _, hfx_ac, hfxx_L2, hf_bc⟩ := condC4_iff.mp hf
  let g : ℕ → ℝ → ℝ := fun k τ ↦ Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
    Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 1)
  obtain ⟨hslice, _⟩ := rect_memLp_slice_ae hT.le hfxx_L2
  refine summable_and_sqrt_tsum_integral_sq_le_of_memLp_rect hT hfxx_L2 (g := g)
    (fun k ↦ continuousOn_const.mul (continuousOn_samarskiiIonkinCoeff hf_cont (2 * k + 1))) ?_
  filter_upwards [hslice, hfx_ac] with τ ⟨hτ, hτ_L2⟩ hac_τ
  have hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * 1 - 1) (fun x ↦ f x τ) (Set.Icc 0 1)) 0 1 := by
    change AbsolutelyContinuousOnInterval (iteratedDerivWithin 1 (fun x ↦ f x τ) (Set.Icc 0 1)) 0 1
    rw [iteratedDerivWithin_one]; exact hac_τ
  have hodd : ∀ s < 1, iteratedDerivWithin (2 * s + 1) (fun x ↦ f x τ) (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) (fun x ↦ f x τ) (Set.Icc 0 1) 1 := by
    intro s hs; rw [show s = 0 by omega]
    simpa only [mul_zero, zero_add, iteratedDerivWithin_one] using (hf_bc τ hτ).2
  have hsum := Fourier.summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_of_sobolev
    β (i := 1) le_rfl (hf_xC1 τ hτ) hac hτ_L2 hodd
  have hle := Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_odd_sq_le_of_sobolev
    β (i := 1) le_rfl (hf_xC1 τ hτ) hac hτ_L2 hodd
  simp only [show (2 * 1 : ℕ) = 2 from rfl] at hsum hle; exact ⟨hsum, hle⟩

/-- Even-mode space-time $L^2$ Bessel estimate under `CondC4 T β f` ($\beta \ne -1$). -/
theorem condC4_even_modal_l2_bound {T β : ℝ} {f : ℝ → ℝ → ℝ} (hT : 0 < T) (hβ : β ≠ -1)
    (hf : CondC4 T β f) :
    Summable (fun k : ℕ ↦ ∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2) ∧
    Real.sqrt (∑' k : ℕ, ∫ τ in (0 : ℝ)..T,
      (Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
        Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)) ^ 2) ≤
      2 * Real.sqrt 2 * l2NormRect T (fun p' ↦
        iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1) -
        2 * Fourier.samarskiiIonkinP β * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) := by
  obtain ⟨hf_cont, hf_xC1, hfx_cont, hfx_ac, hfxx_L2, hf_bc⟩ := condC4_iff.mp hf
  let g : ℕ → ℝ → ℝ := fun k τ ↦ Fourier.samarskiiIonkinFreq (k + 1) ^ 2 *
    Fourier.samarskiiIonkinCoeff β (fun x ↦ f x τ) (2 * k + 2)
  have hW'_mem : MemLp (fun p' : ℝ × ℝ ↦
      iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
          (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1) -
        2 * Fourier.samarskiiIonkinP β * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) 2
      (volume.restrict (rectDomain T)) := by
    let w : ℝ × ℝ → ℝ := fun p' ↦
      1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * p'.1
    have hw_cont : Continuous w := by dsimp only [w]; fun_prop
    obtain ⟨C, hC_bd⟩ := (isCompact_rectDomain T).exists_bound_of_continuousOn hw_cont.continuousOn
    have h1 : MemLp (fun p' ↦ iteratedDerivWithin 2 (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1 *
        w p') 2 (volume.restrict (rectDomain T)) := by
      refine hfxx_L2.of_le_mul (c := C)
        (hfxx_L2.aestronglyMeasurable.mul hw_cont.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem (measurableSet_rectDomain T)] with p' hp'
      rw [norm_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hC_bd p' hp') (norm_nonneg _)
    have h2 : MemLp (fun p' : ℝ × ℝ ↦
        2 * Fourier.samarskiiIonkinP β * derivWithin (fun x ↦ f x p'.2) (Set.Icc 0 1) p'.1) 2
        (volume.restrict (rectDomain T)) :=
      (continuousOn_const.mul hfx_cont).memLp_restrict_of_subset_isCompact (isCompact_rectDomain T)
        (measurableSet_rectDomain T) Subset.rfl 2
    exact h1.sub h2
  obtain ⟨hslice, _⟩ := rect_memLp_slice_ae hT.le hfxx_L2
  refine summable_and_sqrt_tsum_integral_sq_le_of_memLp_rect hT hW'_mem (g := g)
    (fun k ↦ continuousOn_const.mul (continuousOn_samarskiiIonkinCoeff hf_cont (2 * k + 2))) ?_
  filter_upwards [hslice, hfx_ac] with τ ⟨hτ, hτ_L2⟩ hac_τ
  have hac : AbsolutelyContinuousOnInterval
      (iteratedDerivWithin (2 * 1 - 1) (fun x ↦ f x τ) (Set.Icc 0 1)) 0 1 := by
    change AbsolutelyContinuousOnInterval (iteratedDerivWithin 1 (fun x ↦ f x τ) (Set.Icc 0 1)) 0 1
    rw [iteratedDerivWithin_one]; exact hac_τ
  have heven : ∀ s < 1, iteratedDerivWithin (2 * s) (fun x ↦ f x τ) (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) (fun x ↦ f x τ) (Set.Icc 0 1) 1 := by
    intro s hs; rw [show s = 0 by omega]; simpa using (hf_bc τ hτ).1
  have hodd : ∀ s < 1 - 1, iteratedDerivWithin (2 * s + 1) (fun x ↦ f x τ) (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) (fun x ↦ f x τ) (Set.Icc 0 1) 1 := fun _ hs ↦ by omega
  have hsum := Fourier.summable_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_of_sobolev
    hβ (i := 1) le_rfl (hf_xC1 τ hτ) hac hτ_L2 heven hodd
  have hle := Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_mul_coeff_even_sq_le_of_sobolev
    hβ (i := 1) le_rfl (hf_xC1 τ hτ) hac hτ_L2 heven hodd
  simp only [show ∀ k : ℕ, 2 * (k + 1) = 2 * k + 2 from fun _ ↦ by omega, Nat.cast_one, mul_one,
    show (2 * 1 - 1 : ℕ) = 1 from rfl, iteratedDerivWithin_one] at hsum hle
  exact ⟨hsum, hle⟩

private lemma summable_abs_and_tsum_abs_le_of_freq_mul_sq {c : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hsum : Summable (fun k : ℕ ↦ (Fourier.samarskiiIonkinFreq (k + 1) * c k) ^ 2))
    (hle : ∑' k : ℕ, (Fourier.samarskiiIonkinFreq (k + 1) * c k) ^ 2 ≤ B) :
    Summable (fun k : ℕ ↦ |c k|) ∧ ∑' k : ℕ, |c k| ≤ Real.sqrt (B / 24) := by
  have hmul : ∀ k : ℕ, |Fourier.samarskiiIonkinFreq (k + 1) * c k| *
      (1 / Fourier.samarskiiIonkinFreq (k + 1)) = |c k| := fun k ↦ by
    have hlam_pos := Fourier.samarskiiIonkinFreq_succ_pos k
    rw [abs_mul, abs_of_pos hlam_pos]; field_simp [hlam_pos.ne']
  have hdom : ∀ k : ℕ, |c k| ≤ ((Fourier.samarskiiIonkinFreq (k + 1) * c k) ^ 2 +
      1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2) / 2 := fun k ↦ by
    rw [← hmul k]
    nlinarith [sq_nonneg (|Fourier.samarskiiIonkinFreq (k + 1) * c k| -
      1 / Fourier.samarskiiIonkinFreq (k + 1)),
      show |Fourier.samarskiiIonkinFreq (k + 1) * c k| ^ 2 =
        (Fourier.samarskiiIonkinFreq (k + 1) * c k) ^ 2 from sq_abs _,
      show (1 / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 =
        1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2 by ring]
  have hs_abs : Summable (fun k : ℕ ↦ |c k|) := Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    hdom ((hsum.add Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq).div_const 2)
  have hrange : ∀ N : ℕ, ∑ k ∈ Finset.range N, |c k| ≤ Real.sqrt (B / 24) := fun N ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range N)
      (fun k ↦ |Fourier.samarskiiIonkinFreq (k + 1) * c k|)
      (fun k ↦ 1 / Fourier.samarskiiIonkinFreq (k + 1))
    rw [Finset.sum_congr rfl fun k _ ↦ hmul k] at hcs
    have hA : ∑ k ∈ Finset.range N, |Fourier.samarskiiIonkinFreq (k + 1) * c k| ^ 2 ≤ B := by
      simp only [sq_abs]
      exact (Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _) hsum).trans hle
    have hB24 : ∑ k ∈ Finset.range N, (1 / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2 ≤ 1 / 24 := by
      rw [show (fun k : ℕ ↦ (1 / Fourier.samarskiiIonkinFreq (k + 1)) ^ 2) =
        fun k : ℕ ↦ 1 / Fourier.samarskiiIonkinFreq (k + 1) ^ 2 from funext fun _ ↦ by ring,
        ← Fourier.tsum_one_div_samarskiiIonkinFreq_succ_sq]
      exact Summable.sum_le_tsum (Finset.range N) (fun _ _ ↦ by positivity)
        Fourier.summable_one_div_samarskiiIonkinFreq_succ_sq
    exact Real.le_sqrt_of_sq_le (hcs.trans ((mul_le_mul hA hB24
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hB).trans_eq (by ring)))
  exact ⟨hs_abs, Real.tsum_le_of_sum_range_le (fun _ ↦ abs_nonneg _) hrange⟩

/-- Uniform $\ell^1$ summability and uniform upper bound for the spatial Samarskii–Ionkin
coefficients of $f$ satisfying `CondC4 T β f` ($\beta \ne -1$). -/
theorem condC4_spatial_coeff_l1_bound {T β : ℝ} {f : ℝ → ℝ → ℝ} (hβ : β ≠ -1)
    (hf : CondC4 T β f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Set.Icc 0 T,
      Summable (fun k : ℕ ↦ |Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1)|) ∧
      Summable (fun k : ℕ ↦ |Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 2)|) ∧
      (∑' k : ℕ, |Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1)|) +
        (∑' k : ℕ, |Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 2)|) ≤ C := by
  obtain ⟨hf_cont, hf_xC1, hfx_cont, _, _, hf_bc⟩ := condC4_iff.mp hf
  obtain ⟨M₀, hM₀⟩ := (isCompact_rectDomain T).exists_bound_of_continuousOn hf_cont
  obtain ⟨M₁, hM₁⟩ := (isCompact_rectDomain T).exists_bound_of_continuousOn hfx_cont
  let M₀' : ℝ := max 0 M₀
  let M₁' : ℝ := max 0 M₁
  let M₂ : ℝ := M₁' * (|1 - Fourier.samarskiiIonkinQ β| + |Fourier.samarskiiIonkinP β|) +
    |Fourier.samarskiiIonkinP β| * M₀'
  refine ⟨Real.sqrt (8 * M₁' ^ 2 / 24) + Real.sqrt (8 * M₂ ^ 2 / 24), by positivity, fun t ht ↦ ?_⟩
  let v : ℝ → ℝ := fun x ↦ f x t
  have hvC0 : ContDiffOn ℝ ((2 * 0 : ℕ) : WithTop ℕ∞) v (Set.Icc 0 1) :=
    (hf_xC1 t ht).of_le (by norm_num)
  have hvac : AbsolutelyContinuousOnInterval (iteratedDerivWithin (2 * 0) v (Set.Icc 0 1)) 0 1 := by
    have hvC1 : ContDiffOn ℝ (1 : ℕ) v (uIcc 0 1) := by
      rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]; exact hf_xC1 t ht
    simpa only [mul_zero, iteratedDerivWithin_zero] using hvC1.absolutelyContinuousOnInterval
  have hvx_cont : ContinuousOn (derivWithin v (Set.Icc 0 1)) (Set.Icc 0 1) := by
    rw [rectDomain_def] at hfx_cont
    exact hfx_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, ht⟩
  have hvL2 : MemLp (iteratedDerivWithin (2 * 0 + 1) v (Set.Icc 0 1)) 2
      (volume.restrict (Set.Icc 0 1)) := by
    rw [mul_zero, zero_add, iteratedDerivWithin_one]
    exact hvx_cont.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Icc Subset.rfl 2
  have heven : ∀ s ≤ 0, iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 0 =
      β * iteratedDerivWithin (2 * s) v (Set.Icc 0 1) 1 := by
    intro s hs; rw [show s = 0 by omega]; simpa using (hf_bc t ht).1
  have hodd : ∀ s < 0, iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 0 =
      iteratedDerivWithin (2 * s + 1) v (Set.Icc 0 1) 1 := fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  have hsum_odd :=
    Fourier.summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_of_sobolev
      β 0 hvC0 hvac hvL2 hodd
  have hle_odd :=
    Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_odd_sq_le_of_sobolev
      β 0 hvC0 hvac hvL2 hodd
  have hsum_even :=
    Fourier.summable_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_of_sobolev
      hβ 0 hvC0 hvac hvL2 heven hodd
  have hle_even :=
    Fourier.tsum_samarskiiIonkinFreq_pow_two_mul_add_one_mul_coeff_even_sq_le_of_sobolev
      hβ 0 hvC0 hvac hvL2 heven hodd
  simp only [mul_zero, zero_add, pow_one, Nat.cast_zero, one_mul, iteratedDerivWithin_zero,
    iteratedDerivWithin_one] at hsum_odd hle_odd hsum_even hle_even
  have hint1 : ∫ x in (0 : ℝ)..1, (derivWithin v (Set.Icc 0 1) x) ^ 2 ≤ M₁' ^ 2 := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (((hvx_cont.pow 2).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable)
      (intervalIntegrable_const (μ := volume) (c := M₁' ^ 2)) fun x hx ↦ by
        have hbd : |derivWithin v (Set.Icc 0 1) x| ≤ M₁' :=
          (hM₁ (x, t) (mem_rectDomain.mpr ⟨hx, ht⟩)).trans (le_max_right 0 M₁)
        change (derivWithin v (Set.Icc 0 1) x) ^ 2 ≤ M₁' ^ 2
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    simpa using hmono
  have hint2 : ∫ x in (0 : ℝ)..1, (derivWithin v (Set.Icc 0 1) x *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
      Fourier.samarskiiIonkinP β * v x) ^ 2 ≤ M₂ ^ 2 := by
    have hcont_sq : ContinuousOn (fun x ↦ (derivWithin v (Set.Icc 0 1) x *
        (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
        Fourier.samarskiiIonkinP β * v x) ^ 2) (Set.Icc 0 1) :=
      ((hvx_cont.mul ((continuousOn_const.sub continuousOn_const).sub
        (continuousOn_const.mul continuousOn_id))).sub
        (continuousOn_const.mul (hf_xC1 t ht).continuousOn)).pow 2
    have hmono := intervalIntegral.integral_mono_on zero_le_one
      (hcont_sq.mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
      (intervalIntegrable_const (μ := volume) (c := M₂ ^ 2)) fun x hx ↦ by
        have h0 : |v x| ≤ M₀' := (hM₀ (x, t) (mem_rectDomain.mpr ⟨hx, ht⟩)).trans (le_max_right _ _)
        have h1 : |derivWithin v (Set.Icc 0 1) x| ≤ M₁' :=
          (hM₁ (x, t) (mem_rectDomain.mpr ⟨hx, ht⟩)).trans (le_max_right _ _)
        have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
        have hwt : |1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x| ≤
            |1 - Fourier.samarskiiIonkinQ β| + |Fourier.samarskiiIonkinP β| :=
          (abs_sub _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (Fourier.samarskiiIonkinP β)])
        have hbd : |derivWithin v (Set.Icc 0 1) x *
            (1 - Fourier.samarskiiIonkinQ β - Fourier.samarskiiIonkinP β * x) -
            Fourier.samarskiiIonkinP β * v x| ≤ M₂ := by
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_mul]
          exact add_le_add
            (mul_le_mul h1 hwt (abs_nonneg _) (le_max_left _ _))
            (mul_le_mul_of_nonneg_left h0 (abs_nonneg _))
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
    simpa using hmono
  have ho := summable_abs_and_tsum_abs_le_of_freq_mul_sq (by positivity : 0 ≤ 8 * M₁' ^ 2)
    hsum_odd (hle_odd.trans (by linarith))
  have he := summable_abs_and_tsum_abs_le_of_freq_mul_sq (by positivity : 0 ≤ 8 * M₂ ^ 2)
    hsum_even (hle_even.trans (by linarith))
  exact ⟨ho.1, he.1, add_le_add ho.2 he.2⟩

private lemma condC4_mode_term_bound {β : ℝ} (c₁ c₂ : ℕ → ℝ) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |c₁ k * Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
      c₂ k * Fourier.samarskiiIonkinPrimal β (2 * k + 2) x| ≤
      (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) * |c₁ k| + |c₂ k| := by
  rw [Fourier.samarskiiIonkinPrimal_two_mul_add_one, Fourier.samarskiiIonkinPrimal_two_mul_add_two]
  have hx1 : |x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have hpxq : |Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| ≤
      |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| :=
    (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (Fourier.samarskiiIonkinP β)])
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul]
    have h1 : |Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| *
        |Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * x)| ≤
        |Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β| :=
      (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans hpxq
    nlinarith [abs_nonneg (c₁ k)]
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)

/-- Pointwise summability of the spatial Samarskii–Ionkin series for $f$ satisfying
`CondC4 T β f` ($\beta \ne -1$). -/
theorem condC4_spatial_series_summable {T β : ℝ} {f : ℝ → ℝ → ℝ} (hβ : β ≠ -1)
    (hf : CondC4 T β f) (x : ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    Summable (fun k : ℕ ↦
      Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1) *
        Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
      Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 2) *
        Fourier.samarskiiIonkinPrimal β (2 * k + 2) x) := by
  obtain ⟨_, _, hbd⟩ := condC4_spatial_coeff_l1_bound hβ hf
  obtain ⟨hs1, hs2, _⟩ := hbd t ht
  have h1 : Summable (fun k : ℕ ↦ Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1) *
      Fourier.samarskiiIonkinPrimal β (2 * k + 1) x) := by
    refine Summable.of_norm_bounded
      (hs1.mul_left (|Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β|)) fun k ↦ ?_
    rw [Real.norm_eq_abs, Fourier.samarskiiIonkinPrimal_two_mul_add_one, abs_mul, abs_mul]
    calc |Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1)| *
          (|Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| *
            |Real.cos (Fourier.samarskiiIonkinFreq (k + 1) * x)|)
        ≤ |Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1)| *
            (|Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| * 1) := by
          gcongr; exact Real.abs_cos_le_one _
      _ = |Fourier.samarskiiIonkinP β * x + Fourier.samarskiiIonkinQ β| *
            |Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1)| := by ring
  have h2 : Summable (fun k : ℕ ↦ Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 2) *
      Fourier.samarskiiIonkinPrimal β (2 * k + 2) x) :=
    Summable.of_norm_bounded hs2 fun k ↦ by
      rw [Real.norm_eq_abs, Fourier.samarskiiIonkinPrimal_two_mul_add_two, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  exact h1.add h2

/-- Pointwise spatial Samarskii–Ionkin series representation of $f(x, t)$ on $D_T$ under
`CondC4 T β f` ($\beta \ne -1$). -/
theorem condC4_spatial_series_eq {T β : ℝ} {f : ℝ → ℝ → ℝ} (hβ : β ≠ -1) (hf : CondC4 T β f)
    {x t : ℝ} (hx : x ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 T) :
    f x t = Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) 0 *
        Fourier.samarskiiIonkinPrimal β 0 x +
      ∑' k : ℕ,
        (Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1) *
          Fourier.samarskiiIonkinPrimal β (2 * k + 1) x +
        Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 2) *
          Fourier.samarskiiIonkinPrimal β (2 * k + 2) x) := by
  obtain ⟨_, _, hbd⟩ := condC4_spatial_coeff_l1_bound hβ hf
  obtain ⟨hs1, hs2, _⟩ := hbd t ht
  let c₀ : ℝ := Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) 0
  let c₁ : ℕ → ℝ := fun k ↦ Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 1)
  let c₂ : ℕ → ℝ := fun k ↦ Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) (2 * k + 2)
  let term : ℕ → ℝ → ℝ := fun k y ↦
    c₁ k * Fourier.samarskiiIonkinPrimal β (2 * k + 1) y +
      c₂ k * Fourier.samarskiiIonkinPrimal β (2 * k + 2) y
  let S : ℝ → ℝ := fun y ↦ c₀ * Fourier.samarskiiIonkinPrimal β 0 y + ∑' k : ℕ, term k y
  have hu : Summable (fun k : ℕ ↦
      (|Fourier.samarskiiIonkinP β| + |Fourier.samarskiiIonkinQ β|) * |c₁ k| + |c₂ k|) :=
    (hs1.mul_left _).add hs2
  have hterm_cont : ∀ k : ℕ, Continuous (term k) := fun k ↦
    (continuous_const.mul (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 0).continuous).add
      (continuous_const.mul (Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 0).continuous)
  have hsum_cont : ContinuousOn (fun y ↦ ∑' k : ℕ, term k y) (Set.Icc 0 1) :=
    continuousOn_tsum (fun k ↦ (hterm_cont k).continuousOn) hu
      fun k y hy ↦ by rw [Real.norm_eq_abs]; exact condC4_mode_term_bound c₁ c₂ k hy
  have hS_cont : ContinuousOn S (Set.Icc 0 1) :=
    (continuous_const.mul
      (Fourier.contDiff_samarskiiIonkinPrimal β 0 0).continuous).continuousOn.add hsum_cont
  have hf_cont_y : ContinuousOn (fun y ↦ f y t) (Set.Icc 0 1) :=
    (condC4_iff.mp hf).1.comp (continuousOn_id.prodMk continuousOn_const)
      fun y hy ↦ mem_rectDomain.mpr ⟨hy, ht⟩
  have hdiff_coeff : ∀ n : ℕ,
      Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t - S y) n = 0 := fun n ↦ by
    have hdual : Continuous (Fourier.samarskiiIonkinDual β n) :=
      (Fourier.contDiff_samarskiiIonkinDual β n 0).continuous
    have hint_f : IntervalIntegrable (fun y ↦ f y t * Fourier.samarskiiIonkinDual β n y)
        volume 0 1 :=
      ((hf_cont_y.mul hdual.continuousOn).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hint_S : IntervalIntegrable (fun y ↦ S y * Fourier.samarskiiIonkinDual β n y)
        volume 0 1 :=
      ((hS_cont.mul hdual.continuousOn).mono (by rw [uIcc_of_le zero_le_one])).intervalIntegrable
    have hcoeff_diff : Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t - S y) n =
        Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) n - Fourier.samarskiiIonkinCoeff β S n := by
      rw [Fourier.samarskiiIonkinCoeff_def, Fourier.samarskiiIonkinCoeff_def,
        Fourier.samarskiiIonkinCoeff_def, ← intervalIntegral.integral_sub hint_f hint_S]
      exact intervalIntegral.integral_congr fun y _ ↦ by ring
    rw [hcoeff_diff]
    have hcoeff_S : Fourier.samarskiiIonkinCoeff β S n =
        Fourier.samarskiiIonkinCoeff β (fun y ↦ f y t) n := by
      let K : TopologicalSpace.Compacts ℝ := ⟨uIcc 0 1, isCompact_uIcc⟩
      let ynCont : C(ℝ, ℝ) := ⟨Fourier.samarskiiIonkinDual β n, hdual⟩
      let g : ℕ → C(ℝ, ℝ) := fun k ↦
        ⟨fun y ↦ term k y * Fourier.samarskiiIonkinDual β n y, (hterm_cont k).mul hdual⟩
      have hsum_g : Summable (fun k : ℕ ↦ ‖(g k).restrict K‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (hu.mul_right ‖ynCont.restrict K‖)
        refine (ContinuousMap.norm_le _ (by positivity)).mpr fun y ↦ ?_
        have hy : y.1 ∈ Set.Icc (0 : ℝ) 1 := by
          simpa [K, uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using y.2
        change |term k y.1 * Fourier.samarskiiIonkinDual β n y.1| ≤ _; rw [abs_mul]
        exact mul_le_mul (condC4_mode_term_bound c₁ c₂ k hy)
          (ContinuousMap.norm_coe_le_norm (ynCont.restrict K) y) (abs_nonneg _) (by positivity)
      have hint0 : IntervalIntegrable (fun y ↦ c₀ * (Fourier.samarskiiIonkinPrimal β 0 y *
          Fourier.samarskiiIonkinDual β n y)) volume 0 1 :=
        (continuous_const.mul ((Fourier.contDiff_samarskiiIonkinPrimal β 0 0).continuous.mul
          hdual)).intervalIntegrable 0 1
      have hint_sum : IntervalIntegrable
          (fun y ↦ (∑' k : ℕ, term k y) * Fourier.samarskiiIonkinDual β n y) volume 0 1 :=
        ((hsum_cont.mono (by rw [uIcc_of_le zero_le_one])).mul
          hdual.continuousOn).intervalIntegrable
      have heq_S : (fun y ↦ S y * Fourier.samarskiiIonkinDual β n y) = fun y ↦
          c₀ * (Fourier.samarskiiIonkinPrimal β 0 y * Fourier.samarskiiIonkinDual β n y) +
            (∑' k : ℕ, term k y) * Fourier.samarskiiIonkinDual β n y := by
        ext y; dsimp only [S]; ring
      rw [Fourier.samarskiiIonkinCoeff_def, heq_S, intervalIntegral.integral_add hint0 hint_sum,
        intervalIntegral.integral_const_mul, Fourier.integral_samarskiiIonkin_biorthogonal hβ]
      have hswap : ∫ y in (0 : ℝ)..1, (∑' k : ℕ, term k y) * Fourier.samarskiiIonkinDual β n y =
          ∑' k : ℕ, ((if 2 * k + 1 = n then c₁ k else 0) +
            (if 2 * k + 2 = n then c₂ k else 0)) := by
        refine Eq.trans (intervalIntegral.integral_congr fun _ _ ↦ tsum_mul_right.symm)
          (Eq.trans (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm
            (a := (0 : ℝ)) (b := (1 : ℝ)) (f := g) hsum_g).symm (tsum_congr fun k ↦ ?_))
        have ha : IntervalIntegrable (fun y ↦ c₁ k *
            (Fourier.samarskiiIonkinPrimal β (2 * k + 1) y *
              Fourier.samarskiiIonkinDual β n y)) volume 0 1 :=
          (continuous_const.mul ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 1) 0
            ).continuous.mul hdual)).intervalIntegrable 0 1
        have hb : IntervalIntegrable (fun y ↦ c₂ k *
            (Fourier.samarskiiIonkinPrimal β (2 * k + 2) y *
              Fourier.samarskiiIonkinDual β n y)) volume 0 1 :=
          (continuous_const.mul ((Fourier.contDiff_samarskiiIonkinPrimal β (2 * k + 2) 0
            ).continuous.mul hdual)).intervalIntegrable 0 1
        have hm : (fun y ↦ (g k) y) = fun y ↦
            c₁ k * (Fourier.samarskiiIonkinPrimal β (2 * k + 1) y *
              Fourier.samarskiiIonkinDual β n y) +
            c₂ k * (Fourier.samarskiiIonkinPrimal β (2 * k + 2) y *
              Fourier.samarskiiIonkinDual β n y) := by
          ext y; change term k y * Fourier.samarskiiIonkinDual β n y = _; dsimp only [term]; ring
        rw [hm, intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, Fourier.integral_samarskiiIonkin_biorthogonal hβ,
          Fourier.integral_samarskiiIonkin_biorthogonal hβ]
        split_ifs <;> ring
      rw [hswap]
      rcases n with _ | n
      · simp [c₀]
      · rcases Nat.even_or_odd' (n + 1) with ⟨j, hj | hj⟩
        · obtain ⟨j₀, hj₀⟩ : ∃ j₀, n + 1 = 2 * j₀ + 2 := ⟨j - 1, by omega⟩
          rw [hj₀, ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
          rw [show (fun k : ℕ ↦ (if 2 * k + 1 = 2 * j₀ + 2 then c₁ k else 0) +
              (if 2 * k + 2 = 2 * j₀ + 2 then c₂ k else 0)) =
            fun k ↦ if k = j₀ then c₂ j₀ else 0 from funext fun k ↦ by
              split_ifs <;> first | omega | simp_all, tsum_ite_eq]
        · rw [hj, ite_eq_right_iff.mpr (by omega), mul_zero, zero_add]
          rw [show (fun k : ℕ ↦ (if 2 * k + 1 = 2 * j + 1 then c₁ k else 0) +
              (if 2 * k + 2 = 2 * j + 1 then c₂ k else 0)) =
            fun k ↦ if k = j then c₁ j else 0 from funext fun k ↦ by
              split_ifs <;> first | omega | simp_all, tsum_ite_eq]
    rw [hcoeff_S, sub_self]
  exact sub_eq_zero.mp (Fourier.eq_zero_on_Icc_of_forall_samarskiiIonkinCoeff_eq_zero hβ
    (hf_cont_y.sub hS_cont) hdiff_coeff x hx)

end Papers.arxiv_2110_15578
