module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naomichi Hatano, "What is the resonant
   state in open quantum systems?", arXiv:2106.15068 (v1), https://arxiv.org/abs/2106.15068,
   DOI: https://doi.org/10.1088/1742-6596/2038/1/012013. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2106_15068.SiegertSpectrum

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Expanding-Box Probability Norm and Resonant State Witness

Formalization of Sections 2.5 and 2.6 of Naomichi Hatano,
"What is the resonant state in open quantum systems?" (`arXiv:2106.15068v1`):
- Expanding box half-length `expandingHalfLength` and moving-boundary norm `expandingBoxNorm`,
  with Leibniz rule (Eqs. `(24)`–`(25)`, ``, ``) via
  `intervalIntegral.hasDerivAt_integral_of_continuousOn`.
- TDSE substitution (Eq. `(28)`, ``), piecewise integration by parts (Eq. `(29)`,
  ``), `dN/dt = 0`, and exact conservation `N(t) = N(0)` (`t >= 0`), contrasted with
  fixed-box decay (`t -> +infty`).
- Spatial divergence of static-box norms (`siegert_staticBoxNorm_tendsto_atTop`) and transfer of
  expanding-box probability into the exterior leads (`resonantState_exteriorLeadNorm_tendsto_init`).
- Genuine fourth-quadrant (`0 < k.re`, `k.im < 0`) resonant eigenstate witness of
  `squareWellPotential (-10000) 1` (`V(x) = +10000` on `[-1, 1]`) via fixed-point contraction,
  plus joint non-vacuity (`squareBarrier_resonant_expandingBoxNorm_const_and_fixedBox_decay`).

## Source correspondence

Formalizes Sections 2.5–2.6, Eqs. `(22)`–`(31)` (``, ``,
``, ``), of Naomichi Hatano, *"What is the resonant state in open
quantum systems?"*, `arXiv:2106.15068v1` (`hatano_updated.tex`).

## Formalization Notes

None.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_15068

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology

/-! ## Expanding integration box and moving-boundary Leibniz rule -/

/-- Expanding box half-length growing at speed `ℏ * k.re / m`. -/
noncomputable def expandingHalfLength (ℏ m L₀ : ℝ) (k : ℂ) (t : ℝ) : ℝ :=
  L₀ + (ℏ * k.re / m) * t

/-- Definitional equation for `expandingHalfLength`. -/
theorem expandingHalfLength_def (ℏ m L₀ : ℝ) (k : ℂ) :
    expandingHalfLength ℏ m L₀ k = fun t : ℝ ↦ L₀ + (ℏ * k.re / m) * t := by
  ext t; rw [expandingHalfLength]

/-- Pointwise evaluation of `expandingHalfLength`. -/
@[simp]
theorem expandingHalfLength_apply (ℏ m L₀ : ℝ) (k : ℂ) (t : ℝ) :
    expandingHalfLength ℏ m L₀ k t = L₀ + (ℏ * k.re / m) * t := by
  rw [expandingHalfLength]

/-- At `t = 0`, `expandingHalfLength` equals the initial half-length `L₀`. -/
theorem expandingHalfLength_zero (ℏ m L₀ : ℝ) (k : ℂ) :
    expandingHalfLength ℏ m L₀ k 0 = L₀ := by
  simp [expandingHalfLength_apply]

/-- Derivative of `expandingHalfLength` with respect to time `t`. -/
theorem hasDerivAt_expandingHalfLength (ℏ m L₀ : ℝ) (k : ℂ) (t : ℝ) :
    HasDerivAt (expandingHalfLength ℏ m L₀ k) (ℏ * k.re / m) t := by
  have h : HasDerivAt (fun τ : ℝ ↦ L₀ + (ℏ * k.re / m) * τ) (ℏ * k.re / m) t := by
    simpa using ((hasDerivAt_id t).const_mul (ℏ * k.re / m)).const_add L₀
  simpa only [expandingHalfLength_def] using h

/-- For `ℏ, k.re, t ≥ 0` and `0 < m`, `expandingHalfLength` is at least `L₀`. -/
theorem expandingHalfLength_ge_of_nonneg {ℏ m L₀ t : ℝ} {k : ℂ} (hℏ : 0 ≤ ℏ) (hm : 0 < m)
    (hk : 0 ≤ k.re) (ht : 0 ≤ t) : L₀ ≤ expandingHalfLength ℏ m L₀ k t := by
  rw [expandingHalfLength_apply]
  have hspd : 0 ≤ (ℏ * k.re / m) * t := mul_nonneg (div_nonneg (mul_nonneg hℏ hk) hm.le) ht
  linarith

/-- For `ℏ, k.re, t ≥ 0`, `0 < m`, and `ℓ < L₀`, `ℓ < expandingHalfLength`. -/
theorem expandingHalfLength_gt_of_nonneg {ℏ m ℓ L₀ t : ℝ} {k : ℂ} (hℏ : 0 ≤ ℏ) (hm : 0 < m)
    (hk : 0 ≤ k.re) (ht : 0 ≤ t) (hL₀ : ℓ < L₀) : ℓ < expandingHalfLength ℏ m L₀ k t :=
  hL₀.trans_le (expandingHalfLength_ge_of_nonneg hℏ hm hk ht)

/-- Probability norm of `Ψ(·, t)` contained in the moving symmetric box `[-L(t), L(t)]`. -/
noncomputable def expandingBoxNorm (L : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) : ℝ :=
  ∫ x in (-L t)..(L t), ‖Ψ x t‖ ^ 2

/-- Definitional equation for `expandingBoxNorm`. -/
theorem expandingBoxNorm_def (L : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) :
    expandingBoxNorm L Ψ = fun t : ℝ ↦ ∫ x in (-L t)..(L t), ‖Ψ x t‖ ^ 2 := by
  ext t; rw [expandingBoxNorm]

/-- Pointwise evaluation of `expandingBoxNorm`. -/
@[simp]
theorem expandingBoxNorm_apply (L : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ) (t : ℝ) :
    expandingBoxNorm L Ψ t = ∫ x in (-L t)..(L t), ‖Ψ x t‖ ^ 2 := by
  rw [expandingBoxNorm]

/-- Nonnegativity of `expandingBoxNorm` whenever `0 ≤ L t`. -/
theorem expandingBoxNorm_nonneg {L : ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ} {t : ℝ} (hL : 0 ≤ L t) :
    0 ≤ expandingBoxNorm L Ψ t := by
  rw [expandingBoxNorm_apply]
  exact intervalIntegral.integral_nonneg (neg_le_self hL) fun _ _ ↦ sq_nonneg _

/-- Strict positivity of `expandingBoxNorm` when `Ψ (·, t)` is continuous and nonzero at an
interior point `x₀ ∈ (-L t, L t)`. -/
theorem expandingBoxNorm_pos_of_continuous {L : ℝ → ℝ} {Ψ : ℝ → ℝ → ℂ} {t x₀ : ℝ}
    (hcont : Continuous fun x ↦ Ψ x t) (hx₀ : x₀ ∈ Ioo (-L t) (L t))
    (hne : Ψ x₀ t ≠ 0) : 0 < expandingBoxNorm L Ψ t := by
  rw [expandingBoxNorm_apply]
  let f : ℝ → ℝ := fun x ↦ ‖Ψ x t‖ ^ 2
  have hf_cont : Continuous f := hcont.norm.pow 2
  have hf0 : 0 < f x₀ := sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨ε, hε, hball⟩ := Metric.continuousAt_iff.mp (hf_cont.continuousAt (x := x₀))
    (f x₀ / 2) (half_pos hf0)
  let δ : ℝ := min (ε / 2) (min ((x₀ - -L t) / 2) ((L t - x₀) / 2))
  have hδ : 0 < δ := lt_min (half_pos hε) (lt_min (half_pos (sub_pos.mpr hx₀.1))
    (half_pos (sub_pos.mpr hx₀.2)))
  have hL_le : -L t ≤ x₀ - δ := by
    have : δ ≤ (x₀ - -L t) / 2 := (min_le_right _ _).trans (min_le_left _ _); linarith [hx₀.1]
  have hR_le : x₀ + δ ≤ L t := by
    have : δ ≤ (L t - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _); linarith [hx₀.2]
  have hf_int1 : IntervalIntegrable f volume (-L t) (x₀ - δ) := hf_cont.intervalIntegrable _ _
  have hf_int2 : IntervalIntegrable f volume (x₀ - δ) (x₀ + δ) := hf_cont.intervalIntegrable _ _
  have hf_int3 : IntervalIntegrable f volume (x₀ + δ) (L t) := hf_cont.intervalIntegrable _ _
  have hsplit : ∫ x in (-L t)..(L t), f x =
      ((∫ x in (-L t)..(x₀ - δ), f x) + ∫ x in (x₀ - δ)..(x₀ + δ), f x) +
        ∫ x in (x₀ + δ)..(L t), f x := by
    rw [intervalIntegral.integral_add_adjacent_intervals hf_int1 hf_int2,
      intervalIntegral.integral_add_adjacent_intervals (hf_int1.trans hf_int2) hf_int3]
  have h1 : 0 ≤ ∫ x in (-L t)..(x₀ - δ), f x :=
    intervalIntegral.integral_nonneg hL_le fun _ _ ↦ sq_nonneg _
  have h3 : 0 ≤ ∫ x in (x₀ + δ)..(L t), f x :=
    intervalIntegral.integral_nonneg hR_le fun _ _ ↦ sq_nonneg _
  have h2 : 0 < ∫ x in (x₀ - δ)..(x₀ + δ), f x := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on hf_int2 (fun x hx ↦ ?_) (by linarith)
    have hfx : dist (f x) (f x₀) < f x₀ / 2 := hball (by
      rw [Real.dist_eq, abs_lt]
      have : δ ≤ ε / 2 := min_le_left _ _
      constructor <;> linarith [hx.1, hx.2, hε])
    rw [Real.dist_eq, abs_lt] at hfx; linarith [hf0]
  linarith

/-- Symmetric conjugation identity `star z * w + z * star w = 2 * (star z * w).re`. -/
theorem star_mul_add_mul_star_eq (z w : ℂ) :
    star z * w + z * star w = ((2 * (star z * w).re : ℝ) : ℂ) := by
  apply Complex.ext
  · simp only [Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re]
    ring
  · simp only [Complex.add_im, Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_im]
    ring

/-- Derivative of `τ ↦ ‖z τ‖^2` along a differentiable path `z : ℝ → ℂ`. -/
theorem hasDerivAt_sqNorm_complex {z : ℝ → ℂ} {z' : ℂ} {t : ℝ} (hz : HasDerivAt z z' t) :
    HasDerivAt (fun τ ↦ ‖z τ‖ ^ 2) (2 * (star (z t) * z').re) t := by
  have hprod : HasDerivAt (fun τ ↦ star (z τ) * z τ) (star z' * z t + star (z t) * z') t :=
    hz.star.mul hz
  have hre : HasDerivAt (fun τ ↦ (star (z τ) * z τ).re)
      (Complex.reCLM (star z' * z t + star (z t) * z')) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
  refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
  · dsimp only
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  · have hswap : (star z' * z t).re = (star (z t) * z').re := by
      have : star z' * z t = star (star (z t) * z') := by simp [mul_comm]
      rw [this, Complex.star_def, Complex.conj_re]
    rw [Complex.reCLM_apply, Complex.add_re, hswap]; ring

/-- Moving-boundary Leibniz rule for the symmetric box norm `expandingBoxNorm L Ψ`. -/
theorem hasDerivAt_expandingBoxNorm_leibniz {L : ℝ → ℝ} {Ψ Ψt : ℝ → ℝ → ℂ}
    {A B δ t₀ v : ℝ} (hδ : 0 < δ)
    (hΨ : ContinuousOn (Function.uncurry Ψ) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hΨt : ContinuousOn (Function.uncurry Ψt) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hderiv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ Ψ x τ) (Ψt x t) t)
    (hL_neg_mem : ∀ᶠ t in 𝓝 t₀, -L t ∈ Icc A B)
    (hL_mem : ∀ᶠ t in 𝓝 t₀, L t ∈ Icc A B)
    (hL : HasDerivAt L v t₀) :
    HasDerivAt (expandingBoxNorm L Ψ)
      (v * (‖Ψ (L t₀) t₀‖ ^ 2 + ‖Ψ (-L t₀) t₀‖ ^ 2) +
        ∫ x in (-L t₀)..(L t₀), 2 * (star (Ψ x t₀) * Ψt x t₀).re) t₀ := by
  let F : ℝ → ℝ → ℝ := fun x t ↦ ‖Ψ x t‖ ^ 2
  let Ft : ℝ → ℝ → ℝ := fun x t ↦ 2 * (star (Ψ x t) * Ψt x t).re
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) := by
    change ContinuousOn (fun p : ℝ × ℝ ↦ ‖Function.uncurry Ψ p‖ ^ 2) _
    exact hΨ.norm.pow 2
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc A B ×ˢ Icc (t₀ - δ) (t₀ + δ)) := by
    change ContinuousOn
      (fun p : ℝ × ℝ ↦ 2 * (star (Function.uncurry Ψ p) * Function.uncurry Ψt p).re) _
    exact continuousOn_const.mul (Complex.continuous_re.comp_continuousOn (hΨ.star.mul hΨt))
  have hF_deriv : ∀ x ∈ Icc A B, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun τ ↦ F x τ) (Ft x t) t :=
    fun x hx t ht ↦ hasDerivAt_sqNorm_complex (hderiv x hx t ht)
  have hleib := intervalIntegral.hasDerivAt_integral_of_continuousOn hδ hF_cont hFt_cont hF_deriv
    hL_neg_mem hL_mem hL.neg hL
  refine (hleib.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · rw [expandingBoxNorm_apply]
  · simp only [F, Ft]; ring

/-- Global version of `hasDerivAt_expandingBoxNorm_leibniz` for everywhere continuous `Ψ, Ψt`. -/
theorem hasDerivAt_expandingBoxNorm_leibniz_global {L : ℝ → ℝ} {Ψ Ψt : ℝ → ℝ → ℂ}
    {t₀ v : ℝ} (hΨ : Continuous (Function.uncurry Ψ)) (hΨt : Continuous (Function.uncurry Ψt))
    (hderiv : ∀ x t, HasDerivAt (fun τ ↦ Ψ x τ) (Ψt x t) t) (hL : HasDerivAt L v t₀) :
    HasDerivAt (expandingBoxNorm L Ψ)
      (v * (‖Ψ (L t₀) t₀‖ ^ 2 + ‖Ψ (-L t₀) t₀‖ ^ 2) +
        ∫ x in (-L t₀)..(L t₀), 2 * (star (Ψ x t₀) * Ψt x t₀).re) t₀ := by
  let A : ℝ := -(|L t₀| + 1)
  let B : ℝ := |L t₀| + 1
  have hL_cont : ContinuousAt L t₀ := hL.continuousAt
  have hL_mem : ∀ᶠ t in 𝓝 t₀, L t ∈ Icc A B := by
    filter_upwards [hL_cont ((isOpen_Ioo (a := A) (b := B)).mem_nhds
      (by dsimp only [A, B]; constructor <;> linarith [neg_abs_le (L t₀), le_abs_self (L t₀)]))]
      with t ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hL_neg_mem : ∀ᶠ t in 𝓝 t₀, -L t ∈ Icc A B := by
    filter_upwards [hL_mem] with t ht
    exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  exact hasDerivAt_expandingBoxNorm_leibniz (A := A) (B := B) (δ := 1) one_pos
    hΨ.continuousOn hΨt.continuousOn (fun x _ t _ ↦ hderiv x t) hL_neg_mem hL_mem hL

/-! ## TDSE substitution, piecewise integration by parts, and conservation -/

/-- Express `2 Re(Ψ^* ∂_t Ψ)` as `(2 / ℏ) Im(Ψ^* H Ψ)` along a TDSE trajectory. -/
theorem tdse_time_deriv_sqNorm_eq_hamiltonian_im {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (hℏ : ℏ ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) {x : ℝ} (hx : x ∈ S) (t : ℝ) :
    2 * (star (tdseWavefunction ℏ E ψ x t) *
        ((-Complex.I * E / (ℏ : ℂ)) * tdseWavefunction ℏ E ψ x t)).re =
      (2 / ℏ) * (star (tdseWavefunction ℏ E ψ x t) *
        (-(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * tdseWavefunction ℏ E ψ'' x t +
          (V x : ℂ) * tdseWavefunction ℏ E ψ x t)).im := by
  have htdse := tdseWavefunction_solves_tdse hℏ hsol hx t
  set Ψx := tdseWavefunction ℏ E ψ x t
  set Ψtx := (-Complex.I * E / (ℏ : ℂ)) * Ψx
  set HΨx := -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * tdseWavefunction ℏ E ψ'' x t + (V x : ℂ) * Ψx
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hmul : star Ψx * Ψtx = (-Complex.I / (ℏ : ℂ)) * (star Ψx * HΨx) := by
    have h1 : Complex.I * (ℏ : ℂ) * Ψtx = HΨx := htdse
    calc star Ψx * Ψtx
        = (-Complex.I / (ℏ : ℂ)) * (Complex.I * (ℏ : ℂ) * (star Ψx * Ψtx)) := by
          field_simp [hℏc]; linear_combination (star Ψx * Ψtx) * Complex.I_sq
      _ = (-Complex.I / (ℏ : ℂ)) * (star Ψx * HΨx) := by
          rw [← h1]; ring
  rw [hmul]
  have him : ((-Complex.I / (ℏ : ℂ)) * (star Ψx * HΨx)).re =
      (1 / ℏ) * (star Ψx * HΨx).im := by
    have hdiv : (-Complex.I / (ℏ : ℂ)) = (((1 / ℏ : ℝ) : ℂ) * (-Complex.I)) := by
      push_cast; ring
    rw [hdiv, mul_assoc, Complex.re_ofReal_mul]
    simp [Complex.mul_re]
  rw [him]; ring

/-- For real potentials `V : ℝ → ℝ`, `2 Re(Ψ^* ∂_t Ψ) = -(ℏ / m) Im(Ψ^* Ψ'')`. -/
theorem tdse_time_deriv_sqNorm_eq_kinetic_im {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) {x : ℝ} (hx : x ∈ S) (t : ℝ) :
    2 * (star (tdseWavefunction ℏ E ψ x t) *
        ((-Complex.I * E / (ℏ : ℂ)) * tdseWavefunction ℏ E ψ x t)).re =
      -(ℏ / m) * (star (tdseWavefunction ℏ E ψ x t) * tdseWavefunction ℏ E ψ'' x t).im := by
  rw [tdse_time_deriv_sqNorm_eq_hamiltonian_im hℏ hsol hx t]
  set Ψx := tdseWavefunction ℏ E ψ x t
  set Ψ''x := tdseWavefunction ℏ E ψ'' x t
  have hreal : (star Ψx * ((V x : ℂ) * Ψx)).im = 0 := by
    rw [show star Ψx * ((V x : ℂ) * Ψx) = (V x : ℂ) * (star Ψx * Ψx) by ring,
      Complex.im_ofReal_mul]
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hsplit : (star Ψx * (-(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * Ψ''x + (V x : ℂ) * Ψx)).im =
      -(ℏ ^ 2 / (2 * m)) * (star Ψx * Ψ''x).im := by
    rw [mul_add, Complex.add_im, hreal, add_zero,
      show star Ψx * (-(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * Ψ''x) =
        ((-(ℏ ^ 2 / (2 * m)) : ℝ) : ℂ) * (star Ψx * Ψ''x) by push_cast; ring,
      Complex.im_ofReal_mul]
  rw [hsplit]
  field_simp [hℏ, hm]

private lemma im_star_mul_secondDeriv_eq {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) {x : ℝ} (hx : x ∈ S) :
    (star (ψ x) * ψ'' x).im = -(2 * m * E.im / ℏ ^ 2) * ‖ψ x‖ ^ 2 := by
  have h0 := tdse_time_deriv_sqNorm_eq_kinetic_im hℏ hm hsol hx 0
  have hL : 2 * (star (tdseWavefunction ℏ E ψ x 0) *
      ((-Complex.I * E / (ℏ : ℂ)) * tdseWavefunction ℏ E ψ x 0)).re =
      (2 * E.im / ℏ) * ‖ψ x‖ ^ 2 := by
    rw [tdseWavefunction_apply]
    simp only [Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, one_mul]
    rw [show star (ψ x) * ((-Complex.I * E / (ℏ : ℂ)) * ψ x) =
        (-Complex.I * E / (ℏ : ℂ)) * (star (ψ x) * ψ x) by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      mul_comm _ (((‖ψ x‖ ^ 2 : ℝ) : ℂ)), Complex.re_ofReal_mul]
    have hre : (-Complex.I * E / (ℏ : ℂ)).re = E.im / ℏ := by
      rw [show -Complex.I * E / (ℏ : ℂ) = (((1 / ℏ : ℝ) : ℂ) * (-Complex.I * E)) by
        push_cast; ring, Complex.re_ofReal_mul]
      simp [Complex.mul_re]; ring
    rw [hre]; ring
  have hR : (star (tdseWavefunction ℏ E ψ x 0) * tdseWavefunction ℏ E ψ'' x 0).im =
      (star (ψ x) * ψ'' x).im := by
    simp [tdseWavefunction_apply]
  rw [hL, hR] at h0
  have hcoeff : -(ℏ / m) ≠ 0 := by simp [hℏ, hm]
  apply mul_left_cancel₀ hcoeff
  calc -(ℏ / m) * (star (ψ x) * ψ'' x).im
      = (2 * E.im / ℏ) * ‖ψ x‖ ^ 2 := h0.symm
    _ = -(ℏ / m) * (-(2 * m * E.im / ℏ ^ 2) * ‖ψ x‖ ^ 2) := by
        field_simp [hℏ, hm]

private lemma im_star_mul_secondDeriv_ae_eq {ℏ m ℓ : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ)) :
    (fun x ↦ (star (ψ x) * ψ'' x).im) =ᵐ[volume]
      fun x ↦ -(2 * m * E.im / ℏ ^ 2) * ‖ψ x‖ ^ 2 := by
  have hnull : volume ({-ℓ, ℓ} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
  have hset : {a : ℝ | a ∉ ({-ℓ, ℓ}ᶜ : Set ℝ)} = {-ℓ, ℓ} := by ext x; simp; tauto
  have hae : ∀ᵐ x ∂volume, x ∈ ({-ℓ, ℓ}ᶜ : Set ℝ) := by
    rw [ae_iff, hset]; exact hnull
  filter_upwards [hae] with x hx
  exact im_star_mul_secondDeriv_eq hℏ hm hsol hx

private lemma im_star_mul_secondDeriv_intervalIntegrable {ℏ m ℓ : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ)) (a b : ℝ) :
    IntervalIntegrable (fun x ↦ (star (ψ x) * ψ'' x).im) volume a b := by
  have hcont : Continuous fun x ↦ -(2 * m * E.im / ℏ ^ 2) * ‖ψ x‖ ^ 2 :=
    continuous_const.mul (hsol.continuous.norm.pow 2)
  exact (hcont.intervalIntegrable a b).congr_ae
    (im_star_mul_secondDeriv_ae_eq hℏ hm hsol).symm.restrict

private lemma hasDerivAt_probCurrent_general {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ}
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (probCurrent ψ ψ') ((star (ψ x) * ψ'' x).im) x := by
  have hd := (hsol.hasDerivAt x).star.mul (hsol.hasDerivAt_deriv hx)
  have him : HasDerivAt (probCurrent ψ ψ')
      (Complex.imCLM (star (ψ' x) * ψ' x + star (ψ x) * ψ'' x)) x := by
    rw [probCurrent_def]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  refine him.congr_deriv ?_
  have h1 : (star (ψ' x) * ψ' x).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  rw [Complex.imCLM_apply, Complex.add_im, h1, zero_add]

private lemma integral_im_star_mul_secondDeriv_subinterval {ℏ m ℓ a b : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0) (hab : a ≤ b) (hsub : Ioo a b ⊆ {-ℓ, ℓ}ᶜ)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ)) (hψ' : Continuous ψ') :
    ∫ x in a..b, (star (ψ x) * ψ'' x).im = probCurrent ψ ψ' b - probCurrent ψ ψ' a := by
  have hcont : Continuous (probCurrent ψ ψ') := by
    rw [probCurrent_def]
    exact Complex.continuous_im.comp (hsol.continuous.star.mul hψ')
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont.continuousOn
    (fun x hx ↦ hasDerivAt_probCurrent_general hsol (hsub hx))
    (im_star_mul_secondDeriv_intervalIntegrable hℏ hm hsol a b)

private lemma star_mul_tdseWavefunction_eq (ℏ : ℝ) (E : ℂ) (u v : ℝ → ℂ) (x t : ℝ) :
    star (tdseWavefunction ℏ E u x t) * tdseWavefunction ℏ E v x t =
      ((Real.exp (2 * E.im * t / ℏ) : ℝ) : ℂ) * (star (u x) * v x) := by
  set w := Complex.exp (-Complex.I * E * (t : ℂ) / (ℏ : ℂ))
  have hw : star w * w = ((Real.exp (2 * E.im * t / ℏ) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp]
    have hre : (-Complex.I * E * (t : ℂ) / (ℏ : ℂ)).re = E.im * t / ℏ := by
      rw [show -Complex.I * E * (t : ℂ) / (ℏ : ℂ) =
        (((t / ℏ : ℝ) : ℂ) * (-Complex.I * E)) by push_cast; ring, Complex.re_ofReal_mul]
      simp [Complex.mul_re]; ring
    rw [hre, ← Complex.ofReal_pow, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  simp only [tdseWavefunction_apply]
  calc star (w * u x) * (w * v x) = (star w * w) * (star (u x) * v x) := by
        simp only [star_mul]; ring
    _ = ((Real.exp (2 * E.im * t / ℏ) : ℝ) : ℂ) * (star (u x) * v x) := by rw [hw]

/-- Piecewise integration by parts for `Im(Ψ^* Ψ'')` across the potential support `[-ℓ, ℓ]`. -/
theorem integral_im_star_mul_secondDeriv_eq {ℏ m ℓ L : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : ℏ ≠ 0) (hm : m ≠ 0) (hℓ : 0 ≤ ℓ) (hL : ℓ ≤ L)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ)) (hψ' : Continuous ψ') (t : ℝ) :
    ∫ x in (-L)..L,
        (star (tdseWavefunction ℏ E ψ x t) * tdseWavefunction ℏ E ψ'' x t).im =
      (star (tdseWavefunction ℏ E ψ L t) * tdseWavefunction ℏ E ψ' L t -
        star (tdseWavefunction ℏ E ψ (-L) t) * tdseWavefunction ℏ E ψ' (-L) t).im := by
  have hI1 : Ioo (-L) (-ℓ) ⊆ ({-ℓ, ℓ}ᶜ : Set ℝ) := fun x hx hmem ↦ by
    rcases hmem with rfl | rfl <;> linarith [hx.1, hx.2, hℓ]
  have hI2 : Ioo (-ℓ) ℓ ⊆ ({-ℓ, ℓ}ᶜ : Set ℝ) := fun x hx hmem ↦ by
    rcases hmem with rfl | rfl <;> linarith [hx.1, hx.2]
  have hI3 : Ioo ℓ L ⊆ ({-ℓ, ℓ}ᶜ : Set ℝ) := fun x hx hmem ↦ by
    rcases hmem with rfl | rfl <;> linarith [hx.1, hx.2, hℓ]
  have hint1 := im_star_mul_secondDeriv_intervalIntegrable hℏ hm hsol (-L) (-ℓ)
  have hint2 := im_star_mul_secondDeriv_intervalIntegrable hℏ hm hsol (-ℓ) ℓ
  have hint3 := im_star_mul_secondDeriv_intervalIntegrable hℏ hm hsol ℓ L
  have hbase : ∫ x in (-L)..L, (star (ψ x) * ψ'' x).im =
      probCurrent ψ ψ' L - probCurrent ψ ψ' (-L) := by
    have hsplit : ∫ x in (-L)..L, (star (ψ x) * ψ'' x).im =
        ((∫ x in (-L)..(-ℓ), (star (ψ x) * ψ'' x).im) +
          ∫ x in (-ℓ)..ℓ, (star (ψ x) * ψ'' x).im) +
          ∫ x in ℓ..L, (star (ψ x) * ψ'' x).im := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
        intervalIntegral.integral_add_adjacent_intervals (hint1.trans hint2) hint3]
    rw [hsplit,
      integral_im_star_mul_secondDeriv_subinterval hℏ hm (by linarith) hI1 hsol hψ',
      integral_im_star_mul_secondDeriv_subinterval hℏ hm (by linarith) hI2 hsol hψ',
      integral_im_star_mul_secondDeriv_subinterval hℏ hm hL hI3 hsol hψ']
    ring
  have hL_integrand : (fun x ↦
      (star (tdseWavefunction ℏ E ψ x t) * tdseWavefunction ℏ E ψ'' x t).im) =
      fun x ↦ Real.exp (2 * E.im * t / ℏ) * (star (ψ x) * ψ'' x).im := by
    ext x
    rw [star_mul_tdseWavefunction_eq, Complex.im_ofReal_mul]
  rw [hL_integrand, intervalIntegral.integral_const_mul, hbase]
  simp only [Complex.sub_im, star_mul_tdseWavefunction_eq, Complex.im_ofReal_mul,
    probCurrent_apply]
  ring

private lemma probCurrent_siegert_right_eq_norm_sq {ψ ψ' : ℝ → ℂ} {ℓ L : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) (hL : ℓ ≤ L) :
    probCurrent ψ ψ' L = k.re * ‖ψ L‖ ^ 2 := by
  rw [probCurrent_siegert_right hsieg hψ' hL, norm_of_hasSiegertBC_right hsieg hL,
    mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (-k.im * L) = -2 * k.im * L by push_cast; ring]
  ring

private lemma probCurrent_siegert_left_eq_norm_sq {ψ ψ' : ℝ → ℂ} {ℓ L : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) (hL : ℓ ≤ L) :
    probCurrent ψ ψ' (-L) = -k.re * ‖ψ (-L)‖ ^ 2 := by
  rw [probCurrent_siegert_left hsieg hψ' (by linarith : -L ≤ -ℓ),
    norm_of_hasSiegertBC_left hsieg (by linarith : -L ≤ -ℓ), mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (k.im * -L) = 2 * k.im * -L by push_cast; ring]
  ring

/-- Boundary cancellation of the TDSE volume integral using Siegert boundary conditions. -/
theorem tdse_expandingBoxNorm_integral_eq_boundary {ℏ m ℓ L₀ : ℝ} {V : ℝ → ℝ} {k B C : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 ≤ ℓ)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m k) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hψ' : Continuous ψ') (hsieg : HasSiegertBC ψ ℓ k B C) {t : ℝ}
    (hLt : ℓ ≤ expandingHalfLength ℏ m L₀ k t) :
    ∫ x in (-expandingHalfLength ℏ m L₀ k t)..(expandingHalfLength ℏ m L₀ k t),
        2 * (star (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t) *
          ((-Complex.I * dispersionEnergy ℏ m k / (ℏ : ℂ)) *
            tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t)).re =
      -((ℏ * k.re / m) *
        (‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ
            (expandingHalfLength ℏ m L₀ k t) t‖ ^ 2 +
          ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ
            (-expandingHalfLength ℏ m L₀ k t) t‖ ^ 2)) := by
  set E := dispersionEnergy ℏ m k
  set L := expandingHalfLength ℏ m L₀ k t
  have hnull : volume ({-ℓ, ℓ} : Set ℝ) = 0 := Set.Finite.measure_zero (by simp) volume
  have hset : {a : ℝ | a ∉ ({-ℓ, ℓ}ᶜ : Set ℝ)} = {-ℓ, ℓ} := by ext x; simp; tauto
  have hae : ∀ᵐ x ∂volume, x ∈ ({-ℓ, ℓ}ᶜ : Set ℝ) := by
    rw [ae_iff, hset]; exact hnull
  have hint_ae : ∀ᵐ x ∂volume, x ∈ Set.uIoc (-L) L →
      2 * (star (tdseWavefunction ℏ E ψ x t) *
          ((-Complex.I * E / (ℏ : ℂ)) * tdseWavefunction ℏ E ψ x t)).re =
        -(ℏ / m) * (star (tdseWavefunction ℏ E ψ x t) * tdseWavefunction ℏ E ψ'' x t).im := by
    filter_upwards [hae] with x hx _
    exact tdse_time_deriv_sqNorm_eq_kinetic_im hℏ.ne' hm.ne' hsol hx t
  rw [intervalIntegral.integral_congr_ae hint_ae, intervalIntegral.integral_const_mul,
    integral_im_star_mul_secondDeriv_eq hℏ.ne' hm.ne' hℓ hLt hsol hψ' t]
  have hscale_norm (x : ℝ) :
      ‖tdseWavefunction ℏ E ψ x t‖ ^ 2 = Real.exp (2 * E.im * t / ℏ) * ‖ψ x‖ ^ 2 := by
    rw [norm_tdseWavefunction, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (E.im * t / ℏ) = 2 * E.im * t / ℏ by push_cast; ring]
  rw [Complex.sub_im, star_mul_tdseWavefunction_eq, star_mul_tdseWavefunction_eq,
    Complex.im_ofReal_mul, Complex.im_ofReal_mul, ← probCurrent_apply, ← probCurrent_apply,
    probCurrent_siegert_right_eq_norm_sq hsieg hsol.hasDerivAt hLt,
    probCurrent_siegert_left_eq_norm_sq hsieg hsol.hasDerivAt hLt,
    hscale_norm L, hscale_norm (-L)]
  ring

/-- Vanishing time derivative `dN / dt = 0` of the expanding-box norm for Siegert eigenstates. -/
theorem expandingBoxNorm_tdse_hasDerivAt_zero {ℏ m ℓ L₀ : ℝ} {V : ℝ → ℝ} {k B C : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 ≤ ℓ)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m k) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hψ' : Continuous ψ') (hsieg : HasSiegertBC ψ ℓ k B C) {t₀ : ℝ}
    (hLt : ℓ ≤ expandingHalfLength ℏ m L₀ k t₀) :
    HasDerivAt
      (expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
        (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ)) 0 t₀ := by
  set E := dispersionEnergy ℏ m k
  set Ψ := tdseWavefunction ℏ E ψ
  let Ψt : ℝ → ℝ → ℂ := fun x t ↦ (-Complex.I * E / (ℏ : ℂ)) * Ψ x t
  have hΨ_eq : Function.uncurry Ψ =
      fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * E * (p.2 : ℂ) / (ℏ : ℂ)) * ψ p.1 :=
    funext fun p ↦ tdseWavefunction_apply ℏ E ψ p.1 p.2
  have hΨ_cont : Continuous (Function.uncurry Ψ) := by
    rw [hΨ_eq]
    exact (Complex.continuous_exp.comp (by fun_prop)).mul (hsol.continuous.comp continuous_fst)
  have hΨt_cont : Continuous (Function.uncurry Ψt) :=
    continuous_const.mul hΨ_cont
  have hleib := hasDerivAt_expandingBoxNorm_leibniz_global hΨ_cont hΨt_cont
    (fun x t ↦ tdseWavefunction_hasDerivAt_t ℏ E ψ x t)
    (hasDerivAt_expandingHalfLength ℏ m L₀ k t₀)
  refine hleib.congr_deriv ?_
  have hcancel := tdse_expandingBoxNorm_integral_eq_boundary hℏ hm hℓ hsol hψ' hsieg hLt
  change (ℏ * k.re / m) * (‖Ψ (expandingHalfLength ℏ m L₀ k t₀) t₀‖ ^ 2 +
      ‖Ψ (-expandingHalfLength ℏ m L₀ k t₀) t₀‖ ^ 2) +
    ∫ x in (-expandingHalfLength ℏ m L₀ k t₀)..(expandingHalfLength ℏ m L₀ k t₀),
      2 * (star (Ψ x t₀) * Ψt x t₀).re = 0
  rw [show ∫ x in (-expandingHalfLength ℏ m L₀ k t₀)..(expandingHalfLength ℏ m L₀ k t₀),
      2 * (star (Ψ x t₀) * Ψt x t₀).re =
    -((ℏ * k.re / m) * (‖Ψ (expandingHalfLength ℏ m L₀ k t₀) t₀‖ ^ 2 +
      ‖Ψ (-expandingHalfLength ℏ m L₀ k t₀) t₀‖ ^ 2)) from hcancel]
  ring

/-- Probability conservation in the expanding box for all `t ≥ 0` when `0 ≤ k.re`. -/
theorem expandingBoxNorm_tdse_const_of_re_nonneg {ℏ m ℓ L₀ : ℝ} {V : ℝ → ℝ} {k B C : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 ≤ ℓ) (hL₀ : ℓ ≤ L₀)
    (hk : 0 ≤ k.re)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m k) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hψ' : Continuous ψ') (hsieg : HasSiegertBC ψ ℓ k B C) {t : ℝ} (ht : 0 ≤ t) :
    expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
        (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ) t =
      expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
        (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ) 0 := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rfl
  let N : ℝ → ℝ :=
    expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
      (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ)
  have hdiff : ∀ s ∈ Icc 0 t, HasDerivAt N 0 s := fun s hs ↦
    expandingBoxNorm_tdse_hasDerivAt_zero hℏ hm hℓ hsol hψ' hsieg
      (hL₀.trans (expandingHalfLength_ge_of_nonneg hℏ.le hm hk hs.1))
  have hcont : ContinuousOn N (Icc 0 t) :=
    fun s hs ↦ (hdiff s hs).continuousAt.continuousWithinAt
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope N (fun _ ↦ 0) ht_pos hcont
    fun s hs ↦ hdiff s ⟨hs.1.le, hs.2.le⟩
  rcases div_eq_zero_iff.mp hc.symm with hnum | hden
  · exact sub_eq_zero.mp hnum
  · linarith

/-- Explicit exponential law for the fixed-box norm `∫_{-L₀}^{L₀} ‖Ψ(x, t)‖^2 dx`. -/
theorem fixedBoxNorm_tdse_eq (ℏ L₀ : ℝ) (E : ℂ) (ψ : ℝ → ℂ) (t : ℝ) :
    ∫ x in (-L₀)..L₀, ‖tdseWavefunction ℏ E ψ x t‖ ^ 2 =
      Real.exp (2 * E.im * t / ℏ) * ∫ x in (-L₀)..L₀, ‖ψ x‖ ^ 2 := by
  have hfun : (fun x ↦ ‖tdseWavefunction ℏ E ψ x t‖ ^ 2) =
      fun x ↦ Real.exp (2 * E.im * t / ℏ) * ‖ψ x‖ ^ 2 := by
    ext x
    rw [norm_tdseWavefunction, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (E.im * t / ℏ) = 2 * E.im * t / ℏ by push_cast; ring]
  rw [hfun, intervalIntegral.integral_const_mul]

/-- Fixed-box norm decays to `0` as `t → +∞` whenever `0 < ℏ` and `E.im < 0`. -/
theorem fixedBoxNorm_tdse_tendsto_zero {ℏ : ℝ} (hℏ : 0 < ℏ) (L₀ : ℝ) {E : ℂ} (hE : E.im < 0)
    (ψ : ℝ → ℂ) :
    Tendsto (fun t ↦ ∫ x in (-L₀)..L₀, ‖tdseWavefunction ℏ E ψ x t‖ ^ 2) atTop (𝓝 0) := by
  have heq : (fun t ↦ ∫ x in (-L₀)..L₀, ‖tdseWavefunction ℏ E ψ x t‖ ^ 2) =
      fun t ↦ Real.exp ((2 * E.im / ℏ) * t) * ∫ x in (-L₀)..L₀, ‖ψ x‖ ^ 2 := by
    ext t
    rw [fixedBoxNorm_tdse_eq, show (2 * E.im / ℏ) * t = 2 * E.im * t / ℏ by ring]
  rw [heq]
  have hneg : 2 * E.im / ℏ < 0 := div_neg_of_neg_of_pos (by linarith) hℏ
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp ((2 * E.im / ℏ) * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg hneg tendsto_id)
  simpa using hexp.mul_const (∫ x in (-L₀)..L₀, ‖ψ x‖ ^ 2)

/-- Temporal decay rate of the local probability density `‖Ψ(x, t)‖^2`. -/
theorem hasDerivAt_sqNorm_tdseWavefunction (ℏ : ℝ) (E : ℂ) (ψ : ℝ → ℂ) (x t : ℝ) :
    HasDerivAt (fun τ ↦ ‖tdseWavefunction ℏ E ψ x τ‖ ^ 2)
      ((2 * E.im / ℏ) * ‖tdseWavefunction ℏ E ψ x t‖ ^ 2) t := by
  have h1 : (fun τ ↦ ‖tdseWavefunction ℏ E ψ x τ‖ ^ 2) =
      fun τ ↦ Real.exp ((2 * E.im / ℏ) * τ) * ‖ψ x‖ ^ 2 := by
    ext τ
    rw [norm_tdseWavefunction, mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (E.im * τ / ℏ) = (2 * E.im / ℏ) * τ by push_cast; ring]
  have hd : HasDerivAt (fun τ ↦ Real.exp ((2 * E.im / ℏ) * τ) * ‖ψ x‖ ^ 2)
      ((2 * E.im / ℏ) * (Real.exp ((2 * E.im / ℏ) * t) * ‖ψ x‖ ^ 2)) t := by
    have h0 := (((hasDerivAt_id t).const_mul (2 * E.im / ℏ)).exp).mul_const (‖ψ x‖ ^ 2)
    refine h0.congr_deriv ?_
    simp only [id_eq]; ring
  rw [h1]
  convert hd using 2
  rw [norm_tdseWavefunction, mul_pow, ← Real.exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (E.im * t / ℏ) = (2 * E.im / ℏ) * t by push_cast; ring]

/-- Positivity of the outward boundary flux term for nontrivial resonant states (`0 < k.re`). -/
theorem siegert_boundary_flux_pos_of_resonant {ℏ m ℓ L : ℝ} {E k B C : ℂ} {ψ : ℝ → ℂ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (hL : ℓ ≤ L) (hk : 0 < k.re)
    (hsieg : HasSiegertBC ψ ℓ k B C) (hne : B ≠ 0 ∨ C ≠ 0) (t : ℝ) :
    0 < (ℏ * k.re / m) * (‖tdseWavefunction ℏ E ψ L t‖ ^ 2 +
      ‖tdseWavefunction ℏ E ψ (-L) t‖ ^ 2) := by
  have hspd : 0 < ℏ * k.re / m := div_pos (mul_pos hℏ hk) hm
  have hR_pos : ψ L ≠ 0 → 0 < ‖tdseWavefunction ℏ E ψ L t‖ ^ 2 := fun h ↦ by
    rw [norm_tdseWavefunction]
    exact sq_pos_of_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr h))
  have hL_pos : ψ (-L) ≠ 0 → 0 < ‖tdseWavefunction ℏ E ψ (-L) t‖ ^ 2 := fun h ↦ by
    rw [norm_tdseWavefunction]
    exact sq_pos_of_pos (mul_pos (Real.exp_pos _) (norm_pos_iff.mpr h))
  have hsum_pos : 0 < ‖tdseWavefunction ℏ E ψ L t‖ ^ 2 +
      ‖tdseWavefunction ℏ E ψ (-L) t‖ ^ 2 := by
    rcases hne with hB | hC
    · have hψL : ψ (-L) ≠ 0 := by
        rw [hasSiegertBC_left hsieg (by linarith)]
        exact mul_ne_zero hB (Complex.exp_ne_zero _)
      linarith [hL_pos hψL, sq_nonneg ‖tdseWavefunction ℏ E ψ L t‖]
    · have hψR : ψ L ≠ 0 := by
        rw [hasSiegertBC_right hsieg hL]
        exact mul_ne_zero hC (Complex.exp_ne_zero _)
      linarith [hR_pos hψR, sq_nonneg ‖tdseWavefunction ℏ E ψ (-L) t‖]
  exact mul_pos hspd hsum_pos

/-- Summary theorem contrasting fixed-box decay with expanding-box conservation for resonances. -/
theorem resonantState_fixedBox_decay_vs_expandingBox_const {ℏ m ℓ L₀ : ℝ} {V : ℝ → ℝ}
    {k B C : ℂ} {ψ ψ' ψ'' : ℝ → ℂ} {x₀ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 ≤ ℓ)
    (hL₀ : ℓ < L₀) (hk_re : 0 < k.re) (hk_im : k.im < 0)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m k) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hψ' : Continuous ψ') (hsieg : HasSiegertBC ψ ℓ k B C)
    (hx₀ : x₀ ∈ Ioo (-L₀) L₀) (hψ₀ : ψ x₀ ≠ 0) :
    0 < expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
        (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ) 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
            (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ) t =
          expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
            (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ) 0) ∧
      Tendsto (fun t ↦ ∫ x in (-L₀)..L₀,
        ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t‖ ^ 2) atTop (𝓝 0) := by
  refine ⟨?_, fun t ht ↦ expandingBoxNorm_tdse_const_of_re_nonneg hℏ hm hℓ hL₀.le hk_re.le
      hsol hψ' hsieg ht, ?_⟩
  · have hcont0 : Continuous fun x ↦
        tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x 0 := by
      simp only [tdseWavefunction_apply]
      exact continuous_const.mul hsol.continuous
    refine expandingBoxNorm_pos_of_continuous (t := 0) (x₀ := x₀)
      hcont0 (by simpa using hx₀) ?_
    rw [tdseWavefunction_apply]
    exact mul_ne_zero (Complex.exp_ne_zero _) hψ₀
  · exact fixedBoxNorm_tdse_tendsto_zero hℏ L₀ (resonantState_energy_im_neg hℏ hm hk_re hk_im) ψ

/-! ## Genuine compactly supported real-potential resonant witness (`Q4`) -/

private noncomputable def barrierBranchSqrt (w : ℂ) : ℂ :=
  ((w + Real.pi) ^ 2 + (10000 : ℂ)) ^ ((1 / 2 : ℂ))

private noncomputable def barrierResonantMap (w : ℂ) : ℂ :=
  (w - Complex.sin w) + ((w + Real.pi) * Complex.cos w) / (Complex.I * barrierBranchSqrt w)

private lemma re_cpow_half_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z ^ (1 / 2 : ℂ)).re := by
  have hz_ne : z ≠ 0 := fun h ↦ by simp [h] at hz
  have harg : |z.arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [Complex.cpow_def_of_ne_zero hz_ne, Complex.exp_re]
  have him : (Complex.log z * (1 / 2 : ℂ)).im = z.arg / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]
    ring
  rw [him]
  exact mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo
    ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos],
      by linarith [(abs_lt.mp harg).2, Real.pi_pos]⟩)

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  rw [← Complex.cpow_nat_mul]
  have h1 : ((2 : ℕ) : ℂ) * (1 / 2 : ℂ) = 1 := by norm_num
  rw [h1, Complex.cpow_one]

private lemma barrierRadicand_re_gt {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    10000 < ((w + Real.pi) ^ 2 + (10000 : ℂ)).re := by
  have hre := abs_le.mp ((Complex.abs_re_le_norm w).trans hw)
  have him := abs_le.mp ((Complex.abs_im_le_norm w).trans hw)
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hcalc : ((w + Real.pi) ^ 2 + (10000 : ℂ)).re =
      (w.re + Real.pi) ^ 2 - w.im ^ 2 + 10000 := by
    simp only [sq, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.re_ofNat, add_zero]
  nlinarith

private lemma barrierBranchSqrt_re_pos {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    0 < (barrierBranchSqrt w).re :=
  re_cpow_half_pos (lt_trans (by norm_num) (barrierRadicand_re_gt hw))

private lemma barrierBranchSqrt_ne_zero {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    barrierBranchSqrt w ≠ 0 := by
  intro h
  have hr := barrierBranchSqrt_re_pos hw
  simp [h] at hr

private lemma barrierBranchSqrt_norm_gt {w : ℂ} (hw : ‖w‖ ≤ 1 / 5) :
    100 < ‖barrierBranchSqrt w‖ := by
  have hsq : ‖barrierBranchSqrt w‖ ^ 2 = ‖(w + Real.pi) ^ 2 + (10000 : ℂ)‖ := by
    rw [← norm_pow, barrierBranchSqrt, cpow_half_sq]
  have hre : 10000 < ‖(w + Real.pi) ^ 2 + (10000 : ℂ)‖ :=
    (barrierRadicand_re_gt hw).trans_le (Complex.re_le_norm _)
  nlinarith [norm_nonneg (barrierBranchSqrt w)]

private lemma real_exp_tenth_le_two : Real.exp (1 / 10) ≤ 2 := by
  have h1 : Real.exp (1 / 10) * Real.exp (1 / 10) = Real.exp (1 / 5) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (1 / 5) ≤ Real.exp 1 := Real.exp_le_exp.mpr (by norm_num)
  have h3 : Real.exp 1 < 3 := Real.exp_one_lt_three
  nlinarith [Real.exp_pos (1 / 10)]

private lemma norm_ccos_le_two {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) : ‖Complex.cos w‖ ≤ 2 := by
  have hexp_bound : ∀ z : ℂ, ‖z‖ ≤ 1 / 10 → ‖Complex.exp z‖ ≤ 2 := fun z hz ↦ by
    rw [Complex.norm_exp]
    exact (Real.exp_le_exp.mpr ((le_abs_self z.re).trans
      ((Complex.abs_re_le_norm z).trans hz))).trans real_exp_tenth_le_two
  rw [Complex.cos]
  have h1 : ‖Complex.exp (w * Complex.I)‖ ≤ 2 := hexp_bound _ (by simpa using hw)
  have h2 : ‖Complex.exp (-w * Complex.I)‖ ≤ 2 := hexp_bound _ (by simpa using hw)
  calc ‖(Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)) / 2‖
      = ‖Complex.exp (w * Complex.I) + Complex.exp (-w * Complex.I)‖ / 2 := by
        rw [norm_div, Complex.norm_ofNat]
    _ ≤ (‖Complex.exp (w * Complex.I)‖ + ‖Complex.exp (-w * Complex.I)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (2 + 2) / 2 := by gcongr
    _ = 2 := by norm_num

private lemma norm_csin_le_fifth {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) : ‖Complex.sin w‖ ≤ 1 / 5 := by
  have hle := (convex_closedBall (0 : ℂ) (1 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.sin) (f' := Complex.cos)
    (fun z _ ↦ (Complex.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z hz ↦ norm_ccos_le_two (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
    (Metric.mem_closedBall_self (by norm_num))
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  simp only [Complex.sin_zero, sub_zero] at hle
  linarith

private lemma norm_one_sub_ccos_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    ‖1 - Complex.cos w‖ ≤ 1 / 50 := by
  have hle := (convex_closedBall (0 : ℂ) (1 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℂ ↦ 1 - Complex.cos z) (f' := Complex.sin)
    (fun z _ ↦ (((hasDerivAt_const z (1 : ℂ)).sub (Complex.hasDerivAt_cos z)).congr_deriv
      (by simp)).hasDerivWithinAt)
    (fun z hz ↦ norm_csin_le_fifth (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
    (Metric.mem_closedBall_self (by norm_num))
    (by simpa [Metric.mem_closedBall, dist_zero_right] using hw)
  simp only [Complex.cos_zero, sub_self, sub_zero] at hle
  linarith

private noncomputable def barrierResonantMapDeriv (w : ℂ) : ℂ :=
  (1 - Complex.cos w) +
    (Complex.cos w - (w + Real.pi) * Complex.sin w) / (Complex.I * barrierBranchSqrt w) -
    ((w + Real.pi) ^ 2 * Complex.cos w) / (Complex.I * (barrierBranchSqrt w) ^ 3)

private lemma hasDerivAt_barrierBranchSqrt {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    HasDerivAt barrierBranchSqrt ((w + Real.pi) / barrierBranchSqrt w) w := by
  have hw5 : ‖w‖ ≤ 1 / 5 := by linarith
  have hrad_re : 0 < ((w + Real.pi) ^ 2 + (10000 : ℂ)).re :=
    lt_trans (by norm_num) (barrierRadicand_re_gt hw5)
  have hslit : (w + Real.pi) ^ 2 + (10000 : ℂ) ∈ Complex.slitPlane := by
    rw [Complex.slitPlane_eq_union]; exact Or.inl hrad_re
  have hg : HasDerivAt (fun z : ℂ ↦ (z + Real.pi) ^ 2 + (10000 : ℂ))
      (2 * (w + Real.pi)) w := by
    have h1 : HasDerivAt (fun z : ℂ ↦ z + Real.pi) 1 w :=
      (hasDerivAt_id w).add_const (Real.pi : ℂ)
    simpa using (h1.pow 2).add_const (10000 : ℂ)
  have hs := hg.cpow_const (c := (1 / 2 : ℂ)) hslit
  refine hs.congr_deriv ?_
  have hneg : ((w + Real.pi) ^ 2 + (10000 : ℂ)) ^ ((1 / 2 : ℂ) - 1) =
      (barrierBranchSqrt w)⁻¹ := by
    rw [show (1 / 2 : ℂ) - 1 = -(1 / 2 : ℂ) by norm_num, Complex.cpow_neg, barrierBranchSqrt]
  rw [hneg]
  have hsne := barrierBranchSqrt_ne_zero hw5
  field_simp [hsne]

private lemma hasDerivAt_barrierResonantMap {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    HasDerivAt barrierResonantMap (barrierResonantMapDeriv w) w := by
  have hw5 : ‖w‖ ≤ 1 / 5 := by linarith
  have hsne : barrierBranchSqrt w ≠ 0 := barrierBranchSqrt_ne_zero hw5
  have hd1 : HasDerivAt (fun z : ℂ ↦ z - Complex.sin z) (1 - Complex.cos w) w :=
    (hasDerivAt_id w).sub (Complex.hasDerivAt_sin w)
  have hd_num : HasDerivAt (fun z : ℂ ↦ (z + Real.pi) * Complex.cos z)
      (Complex.cos w - (w + Real.pi) * Complex.sin w) w := by
    have ha : HasDerivAt (fun z : ℂ ↦ z + Real.pi) 1 w :=
      (hasDerivAt_id w).add_const (Real.pi : ℂ)
    exact (ha.mul (Complex.hasDerivAt_cos w)).congr_deriv (by ring)
  have hd_den : HasDerivAt (fun z : ℂ ↦ Complex.I * barrierBranchSqrt z)
      (Complex.I * ((w + Real.pi) / barrierBranchSqrt w)) w :=
    (hasDerivAt_barrierBranchSqrt hw).const_mul Complex.I
  have hd2 := hd_num.div hd_den (mul_ne_zero Complex.I_ne_zero hsne)
  refine (hd1.add hd2).congr_deriv ?_
  rw [barrierResonantMapDeriv]
  field_simp [Complex.I_ne_zero, hsne]
  ring

private lemma norm_barrierResonantMapDeriv_le {w : ℂ} (hw : ‖w‖ ≤ 1 / 10) :
    ‖barrierResonantMapDeriv w‖ ≤ 1 / 4 := by
  have hw5 : ‖w‖ ≤ 1 / 5 := by linarith
  have hs_gt : 100 < ‖barrierBranchSqrt w‖ := barrierBranchSqrt_norm_gt hw5
  have hs_pos : 0 < ‖barrierBranchSqrt w‖ := by linarith
  have hw_pi : ‖w + Real.pi‖ ≤ 5 := by
    have := norm_add_le w (Real.pi : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le] at this
    linarith [Real.pi_lt_four]
  have hcos : ‖Complex.cos w‖ ≤ 2 := norm_ccos_le_two hw
  have hsin : ‖Complex.sin w‖ ≤ 1 / 5 := norm_csin_le_fifth hw
  have h1c : ‖1 - Complex.cos w‖ ≤ 1 / 50 := norm_one_sub_ccos_le hw
  have hnum1 : ‖Complex.cos w - (w + Real.pi) * Complex.sin w‖ ≤ 3 := by
    have := norm_sub_le (Complex.cos w) ((w + Real.pi) * Complex.sin w)
    rw [norm_mul] at this
    nlinarith [norm_nonneg (w + Real.pi), norm_nonneg (Complex.sin w)]
  have hterm1 : ‖(Complex.cos w - (w + Real.pi) * Complex.sin w) /
      (Complex.I * barrierBranchSqrt w)‖ ≤ 3 / 100 := by
    rw [norm_div, norm_mul, Complex.norm_I, one_mul]
    exact (div_le_div_of_nonneg_right hnum1 hs_pos.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs_gt.le)
  have hnum2 : ‖(w + Real.pi) ^ 2 * Complex.cos w‖ ≤ 50 := by
    rw [norm_mul, norm_pow]; nlinarith [norm_nonneg (w + Real.pi), norm_nonneg (Complex.cos w)]
  have hs3_gt : 1000000 < ‖barrierBranchSqrt w‖ ^ 3 := by
    have : (100 : ℝ) ^ 3 < ‖barrierBranchSqrt w‖ ^ 3 := by gcongr
    linarith
  have hterm2 : ‖((w + Real.pi) ^ 2 * Complex.cos w) /
      (Complex.I * (barrierBranchSqrt w) ^ 3)‖ ≤ 50 / 1000000 := by
    rw [norm_div, show ‖Complex.I * (barrierBranchSqrt w) ^ 3‖ =
      ‖barrierBranchSqrt w‖ ^ 3 by rw [norm_mul, Complex.norm_I, one_mul, norm_pow]]
    exact (div_le_div_of_nonneg_right hnum2 (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs3_gt.le)
  have htri1 := norm_sub_le (1 - Complex.cos w + (Complex.cos w - (w + Real.pi) * Complex.sin w) /
    (Complex.I * barrierBranchSqrt w)) (((w + Real.pi) ^ 2 * Complex.cos w) /
    (Complex.I * (barrierBranchSqrt w) ^ 3))
  have htri2 := norm_add_le (1 - Complex.cos w)
    ((Complex.cos w - (w + Real.pi) * Complex.sin w) / (Complex.I * barrierBranchSqrt w))
  rw [barrierResonantMapDeriv]; linarith

private lemma barrierResonantMap_zero_eq :
    barrierResonantMap 0 =
      -Complex.I * ((Real.pi / (Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
  have hR : 0 ≤ Real.pi ^ 2 + 10000 := by positivity
  have hs0 : barrierBranchSqrt 0 = (((Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [barrierBranchSqrt, zero_add, Complex.ofReal_cpow hR]
    push_cast; rfl
  rw [barrierResonantMap, hs0]
  simp only [zero_sub, Complex.sin_zero, neg_zero, zero_add, Complex.cos_zero, mul_one]
  have hr_pos : 0 < (Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) := by positivity
  have hrc : (((Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hr_pos.ne'
  rw [Complex.ofReal_div, div_eq_iff (mul_ne_zero Complex.I_ne_zero hrc)]
  calc (Real.pi : ℂ)
      = -(Complex.I ^ 2) * (Real.pi : ℂ) := by rw [Complex.I_sq]; ring
    _ = -Complex.I * ((Real.pi : ℂ) / (((Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) *
          (Complex.I * (((Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
        field_simp [hrc]

private lemma norm_barrierResonantMap_zero_lt : ‖barrierResonantMap 0‖ < 1 / 25 := by
  have hs_gt : 100 < ‖barrierBranchSqrt 0‖ := barrierBranchSqrt_norm_gt (by norm_num)
  have hR : 0 ≤ Real.pi ^ 2 + 10000 := by positivity
  have hs0 : barrierBranchSqrt 0 = (((Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [barrierBranchSqrt, zero_add, Complex.ofReal_cpow hR]
    push_cast; rfl
  have hr_gt : 100 < (Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) := by
    rw [hs0, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hs_gt
    exact hs_gt
  rw [barrierResonantMap_zero_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc Real.pi / (Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ)
      < 4 / (Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ) :=
        div_lt_div_of_pos_right Real.pi_lt_four (by positivity)
    _ < 4 / 100 := div_lt_div_of_pos_left (by norm_num) (by norm_num) hr_gt
    _ = 1 / 25 := by norm_num

private lemma barrier_sin_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) :
    Complex.sin z ≠ 0 := by
  intro hsin
  rw [Complex.sin] at hsin
  have hsub : Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) = 0 := by
    have hmul := congrArg (2 * Complex.I * ·) hsin
    simp only [mul_zero] at hmul
    have hdiv : (2 * Complex.I : ℂ) *
        ((Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) * Complex.I / 2) =
        Complex.exp (z * Complex.I) - Complex.exp (-z * Complex.I) := by
      linear_combination (Complex.exp (-z * Complex.I) - Complex.exp (z * Complex.I)) *
        Complex.I_sq
    rw [hdiv] at hmul
    exact hmul
  have heq : Complex.exp (z * Complex.I) = Complex.exp (-z * Complex.I) := sub_eq_zero.mp hsub
  have hnorm := congrArg norm heq
  rw [Complex.norm_exp, Complex.norm_exp] at hnorm
  have hinj := Real.exp_injective hnorm
  have hre1 : (z * Complex.I).re = -z.im := by simp [Complex.mul_re]
  have hre2 : (-z * Complex.I).re = z.im := by simp [Complex.mul_re]
  rw [hre1, hre2] at hinj
  exact hz (by linarith)

private noncomputable def pw3Barrier (fL fM fR : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < -1 then fL x else if x ≤ 1 then fM x else fR x

private lemma pw3Barrier_left {fL fM fR : ℝ → ℂ} (h1 : fL (-1) = fM (-1))
    {x : ℝ} (hx : x ≤ -1) : pw3Barrier fL fM fR x = fL x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [pw3Barrier, hlt]
  · simp [pw3Barrier, h1]

private lemma pw3Barrier_mid {fL fM fR : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    pw3Barrier fL fM fR x = fM x := by
  simp [pw3Barrier, not_lt.mpr hx.1, hx.2]

private lemma pw3Barrier_right {fL fM fR : ℝ → ℂ} (h2 : fM 1 = fR 1)
    {x : ℝ} (hx : 1 ≤ x) : pw3Barrier fL fM fR x = fR x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [pw3Barrier, show ¬ x < -1 by linarith, show ¬ x ≤ 1 by linarith]
  · simp [pw3Barrier, show ¬ (1 : ℝ) < -1 by norm_num, h2]

private lemma pw3Barrier_continuous {fL fM fR : ℝ → ℂ}
    (hL : Continuous fL) (hM : Continuous fM) (hR : Continuous fR)
    (h1 : fL (-1) = fM (-1)) (h2 : fM 1 = fR 1) : Continuous (pw3Barrier fL fM fR) := by
  have hCL : ContinuousOn (pw3Barrier fL fM fR) (Iic (-1)) :=
    hL.continuousOn.congr fun _ hx ↦ pw3Barrier_left h1 hx
  have hCM : ContinuousOn (pw3Barrier fL fM fR) (Icc (-1) 1) :=
    hM.continuousOn.congr fun _ hx ↦ pw3Barrier_mid hx
  have hCR : ContinuousOn (pw3Barrier fL fM fR) (Ici 1) :=
    hR.continuousOn.congr fun _ hx ↦ pw3Barrier_right h2 hx
  have hU := hCL.union_of_isClosed (hCM.union_of_isClosed hCR isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  rw [show Iic (-1 : ℝ) ∪ (Icc (-1) 1 ∪ Ici 1) = univ by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    exact (le_total x (-1)).elim Or.inl fun h ↦
      (le_total x 1).elim (fun h' ↦ Or.inr (Or.inl ⟨h, h'⟩)) (Or.inr ∘ Or.inr)] at hU
  exact continuousOn_univ.mp hU

private lemma pw3Barrier_hasDerivAt {fL fM fR gL gM gR : ℝ → ℂ}
    (hL : ∀ x, HasDerivAt fL (gL x) x) (hM : ∀ x, HasDerivAt fM (gM x) x)
    (hR : ∀ x, HasDerivAt fR (gR x) x) (hv1 : fL (-1) = fM (-1)) (hv2 : fM 1 = fR 1)
    (hd1 : gL (-1) = gM (-1)) (hd2 : gM 1 = gR 1) :
    ∀ x, HasDerivAt (pw3Barrier fL fM fR) (pw3Barrier gL gM gR x) x := fun x ↦ by
  rcases lt_trichotomy x (-1) with hx1 | hx1 | hx2
  · exact ((hL x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx1)
      fun y hy ↦ pw3Barrier_left hv1 hy.le)).congr_deriv (pw3Barrier_left hd1 hx1.le).symm
  · rw [hx1]
    have hIic : HasDerivWithinAt (pw3Barrier fL fM fR)
        (pw3Barrier gL gM gR (-1)) (Iic (-1)) (-1) := by
      rw [pw3Barrier_left hd1 le_rfl]
      exact (hL (-1)).hasDerivWithinAt.congr (fun _ hy ↦ pw3Barrier_left hv1 hy)
        (pw3Barrier_left hv1 le_rfl)
    have hIci : HasDerivWithinAt (pw3Barrier fL fM fR)
        (pw3Barrier gL gM gR (-1)) (Ici (-1)) (-1) := by
      rw [pw3Barrier_mid ⟨le_rfl, by norm_num⟩]
      refine (hM (-1)).hasDerivWithinAt.congr_of_eventuallyEq ?_
        (pw3Barrier_mid ⟨le_rfl, by norm_num⟩)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 1)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact pw3Barrier_mid ⟨hy2, hy1.le⟩
    have hU := hIic.union hIci; rw [Set.Iic_union_Ici] at hU; exact hasDerivWithinAt_univ.mp hU
  · rcases lt_trichotomy x 1 with hx3 | hx3 | hx4
    · exact ((hM x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx2, hx3⟩)
        fun y hy ↦ pw3Barrier_mid ⟨hy.1.le, hy.2.le⟩)).congr_deriv
        (pw3Barrier_mid ⟨hx2.le, hx3.le⟩).symm
    · rw [hx3]
      have hIic : HasDerivWithinAt (pw3Barrier fL fM fR)
          (pw3Barrier gL gM gR 1) (Iic 1) 1 := by
        rw [pw3Barrier_mid ⟨by norm_num, le_rfl⟩]
        refine (hM 1).hasDerivWithinAt.congr_of_eventuallyEq ?_
          (pw3Barrier_mid ⟨by norm_num, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 1)),
          self_mem_nhdsWithin] with y hy1 hy2
        exact pw3Barrier_mid ⟨hy1.le, hy2⟩
      have hIci : HasDerivWithinAt (pw3Barrier fL fM fR) (pw3Barrier gL gM gR 1) (Ici 1) 1 := by
        rw [pw3Barrier_right hd2 le_rfl]
        exact (hR 1).hasDerivWithinAt.congr (fun _ hy ↦ pw3Barrier_right hv2 hy)
          (pw3Barrier_right hv2 le_rfl)
      have hU := hIic.union hIci; rw [Set.Iic_union_Ici] at hU; exact hasDerivWithinAt_univ.mp hU
    · exact ((hR x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx4)
        fun y hy ↦ pw3Barrier_right hv2 hy.le)).congr_deriv (pw3Barrier_right hd2 hx4.le).symm

private lemma hasDerivAt_cexp_const_ofReal_local (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ))) (a * Complex.exp (a * (x : ℂ))) x := by
  simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a).cexp

private lemma hasDerivAt_csin_const_ofReal_local (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (a * (y : ℂ)))
      (a * Complex.cos (a * (x : ℂ))) x := by
  refine ((Complex.hasDerivAt_sin (a * (x : ℂ))).comp x
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a)).congr_deriv ?_
  simp [Complex.ofRealCLM_apply]; ring

private lemma hasDerivAt_ccos_const_ofReal_local (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (a * (y : ℂ)))
      (-a * Complex.sin (a * (x : ℂ))) x := by
  refine ((Complex.hasDerivAt_cos (a * (x : ℂ))).comp x
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a)).congr_deriv ?_
  simp [Complex.ofRealCLM_apply]; ring

/-- Existence of a genuine fourth-quadrant (`0 < k.re`, `k.im < 0`) resonant eigenstate for the
compactly supported square barrier `squareWellPotential (-10000) 1`. -/
theorem squareBarrier_exists_resonantState :
    ∃ (k k' B C : ℂ) (ψ ψ' ψ'' : ℝ → ℂ),
      0 < k.re ∧ k.im < 0 ∧
      0 < k'.re ∧ k'.im < 0 ∧
      k ^ 2 = k' ^ 2 + 10000 ∧
      k' * Complex.cos k' - Complex.I * k * Complex.sin k' = 0 ∧
      B = -C ∧ C ≠ 0 ∧ Continuous ψ' ∧
      HasSiegertBC ψ 1 k B C ∧
      IsSchrodingerSolOn 1 (1 / 2) (squareWellPotential (-10000) 1)
        (dispersionEnergy 1 (1 / 2) k) ψ ψ' ψ'' ({-1, 1}ᶜ) := by
  let S : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 10)
  have hLip : ∀ x ∈ S, ∀ y ∈ S,
      dist (barrierResonantMap x) (barrierResonantMap y) ≤ (1 / 4 : ℝ) * dist x y := by
    intro x hx y hy
    rw [dist_eq_norm, dist_eq_norm]
    exact (convex_closedBall (0 : ℂ) (1 / 10)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz ↦ (hasDerivAt_barrierResonantMap
        (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hz)).hasDerivWithinAt)
      (fun z hz ↦ norm_barrierResonantMapDeriv_le
        (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hz))
      hy hx
  have hMaps : MapsTo barrierResonantMap S S := by
    intro w hw
    have hw_norm : ‖w‖ ≤ 1 / 10 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw
    have h0 : (0 : ℂ) ∈ S := Metric.mem_closedBall_self (by norm_num)
    have hd := hLip w hw 0 h0
    rw [dist_eq_norm, dist_eq_norm, sub_zero] at hd
    rw [Metric.mem_closedBall, dist_zero_right]
    have hF0 := norm_barrierResonantMap_zero_lt
    have htri : ‖barrierResonantMap w‖ ≤
        ‖barrierResonantMap w - barrierResonantMap 0‖ + ‖barrierResonantMap 0‖ := by
      simpa using norm_add_le (barrierResonantMap w - barrierResonantMap 0) (barrierResonantMap 0)
    linarith
  have hContr :
      ContractingWith (Real.toNNReal (1 / 4)) (hMaps.restrict barrierResonantMap S S) := by
    refine ⟨?_, LipschitzWith.of_dist_le' fun x y ↦ ?_⟩
    · rw [Real.toNNReal_lt_iff_lt_coe (by norm_num)]; norm_num
    · exact hLip x.1 x.2 y.1 y.2
  obtain ⟨w, hw_mem, hw_fix, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hMaps hContr (Metric.mem_closedBall_self (by norm_num))
    (edist_ne_top 0 (barrierResonantMap 0))
  have hw_norm : ‖w‖ ≤ 1 / 10 := by simpa [S, Metric.mem_closedBall, dist_zero_right] using hw_mem
  have hw_eq : barrierResonantMap w = w := hw_fix
  have hw_F0 : ‖w - barrierResonantMap 0‖ ≤ (1 / 3) * ‖barrierResonantMap 0‖ := by
    have hd := hLip w hw_mem 0 (Metric.mem_closedBall_self (by norm_num))
    rw [hw_eq, dist_eq_norm, dist_eq_norm, sub_zero] at hd
    have htri : ‖w‖ ≤ ‖w - barrierResonantMap 0‖ + ‖barrierResonantMap 0‖ := by
      simpa using norm_add_le (w - barrierResonantMap 0) (barrierResonantMap 0)
    linarith
  have hw_im_neg : w.im < 0 := by
    have hF0_im : (barrierResonantMap 0).im =
        -(Real.pi / (Real.pi ^ 2 + 10000) ^ (1 / 2 : ℝ)) := by
      rw [barrierResonantMap_zero_eq]; simp [Complex.mul_im]
    have hF0_norm : ‖barrierResonantMap 0‖ = -(barrierResonantMap 0).im := by
      rw [hF0_im, barrierResonantMap_zero_eq, norm_mul, norm_neg, Complex.norm_I, one_mul,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      ring
    have hdiff : |(w - barrierResonantMap 0).im| ≤ (1 / 3) * ‖barrierResonantMap 0‖ :=
      (Complex.abs_im_le_norm _).trans hw_F0
    have him1 := (abs_le.mp hdiff).2
    have hF0_neg : (barrierResonantMap 0).im < 0 := by
      rw [hF0_im]; exact neg_lt_zero.mpr (div_pos Real.pi_pos (by positivity))
    rw [Complex.sub_im, hF0_norm] at him1
    linarith
  let k' : ℂ := w + Real.pi
  let k : ℂ := barrierBranchSqrt w
  have hk'_re : 0 < k'.re := by
    have hre := (abs_le.mp ((Complex.abs_re_le_norm w).trans hw_norm)).1
    have hpi : 3 < Real.pi := Real.pi_gt_three
    change 0 < (w + Real.pi).re
    simp only [Complex.add_re, Complex.ofReal_re]
    linarith
  have hk'_im : k'.im < 0 := by
    change (w + Real.pi).im < 0
    simpa using hw_im_neg
  have hk_re : 0 < k.re := barrierBranchSqrt_re_pos (by linarith)
  have hk_sq : k ^ 2 = k' ^ 2 + 10000 := cpow_half_sq _
  have hk_im : k.im < 0 := by
    have him_sq : (k ^ 2).im = (k' ^ 2 + 10000).im := congrArg Complex.im hk_sq
    simp only [sq, Complex.mul_im, Complex.add_im, Complex.im_ofNat, add_zero] at him_sq
    have hprod_neg : k.re * k.im < 0 := by nlinarith
    by_contra hle; push Not at hle
    exact (mul_nonneg hk_re.le hle).not_gt hprod_neg
  have hk_ne : k ≠ 0 := barrierBranchSqrt_ne_zero (by linarith)
  have hquant : k' * Complex.cos k' - Complex.I * k * Complex.sin k' = 0 := by
    have hsin_w : Complex.sin w = ((w + Real.pi) * Complex.cos w) / (Complex.I * k) := by
      have h0 : (w - Complex.sin w) + ((w + Real.pi) * Complex.cos w) / (Complex.I * k) = w :=
        hw_eq
      linear_combination -h0
    have hIk_ne : Complex.I * k ≠ 0 := mul_ne_zero Complex.I_ne_zero hk_ne
    have hcross : Complex.I * k * Complex.sin w = k' * Complex.cos w := by
      rw [hsin_w]; field_simp [hIk_ne]; dsimp only [k']; ring
    have hcos_k' : Complex.cos k' = -Complex.cos w := by
      simp [k', Complex.cos_add]
    have hsin_k' : Complex.sin k' = -Complex.sin w := by
      simp [k', Complex.sin_add]
    rw [hcos_k', hsin_k']
    linear_combination hcross
  let C : ℂ := Complex.sin k' * Complex.exp (-Complex.I * k)
  let B : ℂ := -C
  have hsin_k'_ne : Complex.sin k' ≠ 0 := by
    rw [show Complex.sin k' = -Complex.sin w by simp [k', Complex.sin_add]]
    exact neg_ne_zero.mpr (barrier_sin_ne_zero_of_im_ne_zero hw_im_neg.ne)
  have hC_ne : C ≠ 0 := mul_ne_zero hsin_k'_ne (Complex.exp_ne_zero _)
  let fL : ℝ → ℂ := fun x ↦ B * Complex.exp (-Complex.I * k * (x : ℂ))
  let fM : ℝ → ℂ := fun x ↦ Complex.sin (k' * (x : ℂ))
  let fR : ℝ → ℂ := fun x ↦ C * Complex.exp (Complex.I * k * (x : ℂ))
  let gL : ℝ → ℂ := fun x ↦ -B * (Complex.I * k) * Complex.exp (-Complex.I * k * (x : ℂ))
  let gM : ℝ → ℂ := fun x ↦ k' * Complex.cos (k' * (x : ℂ))
  let gR : ℝ → ℂ := fun x ↦ C * (Complex.I * k) * Complex.exp (Complex.I * k * (x : ℂ))
  let hL2 : ℝ → ℂ := fun x ↦ -(k ^ 2) * B * Complex.exp (-Complex.I * k * (x : ℂ))
  let hM2 : ℝ → ℂ := fun x ↦ -(k' ^ 2) * Complex.sin (k' * (x : ℂ))
  let hR2 : ℝ → ℂ := fun x ↦ -(k ^ 2) * C * Complex.exp (Complex.I * k * (x : ℂ))
  have hexp_cancel : Complex.exp (-Complex.I * k) * Complex.exp (Complex.I * k) = 1 := by
    rw [← Complex.exp_add, show -Complex.I * k + Complex.I * k = 0 by ring, Complex.exp_zero]
  have hv1 : fL (-1) = fM (-1) := by
    dsimp only [fL, fM, B, C]
    rw [show -Complex.I * k * ((-1 : ℝ) : ℂ) = Complex.I * k by push_cast; ring,
      show k' * ((-1 : ℝ) : ℂ) = -k' by push_cast; ring, Complex.sin_neg]
    linear_combination -Complex.sin k' * hexp_cancel
  have hv2 : fM 1 = fR 1 := by
    dsimp only [fM, fR, C]
    simp only [Complex.ofReal_one, mul_one]
    linear_combination -Complex.sin k' * hexp_cancel
  have hd1 : gL (-1) = gM (-1) := by
    dsimp only [gL, gM, B, C]
    rw [show -Complex.I * k * ((-1 : ℝ) : ℂ) = Complex.I * k by push_cast; ring,
      show k' * ((-1 : ℝ) : ℂ) = -k' by push_cast; ring, Complex.cos_neg]
    linear_combination (Complex.I * k * Complex.sin k') * hexp_cancel - hquant
  have hd2 : gM 1 = gR 1 := by
    dsimp only [gM, gR, C]
    simp only [Complex.ofReal_one, mul_one]
    linear_combination -(Complex.I * k * Complex.sin k') * hexp_cancel + hquant
  have hfL : ∀ x, HasDerivAt fL (gL x) x := fun x ↦ by
    convert (hasDerivAt_cexp_const_ofReal_local (-Complex.I * k) x).const_mul B using 1; ring
  have hfM : ∀ x, HasDerivAt fM (gM x) x := fun x ↦ hasDerivAt_csin_const_ofReal_local k' x
  have hfR : ∀ x, HasDerivAt fR (gR x) x := fun x ↦ by
    convert (hasDerivAt_cexp_const_ofReal_local (Complex.I * k) x).const_mul C using 1; ring
  have hderiv2 : ∀ x ∈ ({-1, 1}ᶜ : Set ℝ),
      HasDerivAt (pw3Barrier gL gM gR) (pw3Barrier hL2 hM2 hR2 x) x := fun x hx ↦ by
    have hx_ne : x ≠ -1 ∧ x ≠ 1 := by simpa using hx
    rcases lt_or_gt_of_ne hx_ne.1 with hx1 | hx2
    · have hgL : HasDerivAt gL (hL2 x) x := by
        have h' := (hasDerivAt_cexp_const_ofReal_local (-Complex.I * k) x).const_mul
          (-B * (Complex.I * k))
        refine h'.congr_deriv ?_
        dsimp only [hL2]
        linear_combination (B * k ^ 2 * Complex.exp (-Complex.I * k * (x : ℂ))) * Complex.I_sq
      exact (hgL.congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx1)
        fun y hy ↦ pw3Barrier_left hd1 hy.le)).congr_deriv (by simp [pw3Barrier, hx1])
    · rcases lt_or_gt_of_ne hx_ne.2 with hx3 | hx4
      · have hgM : HasDerivAt gM (hM2 x) x := by
          convert (hasDerivAt_ccos_const_ofReal_local k' x).const_mul k' using 1; ring
        exact (hgM.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx2, hx3⟩)
          fun y hy ↦ pw3Barrier_mid ⟨hy.1.le, hy.2.le⟩)).congr_deriv
          (by simp [pw3Barrier, not_lt.mpr hx2.le, hx3.le])
      · have hgR : HasDerivAt gR (hR2 x) x := by
          have h' := (hasDerivAt_cexp_const_ofReal_local (Complex.I * k) x).const_mul
            (C * (Complex.I * k))
          refine h'.congr_deriv ?_
          dsimp only [hR2]
          linear_combination (C * k ^ 2 * Complex.exp (Complex.I * k * (x : ℂ))) * Complex.I_sq
        exact (hgR.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx4)
          fun y hy ↦ pw3Barrier_right hd2 hy.le)).congr_deriv
          (by simp [pw3Barrier, show ¬ x < -1 by linarith, show ¬ x ≤ 1 by linarith])
  have hsieg : HasSiegertBC (pw3Barrier fL fM fR) 1 k B C := by
    rw [hasSiegertBC_iff]
    exact ⟨fun x hx ↦ pw3Barrier_left hv1 hx, fun x hx ↦ pw3Barrier_right hv2 hx⟩
  have heq_schr : ∀ x ∈ ({-1, 1}ᶜ : Set ℝ),
      -(((1 : ℝ) : ℂ) ^ 2 / (2 * ((1 / 2 : ℝ) : ℂ))) * pw3Barrier hL2 hM2 hR2 x +
        (squareWellPotential (-10000) 1 x : ℂ) * pw3Barrier fL fM fR x =
      dispersionEnergy 1 (1 / 2) k * pw3Barrier fL fM fR x := fun x hx ↦ by
    have hx_ne : x ≠ -1 ∧ x ≠ 1 := by simpa using hx
    have hcoeff : -(((1 : ℝ) : ℂ) ^ 2 / (2 * ((1 / 2 : ℝ) : ℂ))) = -1 := by norm_num
    have hE : dispersionEnergy 1 (1 / 2) k = k ^ 2 := by
      rw [dispersionEnergy_def]; push_cast; norm_num
    rw [hcoeff, hE]
    rcases lt_or_gt_of_ne hx_ne.1 with hx1 | hx2
    · have hV0 := squareWellPotential_of_lt_abs (V₀ := -10000) (ℓ := 1)
        (lt_abs.mpr (Or.inr (by linarith)))
      simp only [pw3Barrier, fL, hL2, hx1, ↓reduceIte, hV0, Complex.ofReal_zero, zero_mul,
        add_zero]; ring
    · rcases lt_or_gt_of_ne hx_ne.2 with hx3 | hx4
      · have hV0 := squareWellPotential_of_abs_le (V₀ := -10000) (ℓ := 1)
          (abs_le.mpr ⟨hx2.le, hx3.le⟩)
        simp only [pw3Barrier, fM, hM2, not_lt.mpr hx2.le, hx3.le, ↓reduceIte, hV0]
        push_cast; rw [hk_sq]; ring
      · have hV0 := squareWellPotential_of_lt_abs (V₀ := -10000) (ℓ := 1)
          (lt_abs.mpr (Or.inl hx4))
        simp only [pw3Barrier, fR, hR2, show ¬ x < -1 by linarith, show ¬ x ≤ 1 by linarith,
          ↓reduceIte, hV0, Complex.ofReal_zero, zero_mul, add_zero]
        ring
  exact ⟨k, k', B, C, pw3Barrier fL fM fR, pw3Barrier gL gM gR, pw3Barrier hL2 hM2 hR2,
    hk_re, hk_im, hk'_re, hk'_im, hk_sq, hquant, rfl, hC_ne,
    pw3Barrier_continuous (by fun_prop) (by fun_prop) (by fun_prop) hd1 hd2,
    hsieg, (isSchrodingerSolOn_iff _ _ _ _ _ _ _ _).mpr
      ⟨pw3Barrier_hasDerivAt hfL hfM hfR hv1 hv2 hd1 hd2, hderiv2, heq_schr⟩⟩

/-- Joint non-vacuity witness: the square-barrier resonant eigenstate has `0 < k.re`, `k.im < 0`,
`(dispersionEnergy 1 (1 / 2) k).im < 0`, strictly positive constant expanding-box norm for all
`t ≥ 0`, and fixed-box norm decaying to `0` as `t → +∞`. -/
theorem squareBarrier_resonant_expandingBoxNorm_const_and_fixedBox_decay :
    ∃ (k B C : ℂ) (ψ ψ' ψ'' : ℝ → ℂ),
      0 < k.re ∧ k.im < 0 ∧
      (dispersionEnergy 1 (1 / 2) k).im < 0 ∧
      B ≠ 0 ∧ C ≠ 0 ∧ Continuous ψ' ∧ HasSiegertBC ψ 1 k B C ∧
      IsSchrodingerSolOn 1 (1 / 2) (squareWellPotential (-10000) 1)
        (dispersionEnergy 1 (1 / 2) k) ψ ψ' ψ'' ({-1, 1}ᶜ) ∧
      0 < expandingBoxNorm (expandingHalfLength 1 (1 / 2) 2 k)
        (tdseWavefunction 1 (dispersionEnergy 1 (1 / 2) k) ψ) 0 ∧
      (∀ t : ℝ, 0 ≤ t →
        expandingBoxNorm (expandingHalfLength 1 (1 / 2) 2 k)
            (tdseWavefunction 1 (dispersionEnergy 1 (1 / 2) k) ψ) t =
          expandingBoxNorm (expandingHalfLength 1 (1 / 2) 2 k)
            (tdseWavefunction 1 (dispersionEnergy 1 (1 / 2) k) ψ) 0) ∧
      Tendsto (fun t ↦ ∫ x in (-2 : ℝ)..2,
        ‖tdseWavefunction 1 (dispersionEnergy 1 (1 / 2) k) ψ x t‖ ^ 2) atTop (𝓝 0) := by
  obtain ⟨k, k', B, C, ψ, ψ', ψ'', hk_re, hk_im, _, _, _, _, hB, hC, hcont, hsieg, hsol⟩ :=
    squareBarrier_exists_resonantState
  have hB_ne : B ≠ 0 := by rw [hB]; exact neg_ne_zero.mpr hC
  have hE_im : (dispersionEnergy 1 (1 / 2) k).im < 0 :=
    resonantState_energy_im_neg (by norm_num) (by norm_num) hk_re hk_im
  have hψ1 : ψ 1 ≠ 0 := by
    rw [hasSiegertBC_right hsieg le_rfl]
    exact mul_ne_zero hC (Complex.exp_ne_zero _)
  obtain ⟨hpos, hconst, hdecay⟩ :=
    resonantState_fixedBox_decay_vs_expandingBox_const (ℏ := 1) (m := 1 / 2) (ℓ := 1) (L₀ := 2)
      (x₀ := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hk_re hk_im hsol hcont hsieg (by constructor <;> norm_num) hψ1
  exact ⟨k, B, C, ψ, ψ', ψ'', hk_re, hk_im, hE_im, hB_ne, hC, hcont, hsieg, hsol,
    hpos, hconst, hdecay⟩

/-! ## Section 2.6: Static-box norm divergence and exterior-lead transfer -/

/-- For any Siegert state with `k.im < 0` and nontrivial exterior amplitude (`B ≠ 0 ∨ C ≠ 0`),
the static-box norm `∫_{-L}^L ‖ψ(x)‖^2 dx` diverges to `+∞` as `L → +∞`. -/
theorem siegert_staticBoxNorm_tendsto_atTop {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hk : k.im < 0) (hsieg : HasSiegertBC ψ ℓ k B C) (hcont : Continuous ψ)
    (hne : B ≠ 0 ∨ C ≠ 0) :
    Tendsto (fun L : ℝ ↦ ∫ x in (-L)..L, ‖ψ x‖ ^ 2) atTop atTop := by
  let M : ℝ := max ℓ 0
  have hf_int : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ ‖ψ x‖ ^ 2) volume a b := fun a b ↦
    (hcont.norm.pow 2).intervalIntegrable a b
  rcases hne with hB | hC
  · have hslope : 0 < ‖B‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hB)
    have hlow : ∀ᶠ L in atTop, ‖B‖ ^ 2 * (L - M) ≤ ∫ x in (-L)..L, ‖ψ x‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop M] with L hL
      have hM0 : 0 ≤ M := le_max_right ℓ 0
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hf_int (-L) (-M))
        (hf_int (-M) L)
      have hnonneg : 0 ≤ ∫ x in (-M)..L, ‖ψ x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      have hsub : ∫ x in (-L)..(-M), (‖B‖ ^ 2 : ℝ) ≤ ∫ x in (-L)..(-M), ‖ψ x‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) (intervalIntegrable_const)
          (hf_int (-L) (-M)) fun x hx ↦ ?_
        have hxℓ : x ≤ -ℓ := hx.2.trans (neg_le_neg (le_max_left ℓ 0))
        have hx0 : x ≤ 0 := hx.2.trans (neg_nonpos.mpr hM0)
        rw [norm_of_hasSiegertBC_left hsieg hxℓ, mul_pow, ← Real.exp_nat_mul]
        have hexp : 1 ≤ Real.exp (((2 : ℕ) : ℝ) * (k.im * x)) :=
          Real.one_le_exp (mul_nonneg (by norm_num) (mul_nonneg_of_nonpos_of_nonpos hk.le hx0))
        simpa using mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖B‖)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
      linarith
    exact tendsto_atTop_mono' atTop hlow
      (((tendsto_atTop_add_const_right atTop (-M) tendsto_id).const_mul_atTop hslope).congr
        fun x ↦ by dsimp; ring)
  · have hslope : 0 < ‖C‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hC)
    have hlow : ∀ᶠ L in atTop, ‖C‖ ^ 2 * (L - M) ≤ ∫ x in (-L)..L, ‖ψ x‖ ^ 2 := by
      filter_upwards [eventually_ge_atTop M] with L hL
      have hM0 : 0 ≤ M := le_max_right ℓ 0
      have hsplit1 := intervalIntegral.integral_add_adjacent_intervals (hf_int (-L) M)
        (hf_int M L)
      have hnonneg : 0 ≤ ∫ x in (-L)..M, ‖ψ x‖ ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _
      have hsub : ∫ x in M..L, (‖C‖ ^ 2 : ℝ) ≤ ∫ x in M..L, ‖ψ x‖ ^ 2 := by
        refine intervalIntegral.integral_mono_on hL (intervalIntegrable_const)
          (hf_int M L) fun x hx ↦ ?_
        have hxℓ : ℓ ≤ x := (le_max_left ℓ 0).trans hx.1
        have hx0 : 0 ≤ x := hM0.trans hx.1
        rw [norm_of_hasSiegertBC_right hsieg hxℓ, mul_pow, ← Real.exp_nat_mul]
        have hexp : 1 ≤ Real.exp (((2 : ℕ) : ℝ) * (-k.im * x)) :=
          Real.one_le_exp (mul_nonneg (by norm_num) (mul_nonneg (neg_nonneg.mpr hk.le) hx0))
        simpa using mul_le_mul_of_nonneg_left hexp (sq_nonneg ‖C‖)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
      linarith
    exact tendsto_atTop_mono' atTop hlow
      (((tendsto_atTop_add_const_right atTop (-M) tendsto_id).const_mul_atTop hslope).congr
        fun x ↦ by dsimp; ring)

/-- Fixed-time corollary of `siegert_staticBoxNorm_tendsto_atTop` for the TDSE wavefunction
`Ψ(x, t) = exp(-i E t / ℏ) ψ(x)`. -/
theorem siegert_tdse_staticBoxNorm_tendsto_atTop (ℏ : ℝ) (E : ℂ) {ψ : ℝ → ℂ} {ℓ : ℝ}
    {k B C : ℂ} (hk : k.im < 0) (hsieg : HasSiegertBC ψ ℓ k B C) (hcont : Continuous ψ)
    (hne : B ≠ 0 ∨ C ≠ 0) (t : ℝ) :
    Tendsto (fun L : ℝ ↦ ∫ x in (-L)..L, ‖tdseWavefunction ℏ E ψ x t‖ ^ 2) atTop atTop := by
  have heq : (fun L : ℝ ↦ ∫ x in (-L)..L, ‖tdseWavefunction ℏ E ψ x t‖ ^ 2) =
      fun L : ℝ ↦ Real.exp (2 * E.im * t / ℏ) * ∫ x in (-L)..L, ‖ψ x‖ ^ 2 := by
    ext L; exact fixedBoxNorm_tdse_eq ℏ L E ψ t
  rw [heq]
  exact (siegert_staticBoxNorm_tendsto_atTop hk hsieg hcont hne).const_mul_atTop
    (Real.exp_pos _)

/-- Exterior-lead probability transfer: for a resonant eigenstate (`0 < k.re`, `k.im < 0`), the norm
inside the scattering region `[-ℓ, ℓ]` decays to `0` as `t → +∞`, while the norm in the expanding
exterior leads `[-L(t), -ℓ] ∪ [ℓ, L(t)]` equals `N(t) - ∫_{-ℓ}^ℓ ‖Ψ‖^2` and converges to the
conserved initial norm `N(0)`. -/
theorem resonantState_exteriorLeadNorm_tendsto_init {ℏ m ℓ L₀ : ℝ} {V : ℝ → ℝ}
    {k B C : ℂ} {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 ≤ ℓ) (hL₀ : ℓ ≤ L₀)
    (hk_re : 0 < k.re) (hk_im : k.im < 0)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m k) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hψ' : Continuous ψ') (hsieg : HasSiegertBC ψ ℓ k B C) :
    Tendsto (fun t ↦ ∫ x in (-ℓ)..ℓ,
        ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t‖ ^ 2) atTop (𝓝 0) ∧
    (∀ t : ℝ, 0 ≤ t →
      (∫ x in (-expandingHalfLength ℏ m L₀ k t)..(-ℓ),
          ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t‖ ^ 2) +
        (∫ x in ℓ..(expandingHalfLength ℏ m L₀ k t),
          ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t‖ ^ 2) =
        expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
            (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ) t -
          ∫ x in (-ℓ)..ℓ, ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t‖ ^ 2) ∧
    Tendsto (fun t ↦
      (∫ x in (-expandingHalfLength ℏ m L₀ k t)..(-ℓ),
          ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t‖ ^ 2) +
        (∫ x in ℓ..(expandingHalfLength ℏ m L₀ k t),
          ‖tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ x t‖ ^ 2))
      atTop (𝓝 (expandingBoxNorm (expandingHalfLength ℏ m L₀ k)
        (tdseWavefunction ℏ (dispersionEnergy ℏ m k) ψ) 0)) := by
  set E := dispersionEnergy ℏ m k
  set Ψ := tdseWavefunction ℏ E ψ
  set L := expandingHalfLength ℏ m L₀ k
  have hE : E.im < 0 := resonantState_energy_im_neg hℏ hm hk_re hk_im
  have hdec : Tendsto (fun t ↦ ∫ x in (-ℓ)..ℓ, ‖Ψ x t‖ ^ 2) atTop (𝓝 0) :=
    fixedBoxNorm_tdse_tendsto_zero hℏ ℓ hE ψ
  have hpart : ∀ t : ℝ, (∫ x in (-L t)..(-ℓ), ‖Ψ x t‖ ^ 2) + (∫ x in ℓ..(L t), ‖Ψ x t‖ ^ 2) =
      expandingBoxNorm L Ψ t - ∫ x in (-ℓ)..ℓ, ‖Ψ x t‖ ^ 2 := fun t ↦ by
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ ‖Ψ x t‖ ^ 2) volume a b := fun a b ↦ by
      have hcont : Continuous (fun x ↦ ‖Ψ x t‖ ^ 2) := by
        simp only [Ψ, tdseWavefunction_apply]
        exact (continuous_const.mul hsol.continuous).norm.pow 2
      exact hcont.intervalIntegrable a b
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (-L t) (-ℓ)) (hint (-ℓ) ℓ)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (-L t) ℓ) (hint ℓ (L t))
    rw [expandingBoxNorm_apply]
    linarith
  have hev : (fun t ↦ (∫ x in (-L t)..(-ℓ), ‖Ψ x t‖ ^ 2) + (∫ x in ℓ..(L t), ‖Ψ x t‖ ^ 2)) =ᶠ[atTop]
      fun t ↦ expandingBoxNorm L Ψ 0 - ∫ x in (-ℓ)..ℓ, ‖Ψ x t‖ ^ 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hpart t, expandingBoxNorm_tdse_const_of_re_nonneg hℏ hm hℓ hL₀ hk_re.le hsol hψ' hsieg ht]
  have hlim : Tendsto (fun t ↦ expandingBoxNorm L Ψ 0 - ∫ x in (-ℓ)..ℓ, ‖Ψ x t‖ ^ 2)
      atTop (𝓝 (expandingBoxNorm L Ψ 0)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdec
  exact ⟨hdec, fun t _ ↦ hpart t, hlim.congr' hev.symm⟩

end Papers.arxiv_2106_15068
