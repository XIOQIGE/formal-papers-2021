module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shivani Sickotra, "Solitons: Kinks,
   Collisions and Breathers", arXiv:2103.12916 (v1), https://arxiv.org/abs/2103.12916. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2103_12916.Defs
public import Papers.arxiv_2103_12916.SingleKinks

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2103_12916.Basic
import TauCeti.Analysis.SpecialFunctions.Artanh
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Static Kink/Antikink Solutions and the Bogomol'nyi Argument

This module formalizes the static kink and antikink solutions of the Sine–Gordon and `φ⁴`
equations obtained by solving the separable first-order static ODEs, together with the
Bogomol'nyi energy splitting, Bogomol'nyi lower bound, saturation characterization, and
rest-mass integrals from *Solitons: Kinks, Collisions and Breathers* (`arXiv:2103.12916v1`).

## Main declarations

* `Papers.arxiv_2103_12916.sgPotential_eq_two_mul_sin_sq`,
  `Papers.arxiv_2103_12916.sqrt_two_mul_sgPotential_eq`,
  `Papers.arxiv_2103_12916.sqrt_two_mul_sgPotential_eq_of_mem_Icc`,
  `Papers.arxiv_2103_12916.hasDerivAt_log_tan_quarter`: trigonometric half-angle and
  separation-of-variables antiderivative identities for the Sine–Gordon potential.
* `Papers.arxiv_2103_12916.staticSGKink`, `Papers.arxiv_2103_12916.staticSGAntikink`,
  `Papers.arxiv_2103_12916.deriv_staticSGKink_eq`,
  `Papers.arxiv_2103_12916.deriv_staticSGAntikink_eq`,
  `Papers.arxiv_2103_12916.isKink_staticSGKink`,
  `Papers.arxiv_2103_12916.isAntikink_staticSGAntikink`,
  `Papers.arxiv_2103_12916.energyDensity_staticSGKink`,
  `Papers.arxiv_2103_12916.totalEnergy_staticSGKink`,
  `Papers.arxiv_2103_12916.totalEnergy_staticSGAntikink`: static Sine–Gordon kinks and
  antikinks with rest energy `8`.
* `Papers.arxiv_2103_12916.sqrt_two_mul_phi4Potential_eq`,
  `Papers.arxiv_2103_12916.sqrt_two_mul_phi4Potential_eq_of_mem_Icc`,
  `Papers.arxiv_2103_12916.hasDerivAt_artanh_of_mem_Ioo`,
  `Papers.arxiv_2103_12916.staticPhi4Kink`,
  `Papers.arxiv_2103_12916.staticPhi4Antikink`,
  `Papers.arxiv_2103_12916.deriv_staticPhi4Kink_eq`,
  `Papers.arxiv_2103_12916.deriv_staticPhi4Antikink_eq`,
  `Papers.arxiv_2103_12916.isKink_staticPhi4Kink`,
  `Papers.arxiv_2103_12916.isAntikink_staticPhi4Antikink`,
  `Papers.arxiv_2103_12916.energyDensity_staticPhi4Kink`,
  `Papers.arxiv_2103_12916.totalEnergy_staticPhi4Kink`,
  `Papers.arxiv_2103_12916.totalEnergy_staticPhi4Antikink`: static `φ⁴` kinks and antikinks
  with rest energy `4 / 3`.
* `Papers.arxiv_2103_12916.bogomolnyiSuperpotential`,
  `Papers.arxiv_2103_12916.hasDerivAt_bogomolnyiSuperpotential`,
  `Papers.arxiv_2103_12916.deriv_bogomolnyiSuperpotential_eq_zero_of_isVacuum`,
  `Papers.arxiv_2103_12916.half_deriv_bogomolnyiSuperpotential_sq`,
  `Papers.arxiv_2103_12916.strictMonoOn_bogomolnyiSuperpotential`: Bogomol'nyi superpotential
  `F(u) = ∫_{u₀}^u √(2 V(w)) dw`.
* `Papers.arxiv_2103_12916.totalEnergy_eq_bogomolnyi_kink_split`,
  `Papers.arxiv_2103_12916.bogomolnyi_kink_bound`,
  `Papers.arxiv_2103_12916.bogomolnyi_kink_eq_iff`,
  `Papers.arxiv_2103_12916.totalEnergy_eq_bogomolnyi_antikink_split`,
  `Papers.arxiv_2103_12916.bogomolnyi_antikink_bound`,
  `Papers.arxiv_2103_12916.bogomolnyi_antikink_eq_iff`,
  `Papers.arxiv_2103_12916.bogomolnyi_mass_sgPotential`,
  `Papers.arxiv_2103_12916.bogomolnyi_mass_phi4Potential`: Bogomol'nyi energy decomposition,
  topological energy bound, saturation iff static first-order ODE, and rest-mass integrals.

## Source correspondence

* `solitons_project_sickotra_arXiv.tex`, Section 4.3.1 (lines 528–583), Section 4.3.2
  (lines 585–624), and Section 4.4 (`\label{s:s:bogo}`, lines 625–672, equations
  \eqref{bogbound}, \eqref{bogequ}, \eqref{staticbogSG}, \eqref{staticbogphi}).

## Formalization notes

* Section 4.3.2 (line 602) writes `\int \frac{1}{1-u^2} = \tanh(u)` for the antiderivative of
  `(1 - u²)⁻¹` (which is `artanh u`), while correctly inverting `artanh u = x ± c₁` to obtain
  `u(x) = \tanh(x ± c₁)`.
* Section 4.4 (line 653) writes `(u_x + F'(u))^2` in the kink equality discussion where the
  kink completion of the square in line 642 uses `(u_x - F'(u))^2` (the `+` sign applies to
  antikinks in line 660).
-/

public section

noncomputable section

namespace Papers.arxiv_2103_12916

open Filter MeasureTheory Set
open scoped Topology

private theorem two_div_exp_add_exp_neg' (ξ : ℝ) :
    2 * Real.exp ξ / (1 + Real.exp ξ ^ 2) = (Real.cosh ξ)⁻¹ := by
  rw [Real.cosh_eq, inv_div, div_eq_div_iff (by positivity) (by positivity)]
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by rw [← Real.exp_add]; simp
  linear_combination 2 * hexp

/-! ### Section 4.3.1: Static Sine–Gordon Kinks and Antikinks -/

section StaticSineGordon

/-- Half-angle identity for the Sine–Gordon potential: `V(u) = 1 - cos u = 2 sin²(u / 2)`. -/
theorem sgPotential_eq_two_mul_sin_sq (u : ℝ) :
    sgPotential u = 2 * Real.sin (u / 2) ^ 2 := by
  rw [sgPotential_apply]
  have hcos := Real.cos_two_mul (u / 2)
  have hpyth := Real.sin_sq_add_cos_sq (u / 2)
  rw [show 2 * (u / 2) = u by ring] at hcos
  linarith

/-- Square-root potential factor for Sine–Gordon: `√(2 V(u)) = 2 |sin(u / 2)|`. -/
theorem sqrt_two_mul_sgPotential_eq (u : ℝ) :
    Real.sqrt (2 * sgPotential u) = 2 * |Real.sin (u / 2)| := by
  rw [sgPotential_eq_two_mul_sin_sq,
    show 2 * (2 * Real.sin (u / 2) ^ 2) = (2 * Real.sin (u / 2)) ^ 2 by ring,
    Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num)]

/-- On the fundamental kink interval `[0, 2π]`, `√(2 V(u)) = 2 sin(u / 2)`. -/
theorem sqrt_two_mul_sgPotential_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc 0 (2 * Real.pi)) :
    Real.sqrt (2 * sgPotential u) = 2 * Real.sin (u / 2) := by
  rw [sqrt_two_mul_sgPotential_eq,
    abs_of_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith [hu.1], by linarith [hu.2]⟩)]

/-- Separation-of-variables antiderivative for Sine–Gordon on `(0, 2π)`:
`d/du ln(tan(u / 4)) = (2 sin(u / 2))⁻¹` (so `d/du (2 ln(tan(u / 4))) = (sin(u / 2))⁻¹`). -/
theorem hasDerivAt_log_tan_quarter {u : ℝ} (hu : u ∈ Set.Ioo 0 (2 * Real.pi)) :
    HasDerivAt (fun w ↦ Real.log (Real.tan (w / 4))) (2 * Real.sin (u / 2))⁻¹ u := by
  have hu4_mem : u / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hcos_pos : 0 < Real.cos (u / 4) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu4_mem.1, Real.pi_pos], hu4_mem.2⟩
  have hsin_pos : 0 < Real.sin (u / 4) :=
    Real.sin_pos_of_mem_Ioo ⟨hu4_mem.1, by linarith [hu4_mem.2, Real.pi_pos]⟩
  have htan_pos : 0 < Real.tan (u / 4) := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_pos hsin_pos hcos_pos
  have hlin : HasDerivAt (fun w : ℝ ↦ w / 4) (1 / 4 : ℝ) u := by
    simpa [one_div] using (hasDerivAt_id' u).div_const (4 : ℝ)
  have htan : HasDerivAt (fun w : ℝ ↦ Real.tan (w / 4))
      (1 / Real.cos (u / 4) ^ 2 * (1 / 4 : ℝ)) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos_pos.ne').comp u hlin
  have hlog : HasDerivAt (fun w : ℝ ↦ Real.log (Real.tan (w / 4)))
      ((Real.tan (u / 4))⁻¹ * (1 / Real.cos (u / 4) ^ 2 * (1 / 4 : ℝ))) u := by
    simpa [Function.comp_def] using (Real.hasDerivAt_log htan_pos.ne').comp u htan
  refine hlog.congr_deriv ?_
  have hsin2 : Real.sin (u / 2) = 2 * Real.sin (u / 4) * Real.cos (u / 4) := by
    simpa [show 2 * (u / 4) = u / 2 by ring] using Real.sin_two_mul (u / 4)
  rw [Real.tan_eq_sin_div_cos, inv_div, hsin2]
  have hs : Real.sin (u / 4) ≠ 0 := hsin_pos.ne'
  have hc : Real.cos (u / 4) ≠ 0 := hcos_pos.ne'
  field_simp
  norm_num

/-- Static Sine–Gordon kink solution `u(x) = 4 arctan(exp(x + c₁))` with shift parameter `c₁`. -/
def staticSGKink (c₁ x : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (x + c₁))

theorem staticSGKink_def (c₁ x : ℝ) :
    staticSGKink c₁ x = 4 * Real.arctan (Real.exp (x + c₁)) := (rfl)

@[simp]
theorem staticSGKink_apply (c₁ x : ℝ) :
    staticSGKink c₁ x = 4 * Real.arctan (Real.exp (x + c₁)) := (rfl)

/-- Static Sine–Gordon antikink solution `u(x) = 4 arctan(exp(-x + c₁))` with shift `c₁`. -/
def staticSGAntikink (c₁ x : ℝ) : ℝ :=
  4 * Real.arctan (Real.exp (-x + c₁))

theorem staticSGAntikink_def (c₁ x : ℝ) :
    staticSGAntikink c₁ x = 4 * Real.arctan (Real.exp (-x + c₁)) := (rfl)

@[simp]
theorem staticSGAntikink_apply (c₁ x : ℝ) :
    staticSGAntikink c₁ x = 4 * Real.arctan (Real.exp (-x + c₁)) := (rfl)

/-- At `c₁ = 0`, `staticSGKink 0` agrees with the zero-velocity travelling Sine–Gordon kink. -/
theorem staticSGKink_zero_eq_sgKink (x t : ℝ) :
    staticSGKink 0 x = sgKink 0 x t := by
  simp

/-- At `c₁ = 0`, `staticSGAntikink 0` agrees with the zero-velocity travelling Sine–Gordon
antikink. -/
theorem staticSGAntikink_zero_eq_sgAntikink (x t : ℝ) :
    staticSGAntikink 0 x = sgAntikink 0 x t := by
  simp

private theorem hasDerivAt_staticSGKink (c₁ x : ℝ) :
    HasDerivAt (staticSGKink c₁) (2 * (Real.cosh (x + c₁))⁻¹) x := by
  refine (((hasDerivAt_id' x).add_const c₁).exp.arctan.const_mul 4).congr_deriv ?_
  rw [← two_div_exp_add_exp_neg' (x + c₁)]
  ring

private theorem hasDerivAt_staticSGAntikink (c₁ x : ℝ) :
    HasDerivAt (staticSGAntikink c₁) (-2 * (Real.cosh (-x + c₁))⁻¹) x := by
  refine (((hasDerivAt_neg x).add_const c₁).exp.arctan.const_mul 4).congr_deriv ?_
  rw [← two_div_exp_add_exp_neg' (-x + c₁)]
  ring

private theorem sqrt_two_mul_sgPotential_four_mul_arctan (ξ : ℝ) :
    Real.sqrt (2 * sgPotential (4 * Real.arctan (Real.exp ξ))) = 2 * (Real.cosh ξ)⁻¹ := by
  rw [sgPotential_four_mul_arctan]
  have hden1 : Real.exp ξ ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : 1 + Real.exp ξ ^ 2 ≠ 0 := by positivity
  have hsq : 2 * (8 * Real.exp ξ ^ 2 / (Real.exp ξ ^ 2 + 1) ^ 2) =
      (2 * (Real.cosh ξ)⁻¹) ^ 2 := by
    rw [← two_div_exp_add_exp_neg' ξ]
    field_simp
    ring
  rw [hsq, Real.sqrt_sq (by positivity)]

/-- The static Sine–Gordon kink satisfies the positive first-order Bogomol'nyi/static ODE
`u'(x) = √(2 V(u(x)))`. -/
theorem deriv_staticSGKink_eq (c₁ x : ℝ) :
    deriv (staticSGKink c₁) x = Real.sqrt (2 * sgPotential (staticSGKink c₁ x)) := by
  rw [(hasDerivAt_staticSGKink c₁ x).deriv, staticSGKink_apply,
    sqrt_two_mul_sgPotential_four_mul_arctan]

/-- The static Sine–Gordon antikink satisfies the negative first-order static ODE
`u'(x) = -√(2 V(u(x)))`. -/
theorem deriv_staticSGAntikink_eq (c₁ x : ℝ) :
    deriv (staticSGAntikink c₁) x = -Real.sqrt (2 * sgPotential (staticSGAntikink c₁ x)) := by
  rw [(hasDerivAt_staticSGAntikink c₁ x).deriv, staticSGAntikink_apply,
    sqrt_two_mul_sgPotential_four_mul_arctan]
  ring

/-- For every shift `c₁ ∈ ℝ`, `staticSGKink c₁` is a static Sine–Gordon kink solution between the
neighbouring vacua `0` and `2π`. -/
theorem isKink_staticSGKink (c₁ : ℝ) :
    IsKink sgPotential (fun x _ ↦ staticSGKink c₁ x) 0 (2 * Real.pi) := by
  rw [isKink_iff, ← isSineGordonSol_def, isSineGordonSol_def, isKleinGordonSol_def]
  refine ⟨areNeighbouringVacua_sgPotential, ?_, ?_⟩
  · refine isKleinGordonSolOn_of_hasDerivAt
      (uxx := fun x _ ↦ -2 * Real.tanh (x + c₁) * (Real.cosh (x + c₁))⁻¹)
      (utt := fun _ _ ↦ 0)
      (fun x _ _ ↦ hasDerivAt_staticSGKink c₁ x)
      (fun x _ _ ↦ ?_)
      (fun x _ _ ↦ hasDerivAt_const _ _)
      (fun x _ _ ↦ ?_)
      (fun x _ _ ↦ hasDerivAt_sgPotential (staticSGKink c₁ x))
      (fun x _ _ ↦ ?_)
    · rw [show (fun y : ℝ ↦ deriv (staticSGKink c₁) y) =
          fun y : ℝ ↦ 2 * (Real.cosh (y + c₁))⁻¹ from
        funext fun y ↦ (hasDerivAt_staticSGKink c₁ y).deriv]
      have hsech : HasDerivAt (fun y : ℝ ↦ (Real.cosh (y + c₁))⁻¹)
          (-Real.tanh (x + c₁) * (Real.cosh (x + c₁))⁻¹) x := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_inv_cosh (x + c₁)).comp x ((hasDerivAt_id' x).add_const c₁)
      convert hsech.const_mul 2 using 1
      ring
    · rw [show (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ staticSGKink c₁ x) s) = fun _ ↦ 0 from by
        ext; simp]
      exact hasDerivAt_const _ 0
    · let ξ := x + c₁
      rw [staticSGKink_apply, sin_four_mul_arctan, Real.tanh_eq_sinh_div_cosh]
      have hsech := two_div_exp_add_exp_neg' ξ
      have htanh : (1 - Real.exp ξ ^ 2) / (1 + Real.exp ξ ^ 2) = -Real.sinh ξ / Real.cosh ξ := by
        rw [Real.sinh_eq, Real.cosh_eq]
        have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by rw [← Real.exp_add]; simp
        have h1 : 1 + Real.exp ξ ^ 2 ≠ 0 := by positivity
        have h2 : Real.exp ξ + Real.exp (-ξ) ≠ 0 := by positivity
        field_simp
        linear_combination -2 * Real.exp ξ * hexp
      have hden1 : Real.exp ξ ^ 2 + 1 ≠ 0 := by positivity
      have hden2 : 1 + Real.exp ξ ^ 2 ≠ 0 := by positivity
      have hsin : (4 * Real.exp ξ - 4 * Real.exp ξ ^ 3) / (Real.exp ξ ^ 2 + 1) ^ 2 =
          -2 * (Real.sinh ξ / Real.cosh ξ) * (Real.cosh ξ)⁻¹ := by
        calc (4 * Real.exp ξ - 4 * Real.exp ξ ^ 3) / (Real.exp ξ ^ 2 + 1) ^ 2
            = 2 * ((1 - Real.exp ξ ^ 2) / (1 + Real.exp ξ ^ 2)) *
                (2 * Real.exp ξ / (1 + Real.exp ξ ^ 2)) := by field_simp; ring
          _ = -2 * (Real.sinh ξ / Real.cosh ξ) * (Real.cosh ξ)⁻¹ := by rw [htanh, hsech]; ring
      rw [hsin]
      ring
  · rw [isKinkBoundary_iff]
    intro _
    refine ⟨?_, ?_⟩
    · have hexp := Real.tendsto_exp_atBot.comp
        (Filter.tendsto_atBot_add_const_right Filter.atBot c₁ Filter.tendsto_id)
      simpa [staticSGKink_apply] using (Real.continuousAt_arctan.tendsto.comp hexp).const_mul 4
    · have hexp := Real.tendsto_exp_atTop.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop c₁ Filter.tendsto_id)
      have hatan :=
        ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hexp).const_mul 4
      rw [show 4 * (Real.pi / 2) = 2 * Real.pi by ring] at hatan
      simpa [staticSGKink_apply] using hatan

/-- For every shift `c₁ ∈ ℝ`, `staticSGAntikink c₁` is a static Sine–Gordon antikink solution
between the neighbouring vacua `0` and `2π`. -/
theorem isAntikink_staticSGAntikink (c₁ : ℝ) :
    IsAntikink sgPotential (fun x _ ↦ staticSGAntikink c₁ x) 0 (2 * Real.pi) := by
  have heq : (fun x (_ : ℝ) ↦ staticSGAntikink c₁ x) =
      reflectX (fun x (_ : ℝ) ↦ staticSGKink c₁ x) := by
    ext x t
    simp
  rw [heq]
  exact (isKink_staticSGKink c₁).reflectX

/-- Energy density of the static Sine–Gordon kink: `ℰ(x, t) = 4 sech²(x + c₁)`. -/
theorem energyDensity_staticSGKink (c₁ x t : ℝ) :
    energyDensity sgPotential (fun y _ ↦ staticSGKink c₁ y) x t =
      4 * (Real.cosh (x + c₁))⁻¹ ^ 2 := by
  rw [energyDensity_apply, deriv_const t (staticSGKink c₁ x), deriv_staticSGKink_eq,
    Real.sq_sqrt (mul_nonneg (by norm_num) (sgPotential_nonneg _)), staticSGKink_apply,
    sgPotential_four_mul_arctan]
  have hden1 : Real.exp (x + c₁) ^ 2 + 1 ≠ 0 := by positivity
  have hden2 : 1 + Real.exp (x + c₁) ^ 2 ≠ 0 := by positivity
  calc (1 / 2 : ℝ) * 0 ^ 2 +
          (1 / 2 : ℝ) * (2 * (8 * Real.exp (x + c₁) ^ 2 / (Real.exp (x + c₁) ^ 2 + 1) ^ 2)) +
          8 * Real.exp (x + c₁) ^ 2 / (Real.exp (x + c₁) ^ 2 + 1) ^ 2
      = 4 * (2 * Real.exp (x + c₁) / (1 + Real.exp (x + c₁) ^ 2)) ^ 2 := by field_simp; ring
    _ = 4 * (Real.cosh (x + c₁))⁻¹ ^ 2 := by rw [two_div_exp_add_exp_neg' (x + c₁)]

/-- Total energy (rest mass) of every static Sine–Gordon kink is `8`. -/
theorem totalEnergy_staticSGKink (c₁ t : ℝ) :
    totalEnergy sgPotential (fun y _ ↦ staticSGKink c₁ y) t = 8 := by
  rw [totalEnergy_def,
    show (fun x : ℝ ↦ energyDensity sgPotential (fun y _ ↦ staticSGKink c₁ y) x t) =
      fun x : ℝ ↦ 4 * (Real.cosh (1 * x + c₁))⁻¹ ^ 2 from by
    ext x; rw [energyDensity_staticSGKink, one_mul],
    MeasureTheory.integral_const_mul, integral_comp_affine (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 2) 1 c₁,
    integral_inv_cosh_sq]
  norm_num

/-- Total energy (rest mass) of every static Sine–Gordon antikink is `8`. -/
theorem totalEnergy_staticSGAntikink (c₁ t : ℝ) :
    totalEnergy sgPotential (fun y _ ↦ staticSGAntikink c₁ y) t = 8 := by
  have hed : ∀ x : ℝ, energyDensity sgPotential (fun y _ ↦ staticSGAntikink c₁ y) x t =
      4 * (Real.cosh ((-1) * x + c₁))⁻¹ ^ 2 := fun x ↦ by
    rw [energyDensity_apply, deriv_const t (staticSGAntikink c₁ x), deriv_staticSGAntikink_eq,
      neg_sq, Real.sq_sqrt (mul_nonneg (by norm_num) (sgPotential_nonneg _)),
      staticSGAntikink_apply, sgPotential_four_mul_arctan]
    have hden1 : Real.exp (-x + c₁) ^ 2 + 1 ≠ 0 := by positivity
    have hden2 : 1 + Real.exp (-x + c₁) ^ 2 ≠ 0 := by positivity
    have hexp : -1 * x + c₁ = -x + c₁ := by ring
    rw [hexp]
    calc (1 / 2 : ℝ) * 0 ^ 2 +
            (1 / 2 : ℝ) * (2 * (8 * Real.exp (-x + c₁) ^ 2 / (Real.exp (-x + c₁) ^ 2 + 1) ^ 2)) +
            8 * Real.exp (-x + c₁) ^ 2 / (Real.exp (-x + c₁) ^ 2 + 1) ^ 2
        = 4 * (2 * Real.exp (-x + c₁) / (1 + Real.exp (-x + c₁) ^ 2)) ^ 2 := by field_simp; ring
      _ = 4 * (Real.cosh (-x + c₁))⁻¹ ^ 2 := by rw [two_div_exp_add_exp_neg' (-x + c₁)]
  rw [totalEnergy_def, funext hed, MeasureTheory.integral_const_mul,
    integral_comp_affine (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 2) (-1) c₁, integral_inv_cosh_sq]
  norm_num

end StaticSineGordon

/-! ### Section 4.3.2: Static `φ⁴` Kinks and Antikinks -/

section StaticPhi4

/-- Square-root potential factor for `φ⁴`: `√(2 V(u)) = |1 - u²|`. -/
theorem sqrt_two_mul_phi4Potential_eq (u : ℝ) :
    Real.sqrt (2 * phi4Potential u) = |1 - u ^ 2| := by
  rw [phi4Potential_apply,
    show 2 * ((1 / 2 : ℝ) * (1 - u ^ 2) ^ 2) = (1 - u ^ 2) ^ 2 by ring,
    Real.sqrt_sq_eq_abs]

/-- On the fundamental `φ⁴` kink interval `[-1, 1]`, `√(2 V(u)) = 1 - u²`. -/
theorem sqrt_two_mul_phi4Potential_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (-1) 1) :
    Real.sqrt (2 * phi4Potential u) = 1 - u ^ 2 := by
  rw [sqrt_two_mul_phi4Potential_eq, abs_of_nonneg (by nlinarith [hu.1, hu.2])]

/-- Separation-of-variables antiderivative for the `φ⁴` potential on `(-1, 1)`:
`d/du artanh(u) = (1 - u²)⁻¹`. -/
theorem hasDerivAt_artanh_of_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (-1) 1) :
    HasDerivAt Real.artanh (1 - u ^ 2)⁻¹ u :=
  Real.hasDerivAt_artanh hu

/-- Static `φ⁴` kink solution `u(x) = tanh(x + c₁)` with shift parameter `c₁`. -/
def staticPhi4Kink (c₁ x : ℝ) : ℝ :=
  Real.tanh (x + c₁)

theorem staticPhi4Kink_def (c₁ x : ℝ) :
    staticPhi4Kink c₁ x = Real.tanh (x + c₁) := (rfl)

@[simp]
theorem staticPhi4Kink_apply (c₁ x : ℝ) :
    staticPhi4Kink c₁ x = Real.tanh (x + c₁) := (rfl)

/-- Static `φ⁴` antikink solution `u(x) = tanh(-x + c₂)` with shift parameter `c₂`. -/
def staticPhi4Antikink (c₂ x : ℝ) : ℝ :=
  Real.tanh (-x + c₂)

theorem staticPhi4Antikink_def (c₂ x : ℝ) :
    staticPhi4Antikink c₂ x = Real.tanh (-x + c₂) := (rfl)

@[simp]
theorem staticPhi4Antikink_apply (c₂ x : ℝ) :
    staticPhi4Antikink c₂ x = Real.tanh (-x + c₂) := (rfl)

private theorem hasDerivAt_staticPhi4Kink (c₁ x : ℝ) :
    HasDerivAt (staticPhi4Kink c₁) ((Real.cosh (x + c₁))⁻¹ ^ 2) x := by
  refine ((Real.hasDerivAt_tanh (x + c₁)).comp x ((hasDerivAt_id' x).add_const c₁)).congr_deriv ?_
  rw [one_div, inv_pow, mul_one]

private theorem hasDerivAt_staticPhi4Antikink (c₂ x : ℝ) :
    HasDerivAt (staticPhi4Antikink c₂) (-((Real.cosh (-x + c₂))⁻¹ ^ 2)) x := by
  refine ((Real.hasDerivAt_tanh (-x + c₂)).comp x ((hasDerivAt_neg x).add_const c₂)).congr_deriv ?_
  rw [one_div, inv_pow]
  ring

private theorem sqrt_two_mul_phi4Potential_tanh (ξ : ℝ) :
    Real.sqrt (2 * phi4Potential (Real.tanh ξ)) = (Real.cosh ξ)⁻¹ ^ 2 := by
  rw [phi4Potential_apply, Real.one_sub_tanh_sq,
    show (2 : ℝ) * ((1 / 2 : ℝ) * (1 / Real.cosh ξ ^ 2) ^ 2) = ((Real.cosh ξ)⁻¹ ^ 2) ^ 2 by ring,
    Real.sqrt_sq (sq_nonneg _)]

/-- The static `φ⁴` kink satisfies the positive first-order static ODE `u'(x) = √(2 V(u(x)))`. -/
theorem deriv_staticPhi4Kink_eq (c₁ x : ℝ) :
    deriv (staticPhi4Kink c₁) x = Real.sqrt (2 * phi4Potential (staticPhi4Kink c₁ x)) := by
  rw [(hasDerivAt_staticPhi4Kink c₁ x).deriv, staticPhi4Kink_apply,
    sqrt_two_mul_phi4Potential_tanh]

/-- The static `φ⁴` antikink satisfies the negative first-order static ODE
`u'(x) = -√(2 V(u(x)))`. -/
theorem deriv_staticPhi4Antikink_eq (c₂ x : ℝ) :
    deriv (staticPhi4Antikink c₂) x = -Real.sqrt (2 * phi4Potential (staticPhi4Antikink c₂ x)) := by
  rw [(hasDerivAt_staticPhi4Antikink c₂ x).deriv, staticPhi4Antikink_apply,
    sqrt_two_mul_phi4Potential_tanh]

/-- For every shift `c₁ ∈ ℝ`, `staticPhi4Kink c₁` is a static `φ⁴` kink solution between the
neighbouring vacua `-1` and `1`. -/
theorem isKink_staticPhi4Kink (c₁ : ℝ) :
    IsKink phi4Potential (fun x _ ↦ staticPhi4Kink c₁ x) (-1) 1 := by
  rw [isKink_iff, ← isPhi4Sol_def, isPhi4Sol_def, isKleinGordonSol_def]
  refine ⟨areNeighbouringVacua_phi4Potential, ?_, ?_⟩
  · refine isKleinGordonSolOn_of_hasDerivAt
      (uxx := fun x _ ↦ -2 * Real.tanh (x + c₁) * (Real.cosh (x + c₁))⁻¹ ^ 2)
      (utt := fun _ _ ↦ 0)
      (fun x _ _ ↦ hasDerivAt_staticPhi4Kink c₁ x)
      (fun x _ _ ↦ ?_)
      (fun x _ _ ↦ hasDerivAt_const _ _)
      (fun x _ _ ↦ ?_)
      (fun x _ _ ↦ hasDerivAt_phi4Potential (staticPhi4Kink c₁ x))
      (fun x _ _ ↦ ?_)
    · rw [show (fun y : ℝ ↦ deriv (staticPhi4Kink c₁) y) =
          fun y : ℝ ↦ (Real.cosh (y + c₁))⁻¹ ^ 2 from
        funext fun y ↦ (hasDerivAt_staticPhi4Kink c₁ y).deriv]
      have hsech : HasDerivAt (fun y : ℝ ↦ (Real.cosh (y + c₁))⁻¹)
          (-Real.tanh (x + c₁) * (Real.cosh (x + c₁))⁻¹) x := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_inv_cosh (x + c₁)).comp x ((hasDerivAt_id' x).add_const c₁)
      convert hsech.pow 2 using 1
      push_cast
      ring
    · rw [show (fun s : ℝ ↦ deriv (fun _ : ℝ ↦ staticPhi4Kink c₁ x) s) = fun _ ↦ 0 from by
        ext; simp]
      exact hasDerivAt_const _ 0
    · rw [staticPhi4Kink_apply, Real.one_sub_tanh_sq, one_div, inv_pow]
      ring
  · rw [isKinkBoundary_iff]
    intro _
    refine ⟨?_, ?_⟩
    · simpa [staticPhi4Kink_apply, Function.comp_def] using Real.tendsto_tanh_atBot.comp
        (Filter.tendsto_atBot_add_const_right Filter.atBot c₁ Filter.tendsto_id)
    · simpa [staticPhi4Kink_apply, Function.comp_def] using Real.tendsto_tanh_atTop.comp
        (Filter.tendsto_atTop_add_const_right Filter.atTop c₁ Filter.tendsto_id)

/-- For every shift `c₂ ∈ ℝ`, `staticPhi4Antikink c₂` is a static `φ⁴` antikink solution between
the neighbouring vacua `-1` and `1`. -/
theorem isAntikink_staticPhi4Antikink (c₂ : ℝ) :
    IsAntikink phi4Potential (fun x _ ↦ staticPhi4Antikink c₂ x) (-1) 1 := by
  have heq : (fun x (_ : ℝ) ↦ staticPhi4Antikink c₂ x) =
      reflectX (fun x (_ : ℝ) ↦ staticPhi4Kink c₂ x) := by
    ext x t
    simp
  rw [heq]
  exact (isKink_staticPhi4Kink c₂).reflectX

/-- Energy density of the static `φ⁴` kink: `ℰ(x, t) = sech⁴(x + c₁)`. -/
theorem energyDensity_staticPhi4Kink (c₁ x t : ℝ) :
    energyDensity phi4Potential (fun y _ ↦ staticPhi4Kink c₁ y) x t =
      (Real.cosh (x + c₁))⁻¹ ^ 4 := by
  rw [energyDensity_apply, deriv_const t (staticPhi4Kink c₁ x), deriv_staticPhi4Kink_eq,
    Real.sq_sqrt (mul_nonneg (by norm_num) (phi4Potential_nonneg _)), staticPhi4Kink_apply,
    phi4Potential_apply, Real.one_sub_tanh_sq, one_div, inv_pow]
  ring

/-- Total energy (rest mass) of every static `φ⁴` kink is `4 / 3`. -/
theorem totalEnergy_staticPhi4Kink (c₁ t : ℝ) :
    totalEnergy phi4Potential (fun y _ ↦ staticPhi4Kink c₁ y) t = 4 / 3 := by
  rw [totalEnergy_def,
    show (fun x : ℝ ↦ energyDensity phi4Potential (fun y _ ↦ staticPhi4Kink c₁ y) x t) =
      fun x : ℝ ↦ (Real.cosh (1 * x + c₁))⁻¹ ^ 4 from by
    ext x; rw [energyDensity_staticPhi4Kink, one_mul],
    integral_comp_affine (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 4) 1 c₁,
    integral_inv_cosh_pow_four]
  norm_num

/-- Total energy (rest mass) of every static `φ⁴` antikink is `4 / 3`. -/
theorem totalEnergy_staticPhi4Antikink (c₂ t : ℝ) :
    totalEnergy phi4Potential (fun y _ ↦ staticPhi4Antikink c₂ y) t = 4 / 3 := by
  have hed : ∀ x : ℝ, energyDensity phi4Potential (fun y _ ↦ staticPhi4Antikink c₂ y) x t =
      (Real.cosh ((-1) * x + c₂))⁻¹ ^ 4 := fun x ↦ by
    rw [energyDensity_apply, deriv_const t (staticPhi4Antikink c₂ x), deriv_staticPhi4Antikink_eq,
      neg_sq, Real.sq_sqrt (mul_nonneg (by norm_num) (phi4Potential_nonneg _)),
      staticPhi4Antikink_apply, phi4Potential_apply, Real.one_sub_tanh_sq, one_div, inv_pow]
    have hexp : -1 * x + c₂ = -x + c₂ := by ring
    rw [hexp]
    ring
  rw [totalEnergy_def, funext hed,
    integral_comp_affine (fun y : ℝ ↦ (Real.cosh y)⁻¹ ^ 4) (-1) c₂,
    integral_inv_cosh_pow_four]
  norm_num

end StaticPhi4

/-! ### Section 4.4: The Bogomol'nyi Argument -/

section Bogomolnyi

/-- The Bogomol'nyi superpotential `F(u) = ∫_{u₀}^u √(2 V(w)) dw` associated to a potential `V`
and base vacuum `u₀` (Section 4.4, eq. (635)). -/
def bogomolnyiSuperpotential (V : ℝ → ℝ) (u₀ u : ℝ) : ℝ :=
  ∫ w in u₀..u, Real.sqrt (2 * V w)

theorem bogomolnyiSuperpotential_def (V : ℝ → ℝ) (u₀ u : ℝ) :
    bogomolnyiSuperpotential V u₀ u = ∫ w in u₀..u, Real.sqrt (2 * V w) := (rfl)

@[simp]
theorem bogomolnyiSuperpotential_apply (V : ℝ → ℝ) (u₀ u : ℝ) :
    bogomolnyiSuperpotential V u₀ u = ∫ w in u₀..u, Real.sqrt (2 * V w) := (rfl)

/-- Fundamental theorem of calculus for the Bogomol'nyi superpotential: for continuous `V`,
`F'(u) = √(2 V(u))`. -/
theorem hasDerivAt_bogomolnyiSuperpotential {V : ℝ → ℝ} (hV : Continuous V) (u₀ u : ℝ) :
    HasDerivAt (bogomolnyiSuperpotential V u₀) (Real.sqrt (2 * V u)) u := by
  have hcont : Continuous (fun w : ℝ ↦ Real.sqrt (2 * V w)) :=
    Real.continuous_sqrt.comp (continuous_const.mul hV)
  exact intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable u₀ u)
    (hcont.stronglyMeasurableAtFilter volume (nhds u)) hcont.continuousAt

/-- At any vacuum `u₁` of `V` (`V(u₁) = 0`), the derivative of the Bogomol'nyi superpotential
vanishes: `F'(u₁) = 0`. -/
theorem deriv_bogomolnyiSuperpotential_eq_zero_of_isVacuum {V : ℝ → ℝ}
    (hV : Continuous V) {u₀ u₁ : ℝ} (hvac : IsVacuum V u₁) :
    deriv (bogomolnyiSuperpotential V u₀) u₁ = 0 := by
  rw [(hasDerivAt_bogomolnyiSuperpotential hV u₀ u₁).deriv, (isVacuum_iff V u₁).mp hvac]
  simp

/-- For any `u` with `V(u) ≥ 0`, the Bogomol'nyi superpotential satisfies
`(1 / 2) * (F'(u))² = V(u)`. -/
theorem half_deriv_bogomolnyiSuperpotential_sq {V : ℝ → ℝ} (hV : Continuous V)
    {u : ℝ} (hVu : 0 ≤ V u) (u₀ : ℝ) :
    (1 / 2 : ℝ) * (deriv (bogomolnyiSuperpotential V u₀) u) ^ 2 = V u := by
  rw [(hasDerivAt_bogomolnyiSuperpotential hV u₀ u).deriv, Real.sq_sqrt (by linarith)]
  ring

/-- When `V` is continuous and strictly positive on `(u₀, u₁)`, `bogomolnyiSuperpotential V u₀`
is strictly increasing on `[u₀, u₁]`. -/
theorem strictMonoOn_bogomolnyiSuperpotential {V : ℝ → ℝ} (hV : Continuous V) {u₀ u₁ : ℝ}
    (hpos : ∀ w ∈ Set.Ioo u₀ u₁, 0 < V w) :
    StrictMonoOn (bogomolnyiSuperpotential V u₀) (Set.Icc u₀ u₁) := by
  intro a ha b hb hab
  have hcont : Continuous (fun w : ℝ ↦ Real.sqrt (2 * V w)) :=
    Real.continuous_sqrt.comp (continuous_const.mul hV)
  have hsplit : bogomolnyiSuperpotential V u₀ a + ∫ w in a..b, Real.sqrt (2 * V w) =
      bogomolnyiSuperpotential V u₀ b := by
    simp only [bogomolnyiSuperpotential_apply]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable u₀ a) (hcont.intervalIntegrable a b)
  have hmid : (a + b) / 2 ∈ Set.Ioo u₀ u₁ :=
    ⟨by linarith [ha.1], by linarith [hb.2]⟩
  have hint_pos : 0 < ∫ w in a..b, Real.sqrt (2 * V w) :=
    intervalIntegral.integral_pos hab hcont.continuousOn
      (fun _ _ ↦ Real.sqrt_nonneg _)
      ⟨(a + b) / 2, ⟨by linarith, by linarith⟩,
        Real.sqrt_pos.mpr (mul_pos (by norm_num) (hpos _ hmid))⟩
  linarith

private theorem integral_deriv_F_mul_ux {F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t u_bot u_top : ℝ}
    (hF : ContDiff ℝ 1 F) (hux : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hcross : Integrable (fun x ↦ deriv F (u x t) * deriv (fun y ↦ u y t) x))
    (hbot : Tendsto (fun x ↦ u x t) atBot (nhds u_bot))
    (htop : Tendsto (fun x ↦ u x t) atTop (nhds u_top)) :
    (∫ x : ℝ, deriv F (u x t) * deriv (fun y ↦ u y t) x) = F u_top - F u_bot := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F (u y t))
      (deriv F (u x t) * deriv (fun y ↦ u y t) x) x := fun x ↦
    ((hF.differentiable one_ne_zero (u x t)).hasDerivAt).comp x (hux x).hasDerivAt
  exact MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hcross
    (hF.continuous.continuousAt.tendsto.comp hbot)
    (hF.continuous.continuousAt.tendsto.comp htop)

/-- **Bogomol'nyi kink energy splitting**: for a `C¹` superpotential `F` with `(1/2) F'(w)² = V(w)`
and a field `u` satisfying kink boundary limits `u(x, t) → u₀` as `x → -∞` and `u(x, t) → u₁` as
`x → +∞`, total energy splits into kinetic, Bogomol'nyi square, and topological boundary terms. -/
theorem totalEnergy_eq_bogomolnyi_kink_split {V F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t u₀ u₁ : ℝ}
    (hF : ContDiff ℝ 1 F) (hFV : ∀ w, (1 / 2 : ℝ) * (deriv F w) ^ 2 = V w)
    (hux : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Tendsto (fun x ↦ u x t) atBot (nhds u₀))
    (htop : Tendsto (fun x ↦ u x t) atTop (nhds u₁))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ V (u x t)))
    (hcross : Integrable (fun x ↦ deriv F (u x t) * deriv (fun y ↦ u y t) x)) :
    totalEnergy V u t =
      (1 / 2 : ℝ) * (∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2) +
        (1 / 2 : ℝ) * (∫ x : ℝ, (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) +
        (F u₁ - F u₀) := by
  have hbogo_int : Integrable (fun x : ℝ ↦
      (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) := by
    have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2 -
          deriv F (u x t) * deriv (fun y ↦ u y t) x + V (u x t) := by
      ext x; rw [← hFV (u x t)]; ring
    rw [heq]
    exact (hgrad.sub hcross).add hpot
  have hpoint : (fun x : ℝ ↦ energyDensity V u x t) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 +
        ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2 +
          deriv F (u x t) * deriv (fun y ↦ u y t) x) := by
    ext x
    rw [energyDensity_apply, ← hFV (u x t)]
    ring
  have hsum1 : (∫ x : ℝ, (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 +
      ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2 +
        deriv F (u x t) * deriv (fun y ↦ u y t) x)) =
      (∫ x : ℝ, (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2) +
        ∫ x : ℝ, ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2 +
          deriv F (u x t) * deriv (fun y ↦ u y t) x) :=
    MeasureTheory.integral_add hkin (hbogo_int.add hcross)
  have hsum2 : (∫ x : ℝ, ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2 +
      deriv F (u x t) * deriv (fun y ↦ u y t) x)) =
      (∫ x : ℝ, (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) +
        ∫ x : ℝ, deriv F (u x t) * deriv (fun y ↦ u y t) x :=
    MeasureTheory.integral_add hbogo_int hcross
  rw [totalEnergy_def, hpoint, hsum1, hsum2, MeasureTheory.integral_const_mul,
    MeasureTheory.integral_const_mul, integral_deriv_F_mul_ux hF hux hcross hbot htop]
  ring

/-- **Bogomol'nyi kink energy lower bound** (eq. \eqref{bogbound}):
`E(t) ≥ F(u₁) - F(u₀)` for every field with kink boundary behaviour. -/
theorem bogomolnyi_kink_bound {V F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t u₀ u₁ : ℝ}
    (hF : ContDiff ℝ 1 F) (hFV : ∀ w, (1 / 2 : ℝ) * (deriv F w) ^ 2 = V w)
    (hux : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Tendsto (fun x ↦ u x t) atBot (nhds u₀))
    (htop : Tendsto (fun x ↦ u x t) atTop (nhds u₁))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ V (u x t)))
    (hcross : Integrable (fun x ↦ deriv F (u x t) * deriv (fun y ↦ u y t) x)) :
    F u₁ - F u₀ ≤ totalEnergy V u t := by
  rw [totalEnergy_eq_bogomolnyi_kink_split hF hFV hux hbot htop hkin hgrad hpot hcross]
  have h1 : 0 ≤ ∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x : ℝ, (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Bogomol'nyi kink saturation theorem** (eq. \eqref{bogequ}): equality `E(t) = F(u₁) - F(u₀)`
holds if and only if the field is instantaneously static (`u_t(x, t) = 0`) and satisfies the
static kink equation `u_x(x, t) = F'(u(x, t))`. -/
theorem bogomolnyi_kink_eq_iff {V F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t u₀ u₁ : ℝ}
    (hF : ContDiff ℝ 1 F) (hFV : ∀ w, (1 / 2 : ℝ) * (deriv F w) ^ 2 = V w)
    (hux : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Tendsto (fun x ↦ u x t) atBot (nhds u₀))
    (htop : Tendsto (fun x ↦ u x t) atTop (nhds u₁))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ V (u x t)))
    (hcross : Integrable (fun x ↦ deriv F (u x t) * deriv (fun y ↦ u y t) x))
    (hcont_t : Continuous (fun x ↦ deriv (fun s ↦ u x s) t))
    (hcont_x : Continuous (fun x ↦ deriv (fun y ↦ u y t) x - deriv F (u x t))) :
    totalEnergy V u t = F u₁ - F u₀ ↔
      (∀ x, deriv (fun s ↦ u x s) t = 0) ∧
      (∀ x, deriv (fun y ↦ u y t) x = deriv F (u x t)) := by
  rw [totalEnergy_eq_bogomolnyi_kink_split hF hFV hux hbot htop hkin hgrad hpot hcross]
  constructor
  · intro heq
    have h1 : 0 ≤ ∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x : ℝ, (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hz1 : (∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2) = 0 := by linarith
    have hz2 : (∫ x : ℝ, (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) = 0 := by linarith
    have hint1 : Integrable (fun x : ℝ ↦ deriv (fun s ↦ u x s) t ^ 2) := by
      simpa [mul_assoc] using hkin.const_mul (2 : ℝ)
    have hint2 : Integrable (fun x : ℝ ↦ (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) := by
      have heq2 : (fun x : ℝ ↦ (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) =
          fun x : ℝ ↦ 2 * ((1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2 -
            deriv F (u x t) * deriv (fun y ↦ u y t) x + V (u x t)) := by
        ext x; rw [← hFV (u x t)]; ring
      rw [heq2]
      exact ((hgrad.sub hcross).add hpot).const_mul (2 : ℝ)
    have hae1 : (fun x : ℝ ↦ deriv (fun s ↦ u x s) t ^ 2) =ᵐ[volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint1).mp hz1
    have hae2 : (fun x : ℝ ↦ (deriv (fun y ↦ u y t) x - deriv F (u x t)) ^ 2) =ᵐ[volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint2).mp hz2
    have hfn1 := ((hcont_t.pow 2).ae_eq_iff_eq (μ := volume) continuous_const).mp hae1
    have hfn2 := ((hcont_x.pow 2).ae_eq_iff_eq (μ := volume) continuous_const).mp hae2
    refine ⟨fun x ↦ sq_eq_zero_iff.mp (congrFun hfn1 x),
      fun x ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hfn2 x))⟩
  · rintro ⟨ht0, hx0⟩
    simp [ht0, hx0]

/-- **Bogomol'nyi antikink energy splitting**: for `u(x, t) → u₁` as `x → -∞` and
`u(x, t) → u₀` as `x → +∞`, total energy splits with `(u_x + F'(u))²`. -/
theorem totalEnergy_eq_bogomolnyi_antikink_split {V F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t u₀ u₁ : ℝ}
    (hF : ContDiff ℝ 1 F) (hFV : ∀ w, (1 / 2 : ℝ) * (deriv F w) ^ 2 = V w)
    (hux : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Tendsto (fun x ↦ u x t) atBot (nhds u₁))
    (htop : Tendsto (fun x ↦ u x t) atTop (nhds u₀))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ V (u x t)))
    (hcross : Integrable (fun x ↦ deriv F (u x t) * deriv (fun y ↦ u y t) x)) :
    totalEnergy V u t =
      (1 / 2 : ℝ) * (∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2) +
        (1 / 2 : ℝ) * (∫ x : ℝ, (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) +
        (F u₁ - F u₀) := by
  have hbogo_int : Integrable (fun x : ℝ ↦
      (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) := by
    have heq : (fun x : ℝ ↦ (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2 +
          deriv F (u x t) * deriv (fun y ↦ u y t) x + V (u x t) := by
      ext x; rw [← hFV (u x t)]; ring
    rw [heq]
    exact (hgrad.add hcross).add hpot
  have hpoint : (fun x : ℝ ↦ energyDensity V u x t) =
      fun x : ℝ ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 +
        ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2 +
          (-(deriv F (u x t) * deriv (fun y ↦ u y t) x))) := by
    ext x
    rw [energyDensity_apply, ← hFV (u x t)]
    ring
  have hsum1 : (∫ x : ℝ, (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2 +
      ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2 +
        -(deriv F (u x t) * deriv (fun y ↦ u y t) x))) =
      (∫ x : ℝ, (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2) +
        ∫ x : ℝ, ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2 +
          -(deriv F (u x t) * deriv (fun y ↦ u y t) x)) :=
    MeasureTheory.integral_add hkin (hbogo_int.add hcross.neg)
  have hsum2 : (∫ x : ℝ, ((1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2 +
      -(deriv F (u x t) * deriv (fun y ↦ u y t) x))) =
      (∫ x : ℝ, (1 / 2 : ℝ) * (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) +
        ∫ x : ℝ, -(deriv F (u x t) * deriv (fun y ↦ u y t) x) :=
    MeasureTheory.integral_add hbogo_int hcross.neg
  rw [totalEnergy_def, hpoint, hsum1, hsum2, MeasureTheory.integral_neg,
    MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
    integral_deriv_F_mul_ux hF hux hcross hbot htop]
  ring

/-- **Bogomol'nyi antikink energy lower bound**: `E(t) ≥ F(u₁) - F(u₀)` for every field with
antikink boundary behaviour. -/
theorem bogomolnyi_antikink_bound {V F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t u₀ u₁ : ℝ}
    (hF : ContDiff ℝ 1 F) (hFV : ∀ w, (1 / 2 : ℝ) * (deriv F w) ^ 2 = V w)
    (hux : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Tendsto (fun x ↦ u x t) atBot (nhds u₁))
    (htop : Tendsto (fun x ↦ u x t) atTop (nhds u₀))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ V (u x t)))
    (hcross : Integrable (fun x ↦ deriv F (u x t) * deriv (fun y ↦ u y t) x)) :
    F u₁ - F u₀ ≤ totalEnergy V u t := by
  rw [totalEnergy_eq_bogomolnyi_antikink_split hF hFV hux hbot htop hkin hgrad hpot hcross]
  have h1 : 0 ≤ ∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∫ x : ℝ, (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2 :=
    MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
  linarith

/-- **Bogomol'nyi antikink saturation theorem**: equality `E(t) = F(u₁) - F(u₀)` holds if and
only if the field is instantaneously static (`u_t(x, t) = 0`) and satisfies the static antikink
equation `u_x(x, t) = -F'(u(x, t))`. -/
theorem bogomolnyi_antikink_eq_iff {V F : ℝ → ℝ} {u : ℝ → ℝ → ℝ} {t u₀ u₁ : ℝ}
    (hF : ContDiff ℝ 1 F) (hFV : ∀ w, (1 / 2 : ℝ) * (deriv F w) ^ 2 = V w)
    (hux : ∀ x, DifferentiableAt ℝ (fun y ↦ u y t) x)
    (hbot : Tendsto (fun x ↦ u x t) atBot (nhds u₁))
    (htop : Tendsto (fun x ↦ u x t) atTop (nhds u₀))
    (hkin : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun s ↦ u x s) t ^ 2))
    (hgrad : Integrable (fun x ↦ (1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2))
    (hpot : Integrable (fun x ↦ V (u x t)))
    (hcross : Integrable (fun x ↦ deriv F (u x t) * deriv (fun y ↦ u y t) x))
    (hcont_t : Continuous (fun x ↦ deriv (fun s ↦ u x s) t))
    (hcont_x : Continuous (fun x ↦ deriv (fun y ↦ u y t) x + deriv F (u x t))) :
    totalEnergy V u t = F u₁ - F u₀ ↔
      (∀ x, deriv (fun s ↦ u x s) t = 0) ∧
      (∀ x, deriv (fun y ↦ u y t) x = -deriv F (u x t)) := by
  rw [totalEnergy_eq_bogomolnyi_antikink_split hF hFV hux hbot htop hkin hgrad hpot hcross]
  constructor
  · intro heq
    have h1 : 0 ≤ ∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have h2 : 0 ≤ ∫ x : ℝ, (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2 :=
      MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _
    have hz1 : (∫ x : ℝ, deriv (fun s ↦ u x s) t ^ 2) = 0 := by linarith
    have hz2 : (∫ x : ℝ, (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) = 0 := by linarith
    have hint1 : Integrable (fun x : ℝ ↦ deriv (fun s ↦ u x s) t ^ 2) := by
      simpa [mul_assoc] using hkin.const_mul (2 : ℝ)
    have hint2 : Integrable (fun x : ℝ ↦ (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) := by
      have heq2 : (fun x : ℝ ↦ (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) =
          fun x : ℝ ↦ 2 * ((1 / 2 : ℝ) * deriv (fun y ↦ u y t) x ^ 2 +
            deriv F (u x t) * deriv (fun y ↦ u y t) x + V (u x t)) := by
        ext x; rw [← hFV (u x t)]; ring
      rw [heq2]
      exact ((hgrad.add hcross).add hpot).const_mul (2 : ℝ)
    have hae1 : (fun x : ℝ ↦ deriv (fun s ↦ u x s) t ^ 2) =ᵐ[volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint1).mp hz1
    have hae2 : (fun x : ℝ ↦ (deriv (fun y ↦ u y t) x + deriv F (u x t)) ^ 2) =ᵐ[volume] 0 :=
      (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint2).mp hz2
    have hfn1 := ((hcont_t.pow 2).ae_eq_iff_eq (μ := volume) continuous_const).mp hae1
    have hfn2 := ((hcont_x.pow 2).ae_eq_iff_eq (μ := volume) continuous_const).mp hae2
    refine ⟨fun x ↦ sq_eq_zero_iff.mp (congrFun hfn1 x),
      fun x ↦ eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp (congrFun hfn2 x))⟩
  · rintro ⟨ht0, hx0⟩
    simp [ht0, hx0]

/-- **Bogomol'nyi rest mass of the Sine–Gordon kink/antikink** (eq. \eqref{staticbogSG}):
`∫_0^{2π} √(2 V(u)) du = 8`. -/
theorem bogomolnyi_mass_sgPotential :
    ∫ u in (0 : ℝ)..(2 * Real.pi), Real.sqrt (2 * sgPotential u) = 8 := by
  have hcongr : Set.EqOn (fun u : ℝ ↦ Real.sqrt (2 * sgPotential u))
      (fun u : ℝ ↦ 2 * Real.sin (u / 2)) (Set.uIcc 0 (2 * Real.pi)) := by
    rw [Set.uIcc_of_le (by positivity)]
    exact fun _ hu ↦ sqrt_two_mul_sgPotential_eq_of_mem_Icc hu
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun w : ℝ ↦ -4 * Real.cos (w / 2)) (2 * Real.sin (u / 2)) u := fun u _ ↦ by
    have hlin : HasDerivAt (fun w : ℝ ↦ w / 2) (1 / 2 : ℝ) u := by
      simpa [one_div] using (hasDerivAt_id' u).div_const (2 : ℝ)
    have hcomp : HasDerivAt (fun w : ℝ ↦ -4 * Real.cos (w / 2))
        (-4 * (-Real.sin (u / 2) * (1 / 2 : ℝ))) u := by
      simpa [Function.comp_def] using ((Real.hasDerivAt_cos (u / 2)).comp u hlin).const_mul (-4 : ℝ)
    refine hcomp.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ 2 * Real.sin (u / 2)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have hpi : 2 * Real.pi / 2 = Real.pi := by ring
  rw [hpi, Real.cos_pi, zero_div, Real.cos_zero]
  norm_num

/-- **Bogomol'nyi rest mass of the `φ⁴` kink/antikink** (eq. \eqref{staticbogphi}):
`∫_{-1}^1 √(2 V(u)) du = 4 / 3`. -/
theorem bogomolnyi_mass_phi4Potential :
    ∫ u in (-1 : ℝ)..1, Real.sqrt (2 * phi4Potential u) = 4 / 3 := by
  have hcongr : Set.EqOn (fun u : ℝ ↦ Real.sqrt (2 * phi4Potential u))
      (fun u : ℝ ↦ 1 - u ^ 2) (Set.uIcc (-1) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    exact fun _ hu ↦ sqrt_two_mul_phi4Potential_eq_of_mem_Icc hu
  rw [intervalIntegral.integral_congr hcongr]
  have hderiv : ∀ u ∈ Set.uIcc (-1 : ℝ) 1,
      HasDerivAt (fun w : ℝ ↦ w - w ^ 3 / 3) (1 - u ^ 2) u := fun u _ ↦ by
    have hcomp : HasDerivAt (fun w : ℝ ↦ w - w ^ 3 / 3) (1 - 3 * u ^ 2 / 3) u :=
      (hasDerivAt_id' u).sub ((hasDerivAt_pow 3 u).div_const (3 : ℝ))
    refine hcomp.congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun u : ℝ ↦ 1 - u ^ 2) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

end Bogomolnyi

end Papers.arxiv_2103_12916
