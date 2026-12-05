module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Cen, Francisco Correa, Andreas Fring,
   Takanobu Taira, "Stability in integrable nonlocal nonlinear equations", arXiv:2112.12206
   (v1), https://arxiv.org/abs/2112.12206, DOI: https://doi.org/10.1016/j.physleta.2022.128060.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.HyperbolicSecant
public import Papers.arxiv_2112_12206.HirotaHamiltonian
public import Papers.arxiv_2112_12206.HirotaOscillatory

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Spatial Periodicity, Synchronous Decay, and Periodic Charges of Oscillatory Solitons

Formalization of the second half of Section 2.2.2 of Julia Cen, Francisco Correa, Andreas Fring,
and Takanobu Taira, *Stability in integrable nonlocal nonlinear equations* (`arXiv:2112.12206v1`,
`NonlocalStability.tex`, lines 240–252):

* `oscOneSoliton_periodic_two_pi`, `oscOneSoliton_antiperiodic_pi`,
  `oscOneSoliton_norm_periodic_pi`, `oscPertOdd_periodic_two_pi`, `oscPertEven_periodic_two_pi`,
  `oscOneSoliton_add_pertOdd_norm_periodic_pi`, `oscOneSoliton_add_pertEven_norm_periodic_pi`:
  spatial `2 π / μ`-periodicity and `π / μ`-modulus-periodicity.
* `tendsto_norm_oscOneSoliton_atTop`, `tendsto_norm_oscOneSoliton_atBot`,
  `tendsto_norm_oscPertEven_atTop`, `tendsto_norm_oscPertEven_atBot`,
  `tendsto_norm_oscPertOdd_atTop`, `tendsto_norm_oscPertOdd_atBot`,
  `norm_oscPertEven_div_oscOneSoliton`, `tendsto_norm_oscPertOdd_div_oscOneSoliton_atTop`,
  `tendsto_norm_oscPertOdd_div_oscOneSoliton_atBot`: synchronous temporal decay `t → ±∞`.
* `oscPeriodCharge0`..`oscPeriodCharge3`, `oscPeriodEnergy`,
  `oscPeriodCharges_and_energy_oscOneSoliton`, `oscPeriodCharges_and_energy_add_smul_oscPertOdd`,
  `oscPeriodCharges_and_energy_add_smul_oscPertEven`: vanishing periodic nonlocal charges and
  Hamiltonian energy on `[-π / μ, π / μ]`.
* `osc_contDiff_of_ne_zero`, `fig2_witness_at_times`, `fig2_decay_and_genuine_perturbations`:
  Figure 2 (`Stsolodd.pdf`, `Stsoleven.pdf`) parameter witnesses.

## Source correspondence

* `NonlocalStability.tex` (`arXiv:2112.12206v1`, Section 2.2.2):
  - Line 240 & Figure 2 (`\label{Stsoloddeven}`, lines 241–250):
    `oscOneSoliton_periodic_two_pi`, `oscOneSoliton_norm_periodic_pi`,
    `tendsto_norm_oscOneSoliton_atTop`, `tendsto_norm_oscPertOdd_atTop`,
    `tendsto_norm_oscPertEven_atTop`, `norm_oscPertEven_div_oscOneSoliton`,
    `tendsto_norm_oscPertOdd_div_oscOneSoliton_atTop`, `fig2_witness_at_times`,
    `fig2_decay_and_genuine_perturbations`.
  - Line 251 (vanishing periodic charges and energy on `[-π / μ, π / μ]`):
    `oscPeriodCharge0`..`oscPeriodCharge3`, `oscPeriodEnergy`,
    `oscPeriodCharges_and_energy_oscOneSoliton`,
    `oscPeriodCharges_and_energy_add_smul_oscPertOdd`,
    `oscPeriodCharges_and_energy_add_smul_oscPertEven`.

## Formalization Notes

None.
-/

noncomputable section

public section

namespace Papers.arxiv_2112_12206

open Filter MeasureTheory Set
open scoped ComplexConjugate Interval Real Topology

/-! ### Private analytic and derivative helpers -/

private lemma isOpen_sin_ne_zero : IsOpen {z : ℂ | Complex.sin z ≠ 0} :=
  isOpen_ne.preimage Complex.continuous_sin

private lemma contDiffOn_csc_open : ContDiffOn ℂ 3 Complex.csc {z : ℂ | Complex.sin z ≠ 0} := by
  rw [show Complex.csc = fun z ↦ (Complex.sin z)⁻¹ from funext Complex.csc_def]
  exact Complex.contDiff_sin.contDiffOn.inv fun _ hz ↦ hz

private lemma contDiffOn_csc_mul_cot_open :
    ContDiffOn ℂ 3 (fun z ↦ Complex.csc z * Complex.cot z) {z : ℂ | Complex.sin z ≠ 0} := by
  rw [show Complex.cot = fun z ↦ Complex.cos z / Complex.sin z from
    funext Complex.cot_eq_cos_div_sin]
  exact contDiffOn_csc_open.mul
    (Complex.contDiff_cos.contDiffOn.div Complex.contDiff_sin.contDiffOn fun _ hz ↦ hz)

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

private lemma hasDerivAt_oscArg_space (δ μ x t : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (μ : ℂ) * coordZBar δ μ y t) (μ : ℂ) x := by
  have h2 : HasDerivAt (fun y : ℝ ↦ coordZBar δ μ y t) 1 x :=
    ((hasDerivAt_ofReal x).add_const _).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ coordZBar_def δ μ y t)
  simpa [mul_one] using h2.const_mul (μ : ℂ)

private lemma eventuallyEq_oscArg_space {U : Set ℂ} (hU : IsOpen U) (δ μ x t : ℝ)
    (hx : (μ : ℂ) * coordZBar δ μ x t ∈ U) : ∀ᶠ y in nhds x, (μ : ℂ) * coordZBar δ μ y t ∈ U :=
  (show Continuous fun y : ℝ ↦ (μ : ℂ) * coordZBar δ μ y t by
    simp only [coordZBar_def]; fun_prop).continuousAt.preimage_mem_nhds (hU.mem_nhds hx)

private lemma contDiffOn_complex_layers {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : ContDiffOn ℂ 3 f U) : DifferentiableOn ℂ f U ∧
      DifferentiableOn ℂ (deriv f) U ∧ DifferentiableOn ℂ (deriv (deriv f)) U :=
  let hf1 := hf.deriv_of_isOpen hU (m := 2) (by decide)
  ⟨hf.differentiableOn (by decide), hf1.differentiableOn (by decide),
    (hf1.deriv_of_isOpen hU (m := 1) (by decide)).differentiableOn (by decide)⟩

private lemma dxC_osc_of_eqOn {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F U) (g : ℝ → ℝ → ℂ) (c : ℂ) (δ μ t : ℝ)
    (hg : ∀ y : ℝ, (μ : ℂ) * coordZBar δ μ y t ∈ U → g y t = c * F ((μ : ℂ) * coordZBar δ μ y t)) :
    ∀ y : ℝ, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC g y t = (c * (μ : ℂ)) * deriv F ((μ : ℂ) * coordZBar δ μ y t) := fun y hy ↦ by
  have hd := (((hF.differentiableAt (hU.mem_nhds hy)).hasDerivAt.scomp y
    (hasDerivAt_oscArg_space δ μ y t)).const_mul c).congr_of_eventuallyEq
    ((eventuallyEq_oscArg_space hU δ μ y t hy).mono fun z hz ↦ hg z hz)
  rw [dxC_def, hd.deriv, smul_eq_mul]; ring

private lemma osc_dx_tower {U : Set ℂ} (hU : IsOpen U) {F : ℂ → ℂ}
    (hF : ContDiffOn ℂ 3 F U) (g : ℝ → ℝ → ℂ) (c : ℂ) (δ μ t : ℝ)
    (hg : ∀ y : ℝ, (μ : ℂ) * coordZBar δ μ y t ∈ U → g y t = c * F ((μ : ℂ) * coordZBar δ μ y t)) :
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC g y t = (c * (μ : ℂ)) * deriv F ((μ : ℂ) * coordZBar δ μ y t)) ∧
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC2 g y t = (c * (μ : ℂ) ^ 2) * deriv (deriv F) ((μ : ℂ) * coordZBar δ μ y t)) ∧
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U →
      dxC3 g y t = (c * (μ : ℂ) ^ 3) * deriv (deriv (deriv F)) ((μ : ℂ) * coordZBar δ μ y t)) ∧
    (∀ y, (μ : ℂ) * coordZBar δ μ y t ∈ U → DifferentiableAt ℝ (fun z ↦ g z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC g z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 g z t) y) := by
  obtain ⟨hF0, hF1, hF2⟩ := contDiffOn_complex_layers hU hF
  have h1 := dxC_osc_of_eqOn hU hF0 g c δ μ t hg
  have h2 := dxC_osc_of_eqOn hU hF1 (dxC g) (c * (μ : ℂ)) δ μ t h1
  have h3 := dxC_osc_of_eqOn hU hF2 (dxC2 g) (c * (μ : ℂ) * (μ : ℂ)) δ μ t
    (fun y hy ↦ by simpa [dxC2_def] using h2 y hy)
  refine ⟨h1, fun y hy ↦ by rw [dxC2_def, h2 y hy]; ring,
    fun y hy ↦ by rw [dxC3_def, h3 y hy]; ring, fun y hy ↦ ?_⟩
  have hd (H : ℂ → ℂ) (hH : DifferentiableOn ℂ H U) :=
    ((hH.differentiableAt (hU.mem_nhds hy)).hasDerivAt.scomp y
      (hasDerivAt_oscArg_space δ μ y t)).differentiableAt
  have hev := eventuallyEq_oscArg_space hU δ μ y t hy
  exact ⟨((hd _ hF0).const_mul c).congr_of_eventuallyEq (hev.mono fun z hz ↦ hg z hz),
    ((hd _ hF1).const_mul _).congr_of_eventuallyEq (hev.mono fun z hz ↦ h1 z hz),
    ((hd _ hF2).const_mul _).congr_of_eventuallyEq
      (hev.mono fun z hz ↦ by simp only [dxC2_def]; exact h2 z hz)⟩

private lemma oscOneSoliton_eq_coordZBar (α δ μ x t : ℝ) : oscOneSoliton α δ μ x t =
    (μ : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      Complex.csc ((μ : ℂ) * coordZBar δ μ x t) := by rw [oscOneSoliton_def, coordZBar_def]

private lemma oscPertOdd_eq_coordZBar (α δ μ a x t : ℝ) : oscPertOdd α δ μ a x t =
    Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      (Complex.csc ((μ : ℂ) * coordZBar δ μ x t) *
        Complex.cot ((μ : ℂ) * coordZBar δ μ x t)) := by rw [oscPertOdd_def, coordZBar_def]; ring

private lemma cot_neg (z : ℂ) : Complex.cot (-z) = -Complex.cot z := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg,
    div_neg]

private lemma cot_conj (z : ℂ) : Complex.cot (starRingEnd ℂ z) = starRingEnd ℂ (Complex.cot z) := by
  rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, map_div₀, Complex.cos_conj,
    Complex.sin_conj]

private lemma dxC_add_const_mul_nhds (q₁ q₂ : ℝ → ℝ → ℂ) (c : ℂ) (x t : ℝ)
    (hq₁ : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ q₁ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC q₁ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 q₁ z t) y)
    (hq₂ : ∀ᶠ y in nhds x, DifferentiableAt ℝ (fun z ↦ q₂ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC q₂ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 q₂ z t) y) :
    (∀ᶠ y in nhds x, dxC (fun z s ↦ q₁ z s + c * q₂ z s) y t = dxC q₁ y t + c * dxC q₂ y t) ∧
    (∀ᶠ y in nhds x, dxC2 (fun z s ↦ q₁ z s + c * q₂ z s) y t = dxC2 q₁ y t + c * dxC2 q₂ y t) ∧
    dxC3 (fun z s ↦ q₁ z s + c * q₂ z s) x t = dxC3 q₁ x t + c * dxC3 q₂ x t := by
  have h1 : (fun y ↦ dxC (fun z s ↦ q₁ z s + c * q₂ z s) y t) =ᶠ[nhds x]
      fun y ↦ dxC q₁ y t + c * dxC q₂ y t := by
    filter_upwards [hq₁, hq₂] with y hy1 hy2
    rw [dxC_def, dxC_def, dxC_def, deriv_fun_add hy1.1 (hy2.1.const_mul c), deriv_const_mul_field]
  have h2 : (fun y ↦ dxC2 (fun z s ↦ q₁ z s + c * q₂ z s) y t) =ᶠ[nhds x]
      fun y ↦ dxC2 q₁ y t + c * dxC2 q₂ y t := by
    filter_upwards [h1.eventually_nhds, hq₁, hq₂] with y hy1 hy1' hy2'
    rw [dxC2_def, dxC_def, Filter.EventuallyEq.deriv_eq hy1,
      deriv_fun_add hy1'.2.1 (hy2'.2.1.const_mul c), deriv_const_mul_field]
    simp only [dxC2_def, dxC_def]
  exact ⟨h1, h2, by
    rw [dxC3_def, dxC_def, Filter.EventuallyEq.deriv_eq h2,
      deriv_fun_add hq₁.self_of_nhds.2.2 (hq₂.self_of_nhds.2.2.const_mul c),
      deriv_const_mul_field]; simp only [dxC3_def, dxC_def]⟩

private lemma dxC_const_mul (c : ℂ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC (fun z s ↦ c * q z s) x t = c * dxC q x t := by rw [dxC_def, dxC_def, deriv_const_mul_field]

private lemma dxC2_const_mul (c : ℂ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC2 (fun z s ↦ c * q z s) x t = c * dxC2 q x t := by
  simp only [dxC2_def, dxC_def, deriv_const_mul_field]

private lemma dxC3_const_mul (c : ℂ) (q : ℝ → ℝ → ℂ) (x t : ℝ) :
    dxC3 (fun z s ↦ c * q z s) x t = c * dxC3 q x t := by
  rw [dxC3_def, dxC_def]; simp_rw [dxC2_const_mul]
  rw [deriv_const_mul_field, ← dxC_def, ← dxC3_def]

private lemma csc_mul_cot_deriv_one (z : ℂ) (hz : Complex.sin z ≠ 0) :
    deriv (fun w ↦ Complex.csc w * Complex.cot w) z = Complex.csc z - 2 * Complex.csc z ^ 3 := by
  have hcot : Complex.cot z ^ 2 = Complex.csc z ^ 2 - 1 := by
    linear_combination Complex.cot_sq_add_one hz
  have hd : HasDerivAt (fun w ↦ Complex.csc w * Complex.cot w)
      (-Complex.csc z * Complex.cot z * Complex.cot z + Complex.csc z * -Complex.csc z ^ 2) z :=
    (Complex.hasDerivAt_csc hz).mul (Complex.hasDerivAt_cot hz)
  rw [hd.deriv]
  calc _ = -Complex.csc z * Complex.cot z ^ 2 - Complex.csc z ^ 3 := by ring
    _ = _ := by rw [hcot]; ring

/-! ### Spatial periodicity and synchronous temporal decay -/

private lemma oscArg_shift_pi {μ : ℝ} (hμ : μ ≠ 0) (δ x t : ℝ) :
    (μ : ℂ) * (((x + Real.pi / μ : ℝ) : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      (μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) + Real.pi := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ; push_cast; field_simp [hμc]; ring

private lemma oscArg_shift_two_pi {μ : ℝ} (hμ : μ ≠ 0) (δ x t : ℝ) :
    (μ : ℂ) * (((x + 2 * Real.pi / μ : ℝ) : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      (μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) + 2 * Real.pi := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ; push_cast; field_simp [hμc]; ring

/-- Spatial `2 π / μ`-periodicity of `oscOneSoliton` for `μ ≠ 0`. -/
theorem oscOneSoliton_periodic_two_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (x t : ℝ) :
    oscOneSoliton α δ μ (x + 2 * Real.pi / μ) t = oscOneSoliton α δ μ x t := by
  rw [oscOneSoliton_def, oscOneSoliton_def, oscArg_shift_two_pi hμ, Complex.csc_def,
    Complex.csc_def, Complex.sin_add_two_pi]

/-- Half-period sign reversal `oscOneSoliton ... (x + π / μ) t = -oscOneSoliton ... x t`. -/
theorem oscOneSoliton_antiperiodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (x t : ℝ) :
    oscOneSoliton α δ μ (x + Real.pi / μ) t = -oscOneSoliton α δ μ x t := by
  rw [oscOneSoliton_def, oscOneSoliton_def, oscArg_shift_pi hμ, Complex.csc_def, Complex.csc_def,
    Complex.sin_add_pi, inv_neg, mul_neg]

/-- Spatial `π / μ`-periodicity of `‖oscOneSoliton α δ μ x t‖`. -/
theorem oscOneSoliton_norm_periodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (x t : ℝ) :
    ‖oscOneSoliton α δ μ (x + Real.pi / μ) t‖ = ‖oscOneSoliton α δ μ x t‖ := by
  rw [oscOneSoliton_antiperiodic_pi α δ hμ, norm_neg]

/-- Spatial `2 π / μ`-periodicity of `oscPertOdd` for `μ ≠ 0`. -/
theorem oscPertOdd_periodic_two_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    oscPertOdd α δ μ a (x + 2 * Real.pi / μ) t = oscPertOdd α δ μ a x t := by
  rw [oscPertOdd_def, oscPertOdd_def, oscArg_shift_two_pi hμ, Complex.csc_def, Complex.csc_def,
    Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_add_two_pi,
    Complex.sin_add_two_pi]

/-- Half-period sign reversal of `oscPertOdd` under `x ↦ x + π / μ`. -/
theorem oscPertOdd_antiperiodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    oscPertOdd α δ μ a (x + Real.pi / μ) t = -oscPertOdd α δ μ a x t := by
  rw [oscPertOdd_def, oscPertOdd_def, oscArg_shift_pi hμ, Complex.csc_def, Complex.csc_def,
    Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.cos_add_pi,
    Complex.sin_add_pi]; ring

/-- Spatial `π / μ`-periodicity of `‖oscPertOdd α δ μ a x t‖`. -/
theorem oscPertOdd_norm_periodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    ‖oscPertOdd α δ μ a (x + Real.pi / μ) t‖ = ‖oscPertOdd α δ μ a x t‖ := by
  rw [oscPertOdd_antiperiodic_pi α δ hμ, norm_neg]

/-- Spatial `2 π / μ`-periodicity of `oscPertEven` for `μ ≠ 0`. -/
theorem oscPertEven_periodic_two_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    oscPertEven α δ μ a (x + 2 * Real.pi / μ) t = oscPertEven α δ μ a x t := by
  rw [oscPertEven_def, oscPertEven_def, oscArg_shift_two_pi hμ, Complex.csc_def, Complex.csc_def,
    Complex.sin_add_two_pi]

/-- Half-period sign reversal of `oscPertEven` under `x ↦ x + π / μ`. -/
theorem oscPertEven_antiperiodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    oscPertEven α δ μ a (x + Real.pi / μ) t = -oscPertEven α δ μ a x t := by
  rw [oscPertEven_def, oscPertEven_def, oscArg_shift_pi hμ, Complex.csc_def, Complex.csc_def,
    Complex.sin_add_pi, inv_neg, mul_neg]

/-- Spatial `π / μ`-periodicity of `‖oscPertEven α δ μ a x t‖`. -/
theorem oscPertEven_norm_periodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    ‖oscPertEven α δ μ a (x + Real.pi / μ) t‖ = ‖oscPertEven α δ μ a x t‖ := by
  rw [oscPertEven_antiperiodic_pi α δ hμ, norm_neg]

/-- Spatial `π / μ`-periodicity of `‖oscOneSoliton + ε * oscPertOdd‖`. -/
theorem oscOneSoliton_add_pertOdd_norm_periodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (ε a x t : ℝ) :
    ‖oscOneSoliton α δ μ (x + Real.pi / μ) t +
        (ε : ℂ) * oscPertOdd α δ μ a (x + Real.pi / μ) t‖ =
      ‖oscOneSoliton α δ μ x t + (ε : ℂ) * oscPertOdd α δ μ a x t‖ := by
  rw [oscOneSoliton_antiperiodic_pi α δ hμ, oscPertOdd_antiperiodic_pi α δ hμ,
    mul_neg, ← neg_add, norm_neg]

/-- Spatial `π / μ`-periodicity of `‖oscOneSoliton + ε * oscPertEven‖`. -/
theorem oscOneSoliton_add_pertEven_norm_periodic_pi (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (ε a x t : ℝ) :
    ‖oscOneSoliton α δ μ (x + Real.pi / μ) t +
        (ε : ℂ) * oscPertEven α δ μ a (x + Real.pi / μ) t‖ =
      ‖oscOneSoliton α δ μ x t + (ε : ℂ) * oscPertEven α δ μ a x t‖ := by
  rw [oscOneSoliton_antiperiodic_pi α δ hμ, oscPertEven_antiperiodic_pi α δ hμ,
    mul_neg, ← neg_add, norm_neg]

private lemma norm_sin_sq_eq (u v : ℝ) :
    ‖Complex.sin ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = Real.sin u ^ 2 + Real.sinh v ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_sin_ofReal_add_ofReal_mul_I]

private lemma norm_cos_sq_eq (u v : ℝ) :
    ‖Complex.cos ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 = Real.cos u ^ 2 + Real.sinh v ^ 2 := by
  rw [show Complex.cos ((u : ℂ) + (v : ℂ) * Complex.I) =
      Complex.sin (((u + Real.pi / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I) by
    rw [show ((u + Real.pi / 2 : ℝ) : ℂ) + (v : ℂ) * Complex.I =
      ((u : ℂ) + (v : ℂ) * Complex.I) + Real.pi / 2 by push_cast; ring,
      Complex.sin_add_pi_div_two], norm_sin_sq_eq, Real.sin_add_pi_div_two]

private lemma norm_csc_le_inv_abs_sinh (u : ℝ) {v : ℝ} (hv : v ≠ 0) :
    ‖Complex.csc ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤ |Real.sinh v|⁻¹ := by
  have hsq : |Real.sinh v| ^ 2 ≤ ‖Complex.sin ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sin_sq_eq, sq_abs]; linarith [sq_nonneg (Real.sin u)]
  rw [Complex.csc_def, norm_inv]
  exact inv_anti₀ (abs_pos.mpr (Real.sinh_ne_zero.mpr hv)) (le_of_sq_le_sq hsq (norm_nonneg _))

private lemma norm_cot_le_two_of_abs_sinh_ge_one (u : ℝ) {v : ℝ} (hv : 1 ≤ |Real.sinh v|) :
    ‖Complex.cot ((u : ℂ) + (v : ℂ) * Complex.I)‖ ≤ 2 := by
  have hsq_sin : |Real.sinh v| ^ 2 ≤ ‖Complex.sin ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_sin_sq_eq, sq_abs]; linarith [sq_nonneg (Real.sin u)]
  have hsin_ge := hv.trans (le_of_sq_le_sq hsq_sin (norm_nonneg _))
  have hcos_sq : ‖Complex.cos ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 ≤
      4 * ‖Complex.sin ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 := by
    rw [norm_cos_sq_eq, norm_sin_sq_eq]
    have := Real.cos_sq_le_one u
    have : (1 : ℝ) ≤ Real.sinh v ^ 2 := by nlinarith [sq_abs (Real.sinh v)]
    nlinarith [sq_nonneg (Real.sin u)]
  rw [Complex.cot_eq_cos_div_sin, norm_div]
  exact (div_le_iff₀ (by linarith)).mpr (le_of_sq_le_sq (by linarith) (by positivity))

private lemma norm_cexp_oscPhase (α μ t : ℝ) :
    ‖Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))‖ = 1 := by
  rw [show -Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ) =
    ((-α * μ ^ 2 * t : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma oscArg_decomp (δ μ x t : ℝ) :
    (μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) =
      ((μ * x : ℝ) : ℂ) + ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I := by push_cast; ring

private lemma tendsto_abs_sinh_atTop {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ ↦ |Real.sinh (c * t)|) atTop atTop := by
  have hs : Tendsto Real.sinh atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨M, hM⟩ := tendsto_atTop_atTop.mp Real.tendsto_exp_atTop (2 * b + 1)
    refine ⟨max 0 M, fun x hx ↦ ?_⟩
    have h1 := Real.exp_le_one_iff.mpr (by linarith [le_max_left 0 M] : -x ≤ 0)
    have h2 := hM x ((le_max_right 0 M).trans hx); rw [Real.sinh_eq]; linarith
  exact Tendsto.congr' (Filter.Eventually.of_forall fun t ↦ (Real.abs_sinh (c * t)).symm)
    (hs.comp (by simpa [abs_mul] using tendsto_abs_atTop_atTop.const_mul_atTop (abs_pos.mpr hc)))

private lemma tendsto_abs_sinh_inv_atTop {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun t : ℝ ↦ |Real.sinh (c * t)|⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_abs_sinh_atTop hc)

private lemma norm_oscPertEven_eq (α δ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) (a x t : ℝ) :
    ‖oscPertEven α δ μ a x t‖ = (|a| / |μ|) * ‖oscOneSoliton α δ μ x t‖ := by
  rw [oscPertEven_eq_mul_oscOneSoliton α δ hμ, norm_mul, norm_div, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_eq_abs]

/-- Temporal decay `‖oscOneSoliton α δ μ x t‖ → 0` as `t → +∞` for `μ ≠ 0, δ ≠ 0`. -/
theorem tendsto_norm_oscOneSoliton_atTop (α : ℝ) {δ μ : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ‖oscOneSoliton α δ μ x t‖) atTop (𝓝 0) := by
  have hc : δ * μ ^ 3 ≠ 0 := mul_ne_zero hδ (pow_ne_zero 3 hμ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_abs_sinh_inv_atTop hc).const_mul |μ|)
  filter_upwards [eventually_ne_atTop 0] with t ht
  rw [oscOneSoliton_def, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_cexp_oscPhase, mul_one, oscArg_decomp]
  exact mul_le_mul_of_nonneg_left (norm_csc_le_inv_abs_sinh (μ * x) (mul_ne_zero hc ht))
    (abs_nonneg μ)

/-- Temporal decay `‖oscOneSoliton α δ μ x t‖ → 0` as `t → -∞` for `μ ≠ 0, δ ≠ 0`. -/
theorem tendsto_norm_oscOneSoliton_atBot (α : ℝ) {δ μ : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (x : ℝ) :
    Tendsto (fun t : ℝ ↦ ‖oscOneSoliton α δ μ x t‖) atBot (𝓝 0) := by
  rw [show (fun t : ℝ ↦ ‖oscOneSoliton α δ μ x t‖) =
      fun t : ℝ ↦ ‖oscOneSoliton (-α) (-δ) μ x (-t)‖ from
    funext fun t ↦ by rw [oscOneSoliton_def, oscOneSoliton_def]; congr 1; push_cast; ring_nf]
  exact (tendsto_norm_oscOneSoliton_atTop (-α) hμ (neg_ne_zero.mpr hδ) x).comp
    tendsto_neg_atBot_atTop

/-- Temporal decay `‖oscPertEven α δ μ a x t‖ → 0` as `t → +∞` for `μ ≠ 0, δ ≠ 0`. -/
theorem tendsto_norm_oscPertEven_atTop (α : ℝ) {δ μ : ℝ} (a x : ℝ)
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖oscPertEven α δ μ a x t‖) atTop (𝓝 0) := by
  simp_rw [norm_oscPertEven_eq α δ hμ]
  simpa using (tendsto_norm_oscOneSoliton_atTop α hμ hδ x).const_mul (|a| / |μ|)

/-- Temporal decay `‖oscPertEven α δ μ a x t‖ → 0` as `t → -∞` for `μ ≠ 0, δ ≠ 0`. -/
theorem tendsto_norm_oscPertEven_atBot (α : ℝ) {δ μ : ℝ} (a x : ℝ)
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖oscPertEven α δ μ a x t‖) atBot (𝓝 0) := by
  simp_rw [norm_oscPertEven_eq α δ hμ]
  simpa using (tendsto_norm_oscOneSoliton_atBot α hμ hδ x).const_mul (|a| / |μ|)

/-- Temporal decay `‖oscPertOdd α δ μ a x t‖ → 0` as `t → +∞` for `μ ≠ 0, δ ≠ 0`. -/
theorem tendsto_norm_oscPertOdd_atTop (α : ℝ) {δ μ : ℝ} (a x : ℝ)
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖oscPertOdd α δ μ a x t‖) atTop (𝓝 0) := by
  have hc : δ * μ ^ 3 ≠ 0 := mul_ne_zero hδ (pow_ne_zero 3 hμ)
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using (tendsto_abs_sinh_inv_atTop hc).const_mul (2 * |a|))
  filter_upwards [(tendsto_abs_sinh_atTop hc).eventually_ge_atTop 1, eventually_ne_atTop 0] with
    t ht1 ht0
  rw [oscPertOdd_def, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, norm_cexp_oscPhase, mul_one, oscArg_decomp]
  have h1 := norm_csc_le_inv_abs_sinh (μ * x) (mul_ne_zero hc ht0)
  have h2 := norm_cot_le_two_of_abs_sinh_ge_one (μ * x) ht1
  calc _ ≤ |a| * |Real.sinh (δ * μ ^ 3 * t)|⁻¹ * 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg a)) h2 (norm_nonneg _)
          (mul_nonneg (abs_nonneg a) (inv_nonneg.mpr (abs_nonneg _)))
    _ = 2 * |a| * |Real.sinh (δ * μ ^ 3 * t)|⁻¹ := by ring

/-- Temporal decay `‖oscPertOdd α δ μ a x t‖ → 0` as `t → -∞` for `μ ≠ 0, δ ≠ 0`. -/
theorem tendsto_norm_oscPertOdd_atBot (α : ℝ) {δ μ : ℝ} (a x : ℝ)
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖oscPertOdd α δ μ a x t‖) atBot (𝓝 0) := by
  rw [show (fun t : ℝ ↦ ‖oscPertOdd α δ μ a x t‖) =
      fun t : ℝ ↦ ‖oscPertOdd (-α) (-δ) μ a x (-t)‖ from
    funext fun t ↦ by rw [oscPertOdd_def, oscPertOdd_def]; congr 1; push_cast; ring_nf]
  exact (tendsto_norm_oscPertOdd_atTop (-α) a x hμ (neg_ne_zero.mpr hδ)).comp
    tendsto_neg_atBot_atTop

/-- Exact amplitude proportionality of `oscPertEven` and `oscOneSoliton` for
`μ ≠ 0, δ ≠ 0, t ≠ 0`, demonstrating synchronous decay. -/
theorem norm_oscPertEven_div_oscOneSoliton (α : ℝ) {δ μ : ℝ} (a x : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    ‖oscPertEven α δ μ a x t‖ / ‖oscOneSoliton α δ μ x t‖ = |a| / |μ| := by
  have hne : ‖oscOneSoliton α δ μ x t‖ ≠ 0 := by
    rw [oscOneSoliton_def, Complex.csc_def]
    exact norm_ne_zero_iff.mpr (mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ)
      (Complex.exp_ne_zero _)) (inv_ne_zero (sin_oscArg_ne_zero hμ hδ ht x)))
  rw [norm_oscPertEven_eq α δ hμ, mul_div_cancel_right₀ _ hne]

/-- Asymptotic amplitude ratio `‖oscPertOdd‖ / ‖oscOneSoliton‖ → |a| / |μ|` as `t → +∞`,
demonstrating synchronous decay. -/
theorem tendsto_norm_oscPertOdd_div_oscOneSoliton_atTop (α : ℝ) {δ μ : ℝ} (a x : ℝ)
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖oscPertOdd α δ μ a x t‖ / ‖oscOneSoliton α δ μ x t‖)
      atTop (𝓝 (|a| / |μ|)) := by
  have hc : δ * μ ^ 3 ≠ 0 := mul_ne_zero hδ (pow_ne_zero 3 hμ)
  have hcot_sq : Tendsto (fun t : ℝ ↦ (Real.cos (μ * x) ^ 2 + Real.sinh (δ * μ ^ 3 * t) ^ 2) /
      (Real.sin (μ * x) ^ 2 + Real.sinh (δ * μ ^ 3 * t) ^ 2)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun t : ℝ ↦ (Real.sinh (δ * μ ^ 3 * t) ^ 2)⁻¹) atTop (𝓝 0) := by
      simpa [sq_abs] using (tendsto_abs_sinh_inv_atTop hc).pow 2
    have hdiv := ((hinv.const_mul (Real.cos (μ * x) ^ 2)).add_const 1).div
      ((hinv.const_mul (Real.sin (μ * x) ^ 2)).add_const 1)
      (by norm_num : Real.sin (μ * x) ^ 2 * 0 + 1 ≠ 0)
    simp only [mul_zero, zero_add, div_one] at hdiv
    refine Tendsto.congr' (eventually_ne_atTop 0 |>.mono fun t ht ↦ ?_) hdiv
    have hsh := pow_ne_zero 2 (Real.sinh_ne_zero.mpr (mul_ne_zero hc ht))
    simp only [Pi.div_apply]; field_simp [hsh]
  have hcot : Tendsto (fun t : ℝ ↦
      ‖Complex.cot ((μ * x : ℝ) + (δ * μ ^ 3 * t : ℝ) * Complex.I)‖) atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hcot_sq; rw [Real.sqrt_one] at hsqrt
    refine Tendsto.congr' (eventually_ne_atTop 0 |>.mono fun t _ ↦ ?_) hsqrt
    dsimp only [Function.comp_def]
    rw [Complex.cot_eq_cos_div_sin, norm_div, ← Real.sqrt_sq (div_nonneg (norm_nonneg _)
      (norm_nonneg _)), div_pow, norm_cos_sq_eq, norm_sin_sq_eq]
  refine Tendsto.congr' (eventually_ne_atTop 0 |>.mono fun t ht ↦ ?_)
    (by simpa using hcot.const_mul (|a| / |μ|))
  dsimp only
  have hcsc_norm : ‖Complex.csc ((μ : ℂ) *
      ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)))‖ ≠ 0 := by
    rw [norm_ne_zero_iff, Complex.csc_def]; exact inv_ne_zero (sin_oscArg_ne_zero hμ hδ ht x)
  rw [oscArg_decomp] at hcsc_norm
  have hcot_norm : ‖Complex.cot ((μ * x : ℝ) + (δ * μ ^ 3 * t : ℝ) * Complex.I)‖ =
      ‖Complex.cot ((μ : ℂ) * (x : ℂ) + (δ : ℂ) * (μ : ℂ) ^ 3 * (t : ℂ) * Complex.I)‖ := by
    congr 2; push_cast; ring
  rw [oscPertOdd_def, oscOneSoliton_def, oscArg_decomp, ← hcot_norm, norm_mul,
    norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, norm_cexp_oscPhase, mul_one]
  rw [mul_one, mul_right_comm |a|, mul_div_mul_right _ _ hcsc_norm, div_mul_eq_mul_div]

/-- Asymptotic amplitude ratio `‖oscPertOdd‖ / ‖oscOneSoliton‖ → |a| / |μ|` as `t → -∞`,
demonstrating synchronous decay. -/
theorem tendsto_norm_oscPertOdd_div_oscOneSoliton_atBot (α : ℝ) {δ μ : ℝ} (a x : ℝ)
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖oscPertOdd α δ μ a x t‖ / ‖oscOneSoliton α δ μ x t‖)
      atBot (𝓝 (|a| / |μ|)) := by
  rw [show (fun t : ℝ ↦ ‖oscPertOdd α δ μ a x t‖ / ‖oscOneSoliton α δ μ x t‖) =
      fun t : ℝ ↦ ‖oscPertOdd (-α) (-δ) μ a x (-t)‖ / ‖oscOneSoliton (-α) (-δ) μ x (-t)‖ from
    funext fun t ↦ by
      rw [oscPertOdd_def, oscPertOdd_def, oscOneSoliton_def, oscOneSoliton_def]
      congr 2 <;> · push_cast; ring_nf]
  exact (tendsto_norm_oscPertOdd_div_oscOneSoliton_atTop (-α) a x hμ
    (neg_ne_zero.mpr hδ)).comp tendsto_neg_atBot_atTop

/-! ### Vanishing periodic nonlocal charges and Hamiltonian energy -/

/-- Zeroth periodic nonlocal Hirota charge over `[-π / μ, π / μ]`. -/
def oscPeriodCharge0 (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity0 q x t

/-- Definitional unfolding of `oscPeriodCharge0`. -/
theorem oscPeriodCharge0_def (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    oscPeriodCharge0 μ q t = ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity0 q x t := by rfl

/-- First periodic nonlocal Hirota charge over `[-π / μ, π / μ]`. -/
def oscPeriodCharge1 (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity1 q x t

/-- Definitional unfolding of `oscPeriodCharge1`. -/
theorem oscPeriodCharge1_def (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    oscPeriodCharge1 μ q t = ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity1 q x t := by rfl

/-- Second periodic nonlocal Hirota charge over `[-π / μ, π / μ]`. -/
def oscPeriodCharge2 (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity2 q x t

/-- Definitional unfolding of `oscPeriodCharge2`. -/
theorem oscPeriodCharge2_def (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    oscPeriodCharge2 μ q t = ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity2 q x t := by rfl

/-- Third periodic nonlocal Hirota charge over `[-π / μ, π / μ]`. -/
def oscPeriodCharge3 (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity3 q x t

/-- Definitional unfolding of `oscPeriodCharge3`. -/
theorem oscPeriodCharge3_def (μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    oscPeriodCharge3 μ q t = ∫ x in (-Real.pi / μ)..(Real.pi / μ), chargeDensity3 q x t := by rfl

/-- Periodic nonlocal Hirota Hamiltonian energy over `[-π / μ, π / μ]`. -/
def oscPeriodEnergy (α δ κ μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ x in (-Real.pi / μ)..(Real.pi / μ), hirotaHamDensity α δ κ q x t

/-- Definitional unfolding of `oscPeriodEnergy`. -/
theorem oscPeriodEnergy_def (α δ κ μ : ℝ) (q : ℝ → ℝ → ℂ) (t : ℝ) :
    oscPeriodEnergy α δ κ μ q t =
      ∫ x in (-Real.pi / μ)..(Real.pi / μ), hirotaHamDensity α δ κ q x t := by rfl

private inductive OscSpan (b : ℂ) : Bool → (ℝ → ℂ) → Prop
  | base {m r : ℕ} (hm : 1 ≤ m) (hr : r ≤ 1) : OscSpan b (m % 2 == 1)
      (fun u ↦ Complex.csc ((u : ℂ) + b) ^ m * Complex.cot ((u : ℂ) + b) ^ r)
  | add {p f g} : OscSpan b p f → OscSpan b p g → OscSpan b p (fun u ↦ f u + g u)
  | const_mul {p} (c : ℂ) {f} : OscSpan b p f → OscSpan b p (fun u ↦ c * f u)
  | congr {p f g} : OscSpan b p f → (∀ u, f u = g u) → OscSpan b p g

private lemma OscSpan.neg {b p f} (hf : OscSpan b p f) : OscSpan b p (fun u ↦ -f u) :=
  .congr (hf.const_mul (-1)) fun _ ↦ by ring

private lemma OscSpan.sub {b p f g} (hf : OscSpan b p f) (hg : OscSpan b p g) :
    OscSpan b p (fun u ↦ f u - g u) := .congr (hf.add hg.neg) fun _ ↦ by ring

private lemma oscSpan_csc {b : ℂ} (m : ℕ) (hm : 1 ≤ m) :
    OscSpan b (m % 2 == 1) (fun u ↦ Complex.csc ((u : ℂ) + b) ^ m) :=
  .congr (.base hm (Nat.zero_le 1)) fun _ ↦ by simp

private lemma oscSpan_csc_cot {b : ℂ} (m : ℕ) (hm : 1 ≤ m) :
    OscSpan b (m % 2 == 1) (fun u ↦ Complex.csc ((u : ℂ) + b) ^ m * Complex.cot ((u : ℂ) + b)) :=
  .congr (.base hm le_rfl) fun _ ↦ by simp

private lemma oscSpan_integrable_and_eq {b : ℂ} (hb : b.im ≠ 0) {p : Bool} {f : ℝ → ℂ}
    (hf : OscSpan b p f) :
    IntervalIntegrable f MeasureTheory.volume (-Real.pi) Real.pi ∧
      (p = false → ∫ u in (-Real.pi)..Real.pi, f u = 0) := by
  induction hf with
  | @base m r hm hr =>
    refine ⟨Complex.intervalIntegrable_csc_pow_mul_cot_pow hb m r, fun hp ↦ ?_⟩
    have hm_eq : m = 2 * (m / 2) := by
      have : m % 2 ≠ 1 := fun h ↦ by simp [h] at hp
      omega
    have hn : 1 ≤ m / 2 := by omega
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
    · simpa [← hm_eq] using Complex.integral_csc_pow_two_mul hb hn
    · simpa [← hm_eq] using Complex.integral_csc_pow_mul_cot hb hn
  | add _ _ ihf ihg => exact ⟨ihf.1.add ihg.1, fun hp ↦ by
      rw [intervalIntegral.integral_add ihf.1 ihg.1, ihf.2 hp, ihg.2 hp, add_zero]⟩
  | const_mul c _ ih => exact ⟨ih.1.const_mul c, fun hp ↦ by
      rw [intervalIntegral.integral_const_mul, ih.2 hp, mul_zero]⟩
  | congr _ hfg ih => rw [← funext hfg]; exact ih

private lemma oscSpan_mul_base {b : ℂ} (hb : b.im ≠ 0) {p : Bool} {f : ℝ → ℂ}
    (hf : OscSpan b p f) {m2 r2 : ℕ} (hm2 : 1 ≤ m2) (hr2 : r2 ≤ 1) :
    OscSpan b (xor p (m2 % 2 == 1))
      (fun u ↦ f u * (Complex.csc ((u : ℂ) + b) ^ m2 * Complex.cot ((u : ℂ) + b) ^ r2)) := by
  induction hf with
  | @base m1 r1 hm1 hr1 =>
    have hxor : xor (m1 % 2 == 1) (m2 % 2 == 1) = ((m1 + m2) % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one m1 with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one m2 with h2 | h2 <;> simp [h1, h2, Nat.add_mod]
    rw [hxor]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr1 with rfl | rfl <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr2 with rfl | rfl
    · exact .congr (.base (m := m1 + m2) (r := 0) (by omega) (by omega)) fun _ ↦ by
        rw [pow_add]; simp
    · exact .congr (.base (m := m1 + m2) (r := 1) (by omega) (by omega)) fun _ ↦ by
        rw [pow_add]; ring
    · exact .congr (.base (m := m1 + m2) (r := 1) (by omega) (by omega)) fun _ ↦ by
        rw [pow_add]; ring
    · have h2 : ((m1 + m2 + 2) % 2 == 1) = ((m1 + m2) % 2 == 1) := by simp [Nat.add_mod]
      refine .congr
        ((h2 ▸ OscSpan.base (b := b) (m := m1 + m2 + 2) (r := 0) (by omega) (by omega)).sub
          (OscSpan.base (b := b) (m := m1 + m2) (r := 0) (by omega) (by omega))) fun u ↦ ?_
      have hne := Complex.sin_ne_zero_of_im_ne_zero (by simpa using hb : ((u : ℂ) + b).im ≠ 0)
      have hcot : Complex.cot ((u : ℂ) + b) ^ 2 = Complex.csc ((u : ℂ) + b) ^ 2 - 1 := by
        linear_combination Complex.cot_sq_add_one hne
      calc Complex.csc ((u : ℂ) + b) ^ (m1 + m2 + 2) * Complex.cot ((u : ℂ) + b) ^ 0 -
            Complex.csc ((u : ℂ) + b) ^ (m1 + m2) * Complex.cot ((u : ℂ) + b) ^ 0
          = Complex.csc ((u : ℂ) + b) ^ m1 * Complex.csc ((u : ℂ) + b) ^ m2 *
              (Complex.csc ((u : ℂ) + b) ^ 2 - 1) := by rw [pow_add, pow_add]; ring
        _ = _ := by rw [← hcot]; ring
  | add _ _ ih1 ih2 => exact .congr (ih1.add ih2) fun _ ↦ by ring
  | const_mul c _ ih => exact .congr (ih.const_mul c) fun _ ↦ by ring
  | congr _ hfg ih => exact .congr ih fun u ↦ by rw [hfg u]

private lemma oscSpan_mul {b : ℂ} (hb : b.im ≠ 0) {p q : Bool} {f g : ℝ → ℂ}
    (hf : OscSpan b p f) (hg : OscSpan b q g) : OscSpan b (xor p q) (fun u ↦ f u * g u) := by
  induction hg with
  | base hm hr => exact oscSpan_mul_base hb hf hm hr
  | add _ _ ih1 ih2 => exact .congr (ih1.add ih2) fun _ ↦ by ring
  | const_mul c _ ih => exact .congr (ih.const_mul c) fun _ ↦ by ring
  | congr _ hgh ih => exact .congr ih fun u ↦ by rw [hgh u]

private lemma oscSpan_parityConj {b : ℂ} (hb_re : b.re = 0) {p : Bool} {f : ℝ → ℂ}
    (hf : OscSpan b p f) : OscSpan b p (fun u ↦ starRingEnd ℂ (f (-u))) := by
  have hconj_arg (u : ℝ) : starRingEnd ℂ (((-u : ℝ) : ℂ) + b) = -((u : ℂ) + b) := by
    apply Complex.ext <;> simp [hb_re]
  induction hf with
  | @base m r hm hr =>
    refine .congr ((OscSpan.base hm hr).const_mul ((-1 : ℂ) ^ (m + r))) fun u ↦ ?_
    simp only [map_mul, map_pow, ← Complex.csc_conj, ← cot_conj, hconj_arg,
      Complex.csc_neg, cot_neg]
    rw [neg_eq_neg_one_mul (Complex.csc _), neg_eq_neg_one_mul (Complex.cot _), mul_pow, mul_pow]
    ring
  | add _ _ ih1 ih2 => exact .congr (ih1.add ih2) fun _ ↦ by simp
  | const_mul c _ ih => exact .congr (ih.const_mul (starRingEnd ℂ c)) fun _ ↦ by simp
  | congr _ hfg ih => exact .congr ih fun u ↦ by rw [hfg (-u)]

private lemma oscArg_eval_div {δ μ t : ℝ} (hμ : μ ≠ 0) (u : ℝ) :
    (μ : ℂ) * coordZBar δ μ (u / μ) t = (u : ℂ) + ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I := by
  have hμc : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ
  rw [coordZBar_def]; push_cast; field_simp [hμc]

private lemma csc_deriv_three (z : ℂ) (hz : Complex.sin z ≠ 0) :
    deriv (deriv (deriv Complex.csc)) z =
      -6 * Complex.csc z ^ 3 * Complex.cot z + Complex.csc z * Complex.cot z := by
  have h1 : EqOn (deriv (deriv Complex.csc)) (fun w ↦ 2 * Complex.csc w ^ 3 - Complex.csc w)
      {w : ℂ | Complex.sin w ≠ 0} := fun _ hw ↦ Complex.deriv_deriv_csc hw
  have h0 := Complex.hasDerivAt_csc hz
  have hd : HasDerivAt (fun w ↦ 2 * Complex.csc w ^ 3 - Complex.csc w)
      (2 * (↑3 * Complex.csc z ^ (3 - 1) * (-Complex.csc z * Complex.cot z)) -
        -Complex.csc z * Complex.cot z) z := ((h0.pow 3).const_mul (2 : ℂ)).sub h0
  rw [Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (isOpen_sin_ne_zero.mem_nhds hz)),
    hd.deriv]; norm_num; ring

private lemma csc_mul_cot_deriv_three (z : ℂ) (hz : Complex.sin z ≠ 0) :
    deriv (deriv (deriv (fun w ↦ Complex.csc w * Complex.cot w))) z =
      -24 * Complex.csc z ^ 5 + 20 * Complex.csc z ^ 3 - Complex.csc z := by
  have h1 : EqOn (deriv (deriv (fun w ↦ Complex.csc w * Complex.cot w)))
      (fun w ↦ 6 * Complex.csc w ^ 3 * Complex.cot w - Complex.csc w * Complex.cot w)
      {w : ℂ | Complex.sin w ≠ 0} := fun _ hw ↦ Complex.deriv_deriv_csc_mul_cot hw
  have hsc := Complex.hasDerivAt_csc hz; have hct := Complex.hasDerivAt_cot hz
  have hd : HasDerivAt
      (fun w ↦ 6 * Complex.csc w ^ 3 * Complex.cot w - Complex.csc w * Complex.cot w)
      (6 * (↑3 * Complex.csc z ^ (3 - 1) * (-Complex.csc z * Complex.cot z)) * Complex.cot z +
        6 * (Complex.csc ^ 3) z * -Complex.csc z ^ 2 -
        (-Complex.csc z * Complex.cot z * Complex.cot z + Complex.csc z * -Complex.csc z ^ 2))
      z := (((hsc.pow 3).const_mul (6 : ℂ)).mul hct).sub (hsc.mul hct)
  have hcot : Complex.cot z ^ 2 = Complex.csc z ^ 2 - 1 := by
    linear_combination Complex.cot_sq_add_one hz
  rw [Filter.EventuallyEq.deriv_eq (h1.eventuallyEq_of_mem (isOpen_sin_ne_zero.mem_nhds hz)),
    hd.deriv]; norm_num
  calc _ = (-18 * Complex.csc z ^ 3 + Complex.csc z) * Complex.cot z ^ 2 -
          6 * Complex.csc z ^ 5 + Complex.csc z ^ 3 := by ring
    _ = _ := by rw [hcot]; ring

private structure IsOscOddTower (b : ℂ) (μ t : ℝ) (q : ℝ → ℝ → ℂ) : Prop where
  q_odd : OscSpan b true (fun u ↦ q (u / μ) t)
  dx1_odd : OscSpan b true (fun u ↦ dxC q (u / μ) t)
  dx2_odd : OscSpan b true (fun u ↦ dxC2 q (u / μ) t)
  dx3_odd : OscSpan b true (fun u ↦ dxC3 q (u / μ) t)

private lemma isOscOddTower_const_mul {b : ℂ} {μ t : ℝ} (c : ℂ) {q : ℝ → ℝ → ℂ}
    (ht : IsOscOddTower b μ t q) : IsOscOddTower b μ t (fun y s ↦ c * q y s) :=
  ⟨ht.q_odd.const_mul c,
   .congr (ht.dx1_odd.const_mul c) fun u ↦ (dxC_const_mul c q (u / μ) t).symm,
   .congr (ht.dx2_odd.const_mul c) fun u ↦ (dxC2_const_mul c q (u / μ) t).symm,
   .congr (ht.dx3_odd.const_mul c) fun u ↦ (dxC3_const_mul c q (u / μ) t).symm⟩

private lemma isOscOddTower_add {b : ℂ} {μ t : ℝ} {q₁ q₂ : ℝ → ℝ → ℂ}
    (hq₁ : ∀ y, DifferentiableAt ℝ (fun z ↦ q₁ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC q₁ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 q₁ z t) y)
    (hq₂ : ∀ y, DifferentiableAt ℝ (fun z ↦ q₂ z t) y ∧
      DifferentiableAt ℝ (fun z ↦ dxC q₂ z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC2 q₂ z t) y)
    (h1 : IsOscOddTower b μ t q₁) (h2 : IsOscOddTower b μ t q₂) :
    IsOscOddTower b μ t (fun y s ↦ q₁ y s + q₂ y s) := by
  have heq : (fun y s ↦ q₁ y s + (1 : ℂ) * q₂ y s) = fun y s ↦ q₁ y s + q₂ y s := by ext; ring
  have h1' (y : ℝ) := dxC_add_const_mul_nhds q₁ q₂ 1 y t (Filter.Eventually.of_forall hq₁)
    (Filter.Eventually.of_forall hq₂)
  refine ⟨h1.q_odd.add h2.q_odd,
    .congr (h1.dx1_odd.add h2.dx1_odd) fun u ↦ by
      have hx := (h1' (u / μ)).1.self_of_nhds; rw [heq, one_mul] at hx; exact hx.symm,
    .congr (h1.dx2_odd.add h2.dx2_odd) fun u ↦ by
      have hx := (h1' (u / μ)).2.1.self_of_nhds; rw [heq, one_mul] at hx; exact hx.symm,
    .congr (h1.dx3_odd.add h2.dx3_odd) fun u ↦ by
      have hx := (h1' (u / μ)).2.2; rw [heq, one_mul] at hx; exact hx.symm⟩

private lemma isOscOddTower_of_ansatz (α δ : ℝ) {μ t : ℝ} (hμ : μ ≠ 0)
    (c₀ : ℂ) {F : ℂ → ℂ} (hF : ContDiffOn ℂ 3 F {z : ℂ | Complex.sin z ≠ 0}) (q : ℝ → ℝ → ℂ)
    (hq : ∀ y : ℝ, q y t = c₀ * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ)) *
      F ((μ : ℂ) * coordZBar δ μ y t))
    (hsin_all : ∀ y : ℝ, Complex.sin ((μ : ℂ) * coordZBar δ μ y t) ≠ 0)
    (h0 : OscSpan (((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I) true
      (fun u ↦ F ((u : ℂ) + ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I)))
    (h1 : OscSpan (((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I) true
      (fun u ↦ deriv F ((u : ℂ) + ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I)))
    (h2 : OscSpan (((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I) true
      (fun u ↦ deriv (deriv F) ((u : ℂ) + ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I)))
    (h3 : OscSpan (((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I) true
      (fun u ↦ deriv (deriv (deriv F)) ((u : ℂ) + ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I))) :
    IsOscOddTower (((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I) μ t q ∧
      (∀ y, DifferentiableAt ℝ (fun z ↦ q z t) y ∧ DifferentiableAt ℝ (fun z ↦ dxC q z t) y ∧
        DifferentiableAt ℝ (fun z ↦ dxC2 q z t) y) := by
  set E := Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  obtain ⟨d1, d2, d3, hdiff⟩ := osc_dx_tower isOpen_sin_ne_zero hF q (c₀ * E) δ μ t
    (fun y _ ↦ by simpa [E, mul_assoc] using hq y)
  exact ⟨⟨.congr (h0.const_mul (c₀ * E)) fun u ↦ by rw [hq, oscArg_eval_div hμ u],
    .congr (h1.const_mul (c₀ * E * (μ : ℂ))) fun u ↦ by
      rw [d1 (u / μ) (hsin_all _), oscArg_eval_div hμ u],
    .congr (h2.const_mul (c₀ * E * (μ : ℂ) ^ 2)) fun u ↦ by
      rw [d2 (u / μ) (hsin_all _), oscArg_eval_div hμ u],
    .congr (h3.const_mul (c₀ * E * (μ : ℂ) ^ 3)) fun u ↦ by
      rw [d3 (u / μ) (hsin_all _), oscArg_eval_div hμ u]⟩, fun y ↦ hdiff y (hsin_all y)⟩

private lemma osc_hsin_pair {δ μ t : ℝ} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    (∀ y : ℝ, Complex.sin ((μ : ℂ) * coordZBar δ μ y t) ≠ 0) ∧
      (∀ u : ℝ, Complex.sin ((u : ℂ) + ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I) ≠ 0) :=
  have h1 : ∀ y : ℝ, Complex.sin ((μ : ℂ) * coordZBar δ μ y t) ≠ 0 := fun y ↦ by
    simpa [coordZBar_def] using sin_oscArg_ne_zero hμ hδ ht y
  ⟨h1, fun u ↦ by simpa [oscArg_eval_div hμ u] using h1 (u / μ)⟩

private lemma isOscOddTower_oscOneSoliton (α : ℝ) {δ μ t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    let b : ℂ := ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I
    IsOscOddTower b μ t (oscOneSoliton α δ μ) ∧
      (∀ y, DifferentiableAt ℝ (fun z ↦ oscOneSoliton α δ μ z t) y ∧
        DifferentiableAt ℝ (fun z ↦ dxC (oscOneSoliton α δ μ) z t) y ∧
        DifferentiableAt ℝ (fun z ↦ dxC2 (oscOneSoliton α δ μ) z t) y) := by
  obtain ⟨hsin_all, hsin_u⟩ := osc_hsin_pair hμ hδ ht
  exact isOscOddTower_of_ansatz α δ hμ (μ : ℂ) contDiffOn_csc_open (oscOneSoliton α δ μ)
    (fun y ↦ oscOneSoliton_eq_coordZBar α δ μ y t) hsin_all
    (.congr (oscSpan_csc 1 (by decide)) fun _ ↦ pow_one _)
    (.congr ((oscSpan_csc_cot 1 (by decide)).neg) fun u ↦ by
      rw [(Complex.hasDerivAt_csc (hsin_u u)).deriv, pow_one]; ring)
    (.congr (((oscSpan_csc 3 (by decide)).const_mul 2).sub (oscSpan_csc 1 (by decide))) fun u ↦ by
      rw [Complex.deriv_deriv_csc (hsin_u u), pow_one])
    (.congr (((oscSpan_csc_cot 3 (by decide)).const_mul (-6)).add (oscSpan_csc_cot 1 (by decide)))
      fun u ↦ by rw [csc_deriv_three _ (hsin_u u), pow_one]; ring)

private lemma isOscOddTower_oscPertOdd (α : ℝ) {δ μ : ℝ} (a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    let b : ℂ := ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I
    IsOscOddTower b μ t (oscPertOdd α δ μ a) ∧
      (∀ y, DifferentiableAt ℝ (fun z ↦ oscPertOdd α δ μ a z t) y ∧
        DifferentiableAt ℝ (fun z ↦ dxC (oscPertOdd α δ μ a) z t) y ∧
        DifferentiableAt ℝ (fun z ↦ dxC2 (oscPertOdd α δ μ a) z t) y) := by
  obtain ⟨hsin_all, hsin_u⟩ := osc_hsin_pair hμ hδ ht
  exact isOscOddTower_of_ansatz α δ hμ (Complex.I * (a : ℂ)) contDiffOn_csc_mul_cot_open
    (oscPertOdd α δ μ a) (fun y ↦ oscPertOdd_eq_coordZBar α δ μ a y t) hsin_all
    (.congr (oscSpan_csc_cot 1 (by decide)) fun _ ↦ by rw [pow_one])
    (.congr ((oscSpan_csc 1 (by decide)).sub ((oscSpan_csc 3 (by decide)).const_mul 2))
      fun u ↦ by rw [csc_mul_cot_deriv_one _ (hsin_u u), pow_one])
    (.congr (((oscSpan_csc_cot 3 (by decide)).const_mul 6).sub (oscSpan_csc_cot 1 (by decide)))
      fun u ↦ by rw [Complex.deriv_deriv_csc_mul_cot (hsin_u u), pow_one]; ring)
    (.congr ((((oscSpan_csc 5 (by decide)).const_mul (-24)).add
        ((oscSpan_csc 3 (by decide)).const_mul 20)).sub (oscSpan_csc 1 (by decide)))
      fun u ↦ by rw [csc_mul_cot_deriv_three _ (hsin_u u), pow_one])

private lemma period_integral_eq_zero_of_oscSpan {b : ℂ} (hb : b.im ≠ 0) {μ : ℝ} (hμ : μ ≠ 0)
    {F : ℝ → ℂ} (hF : OscSpan b false (fun u ↦ F (u / μ))) :
    ∫ x in (-Real.pi / μ)..(Real.pi / μ), F x = 0 := by
  have hcomp := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ F (u / μ))
    (a := -Real.pi / μ) (b := Real.pi / μ) (c := μ) hμ
  rw [show (fun x : ℝ ↦ F ((μ * x) / μ)) = F from funext fun x ↦ by rw [mul_div_cancel_left₀ _ hμ],
    show μ * (-Real.pi / μ) = -Real.pi by field_simp [hμ],
    show μ * (Real.pi / μ) = Real.pi by field_simp [hμ],
    (oscSpan_integrable_and_eq hb hF).2 rfl, smul_zero] at hcomp; exact hcomp

private lemma charges_and_energy_zero_of_tower {δ μ t : ℝ} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0)
    (α κ : ℝ) {q : ℝ → ℝ → ℂ}
    (htower : IsOscOddTower (((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I) μ t q) :
    oscPeriodCharge0 μ q t = 0 ∧ oscPeriodCharge1 μ q t = 0 ∧
      oscPeriodCharge2 μ q t = 0 ∧ oscPeriodCharge3 μ q t = 0 ∧
      oscPeriodEnergy α δ κ μ q t = 0 := by
  set b : ℂ := ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I
  have hb_re : b.re = 0 := by
    rw [show b = ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I from rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring
  have hb_im : b.im ≠ 0 := by
    rw [show b.im = δ * μ ^ 3 * t by
      rw [show b = ((δ * μ ^ 3 * t : ℝ) : ℂ) * Complex.I from rfl,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring]
    exact mul_ne_zero (mul_ne_zero hδ (pow_ne_zero 3 hμ)) ht
  have hp0 : OscSpan b true (fun u ↦ parityConj q (u / μ) t) :=
    .congr (oscSpan_parityConj hb_re htower.q_odd) fun u ↦ by rw [parityConj_def, neg_div]
  have hp1 : OscSpan b true (fun u ↦ dxC (parityConj q) (u / μ) t) :=
    .congr (oscSpan_parityConj hb_re htower.dx1_odd).neg fun u ↦ by
      rw [dxC_parityConj, parityConj_def, neg_div]
  have hp2 : OscSpan b true (fun u ↦ dxC2 (parityConj q) (u / μ) t) :=
    .congr (oscSpan_parityConj hb_re htower.dx2_odd) fun u ↦ by
      rw [dxC2_parityConj, parityConj_def, neg_div]
  have hp3 : OscSpan b true (fun u ↦ dxC3 (parityConj q) (u / μ) t) :=
    .congr (oscSpan_parityConj hb_re htower.dx3_odd).neg fun u ↦ by
      rw [dxC3_parityConj, parityConj_def, neg_div]
  have hmul {f g : ℝ → ℂ} (hf : OscSpan b true f) (hg : OscSpan b true g) := oscSpan_mul hb_im hf hg
  have hmulE {f g : ℝ → ℂ} (hf : OscSpan b false f) (hg : OscSpan b false g) :=
    oscSpan_mul hb_im hf hg
  have hqqp : OscSpan b false (fun u ↦ q (u / μ) t ^ 2 * parityConj q (u / μ) t ^ 2) :=
    .congr (hmulE (hmul htower.q_odd htower.q_odd) (hmul hp0 hp0)) fun _ ↦ by ring
  have hqdx :
      OscSpan b false (fun u ↦ q (u / μ) t * dxC q (u / μ) t * parityConj q (u / μ) t ^ 2) :=
    .congr (hmulE (hmul htower.q_odd htower.dx1_odd) (hmul hp0 hp0)) fun _ ↦ by ring
  have hqpdx : OscSpan b false
      (fun u ↦ q (u / μ) t ^ 2 * parityConj q (u / μ) t * dxC (parityConj q) (u / μ) t) :=
    .congr (hmulE (hmul htower.q_odd htower.q_odd) (hmul hp0 hp1)) fun _ ↦ by ring
  exact ⟨period_integral_eq_zero_of_oscSpan hb_im hμ
      (.congr (hmul htower.q_odd hp0) fun u ↦ (chargeDensity0_def q (u / μ) t).symm),
    period_integral_eq_zero_of_oscSpan hb_im hμ
      (.congr (hmul htower.q_odd hp1).neg fun u ↦ (chargeDensity1_def q (u / μ) t).symm),
    period_integral_eq_zero_of_oscSpan hb_im hμ
      (.congr ((hmul htower.q_odd hp2).sub hqqp) fun u ↦ (chargeDensity2_def q (u / μ) t).symm),
    period_integral_eq_zero_of_oscSpan hb_im hμ
      (.congr ((hqdx.add (hqpdx.const_mul 4)).sub (hmul htower.q_odd hp3)) fun u ↦ by
        rw [chargeDensity3_def]; ring),
    period_integral_eq_zero_of_oscSpan hb_im hμ
      (.congr ((((hqqp.const_mul (2 * (κ : ℂ))).sub
        ((hmul htower.q_odd hp2).add (hmul hp0 htower.dx2_odd))).const_mul ((α : ℂ) / 2)).add
        ((((hqpdx.sub hqdx).const_mul (3 * (κ : ℂ))).sub
          ((hmul htower.q_odd hp3).sub (hmul hp0 htower.dx3_odd))).const_mul ((δ : ℂ) / 2)))
        fun u ↦ by rw [hirotaHamDensity_def]; ring)⟩

/-- Vanishing of the periodic nonlocal charges `oscPeriodCharge0`..`oscPeriodCharge3` and
periodic Hamiltonian energy `oscPeriodEnergy` for `oscOneSoliton` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharges_and_energy_oscOneSoliton (α κ : ℝ) {δ μ t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    oscPeriodCharge0 μ (oscOneSoliton α δ μ) t = 0 ∧
      oscPeriodCharge1 μ (oscOneSoliton α δ μ) t = 0 ∧
      oscPeriodCharge2 μ (oscOneSoliton α δ μ) t = 0 ∧
      oscPeriodCharge3 μ (oscOneSoliton α δ μ) t = 0 ∧
      oscPeriodEnergy α δ κ μ (oscOneSoliton α δ μ) t = 0 :=
  charges_and_energy_zero_of_tower hμ hδ ht α κ (isOscOddTower_oscOneSoliton α hμ hδ ht).1

/-- Vanishing of `oscPeriodCharge0` for `oscOneSoliton` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharge0_oscOneSoliton (α : ℝ) {δ μ t : ℝ} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    oscPeriodCharge0 μ (oscOneSoliton α δ μ) t = 0 :=
  (oscPeriodCharges_and_energy_oscOneSoliton α (-1) hμ hδ ht).1

/-- Vanishing of `oscPeriodCharge1` for `oscOneSoliton` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharge1_oscOneSoliton (α : ℝ) {δ μ t : ℝ} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    oscPeriodCharge1 μ (oscOneSoliton α δ μ) t = 0 :=
  (oscPeriodCharges_and_energy_oscOneSoliton α (-1) hμ hδ ht).2.1

/-- Vanishing of `oscPeriodCharge2` for `oscOneSoliton` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharge2_oscOneSoliton (α : ℝ) {δ μ t : ℝ} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    oscPeriodCharge2 μ (oscOneSoliton α δ μ) t = 0 :=
  (oscPeriodCharges_and_energy_oscOneSoliton α (-1) hμ hδ ht).2.2.1

/-- Vanishing of `oscPeriodCharge3` for `oscOneSoliton` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharge3_oscOneSoliton (α : ℝ) {δ μ t : ℝ} (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    oscPeriodCharge3 μ (oscOneSoliton α δ μ) t = 0 :=
  (oscPeriodCharges_and_energy_oscOneSoliton α (-1) hμ hδ ht).2.2.2.1

/-- Vanishing of `oscPeriodEnergy` for `oscOneSoliton` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodEnergy_oscOneSoliton (α κ : ℝ) {δ μ t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) : oscPeriodEnergy α δ κ μ (oscOneSoliton α δ μ) t = 0 :=
  (oscPeriodCharges_and_energy_oscOneSoliton α κ hμ hδ ht).2.2.2.2

/-- Vanishing of `oscPeriodCharge0`..`oscPeriodCharge3` and `oscPeriodEnergy` for
`oscOneSoliton + oscPertOdd` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharges_and_energy_add_oscPertOdd (α κ : ℝ) {δ μ : ℝ} (a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    let q := fun x s ↦ oscOneSoliton α δ μ x s + oscPertOdd α δ μ a x s
    oscPeriodCharge0 μ q t = 0 ∧ oscPeriodCharge1 μ q t = 0 ∧ oscPeriodCharge2 μ q t = 0 ∧
      oscPeriodCharge3 μ q t = 0 ∧ oscPeriodEnergy α δ κ μ q t = 0 :=
  have h1 := isOscOddTower_oscOneSoliton α hμ hδ ht
  have h2 := isOscOddTower_oscPertOdd α a hμ hδ ht
  charges_and_energy_zero_of_tower hμ hδ ht α κ (isOscOddTower_add h1.2 h2.2 h1.1 h2.1)

/-- Corollary for `oscOneSoliton + ε * oscPertOdd`: all periodic charges and periodic
Hamiltonian energy vanish when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharges_and_energy_add_smul_oscPertOdd (α κ : ℝ) {δ μ : ℝ} (ε a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    let q := fun x s ↦ oscOneSoliton α δ μ x s + (ε : ℂ) * oscPertOdd α δ μ a x s
    oscPeriodCharge0 μ q t = 0 ∧ oscPeriodCharge1 μ q t = 0 ∧ oscPeriodCharge2 μ q t = 0 ∧
      oscPeriodCharge3 μ q t = 0 ∧ oscPeriodEnergy α δ κ μ q t = 0 := by
  simpa only [← oscPertOdd_smul] using
    oscPeriodCharges_and_energy_add_oscPertOdd α κ (ε * a) hμ hδ ht

/-- Vanishing of `oscPeriodCharge0`..`oscPeriodCharge3` and `oscPeriodEnergy` for
`oscOneSoliton + oscPertEven` when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharges_and_energy_add_oscPertEven (α κ : ℝ) {δ μ : ℝ} (a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    let q := fun x s ↦ oscOneSoliton α δ μ x s + oscPertEven α δ μ a x s
    oscPeriodCharge0 μ q t = 0 ∧ oscPeriodCharge1 μ q t = 0 ∧ oscPeriodCharge2 μ q t = 0 ∧
      oscPeriodCharge3 μ q t = 0 ∧ oscPeriodEnergy α δ κ μ q t = 0 := by
  simpa only [show (fun x s ↦ oscOneSoliton α δ μ x s + oscPertEven α δ μ a x s) =
      fun x s ↦ (1 + Complex.I * (a : ℂ) / (μ : ℂ)) * oscOneSoliton α δ μ x s from
    funext fun x ↦ funext fun s ↦ by rw [oscPertEven_eq_mul_oscOneSoliton α δ hμ]; ring] using
    charges_and_energy_zero_of_tower hμ hδ ht α κ
      (isOscOddTower_const_mul _ (isOscOddTower_oscOneSoliton α hμ hδ ht).1)

/-- Corollary for `oscOneSoliton + ε * oscPertEven`: all periodic charges and periodic
Hamiltonian energy vanish when `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem oscPeriodCharges_and_energy_add_smul_oscPertEven (α κ : ℝ) {δ μ : ℝ} (ε a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    let q := fun x s ↦ oscOneSoliton α δ μ x s + (ε : ℂ) * oscPertEven α δ μ a x s
    oscPeriodCharge0 μ q t = 0 ∧ oscPeriodCharge1 μ q t = 0 ∧ oscPeriodCharge2 μ q t = 0 ∧
      oscPeriodCharge3 μ q t = 0 ∧ oscPeriodEnergy α δ κ μ q t = 0 := by
  simpa only [← oscPertEven_smul] using
    oscPeriodCharges_and_energy_add_oscPertEven α κ (ε * a) hμ hδ ht

/-! ### Figure 2 parameter witnesses (`Stsolodd.pdf`, `Stsoleven.pdf`) -/

/-- Smoothness (`ContDiff ℝ ⊤`) of `oscOneSoliton`, `oscPertOdd`, and `oscPertEven` in `x : ℝ`
whenever `μ ≠ 0, δ ≠ 0, t ≠ 0`. -/
theorem osc_contDiff_of_ne_zero (α : ℝ) {δ μ : ℝ} (a : ℝ) {t : ℝ}
    (hμ : μ ≠ 0) (hδ : δ ≠ 0) (ht : t ≠ 0) :
    ContDiff ℝ ⊤ (fun x ↦ oscOneSoliton α δ μ x t) ∧
      ContDiff ℝ ⊤ (fun x ↦ oscPertOdd α δ μ a x t) ∧
      ContDiff ℝ ⊤ (fun x ↦ oscPertEven α δ μ a x t) := by
  let arg : ℝ → ℂ := fun x ↦ (μ : ℂ) * ((x : ℂ) + Complex.I * (δ : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))
  have harg : ContDiff ℝ ⊤ arg := contDiff_const.mul (Complex.ofRealCLM.contDiff.add contDiff_const)
  have hsin_inv : ContDiff ℝ ⊤ (fun x ↦ (Complex.sin (arg x))⁻¹) :=
    ((Complex.contDiff_sin.restrict_scalars ℝ).comp harg).inv (sin_oscArg_ne_zero hμ hδ ht)
  have hcsc : ContDiff ℝ ⊤ (fun x ↦ Complex.csc (arg x)) := by
    simpa only [Complex.csc_def] using hsin_inv
  have hcot : ContDiff ℝ ⊤ (fun x ↦ Complex.cot (arg x)) := by
    rw [show (fun x ↦ Complex.cot (arg x)) = fun x ↦ Complex.cos (arg x) * (Complex.sin (arg x))⁻¹
      from funext fun x ↦ (Complex.cot_eq_cos_div_sin _).trans (div_eq_mul_inv _ _)]
    exact ((Complex.contDiff_cos.restrict_scalars ℝ).comp harg).mul hsin_inv
  have h1 : ContDiff ℝ ⊤ (fun x ↦ oscOneSoliton α δ μ x t) := by
    simpa only [oscOneSoliton_def] using contDiff_const.mul hcsc
  refine ⟨h1, ?_, ?_⟩
  · rw [show (fun x ↦ oscPertOdd α δ μ a x t) = fun x ↦
        (Complex.I * (a : ℂ) * Complex.exp (-Complex.I * (α : ℂ) * (μ : ℂ) ^ 2 * (t : ℂ))) *
          (Complex.csc (arg x) * Complex.cot (arg x)) from
      funext fun x ↦ by rw [oscPertOdd_def]; ring]
    exact contDiff_const.mul (hcsc.mul hcot)
  · simpa only [oscPertEven_eq_mul_oscOneSoliton α δ hμ] using contDiff_const.mul h1

/-- Figure 2 (`Stsolodd.pdf`, `Stsoleven.pdf`, `μ = -0.5, α = 0.3, δ = 4`) witnesses at all six
plotted times `t ∈ {0.5, 1.5, 2.5, 3.5, 4.5, 5.5}`: global smoothness, nonlinear and linearized
PDE solvability, `2π`-periodicity of moduli, and vanishing periodic charges and energy. -/
theorem fig2_witness_at_times :
    let α : ℝ := 3 / 10; let δ : ℝ := 4; let μ : ℝ := -(1 / 2)
    let ε_odd : ℝ := 1 / 50; let ε_even : ℝ := 1 / 5
    ∀ t ∈ ({1 / 2, 3 / 2, 5 / 2, 7 / 2, 9 / 2, 11 / 2} : Set ℝ),
      ContDiff ℝ ⊤ (fun x ↦ oscOneSoliton α δ μ x t) ∧
      ContDiff ℝ ⊤ (fun x ↦ oscOneSoliton α δ μ x t + (ε_odd : ℂ) * oscPertOdd α δ μ 1 x t) ∧
      ContDiff ℝ ⊤ (fun x ↦ oscOneSoliton α δ μ x t + (ε_even : ℂ) * oscPertEven α δ μ 1 x t) ∧
      (∀ x, hirotaResidual α δ (-1) (oscOneSoliton α δ μ) x t = 0 ∧
        hirotaLinResidual α δ (-1) (oscOneSoliton α δ μ) (oscPertOdd α δ μ 1) x t = 0 ∧
        hirotaLinResidual α δ (-1) (oscOneSoliton α δ μ) (oscPertEven α δ μ 1) x t = 0 ∧
        ‖oscOneSoliton α δ μ (x - 2 * Real.pi) t‖ = ‖oscOneSoliton α δ μ x t‖ ∧
        ‖oscOneSoliton α δ μ (x - 2 * Real.pi) t +
            (ε_odd : ℂ) * oscPertOdd α δ μ 1 (x - 2 * Real.pi) t‖ =
          ‖oscOneSoliton α δ μ x t + (ε_odd : ℂ) * oscPertOdd α δ μ 1 x t‖ ∧
        ‖oscOneSoliton α δ μ (x - 2 * Real.pi) t +
            (ε_even : ℂ) * oscPertEven α δ μ 1 (x - 2 * Real.pi) t‖ =
          ‖oscOneSoliton α δ μ x t + (ε_even : ℂ) * oscPertEven α δ μ 1 x t‖) ∧
      oscPeriodEnergy α δ (-1) μ (oscOneSoliton α δ μ) t = 0 ∧
      oscPeriodEnergy α δ (-1) μ
        (fun y s ↦ oscOneSoliton α δ μ y s + (ε_odd : ℂ) * oscPertOdd α δ μ 1 y s) t = 0 ∧
      oscPeriodEnergy α δ (-1) μ
        (fun y s ↦ oscOneSoliton α δ μ y s + (ε_even : ℂ) * oscPertEven α δ μ 1 y s) t = 0 := by
  intro α δ μ ε_odd ε_even t ht
  have hμ : μ ≠ 0 := by norm_num [μ]
  have hδ : δ ≠ 0 := by norm_num [δ]
  have ht0 : t ≠ 0 := by rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  obtain ⟨hcd0, hcd1, hcd2⟩ := osc_contDiff_of_ne_zero α 1 hμ hδ ht0
  have hshift : Real.pi / μ = -2 * Real.pi := by dsimp only [μ]; ring
  refine ⟨hcd0, hcd0.add (contDiff_const.mul hcd1), hcd0.add (contDiff_const.mul hcd2),
    fun x ↦ ⟨oscOneSoliton_sol_of_ne_zero α hμ hδ ht0 x,
      oscPertOdd_linSol_of_ne_zero α 1 hμ hδ ht0 x,
      oscPertEven_linSol_of_ne_zero α 1 hμ hδ ht0 x,
      by simpa [hshift, sub_eq_add_neg] using oscOneSoliton_norm_periodic_pi α δ hμ x t,
      by simpa [hshift, sub_eq_add_neg] using
        oscOneSoliton_add_pertOdd_norm_periodic_pi α δ hμ ε_odd 1 x t,
      by simpa [hshift, sub_eq_add_neg] using
        oscOneSoliton_add_pertEven_norm_periodic_pi α δ hμ ε_even 1 x t⟩,
    oscPeriodEnergy_oscOneSoliton α (-1) hμ hδ ht0,
    (oscPeriodCharges_and_energy_add_smul_oscPertOdd α (-1) ε_odd 1 hμ hδ ht0).2.2.2.2,
    (oscPeriodCharges_and_energy_add_smul_oscPertEven α (-1) ε_even 1 hμ hδ ht0).2.2.2.2⟩

/-- Figure 2 genuine-perturbation, decay, and non-triviality witness for
`μ = -0.5, α = 0.3, δ = 4`, `ε_odd = 0.02`, `ε_even = 0.2`. -/
theorem fig2_decay_and_genuine_perturbations :
    let α : ℝ := 3 / 10; let δ : ℝ := 4; let μ : ℝ := -(1 / 2)
    let ε_odd : ℝ := 1 / 50; let ε_even : ℝ := 1 / 5
    ¬ IsHirotaSol α δ (-1)
        (fun x t ↦ oscOneSoliton α δ μ x t + (ε_odd : ℂ) * oscPertOdd α δ μ 1 x t) ∧
      ¬ IsHirotaSol α δ (-1)
        (fun x t ↦ oscOneSoliton α δ μ x t + (ε_even : ℂ) * oscPertEven α δ μ 1 x t) ∧
      (∀ x, Tendsto (fun t : ℝ ↦ ‖oscOneSoliton α δ μ x t‖) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ ‖oscPertOdd α δ μ 1 x t‖) atTop (𝓝 0) ∧
        Tendsto (fun t : ℝ ↦ ‖oscPertEven α δ μ 1 x t‖) atTop (𝓝 0)) ∧
      0 < ‖oscOneSoliton α δ μ 0 (1 / 2)‖ := by
  intro α δ μ ε_odd ε_even
  have hμ : μ ≠ 0 := by norm_num [μ]
  have hδ : δ ≠ 0 := by norm_num [δ]
  refine ⟨oscPertOdd_not_isHirotaSol α δ hμ (by norm_num [ε_odd]) one_ne_zero
      (Or.inl (by norm_num [α])),
    oscPertEven_not_isHirotaSol α δ hμ (by norm_num [ε_even]) one_ne_zero
      (Or.inl (by norm_num [α])),
    fun x ↦ ⟨tendsto_norm_oscOneSoliton_atTop α hμ hδ x,
      tendsto_norm_oscPertOdd_atTop α 1 x hμ hδ,
      tendsto_norm_oscPertEven_atTop α 1 x hμ hδ⟩, ?_⟩
  rw [norm_pos_iff, oscOneSoliton_def]
  exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hμ) (Complex.exp_ne_zero _))
    (by rw [Complex.csc_def]; exact inv_ne_zero (sin_oscArg_ne_zero hμ hδ (by norm_num) 0))

end Papers.arxiv_2112_12206

end

end
