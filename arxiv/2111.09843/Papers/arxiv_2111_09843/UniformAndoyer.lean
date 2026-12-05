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
public import Papers.arxiv_2111_09843.UniformBeam
public import PaperLib.Dynamics.Hamiltonian.Andoyer
public import TauCeti.Geometry.Symplectic.Hamiltonian.Standard
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Reduction of the Uniform-Beam Model to the Andoyer Hamiltonian

This module bridges the radial core pulsation model (`CorePulsation`) and the averaged particle
Hamiltonian (`UniformBeam`) to the $k = 2$ Andoyer Hamiltonian (`Dynamics.andoyerHamiltonianTwo`
and `Dynamics.andoyerCartesian`), and formalizes the parameter limits, bounds, and phase-space
portrait classification under standard Lean axioms.

## Main Definitions

- `Papers.arxiv_2111_09843.uniformAndoyerScale`: action rescaling factor `η = 32 * Δ / 3`.
- `Papers.arxiv_2111_09843.uniformDeltaExact`: exact resonance proximity parameter `δ` obtained
  from rescaling the first-order averaged Hamiltonian `uniformAveragedHamiltonian`.
- `Papers.arxiv_2111_09843.uniformDeltaPaper`: resonance proximity parameter including the
  second-order DC shift `b * Δ / (2 * (b + 2))`.

## Main Results

- Tune-depression evaluations (`tuneDepression_three`, `tuneDepression_one_point_eight_bounds`),
  inverse-square approximation error bounds (`coreAnharmonicSolution_inv_sq_bound`,
  `uniformQuarticHamiltonian_sub_linearized_bound`), and the zero-coupling limit
  (`uniformActionAngleHamiltonian_zero_limit`).
- Exact symplectic action-scaling and time-rescaling reduction of `uniformAveragedHamiltonian` to
  `Dynamics.andoyerHamiltonianTwo` (`uniformAveragedHamiltonian_eq_andoyer`,
  `hamiltonianVectorField_uniformAveragedHamiltonian_actionScale`).
- Exact relation and difference bound between `uniformDeltaPaper` and `uniformDeltaExact`,
  together with the second-order inverse-square DC coefficient `b / (b + 2)`
  (`uniformDeltaPaper_eq_exact_add`, `coreAnharmonic_inv_sq_dc_coeff`,
  `uniformAveragedHamiltonian_dc_eq_andoyer`).
- Emittance-dominated (`b → 0⁺`) and space-charge-dominated (`b → ∞`) limits, positivity and
  `[0, 2]` bounds on `0 < Δ ≤ 0.4`, and inner-circulation classification via
  `Dynamics.andoyerRegime_classification` (`uniformAndoyer_innerCirculation`,
  `andoyer_figure_panels`).
-/

public section

namespace Papers.arxiv_2111_09843

/-! ## Bridging Core Pulsation to the Uniform Particle Hamiltonian -/

/-- Exact value `1 / 2` of the space-charge tune-depression ratio at `b = 3`. -/
theorem tuneDepression_three : tuneDepression 3 = 1 / 2 := by
  rw [tuneDepression_apply, show (1 : ℝ) + 3 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Bracket `(0.59, 0.61)` for the space-charge tune-depression ratio at `b = 1.8`. -/
theorem tuneDepression_one_point_eight_bounds :
    (0.59 : ℝ) < tuneDepression (1.8 : ℝ) ∧ tuneDepression (1.8 : ℝ) < 0.61 := by
  rw [tuneDepression_apply]
  have hsqrt_pos : 0 < Real.sqrt (1 + 1.8) := Real.sqrt_pos.mpr (by norm_num)
  have hlt : Real.sqrt (1 + 1.8) < 1 / 0.59 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hgt : 1 / 0.61 < Real.sqrt (1 + 1.8) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hsqrt_pos]
    have hmul := mul_lt_mul_of_pos_left hlt (by norm_num : (0 : ℝ) < 0.59)
    linarith [show (0.59 : ℝ) * (1 / 0.59) = 1 by norm_num]
  · rw [div_lt_iff₀ hsqrt_pos]
    have hmul := mul_lt_mul_of_pos_left hgt (by norm_num : (0 : ℝ) < 0.61)
    linarith [show (0.61 : ℝ) * (1 / 0.61) = 1 by norm_num]

/-- Exact value `coreOmega 0 = 2` of the core oscillation frequency at zero space charge. -/
theorem coreOmega_zero : coreOmega 0 = 2 := by
  rw [coreOmega_apply, show 2 * ((2 : ℝ) + 0) / (1 + 0) = 2 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

/-- For `b ≥ 0` and `|Δ| ≤ 1 / 4`, the anharmonic core displacement satisfies `|ρ(t)| ≤ 1 / 2`
and the inverse-square core factor `(1 + ρ(t))⁻²` agrees with `1 + 2 Δ cos(ω t)` up to
`27 Δ²`. -/
theorem coreAnharmonicSolution_inv_sq_bound {b Δ t : ℝ} (hb : 0 ≤ b) (hΔ : |Δ| ≤ 1 / 4) :
    |coreAnharmonicSolution b Δ Real.pi t| ≤ 1 / 2 ∧
      |(1 + coreAnharmonicSolution b Δ Real.pi t) ^ (-2 : ℤ) -
        (1 + 2 * Δ * Real.cos (coreOmega b * t))| ≤ 27 * Δ ^ 2 := by
  have hb1 : -1 < b := by linarith
  have hω : coreOmega b ≠ 0 := (coreOmega_pos hb1).ne'
  set p := coreZeta b ^ 2 * anharmonicPerturb b Δ Real.pi t
  have hrat_le : (coreZeta b / coreOmega b) ^ 2 ≤ 3 / 2 := by
    rw [coreZeta_sq_div_coreOmega_sq hb1, div_le_iff₀ (by linarith : 0 < 2 * (2 + b))]
    linarith
  have hp_eq : p = (coreZeta b / coreOmega b) ^ 2 * Δ ^ 2 *
      (1 / 2 - 1 / 6 * Real.cos (2 * (coreOmega b * t + Real.pi))) := by
    dsimp only [p]
    rw [anharmonicPerturb_apply, div_pow]
    field_simp [hω]
  have hp_bound : |p| ≤ Δ ^ 2 := by
    rw [hp_eq, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
    have hcos : |Real.cos (2 * (coreOmega b * t + Real.pi))| ≤ 1 := Real.abs_cos_le_one _
    have htrig : |1 / 2 - 1 / 6 * Real.cos (2 * (coreOmega b * t + Real.pi))| ≤ 2 / 3 := by
      calc |1 / 2 - 1 / 6 * Real.cos (2 * (coreOmega b * t + Real.pi))|
          ≤ |(1 / 2 : ℝ)| + |1 / 6 * Real.cos (2 * (coreOmega b * t + Real.pi))| :=
            abs_sub _ _
        _ = 1 / 2 + 1 / 6 * |Real.cos (2 * (coreOmega b * t + Real.pi))| := by
            rw [abs_of_pos (by norm_num), abs_mul, abs_of_pos (by norm_num)]
        _ ≤ 1 / 2 + 1 / 6 * 1 := by gcongr
        _ = 2 / 3 := by norm_num
    calc (coreZeta b / coreOmega b) ^ 2 * Δ ^ 2 *
          |1 / 2 - 1 / 6 * Real.cos (2 * (coreOmega b * t + Real.pi))|
        ≤ (3 / 2) * Δ ^ 2 * (2 / 3) := by gcongr
      _ = Δ ^ 2 := by ring
  set ρ := coreAnharmonicSolution b Δ Real.pi t
  have hρ_eq : ρ = -Δ * Real.cos (coreOmega b * t) + p := by
    dsimp only [ρ, p]
    rw [coreAnharmonicSolution_apply, Real.cos_add_pi]
    ring
  have hρ_le_lin : |ρ| ≤ 5 / 4 * |Δ| := by
    have hcos1 : |Real.cos (coreOmega b * t)| ≤ 1 := Real.abs_cos_le_one _
    have hΔ2 : Δ ^ 2 ≤ 1 / 4 * |Δ| := by
      rw [← sq_abs]
      nlinarith [abs_nonneg Δ]
    calc |ρ| = |-Δ * Real.cos (coreOmega b * t) + p| := by rw [hρ_eq]
      _ ≤ |-Δ * Real.cos (coreOmega b * t)| + |p| := abs_add_le _ _
      _ = |Δ| * |Real.cos (coreOmega b * t)| + |p| := by rw [abs_mul, abs_neg]
      _ ≤ |Δ| * 1 + Δ ^ 2 := add_le_add (mul_le_mul_of_nonneg_left hcos1 (abs_nonneg Δ)) hp_bound
      _ ≤ |Δ| + 1 / 4 * |Δ| := by linarith
      _ = 5 / 4 * |Δ| := by ring
  have hρ_half : |ρ| ≤ 1 / 2 := by linarith
  refine ⟨hρ_half, ?_⟩
  have hid : (1 + ρ) ^ (-2 : ℤ) - (1 + 2 * Δ * Real.cos (coreOmega b * t)) =
      ((1 + ρ) ^ (-2 : ℤ) - (1 - 2 * ρ)) - 2 * p := by
    rw [hρ_eq]
    ring
  rw [hid]
  have hlin := inv_sq_linear_approx_bound hρ_half
  have hρ_sq : ρ ^ 2 ≤ 25 / 16 * Δ ^ 2 := by
    have hsq : |ρ| ^ 2 ≤ (5 / 4 * |Δ|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hρ_le_lin 2
    rw [sq_abs] at hsq
    calc ρ ^ 2 ≤ 25 / 16 * |Δ| ^ 2 := by linarith
      _ = 25 / 16 * Δ ^ 2 := by rw [sq_abs]
  calc |((1 + ρ) ^ (-2 : ℤ) - (1 - 2 * ρ)) - 2 * p|
      ≤ |(1 + ρ) ^ (-2 : ℤ) - (1 - 2 * ρ)| + |2 * p| := abs_sub _ _
    _ ≤ 16 * ρ ^ 2 + 2 * |p| := by
        gcongr
        rw [abs_mul, abs_of_pos (by norm_num)]
    _ ≤ 16 * (25 / 16 * Δ ^ 2) + 2 * Δ ^ 2 := by gcongr
    _ = 27 * Δ ^ 2 := by ring

/-- Quadratic error bound comparing the quartic particle Hamiltonian evaluated on the anharmonic
core radius `1 + ρ(t)` against the first-order linearized Hamiltonian. -/
theorem uniformQuarticHamiltonian_sub_linearized_bound {b Δ t : ℝ} (hb : 0 ≤ b)
    (hΔ : |Δ| ≤ 1 / 4) (z : ℝ × ℝ) :
    |uniformQuarticHamiltonian b (1 + coreAnharmonicSolution b Δ Real.pi t) z -
        uniformLinearizedHamiltonian b Δ t z| ≤ 27 / 2 * Δ ^ 2 * z.1 ^ 2 := by
  have hb_ne : b ≠ -1 := by linarith
  have h1b_pos : 0 < 1 + b := by linarith
  obtain ⟨hρ_half, hinv⟩ := coreAnharmonicSolution_inv_sq_bound (t := t) hb hΔ
  set ρ := coreAnharmonicSolution b Δ Real.pi t
  have h1ρ_pos : 0 < 1 + ρ := by linarith [abs_le.mp hρ_half]
  have hdiff : uniformQuarticHamiltonian b (1 + ρ) z - uniformLinearizedHamiltonian b Δ t z =
      -(b / (1 + b)) * (z.1 ^ 2 / 2) *
        ((1 + ρ) ^ (-2 : ℤ) - (1 + 2 * Δ * Real.cos (coreOmega b * t))) := by
    rw [← uniformQuarticHamiltonian_linearized_eq hb_ne Δ t z, uniformQuarticHamiltonian_apply,
      zpow_neg, zpow_two]
    field_simp [h1b_pos.ne', h1ρ_pos.ne']
    ring
  rw [hdiff, abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ b / (1 + b)),
    abs_of_nonneg (by positivity : 0 ≤ z.1 ^ 2 / 2)]
  have hb_le : b / (1 + b) ≤ 1 := (div_le_one h1b_pos).mpr (by linarith)
  calc b / (1 + b) * (z.1 ^ 2 / 2) *
        |(1 + ρ) ^ (-2 : ℤ) - (1 + 2 * Δ * Real.cos (coreOmega b * t))|
      ≤ 1 * (z.1 ^ 2 / 2) * (27 * Δ ^ 2) := by gcongr
    _ = 27 / 2 * Δ ^ 2 * z.1 ^ 2 := by ring

/-- Zero-coupling limit `b = 0, Δ = 0` of the action-angle Hamiltonian: `H_p = Ψ`,
`∂_Ψ H_p = 1`, and `coreOmega 0 = 2`, showing that `2 ψ - ω t` is the slow resonant angle. -/
theorem uniformActionAngleHamiltonian_zero_limit (t ψ Ψ : ℝ) :
    uniformActionAngleHamiltonian 0 0 t ψ Ψ = Ψ ∧
      deriv (fun Ψ' ↦ uniformActionAngleHamiltonian 0 0 t ψ Ψ') Ψ = 1 ∧
      coreOmega 0 = 2 := by
  have hfun : (fun Ψ' ↦ uniformActionAngleHamiltonian 0 0 t ψ Ψ') = id := by
    funext Ψ'
    simp [uniformActionAngleHamiltonian_apply]
  refine ⟨by simp [uniformActionAngleHamiltonian_apply], ?_, coreOmega_zero⟩
  rw [hfun]
  exact (hasDerivAt_id Ψ).deriv

/-! ## Reduction to the Andoyer Model -/

/-- Canonical action-rescaling factor `η = 32 Δ / 3` reducing the averaged uniform-beam
Hamiltonian to the `k = 2` Andoyer normal form. -/
noncomputable def uniformAndoyerScale (Δ : ℝ) : ℝ := 32 * Δ / 3

/-- Defining equation for `uniformAndoyerScale`. -/
theorem uniformAndoyerScale_def : uniformAndoyerScale = fun Δ ↦ 32 * Δ / 3 := by rfl

/-- Evaluation lemma for `uniformAndoyerScale`. -/
@[simp]
theorem uniformAndoyerScale_apply (Δ : ℝ) : uniformAndoyerScale Δ = 32 * Δ / 3 := by rfl

/-- Coefficient-matching equivalence characterizing `η = uniformAndoyerScale Δ` for `b > 0`. -/
theorem uniformAndoyerScale_iff {b : ℝ} (hb : 0 < b) (η Δ : ℝ) :
    3 * b * η / (32 * (1 + b)) = b * Δ / (1 + b) ↔ η = uniformAndoyerScale Δ := by
  have h1b : 1 + b ≠ 0 := by linarith
  rw [uniformAndoyerScale_apply]
  constructor <;> intro h
  · field_simp [hb.ne', h1b] at h
    linarith
  · rw [h]
    field_simp [h1b]

/-- Exact Andoyer resonance proximity parameter `δ` arising from action- and time-rescaling of
`uniformAveragedHamiltonian`. -/
noncomputable def uniformDeltaExact (b Δ : ℝ) : ℝ :=
  ((coreOmega b - 2) + b * (coreOmega b - 1)) / (2 * b * Δ) - 1 / 2

/-- Defining equation for `uniformDeltaExact`. -/
theorem uniformDeltaExact_def :
    uniformDeltaExact = fun b Δ ↦
      ((coreOmega b - 2) + b * (coreOmega b - 1)) / (2 * b * Δ) - 1 / 2 := by rfl

/-- Evaluation lemma for `uniformDeltaExact`. -/
@[simp]
theorem uniformDeltaExact_apply (b Δ : ℝ) :
    uniformDeltaExact b Δ =
      ((coreOmega b - 2) + b * (coreOmega b - 1)) / (2 * b * Δ) - 1 / 2 := by rfl

/-- Exact reduction of `uniformAveragedHamiltonian` under action scaling `Φ = η Γ` and time
rescaling `2 (1 + b) / (b Δ)` to `Dynamics.andoyerHamiltonianTwo (uniformDeltaExact b Δ)`. -/
theorem uniformAveragedHamiltonian_eq_andoyer {b Δ η : ℝ} (hb : 0 < b) (hΔ : Δ ≠ 0)
    (hη : η = uniformAndoyerScale Δ) (γ Γ : ℝ) :
    2 * (1 + b) / (b * Δ * η) * uniformAveragedHamiltonian b Δ γ (η * Γ) =
      Dynamics.andoyerHamiltonianTwo (uniformDeltaExact b Δ) γ Γ := by
  subst hη
  have h1b : 1 + b ≠ 0 := by linarith
  rw [uniformAndoyerScale_apply, uniformAveragedHamiltonian_apply,
    Dynamics.andoyerHamiltonianTwo_apply, uniformDeltaExact_apply]
  field_simp [hb.ne', hΔ, h1b]
  ring

/-- Reduction of `uniformAveragedHamiltonian` to the general `k = 2` Andoyer Hamiltonian
`Dynamics.andoyerHamiltonian 2` on the physical action domain `0 ≤ Γ`. -/
theorem uniformAveragedHamiltonian_eq_andoyer_two {b Δ η : ℝ} (hb : 0 < b) (hΔ : Δ ≠ 0)
    (hη : η = uniformAndoyerScale Δ) {γ Γ : ℝ} (hΓ : 0 ≤ Γ) :
    2 * (1 + b) / (b * Δ * η) * uniformAveragedHamiltonian b Δ γ (η * Γ) =
      Dynamics.andoyerHamiltonian 2 (uniformDeltaExact b Δ) γ Γ := by
  rw [uniformAveragedHamiltonian_eq_andoyer hb hΔ hη γ Γ,
    ← Dynamics.andoyerHamiltonian_two_eq (uniformDeltaExact b Δ) γ Γ hΓ]

/-- The action scaling `(γ, Γ) ↦ (γ, η Γ)` is conformally symplectic for
`TauCeti.stdSymplecticForm` with multiplier `η`. -/
theorem stdSymplecticForm_actionScale (η : ℝ) (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm (V := ℝ) (u.1, η * u.2) (v.1, η * v.2) =
      η * TauCeti.stdSymplecticForm (V := ℝ) u v := by
  simp only [TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial]
  ring

private noncomputable def actionScaleCLM (η : ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (η • ContinuousLinearMap.snd ℝ ℝ ℝ)

private theorem actionScaleCLM_apply (η : ℝ) (z : ℝ × ℝ) :
    actionScaleCLM η z = (z.1, η * z.2) := rfl

private theorem differentiable_uniformAveragedHamiltonian (b Δ : ℝ) :
    Differentiable ℝ (fun w : ℝ × ℝ ↦ uniformAveragedHamiltonian b Δ w.1 w.2) := by
  have hfun : (fun w : ℝ × ℝ ↦ uniformAveragedHamiltonian b Δ w.1 w.2) =
      fun w : ℝ × ℝ ↦ ((2 + b) / (2 * (1 + b)) - coreOmega b / 2) * w.2 +
        3 * b / (32 * (1 + b)) * w.2 ^ 2 + b * Δ / (2 * (1 + b)) * w.2 * Real.cos (2 * w.1) :=
    funext fun w ↦ uniformAveragedHamiltonian_apply b Δ w.1 w.2
  rw [hfun]
  fun_prop

private theorem differentiable_andoyerHamiltonianTwo (δ : ℝ) :
    Differentiable ℝ (fun w : ℝ × ℝ ↦ Dynamics.andoyerHamiltonianTwo δ w.1 w.2) := by
  have hfun : (fun w : ℝ × ℝ ↦ Dynamics.andoyerHamiltonianTwo δ w.1 w.2) =
      fun w : ℝ × ℝ ↦ -(1 + 2 * δ) * w.2 + 2 * w.2 ^ 2 + w.2 * Real.cos (2 * w.1) :=
    funext fun w ↦ Dynamics.andoyerHamiltonianTwo_apply δ w.1 w.2
  rw [hfun]
  fun_prop

/-- Symplectic action-scaling and time-rescaling correspondence for Hamiltonian vector fields:
for `b > 0`, `Δ ≠ 0`, and `η = uniformAndoyerScale Δ`, the Hamiltonian vector field of
`uniformAveragedHamiltonian` at `(γ, η Γ)` equals the pushforward under `(γ, Γ) ↦ (γ, η Γ)` of
`(b Δ / (2 (1 + b)))` times the Hamiltonian vector field of `Dynamics.andoyerHamiltonianTwo`. -/
theorem hamiltonianVectorField_uniformAveragedHamiltonian_actionScale {b Δ η : ℝ} (hb : 0 < b)
    (hΔ : Δ ≠ 0) (hη : η = uniformAndoyerScale Δ) (z : ℝ × ℝ) :
    let H : ℝ × ℝ → ℝ := fun w ↦ uniformAveragedHamiltonian b Δ w.1 w.2
    let K : ℝ × ℝ → ℝ := fun w ↦ Dynamics.andoyerHamiltonianTwo (uniformDeltaExact b Δ) w.1 w.2
    let XH := (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField H (z.1, η * z.2)
    let XK := (TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField K z
    XH = (b * Δ / (2 * (1 + b)) * XK.1, η * (b * Δ / (2 * (1 + b)) * XK.2)) := by
  intro H K XH XK
  have h1b : 1 + b ≠ 0 := by linarith
  have hη_ne : η ≠ 0 := by
    rw [hη, uniformAndoyerScale_apply]
    exact div_ne_zero (mul_ne_zero (by norm_num) hΔ) (by norm_num)
  set c := b * Δ / (2 * (1 + b))
  set S := actionScaleCLM η
  have hcomp : (fun w : ℝ × ℝ ↦ H (S w)) = fun w : ℝ × ℝ ↦ (c * η) * K w := by
    funext w
    have hred := uniformAveragedHamiltonian_eq_andoyer hb hΔ hη w.1 w.2
    have hmul : (c * η) * (2 * (1 + b) / (b * Δ * η) * H (S w)) = (c * η) * K w := by
      dsimp only [H, K, S]
      rw [actionScaleCLM_apply]
      exact congrArg ((c * η) * ·) hred
    have hid : (c * η) * (2 * (1 + b) / (b * Δ * η) * H (S w)) = H (S w) := by
      dsimp only [c]
      field_simp [hb.ne', hΔ, hη_ne, h1b]
    rwa [hid] at hmul
  have hLHS : HasFDerivAt (fun w : ℝ × ℝ ↦ H (S w)) ((fderiv ℝ H (S z)).comp S) z :=
    (differentiable_uniformAveragedHamiltonian b Δ (S z)).hasFDerivAt.comp z S.hasFDerivAt
  have hRHS : HasFDerivAt (fun w : ℝ × ℝ ↦ (c * η) * K w) ((c * η) • fderiv ℝ K z) z :=
    (differentiable_andoyerHamiltonianTwo (uniformDeltaExact b Δ) z).hasFDerivAt.const_mul (c * η)
  rw [hcomp] at hLHS
  have hfderiv : (fderiv ℝ H (S z)).comp S = (c * η) • fderiv ℝ K z := hLHS.unique hRHS
  change XH = S (c • XK)
  symm
  dsimp only [XH]
  rw [show (z.1, η * z.2) = S z from rfl,
    (TauCeti.stdSymplecticForm (V := ℝ)).eq_hamiltonianVectorField_iff H (S z) (S (c • XK))]
  intro w
  let v : ℝ × ℝ := (w.1, w.2 / η)
  have hv : S v = w := Prod.ext rfl (mul_div_cancel₀ w.2 hη_ne)
  rw [← hv]
  calc TauCeti.stdSymplecticForm (V := ℝ) (S (c • XK)) (S v)
      = η * TauCeti.stdSymplecticForm (V := ℝ) (c • XK) v :=
        stdSymplecticForm_actionScale η (c • XK) v
    _ = η * (c * TauCeti.stdSymplecticForm (V := ℝ) XK v) := by
        simp only [TauCeti.stdSymplecticForm_apply, RCLike.inner_apply, conj_trivial,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
    _ = (c * η) * fderiv ℝ K z v := by
        rw [TauCeti.SymplecticForm.apply_hamiltonianVectorField]; ring
    _ = ((c * η) • fderiv ℝ K z) v := by simp [smul_eq_mul]
    _ = ((fderiv ℝ H (S z)).comp S) v := by rw [← hfderiv]
    _ = fderiv ℝ H (S z) (S v) := rfl

/-- Time-rescaled integral-curve correspondence: any integral curve `γ_K(τ)` of
`Dynamics.andoyerHamiltonianTwo (uniformDeltaExact b Δ)` maps under `τ = (b Δ / (2 (1 + b))) t`
and `(γ, Γ) ↦ (γ, η Γ)` to an integral curve of `uniformAveragedHamiltonian`. -/
theorem hasDerivAt_uniformAveragedHamiltonian_of_andoyer_integralCurve {b Δ η : ℝ} (hb : 0 < b)
    (hΔ : Δ ≠ 0) (hη : η = uniformAndoyerScale Δ) {γK : ℝ → ℝ × ℝ} {t : ℝ}
    (hγK : HasDerivAt γK ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
      (fun w ↦ Dynamics.andoyerHamiltonianTwo (uniformDeltaExact b Δ) w.1 w.2)
        (γK (b * Δ / (2 * (1 + b)) * t))) (b * Δ / (2 * (1 + b)) * t)) :
    HasDerivAt (fun s ↦ ((γK (b * Δ / (2 * (1 + b)) * s)).1,
        η * (γK (b * Δ / (2 * (1 + b)) * s)).2))
      ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w ↦ uniformAveragedHamiltonian b Δ w.1 w.2)
          ((γK (b * Δ / (2 * (1 + b)) * t)).1, η * (γK (b * Δ / (2 * (1 + b)) * t)).2)) t := by
  set c := b * Δ / (2 * (1 + b))
  have ht : HasDerivAt (fun s : ℝ ↦ c * s) c t :=
    ((hasDerivAt_id t).const_mul c).congr_deriv (by ring)
  have hcomp : HasDerivAt (fun s ↦ γK (c * s))
      (c • ((TauCeti.stdSymplecticForm (V := ℝ)).hamiltonianVectorField
        (fun w ↦ Dynamics.andoyerHamiltonianTwo (uniformDeltaExact b Δ) w.1 w.2)
          (γK (c * t)))) t :=
    hγK.scomp t ht
  have hS := (actionScaleCLM η).hasFDerivAt.comp_hasDerivAt t hcomp
  refine hS.congr_deriv ?_
  rw [hamiltonianVectorField_uniformAveragedHamiltonian_actionScale hb hΔ hη (γK (c * t))]
  rfl

/-! ## Second-Order DC Shift and Discrepancy in `δ` -/

/-- Literature formula for the resonance proximity parameter `δ` retaining the `O(Δ²)` DC shift
from the inverse-square core potential. -/
noncomputable def uniformDeltaPaper (b Δ : ℝ) : ℝ :=
  (b ^ 2 * (Δ ^ 2 - Δ + coreOmega b - 1) + b * (3 * coreOmega b - 2 * Δ - 4) +
    2 * (coreOmega b - 2)) / (2 * b * (b + 2) * Δ)

/-- Defining equation for `uniformDeltaPaper`. -/
theorem uniformDeltaPaper_def :
    uniformDeltaPaper = fun b Δ ↦
      (b ^ 2 * (Δ ^ 2 - Δ + coreOmega b - 1) + b * (3 * coreOmega b - 2 * Δ - 4) +
        2 * (coreOmega b - 2)) / (2 * b * (b + 2) * Δ) := by rfl

/-- Evaluation lemma for `uniformDeltaPaper`. -/
@[simp]
theorem uniformDeltaPaper_apply (b Δ : ℝ) :
    uniformDeltaPaper b Δ =
      (b ^ 2 * (Δ ^ 2 - Δ + coreOmega b - 1) + b * (3 * coreOmega b - 2 * Δ - 4) +
        2 * (coreOmega b - 2)) / (2 * b * (b + 2) * Δ) := by rfl

/-- Exact algebraic decomposition relating `uniformDeltaPaper` and `uniformDeltaExact`: they
differ by `b Δ / (2 (b + 2))`. -/
theorem uniformDeltaPaper_eq_exact_add {b Δ : ℝ} (hb0 : b ≠ 0) (hb2 : b ≠ -2) (hΔ : Δ ≠ 0) :
    uniformDeltaPaper b Δ = uniformDeltaExact b Δ + b * Δ / (2 * (b + 2)) := by
  have hb2' : b + 2 ≠ 0 := fun h ↦ hb2 (by linarith)
  rw [uniformDeltaPaper_apply, uniformDeltaExact_apply]
  field_simp [hb0, hb2', hΔ]
  ring

/-- For `b > 0` and `Δ ≠ 0`, `uniformDeltaPaper b Δ` differs strictly from
`uniformDeltaExact b Δ`. -/
theorem uniformDeltaPaper_ne_exact {b Δ : ℝ} (hb : 0 < b) (hΔ : Δ ≠ 0) :
    uniformDeltaPaper b Δ ≠ uniformDeltaExact b Δ := by
  rw [uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ]
  intro h
  have hzero : b * Δ / (2 * (b + 2)) = 0 := by linarith
  have hb2 : (2 * (b + 2) : ℝ) ≠ 0 := by linarith
  exact absurd (div_eq_zero_iff.mp hzero) (by simp [hb.ne', hΔ, hb2])

/-- Bound `|uniformDeltaPaper b Δ - uniformDeltaExact b Δ| ≤ |Δ| / 2` for `b > 0` and
`Δ ≠ 0`. -/
theorem uniformDeltaPaper_sub_exact_bound {b Δ : ℝ} (hb : 0 < b) (hΔ : Δ ≠ 0) :
    |uniformDeltaPaper b Δ - uniformDeltaExact b Δ| ≤ |Δ| / 2 := by
  rw [uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ, add_sub_cancel_left]
  have hb2 : 0 < b + 2 := by linarith
  rw [abs_div, abs_mul, abs_of_pos hb, abs_of_pos (by positivity : 0 < 2 * (b + 2))]
  have hfrac : b / (b + 2) ≤ 1 := (div_le_one hb2).mpr (by linarith)
  calc b * |Δ| / (2 * (b + 2)) = (b / (b + 2)) * (|Δ| / 2) := by field_simp [hb2.ne']
    _ ≤ 1 * (|Δ| / 2) := by gcongr
    _ = |Δ| / 2 := one_mul _

/-- Second-order DC coefficient in the inverse-square core expansion `(1 + ρ)⁻²`:
`-2 (ζ² / (2 ω²)) + 3 / 2 = b / (b + 2)` for `b > -1`. -/
theorem coreAnharmonic_inv_sq_dc_coeff {b : ℝ} (hb : -1 < b) :
    -2 * (coreZeta b ^ 2 / (2 * coreOmega b ^ 2)) + 3 / 2 = b / (b + 2) := by
  have hb2 : 2 + b ≠ 0 := by linarith
  have hb2' : b + 2 ≠ 0 := by linarith
  rw [show coreZeta b ^ 2 / (2 * coreOmega b ^ 2) = (coreZeta b / coreOmega b) ^ 2 / 2 by ring,
    coreZeta_sq_div_coreOmega_sq hb]
  field_simp [hb2, hb2']
  ring

/-- Incorporating the second-order DC shift `- b² Δ² / (2 (1 + b) (b + 2)) Φ` into the averaged
Hamiltonian yields `Dynamics.andoyerHamiltonianTwo (uniformDeltaPaper b Δ)` under exact action and
time rescaling. -/
theorem uniformAveragedHamiltonian_dc_eq_andoyer {b Δ η : ℝ} (hb : 0 < b) (hΔ : Δ ≠ 0)
    (hη : η = uniformAndoyerScale Δ) (γ Γ : ℝ) :
    2 * (1 + b) / (b * Δ * η) *
        (uniformAveragedHamiltonian b Δ γ (η * Γ) -
          b ^ 2 * Δ ^ 2 / (2 * (1 + b) * (b + 2)) * (η * Γ)) =
      Dynamics.andoyerHamiltonianTwo (uniformDeltaPaper b Δ) γ Γ := by
  have h1b : 1 + b ≠ 0 := by linarith
  have hb2 : b + 2 ≠ 0 := by linarith
  have hη_ne : η ≠ 0 := by
    rw [hη, uniformAndoyerScale_apply]
    exact div_ne_zero (mul_ne_zero (by norm_num) hΔ) (by norm_num)
  rw [mul_sub, uniformAveragedHamiltonian_eq_andoyer hb hΔ hη γ Γ,
    uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ,
    Dynamics.andoyerHamiltonianTwo_apply, Dynamics.andoyerHamiltonianTwo_apply]
  field_simp [hb.ne', hΔ, hη_ne, h1b, hb2]
  ring

/-! ## Limiting Regimes, Physical Bounds, and Phase-Portrait Classification -/

/-- Rationalized form `uniformDeltaExact b Δ = (coreOmega b / (coreOmega b + 2) - Δ) / (2 Δ)`
valid for all `b > -1` with `b ≠ 0` and `Δ ≠ 0`. -/
theorem uniformDeltaExact_eq_coreOmega_div {b Δ : ℝ} (hb : -1 < b) (hb0 : b ≠ 0) (hΔ : Δ ≠ 0) :
    uniformDeltaExact b Δ = (coreOmega b / (coreOmega b + 2) - Δ) / (2 * Δ) := by
  have h1b : 1 + b ≠ 0 := by linarith
  have hω_pos : 0 < coreOmega b := coreOmega_pos hb
  have hω2 : coreOmega b + 2 ≠ 0 := by linarith
  have hωsq : coreOmega b ^ 2 = 2 * (2 + b) / (1 + b) := coreOmega_sq hb
  rw [uniformDeltaExact_apply]
  field_simp [hb0, hΔ, hω2]
  have hid : (coreOmega b - 2 + b * (coreOmega b - 1) - b * Δ) * (coreOmega b + 2) -
      (coreOmega b - Δ * (coreOmega b + 2)) * b =
      (1 + b) * (coreOmega b ^ 2 - 2 * (2 + b) / (1 + b)) := by
    field_simp [h1b]
    ring
  rw [← sub_eq_zero]
  linear_combination hid + (1 + b) * hωsq

private theorem tendsto_coreOmega_nhds_zero :
    Filter.Tendsto coreOmega (nhds 0) (nhds 2) := by
  have hlim : Filter.Tendsto (fun b : ℝ ↦ Real.sqrt (2 * (2 + b) / (1 + b))) (nhds 0)
      (nhds (Real.sqrt (2 * (2 + 0) / (1 + 0)))) := by
    refine (Real.continuous_sqrt.continuousAt.tendsto.comp ?_)
    have hcont : ContinuousAt (fun b : ℝ ↦ 2 * (2 + b) / (1 + b)) 0 := by
      fun_prop (disch := norm_num)
    exact hcont.tendsto
  have hsq : Real.sqrt (2 * (2 + (0 : ℝ)) / (1 + 0)) = 2 := by
    rw [show 2 * (2 + (0 : ℝ)) / (1 + 0) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simpa only [coreOmega_def, hsq] using hlim

private theorem tendsto_coreOmega_atTop :
    Filter.Tendsto coreOmega Filter.atTop (nhds (Real.sqrt 2)) := by
  have h1b : Filter.Tendsto (fun b : ℝ ↦ 1 + b) Filter.atTop Filter.atTop :=
    tendsto_const_nhds.add_atTop Filter.tendsto_id
  have hdiv : Filter.Tendsto (fun b : ℝ ↦ 2 / (1 + b)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h1b
  have hrad : Filter.Tendsto (fun b : ℝ ↦ 2 + 2 / (1 + b)) Filter.atTop (nhds 2) := by
    simpa using tendsto_const_nhds.add hdiv
  have hsqrt : Filter.Tendsto (fun b : ℝ ↦ Real.sqrt (2 + 2 / (1 + b))) Filter.atTop
      (nhds (Real.sqrt 2)) :=
    Real.continuous_sqrt.continuousAt.tendsto.comp hrad
  refine hsqrt.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with b hb
  have h1b_ne : 1 + b ≠ 0 := by linarith
  rw [coreOmega_apply]
  congr 1
  field_simp [h1b_ne]
  ring

/-- Emittance-dominated limit `b → 0⁺` of `uniformDeltaExact`: converges to `(1 - 2 Δ) / (4 Δ)`
for every `Δ ≠ 0`. -/
theorem tendsto_uniformDeltaExact_nhdsGT_zero {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Filter.Tendsto (fun b ↦ uniformDeltaExact b Δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - 2 * Δ) / (4 * Δ))) := by
  have hω : Filter.Tendsto coreOmega (nhdsWithin 0 (Set.Ioi 0)) (nhds 2) :=
    tendsto_coreOmega_nhds_zero.mono_left nhdsWithin_le_nhds
  have hfrac : Filter.Tendsto (fun b ↦ (coreOmega b / (coreOmega b + 2) - Δ) / (2 * Δ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 / (2 + 2) - Δ) / (2 * Δ))) :=
    ((hω.div (hω.add tendsto_const_nhds) (by norm_num)).sub tendsto_const_nhds).div_const _
  rw [show (2 / ((2 : ℝ) + 2) - Δ) / (2 * Δ) = (1 - 2 * Δ) / (4 * Δ) by ring] at hfrac
  refine hfrac.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  exact (uniformDeltaExact_eq_coreOmega_div (by linarith) hb.ne' hΔ).symm

/-- Emittance-dominated limit `b → 0⁺` of `uniformDeltaPaper`: converges to `(1 - 2 Δ) / (4 Δ)`
for every `Δ ≠ 0`. -/
theorem tendsto_uniformDeltaPaper_nhdsGT_zero {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Filter.Tendsto (fun b ↦ uniformDeltaPaper b Δ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - 2 * Δ) / (4 * Δ))) := by
  have hshift : Filter.Tendsto (fun b : ℝ ↦ b * Δ / (2 * (b + 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 * Δ / (2 * (0 + 2)))) := by
    have hcont : ContinuousAt (fun b : ℝ ↦ b * Δ / (2 * (b + 2))) 0 := by
      fun_prop (disch := norm_num)
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  rw [show (0 * Δ / (2 * (0 + 2)) : ℝ) = 0 by ring] at hshift
  have hsum := (tendsto_uniformDeltaExact_nhdsGT_zero hΔ).add hshift
  rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b (hb : 0 < b)
  exact (uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ).symm

/-- In the emittance-dominated limit `b → 0⁺` with `Δ > 0`, positivity of the limiting resonance
proximity parameter `(1 - 2 Δ) / (4 Δ) > 0` holds if and only if `Δ < 1 / 2`. -/
theorem emittanceLimitDelta_pos_iff {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < (1 - 2 * Δ) / (4 * Δ) ↔ Δ < 1 / 2 := by
  rw [lt_div_iff₀ (by linarith : 0 < 4 * Δ), zero_mul]
  constructor <;> intro h <;> linarith

/-- Space-charge-dominated limit `b → +∞` of `uniformDeltaExact`: converges to
`(√2 - 1 - Δ) / (2 Δ)` for every `Δ ≠ 0`. -/
theorem tendsto_uniformDeltaExact_atTop {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Filter.Tendsto (fun b ↦ uniformDeltaExact b Δ) Filter.atTop
      (nhds ((Real.sqrt 2 - 1 - Δ) / (2 * Δ))) := by
  have hsqrt_ne : Real.sqrt 2 + 2 ≠ 0 := by positivity
  have hfrac : Filter.Tendsto (fun b ↦ (coreOmega b / (coreOmega b + 2) - Δ) / (2 * Δ))
      Filter.atTop (nhds ((Real.sqrt 2 / (Real.sqrt 2 + 2) - Δ) / (2 * Δ))) :=
    ((tendsto_coreOmega_atTop.div (tendsto_coreOmega_atTop.add tendsto_const_nhds)
      hsqrt_ne).sub tendsto_const_nhds).div_const _
  have hlim_eq : (Real.sqrt 2 / (Real.sqrt 2 + 2) - Δ) / (2 * Δ) =
      (Real.sqrt 2 - 1 - Δ) / (2 * Δ) := by
    have hrat : Real.sqrt 2 / (Real.sqrt 2 + 2) = Real.sqrt 2 - 1 := by
      rw [div_eq_iff hsqrt_ne]
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    rw [hrat]
  rw [hlim_eq] at hfrac
  refine hfrac.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with b hb
  exact (uniformDeltaExact_eq_coreOmega_div (by linarith) hb.ne' hΔ).symm

/-- Space-charge-dominated limit `b → +∞` of `uniformDeltaPaper`: converges to
`(√2 - 1 + Δ² - Δ) / (2 Δ)` for every `Δ ≠ 0`. -/
theorem tendsto_uniformDeltaPaper_atTop {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Filter.Tendsto (fun b ↦ uniformDeltaPaper b Δ) Filter.atTop
      (nhds ((Real.sqrt 2 - 1 + Δ ^ 2 - Δ) / (2 * Δ))) := by
  have hb2 : Filter.Tendsto (fun b : ℝ ↦ b + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_add tendsto_const_nhds
  have hdiv : Filter.Tendsto (fun b : ℝ ↦ (1 - 2 / (b + 2)) * (Δ / 2)) Filter.atTop
      (nhds (Δ / 2)) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop hb2)).mul_const (Δ / 2)
  have hsum := (tendsto_uniformDeltaExact_atTop hΔ).add hdiv
  have hlim_eq : (Real.sqrt 2 - 1 - Δ) / (2 * Δ) + Δ / 2 =
      (Real.sqrt 2 - 1 + Δ ^ 2 - Δ) / (2 * Δ) := by
    field_simp [hΔ]
    ring
  rw [hlim_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with b hb
  have hb2_ne : b + 2 ≠ 0 := by linarith
  rw [uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ]
  congr 1
  field_simp [hb2_ne]
  ring

/-- The space-charge limit `(√2 - 1 + Δ² - Δ) / (2 Δ)` is strictly positive for all `Δ > 0`. -/
theorem spaceChargeLimitDelta_pos {Δ : ℝ} (hΔ : 0 < Δ) :
    0 < (Real.sqrt 2 - 1 + Δ ^ 2 - Δ) / (2 * Δ) := by
  have hsqrt : (5 / 4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hnum : 0 < Real.sqrt 2 - 1 + Δ ^ 2 - Δ := by
    nlinarith [sq_nonneg (Δ - 1 / 2)]
  exact div_pos hnum (by positivity)

private theorem coreOmega_div_add_two_gt_point_four {b : ℝ} (hb : 0 < b) :
    (0.4 : ℝ) < coreOmega b / (coreOmega b + 2) := by
  have hω_gt := (coreOmega_range hb.le).1
  have hsqrt : (1.4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hω_pos : 0 < coreOmega b + 2 := by linarith
  rw [lt_div_iff₀ hω_pos]
  linarith

/-- Strict positivity of `uniformDeltaExact` on the physical range `b > 0`, `0 < Δ ≤ 0.4`. -/
theorem uniformDeltaExact_pos {b Δ : ℝ} (hb : 0 < b) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 0.4) :
    0 < uniformDeltaExact b Δ := by
  rw [uniformDeltaExact_eq_coreOmega_div (by linarith) hb.ne' hΔ₀.ne']
  exact div_pos (by linarith [coreOmega_div_add_two_gt_point_four hb]) (by positivity)

/-- Strict positivity of `uniformDeltaPaper` on the physical range `b > 0`, `0 < Δ ≤ 0.4`. -/
theorem uniformDeltaPaper_pos {b Δ : ℝ} (hb : 0 < b) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 0.4) :
    0 < uniformDeltaPaper b Δ := by
  rw [uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ₀.ne']
  have h1 := uniformDeltaExact_pos hb hΔ₀ hΔ₁
  have h2 : 0 < b * Δ / (2 * (b + 2)) := by positivity
  linarith

/-- Uniform upper bound `uniformDeltaPaper b Δ ≤ 2` for `b > 0` and `0.1 ≤ Δ ≤ 0.4`. -/
theorem uniformDeltaPaper_le_two {b Δ : ℝ} (hb : 0 < b) (hΔ₀ : 0.1 ≤ Δ) (hΔ₁ : Δ ≤ 0.4) :
    uniformDeltaPaper b Δ ≤ 2 := by
  have hΔ_pos : 0 < Δ := by linarith
  have hb1 : -1 < b := by linarith
  have h1b : 0 < 1 + b := by linarith
  set u := coreOmega b
  have hu_gt : Real.sqrt 2 < u := (coreOmega_range hb.le).1
  have hu_sq : u ^ 2 = 2 * (2 + b) / (1 + b) := coreOmega_sq hb1
  have hu_sq_gt : 2 < u ^ 2 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hu_pos : 0 < u := coreOmega_pos hb1
  have hu_lt_two : u < 2 := by
    have hsq_lt : u ^ 2 < 4 := by rw [hu_sq, div_lt_iff₀ h1b]; linarith
    nlinarith
  have hu_frac_pos : 0 < u / (u + 2) := by positivity
  have hexact_le : uniformDeltaExact b Δ ≤ 5 * u / (u + 2) - 1 / 2 := by
    rw [uniformDeltaExact_eq_coreOmega_div hb1 hb.ne' hΔ_pos.ne']
    have hdiv : u / (u + 2) / (2 * Δ) ≤ u / (u + 2) / (2 * 0.1) :=
      div_le_div_of_nonneg_left hu_frac_pos.le (by norm_num) (by linarith)
    linarith [show (u / (u + 2) - Δ) / (2 * Δ) = u / (u + 2) / (2 * Δ) - 1 / 2 by
      field_simp [hΔ_pos.ne'],
      show u / (u + 2) / (2 * (0.1 : ℝ)) = 5 * u / (u + 2) by ring]
  have hshift_eq : b * Δ / (2 * (b + 2)) = (4 - u ^ 2) / u ^ 2 * (Δ / 2) := by
    have hb2 : b + 2 ≠ 0 := by linarith
    rw [hu_sq]
    field_simp [hb2, h1b.ne']
    ring
  have hshift_nonneg : 0 ≤ (4 - u ^ 2) / u ^ 2 := by
    rw [div_nonneg_iff]
    left
    exact ⟨by nlinarith, sq_nonneg u⟩
  have hshift_le : b * Δ / (2 * (b + 2)) ≤ (4 - u ^ 2) / u ^ 2 * (0.4 / 2) := by
    rw [hshift_eq]
    gcongr
  have hcomb : 5 * u / (u + 2) - 1 / 2 + (4 - u ^ 2) / u ^ 2 * (0.4 / 2) ≤ 2 := by
    have hsub : 2 - (5 * u / (u + 2) - 1 / 2 + (4 - u ^ 2) / u ^ 2 * (0.4 / 2)) =
        (2 - u) * (25 * u ^ 2 - 2 * (u + 2) ^ 2) / (10 * u ^ 2 * (u + 2)) := by
      field_simp [hu_pos.ne', show u + 2 ≠ 0 by linarith]
      ring
    have hpos_diff : 0 < 2 - (5 * u / (u + 2) - 1 / 2 + (4 - u ^ 2) / u ^ 2 * (0.4 / 2)) := by
      rw [hsub]
      have hnum1 : 0 < 2 - u := by linarith
      have hnum2 : 0 < 25 * u ^ 2 - 2 * (u + 2) ^ 2 := by nlinarith
      exact div_pos (mul_pos hnum1 hnum2) (by positivity)
    linarith
  rw [uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ_pos.ne']
  linarith

/-- Uniform upper bound `uniformDeltaExact b Δ ≤ 2` for `b > 0` and `0.1 ≤ Δ ≤ 0.4`. -/
theorem uniformDeltaExact_le_two {b Δ : ℝ} (hb : 0 < b) (hΔ₀ : 0.1 ≤ Δ) (hΔ₁ : Δ ≤ 0.4) :
    uniformDeltaExact b Δ ≤ 2 := by
  have hΔ_pos : 0 < Δ := by linarith
  have hle := uniformDeltaPaper_le_two hb hΔ₀ hΔ₁
  rw [uniformDeltaPaper_eq_exact_add hb.ne' (by linarith) hΔ_pos.ne'] at hle
  have hpos : 0 ≤ b * Δ / (2 * (b + 2)) := by positivity
  linarith

/-- For `b > 0` and `0 < Δ ≤ 0.4`, both `uniformDeltaExact b Δ` and `uniformDeltaPaper b Δ` lie in
`Dynamics.AndoyerRegime.innerCirculation.paramSet`, so `Dynamics.andoyerRegime_classification`
yields a nondegenerate elliptic local maximum at `(0, 0)`, two hyperbolic saddles `(0, ±√δ)`,
two elliptic global minima `(±√(1 + δ), 0)`, and the two-circle vesica-piscis separatrix. -/
theorem uniformAndoyer_innerCirculation {b Δ : ℝ} (hb : 0 < b) (hΔ₀ : 0 < Δ) (hΔ₁ : Δ ≤ 0.4) :
    ∀ δ : ℝ, (δ = uniformDeltaExact b Δ ∨ δ = uniformDeltaPaper b Δ) →
      δ ∈ Dynamics.AndoyerRegime.innerCirculation.paramSet ∧
      (∀ z : ℝ × ℝ, fderiv ℝ (Dynamics.andoyerCartesian δ) z = 0 ↔
        (z = (0, 0) ∨ z = (Real.sqrt (1 + δ), 0) ∨ z = (-Real.sqrt (1 + δ), 0) ∨
          z = (0, Real.sqrt δ) ∨ z = (0, -Real.sqrt δ))) ∧
      (∀ z : ℝ × ℝ, Dynamics.andoyerCartesian δ z = -δ ^ 2 / 2 ↔
        ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2 ∨
          (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = δ + 1 / 2)) ∧
      (∀ z : ℝ × ℝ, z ≠ (0, 0) → z.1 ^ 2 + z.2 ^ 2 < 2 * δ →
        Dynamics.andoyerCartesian δ z < 0) ∧
      (∀ z : ℝ × ℝ, z ≠ (Real.sqrt (1 + δ), 0) ∧ z ≠ (-Real.sqrt (1 + δ), 0) →
        -(1 + δ) ^ 2 / 2 < Dynamics.andoyerCartesian δ z) ∧
      (∀ v : ℝ × ℝ, v ≠ 0 →
        fderiv ℝ (fderiv ℝ (Dynamics.andoyerCartesian δ)) (0, 0) v v < 0) ∧
      (∀ p : ℝ, p ^ 2 = δ →
        TauCeti.IsNondegenerateCriticalPoint (Dynamics.andoyerCartesian δ) (0, p) ∧
        (Dynamics.andoyerHessianMatrix δ (0, p)).det < 0) ∧
      (∀ u : ℝ, u ^ 2 = 1 + δ → ∀ v : ℝ × ℝ, v ≠ 0 →
        0 < fderiv ℝ (fderiv ℝ (Dynamics.andoyerCartesian δ)) (u, 0) v v) := by
  intro δ hδ
  have hpos : 0 < δ := by
    rcases hδ with rfl | rfl
    · exact uniformDeltaExact_pos hb hΔ₀ hΔ₁
    · exact uniformDeltaPaper_pos hb hΔ₀ hΔ₁
  have hmem : δ ∈ Dynamics.AndoyerRegime.innerCirculation.paramSet :=
    (Dynamics.mem_paramSet_innerCirculation δ).mpr hpos
  obtain ⟨hcrit, hsep, hmax, hmin⟩ :=
    Dynamics.andoyerRegime_classification (r := .innerCirculation) hmem
  refine ⟨hmem, hcrit, hsep, hmax, hmin, ?_, ?_, ?_⟩
  · intro v hv
    exact Dynamics.fderiv_fderiv_andoyerCartesian_zero_neg hpos hv
  · intro p hp
    exact ⟨Dynamics.isNondegenerateCriticalPoint_andoyerCartesian_saddle hpos hp,
      (Dynamics.fderiv_fderiv_andoyerCartesian_saddle_indefinite hpos hp).2.2⟩
  · intro u hu v hv
    exact Dynamics.fderiv_fderiv_andoyerCartesian_equatorial_pos (by linarith) hu hv

/-- Instantiation of `Dynamics.andoyerRegime_classification` at the four canonical portrait
values `δ = -3 / 2`, `-1 / 2`, `1 / 2`, and `3 / 2`: subcritical elliptic equilibrium, homoclinic
figure-8 separatrix, and two inner-circulation portraits with vesica-piscis separatrix. -/
theorem andoyer_figure_panels :
    ((-3 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.subcritical.paramSet ∧
      (∀ z : ℝ × ℝ, fderiv ℝ (Dynamics.andoyerCartesian (-3 / 2)) z = 0 ↔ z = (0, 0)) ∧
      (∀ z : ℝ × ℝ, z ≠ (0, 0) → 0 < Dynamics.andoyerCartesian (-3 / 2) z)) ∧
    ((-1 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.homoclinic.paramSet ∧
      (Dynamics.andoyerHessianMatrix (-1 / 2) (0, 0)).det < 0 ∧
      (∀ z : ℝ × ℝ, Dynamics.andoyerCartesian (-1 / 2) z = 0 →
        z.1 ^ 2 + z.2 ^ 2 ≤ 2 * (1 + (-1 / 2 : ℝ)) ∧ (z.1 = 0 → z = (0, 0)))) ∧
    ((1 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.innerCirculation.paramSet ∧
      (∀ z : ℝ × ℝ, Dynamics.andoyerCartesian (1 / 2) z = -(1 / 2 : ℝ) ^ 2 / 2 ↔
        ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = (1 / 2 : ℝ) + 1 / 2 ∨
          (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = (1 / 2 : ℝ) + 1 / 2))) ∧
    ((3 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.innerCirculation.paramSet ∧
      (∀ z : ℝ × ℝ, Dynamics.andoyerCartesian (3 / 2) z = -(3 / 2 : ℝ) ^ 2 / 2 ↔
        ((z.1 - 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = (3 / 2 : ℝ) + 1 / 2 ∨
          (z.1 + 1 / Real.sqrt 2) ^ 2 + z.2 ^ 2 = (3 / 2 : ℝ) + 1 / 2))) := by
  have hm1 : (-3 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.subcritical.paramSet := by
    rw [Dynamics.mem_paramSet_subcritical]; norm_num
  have hm2 : (-1 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.homoclinic.paramSet := by
    rw [Dynamics.mem_paramSet_homoclinic]; norm_num
  have hm3 : (1 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.innerCirculation.paramSet := by
    rw [Dynamics.mem_paramSet_innerCirculation]; norm_num
  have hm4 : (3 / 2 : ℝ) ∈ Dynamics.AndoyerRegime.innerCirculation.paramSet := by
    rw [Dynamics.mem_paramSet_innerCirculation]; norm_num
  have hc1 := Dynamics.andoyerRegime_classification (r := .subcritical) hm1
  have hc2 := Dynamics.andoyerRegime_classification (r := .homoclinic) hm2
  have hc3 := Dynamics.andoyerRegime_classification (r := .innerCirculation) hm3
  have hc4 := Dynamics.andoyerRegime_classification (r := .innerCirculation) hm4
  exact ⟨⟨hm1, hc1.1, hc1.2.1⟩, ⟨hm2, hc2.2.1, hc2.2.2.2⟩, ⟨hm3, hc3.2.1⟩, ⟨hm4, hc4.2.1⟩⟩

end Papers.arxiv_2111_09843
