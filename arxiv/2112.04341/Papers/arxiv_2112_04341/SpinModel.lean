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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Monoaxial Chiral Helimagnet Spin Model, Equations of Motion, and Energy

This module formalizes the physical model of a one-dimensional monoaxial chiral helimagnet with
single-ion anisotropy and external Zeeman field in the forced ferromagnetic phase (Sec. II and
Sec. IV of `arXiv:2112.04341v1`).

## Main declarations

* `ChiralHelimagnetParams`: physical couplings `(J, A, D, H, S, ℏ, a)` and dimensionless ratios
  `B`, `q0`, `beta`, `W`, `delta`, `t0`, `effectiveFreq`, `betaCrit`, `omegaTop`, `omegaBot`.
* `hamiltonian`: the discrete spin-chain Hamiltonian.
* `spinRaising`, `spinZ`, `IsRaisingMotion`: complex raising spin variables and discrete equations
  of motion.
* `IsAmplitudeSystem`, `isRaisingMotion_ansatz_iff`, `static_amplitude_wavevector`: reduction of
  the complex spin dynamics under `sₙ⁺(t) = sₙ(t / t₀) exp(i(k n a - ω t))` to the coupled real
  system and static spiral wave-number condition.
* `swDispersion`, `swDispersionShifted`, `linearized_dispersion_of_plane_wave`: linear spin-wave
  dispersion and band bounds.
* `bondEnergy`, `groundEnergyPerBond`, `energyPerBond`, `hamiltonian_spiralChain_eq`,
  `hamiltonian_groundState_le`: dimensionless energy conversion and global forced-ferromagnetic
  ground-state optimality above `betaCrit`.
* `topologicalCharge`, `linearMomentumDensity`: chiral breather topological charge and linear
  momentum density.
* `crNb3S6Witness`: non-vacuity witness for the physical CrNb3S6 parameter regime.

## Source correspondence

* `DarkBreathers.tex`: Sec. II, Sec. IV (energy reduction,
  topological charge, linear momentum density).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04341

open Real Complex

/-! ### Physical Parameters and Dimensionless Quantities -/

/-- Physical parameters of a one-dimensional monoaxial chiral helimagnet chain with ferromagnetic
exchange `J > 0`, single-ion anisotropy `A`, Dzyaloshinskii-Moriya coupling `D`, axial Zeeman
field `H`, spin magnitude `S > 0`, Planck constant `hbar > 0`, and lattice spacing `a > 0`. -/
@[ext]
structure ChiralHelimagnetParams where
  /-- Ferromagnetic Heisenberg exchange coupling `J > 0`. -/
  J : ℝ
  /-- Single-ion anisotropy constant `A` (`A > 0` is easy-plane, `A < 0` is easy-axis). -/
  A : ℝ
  /-- Dzyaloshinskii-Moriya interaction strength `D`. -/
  D : ℝ
  /-- External magnetic field `H` along the chiral `z`-axis. -/
  H : ℝ
  /-- Spin magnitude `S > 0`. -/
  S : ℝ
  /-- Reduced Planck constant `ℏ > 0`. -/
  hbar : ℝ
  /-- Lattice spacing `a > 0`. -/
  a : ℝ
  J_pos : 0 < J
  S_pos : 0 < S
  hbar_pos : 0 < hbar
  a_pos : 0 < a

namespace ChiralHelimagnetParams

/-- Dimensionless single-ion anisotropy `B = A / (2 J)`. -/
noncomputable def B (p : ChiralHelimagnetParams) : ℝ := p.A / (2 * p.J)

theorem B_def (p : ChiralHelimagnetParams) : p.B = p.A / (2 * p.J) := by rfl

/-- Dimensionless Dzyaloshinskii-Moriya ratio `q₀ = D / (2 J)`. -/
noncomputable def q0 (p : ChiralHelimagnetParams) : ℝ := p.D / (2 * p.J)

theorem q0_def (p : ChiralHelimagnetParams) : p.q0 = p.D / (2 * p.J) := by rfl

/-- Dimensionless magnetic field `β = H / (2 J S)`. -/
noncomputable def beta (p : ChiralHelimagnetParams) : ℝ := p.H / (2 * p.J * p.S)

theorem beta_def (p : ChiralHelimagnetParams) : p.beta = p.H / (2 * p.J * p.S) := by rfl

/-- Dimensionless exchange-DM factor `W = √(1 + q₀²)`. -/
noncomputable def W (p : ChiralHelimagnetParams) : ℝ := √(1 + p.q0 ^ 2)

theorem W_def (p : ChiralHelimagnetParams) : p.W = √(1 + p.q0 ^ 2) := by rfl

/-- Chiral phase shift `δ = arctan(D / (2 J))`. -/
noncomputable def delta (p : ChiralHelimagnetParams) : ℝ := Real.arctan p.q0

theorem delta_def (p : ChiralHelimagnetParams) : p.delta = Real.arctan p.q0 := by rfl

/-- Characteristic spin-precession time scale `t₀ = ℏ / (2 J S)`. -/
noncomputable def t0 (p : ChiralHelimagnetParams) : ℝ := p.hbar / (2 * p.J * p.S)

theorem t0_def (p : ChiralHelimagnetParams) : p.t0 = p.hbar / (2 * p.J * p.S) := by rfl

/-- Dimensionless effective breather frequency `Ω = (ℏ ω - H) / (2 J S)`. -/
noncomputable def effectiveFreq (p : ChiralHelimagnetParams) (ω : ℝ) : ℝ :=
  (p.hbar * ω - p.H) / (2 * p.J * p.S)

theorem effectiveFreq_def (p : ChiralHelimagnetParams) (ω : ℝ) :
    p.effectiveFreq ω = (p.hbar * ω - p.H) / (2 * p.J * p.S) := by rfl

/-- Critical dimensionless field `β_cr = 2 √(1 + q₀²) + 2 B - 1` for forced ferromagnetism. -/
noncomputable def betaCrit (p : ChiralHelimagnetParams) : ℝ := 2 * p.W + 2 * p.B - 1

theorem betaCrit_def (p : ChiralHelimagnetParams) :
    p.betaCrit = 2 * p.W + 2 * p.B - 1 := by rfl

/-- Upper edge `Ω(π) = 2 - 2 B + 2 √(1 + q₀²)` of the linear spin-wave band. -/
noncomputable def omegaTop (p : ChiralHelimagnetParams) : ℝ := 2 - 2 * p.B + 2 * p.W

theorem omegaTop_def (p : ChiralHelimagnetParams) :
    p.omegaTop = 2 - 2 * p.B + 2 * p.W := by rfl

/-- Lower edge `Ω(0) = 2 - 2 B - 2 √(1 + q₀²)` of the linear spin-wave band. -/
noncomputable def omegaBot (p : ChiralHelimagnetParams) : ℝ := 2 - 2 * p.B - 2 * p.W

theorem omegaBot_def (p : ChiralHelimagnetParams) :
    p.omegaBot = 2 - 2 * p.B - 2 * p.W := by rfl

/-- Linear spin-wave dispersion `Ω(k) = 2 - 2 B - 2 √(1 + q₀²) cos(k a)`. -/
noncomputable def swDispersion (p : ChiralHelimagnetParams) (k : ℝ) : ℝ :=
  2 - 2 * p.B - 2 * p.W * Real.cos (k * p.a)

theorem swDispersion_def (p : ChiralHelimagnetParams) (k : ℝ) :
    p.swDispersion k = 2 - 2 * p.B - 2 * p.W * Real.cos (k * p.a) := by rfl

/-- Unshifted plane-wave dispersion `2 - 2 B - 2 √(1 + q₀²) cos(k a + δ)` arising directly
from linearizing `GenEq1` around `sₙ = 0`. -/
noncomputable def swDispersionShifted (p : ChiralHelimagnetParams) (k : ℝ) : ℝ :=
  2 - 2 * p.B - 2 * p.W * Real.cos (k * p.a + p.delta)

theorem swDispersionShifted_def (p : ChiralHelimagnetParams) (k : ℝ) :
    p.swDispersionShifted k = 2 - 2 * p.B - 2 * p.W * Real.cos (k * p.a + p.delta) := by rfl

/-- Dimensionless ground-state energy per bond `E₀ = -1 + B - β`. -/
noncomputable def groundEnergyPerBond (p : ChiralHelimagnetParams) : ℝ := -1 + p.B - p.beta

theorem groundEnergyPerBond_def (p : ChiralHelimagnetParams) :
    p.groundEnergyPerBond = -1 + p.B - p.beta := by rfl

lemma one_le_W (p : ChiralHelimagnetParams) : 1 ≤ p.W := by
  rw [W_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg p.q0])

lemma W_pos (p : ChiralHelimagnetParams) : 0 < p.W := lt_of_lt_of_le zero_lt_one p.one_le_W

lemma W_sq (p : ChiralHelimagnetParams) : p.W ^ 2 = 1 + p.q0 ^ 2 := by
  rw [W_def, Real.sq_sqrt (by positivity)]

lemma t0_pos (p : ChiralHelimagnetParams) : 0 < p.t0 := by
  rw [t0_def]
  exact div_pos p.hbar_pos (mul_pos (mul_pos two_pos p.J_pos) p.S_pos)

lemma cos_delta (p : ChiralHelimagnetParams) : Real.cos p.delta = (p.W)⁻¹ := by
  rw [delta_def, Real.cos_arctan, W_def, one_div]

lemma sin_delta (p : ChiralHelimagnetParams) : Real.sin p.delta = p.q0 / p.W := by
  rw [delta_def, Real.sin_arctan, W_def]

lemma W_mul_cos_delta (p : ChiralHelimagnetParams) : p.W * Real.cos p.delta = 1 := by
  rw [p.cos_delta, mul_inv_cancel₀ p.W_pos.ne']

lemma W_mul_sin_delta (p : ChiralHelimagnetParams) : p.W * Real.sin p.delta = p.q0 := by
  rw [p.sin_delta, mul_div_cancel₀ _ p.W_pos.ne']

lemma omegaBot_lt_omegaTop (p : ChiralHelimagnetParams) : p.omegaBot < p.omegaTop := by
  rw [omegaBot_def, omegaTop_def]
  linarith [p.W_pos]

@[simp]
lemma swDispersion_zero (p : ChiralHelimagnetParams) : p.swDispersion 0 = p.omegaBot := by
  simp [swDispersion_def, omegaBot_def]

@[simp]
lemma swDispersion_pi_div_a (p : ChiralHelimagnetParams) :
    p.swDispersion (Real.pi / p.a) = p.omegaTop := by
  rw [swDispersion_def, omegaTop_def, div_mul_cancel₀ _ p.a_pos.ne', Real.cos_pi]
  ring

lemma omegaBot_le_swDispersion (p : ChiralHelimagnetParams) (k : ℝ) :
    p.omegaBot ≤ p.swDispersion k := by
  rw [omegaBot_def, swDispersion_def]
  nlinarith [p.W_pos, Real.cos_le_one (k * p.a)]

lemma swDispersion_le_omegaTop (p : ChiralHelimagnetParams) (k : ℝ) :
    p.swDispersion k ≤ p.omegaTop := by
  rw [omegaTop_def, swDispersion_def]
  nlinarith [p.W_pos, Real.neg_one_le_cos (k * p.a)]

/-- Equivalence between the dimensional forced-ferromagnetic field threshold
`H > 2 S (√(4 J² + D²) - J + A)` and the dimensionless condition `β > β_cr`. -/
theorem forcedFerromagnetic_iff_beta_gt_betaCrit (p : ChiralHelimagnetParams) :
    2 * p.S * (√(4 * p.J ^ 2 + p.D ^ 2) - p.J + p.A) < p.H ↔ p.betaCrit < p.beta := by
  have hsqrt : √(4 * p.J ^ 2 + p.D ^ 2) = 2 * p.J * p.W := by
    have hJ : 0 ≤ 2 * p.J := (mul_pos two_pos p.J_pos).le
    have hid : 4 * p.J ^ 2 + p.D ^ 2 = (2 * p.J) ^ 2 * (1 + p.q0 ^ 2) := by
      rw [q0_def]
      field_simp [p.J_pos.ne']
      ring
    rw [hid, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ, W_def]
  rw [betaCrit_def, beta_def, B_def, hsqrt]
  have hden : 0 < 2 * p.J * p.S := mul_pos (mul_pos two_pos p.J_pos) p.S_pos
  have hA : 2 * p.S * (2 * p.J * p.W - p.J + p.A) =
      (2 * p.W + 2 * (p.A / (2 * p.J)) - 1) * (2 * p.J * p.S) := by
    field_simp [p.J_pos.ne']
    ring
  rw [lt_div_iff₀ hden, hA]

end ChiralHelimagnetParams

/-! ### Spin Chain Configurations, Raising Variables, and Hamiltonian -/

private lemma sq_le_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : x ^ 2 ≤ 1 := by
  nlinarith [abs_le.mp hx]

private lemma abs_le_one_of_sq_le_one {x : ℝ} (hx : x ^ 2 ≤ 1) : |x| ≤ 1 :=
  abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Left lattice endpoint `(n : Fin L)` of bond `n : Fin (L - 1)`. -/
def siteLeft {L : ℕ} (n : Fin (L - 1)) : Fin L :=
  ⟨n.1, lt_of_lt_of_le n.2 (Nat.sub_le L 1)⟩

@[simp]
theorem siteLeft_val {L : ℕ} (n : Fin (L - 1)) : (siteLeft n : ℕ) = n.1 := by rfl

/-- Right lattice endpoint `(n + 1 : Fin L)` of bond `n : Fin (L - 1)`. -/
def siteRight {L : ℕ} (n : Fin (L - 1)) : Fin L :=
  ⟨n.1 + 1, Nat.add_lt_of_lt_sub n.2⟩

@[simp]
theorem siteRight_val {L : ℕ} (n : Fin (L - 1)) : (siteRight n : ℕ) = n.1 + 1 := by rfl

/-- Complex transverse raising spin variable `sₙ⁺ = (Sₙˣ + i Sₙʸ) / S`. -/
noncomputable def spinRaising (p : ChiralHelimagnetParams) {L : ℕ}
    (s : Fin L → EuclideanSpace ℝ (Fin 3)) (n : Fin L) : ℂ :=
  ((s n 0 : ℂ) + Complex.I * (s n 1 : ℂ)) / (p.S : ℂ)

theorem spinRaising_def (p : ChiralHelimagnetParams) {L : ℕ}
    (s : Fin L → EuclideanSpace ℝ (Fin 3)) (n : Fin L) :
    spinRaising p s n = ((s n 0 : ℂ) + Complex.I * (s n 1 : ℂ)) / (p.S : ℂ) := by rfl

/-- Dimensionless axial spin component `sₙᶻ = Sₙᶻ / S`. -/
noncomputable def spinZ (p : ChiralHelimagnetParams) {L : ℕ}
    (s : Fin L → EuclideanSpace ℝ (Fin 3)) (n : Fin L) : ℝ :=
  s n 2 / p.S

theorem spinZ_def (p : ChiralHelimagnetParams) {L : ℕ}
    (s : Fin L → EuclideanSpace ℝ (Fin 3)) (n : Fin L) :
    spinZ p s n = s n 2 / p.S := by rfl

/-- On a spin vector of magnitude `S` with `0 ≤ Sₙᶻ`, `sₙᶻ = √(1 - ‖sₙ⁺‖²)`. -/
theorem spinZ_eq_sqrt_one_sub_norm_sq (p : ChiralHelimagnetParams) {L : ℕ}
    {s : Fin L → EuclideanSpace ℝ (Fin 3)} {n : Fin L}
    (hnorm : ‖s n‖ = p.S) (hz : 0 ≤ s n 2) :
    spinZ p s n = √(1 - ‖spinRaising p s n‖ ^ 2) := by
  have hS : (p.S : ℝ) ≠ 0 := p.S_pos.ne'
  have h3 : s n 0 ^ 2 + s n 1 ^ 2 + s n 2 ^ 2 = p.S ^ 2 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) hnorm
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc] using hsq
  have hraise : ‖spinRaising p s n‖ ^ 2 = (s n 0 ^ 2 + s n 1 ^ 2) / p.S ^ 2 := by
    rw [spinRaising_def, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos p.S_pos,
      div_pow, mul_comm Complex.I, Complex.norm_add_mul_I, Real.sq_sqrt (by positivity)]
  rw [hraise, spinZ_def]
  have hid : 1 - (s n 0 ^ 2 + s n 1 ^ 2) / p.S ^ 2 = (s n 2 / p.S) ^ 2 := by
    field_simp [hS]
    linarith
  rw [hid, Real.sqrt_sq (div_nonneg hz p.S_pos.le)]

/-- Open-chain Hamiltonian `H` of the monoaxial chiral helimagnet:
nearest-neighbor exchange `-2 J ∑ Sₙ · Sₙ₊₁`, single-ion anisotropy `A ∑ (Sₙᶻ)²`,
Dzyaloshinskii-Moriya coupling `D ∑ [Sₙ × Sₙ₊₁]ᶻ`, and Zeeman energy `-H ∑ Sₙᶻ`. -/
noncomputable def hamiltonian (p : ChiralHelimagnetParams) {L : ℕ}
    (s : Fin L → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -2 * p.J * ∑ n : Fin (L - 1), inner ℝ (s (siteLeft n)) (s (siteRight n)) +
    p.A * ∑ n : Fin L, s n 2 ^ 2 +
    p.D * ∑ n : Fin (L - 1),
      (s (siteLeft n) 0 * s (siteRight n) 1 - s (siteLeft n) 1 * s (siteRight n) 0) -
    p.H * ∑ n : Fin L, s n 2

theorem hamiltonian_def (p : ChiralHelimagnetParams) {L : ℕ}
    (s : Fin L → EuclideanSpace ℝ (Fin 3)) :
    hamiltonian p s =
      -2 * p.J * ∑ n : Fin (L - 1), inner ℝ (s (siteLeft n)) (s (siteRight n)) +
        p.A * ∑ n : Fin L, s n 2 ^ 2 +
        p.D * ∑ n : Fin (L - 1),
          (s (siteLeft n) 0 * s (siteRight n) 1 - s (siteLeft n) 1 * s (siteRight n) 0) -
        p.H * ∑ n : Fin L, s n 2 := by rfl

/-- Dimensionless bond energy `E / (2 J S²)` written in terms of real transverse amplitudes `sₙ`
on `L - 1` bonds. -/
noncomputable def bondEnergy (p : ChiralHelimagnetParams) {L : ℕ} (amp : Fin L → ℝ) : ℝ :=
  -p.W * ∑ n : Fin (L - 1), amp (siteLeft n) * amp (siteRight n) +
    p.B * ∑ n : Fin (L - 1), (1 - amp (siteLeft n) ^ 2) -
    ∑ n : Fin (L - 1), √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2) -
    p.beta * ∑ n : Fin (L - 1), √(1 - amp (siteLeft n) ^ 2)

theorem bondEnergy_def (p : ChiralHelimagnetParams) {L : ℕ} (amp : Fin L → ℝ) :
    bondEnergy p amp =
      -p.W * ∑ n : Fin (L - 1), amp (siteLeft n) * amp (siteRight n) +
        p.B * ∑ n : Fin (L - 1), (1 - amp (siteLeft n) ^ 2) -
        ∑ n : Fin (L - 1), √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2) -
        p.beta * ∑ n : Fin (L - 1), √(1 - amp (siteLeft n) ^ 2) := by rfl

/-- Ground-state value of `bondEnergy` at `amp = 0`. -/
@[simp]
theorem bondEnergy_zero (p : ChiralHelimagnetParams) (L : ℕ) :
    bondEnergy p (0 : Fin L → ℝ) = ((L - 1 : ℕ) : ℝ) * p.groundEnergyPerBond := by
  simp [bondEnergy_def, ChiralHelimagnetParams.groundEnergyPerBond_def]
  ring

/-- Excess energy per bond `E_b = (E / (2 J S²)) / (L - 1) - E₀`. -/
noncomputable def energyPerBond (p : ChiralHelimagnetParams) {L : ℕ} (amp : Fin L → ℝ) : ℝ :=
  bondEnergy p amp / ((L - 1 : ℕ) : ℝ) - p.groundEnergyPerBond

theorem energyPerBond_def (p : ChiralHelimagnetParams) {L : ℕ} (amp : Fin L → ℝ) :
    energyPerBond p amp = bondEnergy p amp / ((L - 1 : ℕ) : ℝ) - p.groundEnergyPerBond := by rfl

@[simp]
theorem energyPerBond_zero (p : ChiralHelimagnetParams) {L : ℕ} (hL : 1 < L) :
    energyPerBond p (0 : Fin L → ℝ) = 0 := by
  have hne : ((L - 1 : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.sub_pos_of_lt hL).ne'
  rw [energyPerBond_def, bondEnergy_zero, mul_div_cancel_left₀ _ hne, sub_self]

/-- Canonical modulated 3D spin chain configuration for amplitude profile `amp : Fin L → ℝ`
(`|amp n| ≤ 1`), wave number `k`, frequency `ω`, and time `t`. -/
noncomputable def spiralChain (p : ChiralHelimagnetParams) {L : ℕ} (k ω t : ℝ)
    (amp : Fin L → ℝ) (n : Fin L) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.S * amp n * Real.cos (k * (n : ℝ) * p.a - ω * t),
     p.S * amp n * Real.sin (k * (n : ℝ) * p.a - ω * t),
     p.S * √(1 - amp n ^ 2)]

/-- Forced ferromagnetic ground state `(0, 0, S)` along the `z`-axis. -/
noncomputable def groundStateChain (p : ChiralHelimagnetParams) (L : ℕ) :
    Fin L → EuclideanSpace ℝ (Fin 3) :=
  spiralChain p 0 0 0 (0 : Fin L → ℝ)

@[simp]
theorem groundStateChain_apply (p : ChiralHelimagnetParams) (L : ℕ) (n : Fin L) :
    groundStateChain p L n = !₂[0, 0, p.S] := by
  simp [groundStateChain, spiralChain]

private lemma vec3_zero (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := by simp
private lemma vec3_one (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := by simp
private lemma vec3_two (a b c : ℝ) : (!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := by simp
private lemma fin3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := by simp
private lemma fin3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := by simp
private lemma fin3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := by simp

@[simp]
theorem spinRaising_spiralChain (p : ChiralHelimagnetParams) {L : ℕ} (k ω t : ℝ)
    (amp : Fin L → ℝ) (n : Fin L) :
    spinRaising p (spiralChain p k ω t amp) n =
      (amp n : ℂ) * Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ)) := by
  rw [spinRaising_def]
  simp only [spiralChain, vec3_zero, vec3_one]
  rw [mul_comm Complex.I ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  have hS : (p.S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.S_pos.ne'
  field_simp [hS]

@[simp]
theorem spinZ_spiralChain (p : ChiralHelimagnetParams) {L : ℕ} (k ω t : ℝ)
    (amp : Fin L → ℝ) (n : Fin L) :
    spinZ p (spiralChain p k ω t amp) n = √(1 - amp n ^ 2) := by
  rw [spinZ_def]
  simp only [spiralChain, vec3_two]
  exact mul_div_cancel_left₀ _ p.S_pos.ne'

theorem norm_spiralChain_eq_S (p : ChiralHelimagnetParams) {L : ℕ} (k ω t : ℝ)
    {amp : Fin L → ℝ} (hamp : ∀ n, |amp n| ≤ 1) (n : Fin L) :
    ‖spiralChain p k ω t amp n‖ = p.S := by
  have h1 : amp n ^ 2 ≤ 1 := sq_le_one_of_abs_le_one (hamp n)
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_three, spiralChain, Real.norm_eq_abs, sq_abs,
    fin3_zero, fin3_one, fin3_two]
  have hid :
      (p.S * amp n * Real.cos (k * (n : ℝ) * p.a - ω * t)) ^ 2 +
        ((p.S * amp n * Real.sin (k * (n : ℝ) * p.a - ω * t)) ^ 2 +
          (p.S * √(1 - amp n ^ 2)) ^ 2) = p.S ^ 2 := by
    have hs := Real.sq_sqrt (sub_nonneg.mpr h1)
    have hcs := Real.cos_sq_add_sin_sq (k * (n : ℝ) * p.a - ω * t)
    calc
      _ = p.S ^ 2 * amp n ^ 2 *
            (Real.cos (k * (n : ℝ) * p.a - ω * t) ^ 2 +
              Real.sin (k * (n : ℝ) * p.a - ω * t) ^ 2) +
          p.S ^ 2 * (√(1 - amp n ^ 2)) ^ 2 := by ring
      _ = p.S ^ 2 * amp n ^ 2 * 1 + p.S ^ 2 * (1 - amp n ^ 2) := by rw [hcs, hs]
      _ = p.S ^ 2 := by ring
  rw [add_assoc, hid, Real.sqrt_sq p.S_pos.le]

/-- Exact Hamiltonian identity converting `hamiltonian` on a static-pitch spiral configuration
`k a = -δ` (with `|amp n| ≤ 1`) into `2 J S² * bondEnergy` plus the `(L - 1)` endpoint
anisotropy/Zeeman term. -/
theorem hamiltonian_spiralChain_eq (p : ChiralHelimagnetParams) {L : ℕ} (hL : 0 < L)
    {k ω t : ℝ} (hk : k * p.a = -p.delta) {amp : Fin L → ℝ} (hamp : ∀ n, |amp n| ≤ 1) :
    hamiltonian p (spiralChain p k ω t amp) / (2 * p.J * p.S ^ 2) =
      bondEnergy p amp +
        p.B * (1 - amp ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ ^ 2) -
        p.beta * √(1 - amp ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩ ^ 2) := by
  have hden : 2 * p.J * p.S ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero p.J_pos.ne') (pow_ne_zero 2 p.S_pos.ne')
  have hJ : p.J ≠ 0 := p.J_pos.ne'
  have hk_neg : -(k * p.a) = p.delta := by linarith
  have hcos_ka : Real.cos (k * p.a) = (p.W)⁻¹ := by
    rw [← Real.cos_neg (k * p.a), hk_neg, p.cos_delta]
  have hsin_ka : Real.sin (k * p.a) = -p.q0 / p.W := by
    rw [← neg_eq_iff_eq_neg.mpr (Real.sin_neg (k * p.a)), hk_neg, p.sin_delta, neg_div]
  have hcomb : Real.cos (k * p.a) - p.q0 * Real.sin (k * p.a) = p.W := by
    rw [hcos_ka, hsin_ka]
    have hW := p.W_pos.ne'
    have hWsq := p.W_sq
    field_simp [hW]
    linarith
  have hbond (n : Fin (L - 1)) :
      -2 * p.J * inner ℝ (spiralChain p k ω t amp (siteLeft n))
          (spiralChain p k ω t amp (siteRight n)) +
        p.D * (spiralChain p k ω t amp (siteLeft n) 0 *
            spiralChain p k ω t amp (siteRight n) 1 -
          spiralChain p k ω t amp (siteLeft n) 1 *
            spiralChain p k ω t amp (siteRight n) 0) =
      (2 * p.J * p.S ^ 2) *
        (-p.W * (amp (siteLeft n) * amp (siteRight n)) -
          √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2)) := by
    set θ₁ := k * ((siteLeft n : Fin L) : ℝ) * p.a - ω * t
    set θ₂ := k * ((siteRight n : Fin L) : ℝ) * p.a - ω * t
    have hθ₁ : k * ((siteLeft n : Fin L) : ℝ) * p.a - ω * t = θ₁ := rfl
    have hθ₂ : k * ((siteRight n : Fin L) : ℝ) * p.a - ω * t = θ₂ := rfl
    have hdiff : θ₂ - θ₁ = k * p.a := by
      dsimp [θ₁, θ₂, siteLeft, siteRight]
      push_cast
      ring
    have hinn :
        inner ℝ (spiralChain p k ω t amp (siteLeft n))
            (spiralChain p k ω t amp (siteRight n)) =
          p.S ^ 2 * (amp (siteLeft n) * amp (siteRight n) * Real.cos (k * p.a) +
            √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2)) := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial, spiralChain, vec3_zero, vec3_one, vec3_two]
      rw [hθ₁, hθ₂]
      have hcos := Real.cos_sub θ₂ θ₁
      rw [hdiff] at hcos
      calc
        p.S * amp (siteRight n) * Real.cos θ₂ * (p.S * amp (siteLeft n) * Real.cos θ₁) +
            p.S * amp (siteRight n) * Real.sin θ₂ * (p.S * amp (siteLeft n) * Real.sin θ₁) +
            p.S * √(1 - amp (siteRight n) ^ 2) * (p.S * √(1 - amp (siteLeft n) ^ 2))
          = p.S ^ 2 * (amp (siteLeft n) * amp (siteRight n) *
                (Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁) +
              √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2)) := by ring
        _ = _ := by rw [← hcos]
    have hcross :
        spiralChain p k ω t amp (siteLeft n) 0 * spiralChain p k ω t amp (siteRight n) 1 -
          spiralChain p k ω t amp (siteLeft n) 1 * spiralChain p k ω t amp (siteRight n) 0 =
        p.S ^ 2 * (amp (siteLeft n) * amp (siteRight n) * Real.sin (k * p.a)) := by
      simp only [spiralChain, vec3_zero, vec3_one]
      rw [hθ₁, hθ₂]
      have hsin := Real.sin_sub θ₂ θ₁
      rw [hdiff] at hsin
      calc
        p.S * amp (siteLeft n) * Real.cos θ₁ * (p.S * amp (siteRight n) * Real.sin θ₂) -
            p.S * amp (siteLeft n) * Real.sin θ₁ * (p.S * amp (siteRight n) * Real.cos θ₂)
          = p.S ^ 2 * (amp (siteLeft n) * amp (siteRight n) *
              (Real.sin θ₂ * Real.cos θ₁ - Real.cos θ₂ * Real.sin θ₁)) := by ring
        _ = _ := by rw [← hsin]
    rw [hinn, hcross]
    have hD : p.D = 2 * p.J * p.q0 := by rw [ChiralHelimagnetParams.q0_def]; field_simp [hJ]
    rw [hD]
    calc
      -2 * p.J * (p.S ^ 2 * (amp (siteLeft n) * amp (siteRight n) * Real.cos (k * p.a) +
          √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2))) +
        2 * p.J * p.q0 * (p.S ^ 2 * (amp (siteLeft n) * amp (siteRight n) * Real.sin (k * p.a)))
        = 2 * p.J * p.S ^ 2 *
            (-(Real.cos (k * p.a) - p.q0 * Real.sin (k * p.a)) *
                (amp (siteLeft n) * amp (siteRight n)) -
              √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2)) := by ring
      _ = _ := by rw [hcomb]
  let last : Fin L := ⟨L - 1, Nat.sub_lt hL zero_lt_one⟩
  let eFin : Fin L ≃ Fin (L - 1) ⊕ Unit :=
    { toFun := fun i ↦ if hi : i.1 < L - 1 then Sum.inl ⟨i.1, hi⟩ else Sum.inr ()
      invFun := fun
        | Sum.inl i => siteLeft i
        | Sum.inr () => last
      left_inv := fun i ↦ by
        by_cases hi : i.1 < L - 1
        · simp [hi, siteLeft]
        · have hi_eq : i.1 = L - 1 := by omega
          simp [last, Fin.ext_iff, hi_eq]
      right_inv := fun
        | Sum.inl i => by simp [siteLeft, i.2]
        | Sum.inr () => by simp [last] }
  have hz_sq (i : Fin L) :
      spiralChain p k ω t amp i 2 ^ 2 = p.S ^ 2 * (1 - amp i ^ 2) := by
    simp only [spiralChain, vec3_two, mul_pow]
    rw [Real.sq_sqrt (sub_nonneg.mpr (sq_le_one_of_abs_le_one (hamp i)))]
  have hsum_A :
      ∑ n : Fin L, spiralChain p k ω t amp n 2 ^ 2 =
        p.S ^ 2 * (∑ n : Fin (L - 1), (1 - amp (siteLeft n) ^ 2) + (1 - amp last ^ 2)) := by
    rw [Fintype.sum_equiv eFin _ (fun x ↦ match x with
      | Sum.inl i => p.S ^ 2 * (1 - amp (siteLeft i) ^ 2)
      | Sum.inr () => p.S ^ 2 * (1 - amp last ^ 2)) (fun i ↦ by
        by_cases hi : i.1 < L - 1
        · simp only [eFin, Equiv.coe_fn_mk, hi, ↓reduceDIte]
          rw [hz_sq]
          rfl
        · have hi_eq : i = last := by ext; simp only [last]; omega
          simp only [eFin, Equiv.coe_fn_mk, hi, ↓reduceDIte]
          rw [hi_eq, hz_sq])]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    rw [← Finset.mul_sum, ← mul_add]
  have hlt : ¬ (last : ℕ) < L - 1 := by simp [last]
  have hsum_H :
      ∑ n : Fin L, spiralChain p k ω t amp n 2 =
        p.S * (∑ n : Fin (L - 1), √(1 - amp (siteLeft n) ^ 2) + √(1 - amp last ^ 2)) := by
    rw [Fintype.sum_equiv eFin _ (fun x ↦ match x with
      | Sum.inl i => p.S * √(1 - amp (siteLeft i) ^ 2)
      | Sum.inr () => p.S * √(1 - amp last ^ 2)) (fun i ↦ by
        by_cases hi : i.1 < L - 1
        · simp [eFin, hi, siteLeft, spiralChain]
        · have hi_eq : i = last := by ext; simp only [last]; omega
          simp [eFin, hlt, hi_eq, spiralChain])]
    simp only [Fintype.sum_sum_type, Fintype.sum_unique]
    rw [← Finset.mul_sum, ← mul_add]
  rw [hamiltonian_def, div_eq_iff hden]
  have hbond_sum :
      -2 * p.J * ∑ n : Fin (L - 1),
          inner ℝ (spiralChain p k ω t amp (siteLeft n))
            (spiralChain p k ω t amp (siteRight n)) +
        p.D * ∑ n : Fin (L - 1),
          (spiralChain p k ω t amp (siteLeft n) 0 * spiralChain p k ω t amp (siteRight n) 1 -
            spiralChain p k ω t amp (siteLeft n) 1 * spiralChain p k ω t amp (siteRight n) 0) =
      (2 * p.J * p.S ^ 2) *
        (-p.W * ∑ n : Fin (L - 1), amp (siteLeft n) * amp (siteRight n) -
          ∑ n : Fin (L - 1), √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2)) := by
    calc
      _ = ∑ n : Fin (L - 1),
          (-2 * p.J * inner ℝ (spiralChain p k ω t amp (siteLeft n))
              (spiralChain p k ω t amp (siteRight n)) +
            p.D * (spiralChain p k ω t amp (siteLeft n) 0 *
                spiralChain p k ω t amp (siteRight n) 1 -
              spiralChain p k ω t amp (siteLeft n) 1 *
                spiralChain p k ω t amp (siteRight n) 0)) := by
            simp only [Finset.mul_sum, Finset.sum_add_distrib]
      _ = ∑ n : Fin (L - 1), (2 * p.J * p.S ^ 2) *
            (-p.W * (amp (siteLeft n) * amp (siteRight n)) -
              √(1 - amp (siteLeft n) ^ 2) * √(1 - amp (siteRight n) ^ 2)) :=
            Finset.sum_congr rfl fun n _ ↦ hbond n
      _ = _ := by
            simp only [← Finset.mul_sum, Finset.sum_sub_distrib, mul_sub]
  rw [show -2 * p.J * ∑ n : Fin (L - 1),
          inner ℝ (spiralChain p k ω t amp (siteLeft n))
            (spiralChain p k ω t amp (siteRight n)) +
        p.A * ∑ n : Fin L, spiralChain p k ω t amp n 2 ^ 2 +
        p.D * ∑ n : Fin (L - 1),
          (spiralChain p k ω t amp (siteLeft n) 0 * spiralChain p k ω t amp (siteRight n) 1 -
            spiralChain p k ω t amp (siteLeft n) 1 * spiralChain p k ω t amp (siteRight n) 0) -
        p.H * ∑ n : Fin L, spiralChain p k ω t amp n 2 =
      (-2 * p.J * ∑ n : Fin (L - 1),
          inner ℝ (spiralChain p k ω t amp (siteLeft n))
            (spiralChain p k ω t amp (siteRight n)) +
        p.D * ∑ n : Fin (L - 1),
          (spiralChain p k ω t amp (siteLeft n) 0 * spiralChain p k ω t amp (siteRight n) 1 -
            spiralChain p k ω t amp (siteLeft n) 1 * spiralChain p k ω t amp (siteRight n) 0)) +
        p.A * ∑ n : Fin L, spiralChain p k ω t amp n 2 ^ 2 -
        p.H * ∑ n : Fin L, spiralChain p k ω t amp n 2 by ring]
  rw [hbond_sum, hsum_A, hsum_H, bondEnergy_def]
  have hA : p.A = 2 * p.J * p.B := by rw [ChiralHelimagnetParams.B_def]; field_simp [hJ]
  have hH : p.H = 2 * p.J * p.S * p.beta := by
    rw [ChiralHelimagnetParams.beta_def]; field_simp [hJ, p.S_pos.ne']
  rw [hA, hH]
  ring

/-- **Forced ferromagnetic ground-state minimality**: for any 3D spin configuration `s` of length
`S` on `Fin L`, whenever `0 ≤ p.B` and `p.beta ≥ 2 * (p.W + p.B - 1)` (in particular whenever
`p.betaCrit < p.beta`), the forced ferromagnetic state `groundStateChain p L` minimizes
`hamiltonian p`. -/
theorem hamiltonian_groundState_le (p : ChiralHelimagnetParams) {L : ℕ}
    (hB : 0 ≤ p.B) (hbeta : 2 * (p.W + p.B - 1) ≤ p.beta)
    {s : Fin L → EuclideanSpace ℝ (Fin 3)} (hnorm : ∀ n, ‖s n‖ = p.S) :
    hamiltonian p (groundStateChain p L) ≤ hamiltonian p s := by
  have hJ_pos : 0 < p.J := p.J_pos
  have hS : 0 < p.S := p.S_pos
  have hS2 : 0 < 2 * p.J * p.S ^ 2 := by positivity
  have hJ : p.J ≠ 0 := p.J_pos.ne'
  have hD : p.D = 2 * p.J * p.q0 := by rw [ChiralHelimagnetParams.q0_def]; field_simp [hJ]
  have hA : p.A = 2 * p.J * p.B := by rw [ChiralHelimagnetParams.B_def]; field_simp [hJ]
  have hH : p.H = 2 * p.J * p.S * p.beta := by
    rw [ChiralHelimagnetParams.beta_def]; field_simp [hJ, hS.ne']
  let z (i : Fin L) : ℝ := s i 2 / p.S
  let ρ (i : Fin L) : ℝ := √(s i 0 ^ 2 + s i 1 ^ 2) / p.S
  have hunit (i : Fin L) : ρ i ^ 2 + z i ^ 2 = 1 := by
    have hsq := congrArg (fun x : ℝ ↦ x ^ 2) (hnorm i)
    rw [EuclideanSpace.norm_sq_eq] at hsq
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq
    dsimp [ρ, z]
    rw [div_pow, Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _)), div_pow, ← add_div,
      div_eq_one_iff_eq (pow_pos hS 2).ne']
    linarith
  have hz_le (i : Fin L) : |z i| ≤ 1 := by
    have : z i ^ 2 ≤ 1 := by linarith [sq_nonneg (ρ i), hunit i]
    exact abs_le_one_of_sq_le_one this
  have hρ_nonneg (i : Fin L) : 0 ≤ ρ i := by positivity
  have hbond_ineq (n : Fin (L - 1)) :
      (2 * p.J * p.S ^ 2) * (1 - p.W * (ρ (siteLeft n) * ρ (siteRight n)) -
          z (siteLeft n) * z (siteRight n)) ≤
        2 * p.J * p.S ^ 2 -
          2 * p.J * inner ℝ (s (siteLeft n)) (s (siteRight n)) +
          p.D * (s (siteLeft n) 0 * s (siteRight n) 1 -
            s (siteLeft n) 1 * s (siteRight n) 0) := by
    set u := s (siteLeft n)
    set v := s (siteRight n)
    have hcs_xy :
        |u 0 * v 0 + u 1 * v 1 - p.q0 * (u 0 * v 1 - u 1 * v 0)| ≤
          p.W * √(u 0 ^ 2 + u 1 ^ 2) * √(v 0 ^ 2 + v 1 ^ 2) := by
      have hid :
          (u 0 * v 0 + u 1 * v 1 - p.q0 * (u 0 * v 1 - u 1 * v 0)) ^ 2 +
            (u 0 * v 1 - u 1 * v 0 + p.q0 * (u 0 * v 0 + u 1 * v 1)) ^ 2 =
          (1 + p.q0 ^ 2) * (u 0 ^ 2 + u 1 ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      have hsq :
          (u 0 * v 0 + u 1 * v 1 - p.q0 * (u 0 * v 1 - u 1 * v 0)) ^ 2 ≤
            (p.W * √(u 0 ^ 2 + u 1 ^ 2) * √(v 0 ^ 2 + v 1 ^ 2)) ^ 2 := by
        calc
          _ ≤ (u 0 * v 0 + u 1 * v 1 - p.q0 * (u 0 * v 1 - u 1 * v 0)) ^ 2 +
                (u 0 * v 1 - u 1 * v 0 + p.q0 * (u 0 * v 0 + u 1 * v 1)) ^ 2 :=
              le_add_of_nonneg_right (sq_nonneg _)
          _ = p.W ^ 2 * (√(u 0 ^ 2 + u 1 ^ 2)) ^ 2 * (√(v 0 ^ 2 + v 1 ^ 2)) ^ 2 := by
              rw [hid, p.W_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          _ = _ := by ring
      have hrhs : 0 ≤ p.W * √(u 0 ^ 2 + u 1 ^ 2) * √(v 0 ^ 2 + v 1 ^ 2) :=
        mul_nonneg (mul_nonneg p.W_pos.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
      simpa [abs_of_nonneg hrhs] using sq_le_sq.mp hsq
    have hupper := (le_abs_self _).trans hcs_xy
    have hinn : inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [RCLike.inner_apply, conj_trivial]
      ring
    rw [hinn, hD]
    have hprod :
        √(u 0 ^ 2 + u 1 ^ 2) * √(v 0 ^ 2 + v 1 ^ 2) =
          p.S ^ 2 * (ρ (siteLeft n) * ρ (siteRight n)) := by
      dsimp [ρ, u, v]
      field_simp [hS.ne']
    have hzprod : u 2 * v 2 = p.S ^ 2 * (z (siteLeft n) * z (siteRight n)) := by
      dsimp [z, u, v]
      field_simp [hS.ne']
    have hupper_rw :
        u 0 * v 0 + u 1 * v 1 - p.q0 * (u 0 * v 1 - u 1 * v 0) ≤
          p.W * p.S ^ 2 * (ρ (siteLeft n) * ρ (siteRight n)) := by
      calc
        u 0 * v 0 + u 1 * v 1 - p.q0 * (u 0 * v 1 - u 1 * v 0)
          ≤ p.W * (√(u 0 ^ 2 + u 1 ^ 2) * √(v 0 ^ 2 + v 1 ^ 2)) := by
              simpa [mul_assoc] using hupper
        _ = p.W * p.S ^ 2 * (ρ (siteLeft n) * ρ (siteRight n)) := by
              rw [hprod]; ring
    have hupperJ := mul_le_mul_of_nonneg_left hupper_rw (mul_pos two_pos p.J_pos).le
    rw [hzprod]
    linarith
  have hpair (n : Fin (L - 1)) :
      1 - p.W * (ρ (siteLeft n) * ρ (siteRight n)) - z (siteLeft n) * z (siteRight n) ≥
        -((p.W - 1) / 2) * (ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2) := by
    have hcs1 : ρ (siteLeft n) * ρ (siteRight n) + z (siteLeft n) * z (siteRight n) ≤ 1 := by
      have hsq : (ρ (siteLeft n) * z (siteRight n) - z (siteLeft n) * ρ (siteRight n)) ^ 2 ≥ 0 :=
        sq_nonneg _
      have hid :
          (ρ (siteLeft n) * ρ (siteRight n) + z (siteLeft n) * z (siteRight n)) ^ 2 +
            (ρ (siteLeft n) * z (siteRight n) - z (siteLeft n) * ρ (siteRight n)) ^ 2 =
          (ρ (siteLeft n) ^ 2 + z (siteLeft n) ^ 2) *
            (ρ (siteRight n) ^ 2 + z (siteRight n) ^ 2) := by ring
      rw [hunit (siteLeft n), hunit (siteRight n), mul_one] at hid
      have hle1 :
          (ρ (siteLeft n) * ρ (siteRight n) + z (siteLeft n) * z (siteRight n)) ^ 2 ≤ 1 := by
        linarith
      exact (abs_le.mp (abs_le_one_of_sq_le_one hle1)).2
    have h2ab :
        2 * (ρ (siteLeft n) * ρ (siteRight n)) ≤ ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2 := by
      nlinarith [sq_nonneg (ρ (siteLeft n) - ρ (siteRight n))]
    have hW1 : 0 ≤ p.W - 1 := sub_nonneg.mpr p.one_le_W
    nlinarith
  have hgs_val :
      hamiltonian p (groundStateChain p L) =
        (2 * p.J * p.S ^ 2) * (-((L - 1 : ℕ) : ℝ) + p.B * (L : ℝ) - p.beta * (L : ℝ)) := by
    have hnorm_gs : ‖(!₂[0, 0, p.S] : EuclideanSpace ℝ (Fin 3))‖ = p.S := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      rw [fin3_zero, fin3_one, fin3_two]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add]
      exact Real.sqrt_sq p.S_pos.le
    simp [hamiltonian_def, groundStateChain_apply, hnorm_gs, fin3_two, hA, hH]
    ring
  -- Combine bond terms and site terms
  rw [← sub_nonneg]
  have hsum_bonds :
      -2 * p.J * ∑ n : Fin (L - 1), inner ℝ (s (siteLeft n)) (s (siteRight n)) +
        p.D * ∑ n : Fin (L - 1),
          (s (siteLeft n) 0 * s (siteRight n) 1 - s (siteLeft n) 1 * s (siteRight n) 0) +
        (2 * p.J * p.S ^ 2) * ((L - 1 : ℕ) : ℝ) ≥
      -(2 * p.J * p.S ^ 2) * (p.W - 1) * ∑ i : Fin L, ρ i ^ 2 := by
    have h1 :
        ∑ n : Fin (L - 1), (2 * p.J * p.S ^ 2) *
          (-((p.W - 1) / 2) * (ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2)) ≤
        -2 * p.J * ∑ n : Fin (L - 1), inner ℝ (s (siteLeft n)) (s (siteRight n)) +
          p.D * ∑ n : Fin (L - 1),
            (s (siteLeft n) 0 * s (siteRight n) 1 - s (siteLeft n) 1 * s (siteRight n) 0) +
          (2 * p.J * p.S ^ 2) * ((L - 1 : ℕ) : ℝ) := by
      have hterm (n : Fin (L - 1)) :=
        (mul_le_mul_of_nonneg_left (hpair n) hS2.le).trans (hbond_ineq n)
      calc
        ∑ n : Fin (L - 1), (2 * p.J * p.S ^ 2) *
            (-((p.W - 1) / 2) * (ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2))
          ≤ ∑ n : Fin (L - 1),
              (2 * p.J * p.S ^ 2 -
                2 * p.J * inner ℝ (s (siteLeft n)) (s (siteRight n)) +
                p.D * (s (siteLeft n) 0 * s (siteRight n) 1 -
                  s (siteLeft n) 1 * s (siteRight n) 0)) :=
              Finset.sum_le_sum fun n _ ↦ hterm n
        _ = _ := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
            ring
    have h2 :
        ∑ n : Fin (L - 1), (ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2) ≤
          2 * ∑ i : Fin L, ρ i ^ 2 := by
      rw [Finset.sum_add_distrib, two_mul]
      refine add_le_add ?_ ?_
      · have hinj : Function.Injective (@siteLeft L) := fun a b h ↦ by
          ext; simpa using congrArg Fin.val h
        calc
          ∑ n : Fin (L - 1), ρ (siteLeft n) ^ 2
            = ∑ i ∈ Finset.univ.image (@siteLeft L), ρ i ^ 2 :=
              (Finset.sum_image (f := fun i : Fin L ↦ ρ i ^ 2)
                fun a _ b _ h ↦ hinj h).symm
          _ ≤ ∑ i : Fin L, ρ i ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
      · have hinj : Function.Injective (@siteRight L) := fun a b h ↦ by
          ext
          have := congrArg Fin.val h
          simp only [siteRight_val] at this
          omega
        calc
          ∑ n : Fin (L - 1), ρ (siteRight n) ^ 2
            = ∑ i ∈ Finset.univ.image (@siteRight L), ρ i ^ 2 :=
              (Finset.sum_image (f := fun i : Fin L ↦ ρ i ^ 2)
                fun a _ b _ h ↦ hinj h).symm
          _ ≤ ∑ i : Fin L, ρ i ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _
    have hW1 : 0 ≤ p.W - 1 := sub_nonneg.mpr p.one_le_W
    have h3 :
        -(2 * p.J * p.S ^ 2) * (p.W - 1) * ∑ i : Fin L, ρ i ^ 2 ≤
          ∑ n : Fin (L - 1), (2 * p.J * p.S ^ 2) *
            (-((p.W - 1) / 2) * (ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2)) := by
      have hnonpos : (2 * p.J * p.S ^ 2) * (-((p.W - 1) / 2)) ≤ 0 := by
        rw [mul_neg, neg_nonpos]
        exact mul_nonneg hS2.le (div_nonneg hW1 two_pos.le)
      have hmul := mul_le_mul_of_nonpos_left h2 hnonpos
      calc
        -(2 * p.J * p.S ^ 2) * (p.W - 1) * ∑ i : Fin L, ρ i ^ 2
          = (2 * p.J * p.S ^ 2) * (-((p.W - 1) / 2)) * (2 * ∑ i : Fin L, ρ i ^ 2) := by ring
        _ ≤ (2 * p.J * p.S ^ 2) * (-((p.W - 1) / 2)) *
              ∑ n : Fin (L - 1), (ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2) := hmul
        _ = ∑ n : Fin (L - 1), (2 * p.J * p.S ^ 2) *
              (-((p.W - 1) / 2) * (ρ (siteLeft n) ^ 2 + ρ (siteRight n) ^ 2)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            ring
    exact h3.trans h1
  have hsite_sum :
      p.A * ∑ n : Fin L, s n 2 ^ 2 - p.H * ∑ n : Fin L, s n 2 -
        (2 * p.J * p.S ^ 2) * (p.B * (L : ℝ) - p.beta * (L : ℝ)) =
      (2 * p.J * p.S ^ 2) * ∑ i : Fin L, (p.beta * (1 - z i) - p.B * ρ i ^ 2) := by
    have hzi (i : Fin L) : s i 2 = p.S * z i := by dsimp [z]; field_simp [hS.ne']
    have hρi (i : Fin L) : ρ i ^ 2 = 1 - z i ^ 2 := by linarith [hunit i]
    calc
      _ = ∑ i : Fin L, (p.A * s i 2 ^ 2 - p.H * s i 2 - (2 * p.J * p.S ^ 2) * (p.B - p.beta)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]
          ring
      _ = ∑ i : Fin L, (2 * p.J * p.S ^ 2) * (p.beta * (1 - z i) - p.B * ρ i ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hzi i, hρi i, hA, hH]
          ring
      _ = _ := by rw [← Finset.mul_sum]
  have hsite_bound :
      0 ≤ ∑ i : Fin L, ((p.beta * (1 - z i) - p.B * ρ i ^ 2) - (p.W - 1) * ρ i ^ 2) := by
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have h1z : 0 ≤ 1 - z i := sub_nonneg.mpr (le_abs_self (z i) |>.trans (hz_le i))
    have h1pz : 1 + z i ≤ 2 := by linarith [(abs_le.mp (hz_le i)).2]
    have hρsq : ρ i ^ 2 = (1 - z i) * (1 + z i) := by linarith [hunit i]
    have hW1 : 0 ≤ p.W - 1 := sub_nonneg.mpr p.one_le_W
    rw [hρsq]
    have hc : p.beta - (p.W - 1 + p.B) * (1 + z i) ≥ 0 := by nlinarith
    calc
      p.beta * (1 - z i) - p.B * ((1 - z i) * (1 + z i)) - (p.W - 1) * ((1 - z i) * (1 + z i))
        = (1 - z i) * (p.beta - (p.W - 1 + p.B) * (1 + z i)) := by ring
      _ ≥ 0 := mul_nonneg h1z hc
  rw [hamiltonian_def, hgs_val]
  calc
    0 ≤ (2 * p.J * p.S ^ 2) *
          ∑ i : Fin L, ((p.beta * (1 - z i) - p.B * ρ i ^ 2) - (p.W - 1) * ρ i ^ 2) :=
        mul_nonneg hS2.le hsite_bound
    _ = (2 * p.J * p.S ^ 2) * ∑ i : Fin L, (p.beta * (1 - z i) - p.B * ρ i ^ 2) -
          (2 * p.J * p.S ^ 2) * (p.W - 1) * ∑ i : Fin L, ρ i ^ 2 := by
        simp only [Finset.sum_sub_distrib, mul_sub, ← Finset.mul_sum]
        ring
    _ ≤ _ := by
        rw [← hsite_sum]
        linarith [hsum_bonds]

/-- Forced ferromagnetic ground-state minimality under the critical field threshold
`p.betaCrit < p.beta` (`DarkBreathers.tex:82, 411`). -/
theorem hamiltonian_groundState_le_of_betaCrit_lt (p : ChiralHelimagnetParams) {L : ℕ}
    (hB : 0 ≤ p.B) (hbeta : p.betaCrit < p.beta)
    {s : Fin L → EuclideanSpace ℝ (Fin 3)} (hnorm : ∀ n, ‖s n‖ = p.S) :
    hamiltonian p (groundStateChain p L) ≤ hamiltonian p s :=
  hamiltonian_groundState_le p hB
    (by rw [ChiralHelimagnetParams.betaCrit_def] at hbeta; linarith) hnorm

/-! ### Discrete Equations of Motion and Traveling/Standing Wave Reduction -/

/-- The dimensionless axial spin component `sₙᶻ = √(1 - ‖sₙ⁺‖²)` from raising variables. -/
noncomputable def raisingZ (sp : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) : ℝ :=
  √(1 - ‖sp n t‖ ^ 2)

theorem raisingZ_def (sp : ℤ → ℝ → ℂ) (n : ℤ) (t : ℝ) :
    raisingZ sp n t = √(1 - ‖sp n t‖ ^ 2) := by rfl

/-- Discrete spin equations of motion in complex raising variables:
`(i ℏ / (2 J S)) dsₙ⁺/dt = sₙ⁺ (sₙ₊₁ᶻ + sₙ₋₁ᶻ) - sₙᶻ (sₙ₋₁⁺ + sₙ₊₁⁺) - 2 B sₙ⁺ sₙᶻ`
`+ i (D / (2 J)) sₙᶻ (sₙ₋₁⁺ - sₙ₊₁⁺) + (H / (2 J S)) sₙ⁺`. -/
def IsRaisingMotion (p : ChiralHelimagnetParams) (sp : ℤ → ℝ → ℂ) : Prop :=
  ∀ (n : ℤ) (t : ℝ), ∃ d : ℂ, HasDerivAt (sp n) d t ∧
    (Complex.I * (p.t0 : ℂ)) * d =
      sp n t * ((raisingZ sp (n + 1) t + raisingZ sp (n - 1) t : ℝ) : ℂ) -
        (raisingZ sp n t : ℂ) * (sp (n - 1) t + sp (n + 1) t) -
        (2 * p.B : ℂ) * sp n t * (raisingZ sp n t : ℂ) +
        Complex.I * (p.q0 : ℂ) * (raisingZ sp n t : ℂ) * (sp (n - 1) t - sp (n + 1) t) +
        (p.beta : ℂ) * sp n t

/-- Unfolding lemma for `IsRaisingMotion`. -/
theorem isRaisingMotion_def (p : ChiralHelimagnetParams) (sp : ℤ → ℝ → ℂ) :
    IsRaisingMotion p sp =
      ∀ (n : ℤ) (t : ℝ), ∃ d : ℂ, HasDerivAt (sp n) d t ∧
        (Complex.I * (p.t0 : ℂ)) * d =
          sp n t * ((raisingZ sp (n + 1) t + raisingZ sp (n - 1) t : ℝ) : ℂ) -
            (raisingZ sp n t : ℂ) * (sp (n - 1) t + sp (n + 1) t) -
            (2 * p.B : ℂ) * sp n t * (raisingZ sp n t : ℂ) +
            Complex.I * (p.q0 : ℂ) * (raisingZ sp n t : ℂ) * (sp (n - 1) t - sp (n + 1) t) +
            (p.beta : ℂ) * sp n t := by
  rfl

/-- Coupled real discrete amplitude system in dimensionless
time `τ = t / t₀` for transverse spin accumulation `sₙ(τ) ∈ [-1, 1]`. -/
def IsAmplitudeSystem (p : ChiralHelimagnetParams) (k ω : ℝ) (amp : ℤ → ℝ → ℝ) : Prop :=
  ∀ (n : ℤ) (τ : ℝ),
    p.effectiveFreq ω * amp n τ =
      amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
        2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
        √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
          p.W * Real.cos (k * p.a + p.delta) ∧
    HasDerivAt (amp n)
      (√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
        p.W * Real.sin (k * p.a + p.delta)) τ

/-- Unfolding lemma for `IsAmplitudeSystem`. -/
theorem isAmplitudeSystem_def (p : ChiralHelimagnetParams) (k ω : ℝ) (amp : ℤ → ℝ → ℝ) :
    IsAmplitudeSystem p k ω amp =
      ∀ (n : ℤ) (τ : ℝ),
        p.effectiveFreq ω * amp n τ =
          amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
            2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
            √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
              p.W * Real.cos (k * p.a + p.delta) ∧
        HasDerivAt (amp n)
          (√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
            p.W * Real.sin (k * p.a + p.delta)) τ := by
  rfl

private lemma complex_one_sub_I_q0 (p : ChiralHelimagnetParams) :
    (1 : ℂ) - Complex.I * (p.q0 : ℂ) =
      (p.W : ℂ) * Complex.exp (-Complex.I * (p.delta : ℂ)) := by
  rw [show -Complex.I * (p.delta : ℂ) = ((-p.delta : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg, p.cos_delta, p.sin_delta]
  push_cast
  have hW : (p.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.W_pos.ne'
  field_simp [hW]
  ring

private lemma complex_one_add_I_q0 (p : ChiralHelimagnetParams) :
    (1 : ℂ) + Complex.I * (p.q0 : ℂ) =
      (p.W : ℂ) * Complex.exp (Complex.I * (p.delta : ℂ)) := by
  rw [mul_comm Complex.I (p.delta : ℂ), Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, p.cos_delta, p.sin_delta]
  push_cast
  have hW : (p.W : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr p.W_pos.ne'
  field_simp [hW]

private lemma hasDerivAt_cexp_phase (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((a - b * s : ℝ) : ℂ)))
      ((-Complex.I * (b : ℂ)) * Complex.exp (Complex.I * ((a - b * t : ℝ) : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a - b * s) (-b) t :=
    (((hasDerivAt_id t).const_mul b).const_sub a).congr_deriv (by ring)
  have hinner : HasDerivAt (fun s : ℝ ↦ Complex.I * ((a - b * s : ℝ) : ℂ))
      (-Complex.I * (b : ℂ)) t :=
    (hlin.ofReal_comp.const_mul Complex.I).congr_deriv (by push_cast; ring)
  exact hinner.cexp.congr_deriv (by ring)

private lemma hasDerivAt_cexp_neg_phase (a b t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * ((a - b * s : ℝ) : ℂ)))
      ((Complex.I * (b : ℂ)) * Complex.exp (-Complex.I * ((a - b * t : ℝ) : ℂ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ a - b * s) (-b) t :=
    (((hasDerivAt_id t).const_mul b).const_sub a).congr_deriv (by ring)
  have hinner : HasDerivAt (fun s : ℝ ↦ -Complex.I * ((a - b * s : ℝ) : ℂ))
      (Complex.I * (b : ℂ)) t :=
    (hlin.ofReal_comp.const_mul (-Complex.I)).congr_deriv (by push_cast; ring)
  exact hinner.cexp.congr_deriv (by ring)

/-- **Exact equivalence between `Sraising` and `GenEq1`/`GenEq2`**: substituting
`sₙ⁺(t) = sₙ(t / t₀) exp(i(k n a - ω t))` with real `sₙ(τ)` into the complex equations of
motion produces the coupled real amplitude system. -/
theorem isRaisingMotion_ansatz_iff (p : ChiralHelimagnetParams) (k ω : ℝ)
    (amp : ℤ → ℝ → ℝ) :
    IsRaisingMotion p (fun n t ↦
        (amp n (t / p.t0) : ℂ) * Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ))) ↔
      IsAmplitudeSystem p k ω amp := by
  let sp : ℤ → ℝ → ℂ := fun n t ↦
    (amp n (t / p.t0) : ℂ) * Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ))
  have hnorm_sp (n : ℤ) (t : ℝ) : ‖sp n t‖ = |amp n (t / p.t0)| := by
    dsimp [sp]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz_sp (n : ℤ) (t : ℝ) : raisingZ sp n t = √(1 - amp n (t / p.t0) ^ 2) := by
    rw [raisingZ_def, hnorm_sp, sq_abs]
  have hphase_ne (n : ℤ) (t : ℝ) :
      Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  have hW_cos_sin := complex_one_sub_I_q0 p
  have hW_cos_sin_plus := complex_one_add_I_q0 p
  have hderiv_phase (n : ℤ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * s : ℝ) : ℂ)))
        ((-Complex.I * (ω : ℂ)) *
          Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ))) t :=
    hasDerivAt_cexp_phase (k * (n : ℝ) * p.a) ω t
  have ht0 : p.t0 ≠ 0 := p.t0_pos.ne'
  have h_tau_deriv (n : ℤ) (t : ℝ) {d_amp : ℝ} (hd : HasDerivAt (amp n) d_amp (t / p.t0)) :
      HasDerivAt (fun s : ℝ ↦ (amp n (s / p.t0) : ℂ)) ((d_amp / p.t0 : ℝ) : ℂ) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s / p.t0) (1 / p.t0) t := by
      simpa using (hasDerivAt_id t).div_const p.t0
    have hcomp := (hd.comp t hlin).ofReal_comp
    simpa [one_div, div_eq_mul_inv, mul_comm] using hcomp
  have hrel (n : ℤ) (t : ℝ) :
      let τ := t / p.t0
      let E := Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ))
      let rhs :=
        sp n t * ((raisingZ sp (n + 1) t + raisingZ sp (n - 1) t : ℝ) : ℂ) -
          (raisingZ sp n t : ℂ) * (sp (n - 1) t + sp (n + 1) t) -
          (2 * p.B : ℂ) * sp n t * (raisingZ sp n t : ℂ) +
          Complex.I * (p.q0 : ℂ) * (raisingZ sp n t : ℂ) * (sp (n - 1) t - sp (n + 1) t) +
          (p.beta : ℂ) * sp n t
      rhs - (p.t0 * ω : ℂ) * sp n t =
        E * (((amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
            2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
            √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
              p.W * Real.cos (k * p.a + p.delta) -
            p.effectiveFreq ω * amp n τ : ℝ) : ℂ) +
          Complex.I * ((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
            p.W * Real.sin (k * p.a + p.delta) : ℝ) : ℂ)) := by
    intro τ E rhs
    have hsp_n : sp n t = (amp n τ : ℂ) * E := rfl
    have hsp_prev :
        sp (n - 1) t =
          (amp (n - 1) τ : ℂ) * E * Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) := by
      dsimp [sp, τ, E]
      symm
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hsp_next :
        sp (n + 1) t = (amp (n + 1) τ : ℂ) * E * Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) := by
      dsimp [sp, τ, E]
      symm
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hz0 : raisingZ sp n t = √(1 - amp n τ ^ 2) := hz_sp n t
    have hz1 : raisingZ sp (n + 1) t = √(1 - amp (n + 1) τ ^ 2) := hz_sp (n + 1) t
    have hz_1 : raisingZ sp (n - 1) t = √(1 - amp (n - 1) τ ^ 2) := hz_sp (n - 1) t
    have hE_prev :
        Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) * ((1 : ℂ) - Complex.I * (p.q0 : ℂ)) =
          (p.W : ℂ) * ((Real.cos (k * p.a + p.delta) : ℂ) -
            Complex.I * (Real.sin (k * p.a + p.delta) : ℂ)) := by
      have harg :
          Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (p.delta : ℂ)) =
            Complex.exp (-Complex.I * ((k * p.a + p.delta : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) * ((1 : ℂ) - Complex.I * (p.q0 : ℂ))
          = Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) *
              ((p.W : ℂ) * Complex.exp (-Complex.I * (p.delta : ℂ))) := by rw [hW_cos_sin]
        _ = (p.W : ℂ) * (Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) *
              Complex.exp (-Complex.I * (p.delta : ℂ))) := by ring
        _ = (p.W : ℂ) * Complex.exp (-Complex.I * ((k * p.a + p.delta : ℝ) : ℂ)) := by rw [harg]
        _ = _ := by
          rw [show -Complex.I * ((k * p.a + p.delta : ℝ) : ℂ) =
              ((-(k * p.a + p.delta) : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
            Real.cos_neg, Real.sin_neg]
          push_cast
          ring
    have hE_next :
        Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) * ((1 : ℂ) + Complex.I * (p.q0 : ℂ)) =
          (p.W : ℂ) * ((Real.cos (k * p.a + p.delta) : ℂ) +
            Complex.I * (Real.sin (k * p.a + p.delta) : ℂ)) := by
      rw [hW_cos_sin_plus]
      have harg :
          Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) * Complex.exp (Complex.I * (p.delta : ℂ)) =
            Complex.exp (Complex.I * ((k * p.a + p.delta : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc
        Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) *
            ((p.W : ℂ) * Complex.exp (Complex.I * (p.delta : ℂ)))
          = (p.W : ℂ) * (Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (p.delta : ℂ))) := by ring
        _ = (p.W : ℂ) * Complex.exp (Complex.I * ((k * p.a + p.delta : ℝ) : ℂ)) := by rw [harg]
        _ = _ := by
          rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          push_cast
          ring
    have hOmega : p.t0 * ω - p.beta = p.effectiveFreq ω := by
      rw [ChiralHelimagnetParams.t0_def, ChiralHelimagnetParams.beta_def,
        ChiralHelimagnetParams.effectiveFreq_def]
      ring
    dsimp [rhs]
    rw [hz0, hz1, hz_1, hsp_n, hsp_prev, hsp_next]
    have hstep :
        (amp n τ : ℂ) * E * ((√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2) : ℝ) : ℂ) -
          (√(1 - amp n τ ^ 2) : ℂ) *
            ((amp (n - 1) τ : ℂ) * E * Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) +
              (amp (n + 1) τ : ℂ) * E * Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ))) -
          (2 * p.B : ℂ) * ((amp n τ : ℂ) * E) * (√(1 - amp n τ ^ 2) : ℂ) +
          Complex.I * (p.q0 : ℂ) * (√(1 - amp n τ ^ 2) : ℂ) *
            ((amp (n - 1) τ : ℂ) * E * Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) -
              (amp (n + 1) τ : ℂ) * E * Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ))) +
          (p.beta : ℂ) * ((amp n τ : ℂ) * E) -
          ((p.t0 : ℂ) * (ω : ℂ)) * ((amp n τ : ℂ) * E) =
        E * (((amp n τ : ℂ) * ((√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2) : ℝ) : ℂ) -
            (2 * p.B : ℂ) * (amp n τ : ℂ) * (√(1 - amp n τ ^ 2) : ℂ) -
            (√(1 - amp n τ ^ 2) : ℂ) *
              ((amp (n - 1) τ : ℂ) *
                  (Complex.exp (-Complex.I * ((k * p.a : ℝ) : ℂ)) *
                    ((1 : ℂ) - Complex.I * (p.q0 : ℂ))) +
                (amp (n + 1) τ : ℂ) *
                  (Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) *
                    ((1 : ℂ) + Complex.I * (p.q0 : ℂ)))) -
            (p.effectiveFreq ω : ℂ) * (amp n τ : ℂ))) := by
      have hOmC : (p.t0 : ℂ) * (ω : ℂ) - (p.beta : ℂ) = (p.effectiveFreq ω : ℂ) := by
        exact_mod_cast hOmega
      linear_combination -E * (amp n τ : ℂ) * hOmC
    rw [hstep, hE_prev, hE_next]
    push_cast
    ring
  constructor
  · intro h n τ
    obtain ⟨d, hd, heq⟩ := h n (τ * p.t0)
    have hτ : (τ * p.t0) / p.t0 = τ := mul_div_cancel_right₀ τ ht0
    let E := Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * (τ * p.t0) : ℝ) : ℂ))
    have hE : E ≠ 0 := hphase_ne n (τ * p.t0)
    have hd_amp :
        HasDerivAt (fun s : ℝ ↦ (amp n (s / p.t0) : ℂ))
          (((d - ((amp n τ : ℂ) * ((-Complex.I * (ω : ℂ)) * E))) / E)) (τ * p.t0) := by
      have hsp_eq : (fun s : ℝ ↦ (amp n (s / p.t0) : ℂ)) =
          fun s ↦ sp n s * Complex.exp (-Complex.I * ((k * (n : ℝ) * p.a - ω * s : ℝ) : ℂ)) := by
        ext s
        dsimp [sp]
        rw [mul_assoc, ← Complex.exp_add]
        simp
      have hneg_phase := hasDerivAt_cexp_neg_phase (k * (n : ℝ) * p.a) ω (τ * p.t0)
      rw [hsp_eq]
      have hprod := hd.mul hneg_phase
      refine hprod.congr_deriv ?_
      have hEE :
          E * Complex.exp (-Complex.I * ((k * (n : ℝ) * p.a - ω * (τ * p.t0) : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        simp
      have hEinv :
          Complex.exp (-Complex.I * ((k * (n : ℝ) * p.a - ω * (τ * p.t0) : ℝ) : ℂ)) = E⁻¹ :=
        eq_inv_of_mul_eq_one_right hEE
      rw [hEinv]
      dsimp only [sp]
      rw [hτ]
      dsimp only [E]
      field_simp [hphase_ne n (τ * p.t0)]
      ring
    -- Scale back from s = τ * t0 to τ
    have hcomp_c :
        HasDerivAt (fun u : ℝ ↦ (amp n u : ℂ))
          ((p.t0 : ℂ) * ((d - (amp n τ : ℂ) * (-Complex.I * (ω : ℂ) * E)) / E)) τ := by
      have hlin : HasDerivAt (fun u : ℝ ↦ u * p.t0) p.t0 τ := by
        simpa using (hasDerivAt_id τ).mul_const p.t0
      have hc := hd_amp.scomp τ hlin
      refine (hc.congr_deriv ?_).congr_of_eventuallyEq
        (.of_forall fun u ↦ by dsimp [Function.comp_def]; rw [mul_div_cancel_right₀ u ht0])
      rw [Complex.real_smul]
    have hderiv_val :
        (p.t0 : ℂ) * ((d - (amp n τ : ℂ) * (-Complex.I * (ω : ℂ) * E)) / E) =
          ((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
            p.W * Real.sin (k * p.a + p.delta) : ℝ) : ℂ) -
          Complex.I * ((amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
            2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
            √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
              p.W * Real.cos (k * p.a + p.delta) -
            p.effectiveFreq ω * amp n τ : ℝ) : ℂ) := by
      have hrel' := hrel n (τ * p.t0)
      rw [hz_sp n (τ * p.t0), hz_sp (n + 1) (τ * p.t0), hz_sp (n - 1) (τ * p.t0)] at hrel'
      dsimp only [sp] at hrel'
      rw [hτ] at hrel'
      change (Complex.I * (p.t0 : ℂ)) * d =
        sp n (τ * p.t0) * ((raisingZ sp (n + 1) (τ * p.t0) +
            raisingZ sp (n - 1) (τ * p.t0) : ℝ) : ℂ) -
          (raisingZ sp n (τ * p.t0) : ℂ) * (sp (n - 1) (τ * p.t0) + sp (n + 1) (τ * p.t0)) -
          (2 * p.B : ℂ) * sp n (τ * p.t0) * (raisingZ sp n (τ * p.t0) : ℂ) +
          Complex.I * (p.q0 : ℂ) * (raisingZ sp n (τ * p.t0) : ℂ) *
            (sp (n - 1) (τ * p.t0) - sp (n + 1) (τ * p.t0)) +
          (p.beta : ℂ) * sp n (τ * p.t0) at heq
      rw [hz_sp n (τ * p.t0), hz_sp (n + 1) (τ * p.t0), hz_sp (n - 1) (τ * p.t0)] at heq
      dsimp only [sp] at heq
      rw [hτ] at heq
      have hI :
          Complex.I * ((p.t0 : ℂ) * ((d - (amp n τ : ℂ) * (-Complex.I * (ω : ℂ) * E)) / E)) =
            (Complex.I * (p.t0 : ℂ) * d - ((p.t0 : ℂ) * (ω : ℂ)) * ((amp n τ : ℂ) * E)) / E := by
        field_simp [hE]
        linear_combination (p.t0 : ℂ) * (amp n τ : ℂ) * (ω : ℂ) * E * Complex.I_mul_I
      have hEq1 :
          Complex.I * ((p.t0 : ℂ) * ((d - (amp n τ : ℂ) * (-Complex.I * (ω : ℂ) * E)) / E)) =
            ((amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
              2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
              √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
                p.W * Real.cos (k * p.a + p.delta) -
              p.effectiveFreq ω * amp n τ : ℝ) : ℂ) +
            Complex.I * ((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
              p.W * Real.sin (k * p.a + p.delta) : ℝ) : ℂ) := by
        rw [hI, heq]
        have hrel_tau := hrel'
        rw [hrel_tau]
        exact mul_div_cancel_left₀ _ hE
      have hII : (-Complex.I * Complex.I : ℂ) = 1 := by
        rw [neg_mul Complex.I Complex.I, Complex.I_mul_I, neg_neg]
      calc
        (p.t0 : ℂ) * ((d - (amp n τ : ℂ) * (-Complex.I * (ω : ℂ) * E)) / E)
          = (-Complex.I * Complex.I) * ((p.t0 : ℂ) *
              ((d - (amp n τ : ℂ) * (-Complex.I * (ω : ℂ) * E)) / E)) := by
              rw [hII, one_mul]
        _ = -Complex.I * (Complex.I * ((p.t0 : ℂ) *
              ((d - (amp n τ : ℂ) * (-Complex.I * (ω : ℂ) * E)) / E))) := mul_assoc _ _ _
        _ = -Complex.I * (((amp n τ * (√(1 - amp (n + 1) τ ^ 2) +
                √(1 - amp (n - 1) τ ^ 2)) -
              2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
              √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
                p.W * Real.cos (k * p.a + p.delta) -
              p.effectiveFreq ω * amp n τ : ℝ) : ℂ) +
            Complex.I * ((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
              p.W * Real.sin (k * p.a + p.delta) : ℝ) : ℂ)) := by rw [hEq1]
        _ = _ := by
              rw [mul_add, ← mul_assoc (-Complex.I) Complex.I, hII, one_mul]
              ring
    have hre := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt τ hcomp_c).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
    have him := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt τ hcomp_c).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)
    rw [hderiv_val] at hre him
    simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, zero_sub, zero_add,
      one_mul, mul_zero] at hre him
    have him_zero :
        (0 : ℝ) =
          -(amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
            2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
            √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
              p.W * Real.cos (k * p.a + p.delta) -
            p.effectiveFreq ω * amp n τ) :=
      (him.unique (hasDerivAt_const τ (0 : ℝ))).symm
    exact ⟨by linarith, hre⟩
  · intro h n t
    obtain ⟨hgen1, hgen2⟩ := h n (t / p.t0)
    have hre_diff : HasDerivAt (fun s : ℝ ↦ (amp n (s / p.t0) : ℂ))
        (((√(1 - amp n (t / p.t0) ^ 2) * (amp (n - 1) (t / p.t0) - amp (n + 1) (t / p.t0)) *
            p.W * Real.sin (k * p.a + p.delta) / p.t0 : ℝ) : ℂ)) t :=
      h_tau_deriv n t hgen2
    have hprod := hre_diff.mul (hderiv_phase n t)
    refine ⟨_, hprod, ?_⟩
    set τ := t / p.t0
    set E := Complex.exp (Complex.I * ((k * (n : ℝ) * p.a - ω * t : ℝ) : ℂ))
    have hgen1_sub :
        amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
          2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
          √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
            p.W * Real.cos (k * p.a + p.delta) -
          p.effectiveFreq ω * amp n τ = 0 := by linarith [hgen1]
    have hrel_t := hrel n t
    have hlhs :
        Complex.I * (p.t0 : ℂ) *
          (((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
              p.W * Real.sin (k * p.a + p.delta) / p.t0 : ℝ) : ℂ) * E +
            (amp n τ : ℂ) * ((-Complex.I * (ω : ℂ)) * E)) =
        (p.t0 * ω : ℂ) * sp n t +
          E * (Complex.I * ((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
            p.W * Real.sin (k * p.a + p.delta) : ℝ) : ℂ)) := by
      dsimp [sp]
      rw [Complex.ofReal_div]
      set num : ℝ :=
        √(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
          p.W * Real.sin (k * p.a + p.delta)
      have ht0C : (p.t0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
      calc
        Complex.I * (p.t0 : ℂ) * (((num : ℂ) / (p.t0 : ℂ)) * E +
            (amp n τ : ℂ) * ((-Complex.I * (ω : ℂ)) * E))
          = E * Complex.I * (num : ℂ) * ((p.t0 : ℂ) / (p.t0 : ℂ)) -
            (Complex.I * Complex.I) * ((p.t0 : ℂ) * (ω : ℂ) * ((amp n τ : ℂ) * E)) := by ring
        _ = E * (Complex.I * (num : ℂ)) +
            (p.t0 * ω : ℂ) * ((amp n τ : ℂ) * E) := by
            rw [div_self ht0C, mul_one, Complex.I_mul_I, Complex.ofReal_mul]; ring
        _ = _ := by ring
    have hrhs_eq :
        E * (((amp n τ * (√(1 - amp (n + 1) τ ^ 2) + √(1 - amp (n - 1) τ ^ 2)) -
            2 * p.B * amp n τ * √(1 - amp n τ ^ 2) -
            √(1 - amp n τ ^ 2) * (amp (n - 1) τ + amp (n + 1) τ) *
              p.W * Real.cos (k * p.a + p.delta) -
            p.effectiveFreq ω * amp n τ : ℝ) : ℂ) +
          Complex.I * ((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
            p.W * Real.sin (k * p.a + p.delta) : ℝ) : ℂ)) =
        E * (Complex.I * ((√(1 - amp n τ ^ 2) * (amp (n - 1) τ - amp (n + 1) τ) *
            p.W * Real.sin (k * p.a + p.delta) : ℝ) : ℂ)) := by
      rw [hgen1_sub]
      simp
    rw [hlhs, ← hrhs_eq]
    linear_combination -hrel_t

/-- For a static-amplitude breather (`sₙ` constant in time `τ`) with nonzero local spin
gradient `√(1 - sₙ²) (sₙ₋₁ - sₙ₊₁) ≠ 0`, `GenEq2` forces `sin(k a + δ) = 0`; in particular
`k a = -δ = -arctan(D / (2 J))` satisfies `sin(k a + δ) = 0` and `cos(k a + δ) = 1`. -/
theorem static_amplitude_wavevector (p : ChiralHelimagnetParams) {k ω : ℝ}
    {amp : ℤ → ℝ} (hsys : IsAmplitudeSystem p k ω (fun n _ ↦ amp n))
    {n : ℤ} (hgrad : √(1 - amp n ^ 2) * (amp (n - 1) - amp (n + 1)) ≠ 0) :
    Real.sin (k * p.a + p.delta) = 0 := by
  have hd := (hsys n 0).2
  have h0 : HasDerivAt (fun _ : ℝ ↦ amp n) 0 0 := hasDerivAt_const 0 (amp n)
  have heq := hd.unique h0
  rw [mul_eq_zero] at heq
  rcases heq with h | hsin
  · exfalso
    rw [mul_eq_zero] at h
    rcases h with h1 | hW
    · exact hgrad h1
    · exact p.W_pos.ne' hW
  · exact hsin

/-- Linearized spin-wave dispersion: a small-amplitude plane wave
`sₙ⁺(t) = ε exp(i(k n a - ω t))` (`ε ≠ 0`) solving the linearized Eq. (2) around `sₙᶻ = 1`
satisfies `Ω = 2 - 2 B - 2 √(1 + q₀²) cos(k a + δ) = swDispersion p (k + δ / a)`. -/
theorem linearized_dispersion_of_plane_wave (p : ChiralHelimagnetParams) {k ω : ℝ}
    {ε : ℂ} (hε : ε ≠ 0)
    (hlin : ∀ (n : ℤ) (t : ℝ),
      let sp : ℤ → ℝ → ℂ := fun m s ↦
        ε * Complex.exp (Complex.I * ((k * (m : ℝ) * p.a - ω * s : ℝ) : ℂ))
      (Complex.I * (p.t0 : ℂ)) * ((-Complex.I * (ω : ℂ)) * sp n t) =
        2 * sp n t - (sp (n - 1) t + sp (n + 1) t) - (2 * p.B : ℂ) * sp n t +
          Complex.I * (p.q0 : ℂ) * (sp (n - 1) t - sp (n + 1) t) +
          (p.beta : ℂ) * sp n t) :
    p.effectiveFreq ω = p.swDispersionShifted k ∧
      p.effectiveFreq ω = p.swDispersion (k + p.delta / p.a) := by
  have h := hlin 0 0
  dsimp only at h
  simp only [Int.cast_zero, zero_mul, mul_zero, sub_zero, Complex.ofReal_zero,
    Complex.exp_zero, mul_one] at h
  have hre_div :
      (Complex.I * (p.t0 : ℂ)) * ((-Complex.I * (ω : ℂ)) * ε) = ((p.t0 * ω : ℝ) : ℂ) * ε := by
    push_cast
    calc
      Complex.I * (p.t0 : ℂ) * ((-Complex.I * (ω : ℂ)) * ε)
        = -(Complex.I * Complex.I) * ((p.t0 : ℂ) * (ω : ℂ) * ε) := by ring
      _ = ((p.t0 : ℂ) * (ω : ℂ)) * ε := by rw [Complex.I_mul_I]; ring
  have hW_cos_sin :
      Complex.exp (Complex.I * ((-k * p.a : ℝ) : ℂ)) * ((1 : ℂ) - Complex.I * (p.q0 : ℂ)) +
        Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) * ((1 : ℂ) + Complex.I * (p.q0 : ℂ)) =
      ((2 * p.W * Real.cos (k * p.a + p.delta) : ℝ) : ℂ) := by
    have hm := complex_one_sub_I_q0 p
    have hp := complex_one_add_I_q0 p
    rw [hm, hp]
    have e1 :
        Complex.exp (Complex.I * ((-k * p.a : ℝ) : ℂ)) * Complex.exp (-Complex.I * (p.delta : ℂ)) =
          Complex.exp (-Complex.I * ((k * p.a + p.delta : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have e2 :
        Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) * Complex.exp (Complex.I * (p.delta : ℂ)) =
          Complex.exp (Complex.I * ((k * p.a + p.delta : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      _ = (p.W : ℂ) * (Complex.exp (-Complex.I * ((k * p.a + p.delta : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((k * p.a + p.delta : ℝ) : ℂ))) := by
            rw [← e1, ← e2]; ring
      _ = (p.W : ℂ) * ((2 * Real.cos (k * p.a + p.delta) : ℝ) : ℂ) := by
            rw [show -Complex.I * ((k * p.a + p.delta : ℝ) : ℂ) =
                ((-(k * p.a + p.delta) : ℝ) : ℂ) * Complex.I by push_cast; ring,
              mul_comm Complex.I ((k * p.a + p.delta : ℝ) : ℂ),
              Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
              ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
            push_cast; ring
      _ = _ := by push_cast; ring
  have hrhs_c :
      2 * ε - (ε * Complex.exp (Complex.I * ((k * (-1 : ℤ) * p.a : ℝ) : ℂ)) +
          ε * Complex.exp (Complex.I * ((k * (1 : ℤ) * p.a : ℝ) : ℂ))) -
        (2 * p.B : ℂ) * ε +
        Complex.I * (p.q0 : ℂ) *
          (ε * Complex.exp (Complex.I * ((k * (-1 : ℤ) * p.a : ℝ) : ℂ)) -
            ε * Complex.exp (Complex.I * ((k * (1 : ℤ) * p.a : ℝ) : ℂ))) +
        (p.beta : ℂ) * ε =
      (((2 - 2 * p.B - 2 * p.W * Real.cos (k * p.a + p.delta) + p.beta : ℝ) : ℂ)) * ε := by
    have hsub :
        2 * ε - (ε * Complex.exp (Complex.I * ((k * (-1 : ℤ) * p.a : ℝ) : ℂ)) +
            ε * Complex.exp (Complex.I * ((k * (1 : ℤ) * p.a : ℝ) : ℂ))) -
          (2 * p.B : ℂ) * ε +
          Complex.I * (p.q0 : ℂ) *
            (ε * Complex.exp (Complex.I * ((k * (-1 : ℤ) * p.a : ℝ) : ℂ)) -
              ε * Complex.exp (Complex.I * ((k * (1 : ℤ) * p.a : ℝ) : ℂ))) +
          (p.beta : ℂ) * ε =
        (((2 : ℂ) - (2 * p.B : ℂ) + (p.beta : ℂ)) -
          (Complex.exp (Complex.I * ((-k * p.a : ℝ) : ℂ)) * ((1 : ℂ) - Complex.I * (p.q0 : ℂ)) +
            Complex.exp (Complex.I * ((k * p.a : ℝ) : ℂ)) * ((1 : ℂ) + Complex.I * (p.q0 : ℂ)))) *
          ε := by
      have hk1 : ((k * ((-1 : ℤ) : ℝ) * p.a : ℝ) : ℂ) = ((-k * p.a : ℝ) : ℂ) := by
        push_cast; ring
      have hk2 : ((k * ((1 : ℤ) : ℝ) * p.a : ℝ) : ℂ) = ((k * p.a : ℝ) : ℂ) := by
        push_cast; ring
      rw [hk1, hk2]
      ring
    rw [hsub, hW_cos_sin]
    push_cast
    ring
  have h' :
      ((p.t0 * ω : ℝ) : ℂ) * ε =
        (((2 - 2 * p.B - 2 * p.W * Real.cos (k * p.a + p.delta) + p.beta : ℝ) : ℂ)) * ε := by
    calc
      ((p.t0 * ω : ℝ) : ℂ) * ε
        = (Complex.I * (p.t0 : ℂ)) * ((-Complex.I * (ω : ℂ)) * ε) := hre_div.symm
      _ = _ := h.trans hrhs_c
  have hreal : p.t0 * ω = 2 - 2 * p.B - 2 * p.W * Real.cos (k * p.a + p.delta) + p.beta := by
    exact_mod_cast mul_right_cancel₀ hε h'
  have hOm : p.effectiveFreq ω = p.t0 * ω - p.beta := by
    rw [ChiralHelimagnetParams.t0_def, ChiralHelimagnetParams.beta_def,
      ChiralHelimagnetParams.effectiveFreq_def]
    ring
  have h1 : p.effectiveFreq ω = p.swDispersionShifted k := by
    rw [hOm, hreal, ChiralHelimagnetParams.swDispersionShifted_def]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ChiralHelimagnetParams.swDispersionShifted_def, ChiralHelimagnetParams.swDispersion_def,
    add_mul, div_mul_cancel₀ _ p.a_pos.ne']

/-! ### Topological Charge and Linear Momentum Density -/

/-- Topological charge `Q = k L₀^(d) / (2 π)` of a discrete breather lattice with wave number `k`
(in inverse length units, e.g. `k = -δ / a`) and dimensional period `L₀^(d) = a L_d` (reducing to
`k L_d / (2 π)` in lattice units `a = 1`). -/
noncomputable def topologicalCharge (k Ld : ℝ) : ℝ := k * Ld / (2 * Real.pi)

theorem topologicalCharge_def (k Ld : ℝ) :
    topologicalCharge k Ld = k * Ld / (2 * Real.pi) := by rfl

/-- Linear momentum density `Pₙ = ℏ k S (1 - √(1 - sₙ²))` at lattice site `n`. -/
noncomputable def linearMomentumDensity (p : ChiralHelimagnetParams) (k s : ℝ) : ℝ :=
  p.hbar * k * p.S * (1 - √(1 - s ^ 2))

theorem linearMomentumDensity_def (p : ChiralHelimagnetParams) (k s : ℝ) :
    linearMomentumDensity p k s = p.hbar * k * p.S * (1 - √(1 - s ^ 2)) := by rfl

/-- For `k ≠ 0` and `|s| ≤ 1`, the linear momentum density vanishes if and only if `s = 0`. -/
theorem linearMomentumDensity_eq_zero_iff (p : ChiralHelimagnetParams) {k s : ℝ}
    (hk : k ≠ 0) (hs : |s| ≤ 1) :
    linearMomentumDensity p k s = 0 ↔ s = 0 := by
  rw [linearMomentumDensity_def, mul_eq_zero]
  have hp : p.hbar * k * p.S ≠ 0 := mul_ne_zero (mul_ne_zero p.hbar_pos.ne' hk) p.S_pos.ne'
  constructor
  · rintro (h | h)
    · exact absurd h hp
    · rw [sub_eq_zero] at h
      have hsq : 1 - s ^ 2 = 1 := by
        have h0 := congrArg (fun x : ℝ ↦ x ^ 2) h
        have h1 : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr (sq_le_one_of_abs_le_one hs)
        rwa [one_pow, Real.sq_sqrt h1, eq_comm] at h0
      nlinarith [sq_nonneg s]
  · rintro rfl
    simp

/-- Non-vacuity witness for the physical CrNb3S6 parameter regime (`B = 0.15`, `q₀ = 0.16`,
`β = 1.5`, `Ω = -0.28`): the forced-ferromagnetic field condition `β > β_cr` holds, `Ω` lies
strictly between the bottom spin-wave band edge `Ω(0)` and `1 - B - √(1 + q₀²)`, and `B > 0`
(easy-plane anisotropy). -/
noncomputable def crNb3S6Params : ChiralHelimagnetParams where
  J := 1
  A := 3 / 10
  D := 8 / 25
  H := 9 / 2
  S := 3 / 2
  hbar := 1
  a := 1
  J_pos := one_pos
  S_pos := by norm_num
  hbar_pos := one_pos
  a_pos := one_pos

theorem crNb3S6Witness :
    crNb3S6Params.B = 3 / 20 ∧
      crNb3S6Params.q0 = 4 / 25 ∧
      crNb3S6Params.beta = 3 / 2 ∧
      crNb3S6Params.betaCrit < crNb3S6Params.beta ∧
      crNb3S6Params.omegaBot < (-7 / 25 : ℝ) ∧
      (-7 / 25 : ℝ) < 1 - crNb3S6Params.B - crNb3S6Params.W := by
  have hB : crNb3S6Params.B = 3 / 20 := by
    rw [ChiralHelimagnetParams.B_def]; dsimp [crNb3S6Params]; norm_num
  have hq : crNb3S6Params.q0 = 4 / 25 := by
    rw [ChiralHelimagnetParams.q0_def]; dsimp [crNb3S6Params]; norm_num
  have hbeta : crNb3S6Params.beta = 3 / 2 := by
    rw [ChiralHelimagnetParams.beta_def]; dsimp [crNb3S6Params]; norm_num
  have hW_lo : (1 : ℝ) < crNb3S6Params.W := by
    rw [ChiralHelimagnetParams.W_def, hq]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  have hW_hi : crNb3S6Params.W < 102 / 100 := by
    rw [ChiralHelimagnetParams.W_def, hq]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨hB, hq, hbeta, ?_, ?_, ?_⟩
  · rw [ChiralHelimagnetParams.betaCrit_def, hB, hbeta]
    linarith
  · rw [ChiralHelimagnetParams.omegaBot_def, hB]
    linarith
  · linarith

end Papers.arxiv_2112_04341
