module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyanka Pandey, Shibabrat Naik, Srihari
   Keshavamurthy, "Influence of low frequency modes on dynamical concertedness in double proton
   transfer dynamics", arXiv:2108.02398 (v1), https://arxiv.org/abs/2108.02398, DOI:
   https://doi.org/10.1016/j.cnsns.2022.106326. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Double Proton Transfer Model Hamiltonians and Coordinate Transformations

This module formalizes the potential energy surfaces, dimensional rescalings, normal-mode
transformations, mass-weighted coordinates, and symmetry-adapted transverse-mode couplings for
the two- and three-degree-of-freedom double proton transfer (DPT) Hamiltonians.

## Main declarations

- `DptParameters`: physical and coupling parameters `(m1, m2, G, D, ωY, lam, lam')` together with
  admissibility (`DptParameters.IsAdmissible`) and symmetric-mass (`DptParameters.IsSymmetricMass`)
  predicates and the benchmark parameter choice `benchmarkParameters`.
- `PhasePoint`: six-dimensional classical phase space `(Xs, Xa, Y, Ps, Pa, Py)` with coordinate
  equivalence `phasePointEquiv` to `Fin 6 → ℝ`.
- `quarticDoubleWell1D`, `scaledHam1D`: one-dimensional quartic double-well potential, its
  critical-point classification, barrier height, and dimensionless rescaling.
- `localPotential2D`, `localHam2D`, `potential2D`, `ham2D`: two-degree-of-freedom coupled DPT
  potential and Hamiltonian in local, normal-mode, and mass-weighted coordinates, together with
  exact algebraic equivalence theorems and an asymmetric-mass erratum witness.
- `symmetryCouplingPot`, `potential3D`, `ham3D`, `ham3DGeneralMass`: three-degree-of-freedom
  Hamiltonian with an `a_g`-symmetry transverse mode, reflection symmetries, and reduction theorems.

## Source correspondence

- `manuscript.tex`, Section 2 (`sec:modham`, Eqs.
  `massscaledham2D`–`massscaledham3D`, `eq:pot3Dcoup`) and Appendix A (`1DHamiltonian`, Eqs.
  `eq:1DscaledHam`–`app:massscaledpot2D`).

## Formalization Notes

- In Appendix A (`manuscript.tex`, Eqs. `eqn:unscaled_ham2dof` and `app:massscaledham2D`), the
  kinetic energy in normal-mode coordinates `(x_s, x_a)` for unequal masses `m_1 ≠ m_2` is
  written as `(p_s^2 + p_a^2) / (2 M) + (δm / M^2) p_s p_a`; under the canonical momentum
  transformation `p_s = p_1 + p_2`, `p_a = p_1 - p_2`, the exact kinetic energy is
  `M (p_s^2 + p_a^2) / (8 m_1 m_2) - δm p_s p_a / (4 m_1 m_2)`, which agrees with the paper's
  formula when `m_1 = m_2` (`δm = 0`) and differs for `m_1 ≠ m_2` (for `m_1 = 1, m_2 = 2`,
  `3 / 16 ≠ 1 / 6`). See `kinetic2D_local_eq` and `kinetic2D_erratum_witness`.
-/

namespace Papers.arxiv_2108_02398

noncomputable section

public section

/-- Parameters of the three-degree-of-freedom double proton transfer Hamiltonian:
proton masses `m1, m2`, bilinear and biquadratic proton-proton couplings `G, D`,
transverse mode frequency `ωY`, and `a_g`-symmetry coupling strengths `lam, lam'`. -/
@[ext]
structure DptParameters where
  /-- Mass of the first transferring proton. -/
  m1 : ℝ
  /-- Mass of the second transferring proton. -/
  m2 : ℝ
  /-- Bilinear coupling parameter between the two proton coordinates. -/
  G : ℝ
  /-- Biquadratic coupling parameter between the two proton coordinates. -/
  D : ℝ
  /-- Harmonic frequency of the transverse `a_g`-symmetry mode. -/
  ωY : ℝ
  /-- Coupling strength between the symmetric proton mode and the transverse mode. -/
  lam : ℝ
  /-- Coupling strength between the antisymmetric proton mode and the transverse mode. -/
  lam' : ℝ

namespace DptParameters

/-- Total proton mass `M = m1 + m2`. -/
def totalMass (p : DptParameters) : ℝ := p.m1 + p.m2

theorem totalMass_def (p : DptParameters) : p.totalMass = p.m1 + p.m2 := by
  cases p; unfold totalMass; rfl

@[simp]
theorem totalMass_eq (p : DptParameters) : p.totalMass = p.m1 + p.m2 := by
  cases p; unfold totalMass; rfl

/-- Mass difference `δm = m1 - m2`. -/
def massDiff (p : DptParameters) : ℝ := p.m1 - p.m2

theorem massDiff_def (p : DptParameters) : p.massDiff = p.m1 - p.m2 := by
  cases p; unfold massDiff; rfl

@[simp]
theorem massDiff_eq (p : DptParameters) : p.massDiff = p.m1 - p.m2 := by
  cases p; unfold massDiff; rfl

/-- Mass-scaled quartic coefficient `ᾱ_s = (1 - D) / M^2`. -/
def alphaBarS (p : DptParameters) : ℝ := (1 - p.D) / p.totalMass ^ 2

theorem alphaBarS_def (p : DptParameters) : p.alphaBarS = (1 - p.D) / p.totalMass ^ 2 := by
  cases p; unfold alphaBarS; rfl

@[simp]
theorem alphaBarS_eq (p : DptParameters) : p.alphaBarS = (1 - p.D) / p.totalMass ^ 2 := by
  cases p; unfold alphaBarS; rfl

/-- Mass-scaled quartic coefficient `ᾱ_a = (1 - D) / M^2`. -/
def alphaBarA (p : DptParameters) : ℝ := (1 - p.D) / p.totalMass ^ 2

theorem alphaBarA_def (p : DptParameters) : p.alphaBarA = (1 - p.D) / p.totalMass ^ 2 := by
  cases p; unfold alphaBarA; rfl

@[simp]
theorem alphaBarA_eq (p : DptParameters) : p.alphaBarA = (1 - p.D) / p.totalMass ^ 2 := by
  cases p; unfold alphaBarA; rfl

/-- Mass-scaled cross-coupling coefficient `R̄ = (3 + D) / M^2`. -/
def rBar (p : DptParameters) : ℝ := (3 + p.D) / p.totalMass ^ 2

theorem rBar_def (p : DptParameters) : p.rBar = (3 + p.D) / p.totalMass ^ 2 := by
  cases p; unfold rBar; rfl

@[simp]
theorem rBar_eq (p : DptParameters) : p.rBar = (3 + p.D) / p.totalMass ^ 2 := by
  cases p; unfold rBar; rfl

/-- Symmetric well displacement `ΔX_s = √(M (1 + G) / (1 - D))`. -/
def deltaXs (p : DptParameters) : ℝ :=
  Real.sqrt (p.totalMass * (1 + p.G) / (1 - p.D))

theorem deltaXs_def (p : DptParameters) :
    p.deltaXs = Real.sqrt (p.totalMass * (1 + p.G) / (1 - p.D)) := by
  cases p; unfold deltaXs; rfl

@[simp]
theorem deltaXs_eq (p : DptParameters) :
    p.deltaXs = Real.sqrt (p.totalMass * (1 + p.G) / (1 - p.D)) := by
  cases p; unfold deltaXs; rfl

/-- Antisymmetric well displacement `ΔX_a = √(M (1 - G) / (1 - D))`. -/
def deltaXa (p : DptParameters) : ℝ :=
  Real.sqrt (p.totalMass * (1 - p.G) / (1 - p.D))

theorem deltaXa_def (p : DptParameters) :
    p.deltaXa = Real.sqrt (p.totalMass * (1 - p.G) / (1 - p.D)) := by
  cases p; unfold deltaXa; rfl

@[simp]
theorem deltaXa_eq (p : DptParameters) :
    p.deltaXa = Real.sqrt (p.totalMass * (1 - p.G) / (1 - p.D)) := by
  cases p; unfold deltaXa; rfl

/-- Constant potential shift `𝒰(G, D) = 1 - ᾱ_s (ΔX_s)^4 - ᾱ_a (ΔX_a)^4`. -/
def energyShift (p : DptParameters) : ℝ :=
  1 - p.alphaBarS * p.deltaXs ^ 4 - p.alphaBarA * p.deltaXa ^ 4

theorem energyShift_def (p : DptParameters) :
    p.energyShift = 1 - p.alphaBarS * p.deltaXs ^ 4 - p.alphaBarA * p.deltaXa ^ 4 := by
  cases p; unfold energyShift; rfl

@[simp]
theorem energyShift_eq (p : DptParameters) :
    p.energyShift = 1 - p.alphaBarS * p.deltaXs ^ 4 - p.alphaBarA * p.deltaXa ^ 4 := by
  cases p; unfold energyShift; rfl

/-- Standing admissibility conditions on parameters: positive masses, `0 < G < 1/2`,
`|D| < 2 G`, and `0 < ωY`. -/
def IsAdmissible (p : DptParameters) : Prop :=
  0 < p.m1 ∧ 0 < p.m2 ∧ 0 < p.G ∧ p.G < 1 / 2 ∧ |p.D| < 2 * p.G ∧ 0 < p.ωY

@[simp]
theorem isAdmissible_iff (p : DptParameters) :
    p.IsAdmissible ↔
      0 < p.m1 ∧ 0 < p.m2 ∧ 0 < p.G ∧ p.G < 1 / 2 ∧ |p.D| < 2 * p.G ∧ 0 < p.ωY := by
  cases p; unfold IsAdmissible; exact Iff.rfl

/-- Symmetric-mass condition `m1 = m2` (no isotope substitution, `δm = 0`). -/
def IsSymmetricMass (p : DptParameters) : Prop := p.m1 = p.m2

@[simp]
theorem isSymmetricMass_iff (p : DptParameters) : p.IsSymmetricMass ↔ p.m1 = p.m2 := by
  cases p; unfold IsSymmetricMass; exact Iff.rfl

theorem IsSymmetricMass.massDiff_eq_zero {p : DptParameters} (hs : p.IsSymmetricMass) :
    p.massDiff = 0 := by
  rw [isSymmetricMass_iff] at hs
  simp [hs]

theorem IsAdmissible.m1_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.m1 := by
  rw [isAdmissible_iff] at ha; exact ha.1

theorem IsAdmissible.m2_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.m2 := by
  rw [isAdmissible_iff] at ha; exact ha.2.1

theorem IsAdmissible.G_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.G := by
  rw [isAdmissible_iff] at ha; exact ha.2.2.1

theorem IsAdmissible.G_lt_half {p : DptParameters} (ha : p.IsAdmissible) : p.G < 1 / 2 := by
  rw [isAdmissible_iff] at ha; exact ha.2.2.2.1

theorem IsAdmissible.abs_D_lt {p : DptParameters} (ha : p.IsAdmissible) : |p.D| < 2 * p.G := by
  rw [isAdmissible_iff] at ha; exact ha.2.2.2.2.1

theorem IsAdmissible.ωY_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.ωY := by
  rw [isAdmissible_iff] at ha; exact ha.2.2.2.2.2

theorem IsAdmissible.ωY_ne_zero {p : DptParameters} (ha : p.IsAdmissible) : p.ωY ≠ 0 :=
  ne_of_gt ha.ωY_pos

theorem IsAdmissible.totalMass_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.totalMass := by
  have hm1 := ha.m1_pos
  have hm2 := ha.m2_pos
  simp only [totalMass_eq]
  linarith

theorem IsAdmissible.totalMass_ne_zero {p : DptParameters} (ha : p.IsAdmissible) :
    p.totalMass ≠ 0 :=
  ne_of_gt ha.totalMass_pos

theorem IsAdmissible.one_sub_D_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < 1 - p.D := by
  have hG2 := ha.G_lt_half
  have hD' := abs_lt.mp ha.abs_D_lt
  linarith

theorem IsAdmissible.one_add_D_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < 1 + p.D := by
  have hG2 := ha.G_lt_half
  have hD' := abs_lt.mp ha.abs_D_lt
  linarith

theorem IsAdmissible.one_add_G_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < 1 + p.G := by
  have hG1 := ha.G_pos
  linarith

theorem IsAdmissible.one_sub_G_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < 1 - p.G := by
  have hG2 := ha.G_lt_half
  linarith

theorem IsAdmissible.alphaBarS_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.alphaBarS := by
  simp only [alphaBarS_eq]
  exact div_pos ha.one_sub_D_pos (sq_pos_of_pos ha.totalMass_pos)

theorem IsAdmissible.alphaBarA_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.alphaBarA :=
  ha.alphaBarS_pos

theorem IsAdmissible.rBar_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.rBar := by
  simp only [rBar_eq]
  have hD := ha.one_add_D_pos
  exact div_pos (by linarith) (sq_pos_of_pos ha.totalMass_pos)

theorem IsAdmissible.deltaXs_sq {p : DptParameters} (ha : p.IsAdmissible) :
    p.deltaXs ^ 2 = p.totalMass * (1 + p.G) / (1 - p.D) := by
  simp only [deltaXs_eq]
  refine Real.sq_sqrt (div_nonneg ?_ (le_of_lt ha.one_sub_D_pos))
  exact mul_nonneg (le_of_lt ha.totalMass_pos) (le_of_lt ha.one_add_G_pos)

theorem IsAdmissible.deltaXa_sq {p : DptParameters} (ha : p.IsAdmissible) :
    p.deltaXa ^ 2 = p.totalMass * (1 - p.G) / (1 - p.D) := by
  simp only [deltaXa_eq]
  refine Real.sq_sqrt (div_nonneg ?_ (le_of_lt ha.one_sub_D_pos))
  exact mul_nonneg (le_of_lt ha.totalMass_pos) (le_of_lt ha.one_sub_G_pos)

theorem IsAdmissible.deltaXs_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.deltaXs := by
  simp only [deltaXs_eq]
  refine Real.sqrt_pos.mpr (div_pos ?_ ha.one_sub_D_pos)
  exact mul_pos ha.totalMass_pos ha.one_add_G_pos

theorem IsAdmissible.deltaXa_pos {p : DptParameters} (ha : p.IsAdmissible) : 0 < p.deltaXa := by
  simp only [deltaXa_eq]
  refine Real.sqrt_pos.mpr (div_pos ?_ ha.one_sub_D_pos)
  exact mul_pos ha.totalMass_pos ha.one_sub_G_pos

theorem IsAdmissible.energyShift_formula {p : DptParameters} (ha : p.IsAdmissible) :
    p.energyShift = 1 - ((1 + p.G) ^ 2 + (1 - p.G) ^ 2) / (1 - p.D) := by
  have hM : p.totalMass ≠ 0 := ha.totalMass_ne_zero
  have hD : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have hs4 : p.deltaXs ^ 4 = (p.deltaXs ^ 2) ^ 2 := by ring
  have ha4 : p.deltaXa ^ 4 = (p.deltaXa ^ 2) ^ 2 := by ring
  simp only [energyShift_eq, alphaBarS_eq, alphaBarA_eq, hs4, ha4, ha.deltaXs_sq, ha.deltaXa_sq]
  field_simp [hM, hD]
  ring

end DptParameters

/-- Benchmark parameter set from the paper (`M = 2`, `G = 0.2`, `D = 0.15`, `ωY = 0.3`,
`lam = 0.3`, `lam' = 0.1`). -/
def benchmarkParameters : DptParameters where
  m1 := 1
  m2 := 1
  G := 1 / 5
  D := 3 / 20
  ωY := 3 / 10
  lam := 3 / 10
  lam' := 1 / 10

@[simp]
theorem benchmarkParameters_m1 : benchmarkParameters.m1 = 1 := by
  unfold benchmarkParameters; rfl

@[simp]
theorem benchmarkParameters_m2 : benchmarkParameters.m2 = 1 := by
  unfold benchmarkParameters; rfl

@[simp]
theorem benchmarkParameters_G : benchmarkParameters.G = 1 / 5 := by
  unfold benchmarkParameters; rfl

@[simp]
theorem benchmarkParameters_D : benchmarkParameters.D = 3 / 20 := by
  unfold benchmarkParameters; rfl

@[simp]
theorem benchmarkParameters_ωY : benchmarkParameters.ωY = 3 / 10 := by
  unfold benchmarkParameters; rfl

@[simp]
theorem benchmarkParameters_lam : benchmarkParameters.lam = 3 / 10 := by
  unfold benchmarkParameters; rfl

@[simp]
theorem benchmarkParameters_lam' : benchmarkParameters.lam' = 1 / 10 := by
  unfold benchmarkParameters; rfl

theorem benchmarkParameters_isAdmissible : benchmarkParameters.IsAdmissible := by
  simp only [DptParameters.isAdmissible_iff, benchmarkParameters_m1, benchmarkParameters_m2,
    benchmarkParameters_G, benchmarkParameters_D, benchmarkParameters_ωY]
  norm_num

theorem benchmarkParameters_isSymmetricMass : benchmarkParameters.IsSymmetricMass := by
  simp [DptParameters.isSymmetricMass_iff]

/-- Six-dimensional classical phase space `(X_s, X_a, Y, P_s, P_a, P_y)` for the
three-degree-of-freedom double proton transfer system. -/
@[ext]
structure PhasePoint where
  /-- Mass-weighted symmetric proton coordinate `X_s`. -/
  Xs : ℝ
  /-- Mass-weighted antisymmetric proton coordinate `X_a`. -/
  Xa : ℝ
  /-- Transverse `a_g`-mode coordinate `Y`. -/
  Y : ℝ
  /-- Conjugate momentum `P_s` to `X_s`. -/
  Ps : ℝ
  /-- Conjugate momentum `P_a` to `X_a`. -/
  Pa : ℝ
  /-- Conjugate momentum `P_y` to `Y`. -/
  Py : ℝ

/-- Coordinate equivalence between `PhasePoint` and `Fin 6 → ℝ` ordered as
`(X_s, X_a, Y, P_s, P_a, P_y)`. -/
def phasePointEquiv : PhasePoint ≃ (Fin 6 → ℝ) where
  toFun z := ![z.Xs, z.Xa, z.Y, z.Ps, z.Pa, z.Py]
  invFun v := ⟨v 0, v 1, v 2, v 3, v 4, v 5⟩
  left_inv z := by ext <;> rfl
  right_inv v := by
    ext i
    fin_cases i <;> rfl

@[simp]
theorem phasePointEquiv_apply_zero (z : PhasePoint) : phasePointEquiv z 0 = z.Xs := by
  cases z; unfold phasePointEquiv; rfl

@[simp]
theorem phasePointEquiv_apply_one (z : PhasePoint) : phasePointEquiv z 1 = z.Xa := by
  cases z; unfold phasePointEquiv; rfl

@[simp]
theorem phasePointEquiv_apply_two (z : PhasePoint) : phasePointEquiv z 2 = z.Y := by
  cases z; unfold phasePointEquiv; rfl

@[simp]
theorem phasePointEquiv_apply_three (z : PhasePoint) : phasePointEquiv z 3 = z.Ps := by
  cases z; unfold phasePointEquiv; rfl

@[simp]
theorem phasePointEquiv_apply_four (z : PhasePoint) : phasePointEquiv z 4 = z.Pa := by
  cases z; unfold phasePointEquiv; rfl

@[simp]
theorem phasePointEquiv_apply_five (z : PhasePoint) : phasePointEquiv z 5 = z.Py := by
  cases z; unfold phasePointEquiv; rfl

/-! ### 1D Quartic Double-Well Oscillator and Dimensional Scaling -/

/-- One-dimensional quartic double-well potential `U(x̄) = -a x̄^2 + b x̄^4 + U_0`. -/
def quarticDoubleWell1D (a b U0 x : ℝ) : ℝ := -a * x ^ 2 + b * x ^ 4 + U0

theorem quarticDoubleWell1D_def (a b U0 x : ℝ) :
    quarticDoubleWell1D a b U0 x = -a * x ^ 2 + b * x ^ 4 + U0 := by
  unfold quarticDoubleWell1D; rfl

/-- Derivative of `quarticDoubleWell1D a b U0` at `x`. -/
theorem hasDerivAt_quarticDoubleWell1D (a b U0 x : ℝ) :
    HasDerivAt (quarticDoubleWell1D a b U0) (-2 * a * x + 4 * b * x ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-a * (2 * x ^ (2 - 1))) x :=
    (hasDerivAt_pow 2 x).const_mul (-a)
  have h2 : HasDerivAt (fun t : ℝ ↦ b * t ^ 4) (b * (4 * x ^ (4 - 1))) x :=
    (hasDerivAt_pow 4 x).const_mul b
  have h3 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2 + b * t ^ 4 + U0)
      (-a * (2 * x ^ (2 - 1)) + b * (4 * x ^ (4 - 1))) x :=
    (h1.add h2).add_const U0
  have heq : (fun t : ℝ ↦ -a * t ^ 2 + b * t ^ 4 + U0) = quarticDoubleWell1D a b U0 := by
    ext t
    rw [quarticDoubleWell1D_def]
  rw [heq] at h3
  convert h3 using 1
  ring

/-- Critical points of `U(x̄) = -a x̄^2 + b x̄^4 + U_0` for `a > 0, b > 0` are precisely
`x̄ = 0` and `x̄ = ± √(a / (2 b))`. -/
theorem quarticDoubleWell1D_deriv_eq_zero_iff {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) :
    -2 * a * x + 4 * b * x ^ 3 = 0 ↔
      x = 0 ∨ x = Real.sqrt (a / (2 * b)) ∨ x = -Real.sqrt (a / (2 * b)) := by
  have hfac : -2 * a * x + 4 * b * x ^ 3 = 2 * x * (2 * b * x ^ 2 - a) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hb2 : 2 * b ≠ 0 := by linarith
  have hab : 0 ≤ a / (2 * b) := div_nonneg (le_of_lt ha) (by linarith)
  simp only [h2, false_or]
  refine or_congr_right ?_
  have hsq : 2 * b * x ^ 2 - a = 0 ↔ x ^ 2 = Real.sqrt (a / (2 * b)) ^ 2 := by
    rw [Real.sq_sqrt hab]
    constructor
    · intro h
      have h' : 2 * b * x ^ 2 = a := by linarith
      rw [eq_div_iff hb2]
      linarith
    · intro h
      have h' : x ^ 2 * (2 * b) = a := by rw [h, div_mul_cancel₀ _ hb2]
      linarith
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]

/-- With barrier height `U_0 = a^2 / (4 b)` and well half-spacing `Δx_0 = √(a / (2 b))`,
`U(0) = U_0` and `U(±Δx_0) = 0`. -/
theorem quarticDoubleWell1D_values {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let U0 := a ^ 2 / (4 * b)
    let dx0 := Real.sqrt (a / (2 * b))
    quarticDoubleWell1D a b U0 0 = U0 ∧
      quarticDoubleWell1D a b U0 dx0 = 0 ∧
      quarticDoubleWell1D a b U0 (-dx0) = 0 := by
  intro U0 dx0
  have hb2 : 2 * b ≠ 0 := by linarith
  have hdx : dx0 ^ 2 = a / (2 * b) :=
    Real.sq_sqrt (div_nonneg (le_of_lt ha) (by linarith))
  have hdx4 : dx0 ^ 4 = (dx0 ^ 2) ^ 2 := by ring
  refine ⟨?_, ?_, ?_⟩
  · simp [quarticDoubleWell1D]
  · simp only [quarticDoubleWell1D, U0, hdx4, hdx]
    field_simp [hb2]
    ring
  · simp only [quarticDoubleWell1D, U0, neg_sq, Even.neg_pow (by decide : Even 4), hdx4, hdx]
    field_simp [hb2]
    ring

/-- Dimensionless 1D double-well Hamiltonian `H(x, p) = p^2 / (2 m) + (x^2 - 1)^2 / 2`. -/
def scaledHam1D (m x p : ℝ) : ℝ := p ^ 2 / (2 * m) + (x ^ 2 - 1) ^ 2 / 2

theorem scaledHam1D_def (m x p : ℝ) :
    scaledHam1D m x p = p ^ 2 / (2 * m) + (x ^ 2 - 1) ^ 2 / 2 := by
  unfold scaledHam1D; rfl

/-- Exact dimensional rescaling of the 1D quartic double-well Hamiltonian into `scaledHam1D`
(Appendix A, Eq. `eq:1DscaledHam`). -/
theorem scaledHam1D_eq_rescaled {a b mH m x p : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmH : 0 < mH) (hm : 0 < m) :
    let U0 := a ^ 2 / (4 * b)
    let dx0 := Real.sqrt (a / (2 * b))
    let mbar := mH * m
    let pbar := Real.sqrt (2 * U0 * mH) * p
    (pbar ^ 2 / (2 * mbar) + quarticDoubleWell1D a b U0 (dx0 * x)) / (2 * U0) =
      scaledHam1D m x p := by
  intro U0 dx0 mbar pbar
  have hb0 : b ≠ 0 := ne_of_gt hb
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hmH0 : mH ≠ 0 := ne_of_gt hmH
  have hm0 : m ≠ 0 := ne_of_gt hm
  have hU0_pos : 0 < U0 := div_pos (sq_pos_of_pos ha) (by linarith)
  have hdx_sq : dx0 ^ 2 = a / (2 * b) :=
    Real.sq_sqrt (div_nonneg (le_of_lt ha) (by linarith))
  have hp_sq : pbar ^ 2 = (2 * U0 * mH) * p ^ 2 := by
    simp only [pbar, mul_pow]
    rw [Real.sq_sqrt (by positivity)]
  have hdx4 : (dx0 * x) ^ 4 = (dx0 ^ 2) ^ 2 * x ^ 4 := by ring
  have hdx2 : (dx0 * x) ^ 2 = dx0 ^ 2 * x ^ 2 := by ring
  simp only [quarticDoubleWell1D, scaledHam1D, mbar, hp_sq, hdx4, hdx2, hdx_sq, U0]
  field_simp [ha0, hb0, hmH0, hm0]
  ring

/-! ### 2D Coupled DPT Hamiltonians and Coordinate Transformations -/

/-- Two-degree-of-freedom potential in local proton coordinates `(x_1, x_2)`:
`U_0(x_1) + U_0(x_2) - 2 G x_1 x_2 - D x_1^2 x_2^2`. -/
def localPotential2D (G D x1 x2 : ℝ) : ℝ :=
  (x1 ^ 2 - 1) ^ 2 / 2 + (x2 ^ 2 - 1) ^ 2 / 2 - 2 * G * x1 * x2 - D * x1 ^ 2 * x2 ^ 2

theorem localPotential2D_def (G D x1 x2 : ℝ) :
    localPotential2D G D x1 x2 =
      (x1 ^ 2 - 1) ^ 2 / 2 + (x2 ^ 2 - 1) ^ 2 / 2 - 2 * G * x1 * x2 - D * x1 ^ 2 * x2 ^ 2 := by
  unfold localPotential2D; rfl

/-- Two-degree-of-freedom Hamiltonian in local coordinates `(x_1, x_2, p_1, p_2)`. -/
def localHam2D (p : DptParameters) (x1 x2 p1 p2 : ℝ) : ℝ :=
  p1 ^ 2 / (2 * p.m1) + p2 ^ 2 / (2 * p.m2) + localPotential2D p.G p.D x1 x2

theorem localHam2D_def (p : DptParameters) (x1 x2 p1 p2 : ℝ) :
    localHam2D p x1 x2 p1 p2 =
      p1 ^ 2 / (2 * p.m1) + p2 ^ 2 / (2 * p.m2) + localPotential2D p.G p.D x1 x2 := by
  unfold localHam2D; rfl

/-- Mass-weighted 2D potential `U(X_s, X_a)` (Eq. `massscaledpot2D`). -/
def potential2D (p : DptParameters) (Xs Xa : ℝ) : ℝ :=
  p.alphaBarS * (Xs ^ 2 - p.deltaXs ^ 2) ^ 2 +
    p.alphaBarA * (Xa ^ 2 - p.deltaXa ^ 2) ^ 2 +
    2 * p.rBar * Xs ^ 2 * Xa ^ 2 + p.energyShift

theorem potential2D_def (p : DptParameters) (Xs Xa : ℝ) :
    potential2D p Xs Xa =
      p.alphaBarS * (Xs ^ 2 - p.deltaXs ^ 2) ^ 2 +
        p.alphaBarA * (Xa ^ 2 - p.deltaXa ^ 2) ^ 2 +
        2 * p.rBar * Xs ^ 2 * Xa ^ 2 + p.energyShift := by
  unfold potential2D; rfl

/-- Reflection symmetry of `potential2D` in `X_s`. -/
theorem potential2D_neg_Xs (p : DptParameters) (Xs Xa : ℝ) :
    potential2D p (-Xs) Xa = potential2D p Xs Xa := by
  simp only [potential2D_def, neg_sq]

/-- Reflection symmetry of `potential2D` in `X_a`. -/
theorem potential2D_neg_Xa (p : DptParameters) (Xs Xa : ℝ) :
    potential2D p Xs (-Xa) = potential2D p Xs Xa := by
  simp only [potential2D_def, neg_sq]

/-- Mass-weighted 2D Hamiltonian for symmetric proton masses (`δm = 0`, Eq. `massscaledham2D`). -/
def ham2D (p : DptParameters) (Xs Xa Ps Pa : ℝ) : ℝ :=
  (Ps ^ 2 + Pa ^ 2) / 2 + potential2D p Xs Xa

theorem ham2D_def (p : DptParameters) (Xs Xa Ps Pa : ℝ) :
    ham2D p Xs Xa Ps Pa = (Ps ^ 2 + Pa ^ 2) / 2 + potential2D p Xs Xa := by
  unfold ham2D; rfl

/-- Mass-weighted 2D Hamiltonian with mass-asymmetry coupling `(δm / M) P_s P_a`
(Appendix A, Eq. `app:massscaledham2D`). -/
def ham2DGeneralMass (p : DptParameters) (Xs Xa Ps Pa : ℝ) : ℝ :=
  (Ps ^ 2 + Pa ^ 2) / 2 + (p.massDiff / p.totalMass) * Ps * Pa + potential2D p Xs Xa

theorem ham2DGeneralMass_def (p : DptParameters) (Xs Xa Ps Pa : ℝ) :
    ham2DGeneralMass p Xs Xa Ps Pa =
      (Ps ^ 2 + Pa ^ 2) / 2 + (p.massDiff / p.totalMass) * Ps * Pa + potential2D p Xs Xa := by
  unfold ham2DGeneralMass; rfl

/-- For symmetric proton masses `m_1 = m_2`, `ham2DGeneralMass` reduces to `ham2D`. -/
theorem ham2DGeneralMass_eq_ham2D_of_isSymmetricMass {p : DptParameters} (hs : p.IsSymmetricMass)
    (Xs Xa Ps Pa : ℝ) :
    ham2DGeneralMass p Xs Xa Ps Pa = ham2D p Xs Xa Ps Pa := by
  rw [ham2DGeneralMass_def, ham2D_def, hs.massDiff_eq_zero]
  simp

/-- Exact algebraic equivalence between the mass-weighted normal-mode potential `U(X_s, X_a)`
and the local-coordinate potential `U(x_1, x_2)` under `X_{s,a} = √M x_{s,a}` and
`(x_1, x_2) = (x_s + x_a, x_s - x_a)`. -/
theorem potential2D_eq_localPotential2D {p : DptParameters} (ha : p.IsAdmissible) (xs xa : ℝ) :
    potential2D p (Real.sqrt p.totalMass * xs) (Real.sqrt p.totalMass * xa) =
      localPotential2D p.G p.D (xs + xa) (xs - xa) := by
  have hM_pos : 0 < p.totalMass := ha.totalMass_pos
  have hM : p.totalMass ≠ 0 := ne_of_gt hM_pos
  have hD : 1 - p.D ≠ 0 := ne_of_gt ha.one_sub_D_pos
  have hsqM : Real.sqrt p.totalMass ^ 2 = p.totalMass := Real.sq_sqrt (le_of_lt hM_pos)
  have hXs2 : (Real.sqrt p.totalMass * xs) ^ 2 = p.totalMass * xs ^ 2 := by
    calc
      (Real.sqrt p.totalMass * xs) ^ 2 = Real.sqrt p.totalMass ^ 2 * xs ^ 2 := by ring
      _ = p.totalMass * xs ^ 2 := by rw [hsqM]
  have hXa2 : (Real.sqrt p.totalMass * xa) ^ 2 = p.totalMass * xa ^ 2 := by
    calc
      (Real.sqrt p.totalMass * xa) ^ 2 = Real.sqrt p.totalMass ^ 2 * xa ^ 2 := by ring
      _ = p.totalMass * xa ^ 2 := by rw [hsqM]
  have hs4 : p.deltaXs ^ 4 = (p.deltaXs ^ 2) ^ 2 := by ring
  have ha4 : p.deltaXa ^ 4 = (p.deltaXa ^ 2) ^ 2 := by ring
  simp only [potential2D_def, localPotential2D_def, DptParameters.alphaBarS_eq,
    DptParameters.alphaBarA_eq, DptParameters.rBar_eq, DptParameters.energyShift_eq,
    hXs2, hXa2, hs4, ha4, ha.deltaXs_sq, ha.deltaXa_sq]
  field_simp [hM, hD]
  ring

/-- Exact canonical kinetic-energy identity under `(x_1, x_2) = (x_s + x_a, x_s - x_a)`,
`p_s = p_1 + p_2`, `p_a = p_1 - p_2`, `M = m_1 + m_2`, `δm = m_1 - m_2`. -/
theorem kinetic2D_local_eq {m1 m2 ps pa : ℝ} (hm1 : m1 ≠ 0) (hm2 : m2 ≠ 0) :
    let p1 := (ps + pa) / 2
    let p2 := (ps - pa) / 2
    let M := m1 + m2
    let dm := m1 - m2
    p1 ^ 2 / (2 * m1) + p2 ^ 2 / (2 * m2) =
      M * (ps ^ 2 + pa ^ 2) / (8 * m1 * m2) - dm * ps * pa / (4 * m1 * m2) := by
  intro p1 p2 M dm
  simp only [p1, p2, M, dm]
  field_simp [hm1, hm2]
  ring

/-- Disproof witness for the Appendix A asymmetric-mass kinetic-energy erratum: for `m_1 = 1`,
`m_2 = 2` (proton/deuteron), `p_s = 1`, `p_a = 0`, the exact kinetic energy equals `3 / 16` whereas
Eq. `eqn:unscaled_ham2dof` evaluates to `1 / 6`. -/
theorem kinetic2D_erratum_witness :
    let m1 : ℝ := 1
    let m2 : ℝ := 2
    let ps : ℝ := 1
    let pa : ℝ := 0
    let M := m1 + m2
    let dm := m1 - m2
    ((ps + pa) / 2) ^ 2 / (2 * m1) + ((ps - pa) / 2) ^ 2 / (2 * m2) ≠
      (ps ^ 2 + pa ^ 2) / (2 * M) + (dm / M ^ 2) * ps * pa := by
  norm_num

/-- For symmetric proton masses `m_1 = m_2`, the mass-weighted 2D Hamiltonian `ham2D` equals
`localHam2D` under `(x_1, x_2) = (x_s + x_a, x_s - x_a)`, `X_{s,a} = √M x_{s,a}`,
`P_{s,a} = p_{s,a} / √M`, and `p_s = p_1 + p_2, p_a = p_1 - p_2` (Eq. `massscaledham2D`). -/
theorem ham2D_eq_localHam2D {p : DptParameters} (ha : p.IsAdmissible) (hs : p.IsSymmetricMass)
    (xs xa ps pa : ℝ) :
    let M := p.totalMass
    let Xs := Real.sqrt M * xs
    let Xa := Real.sqrt M * xa
    let Ps := ps / Real.sqrt M
    let Pa := pa / Real.sqrt M
    ham2D p Xs Xa Ps Pa = localHam2D p (xs + xa) (xs - xa) ((ps + pa) / 2) ((ps - pa) / 2) := by
  intro M Xs Xa Ps Pa
  have hM_pos : 0 < M := ha.totalMass_pos
  have hsqM : Real.sqrt M ^ 2 = M := Real.sq_sqrt (le_of_lt hM_pos)
  have hm12 : p.m1 = p.m2 := hs
  have hm2_ne : p.m2 ≠ 0 := ne_of_gt ha.m2_pos
  have hM_eq : M = 2 * p.m2 := by
    simp only [M, DptParameters.totalMass_eq, hm12]
    ring
  simp only [ham2D_def, localHam2D_def, Xs, Xa, Ps, Pa]
  rw [potential2D_eq_localPotential2D ha xs xa]
  have hkin : ((ps / Real.sqrt M) ^ 2 + (pa / Real.sqrt M) ^ 2) / 2 =
      ((ps + pa) / 2) ^ 2 / (2 * p.m1) + ((ps - pa) / 2) ^ 2 / (2 * p.m2) := by
    rw [div_pow, div_pow, hsqM, hm12, hM_eq]
    field_simp [hm2_ne]
    ring
  linarith

/-! ### 3D Coupled DPT Hamiltonian with an `a_g`-Symmetry Transverse Mode -/

/-- General symmetry-class coupling potential
`U_coup(X, Y_k) = (1/2) ω_{kY}^2 (Y_k - (λ / ω_{kY}^2) g(X))^2` (Eq. `eq:pot3Dcoup`). -/
def symmetryCouplingPot (ωkY lam gVal Yk : ℝ) : ℝ :=
  ωkY ^ 2 * (Yk - lam / ωkY ^ 2 * gVal) ^ 2 / 2

theorem symmetryCouplingPot_def (ωkY lam gVal Yk : ℝ) :
    symmetryCouplingPot ωkY lam gVal Yk =
      ωkY ^ 2 * (Yk - lam / ωkY ^ 2 * gVal) ^ 2 / 2 := by
  unfold symmetryCouplingPot; rfl

/-- Three-degree-of-freedom potential energy surface `V(X_s, X_a, Y)` with `a_g`-symmetry
quadratic coupling to `X_s^2` and `X_a^2` (Eq. `massscaledham3D`). -/
def potential3D (p : DptParameters) (Xs Xa Y : ℝ) : ℝ :=
  potential2D p Xs Xa +
    p.ωY ^ 2 * (Y - p.lam / p.ωY ^ 2 * Xs ^ 2 - p.lam' / p.ωY ^ 2 * Xa ^ 2) ^ 2 / 2

theorem potential3D_def (p : DptParameters) (Xs Xa Y : ℝ) :
    potential3D p Xs Xa Y =
      potential2D p Xs Xa +
        p.ωY ^ 2 * (Y - p.lam / p.ωY ^ 2 * Xs ^ 2 - p.lam' / p.ωY ^ 2 * Xa ^ 2) ^ 2 / 2 := by
  unfold potential3D; rfl

/-- Reflection symmetry (`a_g` invariance) of `potential3D` in `X_s`. -/
theorem potential3D_neg_Xs (p : DptParameters) (Xs Xa Y : ℝ) :
    potential3D p (-Xs) Xa Y = potential3D p Xs Xa Y := by
  simp only [potential3D_def, potential2D_neg_Xs, neg_sq]

/-- Reflection symmetry (`a_g` invariance) of `potential3D` in `X_a`. -/
theorem potential3D_neg_Xa (p : DptParameters) (Xs Xa Y : ℝ) :
    potential3D p Xs (-Xa) Y = potential3D p Xs Xa Y := by
  simp only [potential3D_def, potential2D_neg_Xa, neg_sq]

/-- Three-degree-of-freedom DPT Hamiltonian `H(X, P, Y, P_Y)` for symmetric proton masses
(`δm = 0`, Eq. `massscaledham3D`). -/
def ham3D (p : DptParameters) (z : PhasePoint) : ℝ :=
  (z.Ps ^ 2 + z.Pa ^ 2 + z.Py ^ 2) / 2 + potential3D p z.Xs z.Xa z.Y

theorem ham3D_def (p : DptParameters) (z : PhasePoint) :
    ham3D p z = (z.Ps ^ 2 + z.Pa ^ 2 + z.Py ^ 2) / 2 + potential3D p z.Xs z.Xa z.Y := by
  cases p; cases z; unfold ham3D; rfl

/-- Three-degree-of-freedom DPT Hamiltonian for general proton masses including `(δm / M) P_s P_a`
(matching the general vector field in Appendix B, Eq. `eqn:massscaled_vf3dof`). -/
def ham3DGeneralMass (p : DptParameters) (z : PhasePoint) : ℝ :=
  (z.Ps ^ 2 + z.Pa ^ 2 + z.Py ^ 2) / 2 +
    (p.massDiff / p.totalMass) * z.Ps * z.Pa + potential3D p z.Xs z.Xa z.Y

theorem ham3DGeneralMass_def (p : DptParameters) (z : PhasePoint) :
    ham3DGeneralMass p z =
      (z.Ps ^ 2 + z.Pa ^ 2 + z.Py ^ 2) / 2 +
        (p.massDiff / p.totalMass) * z.Ps * z.Pa + potential3D p z.Xs z.Xa z.Y := by
  cases p; cases z; unfold ham3DGeneralMass; rfl

/-- For symmetric proton masses `m_1 = m_2`, `ham3DGeneralMass` reduces to `ham3D`. -/
theorem ham3DGeneralMass_eq_ham3D_of_isSymmetricMass {p : DptParameters} (hs : p.IsSymmetricMass)
    (z : PhasePoint) :
    ham3DGeneralMass p z = ham3D p z := by
  rw [ham3DGeneralMass_def p z, ham3D_def p z, hs.massDiff_eq_zero]
  simp

/-- On the adiabatic transverse sheet `Y = (lam / ωY^2) X_s^2 + (lam' / ωY^2) X_a^2` with `P_y = 0`,
`ham3D` reduces identically to `ham2D`. -/
theorem ham3D_on_adiabaticSheet_eq_ham2D (p : DptParameters) (Xs Xa Ps Pa : ℝ) :
    ham3D p ⟨Xs, Xa, p.lam / p.ωY ^ 2 * Xs ^ 2 + p.lam' / p.ωY ^ 2 * Xa ^ 2, Ps, Pa, 0⟩ =
      ham2D p Xs Xa Ps Pa := by
  simp [ham3D_def, potential3D_def, ham2D_def]

/-- When `lam = 0` and `lam' = 0`, the 3-DOF Hamiltonian decouples into `ham2D` plus the
one-dimensional harmonic oscillator `(P_y^2 + ωY^2 Y^2) / 2`. -/
theorem ham3D_uncoupled {p : DptParameters} (hlam : p.lam = 0) (hlam' : p.lam' = 0)
    (z : PhasePoint) :
    ham3D p z = ham2D p z.Xs z.Xa z.Ps z.Pa + (z.Py ^ 2 + p.ωY ^ 2 * z.Y ^ 2) / 2 := by
  simp only [ham3D_def p z, potential3D_def, ham2D_def, hlam, hlam']
  ring

end

end

end Papers.arxiv_2108_02398
