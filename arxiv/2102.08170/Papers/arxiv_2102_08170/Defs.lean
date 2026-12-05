module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andréasson, "Existence of steady
   states of the massless Einstein-Vlasov system surrounding a Schwarzschild black hole",
   arXiv:2102.08170 (v1), https://arxiv.org/abs/2102.08170, DOI:
   https://doi.org/10.1007/s00023-021-01104-6. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Geometry.PseudoRiemannian.EddingtonFinkelstein
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Static Massless Einstein–Vlasov Spacetime, Matter Quantities, and Ansatz Definitions

Core definitions, Lorentzian geometric carriers, phase-space quantities, Hawking mass,
compactness ratio, and vacuum photon-sphere parameters for static spherically symmetric steady
states of the massless Einstein–Vlasov system surrounding a Schwarzschild black hole.

## Main declarations

- **Schwarzschild-coordinate Lorentzian metric**: `schwarzschildMetric`,
  `schwarzschildInvMetric`, `det_schwarzschildMetric`, `schwarzschildBilin`,
  `schwarzschildBilinForm`, `schwarzschildQuadraticForm`, `schwarzschildLorentzFrame`,
  `schwarzschildBilin_lorentzFrame`, `IsAsymptoticallyFlat`.
- **Massless Vlasov phase space & macroscopic matter**: `particleEnergy`, `conservedEnergy`,
  `energyDensity`, `radialPressure`, `tangentialPressure`, `polytropicAnsatz`.
- **Hawking mass, compactness & shell parameters**: `hawkingMass`, `compactnessRatio`,
  `shellScale`, `gammaExponent`, `vacuumPhotonLHS`, `vacuumPhotonEq`, `photonSphereRadius`,
  `criticalAngularMomentum`, `shellWidthExponent`.

## Source correspondence

`massless-bh-7.tex` (`arXiv:2102.08170v1`, Sections 2–3 & 5):
Schwarzschild-coordinate metric and asymptotic flatness (Section 2), massless dispersion relation
`ε(r, w, L)`, conserved energy `E`, matter integrals (5)–(6) and
tangential pressure, polytropic ansatz (8), compactness ratio `Γ`, Hawking mass,
photon-sphere cubic (10), logarithmic shell variable `γ`, and shell width
scale `δ` in Eq. (20).

## Formalization notes

In Section 2 (line 180 of `massless-bh-7.tex`), the Hawking mass integral omits the `4π` factor
inside the radial integral; `hawkingMass` includes `4 * Real.pi` consistently with Eq. (1)
and the differential relation `m'(r) = 4π r² ρ(r)` used throughout the paper.
-/

public section

open Filter Lorentzian MeasureTheory Set
open scoped BigOperators Matrix Topology intervalIntegral

namespace Papers.arxiv_2102_08170

section SpacetimeGeometry

variable (μ lam : ℝ → ℝ) (x : Fin 4 → ℝ)

/-- Static spherically symmetric Lorentzian metric in Schwarzschild coordinates
`(t, r, θ, φ) = (x 0, x 1, x 2, x 3)`:
`ds² = -e^{2μ(r)} dt² + e^{2λ(r)} dr² + r² (dθ² + sin² θ dφ²)`. -/
noncomputable def schwarzschildMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-Real.exp (2 * μ (x 1)), Real.exp (2 * lam (x 1)),
    (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2]

theorem schwarzschildMetric_def :
    schwarzschildMetric μ lam x =
      Matrix.diagonal ![-Real.exp (2 * μ (x 1)), Real.exp (2 * lam (x 1)),
        (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2] := by rfl

@[simp, grind =]
theorem schwarzschildMetric_apply (i j : Fin 4) :
    schwarzschildMetric μ lam x i j =
      Matrix.diagonal ![-Real.exp (2 * μ (x 1)), Real.exp (2 * lam (x 1)),
        (x 1) ^ 2, (x 1) ^ 2 * Real.sin (x 2) ^ 2] i j := by rfl

theorem isSymm_schwarzschildMetric : (schwarzschildMetric μ lam x).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Inverse coordinate matrix `g^{αβ}` of `schwarzschildMetric μ lam x` on
`Lorentzian.efRegularChart`. -/
noncomputable def schwarzschildInvMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-Real.exp (-2 * μ (x 1)), Real.exp (-2 * lam (x 1)),
    1 / (x 1) ^ 2, 1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2)]

theorem schwarzschildInvMetric_def :
    schwarzschildInvMetric μ lam x =
      Matrix.diagonal ![-Real.exp (-2 * μ (x 1)), Real.exp (-2 * lam (x 1)),
        1 / (x 1) ^ 2, 1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2)] := by rfl

@[simp, grind =]
theorem schwarzschildInvMetric_apply (i j : Fin 4) :
    schwarzschildInvMetric μ lam x i j =
      Matrix.diagonal ![-Real.exp (-2 * μ (x 1)), Real.exp (-2 * lam (x 1)),
        1 / (x 1) ^ 2, 1 / ((x 1) ^ 2 * Real.sin (x 2) ^ 2)] i j := by rfl

/-- Exact determinant `det(g) = -e^{2(μ(r) + λ(r))} r⁴ sin² θ` of `schwarzschildMetric`. -/
theorem det_schwarzschildMetric :
    (schwarzschildMetric μ lam x).det =
      -(Real.exp (2 * μ (x 1) + 2 * lam (x 1)) * (x 1) ^ 4 * Real.sin (x 2) ^ 2) := by
  rw [schwarzschildMetric_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [Real.exp_add]
  ring

theorem det_schwarzschildMetric_ne_zero {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efRegularChart) :
    (schwarzschildMetric μ lam x).det ≠ 0 := by
  rw [det_schwarzschildMetric, neg_ne_zero]
  exact mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 4 hx.1))
    (pow_ne_zero 2 hx.2)

theorem schwarzschildMetric_mul_inv {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efRegularChart) :
    schwarzschildMetric μ lam x * schwarzschildInvMetric μ lam x = 1 := by
  have hr : x 1 ≠ 0 := hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  rw [schwarzschildMetric_def, schwarzschildInvMetric_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i
  · simp [Real.exp_neg]
  · simp [Real.exp_neg]
  · simp [hr]
  · simp
    field_simp [hr, hs]

theorem schwarzschildInvMetric_mul {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efRegularChart) :
    schwarzschildInvMetric μ lam x * schwarzschildMetric μ lam x = 1 := by
  have hr : x 1 ≠ 0 := hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  rw [schwarzschildInvMetric_def, schwarzschildMetric_def, Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i
  · simp [Real.exp_neg]
  · simp [Real.exp_neg]
  · simp [hr]
  · simp
    field_simp [hr, hs]

/-- Symmetric bilinear pairing `g_x(u, v) = u ⬝ᵥ (schwarzschildMetric μ lam x *ᵥ v)`. -/
noncomputable def schwarzschildBilin (u v : Fin 4 → ℝ) : ℝ :=
  u ⬝ᵥ (schwarzschildMetric μ lam x *ᵥ v)

theorem schwarzschildBilin_def (u v : Fin 4 → ℝ) :
    schwarzschildBilin μ lam x u v = u ⬝ᵥ (schwarzschildMetric μ lam x *ᵥ v) := by rfl

/-- Bundled `LinearMap.BilinForm` associated to `schwarzschildMetric μ lam x`. -/
noncomputable def schwarzschildBilinForm : LinearMap.BilinForm ℝ (Fin 4 → ℝ) :=
  Matrix.toBilin' (schwarzschildMetric μ lam x)

theorem schwarzschildBilinForm_def :
    schwarzschildBilinForm μ lam x = Matrix.toBilin' (schwarzschildMetric μ lam x) := by rfl

@[simp, grind =]
theorem schwarzschildBilinForm_apply (u v : Fin 4 → ℝ) :
    schwarzschildBilinForm μ lam x u v = schwarzschildBilin μ lam x u v := by
  rw [schwarzschildBilinForm_def, Matrix.toBilin'_apply', schwarzschildBilin_def]

theorem schwarzschildBilin_eq (u v : Fin 4 → ℝ) :
    schwarzschildBilin μ lam x u v =
      -Real.exp (2 * μ (x 1)) * (u 0 * v 0) + Real.exp (2 * lam (x 1)) * (u 1 * v 1) +
        (x 1) ^ 2 * (u 2 * v 2 + Real.sin (x 2) ^ 2 * (u 3 * v 3)) := by
  simp [schwarzschildBilin_def, schwarzschildMetric_def, dotProduct, Matrix.mulVec_diagonal,
    Fin.sum_univ_four]
  ring

/-- Quadratic form `g_x(v, v)` of the static spherically symmetric metric. -/
noncomputable def schwarzschildQuadraticForm (v : Fin 4 → ℝ) : ℝ :=
  schwarzschildBilin μ lam x v v

theorem schwarzschildQuadraticForm_def (v : Fin 4 → ℝ) :
    schwarzschildQuadraticForm μ lam x v = schwarzschildBilin μ lam x v v := by rfl

theorem schwarzschildQuadraticForm_eq (v : Fin 4 → ℝ) :
    schwarzschildQuadraticForm μ lam x v =
      -Real.exp (2 * μ (x 1)) * v 0 ^ 2 + Real.exp (2 * lam (x 1)) * v 1 ^ 2 +
        (x 1) ^ 2 * (v 2 ^ 2 + Real.sin (x 2) ^ 2 * v 3 ^ 2) := by
  rw [schwarzschildQuadraticForm_def, schwarzschildBilin_eq]
  ring

/-- Orthonormal Lorentzian frame at `x` for `schwarzschildMetric μ lam x` with signature
`(-1, 1, 1, 1)`. -/
noncomputable def schwarzschildLorentzFrame : Fin 4 → Fin 4 → ℝ
  | 0 => ![Real.exp (-μ (x 1)), 0, 0, 0]
  | 1 => ![0, Real.exp (-lam (x 1)), 0, 0]
  | 2 => ![0, 0, 1 / x 1, 0]
  | 3 => ![0, 0, 0, 1 / (x 1 * Real.sin (x 2))]

@[simp, grind =]
theorem schwarzschildLorentzFrame_zero :
    schwarzschildLorentzFrame μ lam x 0 = ![Real.exp (-μ (x 1)), 0, 0, 0] := by rfl

@[simp, grind =]
theorem schwarzschildLorentzFrame_one :
    schwarzschildLorentzFrame μ lam x 1 = ![0, Real.exp (-lam (x 1)), 0, 0] := by rfl

@[simp, grind =]
theorem schwarzschildLorentzFrame_two :
    schwarzschildLorentzFrame μ lam x 2 = ![0, 0, 1 / x 1, 0] := by rfl

@[simp, grind =]
theorem schwarzschildLorentzFrame_three :
    schwarzschildLorentzFrame μ lam x 3 = ![0, 0, 0, 1 / (x 1 * Real.sin (x 2))] := by rfl

theorem schwarzschildBilin_lorentzFrame {x : Fin 4 → ℝ} (hx : x ∈ Lorentzian.efRegularChart)
    (i j : Fin 4) :
    schwarzschildBilin μ lam x (schwarzschildLorentzFrame μ lam x i)
        (schwarzschildLorentzFrame μ lam x j) =
      Matrix.diagonal ![-1, 1, 1, 1] i j := by
  have hr : x 1 ≠ 0 := hx.1
  have hs : Real.sin (x 2) ≠ 0 := hx.2
  have hexp_μ : Real.exp (2 * μ (x 1)) * (Real.exp (-μ (x 1)) * Real.exp (-μ (x 1))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  have hexp_l : Real.exp (2 * lam (x 1)) * (Real.exp (-lam (x 1)) * Real.exp (-lam (x 1))) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]
    convert Real.exp_zero using 2
    ring
  fin_cases i
  · fin_cases j
    · simp [schwarzschildBilin_eq, sq, hexp_μ]
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
  · fin_cases j
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq, sq, hexp_l]
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
  · fin_cases j
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
      field_simp [hr]
    · simp [schwarzschildBilin_eq]
  · fin_cases j
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
    · simp [schwarzschildBilin_eq]
      field_simp [hr, hs]

/-- Asymptotic flatness of `(μ, λ)`: both metric functions tend to `0` as `r → ∞`. -/
def IsAsymptoticallyFlat : Prop :=
  Filter.Tendsto lam Filter.atTop (𝓝 0) ∧ Filter.Tendsto μ Filter.atTop (𝓝 0)

@[simp, grind =]
theorem isAsymptoticallyFlat_iff :
    IsAsymptoticallyFlat μ lam ↔
      Filter.Tendsto lam Filter.atTop (𝓝 0) ∧ Filter.Tendsto μ Filter.atTop (𝓝 0) :=
  Iff.rfl

end SpacetimeGeometry

section MasslessVlasovMatter

/-- Massless dispersion energy `ε(r, w, L) = √(w² + L / r²)` for radial momentum `w` and squared
angular momentum `L`. -/
noncomputable def particleEnergy (r w L : ℝ) : ℝ :=
  Real.sqrt (w ^ 2 + L / r ^ 2)

theorem particleEnergy_def (r w L : ℝ) :
    particleEnergy r w L = Real.sqrt (w ^ 2 + L / r ^ 2) := by rfl

@[simp, grind =]
theorem particleEnergy_neg_w (r w L : ℝ) :
    particleEnergy r (-w) L = particleEnergy r w L := by
  simp [particleEnergy_def]

theorem particleEnergy_nonneg (r w L : ℝ) : 0 ≤ particleEnergy r w L :=
  Real.sqrt_nonneg _

theorem particleEnergy_pos {r w L : ℝ} (hr : r ≠ 0) (hL : 0 < L) :
    0 < particleEnergy r w L := by
  rw [particleEnergy_def]
  have h1 : 0 < L / r ^ 2 := div_pos hL (sq_pos_of_ne_zero hr)
  exact Real.sqrt_pos_of_pos (by linarith [sq_nonneg w])

theorem sq_particleEnergy {r w L : ℝ} (hL : 0 ≤ L) :
    particleEnergy r w L ^ 2 = w ^ 2 + L / r ^ 2 := by
  rw [particleEnergy_def, Real.sq_sqrt]
  exact add_nonneg (sq_nonneg w) (div_nonneg hL (sq_nonneg r))

/-- Conserved particle energy `E(r, w, L) = e^{μ(r)} ε(r, w, L)`. -/
noncomputable def conservedEnergy (μ : ℝ → ℝ) (r w L : ℝ) : ℝ :=
  Real.exp (μ r) * particleEnergy r w L

theorem conservedEnergy_def (μ : ℝ → ℝ) (r w L : ℝ) :
    conservedEnergy μ r w L = Real.exp (μ r) * particleEnergy r w L := by rfl

@[simp, grind =]
theorem conservedEnergy_neg_w (μ : ℝ → ℝ) (r w L : ℝ) :
    conservedEnergy μ r (-w) L = conservedEnergy μ r w L := by
  simp [conservedEnergy_def]

theorem conservedEnergy_nonneg (μ : ℝ → ℝ) (r w L : ℝ) :
    0 ≤ conservedEnergy μ r w L :=
  mul_nonneg (Real.exp_pos _).le (particleEnergy_nonneg r w L)

/-- Energy density `ρ(r) = (π / r²) ∫_{-∞}^∞ ∫_0^∞ ε(r, w, L) f(r, w, L) dL dw`. -/
noncomputable def energyDensity (f : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (Real.pi / r ^ 2) * ∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ), particleEnergy r w L * f r w L

theorem energyDensity_def (f : ℝ → ℝ → ℝ → ℝ) (r : ℝ) :
    energyDensity f r =
      (Real.pi / r ^ 2) * ∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ), particleEnergy r w L * f r w L := by rfl

/-- Radial pressure `p(r) = (π / r²) ∫_{-∞}^∞ ∫_0^∞ (w² / ε(r, w, L)) f(r, w, L) dL dw`. -/
noncomputable def radialPressure (f : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (Real.pi / r ^ 2) *
    ∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ), (w ^ 2 / particleEnergy r w L) * f r w L

theorem radialPressure_def (f : ℝ → ℝ → ℝ → ℝ) (r : ℝ) :
    radialPressure f r =
      (Real.pi / r ^ 2) *
        ∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ), (w ^ 2 / particleEnergy r w L) * f r w L := by rfl

/-- Tangential pressure
`p_T(r) = (π / (2 r⁴)) ∫_{-∞}^∞ ∫_0^∞ (L / ε(r, w, L)) f(r, w, L) dL dw`. -/
noncomputable def tangentialPressure (f : ℝ → ℝ → ℝ → ℝ) (r : ℝ) : ℝ :=
  (Real.pi / (2 * r ^ 4)) *
    ∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ), (L / particleEnergy r w L) * f r w L

theorem tangentialPressure_def (f : ℝ → ℝ → ℝ → ℝ) (r : ℝ) :
    tangentialPressure f r =
      (Real.pi / (2 * r ^ 4)) *
        ∫ w : ℝ, ∫ L in Set.Ioi (0 : ℝ), (L / particleEnergy r w L) * f r w L := by rfl

/-- Polytropic ansatz `Φ(E, L) = (E₀ - E)_+^k (L - L₀)_+^l` with `Φ = 0` for `E > E₀`
(including at `k = 0`, where `0 ^ 0 = 1` in `Real.rpow` would otherwise fail at `E > E₀`). -/
noncomputable def polytropicAnsatz (E₀ L₀ k l E L : ℝ) : ℝ :=
  if E ≤ E₀ then (E₀ - E) ^ k * (max (L - L₀) 0) ^ l else 0

theorem polytropicAnsatz_def (E₀ L₀ k l E L : ℝ) :
    polytropicAnsatz E₀ L₀ k l E L =
      if E ≤ E₀ then (E₀ - E) ^ k * (max (L - L₀) 0) ^ l else 0 := by rfl

theorem polytropicAnsatz_nonneg (E₀ L₀ k l E L : ℝ) :
    0 ≤ polytropicAnsatz E₀ L₀ k l E L := by
  rw [polytropicAnsatz_def]
  split_ifs with hE
  · exact mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hE) k)
      (Real.rpow_nonneg (le_max_right _ _) l)
  · exact le_rfl

theorem polytropicAnsatz_eq_zero_of_lt {E₀ L₀ k l E L : ℝ} (hE : E₀ < E) :
    polytropicAnsatz E₀ L₀ k l E L = 0 := by
  rw [polytropicAnsatz_def, ite_eq_right]
  intro h
  exact absurd h (not_le.mpr hE)

theorem polytropicAnsatz_eq_zero_of_le {E₀ L₀ k l E L : ℝ} (hl : l ≠ 0) (hL : L ≤ L₀) :
    polytropicAnsatz E₀ L₀ k l E L = 0 := by
  rw [polytropicAnsatz_def]
  split_ifs
  · rw [max_eq_right (sub_nonpos.mpr hL), Real.zero_rpow hl, mul_zero]
  · rfl

@[simp, grind =]
theorem polytropicAnsatz_zero_half (E₀ L₀ E L : ℝ) :
    polytropicAnsatz E₀ L₀ 0 (2⁻¹ : ℝ) E L =
      if E ≤ E₀ then Real.sqrt (max (L - L₀) 0) else 0 := by
  rw [polytropicAnsatz_def]
  split_ifs
  · simp [Real.sqrt_eq_rpow]
  · rfl

end MasslessVlasovMatter

section HawkingMassAndShellParams

/-- Hawking quasi-local mass `m(r) = M₀ + 4π ∫_{R₀}^r s² ρ(s) ds` for `r ≥ R₀` surrounding a
Schwarzschild black hole of mass `M₀` with vacuum on `[2M₀, R₀]`. -/
noncomputable def hawkingMass (M₀ R₀ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) : ℝ :=
  M₀ + 4 * Real.pi * ∫ s in R₀..r, s ^ 2 * ρ s

theorem hawkingMass_def (M₀ R₀ : ℝ) (ρ : ℝ → ℝ) (r : ℝ) :
    hawkingMass M₀ R₀ ρ r = M₀ + 4 * Real.pi * ∫ s in R₀..r, s ^ 2 * ρ s := by rfl

@[simp, grind =]
theorem hawkingMass_self (M₀ R₀ : ℝ) (ρ : ℝ → ℝ) :
    hawkingMass M₀ R₀ ρ R₀ = M₀ := by
  simp [hawkingMass_def]

/-- Metric-to-mass reconstruction `(r / 2) (1 - e^{-2λ(r)}) = m(r)` and inverse metric identity
`e^{2λ(r)} = 1 / (1 - 2 m(r) / r)` from `e^{-2λ(r)} = 1 - 2 m(r) / r`. -/
theorem rotationalHawkingMass_eq_hawkingMass {lam : ℝ → ℝ} {m : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0)
    (hlam : Real.exp (-2 * lam r) = 1 - 2 * m r / r) :
    (r / 2) * (1 - Real.exp (-2 * lam r)) = m r ∧
      Real.exp (2 * lam r) = 1 / (1 - 2 * m r / r) := by
  refine ⟨?_, ?_⟩
  · rw [hlam]
    field_simp [hr]
    ring
  · rw [← hlam, one_div, ← Real.exp_neg]
    congr 1
    ring

/-- Compactness ratio `Γ = sup_{r ≥ R₀} (2 m(r) / r)`. -/
noncomputable def compactnessRatio (m : ℝ → ℝ) (R₀ : ℝ) : ℝ :=
  sSup ((fun r ↦ 2 * m r / r) '' Set.Ici R₀)

theorem compactnessRatio_def (m : ℝ → ℝ) (R₀ : ℝ) :
    compactnessRatio m R₀ = sSup ((fun r ↦ 2 * m r / r) '' Set.Ici R₀) := by rfl

/-- Characteristic shell thickness parameter `δ = (1 / (20 π³))^{1/3}`. -/
noncomputable def shellScale : ℝ :=
  (1 / (20 * Real.pi ^ 3)) ^ ((1 : ℝ) / 3)

theorem shellScale_def :
    shellScale = (1 / (20 * Real.pi ^ 3)) ^ ((1 : ℝ) / 3) := by rfl

theorem shellScale_pos : 0 < shellScale := by
  rw [shellScale_def]
  exact Real.rpow_pos_of_pos (by positivity) _

theorem shellScale_pow_three : shellScale ^ 3 = 1 / (20 * Real.pi ^ 3) := by
  rw [shellScale_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

theorem shellScale_lt_one : shellScale < 1 := by
  have hpi3 : 1 < 20 * Real.pi ^ 3 := by
    have h2 : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    nlinarith [sq_nonneg Real.pi]
  have hlt1 : shellScale ^ 3 < 1 ^ 3 := by
    rw [shellScale_pow_three, one_pow, div_lt_one (by positivity)]
    exact hpi3
  exact lt_of_pow_lt_pow_left₀ 3 zero_le_one hlt1

/-- Logarithmic shell potential `γ(r) = -μ(r) - (1 / 2) log (L₀ / r²)`. -/
noncomputable def gammaExponent (μ : ℝ → ℝ) (L₀ r : ℝ) : ℝ :=
  -μ r - (1 / 2) * Real.log (L₀ / r ^ 2)

theorem gammaExponent_def (μ : ℝ → ℝ) (L₀ r : ℝ) :
    gammaExponent μ L₀ r = -μ r - (1 / 2) * Real.log (L₀ / r ^ 2) := by rfl

theorem exp_gammaExponent {μ : ℝ → ℝ} {L₀ r : ℝ} (hL₀ : 0 < L₀) (hr : 0 < r) :
    Real.exp (gammaExponent μ L₀ r) = r * Real.exp (-μ r) / Real.sqrt L₀ := by
  rw [gammaExponent_def, Real.exp_sub, mul_comm (1 / 2 : ℝ), Real.exp_mul,
    Real.exp_log (div_pos hL₀ (sq_pos_of_ne_zero hr.ne')),
    Real.sqrt_eq_rpow, Real.div_rpow hL₀.le (sq_nonneg r), ← Real.rpow_natCast r 2,
    ← Real.rpow_mul hr.le]
  norm_num [div_eq_mul_inv]
  ring

/-- Left-hand side `(1 - 2 M₀ / r) (L₀ / r²)` of the Schwarzschild vacuum threshold equation. -/
noncomputable def vacuumPhotonLHS (M₀ L₀ r : ℝ) : ℝ :=
  (1 - 2 * M₀ / r) * (L₀ / r ^ 2)

theorem vacuumPhotonLHS_def (M₀ L₀ r : ℝ) :
    vacuumPhotonLHS M₀ L₀ r = (1 - 2 * M₀ / r) * (L₀ / r ^ 2) := by rfl

/-- Vacuum threshold equation `(1 - 2 M₀ / r) (L₀ / r²) = E₀²` determining the inner radius `R₀`
of a shell surrounding a Schwarzschild black hole of mass `M₀`. -/
def vacuumPhotonEq (M₀ L₀ E₀ r : ℝ) : Prop :=
  vacuumPhotonLHS M₀ L₀ r = E₀ ^ 2

@[simp, grind =]
theorem vacuumPhotonEq_iff (M₀ L₀ E₀ r : ℝ) :
    vacuumPhotonEq M₀ L₀ E₀ r ↔ (1 - 2 * M₀ / r) * (L₀ / r ^ 2) = E₀ ^ 2 :=
  Iff.rfl

theorem vacuumPhotonEq_iff_cubic {M₀ L₀ E₀ r : ℝ} (hr : r ≠ 0) :
    vacuumPhotonEq M₀ L₀ E₀ r ↔ E₀ ^ 2 * r ^ 3 - L₀ * r + 2 * M₀ * L₀ = 0 := by
  rw [vacuumPhotonEq_iff]
  constructor
  · intro h
    have h1 : (1 - 2 * M₀ / r) * (L₀ / r ^ 2) * r ^ 3 = E₀ ^ 2 * r ^ 3 := by rw [h]
    have h2 : (1 - 2 * M₀ / r) * (L₀ / r ^ 2) * r ^ 3 = L₀ * r - 2 * M₀ * L₀ := by
      field_simp [hr]
    linarith
  · intro h
    field_simp [hr]
    linarith

/-- Photon-sphere radius `r_* = 3 M₀` of a Schwarzschild black hole of mass `M₀`. -/
noncomputable def photonSphereRadius (M₀ : ℝ) : ℝ := 3 * M₀

theorem photonSphereRadius_def (M₀ : ℝ) : photonSphereRadius M₀ = 3 * M₀ := by rfl

/-- Critical angular momentum threshold `L_* = 27 M₀² E₀²` above which the vacuum cubic admits
three real roots. -/
noncomputable def criticalAngularMomentum (M₀ E₀ : ℝ) : ℝ := 27 * M₀ ^ 2 * E₀ ^ 2

theorem criticalAngularMomentum_def (M₀ E₀ : ℝ) :
    criticalAngularMomentum M₀ E₀ = 27 * M₀ ^ 2 * E₀ ^ 2 := by rfl

/-- Asymptotic shell-thickness exponent `τ = (q - 2 - 2 l) / q` for `q = k + l + 5 / 2`. -/
noncomputable def shellWidthExponent (k l : ℝ) : ℝ :=
  (k - l + 1 / 2) / (k + l + 5 / 2)

theorem shellWidthExponent_eq (k l : ℝ) :
    let q := k + l + 5 / 2
    (q - 2 - 2 * l) / q = shellWidthExponent k l := by
  simp only [shellWidthExponent]
  ring_nf

end HawkingMassAndShellParams

section IntendedDomainWitnesses

/-- Non-degenerate exterior spacetime witness at `(t, r, θ, φ) = (0, 1, π / 2, 0)` with
`M₀ = 1 / 4`, `L₀ = 2 > L_* = 27 / 16`, confirming Lorentzian signature `(-1, 1, 1, 1)` and
nonvanishing polytropic phase-space density. -/
theorem exterior_metric_and_ansatz_witness :
    let x := Lorentzian.mkEfPt 0 1 (Real.pi / 2) 0
    x ∈ Lorentzian.efExteriorDomain ∧
      (∀ μ lam : ℝ → ℝ, ∀ i j : Fin 4,
        schwarzschildBilin μ lam x (schwarzschildLorentzFrame μ lam x i)
          (schwarzschildLorentzFrame μ lam x j) = Matrix.diagonal ![-1, 1, 1, 1] i j) ∧
      0 < polytropicAnsatz 1 2 0 (1 / 2 : ℝ) (1 / 2 : ℝ) 3 := by
  intro x
  have hx : x ∈ Lorentzian.efExteriorDomain := Lorentzian.mem_efExteriorDomain_witness
  refine ⟨hx, fun μ lam i j ↦
    schwarzschildBilin_lorentzFrame μ lam (Lorentzian.efExteriorDomain_subset_efRegularChart hx)
      i j, ?_⟩
  simp only [one_div, polytropicAnsatz_zero_half, show (2⁻¹ : ℝ) ≤ 1 by norm_num, ↓reduceIte]
  norm_num

end IntendedDomainWitnesses

end Papers.arxiv_2102_08170
