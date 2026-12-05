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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Landauer Conductance, Scattering Boundary Conditions, and Siegert Spectrum

Formalization of Sections 1 and 2.2 (with Figs. 1--2) of Naomichi Hatano,
"What is the resonant state in open quantum systems?" (`arXiv:2106.15068v1`):
- Landauer conductance formula `G = (2 e^2 / h) T(E_F)` and scattering reflection/transmission;
- 1D time-independent Schrodinger equation for compactly supported real potentials;
- Scattering and Siegert outgoing/incoming-wave boundary conditions;
- Probability current conservation (`Wronskian` constancy) and scattering flux conservation
  `|A|^2 = |B|^2 + |C|^2`, showing no nontrivial real-`k` Siegert eigenstate exists;
- Complex `k`-plane and two-sheeted `E`-plane classification (bound, anti-bound, resonant,
  and anti-resonant states, spatial decay/divergence, square-integrability of bound states);
- Time-dependent Schrodinger factor `exp (-i E t / hbar) * psi x` with exponential decay/growth;
- Exact square-well scattering ratio (`squareWell_scattering_ratio`), Siegert quantization factors,
  parity branches, and existence of a genuine bound-state solution via the intermediate value
  theorem.

## Source correspondence

Formalizes Section 1, Eq. `(1)` (``), and Section 2.2, Eqs. `(7)`–`(13)`
(``, ``, ``, ``, ``,
``), plus Figs. `fig1`–`fig2`, of Naomichi Hatano, *"What is the resonant state in
open quantum systems?"*, `arXiv:2106.15068v1` (`hatano_updated.tex`).

## Formalization Notes

None.

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_15068

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology

/-! ## Core definitions, dispersion relation, and Landauer formula -/

/-- Free-particle dispersion energy `E(k) = hbar^2 k^2 / (2 m)`. -/
noncomputable def dispersionEnergy (ℏ m : ℝ) (k : ℂ) : ℂ :=
  ((ℏ : ℂ) ^ 2 * k ^ 2) / (2 * (m : ℂ))

/-- Definitional equation for `dispersionEnergy`. -/
theorem dispersionEnergy_def (ℏ m : ℝ) (k : ℂ) :
    dispersionEnergy ℏ m k = ((ℏ : ℂ) ^ 2 * k ^ 2) / (2 * (m : ℂ)) := by rw [dispersionEnergy]

private theorem dispersionEnergy_eq_ofReal_mul (ℏ m : ℝ) (k : ℂ) :
    dispersionEnergy ℏ m k = (((ℏ ^ 2 / (2 * m) : ℝ) : ℂ)) * k ^ 2 := by
  rw [dispersionEnergy_def]; push_cast; ring

@[simp]
theorem re_dispersionEnergy (ℏ m : ℝ) (k : ℂ) :
    (dispersionEnergy ℏ m k).re = ℏ ^ 2 * (k.re ^ 2 - k.im ^ 2) / (2 * m) := by
  rw [dispersionEnergy_eq_ofReal_mul, Complex.re_ofReal_mul, sq k, Complex.mul_re]; ring

@[simp]
theorem im_dispersionEnergy (ℏ m : ℝ) (k : ℂ) :
    (dispersionEnergy ℏ m k).im = ℏ ^ 2 * k.re * k.im / m := by
  rw [dispersionEnergy_eq_ofReal_mul, Complex.im_ofReal_mul, sq k, Complex.mul_im]; ring

@[simp]
theorem dispersionEnergy_neg (ℏ m : ℝ) (k : ℂ) :
    dispersionEnergy ℏ m (-k) = dispersionEnergy ℏ m k := by simp [dispersionEnergy_def]

/-- Conjugating `k` conjugates `dispersionEnergy`. -/
theorem dispersionEnergy_star (ℏ m : ℝ) (k : ℂ) :
    star (dispersionEnergy ℏ m k) = dispersionEnergy ℏ m (star k) := by
  simp [dispersionEnergy_def]

@[simp]
theorem dispersionEnergy_conj (ℏ m : ℝ) (k : ℂ) :
    conj (dispersionEnergy ℏ m k) = dispersionEnergy ℏ m (conj k) := dispersionEnergy_star ℏ m k

@[simp]
theorem dispersionEnergy_ofReal (ℏ m k : ℝ) :
    dispersionEnergy ℏ m (k : ℂ) = ((ℏ ^ 2 * k ^ 2 / (2 * m) : ℝ) : ℂ) := by
  rw [dispersionEnergy_eq_ofReal_mul, ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  congr 1; ring

@[simp]
theorem dispersionEnergy_I_mul (ℏ m κ : ℝ) :
    dispersionEnergy ℏ m (Complex.I * κ) = ((-(ℏ ^ 2 * κ ^ 2 / (2 * m)) : ℝ) : ℂ) := by
  rw [dispersionEnergy_eq_ofReal_mul, mul_pow, Complex.I_sq, ← Complex.ofReal_pow, neg_one_mul,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul]
  congr 1; ring

/-- Potential `V : ℝ → ℝ` supported inside `[-ℓ, ℓ]`. -/
def IsCompactlySupportedPotential (V : ℝ → ℝ) (ℓ : ℝ) : Prop := ∀ x : ℝ, ℓ < |x| → V x = 0

@[simp]
theorem isCompactlySupportedPotential_iff (V : ℝ → ℝ) (ℓ : ℝ) :
    IsCompactlySupportedPotential V ℓ ↔ ∀ x : ℝ, ℓ < |x| → V x = 0 := Iff.rfl

/-- A compactly supported potential vanishes for `x > ℓ`. -/
theorem isCompactlySupportedPotential_eq_zero_of_lt {V : ℝ → ℝ} {ℓ x : ℝ}
    (hV : IsCompactlySupportedPotential V ℓ) (hx : ℓ < x) : V x = 0 :=
  hV x (lt_abs.mpr (Or.inl hx))

/-- A compactly supported potential vanishes for `x < -ℓ`. -/
theorem isCompactlySupportedPotential_eq_zero_of_lt_neg {V : ℝ → ℝ} {ℓ x : ℝ}
    (hV : IsCompactlySupportedPotential V ℓ) (hx : x < -ℓ) : V x = 0 :=
  hV x (lt_abs.mpr (Or.inr (by linarith)))

/-- Solution triple `(ψ, ψ', ψ'')` of the 1D time-independent Schrodinger equation on `S`
with everywhere differentiable `ψ`. -/
def IsSchrodingerSolOn (ℏ m : ℝ) (V : ℝ → ℝ) (E : ℂ) (ψ ψ' ψ'' : ℝ → ℂ)
    (S : Set ℝ) : Prop :=
  (∀ x, HasDerivAt ψ (ψ' x) x) ∧ (∀ x ∈ S, HasDerivAt ψ' (ψ'' x) x) ∧
    (∀ x ∈ S, -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * ψ'' x + (V x : ℂ) * ψ x = E * ψ x)

@[simp]
theorem isSchrodingerSolOn_iff (ℏ m : ℝ) (V : ℝ → ℝ) (E : ℂ) (ψ ψ' ψ'' : ℝ → ℂ)
    (S : Set ℝ) :
    IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S ↔
      (∀ x, HasDerivAt ψ (ψ' x) x) ∧ (∀ x ∈ S, HasDerivAt ψ' (ψ'' x) x) ∧
        (∀ x ∈ S, -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * ψ'' x + (V x : ℂ) * ψ x = E * ψ x) :=
  Iff.rfl

/-- Restriction of a 1D Schrödinger solution to a subset `T ⊆ S`. -/
theorem IsSchrodingerSolOn.mono {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ} {ψ ψ' ψ'' : ℝ → ℂ}
    {S T : Set ℝ} (hTS : T ⊆ S) (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) :
    IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' T :=
  ⟨h.1, fun x hx ↦ h.2.1 x (hTS hx), fun x hx ↦ h.2.2 x (hTS hx)⟩

/-- Everywhere differentiability of `ψ` from `IsSchrodingerSolOn`. -/
theorem IsSchrodingerSolOn.hasDerivAt {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ} {ψ ψ' ψ'' : ℝ → ℂ}
    {S : Set ℝ} (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) (x : ℝ) :
    HasDerivAt ψ (ψ' x) x := h.1 x

/-- Second differentiability of `ψ'` on `S` from `IsSchrodingerSolOn`. -/
theorem IsSchrodingerSolOn.hasDerivAt_deriv {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S)
    {x : ℝ} (hx : x ∈ S) : HasDerivAt ψ' (ψ'' x) x := h.2.1 x hx

/-- Pointwise Schrödinger equation on `S` from `IsSchrodingerSolOn`. -/
theorem IsSchrodingerSolOn.schrodinger_eq {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S)
    {x : ℝ} (hx : x ∈ S) :
    -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * ψ'' x + (V x : ℂ) * ψ x = E * ψ x := h.2.2 x hx

/-- Continuity of `ψ` from `IsSchrodingerSolOn`. -/
theorem IsSchrodingerSolOn.continuous {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ} {ψ ψ' ψ'' : ℝ → ℂ}
    {S : Set ℝ} (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) : Continuous ψ :=
  continuous_iff_continuousAt.mpr fun x ↦ (h.1 x).continuousAt

/-- Scalar multiplication preserves `IsSchrodingerSolOn`. -/
theorem IsSchrodingerSolOn.const_mul {ℏ m : ℝ} {V : ℝ → ℝ} {E c : ℂ} {ψ ψ' ψ'' : ℝ → ℂ}
    {S : Set ℝ} (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) :
    IsSchrodingerSolOn ℏ m V E (fun x ↦ c * ψ x) (fun x ↦ c * ψ' x)
      (fun x ↦ c * ψ'' x) S :=
  ⟨fun x ↦ (h.1 x).const_mul c, fun x hx ↦ (h.2.1 x hx).const_mul c,
    fun x hx ↦ by linear_combination congr_arg (c * ·) (h.2.2 x hx)⟩

/-- Asymptotic 1D scattering boundary condition outside `[-ℓ, ℓ]`. -/
def HasScatteringBC (ψ : ℝ → ℂ) (ℓ : ℝ) (k A B C : ℂ) : Prop :=
  (∀ x ≤ -ℓ, ψ x = A * Complex.exp (Complex.I * k * x) +
      B * Complex.exp (-Complex.I * k * x)) ∧
    (∀ x ≥ ℓ, ψ x = C * Complex.exp (Complex.I * k * x))

@[simp]
theorem hasScatteringBC_iff (ψ : ℝ → ℂ) (ℓ : ℝ) (k A B C : ℂ) :
    HasScatteringBC ψ ℓ k A B C ↔
      (∀ x ≤ -ℓ, ψ x = A * Complex.exp (Complex.I * k * x) +
          B * Complex.exp (-Complex.I * k * x)) ∧
        (∀ x ≥ ℓ, ψ x = C * Complex.exp (Complex.I * k * x)) := Iff.rfl

/-- Left-lead asymptotic formula for `HasScatteringBC`. -/
theorem hasScatteringBC_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : x ≤ -ℓ) :
    ψ x = A * Complex.exp (Complex.I * k * x) + B * Complex.exp (-Complex.I * k * x) := h.1 x hx

/-- Right-lead asymptotic formula for `HasScatteringBC`. -/
theorem hasScatteringBC_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : ℓ ≤ x) :
    ψ x = C * Complex.exp (Complex.I * k * x) := h.2 x hx

private theorem hasDerivAt_cexp_const_ofReal (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (a * (y : ℂ))) (a * Complex.exp (a * (x : ℂ))) x := by
  simpa [mul_comm] using ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a).cexp

private theorem hasDerivAt_ccos_const_ofReal (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.cos (a * (y : ℂ)))
      (-a * Complex.sin (a * (x : ℂ))) x := by
  refine ((Complex.hasDerivAt_cos (a * (x : ℂ))).comp x
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a)).congr_deriv ?_
  simp [Complex.ofRealCLM_apply]; ring

private theorem hasDerivAt_csin_const_ofReal (a : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.sin (a * (y : ℂ)))
      (a * Complex.cos (a * (x : ℂ))) x := by
  refine ((Complex.hasDerivAt_sin (a * (x : ℂ))).comp x
    ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul a)).congr_deriv ?_
  simp [Complex.ofRealCLM_apply]; ring

private theorem hasDerivAt_scattering_left_model (k A B : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ A * Complex.exp (Complex.I * k * (y : ℂ)) +
        B * Complex.exp (-Complex.I * k * (y : ℂ)))
      (A * (Complex.I * k) * Complex.exp (Complex.I * k * (x : ℂ)) -
        B * (Complex.I * k) * Complex.exp (-Complex.I * k * (x : ℂ))) x := by
  convert ((hasDerivAt_cexp_const_ofReal (Complex.I * k) x).const_mul A).add
    ((hasDerivAt_cexp_const_ofReal (-Complex.I * k) x).const_mul B) using 1; ring

/-- Derivative of `ψ` on the left lead `x < -ℓ` from `HasScatteringBC`. -/
theorem hasScatteringBC_hasDerivAt_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : x < -ℓ) :
    HasDerivAt ψ (A * (Complex.I * k) * Complex.exp (Complex.I * k * x) -
        B * (Complex.I * k) * Complex.exp (-Complex.I * k * x)) x :=
  (hasDerivAt_scattering_left_model k A B x).congr_of_eventuallyEq
    (eventually_of_mem (isOpen_Iio.mem_nhds hx) fun y hy ↦ h.1 y hy.le)

/-- Derivative of `ψ` on the right lead `x > ℓ` from `HasScatteringBC`. -/
theorem hasScatteringBC_hasDerivAt_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : ℓ < x) :
    HasDerivAt ψ (C * (Complex.I * k) * Complex.exp (Complex.I * k * x)) x :=
  ((hasDerivAt_cexp_const_ofReal (Complex.I * k) x).const_mul C |>.congr_deriv (by ring)
    ).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun y hy ↦ h.2 y hy.le)

/-- Value of `deriv ψ` on the left lead `x < -ℓ` from `HasScatteringBC`. -/
theorem hasScatteringBC_deriv_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : x < -ℓ) :
    deriv ψ x = A * (Complex.I * k) * Complex.exp (Complex.I * k * x) -
        B * (Complex.I * k) * Complex.exp (-Complex.I * k * x) :=
  (hasScatteringBC_hasDerivAt_left h hx).deriv

/-- Value of `deriv ψ` on the right lead `x > ℓ` from `HasScatteringBC`. -/
theorem hasScatteringBC_deriv_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : ℓ < x) :
    deriv ψ x = C * (Complex.I * k) * Complex.exp (Complex.I * k * x) :=
  (hasScatteringBC_hasDerivAt_right h hx).deriv

/-- Second derivative of `ψ` on the left lead `x < -ℓ` from `HasScatteringBC`. -/
theorem hasScatteringBC_hasDerivAt_deriv_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : x < -ℓ) :
    HasDerivAt (deriv ψ) (-(k ^ 2) * ψ x) x := by
  have h1 := (hasDerivAt_cexp_const_ofReal (Complex.I * k) x).const_mul (A * (Complex.I * k))
  have h2 := (hasDerivAt_cexp_const_ofReal (-Complex.I * k) x).const_mul (B * (Complex.I * k))
  refine ((h1.sub h2).congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx)
    fun y hy ↦ hasScatteringBC_deriv_left h hy)).congr_deriv ?_
  rw [h.1 x hx.le]
  linear_combination (A * Complex.exp (Complex.I * k * x) +
    B * Complex.exp (-Complex.I * k * x)) * k ^ 2 * Complex.I_sq

/-- Second derivative of `ψ` on the right lead `x > ℓ` from `HasScatteringBC`. -/
theorem hasScatteringBC_hasDerivAt_deriv_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : ℓ < x) :
    HasDerivAt (deriv ψ) (-(k ^ 2) * ψ x) x := by
  have hm := (hasDerivAt_cexp_const_ofReal (Complex.I * k) x).const_mul (C * (Complex.I * k))
  refine (hm.congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx)
    fun y hy ↦ hasScatteringBC_deriv_right h hy)).congr_deriv ?_
  rw [h.2 x hx.le]
  linear_combination C * Complex.exp (Complex.I * k * x) * k ^ 2 * Complex.I_sq

/-- Given a global derivative `ψ'`, value of `ψ'` on `x ≤ -ℓ` from `HasScatteringBC`. -/
theorem hasScatteringBC_deriv_eq_left {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : x ≤ -ℓ) :
    ψ' x = A * (Complex.I * k) * Complex.exp (Complex.I * k * x) -
        B * (Complex.I * k) * Complex.exp (-Complex.I * k * x) :=
  (uniqueDiffOn_Iic (-ℓ) x hx).eq_deriv _ (hψ' x).hasDerivWithinAt <|
    (hasDerivAt_scattering_left_model k A B x).hasDerivWithinAt.congr
      (fun y hy ↦ h.1 y hy) (h.1 x hx)

/-- Given a global derivative `ψ'`, value of `ψ'` on `ℓ ≤ x` from `HasScatteringBC`. -/
theorem hasScatteringBC_deriv_eq_right {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k A B C : ℂ}
    (h : HasScatteringBC ψ ℓ k A B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : ℓ ≤ x) :
    ψ' x = C * (Complex.I * k) * Complex.exp (Complex.I * k * x) :=
  (uniqueDiffOn_Ici ℓ x hx).eq_deriv _ (hψ' x).hasDerivWithinAt <|
    ((hasDerivAt_cexp_const_ofReal (Complex.I * k) x).const_mul C |>.congr_deriv
      (by ring)).hasDerivWithinAt.congr (fun y hy ↦ h.2 y hy) (h.2 x hx)

/-- Siegert boundary condition (no incoming wave `A = 0` in the scattering setup). -/
def HasSiegertBC (ψ : ℝ → ℂ) (ℓ : ℝ) (k B C : ℂ) : Prop := HasScatteringBC ψ ℓ k 0 B C

/-- Definitional equation for `HasSiegertBC`. -/
theorem hasSiegertBC_def (ψ : ℝ → ℂ) (ℓ : ℝ) (k B C : ℂ) :
    HasSiegertBC ψ ℓ k B C ↔ HasScatteringBC ψ ℓ k 0 B C := Iff.rfl

@[simp]
theorem hasSiegertBC_iff (ψ : ℝ → ℂ) (ℓ : ℝ) (k B C : ℂ) :
    HasSiegertBC ψ ℓ k B C ↔
      (∀ x ≤ -ℓ, ψ x = B * Complex.exp (-Complex.I * k * x)) ∧
        (∀ x ≥ ℓ, ψ x = C * Complex.exp (Complex.I * k * x)) := by
  simp [hasSiegertBC_def, hasScatteringBC_iff]

/-- Left-lead asymptotic formula for `HasSiegertBC`. -/
theorem hasSiegertBC_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ} (h : HasSiegertBC ψ ℓ k B C)
    {x : ℝ} (hx : x ≤ -ℓ) : ψ x = B * Complex.exp (-Complex.I * k * x) :=
  (hasSiegertBC_iff ψ ℓ k B C).mp h |>.1 x hx

/-- Right-lead asymptotic formula for `HasSiegertBC`. -/
theorem hasSiegertBC_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ} (h : HasSiegertBC ψ ℓ k B C)
    {x : ℝ} (hx : ℓ ≤ x) : ψ x = C * Complex.exp (Complex.I * k * x) :=
  (hasSiegertBC_iff ψ ℓ k B C).mp h |>.2 x hx

/-- Derivative of `ψ` on `x < -ℓ` from `HasSiegertBC`. -/
theorem hasSiegertBC_hasDerivAt_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) {x : ℝ} (hx : x < -ℓ) :
    HasDerivAt ψ (-B * (Complex.I * k) * Complex.exp (-Complex.I * k * x)) x := by
  simpa using hasScatteringBC_hasDerivAt_left ((hasSiegertBC_def ψ ℓ k B C).mp h) hx

/-- Derivative of `ψ` on `ℓ < x` from `HasSiegertBC`. -/
theorem hasSiegertBC_hasDerivAt_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) {x : ℝ} (hx : ℓ < x) :
    HasDerivAt ψ (C * (Complex.I * k) * Complex.exp (Complex.I * k * x)) x :=
  hasScatteringBC_hasDerivAt_right ((hasSiegertBC_def ψ ℓ k B C).mp h) hx

/-- Value of `deriv ψ` on `x < -ℓ` from `HasSiegertBC`. -/
theorem hasSiegertBC_deriv_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ} (h : HasSiegertBC ψ ℓ k B C)
    {x : ℝ} (hx : x < -ℓ) : deriv ψ x = -B * (Complex.I * k) * Complex.exp (-Complex.I * k * x) :=
  (hasSiegertBC_hasDerivAt_left h hx).deriv

/-- Value of `deriv ψ` on `ℓ < x` from `HasSiegertBC`. -/
theorem hasSiegertBC_deriv_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ} (h : HasSiegertBC ψ ℓ k B C)
    {x : ℝ} (hx : ℓ < x) : deriv ψ x = C * (Complex.I * k) * Complex.exp (Complex.I * k * x) :=
  (hasSiegertBC_hasDerivAt_right h hx).deriv

/-- Second derivative of `ψ` on `x < -ℓ` from `HasSiegertBC`. -/
theorem hasSiegertBC_hasDerivAt_deriv_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) {x : ℝ} (hx : x < -ℓ) :
    HasDerivAt (deriv ψ) (-(k ^ 2) * (B * Complex.exp (-Complex.I * k * x))) x := by
  have h1 := hasScatteringBC_hasDerivAt_deriv_left ((hasSiegertBC_def ψ ℓ k B C).mp h) hx
  rwa [hasSiegertBC_left h hx.le] at h1

/-- Second derivative of `ψ` on `ℓ < x` from `HasSiegertBC`. -/
theorem hasSiegertBC_hasDerivAt_deriv_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) {x : ℝ} (hx : ℓ < x) :
    HasDerivAt (deriv ψ) (-(k ^ 2) * (C * Complex.exp (Complex.I * k * x))) x := by
  have h1 := hasScatteringBC_hasDerivAt_deriv_right ((hasSiegertBC_def ψ ℓ k B C).mp h) hx
  rwa [hasSiegertBC_right h hx.le] at h1

/-- Value of `deriv (deriv ψ)` on `x < -ℓ` from `HasSiegertBC`. -/
theorem hasSiegertBC_secondDeriv_left {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) {x : ℝ} (hx : x < -ℓ) :
    deriv (deriv ψ) x = -(k ^ 2) * (B * Complex.exp (-Complex.I * k * x)) :=
  (hasSiegertBC_hasDerivAt_deriv_left h hx).deriv

/-- Value of `deriv (deriv ψ)` on `ℓ < x` from `HasSiegertBC`. -/
theorem hasSiegertBC_secondDeriv_right {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) {x : ℝ} (hx : ℓ < x) :
    deriv (deriv ψ) x = -(k ^ 2) * (C * Complex.exp (Complex.I * k * x)) :=
  (hasSiegertBC_hasDerivAt_deriv_right h hx).deriv

/-- Given a global derivative `ψ'`, value of `ψ'` on `x ≤ -ℓ` from `HasSiegertBC`. -/
theorem hasSiegertBC_deriv_eq_left {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : x ≤ -ℓ) :
    ψ' x = -B * (Complex.I * k) * Complex.exp (-Complex.I * k * x) := by
  simpa using hasScatteringBC_deriv_eq_left ((hasSiegertBC_def ψ ℓ k B C).mp h) hψ' hx

/-- Given a global derivative `ψ'`, value of `ψ'` on `ℓ ≤ x` from `HasSiegertBC`. -/
theorem hasSiegertBC_deriv_eq_right {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : ℓ ≤ x) :
    ψ' x = C * (Complex.I * k) * Complex.exp (Complex.I * k * x) :=
  hasScatteringBC_deriv_eq_right ((hasSiegertBC_def ψ ℓ k B C).mp h) hψ' hx

/-- Reflection coefficient `R = |B / A|^2`. -/
noncomputable def reflectionCoeff (A B : ℂ) : ℝ := ‖B / A‖ ^ 2

/-- Definitional equation for `reflectionCoeff`. -/
theorem reflectionCoeff_def (A B : ℂ) :
    reflectionCoeff A B = ‖B / A‖ ^ 2 := by rw [reflectionCoeff]

/-- Nonnegativity of `reflectionCoeff`. -/
theorem reflectionCoeff_nonneg (A B : ℂ) : 0 ≤ reflectionCoeff A B := by
  rw [reflectionCoeff_def]; positivity

/-- Transmission coefficient `T = |C / A|^2`. -/
noncomputable def transmissionCoeff (A C : ℂ) : ℝ := ‖C / A‖ ^ 2

/-- Definitional equation for `transmissionCoeff`. -/
theorem transmissionCoeff_def (A C : ℂ) :
    transmissionCoeff A C = ‖C / A‖ ^ 2 := by rw [transmissionCoeff]

/-- Nonnegativity of `transmissionCoeff`. -/
theorem transmissionCoeff_nonneg (A C : ℂ) : 0 ≤ transmissionCoeff A C := by
  rw [transmissionCoeff_def]; positivity

/-- Landauer electric conductance formula `G = (2 e^2 / h) T(E_F)`. -/
noncomputable def landauerConductance (e h T_F : ℝ) : ℝ := (2 * e ^ 2 / h) * T_F

/-- Definitional equation for `landauerConductance`. -/
theorem landauerConductance_def (e h T_F : ℝ) :
    landauerConductance e h T_F = (2 * e ^ 2 / h) * T_F := by rw [landauerConductance]

/-- Nonnegativity of `landauerConductance` for `h > 0` and `T_F ≥ 0`. -/
theorem landauerConductance_nonneg {e h T_F : ℝ} (hh : 0 < h) (hT : 0 ≤ T_F) :
    0 ≤ landauerConductance e h T_F := by
  rw [landauerConductance_def]
  exact mul_nonneg (div_nonneg (by positivity) hh.le) hT

/-- Upper bound `G ≤ 2 e^2 / h` when `h > 0` and `T_F ≤ 1`. -/
theorem landauerConductance_le_quantum {e h T_F : ℝ} (hh : 0 < h) (hT1 : T_F ≤ 1) :
    landauerConductance e h T_F ≤ 2 * e ^ 2 / h := by
  rw [landauerConductance_def]
  simpa using mul_le_mul_of_nonneg_left hT1 (div_nonneg (by positivity) hh.le)

/-- Time-dependent wave function `Psi(x, t) = exp (-i E t / hbar) * psi(x)`. -/
noncomputable def tdseWavefunction (ℏ : ℝ) (E : ℂ) (ψ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * E * (t : ℂ) / (ℏ : ℂ)) * ψ x

/-- Definitional equation for `tdseWavefunction`. -/
theorem tdseWavefunction_def (ℏ : ℝ) (E : ℂ) (ψ : ℝ → ℂ) :
    tdseWavefunction ℏ E ψ =
      fun x (t : ℝ) ↦ Complex.exp (-Complex.I * E * (t : ℂ) / (ℏ : ℂ)) * ψ x := by
  ext x t; rw [tdseWavefunction]

@[simp]
theorem tdseWavefunction_apply (ℏ : ℝ) (E : ℂ) (ψ : ℝ → ℂ) (x t : ℝ) :
    tdseWavefunction ℏ E ψ x t =
      Complex.exp (-Complex.I * E * (t : ℂ) / (ℏ : ℂ)) * ψ x := by rw [tdseWavefunction]

/-- Time derivative of `tdseWavefunction`. -/
theorem tdseWavefunction_hasDerivAt_t (ℏ : ℝ) (E : ℂ) (ψ : ℝ → ℂ) (x t : ℝ) :
    HasDerivAt (fun s ↦ tdseWavefunction ℏ E ψ x s)
      ((-Complex.I * E / (ℏ : ℂ)) * tdseWavefunction ℏ E ψ x t) t := by
  have h0 := (hasDerivAt_cexp_const_ofReal (-Complex.I * E / (ℏ : ℂ)) t).mul_const (ψ x)
  refine h0.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · rw [tdseWavefunction_apply]; congr 2; ring
  · rw [tdseWavefunction_apply, show (-Complex.I * E / (ℏ : ℂ)) * (t : ℂ) =
      -Complex.I * E * (t : ℂ) / (ℏ : ℂ) by ring]; ring

/-- Spatial derivative of `tdseWavefunction` from `HasDerivAt ψ (ψ' x) x`. -/
theorem tdseWavefunction_hasDerivAt_x {ℏ : ℝ} {E : ℂ} {ψ ψ' : ℝ → ℂ} {x : ℝ} (t : ℝ)
    (hψ : HasDerivAt ψ (ψ' x) x) :
    HasDerivAt (fun y ↦ tdseWavefunction ℏ E ψ y t) (tdseWavefunction ℏ E ψ' x t) x := by
  simpa [tdseWavefunction_apply] using
    hψ.const_mul (Complex.exp (-Complex.I * E * (t : ℂ) / (ℏ : ℂ)))

/-- Fixed-time slices of `tdseWavefunction` preserve `IsSchrodingerSolOn`. -/
theorem tdseWavefunction_isSchrodingerSolOn {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) (t : ℝ) :
    IsSchrodingerSolOn ℏ m V E (fun y ↦ tdseWavefunction ℏ E ψ y t)
      (fun y ↦ tdseWavefunction ℏ E ψ' y t) (fun y ↦ tdseWavefunction ℏ E ψ'' y t) S := by
  simpa only [tdseWavefunction_apply] using
    IsSchrodingerSolOn.const_mul (c := Complex.exp (-Complex.I * E * (t : ℂ) / (ℏ : ℂ))) h

/-- Algebraic time-dependent Schrödinger identity satisfied by `tdseWavefunction`. -/
theorem tdseWavefunction_solves_tdse {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (hℏ : ℏ ≠ 0)
    (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) {x : ℝ} (hx : x ∈ S) (t : ℝ) :
    Complex.I * (ℏ : ℂ) * ((-Complex.I * E / (ℏ : ℂ)) * tdseWavefunction ℏ E ψ x t) =
      -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * tdseWavefunction ℏ E ψ'' x t +
        (V x : ℂ) * tdseWavefunction ℏ E ψ x t := by
  have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [show Complex.I * (ℏ : ℂ) * ((-Complex.I * E / (ℏ : ℂ)) * tdseWavefunction ℏ E ψ x t) =
      -(Complex.I * Complex.I) * ((ℏ : ℂ) / (ℏ : ℂ)) * E *
        tdseWavefunction ℏ E ψ x t by ring, Complex.I_mul_I, div_self hℏc]
  simpa using ((tdseWavefunction_isSchrodingerSolOn h t).schrodinger_eq hx).symm

/-- Derivative-form time-dependent Schrödinger equation satisfied by `tdseWavefunction`. -/
theorem tdseWavefunction_deriv_solves_tdse {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (hℏ : ℏ ≠ 0)
    (h : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) {x : ℝ} (hx : x ∈ S) (t : ℝ) :
    Complex.I * (ℏ : ℂ) * deriv (fun s ↦ tdseWavefunction ℏ E ψ x s) t =
      -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) *
          deriv (fun y ↦ deriv (fun z ↦ tdseWavefunction ℏ E ψ z t) y) x +
        (V x : ℂ) * tdseWavefunction ℏ E ψ x t := by
  have hx1 : (fun y ↦ deriv (fun z ↦ tdseWavefunction ℏ E ψ z t) y) =ᶠ[𝓝 x]
      fun y ↦ tdseWavefunction ℏ E ψ' y t :=
    Eventually.of_forall fun y ↦ (tdseWavefunction_hasDerivAt_x t (h.hasDerivAt y)).deriv
  rw [(tdseWavefunction_hasDerivAt_t ℏ E ψ x t).deriv, hx1.deriv_eq,
    (tdseWavefunction_hasDerivAt_x t (h.hasDerivAt_deriv hx)).deriv]
  exact tdseWavefunction_solves_tdse hℏ h hx t

/-- Modulus of `tdseWavefunction` evolves exponentially as `exp (E.im * t / ℏ) * ‖ψ x‖`. -/
theorem norm_tdseWavefunction (ℏ : ℝ) (E : ℂ) (ψ : ℝ → ℂ) (x t : ℝ) :
    ‖tdseWavefunction ℏ E ψ x t‖ = Real.exp (E.im * t / ℏ) * ‖ψ x‖ := by
  rw [tdseWavefunction_apply, norm_mul, Complex.norm_exp, Complex.div_ofReal_re]
  simp [Complex.mul_re]

/-- When `E.im < 0`, `ℏ > 0`, and `ψ x ≠ 0`, `‖tdseWavefunction‖` is strictly decreasing in `t`. -/
theorem strictAnti_norm_tdseWavefunction {ℏ : ℝ} {E : ℂ} {ψ : ℝ → ℂ} {x : ℝ}
    (hℏ : 0 < ℏ) (hE : E.im < 0) (hψ : ψ x ≠ 0) :
    StrictAnti (fun t ↦ ‖tdseWavefunction ℏ E ψ x t‖) := fun _ _ ht ↦ by
  simp only [norm_tdseWavefunction]
  exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (mul_lt_mul_of_neg_left ht hE) hℏ)) (norm_pos_iff.mpr hψ)

/-- When `0 < E.im`, `ℏ > 0`, and `ψ x ≠ 0`, `‖tdseWavefunction‖` is strictly increasing in `t`. -/
theorem strictMono_norm_tdseWavefunction {ℏ : ℝ} {E : ℂ} {ψ : ℝ → ℂ} {x : ℝ}
    (hℏ : 0 < ℏ) (hE : 0 < E.im) (hψ : ψ x ≠ 0) :
    StrictMono (fun t ↦ ‖tdseWavefunction ℏ E ψ x t‖) := fun _ _ ht ↦ by
  simp only [norm_tdseWavefunction]
  exact mul_lt_mul_of_pos_right (Real.exp_lt_exp.mpr
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left ht hE) hℏ)) (norm_pos_iff.mpr hψ)

/-- When `E.im = 0`, `‖tdseWavefunction‖` is constant in time `t`. -/
theorem norm_tdseWavefunction_eq_of_im_eq_zero (ℏ : ℝ) {E : ℂ} (ψ : ℝ → ℂ) (x t : ℝ)
    (hE : E.im = 0) : ‖tdseWavefunction ℏ E ψ x t‖ = ‖ψ x‖ := by
  rw [norm_tdseWavefunction, hE, zero_mul, zero_div, Real.exp_zero, one_mul]

/-! ## Exterior verification and flux conservation -/

private theorem lt_or_gt_of_lt_abs {ℓ x : ℝ} (hx : ℓ < |x|) : x < -ℓ ∨ ℓ < x :=
  (lt_abs.mp hx).elim Or.inr fun h ↦ Or.inl (by linarith)

/-- Outside `[-ℓ, ℓ]`, any `HasScatteringBC` wavefunction solves the free Schrödinger equation. -/
theorem hasScatteringBC_exterior_schrodinger_eq (ℏ : ℝ) {m : ℝ} (hm : m ≠ 0) {V : ℝ → ℝ} {ℓ : ℝ}
    {k A B C : ℂ} {ψ : ℝ → ℂ} (hV : IsCompactlySupportedPotential V ℓ)
    (hbc : HasScatteringBC ψ ℓ k A B C) {x : ℝ} (hx : ℓ < |x|) :
    -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) * deriv (deriv ψ) x + (V x : ℂ) * ψ x =
      dispersionEnergy ℏ m k * ψ x := by
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  have h2 : deriv (deriv ψ) x = -(k ^ 2) * ψ x := (lt_or_gt_of_lt_abs hx).elim
    (fun h ↦ (hasScatteringBC_hasDerivAt_deriv_left hbc h).deriv)
    (fun h ↦ (hasScatteringBC_hasDerivAt_deriv_right hbc h).deriv)
  rw [hV x hx, h2, dispersionEnergy_def]
  simp only [Complex.ofReal_zero, zero_mul, add_zero]
  field_simp [hmc]

/-- Exterior `IsSchrodingerSolOn` form of a differentiable `HasScatteringBC` wavefunction. -/
theorem hasScatteringBC_exterior_isSchrodingerSolOn (ℏ : ℝ) {m : ℝ} (hm : m ≠ 0) {V : ℝ → ℝ}
    {ℓ : ℝ} {k A B C : ℂ} {ψ ψ' : ℝ → ℂ} (hV : IsCompactlySupportedPotential V ℓ)
    (hbc : HasScatteringBC ψ ℓ k A B C) (hψ' : ∀ x, HasDerivAt ψ (ψ' x) x) :
    IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m k) ψ ψ'
      (fun x ↦ -(k ^ 2) * ψ x) {x | ℓ < |x|} := by
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm
  refine ⟨hψ', fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show ψ' = deriv ψ from funext fun y ↦ (hψ' y).deriv.symm]
    exact (lt_or_gt_of_lt_abs hx).elim (hasScatteringBC_hasDerivAt_deriv_left hbc)
      (hasScatteringBC_hasDerivAt_deriv_right hbc)
  · rw [hV x hx, dispersionEnergy_def]
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    field_simp [hmc]

/-- Quantum probability current `(star (psi x) * psi'(x)).im` (proportional to Wronskian). -/
noncomputable def probCurrent (ψ ψ' : ℝ → ℂ) (x : ℝ) : ℝ := (star (ψ x) * ψ' x).im

/-- Definitional equation for `probCurrent`. -/
theorem probCurrent_def (ψ ψ' : ℝ → ℂ) :
    probCurrent ψ ψ' = fun x ↦ (star (ψ x) * ψ' x).im := by ext x; rw [probCurrent]

@[simp]
theorem probCurrent_apply (ψ ψ' : ℝ → ℂ) (x : ℝ) :
    probCurrent ψ ψ' x = (star (ψ x) * ψ' x).im := by rw [probCurrent]

/-- Spatial derivative of `probCurrent` vanishes at every point where `E` is real. -/
theorem hasDerivAt_probCurrent_eq_zero {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hE : E.im = 0)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) {x : ℝ} (hx : x ∈ S) :
    HasDerivAt (probCurrent ψ ψ') 0 x := by
  have hd := (hsol.hasDerivAt x).star.mul (hsol.hasDerivAt_deriv hx)
  have him : HasDerivAt (probCurrent ψ ψ')
      (Complex.imCLM (star (ψ' x) * ψ' x + star (ψ x) * ψ'' x)) x := by
    rw [probCurrent_def]; exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hd
  refine him.congr_deriv ?_
  have hc : ((ℏ ^ 2 / (2 * m) : ℝ)) ≠ 0 := by positivity
  have h1 : (star (ψ' x) * ψ' x).im = 0 := by
    simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hmul : (((ℏ ^ 2 / (2 * m) : ℝ) : ℂ)) * ψ'' x = ((V x : ℂ) - E) * ψ x := by
    push_cast; linear_combination -(hsol.schrodinger_eq hx)
  have him2 : (ℏ ^ 2 / (2 * m)) * (star (ψ x) * ψ'' x).im = 0 := by
    rw [← Complex.im_ofReal_mul, show ((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * (star (ψ x) * ψ'' x) =
        star (ψ x) * (((ℏ ^ 2 / (2 * m) : ℝ) : ℂ) * ψ'' x) by ring, hmul,
      show star (ψ x) * (((V x : ℂ) - E) * ψ x) =
        ((V x : ℂ) - E) * (star (ψ x) * ψ x) by ring, Complex.mul_im]
    have hsub : ((V x : ℂ) - E).im = 0 := by simp [hE]
    have him0 : (star (ψ x) * ψ x).im = 0 := by
      simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [hsub, him0]; ring
  rw [Complex.imCLM_apply, Complex.add_im, h1, (mul_eq_zero.mp him2).resolve_left hc, zero_add]

private lemma isConst_of_hasDerivAt_zero_Icc {f : ℝ → ℝ} {a b : ℝ}
    (hcont : ContinuousOn f (Icc a b)) (hdiff : ∀ x ∈ Ioo a b, HasDerivAt f 0 x) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, f x = f y := by
  suffices hlt : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → f x = f y from
    fun x hx y hy ↦ (lt_trichotomy x y).elim (hlt x hx y hy)
      (fun h ↦ h.elim (fun r ↦ r ▸ rfl) fun h2 ↦ (hlt y hy x hx h2).symm)
  intro x hx y hy hxy
  obtain ⟨_, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hxy
    (hcont.mono fun _ hz ↦ ⟨hx.1.trans hz.1, hz.2.trans hy.2⟩)
    (fun z hz ↦ hdiff z ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩)
  rcases div_eq_zero_iff.mp hc.symm with hnum | _
  · exact (sub_eq_zero.mp hnum).symm
  · linarith

/-- Constancy of `probCurrent` on any open interval `(a, b) ⊆ S` for real energy `E`. -/
theorem probCurrent_eq_on_Ioo {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} {a b : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hE : E.im = 0) (hab : Ioo a b ⊆ S)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) :
    ∀ x ∈ Ioo a b, ∀ y ∈ Ioo a b, probCurrent ψ ψ' x = probCurrent ψ ψ' y := fun x hx y hy ↦ by
  have hdiff : ∀ z ∈ Ioo a b, HasDerivAt (probCurrent ψ ψ') 0 z :=
    fun z hz ↦ hasDerivAt_probCurrent_eq_zero hℏ hm hE hsol (hab hz)
  have hsub : Icc (min x y) (max x y) ⊆ Ioo a b := fun _ hz ↦
    ⟨(lt_min hx.1 hy.1).trans_le hz.1, hz.2.trans_lt (max_lt hx.2 hy.2)⟩
  exact isConst_of_hasDerivAt_zero_Icc
    (ContinuousOn.mono (fun _ hz ↦ (hdiff _ hz).continuousAt.continuousWithinAt) hsub)
    (fun _ hz ↦ hdiff _ (hsub (Ioo_subset_Icc_self hz)))
    x ⟨min_le_left _ _, le_max_left _ _⟩ y ⟨min_le_right _ _, le_max_right _ _⟩

/-- Constancy of `probCurrent` on a closed interval `[a, b]` when `ψ'` is continuous on `[a, b]`. -/
theorem probCurrent_eq_on_Icc {ℏ m : ℝ} {V : ℝ → ℝ} {E : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} {S : Set ℝ} {a b : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hE : E.im = 0) (hab : Ioo a b ⊆ S)
    (hsol : IsSchrodingerSolOn ℏ m V E ψ ψ' ψ'' S) (hcont : ContinuousOn ψ' (Icc a b)) :
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, probCurrent ψ ψ' x = probCurrent ψ ψ' y :=
  isConst_of_hasDerivAt_zero_Icc
    (Complex.continuous_im.comp_continuousOn
      ((ContinuousOn.star hsol.continuous.continuousOn).mul hcont))
    (fun _ hz ↦ hasDerivAt_probCurrent_eq_zero hℏ hm hE hsol (hab hz))

private lemma probCurrent_cexp_term (C a : ℂ) (x : ℝ) :
    (star (C * Complex.exp (a * (x : ℂ))) * (a * (C * Complex.exp (a * (x : ℂ))))).im =
      a.im * ‖C‖ ^ 2 * Real.exp (2 * a.re * x) := by
  set w := C * Complex.exp (a * (x : ℂ))
  have hw : ‖w‖ = ‖C‖ * Real.exp (a.re * x) := by
    rw [norm_mul, Complex.norm_exp, show (a * (x : ℂ)).re = a.re * x by simp [Complex.mul_re]]
  rw [show star w * (a * w) = (star w * w) * a by ring, Complex.star_def, Complex.conj_mul',
    ← Complex.ofReal_pow, Complex.im_ofReal_mul, hw, mul_pow, ← Real.exp_nat_mul]
  push_cast; rw [← mul_assoc]; ring

/-- Right-lead probability current of a Siegert wavefunction for `ℓ ≤ x`. -/
theorem probCurrent_siegert_right {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : ℓ ≤ x) :
    probCurrent ψ ψ' x = k.re * ‖C‖ ^ 2 * Real.exp (-2 * k.im * x) := by
  rw [probCurrent_apply, hasSiegertBC_right hsieg hx,
    hasSiegertBC_deriv_eq_right hsieg hψ' hx,
    show C * (Complex.I * k) * Complex.exp (Complex.I * k * (x : ℂ)) =
      (Complex.I * k) * (C * Complex.exp (Complex.I * k * (x : ℂ))) by ring,
    probCurrent_cexp_term]
  simp [Complex.mul_re, Complex.mul_im]

/-- Left-lead probability current of a Siegert wavefunction for `x ≤ -ℓ`. -/
theorem probCurrent_siegert_left {ψ ψ' : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hsieg : HasSiegertBC ψ ℓ k B C) (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : x ≤ -ℓ) :
    probCurrent ψ ψ' x = -k.re * ‖B‖ ^ 2 * Real.exp (2 * k.im * x) := by
  rw [probCurrent_apply, hasSiegertBC_left hsieg hx,
    hasSiegertBC_deriv_eq_left hsieg hψ' hx,
    show -B * (Complex.I * k) * Complex.exp (-Complex.I * k * (x : ℂ)) =
      (-Complex.I * k) * (B * Complex.exp (-Complex.I * k * (x : ℂ))) by ring,
    probCurrent_cexp_term]
  simp [Complex.mul_re, Complex.mul_im]

private lemma probCurrent_scattering_left {ψ ψ' : ℝ → ℂ} {ℓ k : ℝ} {A B C : ℂ}
    (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C)
    (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : x ≤ -ℓ) :
    probCurrent ψ ψ' x = k * (‖A‖ ^ 2 - ‖B‖ ^ 2) := by
  rw [probCurrent_apply, hbc.1 x hx, hasScatteringBC_deriv_eq_left hbc hψ' hx]
  set u := A * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))
  set v := B * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ))
  have hu2 : star u * u = ((‖A‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', show u = A * Complex.exp (((k * x : ℝ) : ℂ) *
      Complex.I) by simp only [u]; congr 2; push_cast; ring, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_pow]
  have hv2 : star v * v = ((‖B‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', show v = B * Complex.exp (((-(k * x) : ℝ) : ℂ) *
      Complex.I) by simp only [v]; congr 2; push_cast; ring, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_pow]
  have hcross : star v * u - star u * v = (((2 * (star v * u).im : ℝ) : ℂ) * Complex.I) := by
    rw [show star u * v = conj (star v * u) by simp [mul_comm], Complex.sub_conj]
  have hsplit : star (u + v) * (Complex.I * (k : ℂ) * (u - v)) =
      ((-(2 * k * (star v * u).im) : ℝ) : ℂ) +
        ((k * (‖A‖ ^ 2 - ‖B‖ ^ 2) : ℝ) : ℂ) * Complex.I := by
    calc star (u + v) * (Complex.I * (k : ℂ) * (u - v))
        = Complex.I * (k : ℂ) * ((star u * u - star v * v) + (star v * u - star u * v)) := by
          simp only [star_add]; ring
      _ = Complex.I * (k : ℂ) * ((((‖A‖ ^ 2 : ℝ) : ℂ) - ((‖B‖ ^ 2 : ℝ) : ℂ)) +
          ((2 * (star v * u).im : ℝ) : ℂ) * Complex.I) := by rw [hu2, hv2, hcross]
      _ = _ := by
          push_cast; linear_combination (2 * (k : ℂ) * ((star v * u).im : ℂ)) * Complex.I_sq
  rw [show A * (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) -
      B * (Complex.I * (k : ℂ)) * Complex.exp (-Complex.I * (k : ℂ) * (x : ℂ)) =
    Complex.I * (k : ℂ) * (u - v) by simp only [u, v]; ring, hsplit]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_add]

private lemma probCurrent_scattering_right {ψ ψ' : ℝ → ℂ} {ℓ k : ℝ} {A B C : ℂ}
    (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C)
    (hψ' : ∀ y, HasDerivAt ψ (ψ' y) y) {x : ℝ} (hx : ℓ ≤ x) :
    probCurrent ψ ψ' x = k * ‖C‖ ^ 2 := by
  rw [probCurrent_apply, hbc.2 x hx, hasScatteringBC_deriv_eq_right hbc hψ' hx,
    show C * (Complex.I * (k : ℂ)) * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) =
      (Complex.I * (k : ℂ)) * (C * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))) by ring,
    probCurrent_cexp_term]
  simp [Complex.mul_re, Complex.mul_im]

/-- Flux conservation `|A|^2 = |B|^2 + |C|^2` for real nonzero `k` across `[-ℓ, ℓ]`. -/
theorem scattering_flux_conservation {ℏ m ℓ k : ℝ} {V : ℝ → ℝ} {A B C : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ) (hk : k ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m (k : ℂ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hcont : ContinuousOn ψ' (Icc (-ℓ) ℓ)) (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C) :
    ‖A‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2 := by
  have hE : (dispersionEnergy ℏ m (k : ℂ)).im = 0 := by
    rw [dispersionEnergy_ofReal, Complex.ofReal_im]
  have hIoo : Ioo (-ℓ) ℓ ⊆ ({-ℓ, ℓ}ᶜ : Set ℝ) := fun x hx hmem ↦ by
    rcases hmem with rfl | rfl <;> linarith [hx.1, hx.2]
  have hJ := probCurrent_eq_on_Icc hℏ hm hE hIoo hsol hcont
    (-ℓ) ⟨le_rfl, by linarith⟩ ℓ ⟨by linarith, le_rfl⟩
  rw [probCurrent_scattering_left hbc hsol.1 le_rfl,
    probCurrent_scattering_right hbc hsol.1 le_rfl] at hJ
  linarith [mul_left_cancel₀ hk hJ]

/-- Unit sum and `[0, 1]` bounds for reflection and transmission coefficients from flux balance. -/
theorem reflectionCoeff_add_transmissionCoeff_eq_one_of_flux {A B C : ℂ} (hA : A ≠ 0)
    (hflux : ‖A‖ ^ 2 = ‖B‖ ^ 2 + ‖C‖ ^ 2) :
    reflectionCoeff A B + transmissionCoeff A C = 1 ∧
      0 ≤ reflectionCoeff A B ∧ reflectionCoeff A B ≤ 1 ∧
      0 ≤ transmissionCoeff A C ∧ transmissionCoeff A C ≤ 1 := by
  have hsum : reflectionCoeff A B + transmissionCoeff A C = 1 := by
    rw [reflectionCoeff_def, transmissionCoeff_def, norm_div, norm_div, div_pow, div_pow,
      ← add_div, ← hflux, div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hA))]
  exact ⟨hsum, reflectionCoeff_nonneg A B, by linarith [transmissionCoeff_nonneg A C],
    transmissionCoeff_nonneg A C, by linarith [reflectionCoeff_nonneg A B]⟩

/-- Conservation `R + T = 1` and `[0, 1]` bounds for 1D scattering eigenstates. -/
theorem reflectionCoeff_add_transmissionCoeff_eq_one {ℏ m ℓ k : ℝ} {V : ℝ → ℝ}
    {A B C : ℂ} {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hk : k ≠ 0) (hA : A ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m (k : ℂ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hcont : ContinuousOn ψ' (Icc (-ℓ) ℓ)) (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C) :
    reflectionCoeff A B + transmissionCoeff A C = 1 ∧
      0 ≤ reflectionCoeff A B ∧ reflectionCoeff A B ≤ 1 ∧
      0 ≤ transmissionCoeff A C ∧ transmissionCoeff A C ≤ 1 :=
  reflectionCoeff_add_transmissionCoeff_eq_one_of_flux hA
    (scattering_flux_conservation hℏ hm hℓ hk hsol hcont hbc)

/-- Landauer conductance expressed via `1 - R` for `h > 0` using flux conservation. -/
theorem landauerConductance_eq_quantum_sub_reflection {e h ℏ m ℓ k : ℝ} {V : ℝ → ℝ}
    {A B C : ℂ} {ψ ψ' ψ'' : ℝ → ℂ} (hh : 0 < h) (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ)
    (hk : k ≠ 0) (hA : A ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m (k : ℂ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hcont : ContinuousOn ψ' (Icc (-ℓ) ℓ)) (hbc : HasScatteringBC ψ ℓ (k : ℂ) A B C) :
    landauerConductance e h (transmissionCoeff A C) =
      (2 * e ^ 2 / h) * (1 - reflectionCoeff A B) := by
  have hRT := (reflectionCoeff_add_transmissionCoeff_eq_one hℏ hm hℓ hk hA hsol hcont hbc).1
  rw [landauerConductance_def, div_mul_eq_mul_div, div_mul_eq_mul_div, div_left_inj₀ hh.ne']
  linear_combination 2 * e ^ 2 * hRT

/-- Absence of nontrivial Siegert eigenstates at nonzero real wave numbers `k`. -/
theorem no_nontrivial_real_siegert_eigenstate {ℏ m ℓ k : ℝ} {V : ℝ → ℝ} {B C : ℂ}
    {ψ ψ' ψ'' : ℝ → ℂ} (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ) (hk : k ≠ 0)
    (hsol : IsSchrodingerSolOn ℏ m V (dispersionEnergy ℏ m (k : ℂ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ))
    (hcont : ContinuousOn ψ' (Icc (-ℓ) ℓ)) (hsieg : HasSiegertBC ψ ℓ (k : ℂ) B C) :
    B = 0 ∧ C = 0 := by
  have hflux := scattering_flux_conservation hℏ hm hℓ hk hsol hcont
    ((hasSiegertBC_def ψ ℓ (k : ℂ) B C).mp hsieg)
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hflux
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖B‖, sq_nonneg ‖C‖])),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖B‖, sq_nonneg ‖C‖]))⟩

/-! ## Complex `k`-plane and `E`-plane Riemann sheet classification -/

/-- Energy of a bound state `k = i κ` (`κ > 0`) is strictly negative and real. -/
theorem boundState_energy_neg {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hκ : 0 < κ) :
    (dispersionEnergy ℏ m (Complex.I * κ)).im = 0 ∧
      (dispersionEnergy ℏ m (Complex.I * κ)).re < 0 := by
  simp only [dispersionEnergy_I_mul, Complex.ofReal_im, Complex.ofReal_re, true_and]
  have : 0 < ℏ ^ 2 * κ ^ 2 / (2 * m) := by positivity
  linarith

/-- Energy of an anti-bound state `k = i κ` (`κ < 0`) is strictly negative and real. -/
theorem antiBoundState_energy_neg {ℏ m κ : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) (hκ : κ < 0) :
    (dispersionEnergy ℏ m (Complex.I * κ)).im = 0 ∧
      (dispersionEnergy ℏ m (Complex.I * κ)).re < 0 := by
  simp only [dispersionEnergy_I_mul, Complex.ofReal_im, Complex.ofReal_re, true_and]
  have : 0 < ℏ ^ 2 * κ ^ 2 / (2 * m) :=
    div_pos (mul_pos (sq_pos_of_pos hℏ) (sq_pos_of_ne_zero hκ.ne)) (by positivity)
  linarith

/-- Modulus of a Siegert wavefunction on the right lead `ℓ ≤ x`. -/
theorem norm_of_hasSiegertBC_right {ψ : ℝ → ℂ} {ℓ x : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) (hx : ℓ ≤ x) : ‖ψ x‖ = ‖C‖ * Real.exp (-k.im * x) := by
  rw [hasSiegertBC_right h hx, norm_mul, Complex.norm_exp,
    show (Complex.I * k * (x : ℂ)).re = -k.im * x by simp [Complex.mul_re]]

/-- Modulus of a Siegert wavefunction on the left lead `x ≤ -ℓ`. -/
theorem norm_of_hasSiegertBC_left {ψ : ℝ → ℂ} {ℓ x : ℝ} {k B C : ℂ}
    (h : HasSiegertBC ψ ℓ k B C) (hx : x ≤ -ℓ) : ‖ψ x‖ = ‖B‖ * Real.exp (k.im * x) := by
  rw [hasSiegertBC_left h hx, norm_mul, Complex.norm_exp,
    show (-Complex.I * k * (x : ℂ)).re = k.im * x by simp [Complex.mul_re]]

/-- Exponential decay bound for a bound-state Siegert wavefunction when `ℓ ≤ |x|`. -/
theorem boundState_norm_le {ψ : ℝ → ℂ} {ℓ κ x : ℝ} {B C : ℂ}
    (h : HasSiegertBC ψ ℓ (Complex.I * κ) B C) (hx : ℓ ≤ |x|) :
    ‖ψ x‖ ≤ max ‖B‖ ‖C‖ * Real.exp (-κ * |x|) := by
  have him : (Complex.I * (κ : ℂ)).im = κ := by simp
  rcases le_or_gt 0 x with hx0 | hx0
  · rw [norm_of_hasSiegertBC_right h (by simpa [abs_of_nonneg hx0] using hx),
      abs_of_nonneg hx0, him]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le
  · have hx' : ℓ ≤ -x := by simpa [abs_of_neg hx0] using hx
    rw [norm_of_hasSiegertBC_left h (by linarith), abs_of_neg hx0, him,
      show -κ * -x = κ * x by ring]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le

/-- A bound-state Siegert wavefunction (`κ > 0`) continuous on `[-ℓ, ℓ]` is square-integrable. -/
theorem boundState_sq_norm_integrable {ψ : ℝ → ℂ} {ℓ κ : ℝ} {B C : ℂ}
    (hκ : 0 < κ) (h : HasSiegertBC ψ ℓ (Complex.I * κ) B C)
    (hcont : ContinuousOn ψ (Icc (-ℓ) ℓ)) : Integrable (fun x : ℝ ↦ ‖ψ x‖ ^ 2) := by
  have him : (Complex.I * (κ : ℂ)).im = κ := by simp
  have hR : IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ ^ 2) (Ioi (max ℓ 0)) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (by linarith : -2 * κ < 0)
      (max ℓ 0)).const_mul (‖C‖ ^ 2)) (fun x hx ↦ ?_) measurableSet_Ioi
    rw [norm_of_hasSiegertBC_right h ((le_max_left ℓ 0).trans (mem_Ioi.mp hx).le), him,
      mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hL : IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ ^ 2) (Iic (-max ℓ 0)) := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic (by linarith : 0 < 2 * κ)
      (-max ℓ 0)).const_mul (‖B‖ ^ 2)) (fun x hx ↦ ?_) measurableSet_Iic
    rw [norm_of_hasSiegertBC_left h ((mem_Iic.mp hx).trans (neg_le_neg (le_max_left ℓ 0))),
      him, mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hMid : IntegrableOn (fun x : ℝ ↦ ‖ψ x‖ ^ 2) (Icc (-max ℓ 0) (max ℓ 0)) := by
    rcases le_or_gt 0 ℓ with hℓ | hℓ
    · rw [max_eq_left hℓ]; exact (hcont.norm.pow 2).integrableOn_Icc
    · rw [max_eq_right hℓ.le, neg_zero, Icc_self]
      exact integrableOn_singleton (by simp) (by simp)
  rw [← integrableOn_univ, show (univ : Set ℝ) =
      Iic (-max ℓ 0) ∪ (Icc (-max ℓ 0) (max ℓ 0) ∪ Ioi (max ℓ 0)) by
    ext x; simp only [mem_univ, mem_union, mem_Iic, mem_Icc, mem_Ioi, true_iff]
    exact (le_total x (-max ℓ 0)).elim Or.inl fun h1 ↦
      (le_or_gt x (max ℓ 0)).elim (fun h2 ↦ Or.inr (Or.inl ⟨h1, h2⟩)) (Or.inr ∘ Or.inr)]
  exact hL.union (hMid.union hR)

/-- Lower-half-plane Siegert states with `C ≠ 0` diverge in norm as `x → +∞`. -/
theorem siegert_tendsto_atTop {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hk : k.im < 0) (h : HasSiegertBC ψ ℓ k B C) (hC : C ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖ψ x‖) atTop atTop :=
  Tendsto.congr' ((eventually_ge_atTop ℓ).mono fun _ hx ↦ (norm_of_hasSiegertBC_right h hx).symm)
    ((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop (by linarith)
      tendsto_id)).const_mul_atTop (norm_pos_iff.mpr hC))

/-- Lower-half-plane Siegert states with `B ≠ 0` diverge in norm as `x → -∞`. -/
theorem siegert_tendsto_atBot {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hk : k.im < 0) (h : HasSiegertBC ψ ℓ k B C) (hB : B ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖ψ x‖) atBot atTop :=
  Tendsto.congr'
    ((eventually_le_atBot (-ℓ)).mono fun _ hx ↦ (norm_of_hasSiegertBC_left h hx).symm)
    ((Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atBot_of_neg hk
      tendsto_id)).const_mul_atTop (norm_pos_iff.mpr hB))

/-- Anti-bound Siegert states (`κ < 0`) with `C ≠ 0` diverge in norm as `x → +∞`. -/
theorem antiBoundState_tendsto_atTop {ψ : ℝ → ℂ} {ℓ κ : ℝ} {B C : ℂ}
    (hκ : κ < 0) (h : HasSiegertBC ψ ℓ (Complex.I * κ) B C) (hC : C ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖ψ x‖) atTop atTop := siegert_tendsto_atTop (by simpa using hκ) h hC

/-- Anti-bound Siegert states (`κ < 0`) with `B ≠ 0` diverge in norm as `x → -∞`. -/
theorem antiBoundState_tendsto_atBot {ψ : ℝ → ℂ} {ℓ κ : ℝ} {B C : ℂ}
    (hκ : κ < 0) (h : HasSiegertBC ψ ℓ (Complex.I * κ) B C) (hB : B ≠ 0) :
    Tendsto (fun x : ℝ ↦ ‖ψ x‖) atBot atTop := siegert_tendsto_atBot (by simpa using hκ) h hB

/-- Fourth-quadrant wave numbers (`0 < k.re`, `k.im < 0`) have negative imaginary energy. -/
theorem resonantState_energy_im_neg {ℏ m : ℝ} {k : ℂ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hre : 0 < k.re) (him : k.im < 0) : (dispersionEnergy ℏ m k).im < 0 := by
  rw [im_dispersionEnergy]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) him) hm

/-- Third-quadrant wave numbers (`k.re < 0`, `k.im < 0`) have positive imaginary energy. -/
theorem antiResonantState_energy_im_pos {ℏ m : ℝ} {k : ℂ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hre : k.re < 0) (him : k.im < 0) : 0 < (dispersionEnergy ℏ m k).im := by
  rw [im_dispersionEnergy, mul_assoc]
  exact div_pos (mul_pos (sq_pos_of_pos hℏ) (mul_pos_of_neg_of_neg hre him)) hm

/-- Nontrivial lower-half-plane Siegert states diverge spatially in at least one lead direction. -/
theorem siegert_spatial_divergence_of_im_neg {ψ : ℝ → ℂ} {ℓ : ℝ} {k B C : ℂ}
    (hk : k.im < 0) (h : HasSiegertBC ψ ℓ k B C) (hne : 0 < ‖B‖ + ‖C‖) :
    Tendsto (fun x : ℝ ↦ ‖ψ x‖) atTop atTop ∨ Tendsto (fun x : ℝ ↦ ‖ψ x‖) atBot atTop :=
  (em (C ≠ 0)).elim (fun hC ↦ Or.inl (siegert_tendsto_atTop hk h hC))
    fun hC ↦ Or.inr (siegert_tendsto_atBot hk h fun hB0 ↦ by simp [hB0, not_not.mp hC] at hne)

private lemma sq_mem_slitPlane_of_im_ne_zero {k : ℂ} (hk : k.im ≠ 0) :
    k ^ 2 ∈ {E : ℂ | ¬ (0 ≤ E.re ∧ E.im = 0)} := by
  rintro ⟨hre, him⟩
  have him' : k.re * k.im = 0 := by
    have h : (k ^ 2).im = 0 := him; rw [sq, Complex.mul_im] at h; linarith
  have hre0 : k.re = 0 := (mul_eq_zero.mp him').resolve_right hk
  have hre' : k.re ^ 2 - k.im ^ 2 = (k ^ 2).re := by simp [sq, Complex.mul_re]
  rw [hre0] at hre'; linarith [sq_pos_of_ne_zero hk]

private lemma sq_inj_of_im_mul_pos {k₁ k₂ : ℂ} (him : 0 < k₁.im * k₂.im) (heq : k₁ ^ 2 = k₂ ^ 2) :
    k₁ = k₂ := by
  rcases mul_eq_zero.mp (by linear_combination heq : (k₁ - k₂) * (k₁ + k₂) = 0) with h | h
  · exact sub_eq_zero.mp h
  · exfalso; rw [eq_neg_of_add_eq_zero_left h, Complex.neg_im] at him
    nlinarith [sq_nonneg k₂.im]

private lemma exists_sqrt_im_pos {E : ℂ} (hE : ¬ (0 ≤ E.re ∧ E.im = 0)) :
    ∃ k : ℂ, 0 < k.im ∧ k ^ 2 = E := by
  let r : ℝ := Real.sqrt (E.re ^ 2 + E.im ^ 2)
  have hr_sq : r ^ 2 = E.re ^ 2 + E.im ^ 2 := Real.sq_sqrt (by positivity)
  have hdiff_pos : 0 < r - E.re := by
    by_contra hle; push Not at hle
    have h1 : E.re ^ 2 ≤ r ^ 2 := by linarith [sq_nonneg E.im]
    have h2 : r ^ 2 ≤ E.re ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    exact hE ⟨(Real.sqrt_nonneg _).trans (by linarith), by nlinarith⟩
  let b : ℝ := Real.sqrt ((r - E.re) / 2)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb_sq : b ^ 2 = (r - E.re) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨⟨E.im / (2 * b), b⟩, hb_pos, Complex.ext ?_ ?_⟩
  · simp only [sq, Complex.mul_re]
    have h4b : 4 * b ^ 2 ≠ 0 := by positivity
    have hdiff : r - E.re ≠ 0 := hdiff_pos.ne'
    calc (E.im / (2 * b)) * (E.im / (2 * b)) - b * b
        = (r ^ 2 - E.re ^ 2) / (2 * (r - E.re)) - (r - E.re) / 2 := by
          rw [show (E.im / (2 * b)) * (E.im / (2 * b)) - b * b = E.im ^ 2 / (4 * b ^ 2) - b ^ 2 by
            ring, hb_sq, hr_sq]; ring
      _ = E.re := by
          rw [show r ^ 2 - E.re ^ 2 = (r - E.re) * (r + E.re) by ring]; field_simp; ring
  · simp only [sq, Complex.mul_im]; field_simp [hb_pos.ne']; ring

/-- Squaring maps the open upper half-plane bijectively onto the cut complex plane. -/
theorem sq_bijOn_upperHalfPlane :
    Set.BijOn (fun k : ℂ ↦ k ^ 2) {k : ℂ | 0 < k.im} {E : ℂ | ¬ (0 ≤ E.re ∧ E.im = 0)} :=
  ⟨fun _ hk ↦ sq_mem_slitPlane_of_im_ne_zero (ne_of_gt hk),
    fun _ hk₁ _ hk₂ heq ↦ sq_inj_of_im_mul_pos (mul_pos hk₁ hk₂) heq,
    fun _ hE ↦ let ⟨k, hk, hsq⟩ := exists_sqrt_im_pos hE; ⟨k, hk, hsq⟩⟩

/-- Squaring maps the open lower half-plane bijectively onto the cut complex plane. -/
theorem sq_bijOn_lowerHalfPlane :
    Set.BijOn (fun k : ℂ ↦ k ^ 2) {k : ℂ | k.im < 0} {E : ℂ | ¬ (0 ≤ E.re ∧ E.im = 0)} :=
  ⟨fun _ hk ↦ sq_mem_slitPlane_of_im_ne_zero (ne_of_lt hk),
    fun _ hk₁ _ hk₂ heq ↦ sq_inj_of_im_mul_pos (mul_pos_of_neg_of_neg hk₁ hk₂) heq,
    fun _ hE ↦ let ⟨k, hk, hsq⟩ := exists_sqrt_im_pos hE
      ⟨-k, by change (-k).im < 0; simpa using hk, by ring_nf; exact hsq⟩⟩

private lemma dispersionEnergy_scale_bij {ℏ m : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m)
    {U V : Set ℂ} (hsq : Set.BijOn (fun k : ℂ ↦ k ^ 2) U V)
    (hV : ∀ z : ℂ, ∀ c : ℝ, 0 < c → (z ∈ V ↔ ((c : ℂ) * z) ∈ V)) :
    Set.BijOn (dispersionEnergy ℏ m) U V := by
  set c : ℝ := ℏ ^ 2 / (2 * m); have hc : 0 < c := by positivity
  refine ⟨fun _ hk ↦ ?_, fun _ hk₁ _ hk₂ heq ↦ ?_, fun E hE ↦ ?_⟩
  · rw [dispersionEnergy_eq_ofReal_mul]; exact (hV _ c hc).mp (hsq.mapsTo hk)
  · apply hsq.injOn hk₁ hk₂
    rw [dispersionEnergy_eq_ofReal_mul, dispersionEnergy_eq_ofReal_mul] at heq
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') heq
  · obtain ⟨k, hkU, hk⟩ := hsq.surjOn ((hV E c⁻¹ (inv_pos.mpr hc)).mp hE)
    dsimp only at hk; refine ⟨k, hkU, ?_⟩
    rw [dispersionEnergy_eq_ofReal_mul, hk, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_mul]

/-- Dispersion energy maps the upper half `k`-plane bijectively onto the first energy sheet. -/
theorem dispersionEnergy_bijOn_upperHalfPlane {ℏ m : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) :
    Set.BijOn (dispersionEnergy ℏ m) {k : ℂ | 0 < k.im} {E : ℂ | ¬ (0 ≤ E.re ∧ E.im = 0)} :=
  dispersionEnergy_scale_bij hℏ hm sq_bijOn_upperHalfPlane fun _ _ hc ↦ by
    simp only [mem_ofPred_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_nonneg_iff_of_pos_left hc, mul_eq_zero, hc.ne', false_or]

/-- Dispersion energy maps the lower half `k`-plane bijectively onto the second energy sheet. -/
theorem dispersionEnergy_bijOn_lowerHalfPlane {ℏ m : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) :
    Set.BijOn (dispersionEnergy ℏ m) {k : ℂ | k.im < 0} {E : ℂ | ¬ (0 ≤ E.re ∧ E.im = 0)} :=
  dispersionEnergy_scale_bij hℏ hm sq_bijOn_lowerHalfPlane fun _ _ hc ↦ by
    simp only [mem_ofPred_eq, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      mul_nonneg_iff_of_pos_left hc, mul_eq_zero, hc.ne', false_or]

/-- Dispersion energy maps the fourth `k`-quadrant bijectively onto `{E | E.im < 0}`. -/
theorem dispersionEnergy_bijOn_fourthQuad {ℏ m : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) :
    Set.BijOn (dispersionEnergy ℏ m) {k : ℂ | 0 < k.re ∧ k.im < 0} {E : ℂ | E.im < 0} := by
  refine ⟨fun _ hk ↦ resonantState_energy_im_neg hℏ hm hk.1 hk.2,
    fun _ hk₁ _ hk₂ heq ↦ (dispersionEnergy_bijOn_lowerHalfPlane hℏ hm).injOn hk₁.2 hk₂.2 heq,
    fun E hE ↦ ?_⟩
  obtain ⟨k, hk_im, hkE⟩ := (dispersionEnergy_bijOn_lowerHalfPlane hℏ hm).surjOn (fun h ↦ hE.ne h.2)
  refine ⟨k, ⟨?_, hk_im⟩, hkE⟩
  have himE : ℏ ^ 2 * k.re * k.im / m < 0 := by simpa [← hkE, im_dispersionEnergy] using hE
  by_contra hle; push Not at hle
  linarith [div_nonneg (mul_nonneg_of_nonpos_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ℏ) hle) hk_im.le) hm.le]

/-- Dispersion energy maps the third `k`-quadrant bijectively onto `{E | 0 < E.im}`. -/
theorem dispersionEnergy_bijOn_thirdQuad {ℏ m : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) :
    Set.BijOn (dispersionEnergy ℏ m) {k : ℂ | k.re < 0 ∧ k.im < 0} {E : ℂ | 0 < E.im} := by
  refine ⟨fun _ hk ↦ antiResonantState_energy_im_pos hℏ hm hk.1 hk.2,
    fun _ hk₁ _ hk₂ heq ↦ (dispersionEnergy_bijOn_lowerHalfPlane hℏ hm).injOn hk₁.2 hk₂.2 heq,
    fun E hE ↦ ?_⟩
  obtain ⟨k, hk_im, hkE⟩ :=
    (dispersionEnergy_bijOn_lowerHalfPlane hℏ hm).surjOn (fun h ↦ hE.ne' h.2)
  refine ⟨k, ⟨?_, hk_im⟩, hkE⟩
  have himE : 0 < ℏ ^ 2 * k.re * k.im / m := by simpa [← hkE, im_dispersionEnergy] using hE
  by_contra hle; push Not at hle
  linarith [div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
    (mul_nonneg (sq_nonneg ℏ) hle) hk_im.le) hm.le]

private lemma k_re_eq_zero_of_energy_im_zero {ℏ m : ℝ} {k : ℂ} (hℏ : 0 < ℏ) (hm : 0 < m)
    (hkim : k.im ≠ 0) (him : (dispersionEnergy ℏ m k).im = 0) : k.re = 0 := by
  rw [im_dispersionEnergy] at him
  exact (mul_eq_zero.mp ((mul_eq_zero.mp ((div_eq_zero_iff.mp him).resolve_right
    hm.ne')).resolve_right hkim)).resolve_left (pow_ne_zero 2 hℏ.ne')

/-- Dispersion energy maps the positive imaginary `k`-axis bijectively onto `(-∞, 0)`. -/
theorem dispersionEnergy_bijOn_posImagAxis {ℏ m : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) :
    Set.BijOn (dispersionEnergy ℏ m) {k : ℂ | k.re = 0 ∧ 0 < k.im}
      {E : ℂ | E.re < 0 ∧ E.im = 0} := by
  refine ⟨fun k hk ↦ ?_,
    fun _ hk₁ _ hk₂ heq ↦ (dispersionEnergy_bijOn_upperHalfPlane hℏ hm).injOn hk₁.2 hk₂.2 heq,
    fun E hE ↦ ?_⟩
  · rw [show k = Complex.I * k.im from Complex.ext (by simp [hk.1]) (by simp)]
    exact ⟨(boundState_energy_neg hℏ hm hk.2).2, (boundState_energy_neg hℏ hm hk.2).1⟩
  · obtain ⟨k, hk_im, hkE⟩ :=
      (dispersionEnergy_bijOn_upperHalfPlane hℏ hm).surjOn (fun h ↦ by linarith [h.1, hE.1])
    exact ⟨k, ⟨k_re_eq_zero_of_energy_im_zero hℏ hm hk_im.ne' (hkE.symm ▸ hE.2), hk_im⟩, hkE⟩

/-- Dispersion energy maps the negative imaginary `k`-axis bijectively onto `(-∞, 0)`. -/
theorem dispersionEnergy_bijOn_negImagAxis {ℏ m : ℝ} (hℏ : 0 < ℏ) (hm : 0 < m) :
    Set.BijOn (dispersionEnergy ℏ m) {k : ℂ | k.re = 0 ∧ k.im < 0}
      {E : ℂ | E.re < 0 ∧ E.im = 0} := by
  refine ⟨fun k hk ↦ ?_,
    fun _ hk₁ _ hk₂ heq ↦ (dispersionEnergy_bijOn_lowerHalfPlane hℏ hm).injOn hk₁.2 hk₂.2 heq,
    fun E hE ↦ ?_⟩
  · rw [show k = Complex.I * k.im from Complex.ext (by simp [hk.1]) (by simp)]
    exact ⟨(antiBoundState_energy_neg hℏ hm hk.2).2, (antiBoundState_energy_neg hℏ hm hk.2).1⟩
  · obtain ⟨k, hk_im, hkE⟩ :=
      (dispersionEnergy_bijOn_lowerHalfPlane hℏ hm).surjOn (fun h ↦ by linarith [h.1, hE.1])
    exact ⟨k, ⟨k_re_eq_zero_of_energy_im_zero hℏ hm hk_im.ne (hkE.symm ▸ hE.2), hk_im⟩, hkE⟩

/-! ## Square-well scattering, Siegert quantization, and bound-state witness -/

/-- Square-well potential of depth `V₀` on `[-ℓ, ℓ]`. -/
noncomputable def squareWellPotential (V₀ ℓ x : ℝ) : ℝ := if |x| ≤ ℓ then -V₀ else 0

/-- Definitional equation for `squareWellPotential`. -/
theorem squareWellPotential_def (V₀ ℓ : ℝ) :
    squareWellPotential V₀ ℓ = fun x ↦ if |x| ≤ ℓ then -V₀ else 0 := by
  ext x; rw [squareWellPotential]

@[simp]
theorem squareWellPotential_apply (V₀ ℓ x : ℝ) :
    squareWellPotential V₀ ℓ x = if |x| ≤ ℓ then -V₀ else 0 := by rw [squareWellPotential]

/-- Evaluation of `squareWellPotential` inside `[-ℓ, ℓ]`. -/
theorem squareWellPotential_of_abs_le {V₀ ℓ x : ℝ} (hx : |x| ≤ ℓ) :
    squareWellPotential V₀ ℓ x = -V₀ := by simp [hx]

/-- Evaluation of `squareWellPotential` outside `[-ℓ, ℓ]`. -/
theorem squareWellPotential_of_lt_abs {V₀ ℓ x : ℝ} (hx : ℓ < |x|) :
    squareWellPotential V₀ ℓ x = 0 := by simp [not_le.mpr hx]

/-- `squareWellPotential V₀ ℓ` is compactly supported inside `[-ℓ, ℓ]`. -/
theorem squareWellPotential_isCompactlySupported (V₀ ℓ : ℝ) :
    IsCompactlySupportedPotential (squareWellPotential V₀ ℓ) ℓ :=
  fun _ hx ↦ squareWellPotential_of_lt_abs hx

private lemma squareWell_right_elim {ℓ : ℝ} {k k' C F G : ℂ}
    (hRV : F * Complex.exp (Complex.I * k' * ℓ) + G * Complex.exp (-Complex.I * k' * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ))
    (hRD : Complex.I * k' *
        (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      Complex.I * k * C * Complex.exp (Complex.I * k * ℓ)) :
    2 * k' * F * Complex.exp (Complex.I * k' * ℓ) =
        (k' + k) * C * Complex.exp (Complex.I * k * ℓ) ∧
      2 * k' * G * Complex.exp (-Complex.I * k' * ℓ) =
        (k' - k) * C * Complex.exp (Complex.I * k * ℓ) := by
  have h1 : k' * (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      k * C * Complex.exp (Complex.I * k * ℓ) := sub_eq_zero.mp <| (mul_eq_zero.mp (by
        linear_combination hRD : Complex.I * (k' * (F * Complex.exp (Complex.I * k' * ℓ) -
          G * Complex.exp (-Complex.I * k' * ℓ)) -
          k * C * Complex.exp (Complex.I * k * ℓ)) = 0)).resolve_left Complex.I_ne_zero
  exact ⟨by linear_combination k' * hRV + h1, by linear_combination k' * hRV - h1⟩

private lemma squareWell_trig_poly {k k' p m : ℂ} (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (k + k') ^ 2 * m - (k - k') ^ 2 * p = 4 * k * k' * ((p + m) / 2 -
      Complex.I * (k ^ 2 + k' ^ 2) / (2 * k * k') * ((m - p) * Complex.I / 2)) := by
  field_simp [hk, hk']; linear_combination (4 * (k ^ 2 + k' ^ 2) * (m - p)) * Complex.I_sq

private lemma cexp_two_cos_sin (k' : ℂ) (ℓ : ℝ) :
    Complex.cos (2 * k' * ℓ) =
        (Complex.exp (Complex.I * k' * ℓ) ^ 2 + Complex.exp (-Complex.I * k' * ℓ) ^ 2) / 2 ∧
      Complex.sin (2 * k' * ℓ) = (Complex.exp (-Complex.I * k' * ℓ) ^ 2 -
        Complex.exp (Complex.I * k' * ℓ) ^ 2) * Complex.I / 2 := by
  have hadd : ∀ w : ℂ, Complex.exp w ^ 2 = Complex.exp (2 * w) := fun w ↦ by
    rw [sq, ← Complex.exp_add, two_mul]
  rw [Complex.cos, Complex.sin, hadd, hadd,
    show 2 * (Complex.I * k' * (ℓ : ℂ)) = 2 * k' * (ℓ : ℂ) * Complex.I by ring,
    show 2 * (-Complex.I * k' * (ℓ : ℂ)) = -(2 * k' * (ℓ : ℂ)) * Complex.I by ring]
  exact ⟨rfl, rfl⟩

/-- Exact square-well incident amplitude `A` in terms of transmitted amplitude `C`. -/
theorem squareWell_scattering_amplitude {ℓ : ℝ} {k k' A B C F G : ℂ} (hk : k ≠ 0) (hk' : k' ≠ 0)
    (hLV : A * Complex.exp (-Complex.I * k * ℓ) + B * Complex.exp (Complex.I * k * ℓ) =
      F * Complex.exp (-Complex.I * k' * ℓ) + G * Complex.exp (Complex.I * k' * ℓ))
    (hLD : Complex.I * k *
        (A * Complex.exp (-Complex.I * k * ℓ) - B * Complex.exp (Complex.I * k * ℓ)) =
      Complex.I * k' *
        (F * Complex.exp (-Complex.I * k' * ℓ) - G * Complex.exp (Complex.I * k' * ℓ)))
    (hRV : F * Complex.exp (Complex.I * k' * ℓ) + G * Complex.exp (-Complex.I * k' * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ))
    (hRD : Complex.I * k' *
        (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      Complex.I * k * C * Complex.exp (Complex.I * k * ℓ)) :
    A = C * Complex.exp (2 * Complex.I * k * ℓ) * (Complex.cos (2 * k' * ℓ) -
      Complex.I * (k ^ 2 + k' ^ 2) / (2 * k * k') * Complex.sin (2 * k' * ℓ)) := by
  obtain ⟨hF, hG⟩ := squareWell_right_elim hRV hRD
  have h2 : k * (A * Complex.exp (-Complex.I * k * ℓ) - B * Complex.exp (Complex.I * k * ℓ)) =
      k' * (F * Complex.exp (-Complex.I * k' * ℓ) - G * Complex.exp (Complex.I * k' * ℓ)) :=
    sub_eq_zero.mp <| (mul_eq_zero.mp (by linear_combination hLD : Complex.I * (k *
      (A * Complex.exp (-Complex.I * k * ℓ) - B * Complex.exp (Complex.I * k * ℓ)) -
      k' * (F * Complex.exp (-Complex.I * k' * ℓ) -
      G * Complex.exp (Complex.I * k' * ℓ))) = 0)).resolve_left Complex.I_ne_zero
  have hA2 : 2 * k * A * Complex.exp (-Complex.I * k * ℓ) =
      (k + k') * F * Complex.exp (-Complex.I * k' * ℓ) +
        (k - k') * G * Complex.exp (Complex.I * k' * ℓ) := by linear_combination k * hLV + h2
  set eP := Complex.exp (Complex.I * k' * ℓ); set eM := Complex.exp (-Complex.I * k' * ℓ)
  have hexp_mid : eP * eM = 1 := by
    rw [← Complex.exp_add, show Complex.I * k' * ℓ + -Complex.I * k' * ℓ = 0 by ring,
      Complex.exp_zero]
  obtain ⟨hcos, hsin⟩ := cexp_two_cos_sin k' ℓ
  have h4 : 4 * k * k' * A * Complex.exp (-Complex.I * k * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ) * ((k + k') ^ 2 * eM ^ 2 - (k - k') ^ 2 * eP ^ 2) := by
    calc 4 * k * k' * A * Complex.exp (-Complex.I * k * ℓ)
        = (k + k') * (2 * k' * F * eP) * eM ^ 2 + (k - k') * (2 * k' * G * eM) * eP ^ 2 := by
          rw [show 4 * k * k' * A * Complex.exp (-Complex.I * k * ℓ) =
            2 * k' * (2 * k * A * Complex.exp (-Complex.I * k * ℓ)) by ring, hA2]
          linear_combination -((k + k') * F * eM * 2 * k') * hexp_mid -
            ((k - k') * G * eP * 2 * k') * hexp_mid
      _ = _ := by rw [hF, hG]; ring
  have hne : (4 * k * k') * Complex.exp (-Complex.I * k * ℓ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hk) hk') (Complex.exp_ne_zero _)
  refine mul_left_cancel₀ hne ?_
  calc (4 * k * k') * Complex.exp (-Complex.I * k * ℓ) * A
      = C * Complex.exp (Complex.I * k * ℓ) * ((k + k') ^ 2 * eM ^ 2 - (k - k') ^ 2 * eP ^ 2) := by
        rw [show (4 * k * k') * Complex.exp (-Complex.I * k * ℓ) * A =
          4 * k * k' * A * Complex.exp (-Complex.I * k * ℓ) by ring, h4]
    _ = _ := by
        rw [hcos, hsin, squareWell_trig_poly hk hk', show Complex.exp (Complex.I * k * ℓ) =
          Complex.exp (2 * Complex.I * k * ℓ) * Complex.exp (-Complex.I * k * ℓ) by
            rw [← Complex.exp_add]; congr 1; ring]
        ring

/-- Exact square-well amplitude ratio `A / C`. -/
theorem squareWell_scattering_ratio {ℓ : ℝ} {k k' A B C F G : ℂ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) (hC : C ≠ 0)
    (hLV : A * Complex.exp (-Complex.I * k * ℓ) + B * Complex.exp (Complex.I * k * ℓ) =
      F * Complex.exp (-Complex.I * k' * ℓ) + G * Complex.exp (Complex.I * k' * ℓ))
    (hLD : Complex.I * k *
        (A * Complex.exp (-Complex.I * k * ℓ) - B * Complex.exp (Complex.I * k * ℓ)) =
      Complex.I * k' *
        (F * Complex.exp (-Complex.I * k' * ℓ) - G * Complex.exp (Complex.I * k' * ℓ)))
    (hRV : F * Complex.exp (Complex.I * k' * ℓ) + G * Complex.exp (-Complex.I * k' * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ))
    (hRD : Complex.I * k' *
        (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      Complex.I * k * C * Complex.exp (Complex.I * k * ℓ)) :
    A / C = Complex.exp (2 * Complex.I * k * ℓ) * (Complex.cos (2 * k' * ℓ) -
      Complex.I * (k ^ 2 + k' ^ 2) / (2 * k * k') * Complex.sin (2 * k' * ℓ)) := by
  rw [squareWell_scattering_amplitude hk hk' hLV hLD hRV hRD]; field_simp [hC]

private lemma siegert_factor_identity {k k' : ℂ} (hk : k ≠ 0) (hk' : k' ≠ 0) (ℓ : ℝ) :
    k * k' * (Complex.cos (2 * k' * ℓ) -
        Complex.I * (k ^ 2 + k' ^ 2) / (2 * k * k') * Complex.sin (2 * k' * ℓ)) =
      (k' * Complex.cos (k' * ℓ) - Complex.I * k * Complex.sin (k' * ℓ)) *
        (k * Complex.cos (k' * ℓ) - Complex.I * k' * Complex.sin (k' * ℓ)) := by
  rw [show 2 * k' * (ℓ : ℂ) = 2 * (k' * ℓ) by ring, Complex.cos_two_mul, Complex.sin_two_mul]
  field_simp [hk, hk']
  linear_combination -(k * k' * Complex.sin (k' * ℓ) ^ 2) * Complex.I_sq +
    (k * k') * Complex.sin_sq_add_cos_sq (k' * ℓ)

/-- Factorization of the square-well Siegert condition `A = 0` into odd and even branches. -/
theorem squareWell_siegert_quantization {ℓ : ℝ} {k k' A B C F G : ℂ}
    (hk : k ≠ 0) (hk' : k' ≠ 0) (hC : C ≠ 0)
    (hLV : A * Complex.exp (-Complex.I * k * ℓ) + B * Complex.exp (Complex.I * k * ℓ) =
      F * Complex.exp (-Complex.I * k' * ℓ) + G * Complex.exp (Complex.I * k' * ℓ))
    (hLD : Complex.I * k *
        (A * Complex.exp (-Complex.I * k * ℓ) - B * Complex.exp (Complex.I * k * ℓ)) =
      Complex.I * k' *
        (F * Complex.exp (-Complex.I * k' * ℓ) - G * Complex.exp (Complex.I * k' * ℓ)))
    (hRV : F * Complex.exp (Complex.I * k' * ℓ) + G * Complex.exp (-Complex.I * k' * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ))
    (hRD : Complex.I * k' *
        (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      Complex.I * k * C * Complex.exp (Complex.I * k * ℓ)) :
    A = 0 ↔
      (k' * Complex.cos (k' * ℓ) - Complex.I * k * Complex.sin (k' * ℓ)) *
        (k * Complex.cos (k' * ℓ) - Complex.I * k' * Complex.sin (k' * ℓ)) = 0 := by
  rw [squareWell_scattering_amplitude hk hk' hLV hLD hRV hRD, mul_eq_zero, mul_eq_zero]
  simp only [hC, Complex.exp_ne_zero, or_self, false_or]
  rw [← siegert_factor_identity hk hk' ℓ, mul_eq_zero]; simp [hk, hk']

private lemma squareWell_siegert_B_eq {ℓ : ℝ} {k k' B C F G : ℂ}
    (hLV : B * Complex.exp (Complex.I * k * ℓ) =
      F * Complex.exp (-Complex.I * k' * ℓ) + G * Complex.exp (Complex.I * k' * ℓ))
    (hRV : F * Complex.exp (Complex.I * k' * ℓ) + G * Complex.exp (-Complex.I * k' * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ))
    (hRD : Complex.I * k' *
        (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      Complex.I * k * C * Complex.exp (Complex.I * k * ℓ)) :
    k' * B = C * (k' * Complex.cos (2 * k' * ℓ) - Complex.I * k * Complex.sin (2 * k' * ℓ)) := by
  obtain ⟨hF, hG⟩ := squareWell_right_elim hRV hRD
  set eP := Complex.exp (Complex.I * k' * ℓ); set eM := Complex.exp (-Complex.I * k' * ℓ)
  have hexp_mid : eP * eM = 1 := by
    rw [← Complex.exp_add, show Complex.I * k' * ℓ + -Complex.I * k' * ℓ = 0 by ring,
      Complex.exp_zero]
  obtain ⟨hcos, hsin⟩ := cexp_two_cos_sin k' ℓ
  have h2 : 2 * k' * B * Complex.exp (Complex.I * k * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ) * ((k' + k) * eM ^ 2 + (k' - k) * eP ^ 2) := by
    calc 2 * k' * B * Complex.exp (Complex.I * k * ℓ)
        = (2 * k' * F * eP) * eM ^ 2 + (2 * k' * G * eM) * eP ^ 2 := by
          rw [show 2 * k' * B * Complex.exp (Complex.I * k * ℓ) =
            2 * k' * (B * Complex.exp (Complex.I * k * ℓ)) by ring, hLV]
          linear_combination -(2 * k' * F * eM) * hexp_mid - (2 * k' * G * eP) * hexp_mid
      _ = _ := by rw [hF, hG]; ring
  apply mul_left_cancel₀ (mul_ne_zero two_ne_zero (Complex.exp_ne_zero (Complex.I * k * ℓ)))
  calc 2 * Complex.exp (Complex.I * k * ℓ) * (k' * B)
      = C * Complex.exp (Complex.I * k * ℓ) * ((k' + k) * eM ^ 2 + (k' - k) * eP ^ 2) := by
        rw [show 2 * Complex.exp (Complex.I * k * ℓ) * (k' * B) =
          2 * k' * B * Complex.exp (Complex.I * k * ℓ) by ring, h2]
    _ = _ := by
        rw [hcos, hsin]; linear_combination
          (C * Complex.exp (Complex.I * k * ℓ) * k * (eM ^ 2 - eP ^ 2)) * Complex.I_sq

/-- On the even-parity Siegert branch, `B = C`. -/
theorem squareWell_siegert_even_branch {ℓ : ℝ} {k k' B C F G : ℂ} (hk' : k' ≠ 0)
    (hLV : B * Complex.exp (Complex.I * k * ℓ) =
      F * Complex.exp (-Complex.I * k' * ℓ) + G * Complex.exp (Complex.I * k' * ℓ))
    (hRV : F * Complex.exp (Complex.I * k' * ℓ) + G * Complex.exp (-Complex.I * k' * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ))
    (hRD : Complex.I * k' *
        (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      Complex.I * k * C * Complex.exp (Complex.I * k * ℓ))
    (heven : k * Complex.cos (k' * ℓ) - Complex.I * k' * Complex.sin (k' * ℓ) = 0) : B = C := by
  have hB := squareWell_siegert_B_eq hLV hRV hRD
  have hid : k' * Complex.cos (2 * k' * ℓ) - Complex.I * k * Complex.sin (2 * k' * ℓ) = k' := by
    rw [show 2 * k' * (ℓ : ℂ) = 2 * (k' * ℓ) by ring, Complex.cos_two_mul, Complex.sin_two_mul]
    linear_combination -2 * Complex.sin (k' * ℓ) * Complex.I * heven +
      (2 * k') * Complex.sin_sq_add_cos_sq (k' * ℓ) -
      (2 * k' * Complex.sin (k' * ℓ) ^ 2) * Complex.I_sq
  rw [hid] at hB; exact mul_left_cancel₀ hk' (by linear_combination hB)

/-- On the odd-parity Siegert branch, `B = -C`. -/
theorem squareWell_siegert_odd_branch {ℓ : ℝ} {k k' B C F G : ℂ} (hk' : k' ≠ 0)
    (hLV : B * Complex.exp (Complex.I * k * ℓ) =
      F * Complex.exp (-Complex.I * k' * ℓ) + G * Complex.exp (Complex.I * k' * ℓ))
    (hRV : F * Complex.exp (Complex.I * k' * ℓ) + G * Complex.exp (-Complex.I * k' * ℓ) =
      C * Complex.exp (Complex.I * k * ℓ))
    (hRD : Complex.I * k' *
        (F * Complex.exp (Complex.I * k' * ℓ) - G * Complex.exp (-Complex.I * k' * ℓ)) =
      Complex.I * k * C * Complex.exp (Complex.I * k * ℓ))
    (hodd : k' * Complex.cos (k' * ℓ) - Complex.I * k * Complex.sin (k' * ℓ) = 0) : B = -C := by
  have hB := squareWell_siegert_B_eq hLV hRV hRD
  have hid : k' * Complex.cos (2 * k' * ℓ) - Complex.I * k * Complex.sin (2 * k' * ℓ) = -k' := by
    rw [show 2 * k' * (ℓ : ℂ) = 2 * (k' * ℓ) by ring, Complex.cos_two_mul, Complex.sin_two_mul]
    linear_combination 2 * Complex.cos (k' * ℓ) * hodd
  rw [hid] at hB; exact mul_left_cancel₀ hk' (by linear_combination hB)

private noncomputable def pw3 (ℓ : ℝ) (fL fM fR : ℝ → ℂ) (x : ℝ) : ℂ :=
  if x < -ℓ then fL x else if x ≤ ℓ then fM x else fR x

private lemma pw3_left {ℓ : ℝ} {fL fM fR : ℝ → ℂ} (hℓ : 0 < ℓ) (h1 : fL (-ℓ) = fM (-ℓ))
    {x : ℝ} (hx : x ≤ -ℓ) : pw3 ℓ fL fM fR x = fL x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [pw3, hlt]
  · simp [pw3, show -ℓ ≤ ℓ by linarith, h1]

private lemma pw3_mid {ℓ : ℝ} {fL fM fR : ℝ → ℂ} {x : ℝ} (hx : x ∈ Icc (-ℓ) ℓ) :
    pw3 ℓ fL fM fR x = fM x := by simp [pw3, not_lt.mpr hx.1, hx.2]

private lemma pw3_right {ℓ : ℝ} {fL fM fR : ℝ → ℂ} (hℓ : 0 < ℓ) (h2 : fM ℓ = fR ℓ)
    {x : ℝ} (hx : ℓ ≤ x) : pw3 ℓ fL fM fR x = fR x := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [pw3, show ¬ x < -ℓ by linarith, show ¬ x ≤ ℓ by linarith]
  · simp [pw3, show ¬ ℓ < -ℓ by linarith, h2]

private lemma pw3_continuous {ℓ : ℝ} {fL fM fR : ℝ → ℂ} (hℓ : 0 < ℓ)
    (hL : Continuous fL) (hM : Continuous fM) (hR : Continuous fR)
    (h1 : fL (-ℓ) = fM (-ℓ)) (h2 : fM ℓ = fR ℓ) : Continuous (pw3 ℓ fL fM fR) := by
  have hCL : ContinuousOn (pw3 ℓ fL fM fR) (Iic (-ℓ)) :=
    hL.continuousOn.congr fun _ hx ↦ pw3_left hℓ h1 hx
  have hCM : ContinuousOn (pw3 ℓ fL fM fR) (Icc (-ℓ) ℓ) :=
    hM.continuousOn.congr fun _ hx ↦ pw3_mid hx
  have hCR : ContinuousOn (pw3 ℓ fL fM fR) (Ici ℓ) :=
    hR.continuousOn.congr fun _ hx ↦ pw3_right hℓ h2 hx
  have hU := hCL.union_of_isClosed (hCM.union_of_isClosed hCR isClosed_Icc isClosed_Ici)
    isClosed_Iic (isClosed_Icc.union isClosed_Ici)
  rw [show Iic (-ℓ) ∪ (Icc (-ℓ) ℓ ∪ Ici ℓ) = univ by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    exact (le_total x (-ℓ)).elim Or.inl fun h ↦
      (le_total x ℓ).elim (fun h' ↦ Or.inr (Or.inl ⟨h, h'⟩)) (Or.inr ∘ Or.inr)] at hU
  exact continuousOn_univ.mp hU

private lemma pw3_hasDerivAt {ℓ : ℝ} {fL fM fR gL gM gR : ℝ → ℂ} (hℓ : 0 < ℓ)
    (hL : ∀ x, HasDerivAt fL (gL x) x) (hM : ∀ x, HasDerivAt fM (gM x) x)
    (hR : ∀ x, HasDerivAt fR (gR x) x) (hv1 : fL (-ℓ) = fM (-ℓ)) (hv2 : fM ℓ = fR ℓ)
    (hd1 : gL (-ℓ) = gM (-ℓ)) (hd2 : gM ℓ = gR ℓ) :
    ∀ x, HasDerivAt (pw3 ℓ fL fM fR) (pw3 ℓ gL gM gR x) x := fun x ↦ by
  rcases lt_trichotomy x (-ℓ) with hx1 | hx1 | hx2
  · exact ((hL x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Iio.mem_nhds hx1)
      fun y hy ↦ pw3_left hℓ hv1 hy.le)).congr_deriv (pw3_left hℓ hd1 hx1.le).symm
  · rw [hx1]
    have hIic : HasDerivWithinAt (pw3 ℓ fL fM fR) (pw3 ℓ gL gM gR (-ℓ)) (Iic (-ℓ)) (-ℓ) := by
      rw [pw3_left hℓ hd1 le_rfl]
      exact (hL (-ℓ)).hasDerivWithinAt.congr (fun _ hy ↦ pw3_left hℓ hv1 hy)
        (pw3_left hℓ hv1 le_rfl)
    have hIci : HasDerivWithinAt (pw3 ℓ fL fM fR) (pw3 ℓ gL gM gR (-ℓ)) (Ici (-ℓ)) (-ℓ) := by
      rw [pw3_mid ⟨le_rfl, by linarith⟩]
      refine (hM (-ℓ)).hasDerivWithinAt.congr_of_eventuallyEq ?_ (pw3_mid ⟨le_rfl, by linarith⟩)
      filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : -ℓ < ℓ)),
        self_mem_nhdsWithin] with y hy1 hy2
      exact pw3_mid ⟨hy2, hy1.le⟩
    have hU := hIic.union hIci; rw [Set.Iic_union_Ici] at hU; exact hasDerivWithinAt_univ.mp hU
  · rcases lt_trichotomy x ℓ with hx3 | hx3 | hx4
    · exact ((hM x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx2, hx3⟩)
        fun y hy ↦ pw3_mid ⟨hy.1.le, hy.2.le⟩)).congr_deriv (pw3_mid ⟨hx2.le, hx3.le⟩).symm
    · rw [hx3]
      have hIic : HasDerivWithinAt (pw3 ℓ fL fM fR) (pw3 ℓ gL gM gR ℓ) (Iic ℓ) ℓ := by
        rw [pw3_mid ⟨by linarith, le_rfl⟩]
        refine (hM ℓ).hasDerivWithinAt.congr_of_eventuallyEq ?_ (pw3_mid ⟨by linarith, le_rfl⟩)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (by linarith : -ℓ < ℓ)),
          self_mem_nhdsWithin] with y hy1 hy2
        exact pw3_mid ⟨hy1.le, hy2⟩
      have hIci : HasDerivWithinAt (pw3 ℓ fL fM fR) (pw3 ℓ gL gM gR ℓ) (Ici ℓ) ℓ := by
        rw [pw3_right hℓ hd2 le_rfl]
        exact (hR ℓ).hasDerivWithinAt.congr (fun _ hy ↦ pw3_right hℓ hv2 hy)
          (pw3_right hℓ hv2 le_rfl)
      have hU := hIic.union hIci; rw [Set.Iic_union_Ici] at hU; exact hasDerivWithinAt_univ.mp hU
    · exact ((hR x).congr_of_eventuallyEq (eventually_of_mem (isOpen_Ioi.mem_nhds hx4)
        fun y hy ↦ pw3_right hℓ hv2 hy.le)).congr_deriv (pw3_right hℓ hd2 hx4.le).symm

/-- Existence of a genuine even-parity bound state (`0 < κ`) in any positive-depth square well. -/
theorem squareWell_exists_boundState {ℏ m ℓ V₀ : ℝ}
    (hℏ : 0 < ℏ) (hm : 0 < m) (hℓ : 0 < ℓ) (hV₀ : 0 < V₀) :
    ∃ (κ k' : ℝ) (B C : ℂ) (ψ ψ' ψ'' : ℝ → ℂ),
      0 < κ ∧ 0 < k' ∧ k' < Real.pi / (2 * ℓ) ∧ k' ^ 2 = 2 * m * V₀ / ℏ ^ 2 - κ ^ 2 ∧
      B = C ∧ C ≠ 0 ∧ Continuous ψ' ∧ HasSiegertBC ψ ℓ (Complex.I * κ) B C ∧
      IsSchrodingerSolOn ℏ m (squareWellPotential V₀ ℓ)
        (dispersionEnergy ℏ m (Complex.I * κ)) ψ ψ' ψ'' ({-ℓ, ℓ}ᶜ) := by
  let R2 : ℝ := 2 * m * V₀ / ℏ ^ 2; have hR2 : 0 < R2 := by positivity
  let R : ℝ := Real.sqrt R2; have hR_sq : R ^ 2 = R2 := Real.sq_sqrt hR2.le
  let b : ℝ := min R (Real.pi / (2 * ℓ))
  have hb : 0 < b := lt_min (Real.sqrt_pos.mpr hR2) (div_pos Real.pi_pos (by positivity))
  let f : ℝ → ℝ := fun q ↦ Real.sqrt (R2 - q ^ 2) * Real.cos (q * ℓ) - q * Real.sin (q * ℓ)
  have hf_cont : ContinuousOn f (Icc 0 b) := Continuous.continuousOn <|
    ((Continuous.sqrt (continuous_const.sub (continuous_pow 2))).mul
      (Real.continuous_cos.comp (continuous_id.mul continuous_const))).sub
      (continuous_id.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
  have hf0 : 0 < f 0 := by simp [f, hR2]
  have hfb : f b < 0 := by
    have hb_le : b * ℓ ≤ Real.pi / 2 := by
      calc b * ℓ ≤ (Real.pi / (2 * ℓ)) * ℓ := mul_le_mul_of_nonneg_right (min_le_right _ _) hℓ.le
        _ = Real.pi / 2 := by field_simp [hℓ.ne']
    have hsin_pos : 0 < Real.sin (b * ℓ) := Real.sin_pos_of_pos_of_lt_pi (mul_pos hb hℓ)
      (hb_le.trans_lt (by linarith [Real.pi_pos]))
    rcases le_total R (Real.pi / (2 * ℓ)) with hle | hle
    · have hsq0 : R2 - b ^ 2 = 0 := by rw [show b = R from min_eq_left hle, hR_sq, sub_self]
      simpa [f, hsq0] using mul_pos hb hsin_pos
    · have hbℓ_eq : b * ℓ = Real.pi / 2 := by
        rw [show b = Real.pi / (2 * ℓ) from min_eq_right hle]; field_simp [hℓ.ne']
      simpa [f, hbℓ_eq] using hb
  obtain ⟨k', hk'_mem, hk'_zero⟩ := intermediate_value_Ioo' hb.le hf_cont ⟨hfb, hf0⟩
  have hk'_pos : 0 < k' := hk'_mem.1
  have hk'_lt_pi : k' < Real.pi / (2 * ℓ) := lt_of_lt_of_le hk'_mem.2 (min_le_right _ _)
  have hk'2_lt_R2 : k' ^ 2 < R2 := (pow_lt_pow_left₀
    (lt_of_lt_of_le hk'_mem.2 (min_le_left _ _)) hk'_pos.le two_ne_zero).trans_eq hR_sq
  let κ : ℝ := Real.sqrt (R2 - k' ^ 2)
  have hκ_pos : 0 < κ := Real.sqrt_pos.mpr (sub_pos.mpr hk'2_lt_R2)
  have hκ_sq : κ ^ 2 = R2 - k' ^ 2 := Real.sq_sqrt (sub_pos.mpr hk'2_lt_R2).le
  have hk'_κ_eq : κ * Real.cos (k' * ℓ) = k' * Real.sin (k' * ℓ) := by
    have h0 : κ * Real.cos (k' * ℓ) - k' * Real.sin (k' * ℓ) = 0 := hk'_zero; linarith
  have hcos_pos : 0 < Real.cos (k' * ℓ) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [mul_pos hk'_pos hℓ, Real.pi_pos],
      (mul_lt_mul_of_pos_right hk'_lt_pi hℓ).trans_eq (by field_simp [hℓ.ne'])⟩
  let c0 : ℝ := Real.cos (k' * ℓ) * Real.exp (κ * ℓ); let C : ℂ := (c0 : ℂ)
  let fL : ℝ → ℂ := fun x ↦ C * Complex.exp ((κ : ℂ) * (x : ℂ))
  let fM : ℝ → ℂ := fun x ↦ Complex.cos ((k' : ℂ) * (x : ℂ))
  let fR : ℝ → ℂ := fun x ↦ C * Complex.exp (-(κ : ℂ) * (x : ℂ))
  let gL : ℝ → ℂ := fun x ↦ (κ : ℂ) * C * Complex.exp ((κ : ℂ) * (x : ℂ))
  let gM : ℝ → ℂ := fun x ↦ -(k' : ℂ) * Complex.sin ((k' : ℂ) * (x : ℂ))
  let gR : ℝ → ℂ := fun x ↦ -(κ : ℂ) * C * Complex.exp (-(κ : ℂ) * (x : ℂ))
  let hL2 : ℝ → ℂ := fun x ↦ (κ : ℂ) ^ 2 * C * Complex.exp ((κ : ℂ) * (x : ℂ))
  let hM2 : ℝ → ℂ := fun x ↦ -((k' : ℂ) ^ 2) * Complex.cos ((k' : ℂ) * (x : ℂ))
  let hR2' : ℝ → ℂ := fun x ↦ (κ : ℂ) ^ 2 * C * Complex.exp (-(κ : ℂ) * (x : ℂ))
  have hc0_exp_neg : c0 * Real.exp (-κ * ℓ) = Real.cos (k' * ℓ) := by
    simp [c0, mul_assoc, ← Real.exp_add]
  have hv1 : fL (-ℓ) = fM (-ℓ) := by
    dsimp only [fL, fM, C]
    rw [show (κ : ℂ) * ((-ℓ : ℝ) : ℂ) = ((-κ * ℓ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show (c0 : ℂ) * (Real.exp (-κ * ℓ) : ℂ) =
        ((c0 * Real.exp (-κ * ℓ) : ℝ) : ℂ) by push_cast; rfl, hc0_exp_neg,
      show (k' : ℂ) * ((-ℓ : ℝ) : ℂ) = ((-(k' * ℓ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_neg]
  have hv2 : fM ℓ = fR ℓ := by
    dsimp only [fM, fR, C]
    rw [show -(κ : ℂ) * (ℓ : ℂ) = ((-κ * ℓ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show (c0 : ℂ) * (Real.exp (-κ * ℓ) : ℂ) =
        ((c0 * Real.exp (-κ * ℓ) : ℝ) : ℂ) by push_cast; rfl, hc0_exp_neg,
      show (k' : ℂ) * (ℓ : ℂ) = ((k' * ℓ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos]
  have hd1 : gL (-ℓ) = gM (-ℓ) := by
    dsimp only [gL, gM, C]
    rw [show (κ : ℂ) * ((-ℓ : ℝ) : ℂ) = ((-κ * ℓ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show (κ : ℂ) * (c0 : ℂ) * (Real.exp (-κ * ℓ) : ℂ) =
        ((κ * (c0 * Real.exp (-κ * ℓ)) : ℝ) : ℂ) by push_cast; ring, hc0_exp_neg, hk'_κ_eq,
      show (k' : ℂ) * ((-ℓ : ℝ) : ℂ) = ((-(k' * ℓ) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_sin, Real.sin_neg]; push_cast; ring
  have hd2 : gM ℓ = gR ℓ := by
    dsimp only [gM, gR, C]
    rw [show -(κ : ℂ) * (ℓ : ℂ) = ((-κ * ℓ : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, show -(κ : ℂ) * (c0 : ℂ) * (Real.exp (-κ * ℓ) : ℂ) =
        ((-κ * (c0 * Real.exp (-κ * ℓ)) : ℝ) : ℂ) by push_cast; ring,
      hc0_exp_neg, show -κ * Real.cos (k' * ℓ) = -(κ * Real.cos (k' * ℓ)) by ring, hk'_κ_eq,
      show (k' : ℂ) * (ℓ : ℂ) = ((k' * ℓ : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_sin]
    push_cast; ring
  have hfL : ∀ x, HasDerivAt fL (gL x) x := fun x ↦ by
    convert (hasDerivAt_cexp_const_ofReal (κ : ℂ) x).const_mul C using 1; ring
  have hfM : ∀ x, HasDerivAt fM (gM x) x := fun x ↦ hasDerivAt_ccos_const_ofReal (k' : ℂ) x
  have hfR : ∀ x, HasDerivAt fR (gR x) x := fun x ↦ by
    convert (hasDerivAt_cexp_const_ofReal (-(κ : ℂ)) x).const_mul C using 1; ring
  have hderiv2 : ∀ x ∈ ({-ℓ, ℓ}ᶜ : Set ℝ),
      HasDerivAt (pw3 ℓ gL gM gR) (pw3 ℓ hL2 hM2 hR2' x) x := fun x hx ↦ by
    have hx_ne : x ≠ -ℓ ∧ x ≠ ℓ := by simpa using hx
    rcases lt_or_gt_of_ne hx_ne.1 with hx1 | hx2
    · have hgL : HasDerivAt gL (hL2 x) x := by
        convert (hasDerivAt_cexp_const_ofReal (κ : ℂ) x).const_mul ((κ : ℂ) * C) using 1; ring
      exact (hgL.congr_of_eventuallyEq
        (eventually_of_mem (isOpen_Iio.mem_nhds hx1) fun y hy ↦ pw3_left hℓ hd1 hy.le)
        ).congr_deriv (by simp [pw3, hx1])
    · rcases lt_or_gt_of_ne hx_ne.2 with hx3 | hx4
      · have hgM : HasDerivAt gM (hM2 x) x := by
          convert (hasDerivAt_csin_const_ofReal (k' : ℂ) x).const_mul (-(k' : ℂ)) using 1; ring
        exact (hgM.congr_of_eventuallyEq
          (eventually_of_mem (isOpen_Ioo.mem_nhds ⟨hx2, hx3⟩) fun y hy ↦
            pw3_mid ⟨hy.1.le, hy.2.le⟩)).congr_deriv (by simp [pw3, not_lt.mpr hx2.le, hx3.le])
      · have hgR : HasDerivAt gR (hR2' x) x := by
          convert (hasDerivAt_cexp_const_ofReal (-(κ : ℂ)) x).const_mul
            (-(κ : ℂ) * C) using 1; ring
        exact (hgR.congr_of_eventuallyEq
          (eventually_of_mem (isOpen_Ioi.mem_nhds hx4) fun y hy ↦
            pw3_right hℓ hd2 hy.le)).congr_deriv
          (by simp [pw3, show ¬ x < -ℓ by linarith, show ¬ x ≤ ℓ by linarith])
  have hsieg : HasSiegertBC (pw3 ℓ fL fM fR) ℓ (Complex.I * κ) C C := by
    rw [hasSiegertBC_iff]; refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · rw [pw3_left hℓ hv1 hx]; dsimp only [fL]
      rw [show (κ : ℂ) * (x : ℂ) = -Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ) by
        linear_combination (κ * x : ℂ) * Complex.I_sq]
    · rw [pw3_right hℓ hv2 hx]; dsimp only [fR]
      rw [show -(κ : ℂ) * (x : ℂ) = Complex.I * (Complex.I * (κ : ℂ)) * (x : ℂ) by
        linear_combination -(κ * x : ℂ) * Complex.I_sq]
  have heq_schr : ∀ x ∈ ({-ℓ, ℓ}ᶜ : Set ℝ), -(((ℏ : ℂ) ^ 2) / (2 * (m : ℂ))) *
      pw3 ℓ hL2 hM2 hR2' x + (squareWellPotential V₀ ℓ x : ℂ) * pw3 ℓ fL fM fR x =
      dispersionEnergy ℏ m (Complex.I * κ) * pw3 ℓ fL fM fR x := fun x hx ↦ by
    have hx_ne : x ≠ -ℓ ∧ x ≠ ℓ := by simpa using hx
    have hℏc : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ.ne'
    have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm.ne'
    rw [dispersionEnergy_I_mul]
    rcases lt_or_gt_of_ne hx_ne.1 with hx1 | hx2
    · have hV0 := squareWellPotential_of_lt_abs (V₀ := V₀) (ℓ := ℓ)
        (lt_abs.mpr (Or.inr (by linarith)))
      simp only [pw3, fL, hL2, hx1, ↓reduceIte, hV0, Complex.ofReal_zero, zero_mul, add_zero]
      push_cast; field_simp [hℏc, hmc]
    · rcases lt_or_gt_of_ne hx_ne.2 with hx3 | hx4
      · have hV0 := squareWellPotential_of_abs_le (V₀ := V₀) (ℓ := ℓ)
          (abs_le.mpr ⟨hx2.le, hx3.le⟩)
        simp only [pw3, fM, hM2, not_lt.mpr hx2.le, hx3.le, ↓reduceIte, hV0]
        have hk'2c : (k' : ℂ) ^ 2 = 2 * (m : ℂ) * (V₀ : ℂ) / (ℏ : ℂ) ^ 2 - (κ : ℂ) ^ 2 := by
          exact_mod_cast (by linarith : k' ^ 2 = 2 * m * V₀ / ℏ ^ 2 - κ ^ 2)
        push_cast; rw [hk'2c]; field_simp [hℏc, hmc]; ring
      · have hV0 := squareWellPotential_of_lt_abs (V₀ := V₀) (ℓ := ℓ) (lt_abs.mpr (Or.inl hx4))
        simp only [pw3, fR, hR2', show ¬ x < -ℓ by linarith, show ¬ x ≤ ℓ by linarith, ↓reduceIte,
          hV0, Complex.ofReal_zero, zero_mul, add_zero]
        push_cast; field_simp [hℏc, hmc]
  exact ⟨κ, k', C, C, pw3 ℓ fL fM fR, pw3 ℓ gL gM gR, pw3 ℓ hL2 hM2 hR2', hκ_pos, hk'_pos,
    hk'_lt_pi, by linarith, rfl, Complex.ofReal_ne_zero.mpr (mul_pos hcos_pos
      (Real.exp_pos _)).ne', pw3_continuous hℓ (by fun_prop) (by fun_prop) (by fun_prop) hd1 hd2,
    hsieg, ⟨pw3_hasDerivAt hℓ hfL hfM hfR hv1 hv2 hd1 hd2, hderiv2, heq_schr⟩⟩

end Papers.arxiv_2106_15068
