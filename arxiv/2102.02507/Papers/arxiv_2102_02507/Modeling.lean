module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Héléna Schourick, Damien Tromeur-Dervout, and Laurent Chedot, "Aitken-Schwarz heterogeneous
Domain Decomposition for EMT-TS Simulation", arXiv:2102.02507 (v1),
https://arxiv.org/abs/2102.02507. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.AitkenSchwarz
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Data.Finset.Sum
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# EMT and Dynamic-Phasor (TS) Linear DAE Modeling (`arXiv:2102.02507`, Section 2)

Formalization of the linear differential-algebraic equation (DAE) state-space formulation,
Backward Euler (BDF1) time discretization `H_{Δt}`, and multi-harmonic dynamic-phasor (TS)
representation with its block-realified system matrix `H_TS` from Section 2 of Schourick,
Tromeur-Dervout, and Chedot (*Aitken-Schwarz heterogeneous Domain Decomposition for EMT-TS
Simulation*, `arXiv:2102.02507v1`).

## Main declarations

- **Linear DAE & Backward Euler EMT system**: `LinearDae.emtMatrix`, `LinearDae.emtRhsMatrix`,
  `LinearDae.emtStepEq`, `LinearDae.emtStepEq_iff_block`, `LinearDae.isUnit_emtMatrix_iff`.
- **Dynamic-phasor expansion & differentiation law**: `LinearDae.phasorSignal`,
  `LinearDae.hasDerivAt_phasorSignal`, `LinearDae.phasorRealBlock`,
  `LinearDae.tsTwoHarmonicMatrix`.
- **Complex-to-real harmonic equivalence**: `LinearDae.complexToRealVec`,
  `LinearDae.phasorRealBlock_mulVec_complexToRealVec`,
  `LinearDae.tsTwoHarmonicMatrix_mulVec_eq_iff`,
  `LinearDae.det_phasorRealBlock_eq_normSq_det`.
- **Realified spectral lifting (RAS & RMS)**: `LinearDae.phasorComplexMatrix`,
  `LinearDae.isUnit_phasorRealBlock_iff`, `LinearDae.embedPlus`, `LinearDae.embedMinus`,
  `LinearDae.projPlus`, `LinearDae.projMinus`,
  `LinearDae.isUnit_subdomainMatrix_phasorRealBlock_iff`,
  `LinearDae.rasSubdomainOp_phasorRealBlock_map_mulVec_embedPlus`,
  `LinearDae.rmsErrorOp_phasorRealBlock_map_mulVec_embedPlus`,
  `LinearDae.rmsErrorOp_phasorRealBlock_eigenvalue_iff`.

## Source correspondence

- `DD26_EMTTS_v1.tex`, Section 2 (``):
  - Eq. `` & ``: `LinearDae.emtMatrix`,
    `LinearDae.emtRhsMatrix`, `LinearDae.emtStepEq`, `LinearDae.emtStepEq_iff_block`.
  - Eq. ``: `LinearDae.phasorSignal`,
    `LinearDae.hasDerivAt_phasorSignal`.
  - Unnumbered display (lines 134–157): `LinearDae.phasorRealBlock`,
    `LinearDae.tsTwoHarmonicMatrix`, `LinearDae.phasorRealBlock_mulVec_complexToRealVec`,
    `LinearDae.tsTwoHarmonicMatrix_mulVec_eq_iff`.

## Formalization notes

- In Section 2, line 132 introduces two harmonics as `k = a` and `k = b`, while the displayed
  block matrix `H_TS` (lines 152–154) writes `c` in place of `b`. The formalization parameterizes
  `LinearDae.tsTwoHarmonicMatrix` by arbitrary harmonic indices `a b : ℤ`.
-/

@[expose] public section

namespace Papers.arxiv_2102_02507.LinearDae

open Matrix

/-! ### 1. Linear DAE Backward Euler (EMT) Discretization -/

section EmtMatrixDefs

variable {ιₓ ιᵧ R : Type*} [DecidableEq ιₓ] [CommRing R]

/-- Backward Euler (BDF1) state-space EMT system matrix
`H_{Δt} = [[I - Δt A, B], [C, D]]` on `ιₓ ⊕ ιᵧ`. -/
def emtMatrix (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R) :
    Matrix (ιₓ ⊕ ιᵧ) (ιₓ ⊕ ιᵧ) R :=
  fromBlocks (1 - dt • A) B C D

/-- Definitional expansion of `LinearDae.emtMatrix`. -/
theorem emtMatrix_def (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R) :
    emtMatrix dt A B C D = fromBlocks (1 - dt • A) B C D := rfl

@[simp, grind =]
theorem emtMatrix_toBlocks₁₁ (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R) :
    (emtMatrix dt A B C D).toBlocks₁₁ = 1 - dt • A := rfl

@[simp, grind =]
theorem emtMatrix_toBlocks₁₂ (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R) :
    (emtMatrix dt A B C D).toBlocks₁₂ = B := rfl

@[simp, grind =]
theorem emtMatrix_toBlocks₂₁ (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R) :
    (emtMatrix dt A B C D).toBlocks₂₁ = C := rfl

@[simp, grind =]
theorem emtMatrix_toBlocks₂₂ (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R) :
    (emtMatrix dt A B C D).toBlocks₂₂ = D := rfl

/-- Right-hand side projection matrix `Θ = [[I, 0], [0, 0]]` on `ιₓ ⊕ ιᵧ` selecting the
differential variables `x` from `(x, y)`. -/
def emtRhsMatrix : Matrix (ιₓ ⊕ ιᵧ) (ιₓ ⊕ ιᵧ) R :=
  fromBlocks 1 0 0 0

/-- Definitional expansion of `LinearDae.emtRhsMatrix`. -/
theorem emtRhsMatrix_def :
    (emtRhsMatrix : Matrix (ιₓ ⊕ ιᵧ) (ιₓ ⊕ ιᵧ) R) = fromBlocks 1 0 0 0 := rfl

end EmtMatrixDefs

section EmtStep

variable {ιₓ ιᵧ R : Type*} [Fintype ιₓ] [Fintype ιᵧ] [DecidableEq ιₓ] [CommRing R]

@[simp, grind =]
theorem emtRhsMatrix_mulVec_elim (x : ιₓ → R) (y : ιᵧ → R) :
    (emtRhsMatrix : Matrix (ιₓ ⊕ ιᵧ) (ιₓ ⊕ ιᵧ) R) *ᵥ Sum.elim x y = Sum.elim x 0 := by
  rw [emtRhsMatrix_def, fromBlocks_mulVec]
  simp

/-- One Backward Euler EMT time step from `(xₙ, yₙ)` to `(xₙ₁, yₙ₁)`:
`H_{Δt} *ᵥ (xₙ₁, yₙ₁) = Θ *ᵥ (xₙ, yₙ)`. -/
def emtStepEq (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R)
    (xₙ xₙ₁ : ιₓ → R) (yₙ yₙ₁ : ιᵧ → R) : Prop :=
  emtMatrix dt A B C D *ᵥ Sum.elim xₙ₁ yₙ₁ = emtRhsMatrix *ᵥ Sum.elim xₙ yₙ

/-- Definitional expansion of `LinearDae.emtStepEq`. -/
theorem emtStepEq_def (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R)
    (xₙ xₙ₁ : ιₓ → R) (yₙ yₙ₁ : ιᵧ → R) :
    emtStepEq dt A B C D xₙ xₙ₁ yₙ yₙ₁ ↔
      emtMatrix dt A B C D *ᵥ Sum.elim xₙ₁ yₙ₁ = emtRhsMatrix *ᵥ Sum.elim xₙ yₙ := Iff.rfl

/-- Block-equation characterization of the Backward Euler EMT linear system:
`(1 - Δt A) xₙ₁ + B yₙ₁ = xₙ` and `C xₙ₁ + D yₙ₁ = 0`. -/
theorem emtStepEq_iff_block (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R)
    (xₙ xₙ₁ : ιₓ → R) (yₙ yₙ₁ : ιᵧ → R) :
    emtStepEq dt A B C D xₙ xₙ₁ yₙ yₙ₁ ↔
      (1 - dt • A) *ᵥ xₙ₁ + B *ᵥ yₙ₁ = xₙ ∧ C *ᵥ xₙ₁ + D *ᵥ yₙ₁ = 0 := by
  rw [emtStepEq_def, emtMatrix_def, fromBlocks_mulVec, emtRhsMatrix_mulVec_elim]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨h1, h2⟩
    ext k
    cases k with
    | inl i => exact congrFun h1 i
    | inr j => exact congrFun h2 j

/-- Schur-complement invertibility of `H_{Δt}` when `D` is invertible (index-1 DAE):
`H_{Δt}` is invertible iff the Schur complement `(1 - Δt A) - B D⁻¹ C` is invertible. -/
theorem isUnit_emtMatrix_iff [DecidableEq ιᵧ] (dt : R) (A : Matrix ιₓ ιₓ R) (B : Matrix ιₓ ιᵧ R)
    (C : Matrix ιᵧ ιₓ R) (D : Matrix ιᵧ ιᵧ R) (hD : IsUnit D) :
    IsUnit (emtMatrix dt A B C D) ↔ IsUnit ((1 - dt • A) - B * D⁻¹ * C) := by
  have hDdet : IsUnit D.det := (isUnit_iff_isUnit_det _).mp hD
  let _ : Invertible D := hD.invertible
  have hinv : ⅟ D = D⁻¹ := Matrix.invOf_eq_nonsing_inv D
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, emtMatrix_def,
    Matrix.det_fromBlocks₂₂ (1 - dt • A) B C D, hinv]
  exact ⟨fun h ↦ isUnit_of_mul_isUnit_right h, fun h ↦ hDdet.mul h⟩

end EmtStep

/-! ### 2. Dynamic-Phasor (TS) Harmonic Expansion and Differentiation Property -/

section PhasorSignal

/-- Dynamic-phasor reconstruction `z(t) = ∑ k ∈ I, z_k(t) * exp(i * k * ω₀ * t)` for a finite
set of selected harmonics `I : Finset ℤ`. -/
noncomputable def phasorSignal (I : Finset ℤ) (ω₀ : ℝ) (z : ℤ → ℝ → ℂ) (t : ℝ) : ℂ :=
  ∑ k ∈ I, z k t * Complex.exp (Complex.I * ((k : ℝ) * ω₀ * t))

/-- Definitional expansion of `LinearDae.phasorSignal`. -/
theorem phasorSignal_def (I : Finset ℤ) (ω₀ : ℝ) (z : ℤ → ℝ → ℂ) (t : ℝ) :
    phasorSignal I ω₀ z t = ∑ k ∈ I, z k t * Complex.exp (Complex.I * ((k : ℝ) * ω₀ * t)) := rfl

@[simp, grind =]
theorem phasorSignal_empty (ω₀ : ℝ) (z : ℤ → ℝ → ℂ) (t : ℝ) :
    phasorSignal ∅ ω₀ z t = 0 := by
  simp [phasorSignal_def]

@[simp, grind =]
theorem phasorSignal_singleton (k : ℤ) (ω₀ : ℝ) (z : ℤ → ℝ → ℂ) (t : ℝ) :
    phasorSignal {k} ω₀ z t = z k t * Complex.exp (Complex.I * ((k : ℝ) * ω₀ * t)) := by
  simp [phasorSignal_def]

/-- Differential property of dynamic phasors (Section 2, eq. `shourick_contrib_TS`):
if each harmonic envelope `z k` has derivative `z' k` at `t`, then `z(t)` has derivative
`∑ k ∈ I, (z' k + i * k * ω₀ * z k t) * exp(i * k * ω₀ * t)`. -/
theorem hasDerivAt_phasorSignal (I : Finset ℤ) (ω₀ : ℝ) (z : ℤ → ℝ → ℂ) (z' : ℤ → ℂ) (t : ℝ)
    (hz : ∀ k ∈ I, HasDerivAt (z k) (z' k) t) :
    HasDerivAt (phasorSignal I ω₀ z)
      (∑ k ∈ I, (z' k + Complex.I * ((k : ℝ) * ω₀) * z k t) *
        Complex.exp (Complex.I * ((k : ℝ) * ω₀ * t))) t := by
  have hfn : phasorSignal I ω₀ z =
      fun s : ℝ ↦ ∑ k ∈ I, z k s * Complex.exp (Complex.I * ((k : ℝ) * ω₀ * s)) :=
    funext fun s ↦ phasorSignal_def I ω₀ z s
  rw [hfn]
  have hterm : ∀ k ∈ I,
      HasDerivAt (fun s : ℝ ↦ z k s * Complex.exp (Complex.I * ((k : ℝ) * ω₀ * s)))
        ((z' k + Complex.I * ((k : ℝ) * ω₀) * z k t) *
          Complex.exp (Complex.I * ((k : ℝ) * ω₀ * t))) t := by
    intro k hk
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) (1 : ℂ) t :=
      (hasDerivAt_id t).ofReal_comp
    have harg : HasDerivAt (fun s : ℝ ↦ Complex.I * ((k : ℝ) * ω₀ * (s : ℂ)))
        (Complex.I * ((k : ℝ) * ω₀)) t := by
      have h1 := hlin.const_mul (Complex.I * ((k : ℝ) * ω₀ : ℂ))
      convert h1 using 1
      · funext s; ring
      · ring
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * ((k : ℝ) * ω₀ * (s : ℂ))))
        (Complex.exp (Complex.I * ((k : ℝ) * ω₀ * (t : ℂ))) * (Complex.I * ((k : ℝ) * ω₀))) t :=
      harg.cexp
    have hmul := (hz k hk).mul hexp
    convert hmul using 1
    ring
  simpa using HasDerivAt.fun_sum (u := I) hterm

end PhasorSignal

/-! ### 3. Realified Dynamic-Phasor Block Matrix `H_TS` and Complex Equivalence -/

section TsBlockDefs

variable {n R : Type*} [CommRing R]

/-- Realified single-harmonic dynamic-phasor block matrix
`[[H_{ΔT}, -k ω₀ S], [k ω₀ S, H_{ΔT}]]` separating real and imaginary parts of harmonic `k`. -/
def phasorRealBlock (H S : Matrix n n R) (k : ℤ) (ω₀ : R) :
    Matrix (n ⊕ n) (n ⊕ n) R :=
  fromBlocks H (-((k : R) * ω₀) • S) (((k : R) * ω₀) • S) H

/-- Definitional expansion of `LinearDae.phasorRealBlock`. -/
theorem phasorRealBlock_def (H S : Matrix n n R) (k : ℤ) (ω₀ : R) :
    phasorRealBlock H S k ω₀ =
      fromBlocks H (-((k : R) * ω₀) • S) (((k : R) * ω₀) • S) H := rfl

@[simp, grind =]
theorem phasorRealBlock_zero (H S : Matrix n n R) (ω₀ : R) :
    phasorRealBlock H S 0 ω₀ = fromBlocks H 0 0 H := by
  simp [phasorRealBlock_def]

/-- Two-harmonic block-diagonal TS system matrix `H_TS` for harmonics `a, b : ℤ` (Section 2
unnumbered display, lines 134–157). -/
def tsTwoHarmonicMatrix (H S : Matrix n n R) (a b : ℤ) (ω₀ : R) :
    Matrix ((n ⊕ n) ⊕ (n ⊕ n)) ((n ⊕ n) ⊕ (n ⊕ n)) R :=
  fromBlocks (phasorRealBlock H S a ω₀) 0 0 (phasorRealBlock H S b ω₀)

/-- Definitional expansion of `LinearDae.tsTwoHarmonicMatrix`. -/
theorem tsTwoHarmonicMatrix_def (H S : Matrix n n R) (a b : ℤ) (ω₀ : R) :
    tsTwoHarmonicMatrix H S a b ω₀ =
      fromBlocks (phasorRealBlock H S a ω₀) 0 0 (phasorRealBlock H S b ω₀) := rfl

end TsBlockDefs

section ComplexToRealVec

variable {n : Type*}

/-- Split a complex vector `z : n → ℂ` into its real and imaginary parts `n ⊕ n → ℝ`. -/
def complexToRealVec (z : n → ℂ) : n ⊕ n → ℝ :=
  Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im)

/-- Definitional expansion of `LinearDae.complexToRealVec`. -/
theorem complexToRealVec_def (z : n → ℂ) :
    complexToRealVec z = Sum.elim (fun i ↦ (z i).re) (fun i ↦ (z i).im) := rfl

@[simp, grind =]
theorem complexToRealVec_inl (z : n → ℂ) (i : n) :
    complexToRealVec z (Sum.inl i) = (z i).re := rfl

@[simp, grind =]
theorem complexToRealVec_inr (z : n → ℂ) (i : n) :
    complexToRealVec z (Sum.inr i) = (z i).im := rfl

end ComplexToRealVec

section TsBlockTheorems

variable {n R : Type*} [Fintype n] [CommRing R]

/-- Block decoupling of `tsTwoHarmonicMatrix`: the two-harmonic linear system splits into two
independent single-harmonic systems for `k = a` and `k = b`. -/
theorem tsTwoHarmonicMatrix_mulVec_eq_iff (H S : Matrix n n R) (a b : ℤ) (ω₀ : R)
    (u v f g : n ⊕ n → R) :
    tsTwoHarmonicMatrix H S a b ω₀ *ᵥ Sum.elim u v = Sum.elim f g ↔
      phasorRealBlock H S a ω₀ *ᵥ u = f ∧ phasorRealBlock H S b ω₀ *ᵥ v = g := by
  rw [tsTwoHarmonicMatrix_def, fromBlocks_mulVec]
  simp only [zero_mulVec, add_zero, zero_add]
  constructor
  · intro h
    exact ⟨funext fun i ↦ congrFun h (Sum.inl i), funext fun j ↦ congrFun h (Sum.inr j)⟩
  · rintro ⟨h1, h2⟩
    ext k
    cases k with
    | inl i => exact congrFun h1 i
    | inr j => exact congrFun h2 j

/-- Complex-to-real harmonic matrix-vector isomorphism: applying the real `2n × 2n` block matrix
`phasorRealBlock H S k ω₀` to `(Re z, Im z)` agrees identically with applying the complex
`n × n` matrix `H + i k ω₀ S` to `z`. -/
theorem phasorRealBlock_mulVec_complexToRealVec (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ)
    (z : n → ℂ) :
    phasorRealBlock H S k ω₀ *ᵥ complexToRealVec z =
      complexToRealVec
        ((H.map Complex.ofReal +
          (Complex.I * ((k : ℝ) * ω₀ : ℂ)) • S.map Complex.ofReal) *ᵥ z) := by
  rw [phasorRealBlock_def, complexToRealVec_def, fromBlocks_mulVec]
  ext p
  cases p with
  | inl i =>
    simp only [Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, smul_mulVec,
      Pi.smul_apply, smul_eq_mul, neg_mul, mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Complex.re_sum, Complex.mul_re, Complex.add_re, Complex.add_im,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      complexToRealVec_inl]
    rw [Finset.mul_sum, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  | inr i =>
    simp only [Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr, Pi.add_apply, smul_mulVec,
      Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
      Matrix.map_apply, Complex.im_sum, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      complexToRealVec_inr]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring

/-- Complex matrix representation `(H + i k ω₀ S)` has determinant whose squared modulus equals
the determinant of the realified `2n × 2n` block `phasorRealBlock H S k ω₀`. -/
theorem det_phasorRealBlock_eq_normSq_det [DecidableEq n] (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ) :
    ((phasorRealBlock H S k ω₀).det : ℂ) =
      (H.map Complex.ofReal + (Complex.I * ((k : ℝ) * ω₀ : ℂ)) • S.map Complex.ofReal).det *
      (H.map Complex.ofReal - (Complex.I * ((k : ℝ) * ω₀ : ℂ)) • S.map Complex.ofReal).det := by
  set α : ℂ := ((k : ℝ) * ω₀ : ℂ)
  set Hc : Matrix n n ℂ := H.map Complex.ofReal
  set Sc : Matrix n n ℂ := S.map Complex.ofReal
  let U : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    fromBlocks 1 (Complex.I • 1) 1 ((-Complex.I) • 1)
  let Uinv : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
    ((2 : ℂ)⁻¹) • fromBlocks 1 1 ((-Complex.I) • 1) (Complex.I • 1)
  have hUinv : U * Uinv = 1 := by
    simp only [U, Uinv, fromBlocks_multiply, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul, Complex.I_mul_I]
    ext a b
    rcases a with i | i <;> rcases b with j | j <;>
      simp [fromBlocks, Matrix.one_apply] <;> ring
  have hconj : U * (phasorRealBlock H S k ω₀).map Complex.ofReal * Uinv =
      fromBlocks (Hc + (Complex.I * α) • Sc) 0 0 (Hc - (Complex.I * α) • Sc) := by
    have hmap : (phasorRealBlock H S k ω₀).map Complex.ofReal =
        fromBlocks Hc ((-α) • Sc) (α • Sc) Hc := by
      ext a b
      rcases a with i | i <;> rcases b with j | j <;>
        simp [phasorRealBlock_def, Hc, Sc, α]
    rw [hmap]
    simp only [U, Uinv, fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one,
      smul_mul_assoc, mul_smul_comm, smul_smul]
    ext a b
    rcases a with i | i <;> rcases b with j | j
    · simp only [fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      linear_combination -(Hc i j / 2) * Complex.I_sq
    · simp only [fromBlocks_apply₁₂, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply,
        smul_eq_mul]
      linear_combination (Hc i j / 2) * Complex.I_sq
    · simp only [fromBlocks_apply₂₁, Matrix.smul_apply, Matrix.add_apply, Matrix.zero_apply,
        smul_eq_mul]
      linear_combination (Hc i j / 2) * Complex.I_sq
    · simp only [fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
        smul_eq_mul]
      linear_combination -(Hc i j / 2) * Complex.I_sq
  have hdetU : U.det * Uinv.det = 1 := by
    rw [← det_mul, hUinv, det_one]
  have hmap_det : ((phasorRealBlock H S k ω₀).det : ℂ) =
      ((phasorRealBlock H S k ω₀).map Complex.ofReal).det := by
    simpa [RingHom.mapMatrix_apply] using
      (RingHom.map_det (algebraMap ℝ ℂ) (phasorRealBlock H S k ω₀))
  calc
    ((phasorRealBlock H S k ω₀).det : ℂ)
      = ((phasorRealBlock H S k ω₀).map Complex.ofReal).det := hmap_det
    _ = U.det * ((phasorRealBlock H S k ω₀).map Complex.ofReal).det * Uinv.det := by
          rw [mul_right_comm, hdetU, one_mul]
    _ = (U * (phasorRealBlock H S k ω₀).map Complex.ofReal * Uinv).det := by
          rw [det_mul, det_mul]
    _ = (fromBlocks (Hc + (Complex.I * α) • Sc) 0 0 (Hc - (Complex.I * α) • Sc)).det := by
          rw [hconj]
    _ = (Hc + (Complex.I * α) • Sc).det * (Hc - (Complex.I * α) • Sc).det := by
          rw [det_fromBlocks_zero₂₁]

end TsBlockTheorems

/-! ### 4. Realified Spectral Lifting and Complex-to-Real RAS/RMS Equivalence -/

section RealifiedSpectralLifting

variable {n : Type*}

/-- Complex single-harmonic dynamic-phasor matrix `H_c + i k ω₀ S_c`. -/
def phasorComplexMatrix (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ) : Matrix n n ℂ :=
  H.map Complex.ofReal + (Complex.I * ((k : ℝ) * ω₀ : ℂ)) • S.map Complex.ofReal

/-- Definitional expansion of `LinearDae.phasorComplexMatrix`. -/
theorem phasorComplexMatrix_def (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ) :
    phasorComplexMatrix H S k ω₀ =
      H.map Complex.ofReal + (Complex.I * ((k : ℝ) * ω₀ : ℂ)) • S.map Complex.ofReal := rfl

/-- Negating the harmonic index `k` conjugates every entry of `phasorComplexMatrix H S k ω₀`. -/
theorem phasorComplexMatrix_neg_eq_map_conj (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ) :
    phasorComplexMatrix H S (-k) ω₀ = (phasorComplexMatrix H S k ω₀).map (starRingEnd ℂ) := by
  ext i j; simp only [phasorComplexMatrix_def, Matrix.add_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
    Int.cast_neg, Complex.ofReal_neg]; ring

/-- `phasorRealBlock H S k ω₀` is invertible iff `phasorComplexMatrix H S k ω₀` is invertible. -/
theorem isUnit_phasorRealBlock_iff [Fintype n] [DecidableEq n]
    (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ) :
    IsUnit (phasorRealBlock H S k ω₀) ↔ IsUnit (phasorComplexMatrix H S k ω₀) := by
  have hdet := det_phasorRealBlock_eq_normSq_det H S k ω₀
  rw [← phasorComplexMatrix_def, show H.map Complex.ofReal - (Complex.I * ((k : ℝ) * ω₀ : ℂ)) •
        S.map Complex.ofReal = (phasorComplexMatrix H S k ω₀).map (starRingEnd ℂ) from by
      ext i j; simp only [phasorComplexMatrix_def, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_add, map_mul, Complex.conj_ofReal,
        Complex.conj_I]; ring,
    show ((phasorComplexMatrix H S k ω₀).map (starRingEnd ℂ)).det =
        starRingEnd ℂ (phasorComplexMatrix H S k ω₀).det from by
      simpa [RingHom.mapMatrix_apply] using
        (RingHom.map_det (starRingEnd ℂ) (phasorComplexMatrix H S k ω₀)).symm] at hdet
  rw [isUnit_iff_isUnit_det, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero]
  refine ⟨fun h h0 ↦ h (Complex.ofReal_eq_zero.mp (by rw [hdet, h0, zero_mul])), fun h h0 ↦ h ?_⟩
  rcases mul_eq_zero.mp (by rw [← hdet, h0, Complex.ofReal_zero]) with h1 | h2
  · exact h1
  · exact (map_eq_zero (starRingEnd ℂ)).mp h2

/-- Positive-frequency complex eigenmode embedding `z ↦ (z, -i z)` into `n ⊕ n → ℂ`. -/
def embedPlus (z : n → ℂ) : n ⊕ n → ℂ := Sum.elim z ((-Complex.I) • z)
/-- Negative-frequency complex eigenmode embedding `z ↦ (z, i z)` into `n ⊕ n → ℂ`. -/
def embedMinus (z : n → ℂ) : n ⊕ n → ℂ := Sum.elim z (Complex.I • z)
/-- Projection onto the positive-frequency eigenmode subspace `(v_L + i v_R) / 2`. -/
noncomputable def projPlus (v : n ⊕ n → ℂ) : n → ℂ :=
  fun i ↦ (v (Sum.inl i) + Complex.I * v (Sum.inr i)) / 2
/-- Projection onto the negative-frequency eigenmode subspace `(v_L - i v_R) / 2`. -/
noncomputable def projMinus (v : n ⊕ n → ℂ) : n → ℂ :=
  fun i ↦ (v (Sum.inl i) - Complex.I * v (Sum.inr i)) / 2

/-- `projPlus` is a left inverse to `embedPlus`. -/
@[simp, grind =] theorem projPlus_embedPlus (z : n → ℂ) : projPlus (embedPlus z) = z := by
  ext i; simp only [projPlus, embedPlus, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  linear_combination -(z i / 2) * Complex.I_sq
/-- `projPlus` annihilates the image of `embedMinus`. -/
@[simp, grind =] theorem projPlus_embedMinus (z : n → ℂ) : projPlus (embedMinus z) = 0 := by
  ext i; simp only [projPlus, embedMinus, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]; linear_combination (z i / 2) * Complex.I_sq
/-- `projMinus` annihilates the image of `embedPlus`. -/
@[simp, grind =] theorem projMinus_embedPlus (z : n → ℂ) : projMinus (embedPlus z) = 0 := by
  ext i; simp only [projMinus, embedPlus, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]; linear_combination (z i / 2) * Complex.I_sq
/-- `projMinus` is a left inverse to `embedMinus`. -/
@[simp, grind =] theorem projMinus_embedMinus (z : n → ℂ) : projMinus (embedMinus z) = z := by
  ext i; simp only [projMinus, embedMinus, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  linear_combination -(z i / 2) * Complex.I_sq
/-- Injectivity of `embedPlus`. -/
theorem embedPlus_injective : Function.Injective (embedPlus (n := n)) :=
  Function.LeftInverse.injective projPlus_embedPlus
/-- Injectivity of `embedMinus`. -/
theorem embedMinus_injective : Function.Injective (embedMinus (n := n)) :=
  Function.LeftInverse.injective projMinus_embedMinus
/-- Direct-sum decomposition of `n ⊕ n → ℂ` into the images of `embedPlus` and `embedMinus`. -/
theorem embedPlus_add_embedMinus (v : n ⊕ n → ℂ) :
    embedPlus (projPlus v) + embedMinus (projMinus v) = v := by
  ext p; rcases p with i | i
  · simp only [Pi.add_apply, embedPlus, embedMinus, projPlus, projMinus, Sum.elim_inl]; ring
  · simp only [Pi.add_apply, embedPlus, embedMinus, projPlus, projMinus, Sum.elim_inr,
      Pi.smul_apply, smul_eq_mul]; linear_combination -(v (Sum.inr i)) * Complex.I_sq

private lemma embedPlus_add (u v : n → ℂ) : embedPlus (u + v) = embedPlus u + embedPlus v := by
  ext p; rcases p with i | i <;> simp [embedPlus]
private lemma embedPlus_smul (c : ℂ) (u : n → ℂ) : embedPlus (c • u) = c • embedPlus u := by
  ext p; rcases p with i | i <;> simp [embedPlus, mul_left_comm]
private lemma embedMinus_smul (c : ℂ) (u : n → ℂ) : embedMinus (c • u) = c • embedMinus u := by
  ext p; rcases p with i | i <;> simp [embedMinus, mul_left_comm]
private lemma mulVec_embedMinus_of_embedPlus [Fintype n]
    {R : Matrix (n ⊕ n) (n ⊕ n) ℝ} {C : Matrix n n ℂ}
    (h : ∀ z, R.map Complex.ofReal *ᵥ embedPlus z = embedPlus (C *ᵥ z)) (z : n → ℂ) :
    R.map Complex.ofReal *ᵥ embedMinus z = embedMinus (C.map (starRingEnd ℂ) *ᵥ z) := by
  have hconj : ∀ (w : n → ℂ) p,
      starRingEnd ℂ (embedPlus w p) = embedMinus (fun i ↦ starRingEnd ℂ (w i)) p := fun w p ↦ by
    rcases p with i | i <;> simp [embedPlus, embedMinus, Complex.conj_I]
  ext p; have hp := congrFun (congrArg (fun v p ↦ starRingEnd ℂ (v p))
    (h fun i ↦ starRingEnd ℂ (z i))) p
  simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
    Complex.conj_ofReal, hconj, starRingEnd_self_apply] at hp
  exact hp

/-- Action of the complexified `phasorRealBlock H S k ω₀` on `embedPlus z`. -/
theorem phasorRealBlock_map_mulVec_embedPlus [Fintype n]
    (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ) (z : n → ℂ) :
    (phasorRealBlock H S k ω₀).map Complex.ofReal *ᵥ embedPlus z =
      embedPlus (phasorComplexMatrix H S k ω₀ *ᵥ z) := by
  ext p; rcases p with i | i
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, phasorRealBlock_def,
      fromBlocks_apply₁₁, fromBlocks_apply₁₂, Matrix.smul_apply, smul_eq_mul, embedPlus,
      Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, phasorComplexMatrix_def, Matrix.add_apply,
      Complex.ofReal_neg, Complex.ofReal_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  · simp only [mulVec, dotProduct, Fintype.sum_sum_type, Matrix.map_apply, phasorRealBlock_def,
      fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.smul_apply, smul_eq_mul, embedPlus,
      Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, phasorComplexMatrix_def, Matrix.add_apply,
      Complex.ofReal_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      linear_combination (((k : ℝ) * ω₀ : ℂ) * (S i j : ℂ) * z j) * Complex.I_sq

/-- Action of the complexified `phasorRealBlock H S k ω₀` on `embedMinus z`. -/
theorem phasorRealBlock_map_mulVec_embedMinus [Fintype n]
    (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ) (z : n → ℂ) :
    (phasorRealBlock H S k ω₀).map Complex.ofReal *ᵥ embedMinus z =
      embedMinus (phasorComplexMatrix H S (-k) ω₀ *ᵥ z) := by
  rw [phasorComplexMatrix_neg_eq_map_conj]
  exact mulVec_embedMinus_of_embedPlus (phasorRealBlock_map_mulVec_embedPlus H S k ω₀) z

private def disjSumEquiv (W : Finset n) :
    {p : n ⊕ n // p ∈ W.disjSum W} ≃ {i : n // i ∈ W} ⊕ {i : n // i ∈ W} where
  toFun | ⟨Sum.inl i, h⟩ => Sum.inl ⟨i, Finset.inl_mem_disjSum.mp h⟩
        | ⟨Sum.inr i, h⟩ => Sum.inr ⟨i, Finset.inr_mem_disjSum.mp h⟩
  invFun | Sum.inl ⟨i, h⟩ => ⟨Sum.inl i, Finset.inl_mem_disjSum.mpr h⟩
         | Sum.inr ⟨i, h⟩ => ⟨Sum.inr i, Finset.inr_mem_disjSum.mpr h⟩
  left_inv := by rintro ⟨i | i, h⟩ <;> rfl
  right_inv := by rintro (⟨i, h⟩ | ⟨i, h⟩) <;> rfl

private lemma map_mul_ringHom {ι κ μ R S : Type*} [Fintype κ] [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix ι κ R) (B : Matrix κ μ R) : (A * B).map f = A.map f * B.map f := by
  ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma rasSubdomainOp_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R) (W O E : Finset ι)
    (hW : IsUnit (subdomainMatrix A W)) :
    (rasSubdomainOp A W O E).map f = rasSubdomainOp (A.map f) W O E := by
  have hdet := (isUnit_iff_isUnit_det (subdomainMatrix A W)).mp hW
  have hfdet : IsUnit ((subdomainMatrix A W).map f).det := by
    simpa [RingHom.mapMatrix_apply, RingHom.map_det] using hdet.map f
  have hinv : (subdomainMatrix A W)⁻¹.map f = ((subdomainMatrix A W).map f)⁻¹ := by
    have hmul : (subdomainMatrix A W).map f * (subdomainMatrix A W)⁻¹.map f = 1 := by
      simpa [RingHom.mapMatrix_apply, map_mul, map_one] using
        congrArg f.mapMatrix (Matrix.mul_nonsing_inv (subdomainMatrix A W) hdet)
    calc (subdomainMatrix A W)⁻¹.map f = (((subdomainMatrix A W).map f)⁻¹ *
            (subdomainMatrix A W).map f) * (subdomainMatrix A W)⁻¹.map f := by
          rw [Matrix.nonsing_inv_mul _ hfdet, Matrix.one_mul]
      _ = ((subdomainMatrix A W).map f)⁻¹ := by rw [Matrix.mul_assoc, hmul, Matrix.mul_one]
  rw [rasSubdomainOp_def, rasSubdomainOp_def,
    show ∀ X : Matrix ι ι R, (-X).map f = -(X.map f) from fun X ↦ by ext i j; simp]
  simp only [map_mul_ringHom, hinv,
    show ((pouRestrict W O : Matrix _ _ R)ᵀ).map f = (pouRestrict W O : Matrix _ _ S)ᵀ from by
      ext i j; simp only [Matrix.map_apply, transpose_apply, pouRestrict_apply]; split_ifs <;>
        simp,
    show (indexRestrict E : Matrix _ _ R).map f = indexRestrict E from by
      ext i j; simp only [Matrix.map_apply, indexRestrict_apply]; split_ifs <;> simp,
    show (subdomainMatrix A W).map f = subdomainMatrix (A.map f) W from by
      ext i j; simp [subdomainMatrix_apply],
    show (couplingMatrix A W E).map f = couplingMatrix (A.map f) W E from by
      ext i j; simp [couplingMatrix_apply]]

private lemma rmsErrorOp_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (A : Matrix ι ι R) (W₁ O₁ E₁ W₂ O₂ E₂ : Finset ι)
    (hW₁ : IsUnit (subdomainMatrix A W₁)) (hW₂ : IsUnit (subdomainMatrix A W₂)) :
    (rmsErrorOp A W₁ O₁ E₁ W₂ O₂ E₂).map f = rmsErrorOp (A.map f) W₁ O₁ E₁ W₂ O₂ E₂ := by
  rw [rmsErrorOp_def, rmsErrorOp_def]
  simp only [show ∀ X Y : Matrix ι ι R, (X + Y).map f = X.map f + Y.map f from fun X Y ↦ by
      ext i j; simp, map_mul_ringHom, rasSubdomainOp_map f A _ _ _ hW₁,
    rasSubdomainOp_map f A _ _ _ hW₂,
    show (coordProj O₂ : Matrix ι ι R).map f = coordProj O₂ from by
      ext i j; simp [coordProj_def, Matrix.diagonal_apply]; split_ifs <;> simp]

section DoubledSubdomains

variable [Fintype n] [DecidableEq n] (H S : Matrix n n ℝ) (k : ℤ) (ω₀ : ℝ)

private lemma coordProj_disjSum_mulVec_embedPlus (O : Finset n) (z : n → ℂ) :
    (coordProj (O.disjSum O) : Matrix (n ⊕ n) (n ⊕ n) ℂ) *ᵥ embedPlus z =
      embedPlus ((coordProj O : Matrix n n ℂ) *ᵥ z) := by
  ext p; rcases p with i | i <;> by_cases hi : i ∈ O <;> simp [coordProj_mulVec, embedPlus, hi]

/-- Doubled subdomain invertibility equivalence between `phasorRealBlock` and
`phasorComplexMatrix`. -/
theorem isUnit_subdomainMatrix_phasorRealBlock_iff (W : Finset n) :
    IsUnit (subdomainMatrix (phasorRealBlock H S k ω₀) (W.disjSum W)) ↔
      IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W) := by
  have hreidx : (subdomainMatrix (phasorRealBlock H S k ω₀) (W.disjSum W)).reindex
      (disjSumEquiv W) (disjSumEquiv W) =
      phasorRealBlock (subdomainMatrix H W) (subdomainMatrix S W) k ω₀ := by
    ext a b; rcases a with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases b with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
      simp [disjSumEquiv, Matrix.reindex_apply, subdomainMatrix_apply, phasorRealBlock_def]
  rw [show subdomainMatrix (phasorComplexMatrix H S k ω₀) W =
      phasorComplexMatrix (subdomainMatrix H W) (subdomainMatrix S W) k ω₀ from by
        ext ⟨i, hi⟩ ⟨j, hj⟩; simp [subdomainMatrix_apply, phasorComplexMatrix_def],
    isUnit_iff_isUnit_det, ← Matrix.det_reindex_self (disjSumEquiv W), hreidx,
    ← isUnit_iff_isUnit_det, isUnit_phasorRealBlock_iff]

private lemma rasSubdomainOp_complexMap_mulVec_embedPlus (W O E : Finset n)
    (hW : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W)) (z : n → ℂ) :
    rasSubdomainOp ((phasorRealBlock H S k ω₀).map (algebraMap ℝ ℂ))
        (W.disjSum W) (O.disjSum O) (E.disjSum E) *ᵥ embedPlus z =
      embedPlus (rasSubdomainOp (phasorComplexMatrix H S k ω₀) W O E *ᵥ z) := by
  set M := phasorRealBlock H S k ω₀; set Mc := M.map (algebraMap ℝ ℂ)
  set A := phasorComplexMatrix H S k ω₀
  set W₂ := W.disjSum W; set O₂ := O.disjSum O; set E₂ := E.disjSum E
  have hir : ∀ (U : Finset n) (v : n → ℂ), (indexRestrict (U.disjSum U) : Matrix _ _ ℂ) *ᵥ
      embedPlus v = embedPlus ((indexRestrict U : Matrix _ _ ℂ) *ᵥ v) ∘ disjSumEquiv U := fun U v ↦
    by ext ⟨p, hp⟩; rcases p with j | j <;> simp [indexRestrict_mulVec, disjSumEquiv, embedPlus]
  have hirt : ∀ (U : Finset n) (u : {i // i ∈ U} → ℂ),
      (indexRestrict (U.disjSum U) : Matrix _ _ ℂ)ᵀ *ᵥ (embedPlus u ∘ disjSumEquiv U) =
        embedPlus ((indexRestrict U : Matrix _ _ ℂ)ᵀ *ᵥ u) := fun U u ↦ by
    ext p; rcases p with j | j <;> by_cases hj : j ∈ U <;>
      simp [indexRestrict_transpose_mulVec, disjSumEquiv, embedPlus, hj]
  have hcoup : ∀ (U V : Finset n) (u : {j // j ∈ V} → ℂ),
      couplingMatrix Mc (U.disjSum U) (V.disjSum V) *ᵥ (embedPlus u ∘ disjSumEquiv V) =
        embedPlus (couplingMatrix A U V *ᵥ u) ∘ disjSumEquiv U := fun U V u ↦ by
    rw [couplingMatrix_def, couplingMatrix_def, ← mulVec_mulVec, ← mulVec_mulVec, hirt,
      show Mc *ᵥ embedPlus ((indexRestrict V : Matrix _ _ ℂ)ᵀ *ᵥ u) =
        M.map Complex.ofReal *ᵥ embedPlus ((indexRestrict V : Matrix _ _ ℂ)ᵀ *ᵥ u) from rfl,
      phasorRealBlock_map_mulVec_embedPlus, hir, mulVec_mulVec, mulVec_mulVec]
  have hpou : ∀ {ι : Type _} [Fintype ι] [DecidableEq ι] (U P : Finset ι),
      (pouRestrict U P : Matrix _ _ ℂ)ᵀ = coordProj P * (indexRestrict U : Matrix _ _ ℂ)ᵀ :=
    fun U P ↦ by ext j i; by_cases hj : j ∈ P <;>
      simp [pouRestrict_apply, coordProj_def, Matrix.diagonal_mul, indexRestrict_apply, hj]
  rw [rasSubdomainOp_def, rasSubdomainOp_def]; simp only [neg_mulVec, ← mulVec_mulVec]
  set y := (subdomainMatrix A W)⁻¹ *ᵥ (couplingMatrix A W E *ᵥ (indexRestrict E *ᵥ z))
  have hsol : subdomainMatrix Mc W₂ *ᵥ (embedPlus y ∘ disjSumEquiv W) =
      couplingMatrix Mc W₂ E₂ *ᵥ ((indexRestrict E₂ : Matrix _ _ ℂ) *ᵥ embedPlus z) := by
    rw [hir, show subdomainMatrix Mc W₂ = couplingMatrix Mc W₂ W₂ from by
        ext p q; simp [subdomainMatrix_apply, couplingMatrix_apply],
      hcoup, hcoup, show couplingMatrix A W W = subdomainMatrix A W from by
        ext p q; simp [subdomainMatrix_apply, couplingMatrix_apply]]
    dsimp only [y]
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hW), one_mulVec]
  rw [show (subdomainMatrix Mc W₂)⁻¹ *ᵥ
      (couplingMatrix Mc W₂ E₂ *ᵥ ((indexRestrict E₂ : Matrix _ _ ℂ) *ᵥ embedPlus z)) =
      embedPlus y ∘ disjSumEquiv W from by
        rw [← hsol, mulVec_mulVec, Matrix.nonsing_inv_mul _ (by
          rw [show subdomainMatrix Mc W₂ = (subdomainMatrix M W₂).map (algebraMap ℝ ℂ) from by
            ext p q; simp [subdomainMatrix_apply, Mc]]
          simpa [RingHom.mapMatrix_apply, RingHom.map_det] using
            ((isUnit_iff_isUnit_det _).mp
              ((isUnit_subdomainMatrix_phasorRealBlock_iff H S k ω₀ W).mpr hW)).map
              (algebraMap ℝ ℂ)), one_mulVec],
    hpou W₂ O₂, hpou W O, ← mulVec_mulVec, ← mulVec_mulVec, hirt,
      coordProj_disjSum_mulVec_embedPlus]
  ext p; rcases p with i | i <;> simp [embedPlus]

/-- Complexified RAS subdomain operator lifting on `embedPlus z`. -/
theorem rasSubdomainOp_phasorRealBlock_map_mulVec_embedPlus (W O E : Finset n)
    (hW : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W)) (z : n → ℂ) :
    (rasSubdomainOp (phasorRealBlock H S k ω₀)
        (W.disjSum W) (O.disjSum O) (E.disjSum E)).map Complex.ofReal *ᵥ embedPlus z =
      embedPlus (rasSubdomainOp (phasorComplexMatrix H S k ω₀) W O E *ᵥ z) := by
  change (rasSubdomainOp (phasorRealBlock H S k ω₀)
      (W.disjSum W) (O.disjSum O) (E.disjSum E)).map (algebraMap ℝ ℂ) *ᵥ embedPlus z = _
  rw [rasSubdomainOp_map (algebraMap ℝ ℂ) _ _ _ _
    ((isUnit_subdomainMatrix_phasorRealBlock_iff H S k ω₀ W).mpr hW)]
  exact rasSubdomainOp_complexMap_mulVec_embedPlus H S k ω₀ W O E hW z

/-- Complexified RAS subdomain operator lifting on `embedMinus z`. -/
theorem rasSubdomainOp_phasorRealBlock_map_mulVec_embedMinus (W O E : Finset n)
    (hW : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W)) (z : n → ℂ) :
    (rasSubdomainOp (phasorRealBlock H S k ω₀)
        (W.disjSum W) (O.disjSum O) (E.disjSum E)).map Complex.ofReal *ᵥ embedMinus z =
      embedMinus (rasSubdomainOp (phasorComplexMatrix H S (-k) ω₀) W O E *ᵥ z) := by
  rw [phasorComplexMatrix_neg_eq_map_conj,
    ← rasSubdomainOp_map (starRingEnd ℂ) (phasorComplexMatrix H S k ω₀) W O E hW]
  exact mulVec_embedMinus_of_embedPlus
    (rasSubdomainOp_phasorRealBlock_map_mulVec_embedPlus H S k ω₀ W O E hW) z

/-- Complexified two-subdomain RMS error operator lifting on `embedPlus z`. -/
theorem rmsErrorOp_phasorRealBlock_map_mulVec_embedPlus (W₁ O₁ E₁ W₂ O₂ E₂ : Finset n)
    (hW₁ : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W₁))
    (hW₂ : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W₂)) (z : n → ℂ) :
    (rmsErrorOp (phasorRealBlock H S k ω₀)
        (W₁.disjSum W₁) (O₁.disjSum O₁) (E₁.disjSum E₁)
        (W₂.disjSum W₂) (O₂.disjSum O₂) (E₂.disjSum E₂)).map Complex.ofReal *ᵥ embedPlus z =
      embedPlus (rmsErrorOp (phasorComplexMatrix H S k ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z) := by
  change (rmsErrorOp (phasorRealBlock H S k ω₀) (W₁.disjSum W₁) (O₁.disjSum O₁) (E₁.disjSum E₁)
      (W₂.disjSum W₂) (O₂.disjSum O₂) (E₂.disjSum E₂)).map (algebraMap ℝ ℂ) *ᵥ embedPlus z = _
  rw [rmsErrorOp_map (algebraMap ℝ ℂ) _ _ _ _ _ _ _
    ((isUnit_subdomainMatrix_phasorRealBlock_iff H S k ω₀ W₁).mpr hW₁)
    ((isUnit_subdomainMatrix_phasorRealBlock_iff H S k ω₀ W₂).mpr hW₂),
    rmsErrorOp_def, rmsErrorOp_def]
  simp only [add_mulVec, ← mulVec_mulVec]
  rw [rasSubdomainOp_complexMap_mulVec_embedPlus H S k ω₀ W₁ O₁ E₁ hW₁ z,
    coordProj_disjSum_mulVec_embedPlus O₂ z, ← embedPlus_add,
    rasSubdomainOp_complexMap_mulVec_embedPlus H S k ω₀ W₂ O₂ E₂ hW₂, ← embedPlus_add]

/-- Complexified two-subdomain RMS error operator lifting on `embedMinus z`. -/
theorem rmsErrorOp_phasorRealBlock_map_mulVec_embedMinus (W₁ O₁ E₁ W₂ O₂ E₂ : Finset n)
    (hW₁ : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W₁))
    (hW₂ : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W₂)) (z : n → ℂ) :
    (rmsErrorOp (phasorRealBlock H S k ω₀)
        (W₁.disjSum W₁) (O₁.disjSum O₁) (E₁.disjSum E₁)
        (W₂.disjSum W₂) (O₂.disjSum O₂) (E₂.disjSum E₂)).map Complex.ofReal *ᵥ embedMinus z =
      embedMinus (rmsErrorOp (phasorComplexMatrix H S (-k) ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z) := by
  rw [phasorComplexMatrix_neg_eq_map_conj,
    ← rmsErrorOp_map (starRingEnd ℂ) (phasorComplexMatrix H S k ω₀) _ _ _ _ _ _ hW₁ hW₂]
  exact mulVec_embedMinus_of_embedPlus
    (rmsErrorOp_phasorRealBlock_map_mulVec_embedPlus H S k ω₀ W₁ O₁ E₁ W₂ O₂ E₂ hW₁ hW₂) z

/-- Exact complex spectrum equivalence for the realified `2n × 2n` RMS error operator: `μ : ℂ`
is an eigenvalue iff it is an eigenvalue of the complex `n × n` RMS error operator at harmonic
`k` or at harmonic `-k`. -/
theorem rmsErrorOp_phasorRealBlock_eigenvalue_iff (W₁ O₁ E₁ W₂ O₂ E₂ : Finset n)
    (hW₁ : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W₁))
    (hW₂ : IsUnit (subdomainMatrix (phasorComplexMatrix H S k ω₀) W₂)) (μ : ℂ) :
    (∃ v : n ⊕ n → ℂ, v ≠ 0 ∧
        (rmsErrorOp (phasorRealBlock H S k ω₀)
          (W₁.disjSum W₁) (O₁.disjSum O₁) (E₁.disjSum E₁)
          (W₂.disjSum W₂) (O₂.disjSum O₂) (E₂.disjSum E₂)).map Complex.ofReal *ᵥ v = μ • v) ↔
      (∃ z : n → ℂ, z ≠ 0 ∧
          rmsErrorOp (phasorComplexMatrix H S k ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z = μ • z) ∨
      (∃ z : n → ℂ, z ≠ 0 ∧
          rmsErrorOp (phasorComplexMatrix H S (-k) ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z = μ • z) := by
  have hP := rmsErrorOp_phasorRealBlock_map_mulVec_embedPlus H S k ω₀ W₁ O₁ E₁ W₂ O₂ E₂ hW₁ hW₂
  have hM := rmsErrorOp_phasorRealBlock_map_mulVec_embedMinus H S k ω₀ W₁ O₁ E₁ W₂ O₂ E₂ hW₁ hW₂
  have heP0 : embedPlus (0 : n → ℂ) = 0 := by ext p; rcases p with i | i <;> simp [embedPlus]
  have heM0 : embedMinus (0 : n → ℂ) = 0 := by ext p; rcases p with i | i <;> simp [embedMinus]
  constructor
  · rintro ⟨v, hv0, hveig⟩
    set z₁ := projPlus v; set z₂ := projMinus v
    have hv : embedPlus z₁ + embedMinus z₂ = v := embedPlus_add_embedMinus v
    have hsplit : embedPlus (rmsErrorOp (phasorComplexMatrix H S k ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z₁) +
        embedMinus (rmsErrorOp (phasorComplexMatrix H S (-k) ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z₂) =
        embedPlus (μ • z₁) + embedMinus (μ • z₂) := by
      rw [← hP z₁, ← hM z₂, ← mulVec_add, hv, hveig, ← hv, smul_add,
        embedPlus_smul, embedMinus_smul]
    have h1 : rmsErrorOp (phasorComplexMatrix H S k ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z₁ = μ • z₁ := by
      simpa only [show ∀ u w : n ⊕ n → ℂ, projPlus (u + w) = projPlus u + projPlus w from
          fun u w ↦ by ext i; simp only [projPlus, Pi.add_apply]; ring,
        projPlus_embedPlus, projPlus_embedMinus, add_zero] using congrArg projPlus hsplit
    have h2 : rmsErrorOp (phasorComplexMatrix H S (-k) ω₀) W₁ O₁ E₁ W₂ O₂ E₂ *ᵥ z₂ = μ • z₂ := by
      simpa only [show ∀ u w : n ⊕ n → ℂ, projMinus (u + w) = projMinus u + projMinus w from
          fun u w ↦ by ext i; simp only [projMinus, Pi.add_apply]; ring,
        projMinus_embedPlus, projMinus_embedMinus, zero_add] using congrArg projMinus hsplit
    by_cases hz₁ : z₁ = 0
    · exact Or.inr ⟨z₂, fun hz₂ ↦ hv0 (by rw [← hv, hz₁, hz₂, heP0, heM0, add_zero]), h2⟩
    · exact Or.inl ⟨z₁, hz₁, h1⟩
  · rintro (⟨z, hz0, hzeig⟩ | ⟨z, hz0, hzeig⟩)
    · exact ⟨embedPlus z, fun h ↦ hz0 (embedPlus_injective (h.trans heP0.symm)), by
        rw [hP z, hzeig, embedPlus_smul]⟩
    · exact ⟨embedMinus z, fun h ↦ hz0 (embedMinus_injective (h.trans heM0.symm)), by
        rw [hM z, hzeig, embedMinus_smul]⟩

end DoubledSubdomains

end RealifiedSpectralLifting

end Papers.arxiv_2102_02507.LinearDae
