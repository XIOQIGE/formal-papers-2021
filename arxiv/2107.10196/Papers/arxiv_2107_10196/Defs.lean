module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raja Selvarajan, Vivek Dixit, Xingshan Cui,
   Travis S. Humble, Sabre Kais, "Prime Factorization Using Quantum Variational Imaginary Time
   Evolution", arXiv:2107.10196, https://arxiv.org/abs/2107.10196. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Clifford
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Shared Quantum-State and Pauli-Rotation Definitions

Shared cross-module definitions for the formalization of *Prime Factorization Using Quantum
Variational Imaginary Time Evolution* (`arXiv:2107.10196`), built directly on `Mathlib` and
`CslibFrontier`'s quantum circuit and Pauli operator carriers.

## Main definitions

- `expectation`, `IsRealAmplitude`, `HasRealEntries`, `uniformSuperposition`
- `rotX`, `rotY`, `rotZ` and unitary gates `rotXGate`, `rotYGate`, `rotZGate` (Sections 2 & 5)

## Main results

- `expectation_smul_real`, `expectation_of_eigenvector`, `expectation_eq_sum_coords`: semantic API
  for expectation values of matrix observables.
- `isRealAmplitude_uniformSuperposition`, `norm_uniformSuperposition`,
  `uniformSuperposition_ne_zero`: normalization and real-amplitude properties of `|+⋯+⟩`.
- `hasRealEntries_rotY`, `rotY_zero`, `rotX_mem_unitaryGroup`, `rotY_mem_unitaryGroup`,
  `rotZ_mem_unitaryGroup`, `rotYGate_zero`: unitarity and real-entry structure of Pauli rotations.
-/

public section

namespace Papers.arxiv_2107_10196

open scoped InnerProductSpace Matrix
open Cslib Cslib.Quantum

section StatesAndExpectation

variable {ι κ : Type*}

/-- Real part of the expectation value `⟨ψ | H | ψ⟩` of a matrix operator `H` in state `ψ`.
For Hermitian `H`, the inner product `⟪ψ, H ψ⟫_ℂ` is real and equals `(expectation H ψ : ℂ)`. -/
@[expose] noncomputable def expectation [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : ℝ :=
  (⟪ψ, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ⟫_ℂ).re

/-- Scaling a state by a real scalar `c` scales `expectation H` by `c²`. -/
theorem expectation_smul_real [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (c : ℝ) (ψ : EuclideanSpace ℂ ι) :
    expectation H ((c : ℂ) • ψ) = c ^ 2 * expectation H ψ := by
  simp only [expectation, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, sq]

/-- Expectation value of `H` on an eigenvector `H ψ = λ ψ` with real eigenvalue `λ`. -/
theorem expectation_of_eigenvector [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℂ} {ψ : EuclideanSpace ℂ ι} {lam : ℝ}
    (h : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ = (lam : ℂ) • ψ) :
    expectation H ψ = lam * ‖ψ‖ ^ 2 := by
  simp only [expectation, h, inner_smul_right, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Coordinate sum formula for `expectation H ψ`. -/
theorem expectation_eq_sum_coords [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) :
    expectation H ψ =
      (∑ x : ι, (starRingEnd ℂ) (ψ.ofLp x) *
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) H ψ).ofLp x).re := by
  simp only [expectation, PiLp.inner_apply, RCLike.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

/-- Predicate asserting that a state vector `ψ` has purely real computational-basis amplitudes
(Section 5, `main.tex:188`). -/
@[expose] def IsRealAmplitude (ψ : EuclideanSpace ℂ ι) : Prop :=
  ∀ x : ι, (ψ.ofLp x).im = 0

/-- Predicate asserting that every matrix entry of `A` has vanishing imaginary part. -/
@[expose] def HasRealEntries (A : Matrix ι κ ℂ) : Prop :=
  ∀ i j, (A i j).im = 0

/-- The `n`-qubit uniform superposition `|+⋯+⟩ = 2^(-n/2) ∑_x |x⟩` (Sections 3 & 7,
`main.tex:133, 339`). -/
noncomputable def uniformSuperposition (n : ℕ) : Qubits n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ))

/-- Entrywise amplitude of the uniform superposition `|+⋯+⟩`. -/
theorem uniformSuperposition_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformSuperposition n).ofLp x = (((Real.sqrt ((2 : ℝ) ^ n))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- The uniform superposition `|+⋯+⟩` has purely real computational-basis amplitudes. -/
theorem isRealAmplitude_uniformSuperposition (n : ℕ) :
    IsRealAmplitude (uniformSuperposition n) := by
  intro x
  simp [uniformSuperposition_apply]

/-- The uniform superposition `|+⋯+⟩` is normalized to unit norm. -/
theorem norm_uniformSuperposition (n : ℕ) : ‖uniformSuperposition n‖ = 1 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hsq : ‖uniformSuperposition n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_bool]
    simp only [uniformSuperposition_apply, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
      Real.sq_sqrt hpos.le, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
    exact mul_inv_cancel₀ hpos.ne'
  nlinarith [norm_nonneg (uniformSuperposition n)]

/-- The uniform superposition `|+⋯+⟩` is nonzero. -/
theorem uniformSuperposition_ne_zero (n : ℕ) : uniformSuperposition n ≠ 0 := by
  intro h
  have := norm_uniformSuperposition n
  simp [h] at this

end StatesAndExpectation

section RotationGates

/-- Single-qubit `X`-rotation `R_x(θ) = cos(θ/2) I - i sin(θ/2) X` (Section 2, `main.tex:103`). -/
@[expose] noncomputable def rotX (θ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliX

/-- Single-qubit `Y`-rotation `R_y(θ) = cos(θ/2) I - i sin(θ/2) Y` (Sections 2 & 5,
`main.tex:103, 188`). -/
@[expose] noncomputable def rotY (θ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliY

/-- Single-qubit `Z`-rotation `R_z(θ) = cos(θ/2) I - i sin(θ/2) Z` (Section 2, `main.tex:103`). -/
@[expose] noncomputable def rotZ (θ : ℝ) : Matrix Bool Bool ℂ :=
  ((Real.cos (θ / 2) : ℝ) : ℂ) • (1 : Matrix Bool Bool ℂ) -
    (Complex.I * ((Real.sin (θ / 2) : ℝ) : ℂ)) • pauliZ

/-- Entrywise formula for `R_x(θ)`. -/
theorem rotX_apply (θ : ℝ) (b c : Bool) :
    rotX θ b c =
      if b = c then (Real.cos (θ / 2) : ℂ) else -(Complex.I * (Real.sin (θ / 2) : ℂ)) := by
  cases b <;> cases c <;> simp [rotX, pauliX_apply]

/-- Entrywise formula for `R_y(θ)`:
`[[cos(θ/2), -sin(θ/2)], [sin(θ/2), cos(θ/2)]]`. -/
theorem rotY_apply (θ : ℝ) (b c : Bool) :
    rotY θ b c =
      if b = c then (Real.cos (θ / 2) : ℂ)
      else if b then (Real.sin (θ / 2) : ℂ) else -(Real.sin (θ / 2) : ℂ) := by
  cases b <;> cases c <;>
    simp only [rotY, pauliY_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, smul_eq_mul, mul_one, mul_zero,
      sub_zero, zero_sub]
  · linear_combination ((Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I_sq
  · linear_combination -((Real.sin (θ / 2) : ℝ) : ℂ) * Complex.I_sq

/-- Entrywise formula for `R_z(θ)`. -/
theorem rotZ_apply (θ : ℝ) (b c : Bool) :
    rotZ θ b c =
      if b = c then
        (Real.cos (θ / 2) : ℂ) + (if b then Complex.I else -Complex.I) * (Real.sin (θ / 2) : ℂ)
      else 0 := by
  cases b <;> cases c <;> simp [rotZ, pauliZ_apply, sub_eq_add_neg]

/-- Every `R_y(θ)` rotation matrix has purely real entries (`main.tex:188`). -/
theorem hasRealEntries_rotY (θ : ℝ) : HasRealEntries (rotY θ) := by
  intro b c
  cases b <;> cases c <;>
    simp only [rotY_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
      Complex.neg_im, Complex.ofReal_im, neg_zero]

/-- `R_y(0)` is the `2 × 2` identity matrix (`main.tex:339`). -/
theorem rotY_zero : rotY 0 = 1 := by
  ext b c
  cases b <;> cases c <;> simp [rotY_apply]

/-- `R_x(θ)` is a unitary matrix for every real angle `θ`. -/
theorem rotX_mem_unitaryGroup (θ : ℝ) : rotX θ ∈ Matrix.unitaryGroup Bool ℂ := by
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, rotX_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def,
      map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
  · linear_combination hcs - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hcs - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * Complex.I_sq

/-- `R_y(θ)` is a unitary matrix for every real angle `θ`. -/
theorem rotY_mem_unitaryGroup (θ : ℝ) : rotY θ ∈ Matrix.unitaryGroup Bool ℂ := by
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, rotY_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def,
      map_neg, Complex.conj_ofReal]
  · linear_combination hcs
  · ring
  · ring
  · linear_combination hcs

/-- `R_z(θ)` is a unitary matrix for every real angle `θ`. -/
theorem rotZ_mem_unitaryGroup (θ : ℝ) : rotZ θ ∈ Matrix.unitaryGroup Bool ℂ := by
  have hcs : ((Real.cos (θ / 2) : ℝ) : ℂ) ^ 2 + ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (θ / 2)
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.star_apply, rotZ_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Complex.star_def,
      map_add, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_zero]
  · have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hcs - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * hI
  · ring
  · ring
  · have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hcs - ((Real.sin (θ / 2) : ℝ) : ℂ) ^ 2 * hI

/-- Single-qubit `R_x(θ)` rotation as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotXGate (θ : ℝ) : Gate 1 :=
  ⟨(rotX θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotX_mem_unitaryGroup θ)⟩

/-- Single-qubit `R_y(θ)` rotation as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotYGate (θ : ℝ) : Gate 1 :=
  ⟨(rotY θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotY_mem_unitaryGroup θ)⟩

/-- Single-qubit `R_z(θ)` rotation as a `Cslib.Quantum.Gate 1`. -/
noncomputable def rotZGate (θ : ℝ) : Gate 1 :=
  ⟨(rotZ θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rotZ_mem_unitaryGroup θ)⟩

/-- Matrix entry of `rotXGate θ`. -/
theorem rotXGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotXGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotX θ (y 0) (x 0) := by
  rfl

/-- Matrix entry of `rotYGate θ`. -/
theorem rotYGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotYGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotY θ (y 0) (x 0) := by
  rfl

/-- Matrix entry of `rotZGate θ`. -/
theorem rotZGate_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (rotZGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = rotZ θ (y 0) (x 0) := by
  rfl

/-- `rotYGate 0` is the identity 1-qubit gate (`main.tex:339`). -/
theorem rotYGate_zero : rotYGate 0 = 1 := by
  apply Subtype.ext
  ext y x
  change rotY 0 (y 0) (x 0) = (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  rw [rotY_zero, Matrix.one_apply, Matrix.one_apply]
  have hiff : y 0 = x 0 ↔ y = x := by
    constructor
    · intro h; funext i; fin_cases i; exact h
    · intro h; exact congrArg (fun f ↦ f 0) h
  simp [hiff]

end RotationGates

end Papers.arxiv_2107_10196
