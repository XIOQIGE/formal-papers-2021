module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luogen Xu, Joseph T. Lee, J. K. Freericks,
   "Decomposition of high-rank factorized unitary coupled-cluster operators using ancilla and
   multi-qubit controlled low-rank counterparts", arXiv:2111.02589,
   https://arxiv.org/abs/2111.02589, DOI: https://doi.org/10.1103/PhysRevA.105.012406. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import Papers.arxiv_2111_02589.DoublesExactness

import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Conventional UCC Quantum Circuits on `Cslib.Quantum.Circuit`

This module formalizes Section II.E (`main.tex:259-336`) of `arXiv:2111.02589` directly on
`Cslib.Quantum.Circuit`:
* Single-qubit rotation gates `gateRz`, `gateRx`, and basis-change conjugation identities
  `H Z Hᴴ = X`, `H X H = Z`, `R_x(-π/2) Z R_x(-π/2)ᴴ = Y` (`main.tex:265`, Table 3).
* Parity CNOT cascades (`cnotCascade`), verification of Table 2 (``,
  `main.tex:283-298`), `Z`-string exponential circuits (`zStringExpCircuit`, Fig. 1), general
  Pauli-string exponential circuits (`pauliExpCircuit`, Fig. 2), and the exact 8-subcircuit
  UCC doubles circuit (`uccDoublesCircuit`, Fig. 3 & Table 3).

## Main definitions

* `Papers.arxiv_2111_02589.gateRz`, `Papers.arxiv_2111_02589.gateRx`: single-qubit rotations.
* `Papers.arxiv_2111_02589.cnotCascade`, `Papers.arxiv_2111_02589.zStringExpCircuit`,
  `Papers.arxiv_2111_02589.pauliExpCircuit`, `Papers.arxiv_2111_02589.uccDoublesCircuit`:
  explicit `Cslib.Quantum.Circuit` implementations of Pauli-string and UCC doubles exponentials.

## Main results

* `Papers.arxiv_2111_02589.hadamard_conj_pauliX`,
  `Papers.arxiv_2111_02589.hadamard_conj_pauliZ`,
  `Papers.arxiv_2111_02589.rxNegHalfPi_conj_pauliZ`: basis transformation identities.
* `Papers.arxiv_2111_02589.parity_table_four`: Table 2 (``).
* `Papers.arxiv_2111_02589.zStringExpCircuit_matrix_eq`,
  `Papers.arxiv_2111_02589.pauliExpCircuit_matrix_eq`,
  `Papers.arxiv_2111_02589.uccDoublesCircuit_matrix_eq`: circuit correctness theorems.
-/

public section

namespace Papers.arxiv_2111_02589

open Matrix Finset Complex Cslib.Quantum
open scoped BigOperators

/-! ### Single-qubit rotation gates and basis transformations (`main.tex:263-265`) -/

/-- Single-qubit `Z`-rotation matrix `R_z(θ) = diag(e^{-iθ/2}, e^{iθ/2})` on `Bool`. -/
noncomputable def rzMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then
      if c then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
      else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
    else 0

/-- Single-qubit `X`-rotation matrix `R_x(θ) = cos(θ/2) I - i sin(θ/2) X` on `Bool`. -/
noncomputable def rxMatrix (θ : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦
    if b = c then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ)

private lemma exp_i_mul_conj (r : ℝ) :
    Complex.exp (Complex.I * (r : ℂ)) * star (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  have h : Complex.I * (r : ℂ) + (starRingEnd ℂ) (Complex.I * (r : ℂ)) = 0 := by
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [h, Complex.exp_zero]

private lemma exp_neg_i_mul_conj (r : ℝ) :
    Complex.exp (-Complex.I * (r : ℂ)) * star (Complex.exp (-Complex.I * (r : ℂ))) = 1 := by
  have h := exp_i_mul_conj (-r)
  have heq : Complex.I * ((-r : ℝ) : ℂ) = -Complex.I * (r : ℂ) := by push_cast; ring
  rwa [heq] at h

/-- `rzMatrix θ` is unitary. -/
theorem rzMatrix_mem_unitaryGroup (θ : ℝ) : rzMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
  cases b <;> cases c <;>
    simp only [rzMatrix, Matrix.of_apply, Matrix.star_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, star_zero, mul_zero, zero_mul, add_zero, zero_add]
  · exact exp_neg_i_mul_conj (θ / 2)
  · exact exp_i_mul_conj (θ / 2)

/-- `rxMatrix θ` is unitary. -/
theorem rxMatrix_mem_unitaryGroup (θ : ℝ) : rxMatrix θ ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext b c
  rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_bool]
  have hcs : ((Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
      (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) = 1 := by
    have h := Real.cos_sq_add_sin_sq (θ / 2)
    have h' : ((Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = (1 : ℂ) := by
      exact_mod_cast h
    simpa only [sq, Complex.ofReal_add, Complex.ofReal_mul] using h'
  cases b <;> cases c <;>
    simp only [rxMatrix, Matrix.of_apply, Matrix.star_apply, Bool.false_eq_true,
      Bool.true_eq_false, ↓reduceIte, Complex.star_def, map_mul, map_neg, Complex.conj_I,
      Complex.conj_ofReal, neg_neg]
  · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hcs - (Real.sin (θ / 2) : ℂ) ^ 2 * Complex.I_sq

/-- Single-qubit `R_z(θ)` register gate (`Gate 1`). -/
noncomputable def gateRz (θ : ℝ) : Gate 1 :=
  ⟨(rzMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rzMatrix_mem_unitaryGroup θ)⟩

/-- Single-qubit `R_x(θ)` register gate (`Gate 1`). -/
noncomputable def gateRx (θ : ℝ) : Gate 1 :=
  ⟨(rxMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    Matrix.submatrix_equiv_mem_unitary.mpr (rxMatrix_mem_unitaryGroup θ)⟩

/-- Entry formula for `gateRz θ`. -/
theorem gateRz_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
        else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))
      else 0 := by
  rfl

/-- Entry formula for `gateRx θ`. -/
theorem gateRx_apply (θ : ℝ) (y x : Fin 1 → Bool) :
    (gateRx θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      if y 0 = x 0 then (Real.cos (θ / 2) : ℂ) else -Complex.I * (Real.sin (θ / 2) : ℂ) := by
  rfl

/-- `gateRz θ₁ * gateRz θ₂ = gateRz (θ₁ + θ₂)`. -/
theorem gateRz_mul (θ₁ θ₂ : ℝ) : gateRz θ₁ * gateRz θ₂ = gateRz (θ₁ + θ₂) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
  rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool]
  simp only [e, Equiv.funUnique_symm_apply, gateRz_apply]
  cases hy : y 0 <;> cases hx : x 0 <;> simp [← Complex.exp_add] <;> congr 1 <;> ring

/-- `gateRz 0 = 1`. -/
theorem gateRz_zero : gateRz 0 = 1 := by
  apply Subtype.ext
  ext y x
  rw [gateRz_apply, Submonoid.coe_one, Matrix.one_apply]
  have hyx : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hyx rfl rfl]
  cases y 0 <;> cases x 0 <;> simp

/-- `gateRz (-θ) = (gateRz θ)⁻¹`. -/
theorem gateRz_neg (θ : ℝ) : gateRz (-θ) = (gateRz θ)⁻¹ := by
  apply mul_right_cancel (b := gateRz θ)
  rw [inv_mul_cancel, gateRz_mul, neg_add_cancel, gateRz_zero]

/-- `gateRz θ` equals `exp (-i (θ / 2) Z)`. -/
theorem gateRz_eq_exp_pauliZ (θ : ℝ) :
    (gateRz θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) := by
  have hsq : (Gate.pauliZ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) ^ 2 = 1 := by
    rw [pow_two]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    let e : Bool ≃ (Fin 1 → Bool) := (Equiv.funUnique (Fin 1) Bool).symm
    rw [← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_bool]
    have hyx : y = x ↔ y 0 = x 0 :=
      ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
    rw [if_congr hyx rfl rfl]
    cases hy : y 0 <;> cases hx : x 0 <;> simp [e, Gate.pauliZ_apply, hy, hx]
  rw [exp_neg_i_half_of_sq_eq_one _ hsq θ]
  ext y x
  rw [gateRz_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply,
    Gate.pauliZ_apply, smul_eq_mul, smul_eq_mul]
  have hyx : y = x ↔ y 0 = x 0 :=
    ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by rw [Fin.eq_zero i, h]⟩
  rw [if_congr hyx rfl rfl]
  cases hy : y 0 <;> cases hx : x 0
  · simp only [↓reduceIte, mul_one, Bool.false_eq_true]
    have h := Complex.exp_mul_I (-(θ / 2 : ℝ) : ℂ)
    have harg : (-(θ / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((θ / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.cos_neg, Complex.sin_neg] at h
    rw [h, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  · simp
  · simp
  · simp only [↓reduceIte, mul_one, mul_neg]
    have h := Complex.exp_mul_I ((θ / 2 : ℝ) : ℂ)
    rw [mul_comm ((θ / 2 : ℝ) : ℂ) Complex.I] at h
    rw [h, Complex.ofReal_cos, Complex.ofReal_sin]
    ring

/-- Basis transformation `H X H = Z` (`main.tex:265`). -/
theorem hadamard_conj_pauliX :
    Gate.hadamardMatrix * Cslib.Quantum.pauliX * Gate.hadamardMatrix = Cslib.Quantum.pauliZ := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_apply, Fintype.sum_bool, Gate.hadamardMatrix, Cslib.Quantum.pauliX_apply,
    Cslib.Quantum.pauliZ_apply]
  cases b <;> cases c <;> simp
  · linear_combination 2 * h2
  · linear_combination -2 * h2

/-- Basis transformation `H Z H = X` (`main.tex:265`, Table 3). -/
theorem hadamard_conj_pauliZ :
    Gate.hadamardMatrix * Cslib.Quantum.pauliZ * Gate.hadamardMatrix = Cslib.Quantum.pauliX := by
  have h2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_apply, Fintype.sum_bool, Gate.hadamardMatrix, Cslib.Quantum.pauliX_apply,
    Cslib.Quantum.pauliZ_apply]
  cases b <;> cases c <;> simp
  · linear_combination 2 * h2
  · linear_combination 2 * h2

/-- Basis transformation `R_x(-π/2) Z R_x(-π/2)ᴴ = Y` (`main.tex:265`, Table 3). -/
theorem rxNegHalfPi_conj_pauliZ :
    rxMatrix (-(Real.pi / 2)) * Cslib.Quantum.pauliZ * (rxMatrix (-(Real.pi / 2)))ᴴ = pauliY := by
  have hcos : Real.cos (-(Real.pi / 2) / 2) = Real.sqrt 2 / 2 := by
    rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.cos_neg, Real.cos_pi_div_four]
  have hsin : Real.sin (-(Real.pi / 2) / 2) = -(Real.sqrt 2 / 2) := by
    rw [show -(Real.pi / 2) / 2 = -(Real.pi / 4) by ring, Real.sin_neg, Real.sin_pi_div_four]
  have hsq : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul]
    have hr : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
      have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      linarith [show (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) =
        (Real.sqrt 2 * Real.sqrt 2) / 4 by ring]
    rw [hr]; norm_num
  ext b c
  rw [Matrix.mul_apply, Fintype.sum_bool]
  simp only [Matrix.mul_apply, Fintype.sum_bool, Matrix.conjTranspose_apply, rxMatrix,
    Matrix.of_apply, Cslib.Quantum.pauliZ_apply, pauliY_apply, hcos, hsin, Complex.star_def,
    Complex.ofReal_neg]
  cases b <;> cases c <;>
    simp only [Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true, ↓reduceIte,
      map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  · ring_nf; rw [Complex.I_sq]; ring
  · linear_combination -2 * Complex.I * hsq
  · linear_combination 2 * Complex.I * hsq
  · ring_nf; rw [Complex.I_sq]; ring

/-! ### Wire embeddings, placed gates, and CNOT cascades (`main.tex:263-298`) -/

/-- Embedding of a single wire `q : Fin N`. -/
@[expose] def singleWire {N : ℕ} (q : Fin N) : Fin 1 ↪ Fin N :=
  ⟨fun _ ↦ q, fun a b _ ↦ Subsingleton.elim a b⟩

/-- Embedding of two distinct wires `(c, t)` into `Fin N`. -/
@[expose] def twoWires {N : ℕ} (c t : Fin N) (h : c ≠ t) : Fin 2 ↪ Fin N :=
  ⟨fun i ↦ if i = 0 then c else t, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

@[simp] theorem twoWires_zero {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    twoWires c t h 0 = c := by rfl

@[simp] theorem twoWires_one {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    twoWires c t h 1 = t := by rfl

/-- Embedding of three pairwise distinct wires `(c₁, c₂, t)` into `Fin N`. -/
@[expose] def threeWires {N : ℕ} (c₁ c₂ t : Fin N) (h₁₂ : c₁ ≠ c₂) (h₁t : c₁ ≠ t) (h₂t : c₂ ≠ t) :
    Fin 3 ↪ Fin N :=
  ⟨fun | 0 => c₁ | 1 => c₂ | 2 => t, by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Place a single-qubit gate `U : Gate 1` on wire `q`. -/
@[expose] def placeSingle {N : ℕ} (U : Gate 1) (q : Fin N) : PlacedGate N :=
  ⟨1, U, singleWire q⟩

@[simp] theorem placeSingle_arity {N : ℕ} (U : Gate 1) (q : Fin N) :
    (placeSingle U q).arity = 1 := by rfl

theorem placeSingle_one_matrix {N : ℕ} (q : Fin N) :
    (placeSingle (1 : Gate 1) q).matrix = 1 := by
  change place (singleWire q) 1 = 1
  exact map_one _

/-- Place a CNOT gate with control `c` and target `t` (`c ≠ t`). -/
@[expose] noncomputable def cnotPlaced {N : ℕ} (c t : Fin N) (h : c ≠ t) : PlacedGate N :=
  ⟨2, Gate.cnot, twoWires c t h⟩

@[simp] theorem cnotPlaced_arity {N : ℕ} (c t : Fin N) (h : c ≠ t) :
    (cnotPlaced c t h).arity = 2 := by rfl

/-- Action of a placed CNOT gate on a computational basis ket `|x⟩`:
flips target `t` by XOR with control `c`. -/
theorem cnotPlaced_eval_ket {N : ℕ} (c t : Fin N) (h : c ≠ t) (x : Fin N → Bool) :
    (cnotPlaced c t h).eval (ket x) = ket (Function.update x t (x t ^^ x c)) := by
  ext y
  have htw0 : twoWires c t h 0 = c := rfl
  have htw1 : twoWires c t h 1 = t := rfl
  rw [PlacedGate.eval_ket_apply, ket_apply]
  change ((⟨2, Gate.cnot, twoWires c t h⟩ : PlacedGate N).matrix :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x = _
  rw [PlacedGate.matrix_apply]
  have h1 : ∀ j : Fin N, (¬ ∃ i : Fin 2, twoWires c t h i = j) ↔ (j ≠ c ∧ j ≠ t) := by
    intro j
    constructor
    · intro hnot
      exact ⟨fun hj ↦ hnot ⟨0, by rw [htw0, hj]⟩, fun hj ↦ hnot ⟨1, by rw [htw1, hj]⟩⟩
    · rintro ⟨hjc, hjt⟩ ⟨i, hi⟩
      fin_cases i
      · exact hjc (by rw [← hi]; exact htw0.symm)
      · exact hjt (by rw [← hi]; exact htw1.symm)
  have hkey : (y = Function.update x t (x t ^^ x c)) ↔
      ((∀ j, (¬ ∃ i : Fin 2, twoWires c t h i = j) → y j = x j) ∧
        y ∘ twoWires c t h = Function.update (x ∘ twoWires c t h) 1
          ((x ∘ twoWires c t h) 1 ^^ (x ∘ twoWires c t h) 0)) := by
    constructor
    · intro hy; subst hy
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · have hne := (h1 j).mp hj
        simp [Function.update_of_ne hne.2]
      · funext i
        fin_cases i
        · change Function.update x t (x t ^^ x c) (twoWires c t h 0) =
            Function.update (x ∘ twoWires c t h) 1
              ((x ∘ twoWires c t h) 1 ^^ (x ∘ twoWires c t h) 0) 0
          simp only [Function.comp_apply, htw0, Function.update_of_ne h,
            Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        · change Function.update x t (x t ^^ x c) (twoWires c t h 1) =
            Function.update (x ∘ twoWires c t h) 1
              ((x ∘ twoWires c t h) 1 ^^ (x ∘ twoWires c t h) 0) 1
          simp only [Function.comp_apply, htw1, htw0, Function.update_self]
    · rintro ⟨hoff, hon⟩
      funext j
      by_cases hjc : j = c
      · subst hjc
        have h0 := congrFun hon 0
        simp only [Function.comp_apply, htw0,
          Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)] at h0
        rw [h0, Function.update_of_ne h]
      by_cases hjt : j = t
      · subst hjt
        have h1' := congrFun hon 1
        simp only [Function.comp_apply, htw1, htw0, Function.update_self] at h1'
        rw [h1', Function.update_self]
      · rw [Function.update_of_ne hjt, hoff j ((h1 j).mpr ⟨hjc, hjt⟩)]
  dsimp only
  rw [Gate.cnot_apply]
  by_cases ha : ∀ j, (¬ ∃ i : Fin 2, twoWires c t h i = j) → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ha)]
    by_cases hb : y ∘ twoWires c t h = Function.update (x ∘ twoWires c t h) 1
        ((x ∘ twoWires c t h) 1 ^^ (x ∘ twoWires c t h) 0)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hb),
        ite_eq_left_of_eq_true _ _ (eq_true (hkey.mpr ⟨ha, hb⟩))]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hb),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ hb (hkey.mp h').2)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false ha),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ ha (hkey.mp h').1)]

/-- Action of a placed `R_z(θ)` gate on a computational basis ket `|x⟩`. -/
theorem placeSingle_rz_eval_ket {N : ℕ} (q : Fin N) (θ : ℝ) (x : Fin N → Bool) :
    (placeSingle (gateRz θ) q).eval (ket x) =
      (if x q then Complex.exp (Complex.I * ((θ / 2 : ℝ) : ℂ))
       else Complex.exp (-Complex.I * ((θ / 2 : ℝ) : ℂ))) • ket x := by
  ext y
  rw [PlacedGate.eval_ket_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
  change ((⟨1, gateRz θ, singleWire q⟩ : PlacedGate N).matrix :
    Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x = _
  rw [PlacedGate.matrix_apply]
  dsimp only
  rw [gateRz_apply]
  have hsw : singleWire q 0 = q := rfl
  simp only [Function.comp_apply, hsw]
  have hyx : y = x ↔ ((∀ j, (¬ ∃ i : Fin 1, singleWire q i = j) → y j = x j) ∧ y q = x q) := by
    constructor
    · intro h; subst h; exact ⟨fun _ _ ↦ rfl, rfl⟩
    · rintro ⟨h1, h2⟩
      funext j
      by_cases hj : q = j
      · subst hj; exact h2
      · exact h1 j (by rintro ⟨i, hi⟩; rw [Fin.eq_zero i, hsw] at hi; exact hj hi)
  by_cases h1 : ∀ j, (¬ ∃ i : Fin 1, singleWire q i = j) → y j = x j
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    by_cases h2 : y q = x q
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2),
        ite_eq_left_of_eq_true _ _ (eq_true (hyx.mpr ⟨h1, h2⟩)), mul_one]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2),
        ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ h2 (hyx.mp h').2), mul_zero]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1),
      ite_eq_right_of_eq_false _ _ (eq_false fun h' ↦ h1 (hyx.mp h').1), mul_zero]

/-- CNOT parity cascade along an ordered duplicate-free list of wires `w₀, w₁, …, w_{k-1}`
(`main.tex:263`, Fig. `\ref{circuit_expz}`). -/
noncomputable def cnotCascade {N : ℕ} : (wires : List (Fin N)) → wires.Nodup → Circuit N
  | [], _ => []
  | [_], _ => []
  | a :: b :: rest, hnd =>
      have hab : a ≠ b := fun h ↦ (List.nodup_cons.mp hnd).1 (h ▸ List.mem_cons_self ..)
      cnotPlaced a b hab :: cnotCascade (b :: rest) (List.nodup_cons.mp hnd).2

/-- Classical bitstring transformation computed by `cnotCascade`. -/
@[expose] def cascadeRun {N : ℕ} : List (Fin N) → (Fin N → Bool) → (Fin N → Bool)
  | [], x => x
  | [_], x => x
  | a :: b :: rest, x => cascadeRun (b :: rest) (Function.update x b (x b ^^ x a))

/-- `cnotCascade` leaves any qubit outside `wires` unchanged. -/
theorem cascadeRun_of_not_mem {N : ℕ} (wires : List (Fin N)) (w : Fin N → Bool)
    {α : Fin N} (hα : α ∉ wires) : cascadeRun wires w α = w α := by
  induction wires generalizing w with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      simp only [List.mem_cons, not_or] at hα
      simp only [cascadeRun]
      rw [ih _ (by simp [hα.2.1, hα.2.2]), Function.update_of_ne hα.2.1]

/-- Exact CNOT count of `cnotCascade wires hnd` is `wires.length - 1`. -/
theorem cnotCascade_length {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup) :
    (cnotCascade wires hnd).length = wires.length - 1 := by
  induction wires with
  | nil => simp [cnotCascade]
  | cons a tl ih =>
    cases tl with
    | nil => simp [cnotCascade]
    | cons b rest =>
      simp [cnotCascade, ih (List.nodup_cons.mp hnd).2]

/-- `cnotCascade` maps `|x⟩` to `|cascadeRun wires x⟩`. -/
theorem cnotCascade_eval_ket {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup)
    (x : Fin N → Bool) :
    Circuit.eval (cnotCascade wires hnd) (ket x) = ket (cascadeRun wires x) := by
  induction wires generalizing x with
  | nil => simp [cnotCascade, cascadeRun]
  | cons a tl ih =>
    cases tl with
    | nil => simp [cnotCascade, cascadeRun]
    | cons b rest =>
      simp only [cnotCascade, cascadeRun, Circuit.eval_cons, cnotPlaced_eval_ket]
      exact ih (List.nodup_cons.mp hnd).2 _

/-- Reversing `cnotCascade` is its exact inverse (`main.tex:263`). -/
theorem cnotCascade_reverse_eval {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup)
    (ψ : Qubits N) :
    Circuit.eval (cnotCascade wires hnd).reverse (Circuit.eval (cnotCascade wires hnd) ψ) = ψ := by
  have hgate : ∀ (c t : Fin N) (h : c ≠ t) (φ : Qubits N),
      (cnotPlaced c t h).eval ((cnotPlaced c t h).eval φ) = φ := by
    intro c t h φ
    have hmul : (cnotPlaced c t h).matrix * (cnotPlaced c t h).matrix = 1 := by
      change place (twoWires c t h) Gate.cnot * place (twoWires c t h) Gate.cnot = 1
      rw [← map_mul]
      have h2 : Gate.cnot * Gate.cnot = 1 := by
        apply Subtype.ext
        ext y x
        rw [Submonoid.coe_mul, Submonoid.coe_one, Matrix.mul_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single (Function.update x 1 (x 1 ^^ x 0))]
        · rw [Gate.cnot_apply, Gate.cnot_apply]
          have hinv : Function.update (Function.update x 1 (x 1 ^^ x 0)) 1
              ((Function.update x 1 (x 1 ^^ x 0)) 1 ^^ (Function.update x 1 (x 1 ^^ x 0)) 0) =
              x := by
            funext i; fin_cases i <;> simp [Function.update]
          rw [hinv]
          simp
        · intro z _ hz; rw [Gate.cnot_apply z x]; simp [hz]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      rw [h2, map_one]
    rw [PlacedGate.eval, ← unitaryEquiv_mul, hmul, unitaryEquiv_one]
  induction wires generalizing ψ with
  | nil => simp [cnotCascade]
  | cons a tl ih =>
    cases tl with
    | nil => simp [cnotCascade]
    | cons b rest =>
      simp only [cnotCascade, List.reverse_cons, Circuit.eval_cons, Circuit.eval_append,
        Circuit.eval_nil]
      rw [ih (List.nodup_cons.mp hnd).2, hgate]

/-- XOR parity of a bitstring `x` over a list of wires `wires`. -/
def wireParity {N : ℕ} (wires : List (Fin N)) (x : Fin N → Bool) : Bool :=
  wires.foldl (fun acc q ↦ acc ^^ x q) false

private lemma foldl_xor_init {N : ℕ} (wires : List (Fin N)) (x : Fin N → Bool) (b : Bool) :
    wires.foldl (fun acc q ↦ acc ^^ x q) b = (b ^^ wireParity wires x) := by
  induction wires generalizing b with
  | nil => simp [wireParity]
  | cons a tl ih =>
    rw [List.foldl_cons, wireParity, List.foldl_cons, Bool.false_xor, ih (b ^^ x a), ih (x a),
      Bool.xor_assoc]

/-- **Parity calculation (`main.tex:263`)**: After `cnotCascade wires hnd`, the last qubit holds
the XOR parity of all qubits in `wires`. -/
theorem cascadeRun_getLast {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup) (hne : wires ≠ [])
    (x : Fin N → Bool) :
    cascadeRun wires x (wires.getLast hne) = wireParity wires x := by
  induction wires generalizing x with
  | nil => exact (hne rfl).elim
  | cons a tl ih =>
    cases tl with
    | nil => simp [cascadeRun, wireParity]
    | cons b rest =>
      have hnd_tl : (b :: rest).Nodup := (List.nodup_cons.mp hnd).2
      have ha_not : a ∉ b :: rest := (List.nodup_cons.mp hnd).1
      have hne_tl : b :: rest ≠ [] := List.cons_ne_nil b rest
      have hlast : (a :: b :: rest).getLast hne = (b :: rest).getLast hne_tl := rfl
      rw [hlast, cascadeRun, ih hnd_tl hne_tl]
      simp only [wireParity, List.foldl_cons, Bool.false_xor, Function.update_self]
      have hrest : List.foldl (fun acc q ↦ acc ^^ Function.update x b (x b ^^ x a) q)
          (x b ^^ x a) rest =
          List.foldl (fun acc q ↦ acc ^^ x q) (x b ^^ x a) rest := by
        have hb_not : b ∉ rest := (List.nodup_cons.mp hnd_tl).1
        let v := x b ^^ x a
        change List.foldl (fun acc q ↦ acc ^^ Function.update x b v q) v rest =
          List.foldl (fun acc q ↦ acc ^^ x q) v rest
        suffices ∀ init : Bool, List.foldl (fun acc q ↦ acc ^^ Function.update x b v q) init rest =
            List.foldl (fun acc q ↦ acc ^^ x q) init rest from this v
        clear ih hnd hnd_tl ha_not hne hne_tl hlast
        induction rest with
        | nil => intro _; rfl
        | cons c rs ihr =>
          intro init
          simp only [List.mem_cons, not_or] at hb_not
          simp only [List.foldl_cons, Function.update_of_ne (Ne.symm hb_not.1)]
          exact ihr hb_not.2 _
      rw [hrest, Bool.xor_comm (x b) (x a)]

/-- **Table 2 (``, `main.tex:283-298`)**: For four qubits `(a, b, c, d)`,
the CNOT cascade writes the exact 4-bit parity `a ⊕ b ⊕ c ⊕ d` onto qubit `d`. -/
theorem parity_table_four (x : Fin 4 → Bool) :
    cascadeRun [0, 1, 2, 3] x 3 = (((x 0 ^^ x 1) ^^ x 2) ^^ x 3) := by
  have hnd : ([0, 1, 2, 3] : List (Fin 4)).Nodup := by decide
  have h := cascadeRun_getLast [0, 1, 2, 3] hnd (by simp) x
  simpa [wireParity, List.getLast] using h

/-- Circuit implementing `exp (-i (θ / 2) ⨂_{q ∈ wires} Z_q)` (`main.tex:263`,
Fig. `\ref{circuit_expz}`): forward CNOT cascade, `R_z(θ)` on the last qubit, and reversed CNOT
cascade. -/
noncomputable def zStringExpCircuit {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup)
    (hne : wires ≠ []) (θ : ℝ) : Circuit N :=
  cnotCascade wires hnd ++ [placeSingle (gateRz θ) (wires.getLast hne)] ++
    (cnotCascade wires hnd).reverse

/-- Exact CNOT count of `zStringExpCircuit` is `2 * (wires.length - 1)`. -/
theorem zStringExpCircuit_length {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup)
    (hne : wires ≠ []) (θ : ℝ) :
    (zStringExpCircuit wires hnd hne θ).length = 2 * (wires.length - 1) + 1 := by
  simp only [zStringExpCircuit, List.length_append, List.length_singleton, List.length_reverse,
    cnotCascade_length]
  omega

private lemma prod_z_eq_sign_parity {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup)
    (x : Fin N → Bool) :
    (∏ m : Fin N, if m ∈ wires then (if x m then (-1 : ℂ) else 1) else 1) =
      if wireParity wires x then (-1 : ℂ) else 1 := by
  have hfin : (∏ m : Fin N, if m ∈ wires then (if x m then (-1 : ℂ) else 1) else 1) =
      (wires.map fun m ↦ if x m then (-1 : ℂ) else 1).prod := by
    rw [← Finset.prod_filter, ← List.prod_toFinset _ hnd]
    refine Finset.prod_congr ?_ (fun _ _ ↦ rfl)
    ext m; simp
  rw [hfin]
  clear hfin
  induction wires with
  | nil => simp [wireParity]
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.prod_cons, ih hnd.2]
    have hp : wireParity (a :: tl) x = (x a ^^ wireParity tl x) := by
      rw [wireParity, List.foldl_cons, Bool.false_xor, foldl_xor_init]
    rw [hp]
    cases x a <;> cases wireParity tl x <;> simp

/-- **Correctness of the CNOT-cascade circuit (`main.tex:263`, Fig. `\ref{circuit_expz}`)**:
`zStringExpCircuit` implements `exp (-i (θ / 2) ⨂_{q ∈ wires} Z_q)`. -/
theorem zStringExpCircuit_matrix_eq {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup)
    (hne : wires ≠ []) (θ : ℝ) :
    ((zStringExpCircuit wires hnd hne θ).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) •
        pauliStringMatrix (fun m ↦ if m ∈ wires then .Z else .I)) := by
  let P : PauliString N := fun m ↦ if m ∈ wires then .Z else .I
  have hPsq : pauliStringMatrix P ^ 2 = 1 := by
    rw [pow_two, pauliStringMatrix_mul_self]
  rw [exp_neg_i_half_of_sq_eq_one _ hPsq θ]
  -- Check agreement on every computational basis ket `|x⟩`
  have hdiag : ∀ x : Fin N → Bool,
      pauliStringMatrix P *ᵥ (ket x).ofLp =
        (if wireParity wires x then (-1 : ℂ) else 1) • (ket x).ofLp := by
    intro x
    ext y
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp only [ket_apply, ↓reduceIte, mul_one, Pi.smul_apply, smul_eq_mul,
        pauliStringMatrix_apply]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, mul_one]
        have hterm : ∀ m : Fin N, singlePauliMatrix (P m) (y m) (y m) =
            if m ∈ wires then (if y m then (-1 : ℂ) else 1) else 1 := fun m ↦ by
          by_cases hm : m ∈ wires
          · simp [P, hm, Cslib.Quantum.pauliZ_apply]
          · simp [P, hm]
        simp_rw [hterm]
        exact prod_z_eq_sign_parity wires hnd y
      · simp only [hyx, ↓reduceIte, mul_zero]
        have hex : ∃ m : Fin N, y m ≠ x m := by
          by_contra hall; push Not at hall; exact hyx (funext hall)
        obtain ⟨m, hm⟩ := hex
        refine Finset.prod_eq_zero (Finset.mem_univ m) ?_
        by_cases hmw : m ∈ wires
        · simp [P, hmw, Cslib.Quantum.pauliZ_apply, hm]
        · simp [P, hmw, hm]
    · intro z _ hz; simp [ket_apply, hz]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  have heval : ∀ x : Fin N → Bool,
      ((zStringExpCircuit wires hnd hne θ).matrix : Matrix _ _ ℂ) *ᵥ (ket x).ofLp =
        (((Real.cos (θ / 2) : ℂ) • 1 -
          (Complex.I * (Real.sin (θ / 2) : ℂ)) • pauliStringMatrix P) *ᵥ (ket x).ofLp) := by
    intro x
    have hL : ((zStringExpCircuit wires hnd hne θ).matrix : Matrix _ _ ℂ) *ᵥ (ket x).ofLp =
        (Circuit.eval (zStringExpCircuit wires hnd hne θ) (ket x)).ofLp := rfl
    rw [hL, zStringExpCircuit, Circuit.eval_append, Circuit.eval_append, Circuit.eval_cons,
      Circuit.eval_nil, cnotCascade_eval_ket, placeSingle_rz_eval_ket,
      cascadeRun_getLast wires hnd hne x, map_smul, ← cnotCascade_eval_ket wires hnd x,
      cnotCascade_reverse_eval]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hdiag x,
      smul_smul]
    ext y
    simp only [WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    cases wireParity wires x
    · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      have h := Complex.exp_mul_I (-(θ / 2 : ℝ) : ℂ)
      have harg : (-(θ / 2 : ℝ) : ℂ) * Complex.I = -Complex.I * ((θ / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [harg, Complex.cos_neg, Complex.sin_neg] at h
      rw [h, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    · simp only [↓reduceIte, mul_neg, mul_one]
      have h := Complex.exp_mul_I ((θ / 2 : ℝ) : ℂ)
      rw [mul_comm ((θ / 2 : ℝ) : ℂ) Complex.I] at h
      rw [h, Complex.ofReal_cos, Complex.ofReal_sin]
      ring
  ext y x
  have hx := congrFun (heval x) y
  have hcol : ∀ (M : Matrix (Fin N → Bool) (Fin N → Bool) ℂ),
      (M *ᵥ (ket x).ofLp) y = M y x := fun M ↦ by
    rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
    · simp [ket_apply]
    · intro z _ hz; simp [ket_apply, hz]
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rwa [hcol, hcol] at hx

/-! ### General Pauli-string exponential circuit (`main.tex:265`, Table 3) -/

/-- Basis-change gate placed *after* the CNOT cascade for a single Pauli label:
`H` for `X`, `R_x(-π/2)` for `Y`, `I` for `I` or `Z` (`main.tex:265`, Table 3). -/
noncomputable def pauliBasisPostGate : SinglePauli → Gate 1
  | .X => Gate.hadamard
  | .Y => gateRx (-(Real.pi / 2))
  | _ => 1

/-- Basis-change gate placed *before* the CNOT cascade (the adjoint of `pauliBasisPostGate`):
`H` for `X`, `R_x(π/2)` for `Y`, `I` for `I` or `Z`. -/
noncomputable def pauliBasisPreGate (p : SinglePauli) : Gate 1 :=
  (pauliBasisPostGate p)⁻¹

/-- Post-cascade basis-change layer for Pauli string `P` on `Fin N`. -/
noncomputable def basisChangePost {N : ℕ} (P : PauliString N) : Circuit N :=
  (List.finRange N).map fun q ↦ placeSingle (pauliBasisPostGate (P q)) q

/-- Pre-cascade basis-change layer for Pauli string `P` on `Fin N`. -/
noncomputable def basisChangePre {N : ℕ} (P : PauliString N) : Circuit N :=
  (List.finRange N).map fun q ↦ placeSingle (pauliBasisPreGate (P q)) q

/-- General Pauli-string exponential circuit implementing `exp (-i (θ / 2) P)`
(`main.tex:265`, Fig. `\ref{ucc_x}`). -/
noncomputable def pauliExpCircuit {N : ℕ} (P : PauliString N) (wires : List (Fin N))
    (hnd : wires.Nodup) (hne : wires ≠ []) (θ : ℝ) : Circuit N :=
  basisChangePre P ++ zStringExpCircuit wires hnd hne θ ++ basisChangePost P

/-- Entry formula for `pauliBasisPostGate` in terms of `hadamardMatrix` and `rxMatrix`. -/
theorem single_basis_matrix_apply (p : SinglePauli) (b c : Bool) :
    (pauliBasisPostGate p : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ c) =
      match p with
      | .X => Gate.hadamardMatrix b c
      | .Y => rxMatrix (-(Real.pi / 2)) b c
      | _ => (1 : Matrix Bool Bool ℂ) b c := by
  cases p
  · simp [pauliBasisPostGate, Matrix.one_apply, funext_iff]
  · rfl
  · rfl
  · simp [pauliBasisPostGate, Matrix.one_apply, funext_iff]

private lemma placeSingle_prod_apply {N : ℕ} (U : Fin N → Gate 1) (L : List (Fin N))
    (hnd : L.Nodup) (y x : Fin N → Bool) :
    ((Circuit.matrix (L.map fun q ↦ placeSingle (U q) q) : unitaryGroup (Fin N → Bool) ℂ) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      if ∀ m, m ∉ L → y m = x m then
        (L.map fun q ↦
          (U q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ x q)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp only [List.map_nil, Circuit.matrix_nil, Submonoid.coe_one, Matrix.one_apply,
      List.not_mem_nil, not_false_eq_true, forall_const, List.prod_nil]
    have hiff : (y = x) ↔ (∀ m : Fin N, y m = x m) := funext_iff
    rw [if_congr hiff rfl rfl]
  | cons q tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map_cons, Circuit.matrix_cons, Submonoid.coe_mul, Matrix.mul_apply,
      List.prod_cons]
    have hstep : ∀ z : Fin N → Bool,
        ((placeSingle (U q) q).matrix : Matrix _ _ ℂ) z x =
          if ∀ m, m ≠ q → z m = x m then
            (U q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ z q) (fun _ ↦ x q)
          else 0 := fun z ↦ by
      change ((⟨1, U q, singleWire q⟩ : PlacedGate N).matrix :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) z x = _
      rw [PlacedGate.matrix_apply]
      dsimp only
      have hcond : (∀ j, (¬ ∃ i : Fin 1, singleWire q i = j) → z j = x j) ↔
          (∀ m, m ≠ q → z m = x m) := by
        constructor
        · intro h m hm; exact h m (by rintro ⟨_, rfl⟩; exact hm rfl)
        · intro h j hj; exact h j (fun hq ↦ hj ⟨0, hq.symm⟩)
      by_cases hc : ∀ m, m ≠ q → z m = x m
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hcond.mpr hc)),
          ite_eq_left_of_eq_true _ _ (eq_true hc)]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h ↦ hc (hcond.mp h)),
          ite_eq_right_of_eq_false _ _ (eq_false hc)]
    have hsum : ∑ z : Fin N → Bool,
        ((Circuit.matrix (tl.map fun q ↦ placeSingle (U q) q) : unitaryGroup _ ℂ) :
            Matrix _ _ ℂ) y z * ((placeSingle (U q) q).matrix : Matrix _ _ ℂ) z x =
        ∑ b : Bool,
          ((Circuit.matrix (tl.map fun q ↦ placeSingle (U q) q) : unitaryGroup _ ℂ) :
              Matrix _ _ ℂ) y (Function.update x q b) *
            (U q : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ x q) := by
      have hrestrict : ∑ z : Fin N → Bool,
          ((Circuit.matrix (tl.map fun q ↦ placeSingle (U q) q) : unitaryGroup _ ℂ) :
              Matrix _ _ ℂ) y z * ((placeSingle (U q) q).matrix : Matrix _ _ ℂ) z x =
          ∑ z ∈ ({Function.update x q false, Function.update x q true} : Finset (Fin N → Bool)),
            ((Circuit.matrix (tl.map fun q ↦ placeSingle (U q) q) : unitaryGroup _ ℂ) :
                Matrix _ _ ℂ) y z * ((placeSingle (U q) q).matrix : Matrix _ _ ℂ) z x := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz ↦ ?_
        rw [hstep z]
        have hnot : ¬ (∀ m, m ≠ q → z m = x m) := by
          intro hall
          apply hz
          rw [Finset.mem_insert, Finset.mem_singleton]
          cases hzq : z q
          · left; funext m; by_cases hmq : m = q
            · subst hmq; simp [hzq]
            · simp [Function.update_of_ne hmq, hall m hmq]
          · right; funext m; by_cases hmq : m = q
            · subst hmq; simp [hzq]
            · simp [Function.update_of_ne hmq, hall m hmq]
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), mul_zero]
      rw [hrestrict]
      have hne_ft : Function.update x q false ≠ Function.update x q true := fun h ↦ by
        have := congrFun h q; simp at this
      rw [Finset.sum_pair hne_ft, Fintype.sum_bool, add_comm]
      have hok : ∀ b : Bool, ∀ m, m ≠ q → Function.update x q b m = x m :=
        fun b m hm ↦ Function.update_of_ne hm b x
      congr 1
      · rw [hstep, ite_eq_left_of_eq_true _ _ (eq_true (hok true)), Function.update_self]
      · rw [hstep, ite_eq_left_of_eq_true _ _ (eq_true (hok false)), Function.update_self]
    rw [hsum]
    simp_rw [ih hnd.2]
    have hq_not_tl : q ∉ tl := hnd.1
    have hcond_b : ∀ b : Bool,
        (∀ m, m ∉ tl → y m = Function.update x q b m) ↔
          (b = y q ∧ ∀ m, m ∉ q :: tl → y m = x m) := fun b ↦ by
      constructor
      · intro h
        refine ⟨?_, fun m hm ↦ ?_⟩
        · have := h q hq_not_tl; simpa using this.symm
        · simp only [List.mem_cons, not_or] at hm
          simpa [Function.update_of_ne hm.1] using h m hm.2
      · rintro ⟨rfl, hrest⟩ m hm
        by_cases hmq : m = q
        · subst hmq; simp
        · simp [Function.update_of_ne hmq, hrest m (by simp [hmq, hm])]
    have hprod_b : ∀ b : Bool,
        (tl.map fun r ↦
          (U r : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ y r) (fun _ ↦ Function.update x q b r)).prod =
        (tl.map fun r ↦
          (U r : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y r) (fun _ ↦ x r)).prod := by
      intro b
      congr 1
      refine List.map_congr_left fun r hr ↦ ?_
      have hrq : r ≠ q := fun h ↦ hq_not_tl (h ▸ hr)
      simp [Function.update_of_ne hrq]
    simp_rw [hprod_b]
    rw [Fintype.sum_bool]
    by_cases hrest : ∀ m, m ∉ q :: tl → y m = x m
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hrest)]
      cases hyq : y q
      · have htrue : ¬ (∀ m, m ∉ tl → y m = Function.update x q true m) := by
          rw [hcond_b]; simp [hyq]
        have hfalse : ∀ m, m ∉ tl → y m = Function.update x q false m := by
          rw [hcond_b]; exact ⟨hyq.symm, hrest⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false htrue),
          ite_eq_left_of_eq_true _ _ (eq_true hfalse), zero_mul, zero_add, mul_comm]
      · have htrue : ∀ m, m ∉ tl → y m = Function.update x q true m := by
          rw [hcond_b]; exact ⟨hyq.symm, hrest⟩
        have hfalse : ¬ (∀ m, m ∉ tl → y m = Function.update x q false m) := by
          rw [hcond_b]; simp [hyq]
        rw [ite_eq_left_of_eq_true _ _ (eq_true htrue),
          ite_eq_right_of_eq_false _ _ (eq_false hfalse), zero_mul, add_zero, mul_comm]
    · have htrue : ¬ (∀ m, m ∉ tl → y m = Function.update x q true m) := by
        rw [hcond_b]; intro h; exact hrest h.2
      have hfalse : ¬ (∀ m, m ∉ tl → y m = Function.update x q false m) := by
        rw [hcond_b]; intro h; exact hrest h.2
      rw [ite_eq_right_of_eq_false _ _ (eq_false htrue),
        ite_eq_right_of_eq_false _ _ (eq_false hfalse),
        ite_eq_right_of_eq_false _ _ (eq_false hrest), zero_mul, zero_mul, add_zero]

/-- Entry formula for the post-cascade basis-change layer `basisChangePost P`. -/
theorem basisChangePost_matrix_apply {N : ℕ} (P : PauliString N) (y x : Fin N → Bool) :
    ((Circuit.matrix (basisChangePost P) : unitaryGroup (Fin N → Bool) ℂ) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) y x =
      ∏ q : Fin N,
        (pauliBasisPostGate (P q) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
          (fun _ ↦ y q) (fun _ ↦ x q) := by
  rw [basisChangePost, placeSingle_prod_apply _ _ (List.nodup_finRange N)]
  have hall : ∀ m : Fin N, m ∉ List.finRange N → y m = x m := fun m hm ↦
    (hm (List.mem_finRange m)).elim
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ← Fin.prod_univ_def]

/-- `basisChangePre P` is the Hermitian adjoint of `basisChangePost P`. -/
theorem basisChangePre_eq_conjTranspose {N : ℕ} (P : PauliString N) :
    ((Circuit.matrix (basisChangePre P) : unitaryGroup (Fin N → Bool) ℂ) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      ((Circuit.matrix (basisChangePost P) : unitaryGroup (Fin N → Bool) ℂ) :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ)ᴴ := by
  ext y x
  rw [Matrix.conjTranspose_apply, basisChangePre,
    placeSingle_prod_apply _ _ (List.nodup_finRange N), basisChangePost_matrix_apply]
  have hall : ∀ m : Fin N, m ∉ List.finRange N → y m = x m := fun m hm ↦
    (hm (List.mem_finRange m)).elim
  rw [ite_eq_left_of_eq_true _ _ (eq_true hall), ← Fin.prod_univ_def, star_prod]
  refine Finset.prod_congr rfl fun q _ ↦ ?_
  have hinv : ((pauliBasisPreGate (P q) : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      ((pauliBasisPostGate (P q) : Gate 1) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)ᴴ := by
    rw [← Matrix.star_eq_conjTranspose]
    rfl
  rw [hinv, Matrix.conjTranspose_apply]

/-- **Correctness of the general Pauli-string exponential circuit (`main.tex:265`,
Fig. `\ref{ucc_x}`)**: `pauliExpCircuit P wires hnd hne θ` implements `exp (-i (θ / 2) P)`
whenever `wires` lists the exact non-identity support of `P`. -/
theorem pauliExpCircuit_matrix_eq {N : ℕ} (P : PauliString N) (wires : List (Fin N))
    (hnd : wires.Nodup) (hsupp : ∀ m : Fin N, m ∈ wires ↔ P m ≠ .I) (hne : wires ≠ [])
    (θ : ℝ) :
    ((pauliExpCircuit P wires hnd hne θ).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      NormedSpace.exp ((-Complex.I * ((θ / 2 : ℝ) : ℂ)) • pauliStringMatrix P) := by
  rw [pauliExpCircuit, Circuit.matrix_append, Circuit.matrix_append, Submonoid.coe_mul,
    Submonoid.coe_mul, zStringExpCircuit_matrix_eq wires hnd hne θ,
    basisChangePre_eq_conjTranspose P]
  let U : unitaryGroup (Fin N → Bool) ℂ := Circuit.matrix (basisChangePost P)
  rw [← Matrix.mul_assoc, ← exp_conj_unitary U, Matrix.mul_smul, Matrix.smul_mul]
  congr 2
  dsimp only [U]
  -- Show `U * pauliStringMatrix Z_supp * Uᴴ = pauliStringMatrix P`
  ext y x
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, basisChangePost_matrix_apply, Matrix.conjTranspose_apply,
    basisChangePost_matrix_apply, pauliStringMatrix_apply]
  have hfactor : ∀ b c : Bool, ∀ p : SinglePauli,
      (∑ u : Bool, ∑ v : Bool,
        (pauliBasisPostGate p : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ b) (fun _ ↦ u) *
          singlePauliMatrix (if p ≠ .I then .Z else .I) u v *
          star ((pauliBasisPostGate p : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ ↦ c) (fun _ ↦ v))) =
      singlePauliMatrix p b c := by
    intro b c p
    simp_rw [single_basis_matrix_apply]
    cases p
    · simp only [ne_eq, not_true_eq_false, ↓reduceIte, singlePauliMatrix_I]
      cases b <;> cases c <;> simp
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, singlePauliMatrix_Z,
        singlePauliMatrix_X]
      have h2 : Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrixᴴ = pauliX := by
        rw [← Matrix.star_eq_conjTranspose, Gate.star_hadamardMatrix]
        exact hadamard_conj_pauliZ
      rw [← congrFun (congrFun h2 b) c]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]
      ring
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, singlePauliMatrix_Z,
        singlePauliMatrix_Y]
      have h := congrFun (congrFun rxNegHalfPi_conj_pauliZ b) c
      rw [← h]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool]
      ring
    · simp only [ne_eq, reduceCtorEq, not_false_eq_true, ↓reduceIte, singlePauliMatrix_Z]
      cases b <;> cases c <;> simp [Cslib.Quantum.pauliZ_apply]
  -- Factor the nested sum over `z, w : Fin N → Bool` via `Fintype.prod_sum`
  have h1 : (∑ z : Fin N → Bool,
      (∑ w : Fin N → Bool,
        (∏ q : Fin N, (pauliBasisPostGate (P q) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ w q)) *
          (∏ q : Fin N, singlePauliMatrix (if q ∈ wires then .Z else .I) (w q) (z q))) *
        star (∏ q : Fin N, (pauliBasisPostGate (P q) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x q) (fun _ ↦ z q))) =
      ∏ q : Fin N,
        ∑ u : Bool, ∑ v : Bool,
          (pauliBasisPostGate (P q) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ u) *
            singlePauliMatrix (if P q ≠ .I then .Z else .I) u v *
            star ((pauliBasisPostGate (P q) :
              Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x q) (fun _ ↦ v)) := by
    have hinner : ∀ z : Fin N → Bool,
        (∑ w : Fin N → Bool,
          (∏ q : Fin N, (pauliBasisPostGate (P q) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ w q)) *
            (∏ q : Fin N, singlePauliMatrix (if q ∈ wires then .Z else .I) (w q) (z q))) =
        ∏ q : Fin N, ∑ u : Bool,
          (pauliBasisPostGate (P q) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ u) *
            singlePauliMatrix (if P q ≠ .I then .Z else .I) u (z q) := by
      intro z
      simp_rw [← Finset.prod_mul_distrib, hsupp]
      rw [Fintype.prod_sum]
    simp_rw [hinner, star_prod, ← Finset.prod_mul_distrib, Finset.sum_mul]
    let g (q : Fin N) (v : Bool) : ℂ :=
      ∑ u : Bool,
        (pauliBasisPostGate (P q) :
          Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ y q) (fun _ ↦ u) *
          singlePauliMatrix (if P q ≠ .I then .Z else .I) u v *
          star ((pauliBasisPostGate (P q) :
            Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ ↦ x q) (fun _ ↦ v))
    change (∑ z : Fin N → Bool, ∏ q : Fin N, g q (z q)) = _
    rw [← Fintype.prod_sum g]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    dsimp only [g]
    rw [Finset.sum_comm]
  rw [h1]
  exact Finset.prod_congr rfl fun q _ ↦ hfactor (y q) (x q) (P q)

/-- Support list for `doublePauliString l k j i r` when `l < k < j < i`:
all qubits in `[l, k] ∪ [j, i]`. -/
@[expose] def doubleSupportWires {N : ℕ} (l k j i : Fin N) : List (Fin N) :=
  (List.finRange N).filter fun m ↦ (l ≤ m ∧ m ≤ k) ∨ (j ≤ m ∧ m ≤ i)

/-- **Full 8-subcircuit UCC doubles quantum circuit (Fig. `\ref{ucc_doubles}`, Table 3
``, `main.tex:301-335`)**. -/
noncomputable def uccDoublesCircuit {N : ℕ} (l k j i : Fin N) (hlk : l < k) (θ : ℝ) :
    Circuit N :=
  have hnd : (doubleSupportWires l k j i).Nodup :=
    (List.nodup_finRange N).filter _
  have hne : doubleSupportWires l k j i ≠ [] := by
    intro hemp
    have hmem : l ∈ doubleSupportWires l k j i := by
      simp [doubleSupportWires, le_of_lt hlk]
    rw [hemp] at hmem
    exact List.not_mem_nil hmem
  (List.finRange 8).flatMap fun r ↦
    pauliExpCircuit (doublePauliString l k j i r) (doubleSupportWires l k j i) hnd hne
      (-(doublePauliSignReal r * θ / 8))

/-- **Correctness of the 8-subcircuit UCC doubles quantum circuit (Fig. `\ref{ucc_doubles}`,
Table 3 ``, `main.tex:335`)**: `uccDoublesCircuit` implements
`uccFactor (θ / 2) [i, j] [l, k]` exactly. -/
theorem uccDoublesCircuit_matrix_eq {N : ℕ} {l k j i : Fin N}
    (hlk : l < k) (hkj : k < j) (hji : j < i) (θ : ℝ) :
    ((uccDoublesCircuit l k j i hlk θ).matrix :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      uccFactor (θ / 2) [i, j] [l, k] := by
  have hnd : (doubleSupportWires l k j i).Nodup := (List.nodup_finRange N).filter _
  have hne : doubleSupportWires l k j i ≠ [] := by
    intro hemp
    have hmem : l ∈ doubleSupportWires l k j i := by simp [doubleSupportWires, le_of_lt hlk]
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  have hsupp : ∀ r : Fin 8, ∀ m : Fin N,
      m ∈ doubleSupportWires l k j i ↔ doublePauliString l k j i r m ≠ .I := fun r m ↦ by
    rw [doublePauliString_ne_I_iff hlk hji r m]
    simp [doubleSupportWires]
  have hflat : ∀ (L : List (Fin 8)) (f : Fin 8 → Circuit N),
      (Circuit.matrix (L.flatMap f) : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
        (L.reverse.map fun r ↦ ((Circuit.matrix (f r)) : Matrix _ _ ℂ)).prod := by
    intro L f
    induction L with
    | nil => simp
    | cons a tl ih =>
      simp [List.flatMap_cons, Circuit.matrix_append, ih]
  rw [uccDoublesCircuit, hflat, doubleFactor_eq_prod_exp hlk hkj hji θ]
  have hrev_nd : (List.finRange 8).reverse.Nodup :=
    List.nodup_reverse.mpr (List.nodup_finRange 8)
  have htofin : (List.finRange 8).reverse.toFinset = Finset.univ := by
    ext r; simp
  have hcomm : Set.Pairwise ↑(List.finRange 8).reverse.toFinset
      (Function.onFun Commute fun r : Fin 8 ↦
        NormedSpace.exp (((Complex.I * (θ : ℂ) / 16) * doublePauliSign r) •
          pauliStringMatrix (doublePauliString l k j i r))) := fun r _ s _ _ ↦
    (((doublePauliString_commute hlk hkj hji r s).smul_left _).smul_right _).exp
  have hprod_eq : Finset.univ.noncommProd
      (fun r : Fin 8 ↦ NormedSpace.exp
        (((Complex.I * (θ : ℂ) / 16) * doublePauliSign r) •
          pauliStringMatrix (doublePauliString l k j i r)))
      (fun r _ s _ _ ↦
        (((doublePauliString_commute hlk hkj hji r s).smul_left _).smul_right _).exp) =
      ((List.finRange 8).reverse.map fun r : Fin 8 ↦ NormedSpace.exp
        (((Complex.I * (θ : ℂ) / 16) * doublePauliSign r) •
          pauliStringMatrix (doublePauliString l k j i r))).prod := by
    rw [← Finset.noncommProd_toFinset (List.finRange 8).reverse _ hcomm hrev_nd]
    congr 1
    exact htofin.symm
  rw [hprod_eq]
  congr 1
  refine List.map_congr_left fun r _ ↦ ?_
  rw [pauliExpCircuit_matrix_eq _ _ hnd (hsupp r) hne]
  congr 2
  rw [← doublePauliSignReal_cast r]
  push_cast
  ring

/-! ### Semantic factorization and gate-count API for circuit modules -/

/-- Number of two-qubit gates (`arity = 2`, i.e., CNOTs in our circuit constructions) in `C`. -/
@[expose] def twoQubitGateCount {N : ℕ} (C : Circuit N) : ℕ :=
  C.countP fun g ↦ g.arity == 2

/-- Number of single-qubit gates (`arity = 1`) in `C`. -/
@[expose] def singleQubitGateCount {N : ℕ} (C : Circuit N) : ℕ :=
  C.countP fun g ↦ g.arity == 1

@[simp] theorem twoQubitGateCount_nil {N : ℕ} :
    twoQubitGateCount ([] : Circuit N) = 0 := by rfl

@[simp] theorem twoQubitGateCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    twoQubitGateCount (g :: C) = (if g.arity = 2 then 1 else 0) + twoQubitGateCount C := by
  simp only [twoQubitGateCount, List.countP_cons, beq_iff_eq]
  split_ifs <;> omega

@[simp] theorem twoQubitGateCount_append {N : ℕ} (C₁ C₂ : Circuit N) :
    twoQubitGateCount (C₁ ++ C₂) = twoQubitGateCount C₁ + twoQubitGateCount C₂ := by
  simp [twoQubitGateCount, List.countP_append]

@[simp] theorem singleQubitGateCount_nil {N : ℕ} :
    singleQubitGateCount ([] : Circuit N) = 0 := by rfl

@[simp] theorem singleQubitGateCount_cons {N : ℕ} (g : PlacedGate N) (C : Circuit N) :
    singleQubitGateCount (g :: C) = (if g.arity = 1 then 1 else 0) + singleQubitGateCount C := by
  simp only [singleQubitGateCount, List.countP_cons, beq_iff_eq]
  split_ifs <;> omega

@[simp] theorem singleQubitGateCount_append {N : ℕ} (C₁ C₂ : Circuit N) :
    singleQubitGateCount (C₁ ++ C₂) = singleQubitGateCount C₁ + singleQubitGateCount C₂ := by
  simp [singleQubitGateCount, List.countP_append]

/-- Factorization of `(pauliExpCircuit P wires hnd hne θ).matrix` into basis changes,
CNOT cascades, and the central `R_z(θ)` rotation. -/
theorem pauliExpCircuit_matrix_factor {N : ℕ} (P : PauliString N) (wires : List (Fin N))
    (hnd : wires.Nodup) (hne : wires ≠ []) (θ : ℝ) :
    ((pauliExpCircuit P wires hnd hne θ).matrix :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) =
      ((basisChangePost P).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      (Circuit.matrix (cnotCascade wires hnd).reverse :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      ((placeSingle (gateRz θ) (wires.getLast hne)).matrix :
        Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      ((cnotCascade wires hnd).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) *
      ((basisChangePre P).matrix : Matrix (Fin N → Bool) (Fin N → Bool) ℂ) := by
  simp only [pauliExpCircuit, zStringExpCircuit, Circuit.matrix_append, Circuit.matrix_cons,
    Circuit.matrix_nil, one_mul, Submonoid.coe_mul, Matrix.mul_assoc]

private lemma cnotCascade_twoQubitGateCount {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup) :
    twoQubitGateCount (cnotCascade wires hnd) = wires.length - 1 := by
  induction wires with
  | nil => simp [twoQubitGateCount, cnotCascade]
  | cons a tl ih =>
    cases tl with
    | nil => simp [twoQubitGateCount, cnotCascade]
    | cons b rest =>
      simp only [twoQubitGateCount, cnotCascade, List.countP_cons, cnotPlaced, beq_self_eq_true,
        ↓reduceIte]
      have hsub := ih (List.nodup_cons.mp hnd).2
      simp only [twoQubitGateCount] at hsub
      rw [hsub]
      simp

private lemma basisChangePre_twoQubitGateCount {N : ℕ} (P : PauliString N) :
    twoQubitGateCount (basisChangePre P) = 0 := by
  simp [twoQubitGateCount, basisChangePre, placeSingle]

private lemma basisChangePost_twoQubitGateCount {N : ℕ} (P : PauliString N) :
    twoQubitGateCount (basisChangePost P) = 0 := by
  simp [twoQubitGateCount, basisChangePost, placeSingle]

/-- `zStringExpCircuit` uses exactly `2 * (wires.length - 1)` two-qubit CNOT gates. -/
theorem zStringExpCircuit_twoQubitGateCount {N : ℕ} (wires : List (Fin N)) (hnd : wires.Nodup)
    (hne : wires ≠ []) (θ : ℝ) :
    twoQubitGateCount (zStringExpCircuit wires hnd hne θ) = 2 * (wires.length - 1) := by
  simp only [twoQubitGateCount, zStringExpCircuit, List.countP_append, List.countP_cons,
    List.countP_nil, List.countP_reverse, placeSingle, Nat.reduceBEq, Bool.false_eq_true,
    ↓reduceIte]
  have h1 := cnotCascade_twoQubitGateCount wires hnd
  simp only [twoQubitGateCount] at h1
  rw [h1]
  omega

/-- `pauliExpCircuit` uses exactly `2 * (wires.length - 1)` two-qubit CNOT gates. -/
theorem pauliExpCircuit_twoQubitGateCount {N : ℕ} (P : PauliString N) (wires : List (Fin N))
    (hnd : wires.Nodup) (hne : wires ≠ []) (θ : ℝ) :
    twoQubitGateCount (pauliExpCircuit P wires hnd hne θ) = 2 * (wires.length - 1) := by
  simp only [twoQubitGateCount, pauliExpCircuit, List.countP_append]
  have hpre := basisChangePre_twoQubitGateCount P
  have hpost := basisChangePost_twoQubitGateCount P
  have hz := zStringExpCircuit_twoQubitGateCount wires hnd hne θ
  simp only [twoQubitGateCount] at hpre hpost hz
  omega

/-- The 8-subcircuit UCC doubles circuit uses exactly
`16 * ((doubleSupportWires l k j i).length - 1)` CNOTs, bounded above by `16 * (N - 1)`. -/
theorem uccDoublesCircuit_twoQubitGateCount {N : ℕ} (l k j i : Fin N) (hlk : l < k) (θ : ℝ) :
    twoQubitGateCount (uccDoublesCircuit l k j i hlk θ) =
      16 * ((doubleSupportWires l k j i).length - 1) ∧
    twoQubitGateCount (uccDoublesCircuit l k j i hlk θ) ≤ 16 * (N - 1) := by
  have hnd : (doubleSupportWires l k j i).Nodup := (List.nodup_finRange N).filter _
  have hne : doubleSupportWires l k j i ≠ [] := by
    intro hemp
    have hmem : l ∈ doubleSupportWires l k j i := by simp [doubleSupportWires, le_of_lt hlk]
    rw [hemp] at hmem; exact List.not_mem_nil hmem
  have hflat : ∀ (L : List (Fin 8)) (f : Fin 8 → Circuit N) (c : ℕ),
      (∀ r ∈ L, twoQubitGateCount (f r) = c) →
      twoQubitGateCount (L.flatMap f) = L.length * c := by
    intro L f c hc
    induction L with
    | nil => simp [twoQubitGateCount]
    | cons a tl ih =>
      simp only [twoQubitGateCount, List.flatMap_cons, List.countP_append, List.length_cons]
      have ha := hc a (List.mem_cons_self ..)
      have htl := ih (fun r hr ↦ hc r (List.mem_cons_of_mem _ hr))
      simp only [twoQubitGateCount] at ha htl
      rw [ha, htl]
      ring
  have hcnt : twoQubitGateCount (uccDoublesCircuit l k j i hlk θ) =
      16 * ((doubleSupportWires l k j i).length - 1) := by
    rw [uccDoublesCircuit, hflat _ _ (2 * ((doubleSupportWires l k j i).length - 1))
      (fun r _ ↦ pauliExpCircuit_twoQubitGateCount _ _ hnd hne _)]
    simp only [List.length_finRange]
    ring
  refine ⟨hcnt, ?_⟩
  have hlen : (doubleSupportWires l k j i).length ≤ N := by
    have := List.length_filter_le (l := List.finRange N)
      (p := fun m ↦ decide ((l ≤ m ∧ m ≤ k) ∨ (j ≤ m ∧ m ≤ i)))
    simpa [doubleSupportWires] using this
  omega

end Papers.arxiv_2111_02589
