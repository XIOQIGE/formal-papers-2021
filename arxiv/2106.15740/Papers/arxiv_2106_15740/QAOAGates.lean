module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Danylo Lykov, Yuri Alexeev, "Importance of
   Diagonal Gates in Tensor Network Simulations", arXiv:2106.15740,
   https://arxiv.org/abs/2106.15740. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.GateMatrix
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# QAOA Gate Merging and Circuit Rewriting (`eq:zz_gates_circ`)

Formalizes the quantum gate definitions and gate-merging identities from Section 4.1 (`sec:zzgate`)
of `arXiv:2106.15740` (*Importance of Diagonal Gates in Tensor Network Simulations*, Lykov &
Alexeev, 2021).

## Main definitions

* `Papers.arxiv_2106_15740.rzMatrix`, `rxMatrix`, `zPowMatrix`, `xPowMatrix`, `zzMatrix`:
  single-qubit rotation/power matrices and the two-qubit `ZZ(γ) = exp(i γ Z ⊗ Z)` matrix.
* `Papers.arxiv_2106_15740.rzGate`, `rxGate`, `zPowGate`, `xPowGate`, `zzGate`:
  unitary `Gate` instances for the rotation, power, and `ZZ` gates.
* `Papers.arxiv_2106_15740.qaoaBlockUnoptimized`, `qaoaBlockOptimized`:
  the LHS (CNOT / Hadamard / Z-rotation decomposition) and RHS (`ZZ` + X-rotation) of Eq. `(4)`.

## Main results

* `Papers.arxiv_2106_15740.hadamardMatrix_mul_pauliZ_mul_hadamardMatrix`: `H Z H = X`.
* `Papers.arxiv_2106_15740.hadamardMatrix_conj_rzMatrix`,
  `hadamardMatrix_conj_zPowMatrix`: `H R_z(θ) H = R_x(θ)` and `H Z^t H = X^t`.
* `Papers.arxiv_2106_15740.cnotMatrix_conj_rz_neg_eq_zz`:
  `CNOT (I ⊗ R_z(-2γ)) CNOT = exp(i γ Z ⊗ Z)`.
* `Papers.arxiv_2106_15740.eq4_twoQubitCircuit_matrix_eq`, `eq4_twoQubitCircuit_eval`,
  `eq4_placedCircuit_eval`: unitary and state-evaluation equivalence of `qaoaBlockUnoptimized`
  and `qaoaBlockOptimized`, lifted to arbitrary distinct wire pairs in an `n`-qubit register.
-/

public section

namespace Papers.arxiv_2106_15740

open Matrix NormedSpace Cslib.Quantum
open scoped Kronecker

/-! ### Matrix exponential unitarity and conjugation helpers -/

/-- For a Hermitian matrix `H` and real angle `θ`, `exp(i θ H)` is unitary. -/
theorem exp_imaginary_isHermitian_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (θ : ℝ) :
    exp ((Complex.I * (θ : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  set A : Matrix ι ι ℂ := (Complex.I * (θ : ℂ)) • H
  have hA : Aᴴ = -A := by
    dsimp only [A]
    rw [conjTranspose_smul, hH.eq, star_mul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, ← neg_smul]
    congr 1
    ring
  have hexpH : (exp A)ᴴ = exp (-A) := by
    rw [← exp_conjTranspose, hA]
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hexpH, Matrix.exp_neg]
  exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_exp A))

/-- For a Hermitian matrix `H` and real angle `θ`, `exp(-i θ H)` is unitary. -/
theorem exp_neg_imaginary_isHermitian_mem_unitaryGroup {ι : Type*} [Fintype ι]
    [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHermitian) (θ : ℝ) :
    exp ((-Complex.I * (θ : ℂ)) • H) ∈ unitaryGroup ι ℂ := by
  have h := exp_imaginary_isHermitian_mem_unitaryGroup H hH (-θ)
  convert h using 2
  simp [neg_mul]

/-- Conjugating a matrix exponential by an involution `U` (`U * U = 1`) moves conjugation inside
the exponent. -/
theorem exp_conj_involutive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U A : Matrix ι ι ℂ) (hU : U * U = 1) :
    U * exp A * U = exp (U * A * U) := by
  have hu : IsUnit U := ⟨⟨U, U, hU, hU⟩, rfl⟩
  have hinv : U⁻¹ = U := Matrix.inv_eq_right_inv hU
  have h := Matrix.exp_conj U A hu
  rw [hinv] at h
  exact h.symm

/-! ### Single-qubit rotation/power gates and two-qubit ZZ gate -/

/-- Single-qubit Z-rotation matrix `R_z(θ) = exp(-i (θ / 2) Z)`. -/
noncomputable def rzMatrix (θ : ℂ) : Matrix Bool Bool ℂ :=
  exp ((-Complex.I * (θ / 2)) • pauliZ)

/-- Single-qubit X-rotation matrix `R_x(θ) = exp(-i (θ / 2) X)`. -/
noncomputable def rxMatrix (θ : ℂ) : Matrix Bool Bool ℂ :=
  exp ((-Complex.I * (θ / 2)) • pauliX)

/-- Fractional Pauli-Z power matrix `Z^t = diag(1, exp(i π t))`. -/
noncomputable def zPowMatrix (t : ℝ) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun b => if b then Complex.exp (Complex.I * Real.pi * t) else 1

/-- Fractional Pauli-X power matrix `X^t = H Z^t H`. -/
noncomputable def xPowMatrix (t : ℝ) : Matrix Bool Bool ℂ :=
  Gate.hadamardMatrix * zPowMatrix t * Gate.hadamardMatrix

/-- Two-qubit `ZZ(γ)` gate matrix `exp(i γ (Z ⊗ Z))` on `Bool × Bool`. -/
noncomputable def zzMatrix (γ : ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  exp ((Complex.I * γ) • (pauliZ ⊗ₖ pauliZ))

theorem zzMatrix_eq_exp (γ : ℂ) :
    zzMatrix γ = exp ((Complex.I * γ) • (pauliZ ⊗ₖ pauliZ)) := by
  rw [zzMatrix]

theorem rzMatrix_mem_unitaryGroup (θ : ℝ) : rzMatrix θ ∈ unitaryGroup Bool ℂ := by
  simpa [rzMatrix, Complex.ofReal_div, Complex.ofReal_ofNat] using
    exp_neg_imaginary_isHermitian_mem_unitaryGroup pauliZ pauliZ_isHermitian (θ / 2)

theorem rxMatrix_mem_unitaryGroup (θ : ℝ) : rxMatrix θ ∈ unitaryGroup Bool ℂ := by
  simpa [rxMatrix, Complex.ofReal_div, Complex.ofReal_ofNat] using
    exp_neg_imaginary_isHermitian_mem_unitaryGroup pauliX pauliX_isHermitian (θ / 2)

theorem zPowMatrix_mem_unitaryGroup (t : ℝ) : zPowMatrix t ∈ unitaryGroup Bool ℂ := by
  rw [mem_unitaryGroup_iff]
  ext b c
  cases b <;> cases c <;>
    simp [zPowMatrix, Matrix.mul_apply, star_eq_conjTranspose, Complex.conj_ofReal,
      ← Complex.exp_conj, Complex.conj_I, ← Complex.exp_add]

theorem xPowMatrix_mem_unitaryGroup (t : ℝ) : xPowMatrix t ∈ unitaryGroup Bool ℂ := by
  let H : unitaryGroup Bool ℂ := ⟨Gate.hadamardMatrix, Gate.hadamardMatrix_mem_unitaryGroup⟩
  let Zt : unitaryGroup Bool ℂ := ⟨zPowMatrix t, zPowMatrix_mem_unitaryGroup t⟩
  exact (H * Zt * H).2

theorem pauliZ_kronecker_pauliZ_isHermitian :
    Matrix.IsHermitian (pauliZ ⊗ₖ pauliZ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [conjTranspose_apply, kroneckerMap_apply, pauliZ_apply]

theorem zzMatrix_mem_unitaryGroup (γ : ℝ) : zzMatrix γ ∈ unitaryGroup (Bool × Bool) ℂ :=
  exp_imaginary_isHermitian_mem_unitaryGroup
    (pauliZ ⊗ₖ pauliZ) pauliZ_kronecker_pauliZ_isHermitian γ

/-- Single-qubit Z-rotation gate `R_z(θ) : Gate 1`. -/
noncomputable def rzGate (θ : ℝ) : Gate 1 :=
  ⟨(rzMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (rzMatrix_mem_unitaryGroup θ)⟩

/-- Single-qubit X-rotation gate `R_x(θ) : Gate 1`. -/
noncomputable def rxGate (θ : ℝ) : Gate 1 :=
  ⟨(rxMatrix θ).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (rxMatrix_mem_unitaryGroup θ)⟩

/-- Fractional Z-power gate `Z^t : Gate 1`. -/
noncomputable def zPowGate (t : ℝ) : Gate 1 :=
  ⟨(zPowMatrix t).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (zPowMatrix_mem_unitaryGroup t)⟩

/-- Fractional X-power gate `X^t : Gate 1`. -/
noncomputable def xPowGate (t : ℝ) : Gate 1 :=
  ⟨(xPowMatrix t).submatrix (Equiv.funUnique (Fin 1) Bool) (Equiv.funUnique (Fin 1) Bool),
    submatrix_equiv_mem_unitary.mpr (xPowMatrix_mem_unitaryGroup t)⟩

/-- Two-qubit `ZZ(γ) : Gate 2` gate (`exp(i γ Z ⊗ Z)`). -/
noncomputable def zzGate (γ : ℝ) : Gate 2 :=
  ⟨(zzMatrix γ).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool),
    submatrix_equiv_mem_unitary.mpr (zzMatrix_mem_unitaryGroup γ)⟩

theorem hadamardMatrix_mul_self :
    Gate.hadamardMatrix * Gate.hadamardMatrix = 1 := by
  have h := Gate.hadamardMatrix_mem_unitaryGroup.2
  rwa [star_eq_conjTranspose, ← star_eq_conjTranspose, Gate.star_hadamardMatrix] at h

/-- Hadamard conjugation maps Pauli-Z to Pauli-X: `H Z H = X`. -/
theorem hadamardMatrix_mul_pauliZ_mul_hadamardMatrix :
    Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrix = pauliX := by
  have h2 : (((Real.sqrt 2 : ℂ) ^ 2)⁻¹ : ℂ) * 2 = 1 := by
    have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    rw [hsq]
    norm_num
  ext b c
  cases b <;> cases c <;>
    simp [Gate.hadamardMatrix, pauliZ_apply, pauliX_apply, Matrix.mul_apply] <;>
    ring_nf <;> simp [h2]

/-- Hadamard conjugation of any matrix exponential of `θ • pauliZ` gives `exp (θ • pauliX)`. -/
theorem hadamardMatrix_conj_exp_pauliZ (θ : ℂ) :
    Gate.hadamardMatrix * exp (θ • pauliZ) * Gate.hadamardMatrix = exp (θ • pauliX) := by
  rw [exp_conj_involutive _ _ hadamardMatrix_mul_self, Matrix.mul_smul, Matrix.smul_mul,
    hadamardMatrix_mul_pauliZ_mul_hadamardMatrix]

/-- Hadamard conjugation converts `R_z(θ)` to `R_x(θ)`: `H R_z(θ) H = R_x(θ)`. -/
theorem hadamardMatrix_conj_rzMatrix (θ : ℂ) :
    Gate.hadamardMatrix * rzMatrix θ * Gate.hadamardMatrix = rxMatrix θ :=
  hadamardMatrix_conj_exp_pauliZ (-Complex.I * (θ / 2))

/-- Hadamard conjugation converts `Z^t` to `X^t`: `H Z^t H = X^t`. -/
theorem hadamardMatrix_conj_zPowMatrix (t : ℝ) :
    Gate.hadamardMatrix * zPowMatrix t * Gate.hadamardMatrix = xPowMatrix t := by
  rw [xPowMatrix]

/-- Hadamard conjugation at `Gate 1` level: `H * rzGate θ * H = rxGate θ`. -/
theorem hadamard_conj_rzGate (θ : ℝ) :
    Gate.hadamard * rzGate θ * Gate.hadamard = rxGate θ := by
  apply Subtype.ext
  change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (rxGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  simp only [Gate.hadamard, rzGate, rxGate, submatrix_mul_equiv]
  rw [hadamardMatrix_conj_rzMatrix]

/-- Hadamard conjugation at `Gate 1` level for power gates: `H * zPowGate t * H = xPowGate t`. -/
theorem hadamard_conj_zPowGate (t : ℝ) :
    Gate.hadamard * zPowGate t * Gate.hadamard = xPowGate t := by
  apply Subtype.ext
  change (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (zPowGate t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) *
      (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
    (xPowGate t : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
  simp only [Gate.hadamard, zPowGate, xPowGate, submatrix_mul_equiv]
  rw [hadamardMatrix_conj_zPowMatrix]

/-- CNOT conjugation maps `I ⊗ Z` to `Z ⊗ Z`. -/
theorem cnotMatrix_conj_one_kronecker_pauliZ :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) * Gate.cnotMatrix =
      pauliZ ⊗ₖ pauliZ := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Gate.cnotMatrix_apply,
      kroneckerMap_apply, pauliZ_apply]

/-- CNOT conjugation lifts to exponentials:
`CNOT (I ⊗ exp (θ Z)) CNOT = exp (θ (Z ⊗ Z))`. -/
theorem cnotMatrix_conj_exp_one_kronecker_pauliZ (θ : ℂ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ exp (θ • pauliZ)) * Gate.cnotMatrix =
      exp (θ • (pauliZ ⊗ₖ pauliZ)) := by
  have hcomm : Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ exp (θ • pauliZ)) *
      Gate.cnotMatrix =
      Gate.cnotMatrix * exp (θ • ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ)) * Gate.cnotMatrix := by
    have hdiag : (1 : Matrix Bool Bool ℂ) ⊗ₖ exp (θ • pauliZ) =
        exp (θ • ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ)) := by
      have hpz : θ • pauliZ = Matrix.diagonal fun b => θ * (if b then -1 else 1) := by
        ext b c
        cases b <;> cases c <;> simp [pauliZ_apply]
      have h1pz : θ • ((1 : Matrix Bool Bool ℂ) ⊗ₖ pauliZ) =
          Matrix.diagonal fun p : Bool × Bool => θ * (if p.2 then -1 else 1) := by
        ext ⟨a, b⟩ ⟨c, d⟩
        cases a <;> cases b <;> cases c <;> cases d <;>
          simp [kroneckerMap_apply, pauliZ_apply]
      rw [hpz, h1pz, Matrix.exp_diagonal, Matrix.exp_diagonal]
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [kroneckerMap_apply]
    rw [hdiag]
  rw [hcomm, exp_conj_involutive _ _ Gate.cnotMatrix_mul_self, Matrix.mul_smul,
    Matrix.smul_mul, cnotMatrix_conj_one_kronecker_pauliZ]

/-- CNOT conjugation of `I ⊗ R_z(-2γ)` yields `ZZ(γ) = exp(i γ Z ⊗ Z)`. -/
theorem cnotMatrix_conj_rz_neg_eq_zz (γ : ℂ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix (-2 * γ)) * Gate.cnotMatrix =
      zzMatrix γ := by
  have harg : -Complex.I * (-2 * γ / 2) = Complex.I * γ := by ring
  rw [rzMatrix, harg, zzMatrix]
  exact cnotMatrix_conj_exp_one_kronecker_pauliZ (Complex.I * γ)

/-- CNOT conjugation of `I ⊗ R_z(2γ)` yields `ZZ(-γ) = exp(-i γ Z ⊗ Z)`. -/
theorem cnotMatrix_conj_rz_eq_zz_neg (γ : ℂ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix (2 * γ)) * Gate.cnotMatrix =
      zzMatrix (-γ) := by
  have h := cnotMatrix_conj_rz_neg_eq_zz (-γ)
  have harg : -2 * (-γ) = 2 * γ := by ring
  rwa [harg] at h

/-- CNOT conjugation of `I ⊗ Z^{2γ}` in fractional-power convention (`Z^t = diag(1, exp(i π t))`)
equals `exp(i π γ) • ZZ(-π γ)`. -/
theorem cnotMatrix_conj_zPow_eq (γ : ℝ) :
    Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ zPowMatrix (2 * γ)) * Gate.cnotMatrix =
      Complex.exp (Complex.I * Real.pi * γ) • zzMatrix (-(Real.pi * γ)) := by
  have hzz : zzMatrix (-(Real.pi * γ)) =
      Matrix.diagonal fun p : Bool × Bool =>
        if p.1 = p.2 then Complex.exp (-Complex.I * Real.pi * γ)
        else Complex.exp (Complex.I * Real.pi * γ) := by
    have hdiag : (Complex.I * (-(Real.pi * γ) : ℂ)) • (pauliZ ⊗ₖ pauliZ) =
        Matrix.diagonal fun p : Bool × Bool =>
          if p.1 = p.2 then -Complex.I * Real.pi * γ else Complex.I * Real.pi * γ := by
      ext ⟨a, b⟩ ⟨c, d⟩
      cases a <;> cases b <;> cases c <;> cases d <;>
        simp [kroneckerMap_apply, pauliZ_apply] <;> ring
    rw [zzMatrix, hdiag, Matrix.exp_diagonal]
    ext ⟨a, b⟩ ⟨c, d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [Complex.exp_eq_exp_ℂ]
  rw [hzz]
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Gate.cnotMatrix_apply,
      kroneckerMap_apply, zPowMatrix, ← Complex.exp_add] <;>
    ring_nf

/-! ### Circuit placement and Eq. (4) (`eq:zz_gates_circ`) circuit equivalence -/

/-- Embedding of qubit `i : Fin n` as a `Fin 1 ↪ Fin n`. -/
abbrev wireEmb {n : ℕ} (i : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Two-wire embedding `(i, j) : Fin 2 ↪ Fin n` for distinct qubits `i ≠ j`. -/
abbrev twoWireEmb {n : ℕ} (i j : Fin n) (hij : i ≠ j) : Fin 2 ↪ Fin n :=
  ⟨fun k => if k = 0 then i else j, by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all⟩

/-- Place a 1-qubit gate on qubit `i`. -/
abbrev placeOne {n : ℕ} (g : Gate 1) (i : Fin n) : PlacedGate n :=
  ⟨1, g, wireEmb i⟩

theorem placeOne_wires {n : ℕ} (g : Gate 1) (i : Fin n) (k : Fin 1) :
    (placeOne g i).wires k = i :=
  rfl

/-- Place a 2-qubit gate on distinct qubits `i, j`. -/
abbrev placeTwo {n : ℕ} (g : Gate 2) (i j : Fin n) (hij : i ≠ j) : PlacedGate n :=
  ⟨2, g, twoWireEmb i j hij⟩

private theorem placeOne_matrix_finTwo (g : Gate 1) (k : Fin 2) :
    ((placeOne g k).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      let G := (g : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix
        (Equiv.funUnique (Fin 1) Bool).symm (Equiv.funUnique (Fin 1) Bool).symm
      ((if k = 0 then G ⊗ₖ (1 : Matrix Bool Bool ℂ) else (1 : Matrix Bool Bool ℂ) ⊗ₖ G)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
  ext y x
  have hk : k = 0 ∨ k = 1 := by
    fin_cases k
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hk with rfl | rfl
  · rw [PlacedGate.matrix_apply, submatrix_apply]
    simp only [↓reduceIte, kroneckerMap_apply, submatrix_apply, finTwoArrowEquiv_apply,
      piFinTwoEquiv, Matrix.one_apply]
    have hcond :
        (∀ j : Fin 2, (¬∃ i : Fin 1, (placeOne g (0 : Fin 2)).wires i = j) → y j = x j) ↔
          y 1 = x 1 := by
      constructor
      · intro h
        exact h 1 (by
          rintro ⟨i, hi⟩
          have hw : (placeOne g (0 : Fin 2)).wires i = 0 := rfl
          rw [hw] at hi
          exact absurd hi (by decide))
      · intro h j hj
        fin_cases j
        · exact absurd ⟨0, rfl⟩ hj
        · exact h
    by_cases hy1 : y 1 = x 1
    · simp only [hy1, ↓reduceIte, mul_one]
      split_ifs with hL
      · congr 1
      · exact absurd (hcond.mpr hy1) hL
    · simp only [hy1, ↓reduceIte, mul_zero]
      split_ifs with hL
      · exact absurd (hcond.mp hL) hy1
      · rfl
  · rw [PlacedGate.matrix_apply, submatrix_apply]
    have hne : (1 : Fin 2) ≠ 0 := by decide
    simp only [hne, ↓reduceIte, kroneckerMap_apply, submatrix_apply, finTwoArrowEquiv_apply,
      piFinTwoEquiv, Matrix.one_apply]
    have hcond :
        (∀ j : Fin 2, (¬∃ i : Fin 1, (placeOne g (1 : Fin 2)).wires i = j) → y j = x j) ↔
          y 0 = x 0 := by
      constructor
      · intro h
        exact h 0 (by
          rintro ⟨i, hi⟩
          have hw : (placeOne g (1 : Fin 2)).wires i = 1 := rfl
          rw [hw] at hi
          exact absurd hi (by decide))
      · intro h j hj
        fin_cases j
        · exact h
        · exact absurd ⟨0, rfl⟩ hj
    by_cases hy0 : y 0 = x 0
    · simp only [hy0, ↓reduceIte, one_mul]
      split_ifs with hL
      · congr 1
      · exact absurd (hcond.mpr hy0) hL
    · simp only [hy0, ↓reduceIte, zero_mul]
      split_ifs with hL
      · exact absurd (hcond.mp hL) hy0
      · rfl

private theorem placeTwo_cnot_matrix_finTwo :
    ((placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      Gate.cnotMatrix.submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
  ext y x
  rw [PlacedGate.matrix_apply, submatrix_apply]
  have htriv :
      ∀ j : Fin 2, (¬∃ i : Fin 2, (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires i = j) →
        y j = x j := by
    intro j hj
    exfalso
    fin_cases j
    · exact hj ⟨0, rfl⟩
    · exact hj ⟨1, rfl⟩
  have hdrop :
      (if ∀ j : Fin 2, (¬∃ i, (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires i = j) →
          y j = x j then
          (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
            (y ∘ (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires)
            (x ∘ (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires)
        else 0) =
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires)
        (x ∘ (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires) := by
    split_ifs with hL
    · rfl
    · exact absurd htriv hL
  change (if ∀ j : Fin 2, (¬∃ i, (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires i = j) →
      y j = x j then
      (Gate.cnot : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (y ∘ (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires)
        (x ∘ (placeTwo Gate.cnot (0 : Fin 2) 1 (by decide)).wires)
    else 0) = Gate.cnotMatrix (finTwoArrowEquiv Bool y) (finTwoArrowEquiv Bool x)
  rw [hdrop, Gate.cnot_apply, Gate.cnotMatrix_apply]
  have heq : y ∘ twoWireEmb (0 : Fin 2) 1 (by decide) =
      Function.update (x ∘ twoWireEmb (0 : Fin 2) 1 (by decide)) (1 : Fin 2)
        ((x ∘ twoWireEmb (0 : Fin 2) 1 (by decide)) (1 : Fin 2) ^^
          (x ∘ twoWireEmb (0 : Fin 2) 1 (by decide)) (0 : Fin 2)) ↔
      (finTwoArrowEquiv Bool y).1 = (finTwoArrowEquiv Bool x).1 ∧
        (finTwoArrowEquiv Bool y).2 =
          ((finTwoArrowEquiv Bool x).2 ^^ (finTwoArrowEquiv Bool x).1) := by
    have h00 : twoWireEmb (0 : Fin 2) 1 (by decide) 0 = 0 := rfl
    have h01 : twoWireEmb (0 : Fin 2) 1 (by decide) 1 = 1 := rfl
    have hne01 : (0 : Fin 2) ≠ 1 := by decide
    simp only [funext_iff, Fin.forall_fin_two, Function.comp_apply, Function.update_apply,
      finTwoArrowEquiv_apply, piFinTwoEquiv, h00, h01, hne01, ↓reduceIte]
  change (if y ∘ twoWireEmb (0 : Fin 2) 1 (by decide) =
      Function.update (x ∘ twoWireEmb (0 : Fin 2) 1 (by decide)) (1 : Fin 2)
        ((x ∘ twoWireEmb (0 : Fin 2) 1 (by decide)) (1 : Fin 2) ^^
          (x ∘ twoWireEmb (0 : Fin 2) 1 (by decide)) (0 : Fin 2))
      then (1 : ℂ) else 0) =
    if (finTwoArrowEquiv Bool y).1 = (finTwoArrowEquiv Bool x).1 ∧
      (finTwoArrowEquiv Bool y).2 =
        ((finTwoArrowEquiv Bool x).2 ^^ (finTwoArrowEquiv Bool x).1)
    then 1 else 0
  simp only [heq]

/-- Matrix of `placeTwo (zzGate γ) 0 1` on `Fin 2 → Bool` equals `zzMatrix γ` under
`finTwoArrowEquiv Bool`. -/
theorem placeTwo_zz_matrix_finTwo (γ : ℝ) :
    ((placeTwo (zzGate γ) (0 : Fin 2) 1 (by decide)).matrix :
        Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (zzMatrix γ).submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
  ext y x
  rw [PlacedGate.matrix_apply, submatrix_apply]
  have htriv :
      ∀ j : Fin 2, (¬∃ i : Fin 2, (placeTwo (zzGate γ) (0 : Fin 2) 1 (by decide)).wires i = j) →
        y j = x j := by
    intro j hj
    exfalso
    fin_cases j
    · exact hj ⟨0, rfl⟩
    · exact hj ⟨1, rfl⟩
  split_ifs with hL
  · simp only [zzGate, finTwoArrowEquiv_apply, piFinTwoEquiv]
    rfl
  · exact absurd htriv hL

/-- Unoptimized 2-qubit QAOA block (LHS of Eq. `(4)`, `eq:zz_gates_circ`), parameterized by
`γ` (giving `R_z(-2γ) = exp(i γ Z)` on the target wire) and `β` (giving `R_z(2β)` on both
wires). -/
noncomputable def qaoaBlockUnoptimized (γ β : ℝ) : Circuit 2 :=
  [ placeTwo Gate.cnot 0 1 (by decide),
    placeOne (rzGate (-2 * γ)) 1,
    placeTwo Gate.cnot 0 1 (by decide),
    placeOne Gate.hadamard 0,
    placeOne Gate.hadamard 1,
    placeOne (rzGate (2 * β)) 0,
    placeOne (rzGate (2 * β)) 1,
    placeOne Gate.hadamard 0,
    placeOne Gate.hadamard 1 ]

/-- Optimized 2-qubit QAOA block (RHS of Eq. `(4)`, `eq:zz_gates_circ`): a single `ZZ(γ)` gate
followed by `R_x(2β)` on both qubits. -/
noncomputable def qaoaBlockOptimized (γ β : ℝ) : Circuit 2 :=
  [ placeTwo (zzGate γ) 0 1 (by decide),
    placeOne (rxGate (2 * β)) 0,
    placeOne (rxGate (2 * β)) 1 ]

@[simp] theorem qaoaBlockOptimized_length (γ β : ℝ) :
    (qaoaBlockOptimized γ β).length = 3 := by
  rw [qaoaBlockOptimized]
  rfl

theorem qaoaBlockOptimized_getElem_zero (γ β : ℝ) (h : 0 < (qaoaBlockOptimized γ β).length) :
    (qaoaBlockOptimized γ β)[0]'h = placeTwo (zzGate γ) 0 1 (by decide) := by
  simp only [qaoaBlockOptimized, List.getElem_cons_zero]

private theorem submatrix_finTwo_placeOne_hadamard (k : Fin 2) :
    ((placeOne Gate.hadamard k).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (if k = 0 then Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)
       else (1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
  rw [placeOne_matrix_finTwo]
  have hG : (Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix
      (Equiv.funUnique (Fin 1) Bool).symm (Equiv.funUnique (Fin 1) Bool).symm =
      Gate.hadamardMatrix := by
    ext b c; simp [Gate.hadamard, submatrix_apply]
  dsimp only
  rw [hG]

private theorem submatrix_finTwo_placeOne_rz (θ : ℝ) (k : Fin 2) :
    ((placeOne (rzGate θ) k).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (if k = 0 then rzMatrix θ ⊗ₖ (1 : Matrix Bool Bool ℂ)
       else (1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix θ).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
  rw [placeOne_matrix_finTwo]
  have hG : (rzGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix
      (Equiv.funUnique (Fin 1) Bool).symm (Equiv.funUnique (Fin 1) Bool).symm =
      rzMatrix θ := by
    ext b c; simp [rzGate, submatrix_apply]
  dsimp only
  rw [hG]

private theorem submatrix_finTwo_placeOne_rx (θ : ℝ) (k : Fin 2) :
    ((placeOne (rxGate θ) k).matrix : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) =
      (if k = 0 then rxMatrix θ ⊗ₖ (1 : Matrix Bool Bool ℂ)
       else (1 : Matrix Bool Bool ℂ) ⊗ₖ rxMatrix θ).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
  rw [placeOne_matrix_finTwo]
  have hG : (rxGate θ : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ).submatrix
      (Equiv.funUnique (Fin 1) Bool).symm (Equiv.funUnique (Fin 1) Bool).symm =
      rxMatrix θ := by
    ext b c; simp [rxGate, submatrix_apply]
  dsimp only
  rw [hG]

/-- **Eq. (4) (`eq:zz_gates_circ`) circuit equivalence**: merging the CNOT-enclosed `R_z(-2γ)`
into `ZZ(γ)` and the Hadamard-enclosed `R_z(2β)` gates into `R_x(2β)` yields an identical
2-qubit circuit unitary. -/
theorem eq4_twoQubitCircuit_matrix_eq (γ β : ℝ) :
    (qaoaBlockUnoptimized γ β).matrix = (qaoaBlockOptimized γ β).matrix := by
  apply Subtype.ext
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hH1 : ((placeOne Gate.hadamard (1 : Fin 2)).matrix : Matrix (Fin 2 → Bool) _ ℂ) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    rw [submatrix_finTwo_placeOne_hadamard 1]
    simp only [h10, ↓reduceIte]
  have hH0 : ((placeOne Gate.hadamard (0 : Fin 2)).matrix : Matrix (Fin 2 → Bool) _ ℂ) =
      (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    rw [submatrix_finTwo_placeOne_hadamard 0]
    simp only [↓reduceIte]
  have hRz1 (θ : ℝ) : ((placeOne (rzGate θ) (1 : Fin 2)).matrix : Matrix (Fin 2 → Bool) _ ℂ) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix θ).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    rw [submatrix_finTwo_placeOne_rz θ 1]
    simp only [h10, ↓reduceIte]
  have hRz0 (θ : ℝ) : ((placeOne (rzGate θ) (0 : Fin 2)).matrix : Matrix (Fin 2 → Bool) _ ℂ) =
      (rzMatrix θ ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    rw [submatrix_finTwo_placeOne_rz θ 0]
    simp only [↓reduceIte]
  have hRx1 (θ : ℝ) : ((placeOne (rxGate θ) (1 : Fin 2)).matrix : Matrix (Fin 2 → Bool) _ ℂ) =
      ((1 : Matrix Bool Bool ℂ) ⊗ₖ rxMatrix θ).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    rw [submatrix_finTwo_placeOne_rx θ 1]
    simp only [h10, ↓reduceIte]
  have hRx0 (θ : ℝ) : ((placeOne (rxGate θ) (0 : Fin 2)).matrix : Matrix (Fin 2 → Bool) _ ℂ) =
      (rxMatrix θ ⊗ₖ (1 : Matrix Bool Bool ℂ)).submatrix
        (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool) := by
    rw [submatrix_finTwo_placeOne_rx θ 0]
    simp only [↓reduceIte]
  have hH_pair : ((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix) *
      (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      Gate.hadamardMatrix ⊗ₖ Gate.hadamardMatrix := by
    rw [← mul_kronecker_mul, one_mul, mul_one]
  have hRz_pair : ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix ((2 * β : ℝ) : ℂ)) *
      (rzMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      rzMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ rzMatrix ((2 * β : ℝ) : ℂ) := by
    rw [← mul_kronecker_mul, one_mul, mul_one]
  have hRx_pair : ((1 : Matrix Bool Bool ℂ) ⊗ₖ rxMatrix ((2 * β : ℝ) : ℂ)) *
      (rxMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) =
      rxMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ rxMatrix ((2 * β : ℝ) : ℂ) := by
    rw [← mul_kronecker_mul, one_mul, mul_one]
  have hH : (Gate.hadamardMatrix ⊗ₖ Gate.hadamardMatrix) *
      (rzMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ rzMatrix ((2 * β : ℝ) : ℂ)) *
      (Gate.hadamardMatrix ⊗ₖ Gate.hadamardMatrix) =
      rxMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ rxMatrix ((2 * β : ℝ) : ℂ) := by
    rw [← mul_kronecker_mul, ← mul_kronecker_mul, hadamardMatrix_conj_rzMatrix]
  have hCNOT : Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix ((-2 * γ : ℝ) : ℂ)) *
      Gate.cnotMatrix = zzMatrix (γ : ℂ) := by
    have hneg2g : ((-2 * γ : ℝ) : ℂ) = -2 * (γ : ℂ) := by push_cast; ring
    rw [hneg2g]
    exact cnotMatrix_conj_rz_neg_eq_zz (γ : ℂ)
  simp only [qaoaBlockUnoptimized, qaoaBlockOptimized, Circuit.matrix_cons, Circuit.matrix_nil,
    one_mul, Submonoid.coe_mul]
  rw [hH1, hH0, hRz1 (2 * β), hRz0 (2 * β), hRz1 (-2 * γ), hRx1 (2 * β), hRx0 (2 * β),
    placeTwo_cnot_matrix_finTwo, placeTwo_zz_matrix_finTwo γ]
  simp only [submatrix_mul_equiv]
  refine congrArg (fun M : Matrix (Bool × Bool) (Bool × Bool) ℂ =>
    M.submatrix (finTwoArrowEquiv Bool) (finTwoArrowEquiv Bool)) ?_
  calc
    ((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix) *
        (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix ((2 * β : ℝ) : ℂ)) *
        (rzMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        ((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix) *
        (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ)) *
        Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix ((-2 * γ : ℝ) : ℂ)) *
        Gate.cnotMatrix
      = (((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix) *
          (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix ((2 * β : ℝ) : ℂ)) *
            (rzMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
          (((1 : Matrix Bool Bool ℂ) ⊗ₖ Gate.hadamardMatrix) *
            (Gate.hadamardMatrix ⊗ₖ (1 : Matrix Bool Bool ℂ))) *
          (Gate.cnotMatrix * ((1 : Matrix Bool Bool ℂ) ⊗ₖ rzMatrix ((-2 * γ : ℝ) : ℂ)) *
            Gate.cnotMatrix) := by
        simp only [mul_assoc]
    _ = (rxMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ rxMatrix ((2 * β : ℝ) : ℂ)) * zzMatrix (γ : ℂ) := by
        rw [hH_pair, hRz_pair, hH, hCNOT]
    _ = ((1 : Matrix Bool Bool ℂ) ⊗ₖ rxMatrix ((2 * β : ℝ) : ℂ)) *
          (rxMatrix ((2 * β : ℝ) : ℂ) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * zzMatrix (γ : ℂ) := by
        rw [hRx_pair]

/-- **Eq. (4) (`eq:zz_gates_circ`) state evaluation equivalence**: the decomposed and optimized
2-qubit circuits act identically on all 2-qubit quantum states. -/
theorem eq4_twoQubitCircuit_eval (γ β : ℝ) (ψ : Qubits 2) :
    (qaoaBlockUnoptimized γ β).eval ψ = (qaoaBlockOptimized γ β).eval ψ := by
  simp only [Circuit.eval, eq4_twoQubitCircuit_matrix_eq]

/-- **Placed Eq. (4) circuit equivalence on arbitrary `n`-qubit registers**: embedding both
blocks on any pair of distinct wires `e : Fin 2 ↪ Fin n` preserves the full `n`-qubit
unitary and state evaluation. -/
theorem eq4_placedCircuit_eval {n : ℕ} (e : Fin 2 ↪ Fin n) (γ β : ℝ) (ψ : Qubits n) :
    (Circuit.mapWires e (qaoaBlockUnoptimized γ β)).eval ψ =
      (Circuit.mapWires e (qaoaBlockOptimized γ β)).eval ψ := by
  have hm : (Circuit.mapWires e (qaoaBlockUnoptimized γ β)).matrix =
      (Circuit.mapWires e (qaoaBlockOptimized γ β)).matrix := by
    apply Subtype.ext
    ext y x
    rw [Circuit.matrix_mapWires, Circuit.matrix_mapWires, eq4_twoQubitCircuit_matrix_eq]
  simp only [Circuit.eval, hm]

end Papers.arxiv_2106_15740
