module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuki Takeuchi, Yasuhiro Takahashi, Tomoyuki
   Morimae, Seiichiro Tani, "Divide-and-conquer verification method for noisy intermediate-scale
   quantum computation", arXiv:2109.14928, https://arxiv.org/abs/2109.14928, DOI:
   https://doi.org/10.22331/q-2022-07-07-758. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM.Density
public import Papers.arxiv_2109_14928.SpaceDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Division with Respect to Time and Appendix B

Formalizes Section III.C (`\label{IIIC}`, Eq. `(\ref{clifford})`, and the random variable `β`)
and Appendix B (`\label{B}`, Eqs. `(\ref{B1})`–`(\ref{B3})`) of Takeuchi, Takahashi, Morimae,
and Tani, *Divide-and-conquer verification method for noisy intermediate-scale quantum
computation* (`arXiv:2109.14928`).

## Main definitions

* `pauliY`, `phaseS`, `cliffordOp`: Pauli-`Y`, phase gate `S = √Z`, and the eight Clifford
  operations `C_l = S^{δ_{l_1,1} δ_{l_2,0}} H^{δ_{l_1+l_2,1}} X^{l_3}` (Eq. `(\ref{clifford})`).
* `LeftReg`, `RightReg`, `DividedReg`, `augmentedInput`: the `(m+1)`-qubit left register,
  `(r+1)`-qubit right register, and input state `|0⟩⟨0| ⊗ ρ ⊗ |0⟩⟨0|`.
* `dividedGate1`, `dividedGate2`: the ideal divided `(m+1)`-qubit and `(r+1)`-qubit unitaries
  `D^{(1)}_{i,i',l}` and `D^{(2)}_{j,j',l}` of Fig. 4(c).
* `betaSign`, `betaObservable`, `betaPOVM`: the `±1` outcome function
  `β(i, j, i', j', l) = (-1)^{(1 + δ_{l_1,0} δ_{l_2,0}) o} α(i, j, i', j')`, its observable
  `B = Π_{β=1} - Π_{β=-1}`, and its two-outcome projective POVM.

## Main results

* `two_by_two_pauli_expansion`: Eq. `(\ref{B3})`, expanding any `2 × 2` matrix in `{I, X, Y, Z}`.
* `measure_prepare_tensor_identity`: the Peng–Harrow–Ozols–Wu wire-cutting identity for the
  Clifford family `{C_l}_{l ∈ {0,1}^3}`.
* `time_division_expectation_eq_crossTerm`: Appendix B main theorem, proving that
  `(1/2) ∑_l Tr[(D^{(1)}_l ⊗ D^{(2)}_l)(|0⟩⟨0| ⊗ ρ ⊗ |0⟩⟨0|) B_l] = q(i, j, i', j', k)`.
* `expect_betaSign_basis_measureDensity`: computational-basis measurement expectation of `β`
  on any density matrix `σ` equals `Re[Tr(σ B)]`.
-/

public section

namespace Papers.arxiv_2109_14928

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Pauli-`Y`, Phase `S`, Eq. `(\ref{B3})`, and Clifford family `C_l` -/

/-- The single-qubit Pauli-`Y` matrix `[[0, -i], [i, 0]]`. -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun a b ↦ if a = b then 0 else if a then Complex.I else -Complex.I

theorem pauliY_apply (a b : Bool) :
    pauliY a b = if a = b then 0 else if a then Complex.I else -Complex.I := by
  unfold pauliY
  rfl

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.conjTranspose_apply, pauliY_apply]

theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext a b
  cases a <;> cases b <;> simp [Matrix.mul_apply, pauliY_apply]

/-- The single-qubit phase gate `S = √Z = diag(1, i)` (`main.tex:285`). -/
noncomputable def phaseS : unitaryGroup Bool ℂ :=
  ⟨Matrix.diagonal (fun b ↦ if b then Complex.I else 1), by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    cases a <;> cases b <;>
      simp [star_eq_conjTranspose, Matrix.diagonal_conjTranspose]⟩

theorem phaseS_apply (a b : Bool) :
    phaseS.val a b = if a = b then (if a then Complex.I else 1) else 0 := by
  unfold phaseS
  simp only [Matrix.diagonal_apply]

theorem phaseS_mul_self : phaseS.val * phaseS.val = pauliZ := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, phaseS_apply, pauliZ_apply]

/-- Eq. `(\ref{B3})` (`main.tex:727`): every `2 × 2` matrix expands in `{I, X, Y, Z}` as
`M = (Tr[M] I + Tr[M X] X + Tr[M Y] Y + Tr[M Z] Z) / 2`. -/
theorem two_by_two_pauli_expansion (M : Matrix Bool Bool ℂ) :
    M = (2 : ℂ)⁻¹ •
      (M.trace • (1 : Matrix Bool Bool ℂ) +
        (M * pauliX).trace • pauliX +
        (M * pauliY).trace • pauliY +
        (M * pauliZ).trace • pauliZ) := by
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Fintype.sum_bool, smul_eq_mul, pauliX_apply, pauliY_apply, pauliZ_apply,
      Matrix.one_apply, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, Bool.not_false,
      Bool.not_true, mul_zero, mul_one, mul_neg, add_zero, zero_add] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The Clifford operation `C_l = S^{δ_{l_1,1} δ_{l_2,0}} H^{δ_{l_1+l_2,1}} X^{l_3}` for
`l = (l_1, l_2, l_3) ∈ {0,1}^3` (Eq. `(\ref{clifford})`, `main.tex:283`). -/
noncomputable def cliffordOp (l : Fin 3 → Bool) : unitaryGroup Bool ℂ :=
  (if l 0 && !l 1 then phaseS else 1) *
    (if xor (l 0) (l 1) then hadamardUnitary else 1) *
    (if l 2 then pauliXUnitary else 1)

/-- Whether `l_1 = 0 ∧ l_2 = 0` (i.e. `l ∈ {000, 001}`), in which case `β` ignores the first
ancilla measurement outcome `o` (`main.tex:316, 746`). -/
def ignoreAncilla1 (l : Fin 3 → Bool) : Bool :=
  !(l 0) && !(l 1)

/-- Observable `O_l` on ancilla 1: `I` if `l ∈ {000, 001}`, and `C_l Z C_l†` otherwise
(`main.tex:741-742`). -/
noncomputable def ancilla1Obs (l : Fin 3 → Bool) : Matrix Bool Bool ℂ :=
  if ignoreAncilla1 l then 1 else (cliffordOp l).val * pauliZ * (cliffordOp l).valᴴ

/-- Prepared state `ρ_l = C_l |0⟩⟨0| C_l†` on ancilla 2 (`main.tex:741-742`). -/
noncomputable def ancilla2Prep (l : Fin 3 → Bool) : Matrix Bool Bool ℂ :=
  (cliffordOp l).val * ketZeroProj * (cliffordOp l).valᴴ

/-- Pack three bits into `Fin 3 → Bool`. -/
@[expose] def bits3 (b₀ b₁ b₂ : Bool) : Fin 3 → Bool :=
  ![b₀, b₁, b₂]

private theorem sum_fin3_bool {M : Type*} [AddCommMonoid M] (f : (Fin 3 → Bool) → M) :
    ∑ l : Fin 3 → Bool, f l =
      f (bits3 false false false) + f (bits3 false false true) +
      f (bits3 false true false) + f (bits3 false true true) +
      f (bits3 true false false) + f (bits3 true false true) +
      f (bits3 true true false) + f (bits3 true true true) := by
  let e : (Fin 3 → Bool) ≃ Bool × (Bool × Bool) :=
    { toFun := fun l ↦ (l 0, (l 1, l 2))
      invFun := fun p ↦ bits3 p.1 p.2.1 p.2.2
      left_inv := fun l ↦ by
        funext i
        fin_cases i <;> rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
  change (f (bits3 true true true) + f (bits3 true true false) +
      (f (bits3 true false true) + f (bits3 true false false))) +
    (f (bits3 false true true) + f (bits3 false true false) +
      (f (bits3 false false true) + f (bits3 false false false))) = _
  ac_rfl

private theorem hadamard_pauliZ_hadamard_eq_pauliX :
    Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrixᴴ = pauliX := by
  have h2 : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [sq, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  ext a b
  cases a <;> cases b <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_bool,
      Gate.hadamardMatrix, pauliZ_apply, pauliX_apply, Complex.star_def, map_neg,
      Complex.conj_ofReal, Bool.false_eq_true, Bool.true_eq_false, Bool.and_false, Bool.and_true,
      Bool.not_false, Bool.not_true, ↓reduceIte, mul_zero, add_zero, zero_add, mul_one, one_mul,
      neg_mul, mul_neg]
  · ring
  · linear_combination 2 * h2
  · linear_combination 2 * h2
  · ring

private theorem phaseS_pauliX_phaseS_eq_pauliY :
    phaseS.val * pauliX * phaseS.valᴴ = pauliY := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply,
      phaseS_apply, pauliX_apply, pauliY_apply]

private theorem pauliX_pauliZ_pauliX_eq_neg_pauliZ :
    pauliX * pauliZ * pauliXᴴ = -pauliZ := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, pauliX_apply, pauliZ_apply]

private theorem ketZeroProj_add_pauliX_conj :
    ketZeroProj + pauliX * ketZeroProj * pauliXᴴ = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ketZeroProj_apply, pauliX_apply]

private theorem ketZeroProj_sub_pauliX_conj :
    ketZeroProj - pauliX * ketZeroProj * pauliXᴴ = pauliZ := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, ketZeroProj_apply, pauliX_apply,
      pauliZ_apply]

/-- Peng–Harrow–Ozols–Wu wire-cutting identity for `{C_l}_{l ∈ {0,1}^3}` (`main.tex:730-746`):
`(1/2) ∑_{l ∈ {0,1}^3} O_l(a₁', a₁) ρ_l(a₂, a₂') = δ_{a₁, a₂} δ_{a₁', a₂'}`. -/
theorem measure_prepare_tensor_identity (a₁ a₁' a₂ a₂' : Bool) :
    (2 : ℂ)⁻¹ * ∑ l : Fin 3 → Bool, ancilla1Obs l a₁' a₁ * ancilla2Prep l a₂ a₂' =
      if a₁ = a₂ ∧ a₁' = a₂' then 1 else 0 := by
  have h000 : ancilla1Obs (bits3 false false false) = 1 ∧
      ancilla2Prep (bits3 false false false) = ketZeroProj := by
    simp [ancilla1Obs, ancilla2Prep, ignoreAncilla1, cliffordOp, bits3]
  have h001 : ancilla1Obs (bits3 false false true) = 1 ∧
      ancilla2Prep (bits3 false false true) = pauliX * ketZeroProj * pauliXᴴ := by
    simp [ancilla1Obs, ancilla2Prep, ignoreAncilla1, cliffordOp, bits3]
  have h010 : ancilla1Obs (bits3 false true false) = pauliX ∧
      ancilla2Prep (bits3 false true false) =
        Gate.hadamardMatrix * ketZeroProj * Gate.hadamardMatrixᴴ := by
    simp [ancilla1Obs, ancilla2Prep, ignoreAncilla1, cliffordOp, bits3,
      hadamard_pauliZ_hadamard_eq_pauliX]
  have h011 : ancilla1Obs (bits3 false true true) = -pauliX ∧
      ancilla2Prep (bits3 false true true) =
        Gate.hadamardMatrix * (pauliX * ketZeroProj * pauliXᴴ) * Gate.hadamardMatrixᴴ := by
    constructor
    · have h1 : ancilla1Obs (bits3 false true true) =
          Gate.hadamardMatrix * pauliX * pauliZ * (Gate.hadamardMatrix * pauliX)ᴴ := by
        simp [ancilla1Obs, ignoreAncilla1, cliffordOp, bits3]
      rw [h1, Matrix.conjTranspose_mul]
      calc Gate.hadamardMatrix * pauliX * pauliZ * (pauliXᴴ * Gate.hadamardMatrixᴴ)
          = Gate.hadamardMatrix * ((pauliX * pauliZ * pauliXᴴ) * Gate.hadamardMatrixᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = -(Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrixᴴ) := by
              rw [pauliX_pauliZ_pauliX_eq_neg_pauliZ]
              simp [Matrix.mul_assoc]
        _ = -pauliX := by rw [hadamard_pauliZ_hadamard_eq_pauliX]
    · simp [ancilla2Prep, cliffordOp, bits3, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h100 : ancilla1Obs (bits3 true false false) = pauliY ∧
      ancilla2Prep (bits3 true false false) =
        phaseS.val * (Gate.hadamardMatrix * ketZeroProj * Gate.hadamardMatrixᴴ) * phaseS.valᴴ := by
    constructor
    · have h1 : ancilla1Obs (bits3 true false false) =
          phaseS.val * Gate.hadamardMatrix * pauliZ * (phaseS.val * Gate.hadamardMatrix)ᴴ := by
        simp [ancilla1Obs, ignoreAncilla1, cliffordOp, bits3]
      rw [h1, Matrix.conjTranspose_mul]
      calc phaseS.val * Gate.hadamardMatrix * pauliZ * (Gate.hadamardMatrixᴴ * phaseS.valᴴ)
          = phaseS.val * ((Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrixᴴ) * phaseS.valᴴ) := by
              simp only [Matrix.mul_assoc]
        _ = phaseS.val * pauliX * phaseS.valᴴ := by
              rw [hadamard_pauliZ_hadamard_eq_pauliX, Matrix.mul_assoc]
        _ = pauliY := phaseS_pauliX_phaseS_eq_pauliY
    · simp [ancilla2Prep, cliffordOp, bits3, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h101 : ancilla1Obs (bits3 true false true) = -pauliY ∧
      ancilla2Prep (bits3 true false true) =
        phaseS.val *
          (Gate.hadamardMatrix * (pauliX * ketZeroProj * pauliXᴴ) * Gate.hadamardMatrixᴴ) *
          phaseS.valᴴ := by
    constructor
    · have h1 : ancilla1Obs (bits3 true false true) =
          phaseS.val * Gate.hadamardMatrix * pauliX * pauliZ *
            (phaseS.val * Gate.hadamardMatrix * pauliX)ᴴ := by
        simp [ancilla1Obs, ignoreAncilla1, cliffordOp, bits3]
      rw [h1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      calc phaseS.val * Gate.hadamardMatrix * pauliX * pauliZ *
              (pauliXᴴ * (Gate.hadamardMatrixᴴ * phaseS.valᴴ))
          = phaseS.val * (Gate.hadamardMatrix *
              ((pauliX * pauliZ * pauliXᴴ) * (Gate.hadamardMatrixᴴ * phaseS.valᴴ))) := by
              simp only [Matrix.mul_assoc]
        _ = -(phaseS.val * ((Gate.hadamardMatrix * pauliZ * Gate.hadamardMatrixᴴ) *
              phaseS.valᴴ)) := by
              rw [pauliX_pauliZ_pauliX_eq_neg_pauliZ]
              simp [Matrix.mul_assoc]
        _ = -(phaseS.val * pauliX * phaseS.valᴴ) := by
              rw [hadamard_pauliZ_hadamard_eq_pauliX, Matrix.mul_assoc]
        _ = -pauliY := by rw [phaseS_pauliX_phaseS_eq_pauliY]
    · simp [ancilla2Prep, cliffordOp, bits3, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have h110 : ancilla1Obs (bits3 true true false) = pauliZ ∧
      ancilla2Prep (bits3 true true false) = ketZeroProj := by
    simp [ancilla1Obs, ancilla2Prep, ignoreAncilla1, cliffordOp, bits3]
  have h111 : ancilla1Obs (bits3 true true true) = -pauliZ ∧
      ancilla2Prep (bits3 true true true) = pauliX * ketZeroProj * pauliXᴴ := by
    simp [ancilla1Obs, ancilla2Prep, ignoreAncilla1, cliffordOp, bits3,
      pauliX_pauliZ_pauliX_eq_neg_pauliZ]
  have hpairI :
      ancilla1Obs (bits3 false false false) a₁' a₁ * ancilla2Prep (bits3 false false false) a₂ a₂' +
      ancilla1Obs (bits3 false false true) a₁' a₁ * ancilla2Prep (bits3 false false true) a₂ a₂' =
      (1 : Matrix Bool Bool ℂ) a₁' a₁ * (1 : Matrix Bool Bool ℂ) a₂ a₂' := by
    rw [h000.1, h000.2, h001.1, h001.2, ← mul_add, ← Matrix.add_apply,
      ketZeroProj_add_pauliX_conj]
  have hpairX :
      ancilla1Obs (bits3 false true false) a₁' a₁ * ancilla2Prep (bits3 false true false) a₂ a₂' +
      ancilla1Obs (bits3 false true true) a₁' a₁ * ancilla2Prep (bits3 false true true) a₂ a₂' =
      pauliX a₁' a₁ * pauliX a₂ a₂' := by
    rw [h010.1, h010.2, h011.1, h011.2]
    have hdiff : Gate.hadamardMatrix * ketZeroProj * Gate.hadamardMatrixᴴ -
        Gate.hadamardMatrix * (pauliX * ketZeroProj * pauliXᴴ) * Gate.hadamardMatrixᴴ = pauliX := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ketZeroProj_sub_pauliX_conj,
        hadamard_pauliZ_hadamard_eq_pauliX]
    rw [Matrix.neg_apply, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Matrix.sub_apply, hdiff]
  have hpairY :
      ancilla1Obs (bits3 true false false) a₁' a₁ * ancilla2Prep (bits3 true false false) a₂ a₂' +
      ancilla1Obs (bits3 true false true) a₁' a₁ * ancilla2Prep (bits3 true false true) a₂ a₂' =
      pauliY a₁' a₁ * pauliY a₂ a₂' := by
    rw [h100.1, h100.2, h101.1, h101.2]
    have hdiff :
        phaseS.val * (Gate.hadamardMatrix * ketZeroProj * Gate.hadamardMatrixᴴ) * phaseS.valᴴ -
        phaseS.val *
          (Gate.hadamardMatrix * (pauliX * ketZeroProj * pauliXᴴ) * Gate.hadamardMatrixᴴ) *
          phaseS.valᴴ = pauliY := by
      rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_sub,
        ketZeroProj_sub_pauliX_conj, hadamard_pauliZ_hadamard_eq_pauliX,
        phaseS_pauliX_phaseS_eq_pauliY]
    rw [Matrix.neg_apply, neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Matrix.sub_apply, hdiff]
  have hpairZ :
      ancilla1Obs (bits3 true true false) a₁' a₁ * ancilla2Prep (bits3 true true false) a₂ a₂' +
      ancilla1Obs (bits3 true true true) a₁' a₁ * ancilla2Prep (bits3 true true true) a₂ a₂' =
      pauliZ a₁' a₁ * pauliZ a₂ a₂' := by
    rw [h110.1, h110.2, h111.1, h111.2, Matrix.neg_apply, neg_mul, ← sub_eq_add_neg, ← mul_sub,
      ← Matrix.sub_apply, ketZeroProj_sub_pauliX_conj]
  rw [sum_fin3_bool]
  have hgroup :
      (ancilla1Obs (bits3 false false false) a₁' a₁ *
          ancilla2Prep (bits3 false false false) a₂ a₂' +
        ancilla1Obs (bits3 false false true) a₁' a₁ *
          ancilla2Prep (bits3 false false true) a₂ a₂' +
        ancilla1Obs (bits3 false true false) a₁' a₁ *
          ancilla2Prep (bits3 false true false) a₂ a₂' +
        ancilla1Obs (bits3 false true true) a₁' a₁ *
          ancilla2Prep (bits3 false true true) a₂ a₂' +
        ancilla1Obs (bits3 true false false) a₁' a₁ *
          ancilla2Prep (bits3 true false false) a₂ a₂' +
        ancilla1Obs (bits3 true false true) a₁' a₁ *
          ancilla2Prep (bits3 true false true) a₂ a₂' +
        ancilla1Obs (bits3 true true false) a₁' a₁ *
          ancilla2Prep (bits3 true true false) a₂ a₂' +
        ancilla1Obs (bits3 true true true) a₁' a₁ *
          ancilla2Prep (bits3 true true true) a₂ a₂') =
      (1 : Matrix Bool Bool ℂ) a₁' a₁ * (1 : Matrix Bool Bool ℂ) a₂ a₂' +
        pauliX a₁' a₁ * pauliX a₂ a₂' +
        pauliY a₁' a₁ * pauliY a₂ a₂' +
        pauliZ a₁' a₁ * pauliZ a₂ a₂' := by
    linear_combination hpairI + hpairX + hpairY + hpairZ
  rw [hgroup]
  cases a₁ <;> cases a₁' <;> cases a₂ <;> cases a₂' <;>
    simp [pauliX_apply, pauliY_apply, pauliZ_apply] <;> norm_num

/-! ### Divided `(m+1)`- and `(r+1)`-qubit circuits of Fig. 4(c) -/

/-- Basis of the `(m+1)`-qubit left subcircuit: ancilla 1 (`o`) and the first `m` qubits (`z₁`). -/
abbrev LeftReg (m : ℕ) := Bool × (Fin m → Bool)

/-- Basis of the `(r+1)`-qubit right subcircuit: the last `r` qubits (`z₂`) and ancilla 2 (`b`). -/
abbrev RightReg (r : ℕ) := (Fin r → Bool) × Bool

/-- Basis of the divided `(n+2)`-qubit circuit of Fig. 4(c): `LeftReg m × RightReg r`. -/
abbrev DividedReg (m r : ℕ) := LeftReg m × RightReg r

/-- Reindexing `((o, (z₁, z₂)), b) ↦ ((o, z₁), (z₂, b))` aligning `|0⟩⟨0| ⊗ ρ ⊗ |0⟩⟨0|` with
`DividedReg m r`. -/
@[expose] def augmentedInputEquiv (m r : ℕ) :
    (Bool × ((Fin m → Bool) × (Fin r → Bool))) × Bool ≃ DividedReg m r where
  toFun p := ((p.1.1, p.1.2.1), (p.1.2.2, p.2))
  invFun q := ((q.1.1, (q.1.2, q.2.1)), q.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The augmented input state `ρ'_out = |0⟩⟨0| ⊗ ρ_out ⊗ |0⟩⟨0|` on `DividedReg m r`
(`main.tex:357`). -/
noncomputable def augmentedInput {m r : ℕ}
    (ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ) :
    Matrix (DividedReg m r) (DividedReg m r) ℂ :=
  reindexedMatrix (augmentedInputEquiv m r) ((ketZeroProj ⊗ₖ ρ) ⊗ₖ ketZeroProj)

theorem augmentedInput_apply {m r : ℕ}
    (ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ)
    (a b : DividedReg m r) :
    augmentedInput ρ a b =
      ketZeroProj a.1.1 b.1.1 * ρ (a.1.2, a.2.1) (b.1.2, b.2.1) * ketZeroProj a.2.2 b.2.2 := by
  simp [augmentedInput, reindexedMatrix_apply, augmentedInputEquiv, kroneckerMap_apply]

/-- `IsDensityMatrix` is closed under Kronecker products. -/
theorem isDensityMatrix_kronecker {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    {ρ₁ : Matrix ι₁ ι₁ ℂ} {ρ₂ : Matrix ι₂ ι₂ ℂ}
    (h₁ : IsDensityMatrix ρ₁) (h₂ : IsDensityMatrix ρ₂) :
    IsDensityMatrix (ρ₁ ⊗ₖ ρ₂) := by
  refine ⟨h₁.posSemidef.kronecker h₂.posSemidef, ?_⟩
  rw [Matrix.trace_kronecker, h₁.trace_eq_one, h₂.trace_eq_one, mul_one]

theorem isDensityMatrix_augmentedInput {m r : ℕ}
    {ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ}
    (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (augmentedInput ρ) :=
  isDensityMatrix_reindexedMatrix (augmentedInputEquiv m r)
    (isDensityMatrix_kronecker (isDensityMatrix_kronecker isDensityMatrix_ketZeroProj hρ)
      isDensityMatrix_ketZeroProj)

/-- The ideal `(m+1)`-qubit left subcircuit `D^{(1)}_{i, i', l} = (C_l† ⊗ I) U_{i, i'}`
(green box in Fig. 4(c), `main.tex:270, 343`). -/
noncomputable def dividedGate1 {m : ℕ}
    (V_i V_i' : unitaryGroup (Fin m → Bool) ℂ) (l : Fin 3 → Bool) :
    unitaryGroup (LeftReg m) ℂ :=
  kronUnitary (star (cliffordOp l)) 1 * circuitLeftU V_i V_i'

/-- The permuted `(r+1)`-qubit unitary `V' = U_perm† V U_perm` placing the ancilla on the right
(`main.tex:745`). -/
noncomputable def circuitRightVPerm {r : ℕ}
    (W_j W_j' : unitaryGroup (Fin r → Bool) ℂ) : unitaryGroup (RightReg r) ℂ :=
  reindexedUnitary (Equiv.prodComm Bool (Fin r → Bool)) (circuitRightV W_j W_j')

/-- The ideal `(r+1)`-qubit right subcircuit `D^{(2)}_{j, j', l} = V'_{j, j'} (I ⊗ C_l)`
(purple box in Fig. 4(c), `main.tex:270, 343`). -/
noncomputable def dividedGate2 {r : ℕ}
    (W_j W_j' : unitaryGroup (Fin r → Bool) ℂ) (l : Fin 3 → Bool) :
    unitaryGroup (RightReg r) ℂ :=
  circuitRightVPerm W_j W_j' * kronUnitary 1 (cliffordOp l)

/-- The `±1` random variable `β(i, j, i', j', l) = (-1)^{(1 + δ_{l_1,0} δ_{l_2,0}) o} α`
(`main.tex:316`). -/
def betaSign {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool)
    (x : DividedReg m r) : ℝ :=
  (if ignoreAncilla1 l then 1 else if x.1.1 then -1 else 1) *
    alphaSign i j i' j' k₁ k₂ x.2.2 x.1.2 x.2.1

theorem abs_betaSign {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool)
    (x : DividedReg m r) :
    |betaSign i j i' j' k₁ k₂ l x| = 1 := by
  rw [betaSign, abs_mul, abs_alphaSign, mul_one]
  cases ignoreAncilla1 l <;> cases x.1.1 <;> norm_num

theorem betaSign_sq {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool)
    (x : DividedReg m r) :
    betaSign i j i' j' k₁ k₂ l x ^ 2 = 1 := by
  rw [← sq_abs, abs_betaSign, one_pow]

/-- The diagonal observable `B = Π_{β=1} - Π_{β=-1}` (`main.tex:355-356`). -/
def betaObservable {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool) :
    Matrix (DividedReg m r) (DividedReg m r) ℂ :=
  Matrix.diagonal fun x ↦ (betaSign i j i' j' k₁ k₂ l x : ℂ)

theorem betaObservable_isHermitian {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool) :
    (betaObservable i j i' j' k₁ k₂ l).IsHermitian := by
  rw [betaObservable, Matrix.isHermitian_diagonal_iff]
  intro x
  simp [IsSelfAdjoint]

theorem betaObservable_mul_self {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool) :
    betaObservable i j i' j' k₁ k₂ l * betaObservable i j i' j' k₁ k₂ l = 1 := by
  rw [betaObservable, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  have hsq := betaSign_sq i j i' j' k₁ k₂ l x
  rw [sq] at hsq
  exact_mod_cast hsq

/-- Projective two-outcome POVM `{Π_{β=1}, Π_{β=-1}}` associated to `B` (`main.tex:355-356`). -/
noncomputable def betaPOVM {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool) :
    POVM Bool (DividedReg m r) :=
  POVM.ofObservable (betaObservable i j i' j' k₁ k₂ l)
    (betaObservable_isHermitian i j i' j' k₁ k₂ l)
    (betaObservable_mul_self i j i' j' k₁ k₂ l)

/-- Computational-basis measurement expectation of `β` on any density matrix `σ` equals
`Re[Tr(σ B)]` (`main.tex:392`). -/
theorem expect_betaSign_basis_measureDensity {m r D : ℕ} (i j i' j' : Fin D → Bool)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (l : Fin 3 → Bool)
    {σ : Matrix (DividedReg m r) (DividedReg m r) ℂ} (hσ : IsDensityMatrix σ) :
    ∑ x : DividedReg m r,
        (POVM.basis.measureDensity σ hσ x).toReal * betaSign i j i' j' k₁ k₂ l x =
      (σ * betaObservable i j i' j' k₁ k₂ l).trace.re := by
  have hdiag : (σ * betaObservable i j i' j' k₁ k₂ l).trace.re =
      ∑ x : DividedReg m r, (σ x x).re * betaSign i j i' j' k₁ k₂ l x := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Matrix.diag_apply, betaObservable, Matrix.mul_diagonal]
    simp
  rw [hdiag]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [POVM.measureDensity_apply, ENNReal.toReal_ofReal (POVM.densityProb_nonneg _ hσ.posSemidef x),
    POVM.densityProb_basis]

/-! ### Appendix B: Equivalence of Fig. 4(b) and Fig. 4(c) -/

/-- Exact complex-trace form of Appendix B (`main.tex:730-747`):
for any `(m+1)`-qubit unitary `U`, `(r+1)`-qubit unitary `V`, and `(m+r)`-qubit matrix `ρ`,
averaging the divided circuit over `l ∈ {0,1}^3` (weighted by `1/2`) recovers the undivided
`(n+1)`-qubit circuit trace `Tr[A V U (|0⟩⟨0| ⊗ ρ) U† V†]`. -/
private theorem time_division_trace_eq_undivided {m r D : ℕ}
    (U : unitaryGroup (LeftReg m) ℂ) (V : unitaryGroup (Bool × (Fin r → Bool)) ℂ)
    (ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (i j i' j' : Fin D → Bool) :
    let V' : unitaryGroup (RightReg r) ℂ :=
      reindexedUnitary (Equiv.prodComm Bool (Fin r → Bool)) V
    let G : unitaryGroup (Bool × ((Fin m → Bool) × (Fin r → Bool))) ℂ :=
      reindexedUnitary (swapMiddleEquiv (Fin m → Bool) (Fin r → Bool))
          (kronUnitary (1 : unitaryGroup (Fin m → Bool) ℂ) V) *
        reindexedUnitary (assocLeftEquiv (Fin m → Bool) (Fin r → Bool))
          (kronUnitary U (1 : unitaryGroup (Fin r → Bool) ℂ))
    (2 : ℂ)⁻¹ * (∑ l : Fin 3 → Bool,
      let D1 := kronUnitary (star (cliffordOp l)) 1 * U
      let D2 := V' * kronUnitary 1 (cliffordOp l)
      ((kronUnitary D1 D2).val * augmentedInput ρ * (kronUnitary D1 D2).valᴴ *
        betaObservable i j i' j' k₁ k₂ l).trace) =
      (alphaObservable i j i' j' k₁ k₂ * (G.val * (ketZeroProj ⊗ₖ ρ) * G.valᴴ)).trace := by
  intro V' G
  -- `R` on `(LeftReg m) × (Fin r → Bool)`: state after applying `U ⊗ I`
  let R : Matrix (LeftReg m × (Fin r → Bool)) (LeftReg m × (Fin r → Bool)) ℂ :=
    (U.val ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ)) *
      reindexedMatrix (assocLeftEquiv (Fin m → Bool) (Fin r → Bool)).symm (ketZeroProj ⊗ₖ ρ) *
      (U.val ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ))ᴴ
  -- `M` on `(Fin m → Bool) × RightReg r`: Heisenberg-evolved `A` under `I ⊗ V'`
  let A' : Matrix ((Fin m → Bool) × RightReg r) ((Fin m → Bool) × RightReg r) ℂ :=
    Matrix.diagonal fun p ↦ (alphaSign i j i' j' k₁ k₂ p.2.2 p.1 p.2.1 : ℂ)
  let M : Matrix ((Fin m → Bool) × RightReg r) ((Fin m → Bool) × RightReg r) ℂ :=
    ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ V'.val)ᴴ * A' *
      ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ V'.val)
  -- Reassociators for `DividedReg m r`
  let eLeft : (LeftReg m × (Fin r → Bool)) × Bool ≃ DividedReg m r :=
    { toFun := fun p ↦ (p.1.1, (p.1.2, p.2))
      invFun := fun q ↦ ((q.1, q.2.1), q.2.2)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  let eRight : Bool × ((Fin m → Bool) × RightReg r) ≃ DividedReg m r :=
    { toFun := fun p ↦ ((p.1, p.2.1), p.2.2)
      invFun := fun q ↦ (q.1.1, (q.1.2, q.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  -- Step 1: Simplify each `l`-term via `eLeft` and `eRight` Kronecker factorizations
  have hterm : ∀ l : Fin 3 → Bool,
      let D1 := kronUnitary (star (cliffordOp l)) 1 * U
      let D2 := V' * kronUnitary 1 (cliffordOp l)
      ((kronUnitary D1 D2).val * augmentedInput ρ * (kronUnitary D1 D2).valᴴ *
        betaObservable i j i' j' k₁ k₂ l).trace =
      ∑ a₁ : Bool, ∑ a₁' : Bool, ∑ a₂ : Bool, ∑ a₂' : Bool,
        ∑ x₁ : Fin m → Bool, ∑ x₁' : Fin m → Bool,
          ∑ x₂ : Fin r → Bool, ∑ x₂' : Fin r → Bool,
            ancilla1Obs l a₁' a₁ * ancilla2Prep l a₂ a₂' *
              R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') *
              M (x₁', (x₂', a₂')) (x₁, (x₂, a₂)) := by
    intro l D1 D2
    let obs1 : Matrix Bool Bool ℂ :=
      Matrix.diagonal fun o ↦ if ignoreAncilla1 l then (1 : ℂ) else if o then -1 else 1
    have hobs1_conj : (cliffordOp l).val * obs1 * (cliffordOp l).valᴴ = ancilla1Obs l := by
      unfold ancilla1Obs obs1
      cases ignoreAncilla1 l
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hZ : Matrix.diagonal (fun o : Bool ↦ if o then (-1 : ℂ) else 1) = pauliZ := by
          ext a b
          cases a <;> cases b <;> simp [pauliZ_apply]
        rw [hZ]
      · simp only [↓reduceIte, Matrix.diagonal_one, mul_one]
        simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (cliffordOp l).2
    -- Express `(U ⊗ (I ⊗ C_l)) * augmentedInput ρ * (U ⊗ (I ⊗ C_l))ᴴ` via `eLeft`.
    let Ustep : unitaryGroup (DividedReg m r) ℂ :=
      kronUnitary U (kronUnitary (1 : unitaryGroup (Fin r → Bool) ℂ) (cliffordOp l))
    let Vstep : unitaryGroup (DividedReg m r) ℂ :=
      kronUnitary (kronUnitary (star (cliffordOp l)) (1 : unitaryGroup (Fin m → Bool) ℂ)) V'
    have hUstep_eq : Ustep.val =
        reindexedMatrix eLeft
          ((U.val ⊗ₖ (1 : Matrix (Fin r → Bool) (Fin r → Bool) ℂ)) ⊗ₖ (cliffordOp l).val) := by
      ext ⟨⟨a₁, x₁⟩, ⟨x₂, a₂⟩⟩ ⟨⟨b₁, y₁⟩, ⟨y₂, b₂⟩⟩
      simp [Ustep, eLeft, reindexedMatrix_apply, kronUnitary_val, kroneckerMap_apply, mul_assoc]
    have hAug_eq : augmentedInput ρ =
        reindexedMatrix eLeft
          (reindexedMatrix (assocLeftEquiv (Fin m → Bool) (Fin r → Bool)).symm
              (ketZeroProj ⊗ₖ ρ) ⊗ₖ ketZeroProj) := by
      ext ⟨⟨a₁, x₁⟩, ⟨x₂, a₂⟩⟩ ⟨⟨b₁, y₁⟩, ⟨y₂, b₂⟩⟩
      rw [augmentedInput_apply, reindexedMatrix_apply, kroneckerMap_apply, reindexedMatrix_apply]
      change ketZeroProj a₁ b₁ * ρ (x₁, x₂) (y₁, y₂) * ketZeroProj a₂ b₂ =
        (ketZeroProj ⊗ₖ ρ) (a₁, (x₁, x₂)) (b₁, (y₁, y₂)) * ketZeroProj a₂ b₂
      rw [kroneckerMap_apply]
    have hstepU : Ustep.val * augmentedInput ρ * Ustep.valᴴ =
        reindexedMatrix eLeft (R ⊗ₖ ancilla2Prep l) := by
      rw [hUstep_eq, hAug_eq, ← reindexedMatrix_conjTranspose, ← reindexedMatrix_mul,
        ← reindexedMatrix_mul]
      congr 1
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      unfold ancilla2Prep
      rfl
    -- Express `Vstepᴴ * betaObservable * Vstep` as `reindexed eRight (ancilla1Obs l ⊗ M)`
    have hVstep_eq : Vstep.val =
        reindexedMatrix eRight
          ((cliffordOp l).valᴴ ⊗ₖ
            ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ V'.val)) := by
      ext ⟨⟨a₁, x₁⟩, ⟨x₂, a₂⟩⟩ ⟨⟨b₁, y₁⟩, ⟨y₂, b₂⟩⟩
      simp [Vstep, eRight, reindexedMatrix_apply, kronUnitary_val, kroneckerMap_apply,
        star_eq_conjTranspose, mul_assoc]
    have hBeta_eq : betaObservable i j i' j' k₁ k₂ l =
        reindexedMatrix eRight (obs1 ⊗ₖ A') := by
      ext ⟨⟨a₁, x₁⟩, ⟨x₂, a₂⟩⟩ ⟨⟨b₁, y₁⟩, ⟨y₂, b₂⟩⟩
      simp only [betaObservable, reindexedMatrix_apply, eRight, Equiv.coe_fn_symm_mk,
        kroneckerMap_apply, obs1, A', Matrix.diagonal_apply, Prod.mk.injEq]
      by_cases h : (a₁ = b₁ ∧ x₁ = y₁) ∧ (x₂ = y₂ ∧ a₂ = b₂)
      · rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        simp only [betaSign, ↓reduceIte]
        push_cast
        cases ignoreAncilla1 l <;> cases a₁ <;> simp
      · have h1 : ¬(a₁ = b₁ ∧ (x₁ = y₁ ∧ x₂ = y₂ ∧ a₂ = b₂)) :=
          fun ⟨ha, hx₁, hx₂, ha₂⟩ ↦ h ⟨⟨ha, hx₁⟩, ⟨hx₂, ha₂⟩⟩
        rw [ite_eq_right_iff.mpr (fun hh ↦ absurd hh h)]
        by_cases ha : a₁ = b₁
        · have hr : ¬(x₁ = y₁ ∧ x₂ = y₂ ∧ a₂ = b₂) := fun h2 ↦ h1 ⟨ha, h2⟩
          simp [ha, hr]
        · simp [ha]
    have hconjB : Vstep.valᴴ * betaObservable i j i' j' k₁ k₂ l * Vstep.val =
        reindexedMatrix eRight (ancilla1Obs l ⊗ₖ M) := by
      rw [hVstep_eq, hBeta_eq, ← reindexedMatrix_conjTranspose, ← reindexedMatrix_mul,
        ← reindexedMatrix_mul]
      congr 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_conjTranspose,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hobs1_conj]
    -- Cycle `Vstep` around the trace
    have hfac : kronUnitary D1 D2 = Vstep * Ustep := by
      simp [D1, D2, Vstep, Ustep, ← kronUnitary_mul]
    rw [hfac, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    have hcyc :
        (Vstep.val * Ustep.val * augmentedInput ρ * (Ustep.valᴴ * Vstep.valᴴ) *
          betaObservable i j i' j' k₁ k₂ l).trace =
        ((Ustep.val * augmentedInput ρ * Ustep.valᴴ) *
          (Vstep.valᴴ * betaObservable i j i' j' k₁ k₂ l * Vstep.val)).trace := by
      have h1 :
          Vstep.val * Ustep.val * augmentedInput ρ * (Ustep.valᴴ * Vstep.valᴴ) *
            betaObservable i j i' j' k₁ k₂ l =
          Vstep.val *
            ((Ustep.val * augmentedInput ρ * Ustep.valᴴ) *
              (Vstep.valᴴ * betaObservable i j i' j' k₁ k₂ l)) := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, hstepU, hconjB, Matrix.trace]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, reindexedMatrix_apply, kroneckerMap_apply]
    simp only [eLeft, eRight, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
    -- Reorder sums into `(a₁, a₁', a₂, a₂', x₁, x₁', x₂, x₂')`
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    calc ∑ x₁, ∑ x₂, ∑ a₂, ∑ a₁', ∑ x₁', ∑ x₂', ∑ a₂',
            R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') * ancilla2Prep l a₂ a₂' *
              (ancilla1Obs l a₁' a₁ * M (x₁', (x₂', a₂')) (x₁, (x₂, a₂)))
        = ∑ x₁, ∑ x₂, ∑ a₁', ∑ a₂, ∑ a₂', ∑ x₁', ∑ x₂',
            ancilla1Obs l a₁' a₁ * ancilla2Prep l a₂ a₂' *
              R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') * M (x₁', (x₂', a₂')) (x₁, (x₂, a₂)) := by
            refine Finset.sum_congr rfl fun x₁ _ ↦ Finset.sum_congr rfl fun x₂ _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁' _ ↦ Finset.sum_congr rfl fun a₂ _ ↦ ?_
            conv_lhs =>
              arg 2; ext x₁'
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂' _ ↦ Finset.sum_congr rfl fun x₁' _ ↦
              Finset.sum_congr rfl fun x₂' _ ↦ by ring
      _ = ∑ a₁', ∑ a₂, ∑ a₂', ∑ x₁, ∑ x₁', ∑ x₂, ∑ x₂',
            ancilla1Obs l a₁' a₁ * ancilla2Prep l a₂ a₂' *
              R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') * M (x₁', (x₂', a₂')) (x₁, (x₂, a₂)) := by
            conv_lhs =>
              arg 2; ext x₁
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₁' _ ↦ ?_
            conv_lhs =>
              arg 2; ext x₁
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
            conv_lhs =>
              arg 2; ext x₁
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a₂' _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
            rw [Finset.sum_comm]
  -- Step 2: Sum over `l` and collapse via `measure_prepare_tensor_identity`!
  simp_rw [hterm]
  have hcollapse :
      (2 : ℂ)⁻¹ *
        ∑ l : Fin 3 → Bool,
          ∑ a₁ : Bool, ∑ a₁' : Bool, ∑ a₂ : Bool, ∑ a₂' : Bool,
            ∑ x₁ : Fin m → Bool, ∑ x₁' : Fin m → Bool,
              ∑ x₂ : Fin r → Bool, ∑ x₂' : Fin r → Bool,
                ancilla1Obs l a₁' a₁ * ancilla2Prep l a₂ a₂' *
                  R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') *
                  M (x₁', (x₂', a₂')) (x₁, (x₂, a₂)) =
      ∑ a₁ : Bool, ∑ a₁' : Bool,
        ∑ x₁ : Fin m → Bool, ∑ x₁' : Fin m → Bool,
          ∑ x₂ : Fin r → Bool, ∑ x₂' : Fin r → Bool,
            R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') *
              M (x₁', (x₂', a₁')) (x₁, (x₂, a₁)) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₁' _ ↦ ?_
    have hinner_l :
        ∑ l : Fin 3 → Bool,
          ∑ a₂ : Bool, ∑ a₂' : Bool,
            ∑ x₁ : Fin m → Bool, ∑ x₁' : Fin m → Bool,
              ∑ x₂ : Fin r → Bool, ∑ x₂' : Fin r → Bool,
                (2 : ℂ)⁻¹ * (ancilla1Obs l a₁' a₁ * ancilla2Prep l a₂ a₂' *
                  R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') *
                  M (x₁', (x₂', a₂')) (x₁, (x₂, a₂))) =
        ∑ a₂ : Bool, ∑ a₂' : Bool,
          ((2 : ℂ)⁻¹ * ∑ l : Fin 3 → Bool, ancilla1Obs l a₁' a₁ * ancilla2Prep l a₂ a₂') *
            ∑ x₁ : Fin m → Bool, ∑ x₁' : Fin m → Bool,
              ∑ x₂ : Fin r → Bool, ∑ x₂' : Fin r → Bool,
                R ((a₁, x₁), x₂) ((a₁', x₁'), x₂') *
                  M (x₁', (x₂', a₂')) (x₁, (x₂, a₂)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂' _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₁' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x₂' _ ↦ ?_
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hinner_l]
    simp only [measure_prepare_tensor_identity, ite_and, ite_mul, one_mul, zero_mul,
      Fintype.sum_bool]
    cases a₁ <;> cases a₁' <;> simp
  rw [hcollapse]
  -- Step 3: Show RHS equals the same sum!
  let eMove : LeftReg m × (Fin r → Bool) ≃ (Fin m → Bool) × RightReg r :=
    { toFun := fun p ↦ (p.1.2, (p.2, p.1.1))
      invFun := fun q ↦ ((q.2.2, q.1), q.2.1)
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
  have hrhs_eq :
      (alphaObservable i j i' j' k₁ k₂ * (G.val * (ketZeroProj ⊗ₖ ρ) * G.valᴴ)).trace =
      (reindexedMatrix eMove R * M).trace := by
    let eV : (Fin m → Bool) × RightReg r ≃ Bool × ((Fin m → Bool) × (Fin r → Bool)) :=
      { toFun := fun q ↦ (q.2.2, (q.1, q.2.1))
        invFun := fun p ↦ (p.2.1, (p.2.2, p.1))
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
    have hG_v :
        reindexedMatrix eV ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ V'.val) =
        (reindexedUnitary (swapMiddleEquiv (Fin m → Bool) (Fin r → Bool))
          (kronUnitary (1 : unitaryGroup (Fin m → Bool) ℂ) V)).val := by
      ext ⟨b₁, ⟨x₁, x₂⟩⟩ ⟨b₂, ⟨y₁, y₂⟩⟩
      rw [reindexedMatrix_apply]
      conv_rhs => rw [reindexedUnitary_val, reindexedMatrix_apply, kronUnitary_val,
        kroneckerMap_apply]
      change ((1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ⊗ₖ V'.val)
          (x₁, (x₂, b₁)) (y₁, (y₂, b₂)) =
        (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) x₁ y₁ * V.val (b₁, x₂) (b₂, y₂)
      rw [kroneckerMap_apply]
      change (1 : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) x₁ y₁ *
          (reindexedUnitary (Equiv.prodComm Bool (Fin r → Bool)) V).val (x₂, b₁) (y₂, b₂) = _
      rw [reindexedUnitary_val, reindexedMatrix_apply]
      rfl
    have hA_eq : reindexedMatrix eV A' = alphaObservable i j i' j' k₁ k₂ := by
      ext ⟨b₁, ⟨x₁, x₂⟩⟩ ⟨b₂, ⟨y₁, y₂⟩⟩
      simp only [reindexedMatrix_apply, eV, Equiv.coe_fn_symm_mk, A', alphaObservable_apply,
        Matrix.diagonal_apply, Prod.mk.injEq]
      by_cases h : b₁ = b₂ ∧ x₁ = y₁ ∧ x₂ = y₂
      · rcases h with ⟨rfl, rfl, rfl⟩
        simp
      · have h1 : ¬(x₁ = y₁ ∧ x₂ = y₂ ∧ b₁ = b₂) := fun ⟨hx₁, hx₂, hb⟩ ↦ h ⟨hb, hx₁, hx₂⟩
        simp [h, h1]
    have hR_eq :
        reindexedMatrix eV (reindexedMatrix eMove R) =
        (reindexedUnitary (assocLeftEquiv (Fin m → Bool) (Fin r → Bool))
          (kronUnitary U (1 : unitaryGroup (Fin r → Bool) ℂ))).val *
          (ketZeroProj ⊗ₖ ρ) *
          (reindexedUnitary (assocLeftEquiv (Fin m → Bool) (Fin r → Bool))
            (kronUnitary U (1 : unitaryGroup (Fin r → Bool) ℂ))).valᴴ := by
      have hcomp : eMove.trans eV = assocLeftEquiv (Fin m → Bool) (Fin r → Bool) := by
        ext ⟨⟨_, _⟩, _⟩ <;> rfl
      have hre : reindexedMatrix eV (reindexedMatrix eMove R) =
          reindexedMatrix (assocLeftEquiv (Fin m → Bool) (Fin r → Bool)) R := by
        ext p q
        simp [reindexedMatrix_apply, ← hcomp]
      rw [hre]
      simp only [R, reindexedMatrix_mul, reindexedMatrix_conjTranspose, reindexedUnitary_val,
        kronUnitary_val, OneMemClass.coe_one]
      congr 2
      ext p q
      simp [reindexedMatrix_apply]
    rw [← trace_reindexedMatrix eV, reindexedMatrix_mul, hR_eq]
    have hM_re : reindexedMatrix eV M =
        (reindexedUnitary (swapMiddleEquiv (Fin m → Bool) (Fin r → Bool))
            (kronUnitary (1 : unitaryGroup (Fin m → Bool) ℂ) V)).valᴴ *
          alphaObservable i j i' j' k₁ k₂ *
          (reindexedUnitary (swapMiddleEquiv (Fin m → Bool) (Fin r → Bool))
            (kronUnitary (1 : unitaryGroup (Fin m → Bool) ℂ) V)).val := by
      simp only [M, reindexedMatrix_mul, reindexedMatrix_conjTranspose, hG_v, hA_eq]
    rw [hM_re]
    simp only [G, Submonoid.coe_mul, Matrix.conjTranspose_mul]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hrhs_eq, Matrix.trace]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, reindexedMatrix_apply]
  simp only [eMove, Equiv.coe_fn_symm_mk, Fintype.sum_prod_type]
  symm
  conv_lhs =>
    arg 2; ext x₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
  conv_lhs =>
    arg 2; ext x₁
    arg 2; ext x₂
    arg 2; ext x₁'
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x₁
    arg 2; ext x₂
    rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext x₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁' _ ↦ Finset.sum_congr rfl fun x₁ _ ↦ ?_
  rw [Finset.sum_comm]

/-- Appendix B main theorem (`main.tex:739-747`):
for any Hermitian `(m+r)`-qubit state `ρ` (in particular any density matrix `ρ_out`),
the weighted sum of the ideal divided `(m+1)`- and `(r+1)`-qubit subcircuit expectations equals
the real cross term `q(i, j, i', j', k)` of Eq. `(\ref{cross})`. -/
theorem time_division_expectation_eq_crossTerm {m r D : ℕ} (d : BipartiteCZDecomp m r D)
    {ρ : Matrix ((Fin m → Bool) × (Fin r → Bool)) ((Fin m → Bool) × (Fin r → Bool)) ℂ}
    (hρ : ρ.IsHermitian)
    (k₁ : Fin m → Bool) (k₂ : Fin r → Bool) (i j i' j' : Fin D → Bool) :
    (2 : ℝ)⁻¹ * (∑ l : Fin 3 → Bool,
      let D1 := dividedGate1 (d.decompV i) (d.decompV i') l
      let D2 := dividedGate2 (d.decompW j) (d.decompW j') l
      ((kronUnitary D1 D2).val * augmentedInput ρ * (kronUnitary D1 D2).valᴴ *
        betaObservable i j i' j' k₁ k₂ l).trace.re) =
      d.crossTerm ρ k₁ k₂ i j i' j' := by
  have hc := time_division_trace_eq_undivided
    (circuitLeftU (d.decompV i) (d.decompV i'))
    (circuitRightV (d.decompW j) (d.decompW j')) ρ k₁ k₂ i j i' j'
  have hre := congrArg Complex.re hc
  have hcast : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum] at hre
  rw [← trace_alphaObservable_circuitAB d hρ k₁ k₂ i j i' j', circuitAB_eq_mul]
  simpa only [dividedGate1, dividedGate2, circuitRightVPerm] using hre

end Papers.arxiv_2109_14928
