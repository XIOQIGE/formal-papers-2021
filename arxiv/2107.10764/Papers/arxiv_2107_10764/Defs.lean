module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naixu Guo, Kosuke Mitarai, Keisuke Fujii,
   "Nonlinear transformation of complex amplitudes via quantum singular value transformation",
   arXiv:2107.10764, https://arxiv.org/abs/2107.10764. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Nonlinear Transformation of Complex Amplitudes (arXiv:2107.10764)

This module defines the standing notation, bitstring register encodings, block-encoding predicate
(Definition 2, `\label{blkencod}`), nonlinear transformation of complex amplitudes task
(Definition 1, `\label{NTCA}`), controlled unitaries, and oracle-assisted elementary quantum
circuits on top of `Cslib.Quantum` and `Mathlib.Analysis.CStarAlgebra.Matrix`.

## Main definitions

* `Papers.«arxiv-2107.10764».zeroBits`, `natToBits`, `bitsToNat`: binary encodings between
  `ℕ` and `n`-qubit computational basis bitstrings `Fin n → Bool`.
* `Papers.«arxiv-2107.10764».blockExtract`, `IsBlockEncoding`: top-left block extraction
  `(⟨0|^⊗a ⊗ I_n) U (|0⟩^⊗a ⊗ I_n)` and `(α, a, ε)`-block-encoding under the Euclidean `L²`
  operator norm (Definition 2, `main.tex:131-136`).
* `Papers.«arxiv-2107.10764».preparedState`, `amp`, `IsNTCAApprox`, `IsNTCAOutputState`:
  state-preparation oracle amplitudes and the NTCA `ε`-approximation specification
  (Definition 1, `main.tex:116-126`).
* `Papers.«arxiv-2107.10764».controlledGate`, `ctrl1Gate`, `ctrl0Gate`: controlled `k`-qubit
  unitaries on `k + 1` qubits.
* `Papers.«arxiv-2107.10764».OracleOp`, `OracleCircuit`, `ImplementsWithAncillas`: black-box
  oracle-assisted quantum circuits compiling directly to `Cslib.Quantum.Circuit` with exact
  computable counts of elementary (`≤ 2`-qubit) gates, oracle calls, and controlled oracle calls.
-/

public section

namespace Papers.arxiv_2107_10764

open Cslib.Quantum Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### Bitstrings, Binary Encoding, and Register Splitting -/

/-- The all-zero `n`-qubit computational basis bitstring `0^n`. -/
@[expose] def zeroBits (n : ℕ) : Fin n → Bool := fun _ ↦ false

/-- Every coordinate of `zeroBits n` is `false`. -/
@[simp] theorem zeroBits_apply (n : ℕ) (i : Fin n) : zeroBits n i = false := by rfl

/-- Binary encoding of a natural number `k` into an `n`-qubit bitstring (little-endian). -/
@[expose] def natToBits (n k : ℕ) : Fin n → Bool := fun i ↦ Nat.testBit k i.1

/-- Coordinate evaluation of `natToBits`. -/
theorem natToBits_apply (n k : ℕ) (i : Fin n) : natToBits n k i = Nat.testBit k i.1 := by rfl

/-- Natural number decoded from an `n`-qubit little-endian bitstring. -/
@[expose] def bitsToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.1 else 0

/-- Expansion of `bitsToNat` as a binary sum. -/
theorem bitsToNat_eq {n : ℕ} (x : Fin n → Bool) :
    bitsToNat x = ∑ i : Fin n, if x i then 2 ^ i.1 else 0 := by rfl

/-- `natToBits n 0` is the all-zero bitstring `zeroBits n`. -/
@[simp] theorem natToBits_zero (n : ℕ) : natToBits n 0 = zeroBits n := by
  ext i
  simp [natToBits, zeroBits]

/-- `bitsToNat` of the all-zero bitstring is `0`. -/
@[simp] theorem bitsToNat_zeroBits (n : ℕ) : bitsToNat (zeroBits n) = 0 := by
  simp [bitsToNat, zeroBits]

/-- `bitsToNat` of any `n`-qubit bitstring is strictly less than `2 ^ n`. -/
theorem bitsToNat_lt {n : ℕ} (x : Fin n → Bool) : bitsToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNat]
  | succ m ih =>
    have hsplit : bitsToNat x =
        (∑ i : Fin m, if x i.castSucc then 2 ^ i.1 else 0) +
          (if x (Fin.last m) then 2 ^ m else 0) := by
      simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    rw [hsplit]
    have hlt := ih (fun i ↦ x i.castSucc)
    simp only [bitsToNat] at hlt
    split_ifs <;> omega

/-- Recovering `k < 2 ^ n` from its `n`-bit encoding `natToBits n k`. -/
theorem bitsToNat_natToBits {n k : ℕ} (hk : k < 2 ^ n) : bitsToNat (natToBits n k) = k := by
  induction n generalizing k with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hk
    subst hk
    simp [bitsToNat]
  | succ m ih =>
    have hsplit : bitsToNat (natToBits (m + 1) k) =
        bitsToNat (natToBits m (k % 2 ^ m)) + (if Nat.testBit k m then 2 ^ m else 0) := by
      simp only [bitsToNat, natToBits, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have htb : (k % 2 ^ m).testBit i.1 = k.testBit i.1 := by
        rw [Nat.testBit_mod_two_pow]
        simp [i.2]
      change (if k.testBit i.1 = true then 2 ^ i.1 else 0) =
        if (k % 2 ^ m).testBit i.1 = true then 2 ^ i.1 else 0
      rw [htb]
    rw [hsplit, ih (Nat.mod_lt k (by positivity))]
    have hdiv : k / 2 ^ m = if Nat.testBit k m then 1 else 0 := by
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hlt2 : k / 2 ^ m < 2 := Nat.div_lt_of_lt_mul (by
        have : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
        omega)
      rcases Nat.lt_succ_iff.mp hlt2 |>.eq_or_lt with h1 | h0
      · simp [h1]
      · simp [Nat.lt_one_iff.mp h0]
    have hmod := Nat.mod_add_div k (2 ^ m)
    rw [hdiv] at hmod
    split_ifs at hmod ⊢
    · simp only [mul_one] at hmod; omega
    · simp only [mul_zero, add_zero] at hmod; omega

/-- Bitstring recovery: `natToBits n (bitsToNat x) = x`. -/
theorem natToBits_bitsToNat {n : ℕ} (x : Fin n → Bool) : natToBits n (bitsToNat x) = x := by
  induction n with
  | zero =>
    ext i
    exact Fin.elim0 i
  | succ m ih =>
    have hsplit : bitsToNat x =
        bitsToNat (fun i : Fin m ↦ x i.castSucc) + (if x (Fin.last m) then 2 ^ m else 0) := by
      simp only [bitsToNat, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
    have hlt : bitsToNat (fun i : Fin m ↦ x i.castSucc) < 2 ^ m := bitsToNat_lt _
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [natToBits, Fin.val_last, hsplit, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases hx : x (Fin.last m)
      · simp [Nat.div_eq_of_lt hlt]
      · simp [Nat.add_div_right _ (by positivity : 0 < 2 ^ m), Nat.div_eq_of_lt hlt]
    · intro i
      have hi := congrFun (ih (fun r : Fin m ↦ x r.castSucc)) i
      simp only [natToBits, Fin.val_castSucc] at hi ⊢
      rw [hsplit]
      cases hx : x (Fin.last m)
      · simpa using hi
      · simp only [↓reduceIte]
        have hmod : (bitsToNat (fun r : Fin m ↦ x r.castSucc) + 2 ^ m) % 2 ^ m =
            bitsToNat (fun r : Fin m ↦ x r.castSucc) := by
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        have htb := Nat.testBit_mod_two_pow
          (bitsToNat (fun r : Fin m ↦ x r.castSucc) + 2 ^ m) m i.1
        rw [hmod] at htb
        simpa [i.2, hi] using htb.symm

/-- `natToBits n` is injective on `{k | k < 2 ^ n}`. -/
theorem natToBits_injective_on {n k₁ k₂ : ℕ} (h₁ : k₁ < 2 ^ n) (h₂ : k₂ < 2 ^ n)
    (h : natToBits n k₁ = natToBits n k₂) : k₁ = k₂ := by
  have := congrArg bitsToNat h
  rwa [bitsToNat_natToBits h₁, bitsToNat_natToBits h₂] at this

/-- Equivalence between `Fin (2 ^ n)` and `n`-qubit bitstrings `Fin n → Bool`. -/
def bitsEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitsToNat x, bitsToNat_lt x⟩
  invFun k := natToBits n k.1
  left_inv x := natToBits_bitsToNat x
  right_inv k := Fin.ext (bitsToNat_natToBits k.2)

/-- Canonical embedding of `Fin N` into `n`-qubit basis bitstrings when `N ≤ 2 ^ n`. -/
def natToBitsEmb {N n : ℕ} (hN : N ≤ 2 ^ n) : Fin N ↪ (Fin n → Bool) where
  toFun k := natToBits n k.1
  inj' k₁ k₂ h := Fin.ext (natToBits_injective_on (lt_of_lt_of_le k₁.2 hN)
    (lt_of_lt_of_le k₂.2 hN) h)

/-- Evaluation of `natToBitsEmb`. -/
theorem natToBitsEmb_apply {N n : ℕ} (hN : N ≤ 2 ^ n) (k : Fin N) :
    natToBitsEmb hN k = natToBits n k.1 := by rfl

/-- Prepend `a` zero ancilla bits to an `n`-qubit bitstring. -/
@[expose] def zeroAncEmbed (a n : ℕ) (y : Fin n → Bool) : Fin (a + n) → Bool :=
  Fin.append (zeroBits a) y

/-- Left (ancilla) coordinates of `zeroAncEmbed a n y` are `false`. -/
@[simp] theorem zeroAncEmbed_castAdd (a n : ℕ) (y : Fin n → Bool) (i : Fin a) :
    zeroAncEmbed a n y (Fin.castAdd n i) = false := by
  simp [zeroAncEmbed, Fin.append_left, zeroBits]

/-- Right (data) coordinates of `zeroAncEmbed a n y` recover `y`. -/
@[simp] theorem zeroAncEmbed_natAdd (a n : ℕ) (y : Fin n → Bool) (j : Fin n) :
    zeroAncEmbed a n y (Fin.natAdd a j) = y j := by
  simp [zeroAncEmbed, Fin.append_right]

/-- Append `s` zero work-ancilla bits on the right of an `m`-qubit bitstring. -/
@[expose] def rightZeroAncEmbed (m s : ℕ) (y : Fin m → Bool) : Fin (m + s) → Bool :=
  Fin.append y (zeroBits s)

/-- Left (system) coordinates of `rightZeroAncEmbed m s y` recover `y`. -/
@[simp] theorem rightZeroAncEmbed_castAdd (m s : ℕ) (y : Fin m → Bool) (i : Fin m) :
    rightZeroAncEmbed m s y (Fin.castAdd s i) = y i := by
  simp [rightZeroAncEmbed, Fin.append_left]

/-- Right (work-ancilla) coordinates of `rightZeroAncEmbed m s y` are `false`. -/
@[simp] theorem rightZeroAncEmbed_natAdd (m s : ℕ) (y : Fin m → Bool) (j : Fin s) :
    rightZeroAncEmbed m s y (Fin.natAdd m j) = false := by
  simp [rightZeroAncEmbed, Fin.append_right, zeroBits]

/-- Equivalence splitting an `(a + n)`-qubit bitstring into `a` ancilla bits and `n` data bits. -/
@[expose] def splitBitsEquiv (a n : ℕ) :
    (Fin (a + n) → Bool) ≃ (Fin a → Bool) × (Fin n → Bool) where
  toFun z := (fun i ↦ z (Fin.castAdd n i), fun j ↦ z (Fin.natAdd a j))
  invFun p := Fin.append p.1 p.2
  left_inv z := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro r; simp [Fin.append_left]
    · intro r; simp [Fin.append_right]
  right_inv p := by
    ext i
    · simp [Fin.append_left]
    · simp [Fin.append_right]

/-- Left projection of `splitBitsEquiv a n z`. -/
@[simp] theorem splitBitsEquiv_fst (a n : ℕ) (z : Fin (a + n) → Bool) (i : Fin a) :
    (splitBitsEquiv a n z).1 i = z (Fin.castAdd n i) := by rfl

/-- Right projection of `splitBitsEquiv a n z`. -/
@[simp] theorem splitBitsEquiv_snd (a n : ℕ) (z : Fin (a + n) → Bool) (j : Fin n) :
    (splitBitsEquiv a n z).2 j = z (Fin.natAdd a j) := by rfl

/-- Inverse of `splitBitsEquiv` evaluated on left coordinates. -/
@[simp] theorem splitBitsEquiv_symm_castAdd (a n : ℕ) (p : (Fin a → Bool) × (Fin n → Bool))
    (i : Fin a) : (splitBitsEquiv a n).symm p (Fin.castAdd n i) = p.1 i := by
  simp [splitBitsEquiv, Fin.append_left]

/-- Inverse of `splitBitsEquiv` evaluated on right coordinates. -/
@[simp] theorem splitBitsEquiv_symm_natAdd (a n : ℕ) (p : (Fin a → Bool) × (Fin n → Bool))
    (j : Fin n) : (splitBitsEquiv a n).symm p (Fin.natAdd a j) = p.2 j := by
  simp [splitBitsEquiv, Fin.append_right]

/-- `splitBitsEquiv` of `zeroAncEmbed a n y` is `(zeroBits a, y)`. -/
@[simp] theorem splitBitsEquiv_zeroAncEmbed (a n : ℕ) (y : Fin n → Bool) :
    splitBitsEquiv a n (zeroAncEmbed a n y) = (zeroBits a, y) := by
  change splitBitsEquiv a n ((splitBitsEquiv a n).symm (zeroBits a, y)) = (zeroBits a, y)
  simp

/-- `splitBitsEquiv` of `rightZeroAncEmbed m s y` is `(y, zeroBits s)`. -/
@[simp] theorem splitBitsEquiv_rightZeroAncEmbed (m s : ℕ) (y : Fin m → Bool) :
    splitBitsEquiv m s (rightZeroAncEmbed m s y) = (y, zeroBits s) := by
  change splitBitsEquiv m s ((splitBitsEquiv m s).symm (y, zeroBits s)) = (y, zeroBits s)
  simp

/-- `zeroAncEmbed a n` is injective. -/
theorem zeroAncEmbed_injective (a n : ℕ) : Function.Injective (zeroAncEmbed a n) := by
  intro x y h
  have := congrArg (fun z ↦ (splitBitsEquiv a n z).2) h
  simpa using this

/-- `rightZeroAncEmbed m s` is injective. -/
theorem rightZeroAncEmbed_injective (m s : ℕ) : Function.Injective (rightZeroAncEmbed m s) := by
  intro x y h
  have := congrArg (fun z ↦ (splitBitsEquiv m s z).1) h
  simpa using this

/-- Tensoring a state `ψ : Qubits n` on the left with `|0⟩^⊗a`. -/
noncomputable def zeroAncState (a n : ℕ) (ψ : Qubits n) : Qubits (a + n) :=
  WithLp.toLp 2 fun z ↦
    if (splitBitsEquiv a n z).1 = zeroBits a then ψ.ofLp (splitBitsEquiv a n z).2 else 0

/-- Tensoring a state `ψ : Qubits m` on the right with `|0⟩^⊗s`. -/
noncomputable def rightZeroAncState (m s : ℕ) (ψ : Qubits m) : Qubits (m + s) :=
  WithLp.toLp 2 fun z ↦
    if (splitBitsEquiv m s z).2 = zeroBits s then ψ.ofLp (splitBitsEquiv m s z).1 else 0

/-- Coordinates of `zeroAncState a n ψ`. -/
theorem zeroAncState_apply (a n : ℕ) (ψ : Qubits n) (z : Fin (a + n) → Bool) :
    (zeroAncState a n ψ).ofLp z =
      if (splitBitsEquiv a n z).1 = zeroBits a then ψ.ofLp (splitBitsEquiv a n z).2 else 0 := by
  rfl

/-- Coordinates of `zeroAncState a n ψ` on `zeroAncEmbed a n y`. -/
@[simp] theorem zeroAncState_zeroAncEmbed (a n : ℕ) (ψ : Qubits n) (y : Fin n → Bool) :
    (zeroAncState a n ψ).ofLp (zeroAncEmbed a n y) = ψ.ofLp y := by
  simp [zeroAncState_apply]

/-- Coordinates of `rightZeroAncState m s ψ`. -/
theorem rightZeroAncState_apply (m s : ℕ) (ψ : Qubits m) (z : Fin (m + s) → Bool) :
    (rightZeroAncState m s ψ).ofLp z =
      if (splitBitsEquiv m s z).2 = zeroBits s then ψ.ofLp (splitBitsEquiv m s z).1 else 0 := by
  rfl

/-- Coordinates of `rightZeroAncState m s ψ` on `rightZeroAncEmbed m s y`. -/
@[simp] theorem rightZeroAncState_embed (m s : ℕ) (ψ : Qubits m) (y : Fin m → Bool) :
    (rightZeroAncState m s ψ).ofLp (rightZeroAncEmbed m s y) = ψ.ofLp y := by
  simp [rightZeroAncState_apply]

/-- `zeroAncState a n` preserves the Euclidean norm. -/
theorem norm_zeroAncState (a n : ℕ) (ψ : Qubits n) : ‖zeroAncState a n ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  rw [← (splitBitsEquiv a n).symm.sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [zeroAncState_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (zeroBits a)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- `rightZeroAncState m s` preserves the Euclidean norm. -/
theorem norm_rightZeroAncState (m s : ℕ) (ψ : Qubits m) : ‖rightZeroAncState m s ψ‖ = ‖ψ‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
    EuclideanSpace.norm_sq_eq]
  rw [← (splitBitsEquiv m s).symm.sum_comp]
  rw [Fintype.sum_prod_type_right]
  simp only [rightZeroAncState_apply, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (zeroBits s)]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

/-- `zeroAncState a n` as a linear isometry `|0⟩^⊗a ⊗ · : Qubits n →ₗᵢ[ℂ] Qubits (a + n)`. -/
noncomputable def zeroAncIsometry (a n : ℕ) : Qubits n →ₗᵢ[ℂ] Qubits (a + n) where
  toFun := zeroAncState a n
  map_add' x y := by ext z; simp only [zeroAncState_apply, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext z; simp only [zeroAncState_apply, PiLp.smul_apply, smul_eq_mul,
    RingHom.id_apply]; split_ifs <;> simp
  norm_map' := norm_zeroAncState a n

/-- `rightZeroAncState m s` as a linear isometry `· ⊗ |0⟩^⊗s : Qubits m →ₗᵢ[ℂ] Qubits (m + s)`. -/
noncomputable def rightZeroAncIsometry (m s : ℕ) : Qubits m →ₗᵢ[ℂ] Qubits (m + s) where
  toFun := rightZeroAncState m s
  map_add' x y := by ext z; simp only [rightZeroAncState_apply, PiLp.add_apply]; split_ifs <;> simp
  map_smul' c x := by ext z; simp only [rightZeroAncState_apply, PiLp.smul_apply, smul_eq_mul,
    RingHom.id_apply]; split_ifs <;> simp
  norm_map' := norm_rightZeroAncState m s

/-- Evaluation of `zeroAncIsometry`. -/
@[simp] theorem zeroAncIsometry_apply (a n : ℕ) (ψ : Qubits n) :
    zeroAncIsometry a n ψ = zeroAncState a n ψ := by rfl

/-- Evaluation of `rightZeroAncIsometry`. -/
@[simp] theorem rightZeroAncIsometry_apply (m s : ℕ) (ψ : Qubits m) :
    rightZeroAncIsometry m s ψ = rightZeroAncState m s ψ := by rfl

/-- `rightZeroAncState m s` maps basis states `|x⟩` to `|x || 0^s⟩`. -/
theorem rightZeroAncState_ket (m s : ℕ) (x : Fin m → Bool) :
    rightZeroAncState m s (ket x) = ket (rightZeroAncEmbed m s x) := by
  ext z
  simp only [rightZeroAncState_apply, ket_apply]
  by_cases hz : z = rightZeroAncEmbed m s x
  · subst hz
    simp
  · simp only [hz, ↓reduceIte]
    split_ifs with h2 h1
    · exfalso
      apply hz
      apply (splitBitsEquiv m s).injective
      rw [splitBitsEquiv_rightZeroAncEmbed]
      exact Prod.ext h1 h2
    · rfl
    · rfl

/-- `zeroAncState a n` maps basis states `|x⟩` to `|0^a || x⟩`. -/
theorem zeroAncState_ket (a n : ℕ) (x : Fin n → Bool) :
    zeroAncState a n (ket x) = ket (zeroAncEmbed a n x) := by
  ext z
  simp only [zeroAncState_apply, ket_apply]
  by_cases hz : z = zeroAncEmbed a n x
  · subst hz
    simp
  · simp only [hz, ↓reduceIte]
    split_ifs with h1 h2
    · exfalso
      apply hz
      apply (splitBitsEquiv a n).injective
      rw [splitBitsEquiv_zeroAncEmbed]
      exact Prod.ext h1 h2
    · rfl
    · rfl

/-! ### Block-Encoding (Definition 2, `\label{blkencod}`) -/

/-- The top-left `2^n × 2^n` block `(⟨0|^⊗a ⊗ I_n) U (|0⟩^⊗a ⊗ I_n)` of an `(a + n)`-qubit
matrix `U`. -/
@[expose] def blockExtract (a n : ℕ)
    (U : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x ↦ U (zeroAncEmbed a n y) (zeroAncEmbed a n x)

/-- Entry formula for `blockExtract`. -/
@[simp] theorem blockExtract_apply (a n : ℕ)
    (U : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) (y x : Fin n → Bool) :
    blockExtract a n U y x = U (zeroAncEmbed a n y) (zeroAncEmbed a n x) :=
  rfl

/-- `blockExtract` commutes with conjugate transpose. -/
@[simp] theorem blockExtract_conjTranspose (a n : ℕ)
    (U : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) :
    (blockExtract a n U)ᴴ = blockExtract a n Uᴴ := by
  ext y x
  simp [blockExtract, Matrix.conjTranspose_apply]

/-- `blockExtract` preserves addition. -/
@[simp] theorem blockExtract_add (a n : ℕ)
    (U V : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) :
    blockExtract a n (U + V) = blockExtract a n U + blockExtract a n V := by
  ext y x; simp [blockExtract]

/-- `blockExtract` preserves scalar multiplication. -/
@[simp] theorem blockExtract_smul (a n : ℕ) (c : ℂ)
    (U : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) :
    blockExtract a n (c • U) = c • blockExtract a n U := by
  ext y x; simp [blockExtract]

/-- `blockExtract` preserves the identity matrix. -/
@[simp] theorem blockExtract_one (a n : ℕ) :
    blockExtract a n (1 : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) = 1 := by
  ext y x
  simp [blockExtract, Matrix.one_apply, (zeroAncEmbed_injective a n).eq_iff]

/-- Action of `blockExtract a n U` on a state vector `ψ` equals the `|0^a⟩`-slice of
`U (|0^a⟩ ⊗ ψ)`. -/
theorem blockExtract_mulVec (a n : ℕ)
    (U : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) (ψ : Qubits n) (y : Fin n → Bool) :
    (blockExtract a n U *ᵥ ψ.ofLp) y =
      (U *ᵥ (zeroAncState a n ψ).ofLp) (zeroAncEmbed a n y) := by
  simp only [Matrix.mulVec, dotProduct, blockExtract_apply]
  rw [← (splitBitsEquiv a n).symm.sum_comp, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (zeroBits a)]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show (splitBitsEquiv a n).symm (zeroBits a, x) = zeroAncEmbed a n x from rfl,
      zeroAncState_zeroAncEmbed]
  · intro b _ hb
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    simp [zeroAncState_apply, hb]
  · simp

/-- `blockExtract` is a contraction in the Euclidean `L²` operator norm. -/
theorem l2OpNorm_blockExtract_le (a n : ℕ)
    (U : Matrix (Fin (a + n) → Bool) (Fin (a + n) → Bool) ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (blockExtract a n U)‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun ψ ↦ ?_
  have h1 : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (blockExtract a n U) ψ‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U (zeroAncState a n ψ)‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    rw [← (splitBitsEquiv a n).symm.sum_comp, Fintype.sum_prod_type]
    have hterm : ∀ x : Fin n → Bool,
        ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (blockExtract a n U) ψ).ofLp x‖ ^ 2 =
          ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U (zeroAncState a n ψ)).ofLp
            ((splitBitsEquiv a n).symm (zeroBits a, x))‖ ^ 2 := by
      intro x
      simp only [Matrix.ofLp_toEuclideanCLM, blockExtract_mulVec]
      rfl
    simp_rw [hterm]
    exact Finset.single_le_sum (f := fun b ↦ ∑ x : Fin n → Bool,
      ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) U (zeroAncState a n ψ)).ofLp
        ((splitBitsEquiv a n).symm (b, x))‖ ^ 2)
      (fun b _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (zeroBits a))
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (blockExtract a n U) ψ‖
      ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U (zeroAncState a n ψ)‖ := h1
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖zeroAncState a n ψ‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) U‖ * ‖ψ‖ := by rw [norm_zeroAncState]

/-- A unitary matrix has Euclidean `L²` operator norm at most `1`. -/
theorem l2OpNorm_gate_le_one {m : ℕ} (U : Gate m) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ψ ↦ ?_
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) ψ‖ =
      ‖ψ‖ := by
    have := (unitaryEquiv U).norm_map ψ
    simpa [unitaryEquiv, Unitary.linearIsometryEquiv] using this
  rw [hnorm, one_mul]

/-- The extracted top-left block of a unitary gate has Euclidean `L²` operator norm at most `1`. -/
theorem l2OpNorm_blockExtract_gate_le_one (a n : ℕ) (U : Gate (a + n)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (blockExtract a n (U : Matrix _ _ ℂ))‖ ≤ 1 :=
  (l2OpNorm_blockExtract_le a n _).trans (l2OpNorm_gate_le_one U)

/-- **Definition 2 (`\label{blkencod}`, `main.tex:131-136`)**:
An `(a + n)`-qubit unitary `U` is an `(α, a, ε)`-block-encoding of an `n`-qubit operator `A`
(with `α > 0` and `ε ≥ 0`) if
`‖A - α (⟨0|^⊗a ⊗ I_n) U (|0⟩^⊗a ⊗ I_n)‖ ≤ ε` in the Euclidean `L²` operator norm. -/
def IsBlockEncoding (α : ℝ) (a : ℕ) (ε : ℝ) {n : ℕ} (U : Gate (a + n))
    (A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  0 < α ∧ 0 ≤ ε ∧
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
      (A - (α : ℂ) • blockExtract a n (U : Matrix _ _ ℂ))‖ ≤ ε

/-- Characterization of `IsBlockEncoding`. -/
theorem isBlockEncoding_iff {α : ℝ} {a : ℕ} {ε : ℝ} {n : ℕ} {U : Gate (a + n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsBlockEncoding α a ε U A ↔
      0 < α ∧ 0 ≤ ε ∧
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
          (A - (α : ℂ) • blockExtract a n (U : Matrix _ _ ℂ))‖ ≤ ε :=
  Iff.rfl

/-- Weakening the precision parameter `ε` of a block-encoding. -/
theorem IsBlockEncoding.mono {α : ℝ} {a : ℕ} {ε ε' : ℝ} {n : ℕ} {U : Gate (a + n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (h : IsBlockEncoding α a ε U A) (hle : ε ≤ ε') : IsBlockEncoding α a ε' U A :=
  ⟨h.1, h.2.1.trans hle, h.2.2.trans hle⟩

/-- Exact `(1, a, 0)`-block-encoding holds iff `blockExtract a n U = A`. -/
theorem isBlockEncoding_one_zero_iff {a n : ℕ} {U : Gate (a + n)}
    {A : Matrix (Fin n → Bool) (Fin n → Bool) ℂ} :
    IsBlockEncoding 1 a 0 U A ↔ blockExtract a n (U : Matrix _ _ ℂ) = A := by
  constructor
  · intro ⟨_, _, hle⟩
    have hzero : Matrix.toEuclideanCLM (𝕜 := ℂ)
        (A - blockExtract a n (U : Matrix _ _ ℂ)) = 0 := by
      simpa using norm_le_zero_iff.mp hle
    have hmat : A - blockExtract a n (U : Matrix _ _ ℂ) = 0 :=
      (Matrix.toEuclideanCLM (n := Fin n → Bool) (𝕜 := ℂ)).injective (by rw [map_zero]; exact hzero)
    exact (sub_eq_zero.mp hmat).symm
  · intro h
    refine ⟨zero_lt_one, le_rfl, ?_⟩
    simp [h]

/-! ### State Preparation Oracle and NTCA Task (Definition 1, `\label{NTCA}`) -/

/-- State `U |0⟩^⊗n` prepared by an `n`-qubit state-preparation oracle `U`. -/
noncomputable def preparedState {n : ℕ} (U : Gate n) : Qubits n :=
  unitaryEquiv U (ket (zeroBits n))

/-- Unfolding lemma for `preparedState`. -/
theorem preparedState_eq {n : ℕ} (U : Gate n) :
    preparedState U = unitaryEquiv U (ket (zeroBits n)) := by
  rfl

/-- The amplitude `c_k = ⟨k | U | 0^n⟩` at basis index `k : ℕ` encoded into `n` qubits. -/
noncomputable def amp {n : ℕ} (U : Gate n) (k : ℕ) : ℂ :=
  (preparedState U).ofLp (natToBits n k)

/-- Evaluation of `amp U k`. -/
theorem amp_eq {n : ℕ} (U : Gate n) (k : ℕ) :
    amp U k = (preparedState U).ofLp (natToBits n k) := by
  rfl

/-- `preparedState U` has unit norm. -/
@[simp] theorem norm_preparedState {n : ℕ} (U : Gate n) : ‖preparedState U‖ = 1 := by
  simp [preparedState, norm_ket]

/-- The squared norms of all amplitudes of `preparedState U` sum to `1`. -/
theorem sum_norm_sq_preparedState {n : ℕ} (U : Gate n) :
    ∑ x : Fin n → Bool, ‖(preparedState U).ofLp x‖ ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq (preparedState U)
  rw [norm_preparedState, one_pow] at h
  exact h.symm

/-- Every coordinate amplitude of `preparedState U` has modulus at most `1`. -/
theorem norm_preparedState_le_one {n : ℕ} (U : Gate n) (x : Fin n → Bool) :
    ‖(preparedState U).ofLp x‖ ≤ 1 := by
  have hsq : ‖(preparedState U).ofLp x‖ ^ 2 ≤ 1 := by
    rw [← sum_norm_sq_preparedState U]
    exact Finset.single_le_sum (f := fun y : Fin n → Bool ↦ ‖(preparedState U).ofLp y‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ x)
  nlinarith [norm_nonneg ((preparedState U).ofLp x)]

/-- Every indexed amplitude `amp U k` has modulus at most `1`. -/
theorem norm_amp_le_one {n : ℕ} (U : Gate n) (k : ℕ) : ‖amp U k‖ ≤ 1 :=
  norm_preparedState_le_one U (natToBits n k)

/-- The real part of `amp U k` lies in `[-1, 1]`. -/
theorem re_amp_mem_Icc {n : ℕ} (U : Gate n) (k : ℕ) :
    (amp U k).re ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := (Complex.abs_re_le_norm (amp U k)).trans (norm_amp_le_one U k)
  exact abs_le.mp h

/-- The imaginary part of `amp U k` lies in `[-1, 1]`. -/
theorem im_amp_mem_Icc {n : ℕ} (U : Gate n) (k : ℕ) :
    (amp U k).im ∈ Set.Icc (-1 : ℝ) 1 := by
  have h := (Complex.abs_im_le_norm (amp U k)).trans (norm_amp_le_one U k)
  exact abs_le.mp h

/-- Predicate stating that `U` prepares the `N`-dimensional state `∑_{k=0}^{N-1} c_k |k⟩`. -/
def IsStatePrepOracle {N n : ℕ} (hN : N ≤ 2 ^ n) (U : Gate n) (c : Fin N → ℂ) : Prop :=
  preparedState U = ∑ k : Fin N, c k • ket (natToBitsEmb hN k)

/-- Characterization of `IsStatePrepOracle`. -/
theorem isStatePrepOracle_iff {N n : ℕ} {hN : N ≤ 2 ^ n} {U : Gate n} {c : Fin N → ℂ} :
    IsStatePrepOracle hN U c ↔
      preparedState U = ∑ k : Fin N, c k • ket (natToBitsEmb hN k) := by
  exact Iff.rfl

/-- Coordinate evaluation of a linear combination of `ket`s. -/
theorem sum_smul_ket_apply {ι κ : Type*} [DecidableEq ι] (s : Finset κ) (c : κ → ℂ)
    (f : κ → ι) (x : ι) :
    (∑ k ∈ s, c k • ket (f k)).ofLp x = ∑ k ∈ s, c k * (if x = f k then 1 else 0) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    simp [Finset.sum_cons, ket_apply, ih]

/-- If `U` prepares `∑ k, c k |k⟩`, then `amp U k = c k` for all `k : Fin N`. -/
theorem IsStatePrepOracle.amp_eq {N n : ℕ} {hN : N ≤ 2 ^ n} {U : Gate n} {c : Fin N → ℂ}
    (hU : IsStatePrepOracle hN U c) (k : Fin N) : amp U k.1 = c k := by
  unfold amp
  rw [hU, sum_smul_ket_apply]
  rw [Finset.sum_eq_single k]
  · simp [natToBitsEmb_apply]
  · intro j _ hjk
    have hne : natToBits n k.1 ≠ natToBitsEmb hN j := fun h ↦
      hjk (Fin.ext (natToBits_injective_on (lt_of_lt_of_le k.2 hN)
        (lt_of_lt_of_le j.2 hN) (by simpa [natToBitsEmb_apply] using h))).symm
    simp [hne]
  · simp

/-- Pointwise `ε / N`-approximation condition of **Definition 1 (`\label{NTCA}`,
`main.tex:116-126`)**: `|b_k - P(x_k) - Q(y_k)| ≤ ε / N` for all `k : Fin N`. -/
def IsNTCAApprox {N : ℕ} (P Q : ℝ → ℂ) (ε : ℝ) (c b : Fin N → ℂ) : Prop :=
  ∀ k : Fin N, ‖b k - P (c k).re - Q (c k).im‖ ≤ ε / (N : ℝ)

/-- Characterization of `IsNTCAApprox`. -/
theorem isNTCAApprox_iff {N : ℕ} {P Q : ℝ → ℂ} {ε : ℝ} {c b : Fin N → ℂ} :
    IsNTCAApprox P Q ε c b ↔
      ∀ k : Fin N, ‖b k - P (c k).re - Q (c k).im‖ ≤ ε / (N : ℝ) := by
  exact Iff.rfl

/-- **Definition 1 (`\label{NTCA}`, `main.tex:116-126`)**:
An `n`-qubit quantum state `ψ` is an `ε`-approximate NTCA output state for input amplitudes
`c : Fin N → ℂ` and nonlinear functions `P, Q : ℝ → ℂ` if `ψ = (1 / √c') ∑ k, b_k |k⟩` for
some nonzero vector `b : Fin N → ℂ` satisfying `IsNTCAApprox P Q ε c b`. -/
def IsNTCAOutputState {N n : ℕ} (hN : N ≤ 2 ^ n) (P Q : ℝ → ℂ) (ε : ℝ)
    (c : Fin N → ℂ) (ψ : Qubits n) : Prop :=
  ∃ b : Fin N → ℂ,
    (0 < ∑ k : Fin N, ‖b k‖ ^ 2) ∧
    IsNTCAApprox P Q ε c b ∧
    ψ = ((Real.sqrt (∑ k : Fin N, ‖b k‖ ^ 2) : ℝ)⁻¹ : ℂ) •
      ∑ k : Fin N, b k • ket (natToBitsEmb hN k)

/-- Characterization of `IsNTCAOutputState`. -/
theorem isNTCAOutputState_iff {N n : ℕ} {hN : N ≤ 2 ^ n} {P Q : ℝ → ℂ} {ε : ℝ}
    {c : Fin N → ℂ} {ψ : Qubits n} :
    IsNTCAOutputState hN P Q ε c ψ ↔
      ∃ b : Fin N → ℂ,
        (0 < ∑ k : Fin N, ‖b k‖ ^ 2) ∧
        IsNTCAApprox P Q ε c b ∧
        ψ = ((Real.sqrt (∑ k : Fin N, ‖b k‖ ^ 2) : ℝ)⁻¹ : ℂ) •
          ∑ k : Fin N, b k • ket (natToBitsEmb hN k) := by
  exact Iff.rfl

/-- Any state satisfying `IsNTCAOutputState` has unit Euclidean norm. -/
theorem IsNTCAOutputState.norm_eq_one {N n : ℕ} {hN : N ≤ 2 ^ n} {P Q : ℝ → ℂ} {ε : ℝ}
    {c : Fin N → ℂ} {ψ : Qubits n} (h : IsNTCAOutputState hN P Q ε c ψ) : ‖ψ‖ = 1 := by
  obtain ⟨b, hbpos, _, rfl⟩ := h
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_norm : ‖∑ k : Fin N, b k • ket (natToBitsEmb hN k)‖ =
      Real.sqrt (∑ k : Fin N, ‖b k‖ ^ 2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (le_of_lt hbpos),
      EuclideanSpace.norm_sq_eq]
    have hcoord : ∀ x : Fin n → Bool,
        ‖(∑ k : Fin N, b k • ket (natToBitsEmb hN k)).ofLp x‖ ^ 2 =
          if hmem : ∃ k : Fin N, natToBitsEmb hN k = x then ‖b hmem.choose‖ ^ 2 else 0 := by
      intro x
      rw [sum_smul_ket_apply]
      by_cases hmem : ∃ k : Fin N, natToBitsEmb hN k = x
      · simp only [hmem, ↓reduceDIte]
        have hchoose := hmem.choose_spec
        rw [Finset.sum_eq_single hmem.choose]
        · simp [hchoose]
        · intro j _ hne
          have hxne : x ≠ natToBitsEmb hN j := fun heq ↦
            hne ((natToBitsEmb hN).injective (heq.symm.trans hchoose.symm))
          simp [hxne]
        · simp
      · simp only [hmem, ↓reduceDIte]
        have hzero : ∑ k : Fin N, b k * (if x = natToBitsEmb hN k then (1 : ℂ) else 0) = 0 :=
          Finset.sum_eq_zero fun k _ ↦ by
            have hxne : x ≠ natToBitsEmb hN k := fun heq ↦ hmem ⟨k, heq.symm⟩
            simp [hxne]
        rw [hzero, norm_zero, sq, mul_zero]
    simp_rw [hcoord]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun x ↦ ∃ k : Fin N, natToBitsEmb hN k = x)]
    have h2 : ∑ x ∈ Finset.univ.filter (fun x ↦ ¬∃ k : Fin N, natToBitsEmb hN k = x),
        (if hmem : ∃ k : Fin N, natToBitsEmb hN k = x then ‖b hmem.choose‖ ^ 2 else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hnot : ¬∃ k : Fin N, natToBitsEmb hN k = x := (Finset.mem_filter.mp hx).2
        simp [hnot]
    rw [h2, add_zero]
    refine Finset.sum_bij (fun x hx ↦ ((Finset.mem_filter.mp hx).2).choose) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h1 := ((Finset.mem_filter.mp hx₁).2).choose_spec
      have h2 := ((Finset.mem_filter.mp hx₂).2).choose_spec
      rw [← h1, ← h2, heq]
    · intro k _
      have hex : ∃ j : Fin N, natToBitsEmb hN j = natToBitsEmb hN k := ⟨k, rfl⟩
      refine ⟨natToBitsEmb hN k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hex⟩, ?_⟩
      exact (natToBitsEmb hN).injective hex.choose_spec
    · intro x hx
      have hpos : ∃ k : Fin N, natToBitsEmb hN k = x := (Finset.mem_filter.mp hx).2
      simp [hpos]
  rw [hsum_norm, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hbpos)]

/-! ### Controlled Gates and Oracle-Assisted Quantum Circuits -/

/-- The controlled version of a `k`-qubit gate `V` on `k + 1` qubits: wire `0` is the control
(activating `V` when wire `0` equals `ctrlVal`) and wires `1, …, k` are the target wires. -/
noncomputable def controlledGate {k : ℕ} (ctrlVal : Bool) (V : Gate k) : Gate (k + 1) :=
  let M : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ :=
    Matrix.of fun y x ↦
      if y 0 = x 0 then
        if x 0 = ctrlVal then
          (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (fun i ↦ y i.succ) (fun i ↦ x i.succ)
        else if (fun i : Fin k ↦ y i.succ) = (fun i : Fin k ↦ x i.succ) then 1 else 0
      else 0
  ⟨M, by
    change M ∈ Matrix.unitaryGroup (Fin (k + 1) → Bool) ℂ
    rw [Matrix.mem_unitaryGroup_iff]
    ext y x
    have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2)
      (fun i : Fin k ↦ y i.succ)) (fun i : Fin k ↦ x i.succ)
    simp only [M, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply, Matrix.of_apply] at hV ⊢
    let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun z ↦ (z 0, fun i ↦ z i.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun z ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun p ↦ by ext <;> rfl }
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hstep : ∀ b : Bool, ∀ r : Fin k → Bool,
        e.symm (b, r) 0 = b ∧ (fun i : Fin k ↦ e.symm (b, r) i.succ) = r := fun b r ↦ ⟨rfl, rfl⟩
    have hfun : ∀ b : Bool,
        (∑ r : Fin k → Bool,
          (if y 0 = e.symm (b, r) 0 then
            if e.symm (b, r) 0 = ctrlVal then
              (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
                (fun i ↦ y i.succ) (fun i ↦ e.symm (b, r) i.succ)
            else if (fun i : Fin k ↦ y i.succ) = (fun i : Fin k ↦ e.symm (b, r) i.succ)
              then 1 else 0
          else 0) *
          star (if x 0 = e.symm (b, r) 0 then
            if e.symm (b, r) 0 = ctrlVal then
              (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ)
                (fun i ↦ x i.succ) (fun i ↦ e.symm (b, r) i.succ)
            else if (fun i : Fin k ↦ x i.succ) = (fun i : Fin k ↦ e.symm (b, r) i.succ)
              then 1 else 0
          else 0)) =
        if y 0 = b ∧ x 0 = b then
          if (fun i : Fin k ↦ y i.succ) = (fun i : Fin k ↦ x i.succ) then 1 else 0
        else 0 := by
      intro b
      by_cases hyb : y 0 = b <;> by_cases hxb : x 0 = b
      · simp only [hyb, hxb, and_self, ↓reduceIte, hstep]
        by_cases hbc : b = ctrlVal
        · simp only [hbc, ↓reduceIte]
          exact hV
        · simp only [hbc, ↓reduceIte]
          by_cases hyx : (fun i : Fin k ↦ y i.succ) = (fun i : Fin k ↦ x i.succ)
          · simp only [hyx, ↓reduceIte]
            rw [Finset.sum_eq_single (fun i : Fin k ↦ x i.succ)]
            · simp
            · intro r _ hr
              simp [Ne.symm hr]
            · simp
          · simp only [hyx, ↓reduceIte]
            refine Finset.sum_eq_zero fun r _ ↦ ?_
            split_ifs with h1 h2
            · exact absurd (h1.trans h2.symm) hyx
            · simp
            · simp
            · simp
      · simp [hyb, hxb, hstep]
      · simp [hyb, hxb, hstep]
      · simp [hyb, hxb, hstep]
    simp_rw [hfun]
    rw [Fintype.sum_bool]
    by_cases hyx : y = x
    · subst hyx
      cases hy : y 0 <;> simp
    · simp only [hyx, ↓reduceIte]
      by_cases h0 : y 0 = x 0
      · have hs : (fun i : Fin k ↦ y i.succ) ≠ (fun i : Fin k ↦ x i.succ) := fun h ↦
          hyx (funext fun i ↦ Fin.cases h0 (congrFun h) i)
        cases hy : y 0 <;> simp [← h0, hy, hs]
      · cases hy : y 0 <;> cases hx : x 0 <;> simp_all⟩

/-- Entry formula for `controlledGate`. -/
theorem controlledGate_apply {k : ℕ} (ctrlVal : Bool) (V : Gate k)
    (y x : Fin (k + 1) → Bool) :
    (controlledGate ctrlVal V : Matrix (Fin (k + 1) → Bool) (Fin (k + 1) → Bool) ℂ) y x =
      if y 0 = x 0 then
        if x 0 = ctrlVal then
          (V : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (fun i ↦ y i.succ) (fun i ↦ x i.succ)
        else if (fun i : Fin k ↦ y i.succ) = (fun i : Fin k ↦ x i.succ) then 1 else 0
      else 0 := by
  rfl

/-- Standard `1`-controlled version of `V` (acts on wires `1..k` when wire `0` is `true`). -/
noncomputable abbrev ctrl1Gate {k : ℕ} (V : Gate k) : Gate (k + 1) :=
  controlledGate true V

/-- `0`-controlled version of `V` (acts on wires `1..k` when wire `0` is `false`). -/
noncomputable abbrev ctrl0Gate {k : ℕ} (V : Gate k) : Gate (k + 1) :=
  controlledGate false V

/-- `controlledGate` preserves the identity gate. -/
@[simp] theorem controlledGate_one {k : ℕ} (ctrlVal : Bool) :
    controlledGate ctrlVal (1 : Gate k) = 1 := by
  apply Subtype.ext
  ext y x
  simp only [controlledGate_apply, OneMemClass.coe_one, Matrix.one_apply]
  by_cases h0 : y 0 = x 0
  · have heq : y = x ↔ (fun i : Fin k ↦ y i.succ) = (fun i : Fin k ↦ x i.succ) :=
      ⟨fun h ↦ funext fun i ↦ congrFun h i.succ,
        fun h ↦ funext fun i ↦ Fin.cases h0 (congrFun h) i⟩
    simp [h0, heq]
  · have hne : y ≠ x := fun h ↦ h0 (congrFun h 0)
    simp [h0, hne]

/-- `controlledGate` preserves multiplication. -/
theorem controlledGate_mul {k : ℕ} (ctrlVal : Bool) (U V : Gate k) :
    controlledGate ctrlVal (U * V) = controlledGate ctrlVal U * controlledGate ctrlVal V := by
  apply Subtype.ext
  ext y x
  simp only [Submonoid.coe_mul, controlledGate_apply, Matrix.mul_apply]
  let e : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
    { toFun := fun z ↦ (z 0, fun i ↦ z i.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun z ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun p ↦ by ext <;> rfl }
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  have hstep : ∀ b : Bool, ∀ r : Fin k → Bool,
      e.symm (b, r) 0 = b ∧ (fun i : Fin k ↦ e.symm (b, r) i.succ) = r := fun b r ↦ ⟨rfl, rfl⟩
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte]
    rw [Finset.sum_eq_single (x 0)]
    · simp only [hstep, ↓reduceIte]
      by_cases hc : x 0 = ctrlVal
      · simp [hc]
      · simp only [hc, ↓reduceIte]
        by_cases hs : (fun i : Fin k ↦ y i.succ) = (fun i : Fin k ↦ x i.succ)
        · simp only [hs, ↓reduceIte]
          symm
          rw [Finset.sum_eq_single (fun i : Fin k ↦ x i.succ)]
          · simp
          · intro b _ hb
            simp [hb]
          · simp
        · simp only [hs, ↓reduceIte]
          symm
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          split_ifs with h1 h2
          · exact absurd (h1.trans h2) hs
          · simp
          · simp
          · simp
    · intro b _ hbx
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp [hstep, Ne.symm hbx]
    · simp
  · simp only [h0, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun r _ ↦ ?_
    simp only [hstep]
    by_cases hyb : y 0 = b
    · have hbx : b ≠ x 0 := hyb ▸ h0
      simp [hyb, hbx]
    · simp [hyb]

/-- `controlledGate` commutes with star (adjoint). -/
theorem controlledGate_star {k : ℕ} (ctrlVal : Bool) (V : Gate k) :
    controlledGate ctrlVal (star V) = star (controlledGate ctrlVal V) := by
  apply Subtype.ext
  ext y x
  simp only [controlledGate_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply]
  by_cases h0 : y 0 = x 0
  · simp only [h0, ↓reduceIte]
    by_cases hc : x 0 = ctrlVal
    · simp [hc]
    · simp [hc, eq_comm]
  · have h0' : x 0 ≠ y 0 := Ne.symm h0
    simp [h0, h0']

/-- A single step in a black-box oracle-assisted quantum circuit on `w` qubits with access to
an `m`-qubit oracle `U`, its adjoint `U†`, and their `1`-controlled versions. -/
inductive OracleOp (m w : ℕ) where
  /-- An elementary 1- or 2-qubit gate (`g.arity ≤ 2`). -/
  | elem (g : PlacedGate w) (hg : g.arity ≤ 2)
  /-- A direct application of the oracle `U` (`inv = false`) or `U†` (`inv = true`). -/
  | oracle (inv : Bool) (wires : Fin m ↪ Fin w)
  /-- A `1`-controlled application of `U` (`inv = false`) or `U†` (`inv = true`). -/
  | ctrlOracle (inv : Bool) (wires : Fin (m + 1) ↪ Fin w)

/-- An oracle-assisted quantum circuit on `w` qubits parameterized by an `m`-qubit oracle. -/
abbrev OracleCircuit (m w : ℕ) := List (OracleOp m w)

namespace OracleOp

/-- Instantiate an `OracleOp` with a concrete oracle unitary `U : Gate m` as a `PlacedGate w`. -/
noncomputable def toPlacedGate {m w : ℕ} (U : Gate m) : OracleOp m w → PlacedGate w
  | .elem g _ => g
  | .oracle false wires => ⟨m, U, wires⟩
  | .oracle true wires => ⟨m, star U, wires⟩
  | .ctrlOracle false wires => ⟨m + 1, ctrl1Gate U, wires⟩
  | .ctrlOracle true wires => ⟨m + 1, ctrl1Gate (star U), wires⟩

/-- Adjoint of an `OracleOp`. -/
noncomputable def adjoint {m w : ℕ} : OracleOp m w → OracleOp m w
  | .elem g hg => .elem ⟨g.arity, star g.gate, g.wires⟩ hg
  | .oracle inv wires => .oracle (!inv) wires
  | .ctrlOracle inv wires => .ctrlOracle (!inv) wires

/-- Remap the wires of an `OracleOp` along an embedding `e : Fin w ↪ Fin w'`. -/
def mapWires {m w w' : ℕ} (e : Fin w ↪ Fin w') : OracleOp m w → OracleOp m w'
  | .elem g hg => .elem (g.mapWires e) hg
  | .oracle inv wires => .oracle inv (wires.trans e)
  | .ctrlOracle inv wires => .ctrlOracle inv (wires.trans e)

/-- The matrix of `op.adjoint` equals the star (adjoint) of the matrix of `op`. -/
theorem matrix_adjoint {m w : ℕ} (U : Gate m) (op : OracleOp m w) :
    (op.adjoint.toPlacedGate U).matrix = star (op.toPlacedGate U).matrix := by
  have star_place : ∀ {r : ℕ} (A : Fin r ↪ Fin w) (V : Gate r),
      place A (star V) = star (place A V) := fun A V ↦ by
    have hmul : place A (star V) * place A V = 1 := by
      rw [← map_mul, Unitary.star_mul_self, map_one]
    calc place A (star V)
        = place A (star V) * (place A V * star (place A V)) := by
          rw [Unitary.mul_star_self, mul_one]
      _ = (place A (star V) * place A V) * star (place A V) := by rw [mul_assoc]
      _ = star (place A V) := by rw [hmul, one_mul]
  cases op with
  | elem g hg =>
    exact star_place g.wires g.gate
  | oracle inv wires =>
    cases inv
    · exact star_place wires U
    · change place wires U = star (place wires (star U))
      rw [← star_place wires (star U), star_star]
  | ctrlOracle inv wires =>
    cases inv
    · change place wires (controlledGate true (star U)) = star (place wires (controlledGate true U))
      rw [controlledGate_star]
      exact star_place wires (controlledGate true U)
    · change place wires (controlledGate true U) = star (place wires (controlledGate true (star U)))
      rw [controlledGate_star, star_place, star_star]

/-- `toPlacedGate` commutes with `mapWires`. -/
@[simp] theorem toPlacedGate_mapWires {m w w' : ℕ} (U : Gate m) (e : Fin w ↪ Fin w')
    (op : OracleOp m w) :
    (op.mapWires e).toPlacedGate U = (op.toPlacedGate U).mapWires e := by
  cases op with
  | elem g hg => rfl
  | oracle inv wires => cases inv <;> rfl
  | ctrlOracle inv wires => cases inv <;> rfl

end OracleOp

namespace OracleCircuit

/-- Compile an `OracleCircuit` with a concrete oracle `U : Gate m` to a `Cslib.Quantum.Circuit w`.
-/
noncomputable def toCircuit {m w : ℕ} (U : Gate m) (C : OracleCircuit m w) : Circuit w :=
  C.map (OracleOp.toPlacedGate U)

/-- Number of elementary (`≤ 2`-qubit) gates in an `OracleCircuit`. -/
def elemCount {m w : ℕ} (C : OracleCircuit m w) : ℕ :=
  C.countP fun | .elem _ _ => true | _ => false

/-- Number of direct oracle (`U` or `U†`) calls in an `OracleCircuit`. -/
def oracleCount {m w : ℕ} (C : OracleCircuit m w) : ℕ :=
  C.countP fun | .oracle _ _ => true | _ => false

/-- Number of controlled oracle (`ctrl-U` or `ctrl-U†`) calls in an `OracleCircuit`. -/
def ctrlOracleCount {m w : ℕ} (C : OracleCircuit m w) : ℕ :=
  C.countP fun | .ctrlOracle _ _ => true | _ => false

/-- Adjoint (reverse and invert every gate) of an `OracleCircuit`. -/
noncomputable def adjoint {m w : ℕ} (C : OracleCircuit m w) : OracleCircuit m w :=
  (C.map OracleOp.adjoint).reverse

/-- Remap all wires of an `OracleCircuit` along an embedding `e : Fin w ↪ Fin w'`. -/
def mapWires {m w w' : ℕ} (e : Fin w ↪ Fin w') (C : OracleCircuit m w) : OracleCircuit m w' :=
  C.map (OracleOp.mapWires e)

@[simp] theorem toCircuit_nil {m w : ℕ} (U : Gate m) :
    toCircuit U ([] : OracleCircuit m w) = [] := by rfl

@[simp] theorem toCircuit_cons {m w : ℕ} (U : Gate m) (op : OracleOp m w)
    (C : OracleCircuit m w) :
    toCircuit U (op :: C) = op.toPlacedGate U :: toCircuit U C := by rfl

@[simp] theorem toCircuit_append {m w : ℕ} (U : Gate m) (C D : OracleCircuit m w) :
    toCircuit U (C ++ D) = toCircuit U C ++ toCircuit U D :=
  List.map_append

@[simp] theorem toPlacedGate_elem {m w : ℕ} (U : Gate m) (g : PlacedGate w) (hg : g.arity ≤ 2) :
    (OracleOp.elem g hg).toPlacedGate U = g := by rfl

@[simp] theorem toPlacedGate_oracle_false {m w : ℕ} (U : Gate m) (wires : Fin m ↪ Fin w) :
    (OracleOp.oracle false wires).toPlacedGate U = ⟨m, U, wires⟩ := by rfl

@[simp] theorem toPlacedGate_oracle_true {m w : ℕ} (U : Gate m) (wires : Fin m ↪ Fin w) :
    (OracleOp.oracle true wires).toPlacedGate U = ⟨m, star U, wires⟩ := by rfl

@[simp] theorem toPlacedGate_ctrlOracle_false {m w : ℕ} (U : Gate m) (wires : Fin (m + 1) ↪ Fin w) :
    (OracleOp.ctrlOracle false wires).toPlacedGate U = ⟨m + 1, ctrl1Gate U, wires⟩ := by rfl

@[simp] theorem toPlacedGate_ctrlOracle_true {m w : ℕ} (U : Gate m) (wires : Fin (m + 1) ↪ Fin w) :
    (OracleOp.ctrlOracle true wires).toPlacedGate U = ⟨m + 1, ctrl1Gate (star U), wires⟩ := by rfl

@[simp] theorem elemCount_nil {m w : ℕ} : elemCount ([] : OracleCircuit m w) = 0 := by rfl

@[simp] theorem oracleCount_nil {m w : ℕ} : oracleCount ([] : OracleCircuit m w) = 0 := by rfl

@[simp] theorem ctrlOracleCount_nil {m w : ℕ} :
    ctrlOracleCount ([] : OracleCircuit m w) = 0 := by rfl

@[simp] theorem elemCount_cons_elem {m w : ℕ} (g : PlacedGate w) (hg : g.arity ≤ 2)
    (C : OracleCircuit m w) :
    elemCount (.elem g hg :: C) = elemCount C + 1 := by
  simp [elemCount]

@[simp] theorem elemCount_cons_oracle {m w : ℕ} (inv : Bool) (wires : Fin m ↪ Fin w)
    (C : OracleCircuit m w) :
    elemCount (.oracle inv wires :: C) = elemCount C := by
  simp [elemCount]

@[simp] theorem elemCount_cons_ctrlOracle {m w : ℕ} (inv : Bool) (wires : Fin (m + 1) ↪ Fin w)
    (C : OracleCircuit m w) :
    elemCount (.ctrlOracle inv wires :: C) = elemCount C := by
  simp [elemCount]

@[simp] theorem oracleCount_cons_elem {m w : ℕ} (g : PlacedGate w) (hg : g.arity ≤ 2)
    (C : OracleCircuit m w) :
    oracleCount (.elem g hg :: C) = oracleCount C := by
  simp [oracleCount]

@[simp] theorem oracleCount_cons_oracle {m w : ℕ} (inv : Bool) (wires : Fin m ↪ Fin w)
    (C : OracleCircuit m w) :
    oracleCount (.oracle inv wires :: C) = oracleCount C + 1 := by
  simp [oracleCount]

@[simp] theorem oracleCount_cons_ctrlOracle {m w : ℕ} (inv : Bool) (wires : Fin (m + 1) ↪ Fin w)
    (C : OracleCircuit m w) :
    oracleCount (.ctrlOracle inv wires :: C) = oracleCount C := by
  simp [oracleCount]

@[simp] theorem ctrlOracleCount_cons_elem {m w : ℕ} (g : PlacedGate w) (hg : g.arity ≤ 2)
    (C : OracleCircuit m w) :
    ctrlOracleCount (.elem g hg :: C) = ctrlOracleCount C := by
  simp [ctrlOracleCount]

@[simp] theorem ctrlOracleCount_cons_oracle {m w : ℕ} (inv : Bool) (wires : Fin m ↪ Fin w)
    (C : OracleCircuit m w) :
    ctrlOracleCount (.oracle inv wires :: C) = ctrlOracleCount C := by
  simp [ctrlOracleCount]

@[simp] theorem ctrlOracleCount_cons_ctrlOracle {m w : ℕ} (inv : Bool) (wires : Fin (m + 1) ↪ Fin w)
    (C : OracleCircuit m w) :
    ctrlOracleCount (.ctrlOracle inv wires :: C) = ctrlOracleCount C + 1 := by
  simp [ctrlOracleCount]

/-- Lift a pure elementary circuit (`∀ g ∈ C, g.arity ≤ 2`) into an `OracleCircuit m w`. -/
def ofElemCircuit {m w : ℕ} (C : Circuit w) (hC : ∀ g ∈ C, g.arity ≤ 2) : OracleCircuit m w :=
  C.attach.map fun ⟨g, hg⟩ ↦ .elem g (hC g hg)

@[simp] theorem toCircuit_ofElemCircuit {m w : ℕ} (U : Gate m) (C : Circuit w)
    (hC : ∀ g ∈ C, g.arity ≤ 2) :
    toCircuit U (ofElemCircuit (m := m) C hC) = C := by
  simp [toCircuit, ofElemCircuit, OracleOp.toPlacedGate]

@[simp] theorem elemCount_ofElemCircuit {m w : ℕ} (C : Circuit w) (hC : ∀ g ∈ C, g.arity ≤ 2) :
    elemCount (ofElemCircuit (m := m) C hC) = C.length := by
  simp [elemCount, ofElemCircuit, List.countP_map, Function.comp_def]

@[simp] theorem oracleCount_ofElemCircuit {m w : ℕ} (C : Circuit w) (hC : ∀ g ∈ C, g.arity ≤ 2) :
    oracleCount (ofElemCircuit (m := m) C hC) = 0 := by
  simp [oracleCount, ofElemCircuit, List.countP_map, Function.comp_def]

@[simp] theorem ctrlOracleCount_ofElemCircuit {m w : ℕ} (C : Circuit w)
    (hC : ∀ g ∈ C, g.arity ≤ 2) :
    ctrlOracleCount (ofElemCircuit (m := m) C hC) = 0 := by
  simp [ctrlOracleCount, ofElemCircuit, List.countP_map, Function.comp_def]

@[simp] theorem elemCount_append {m w : ℕ} (C D : OracleCircuit m w) :
    elemCount (C ++ D) = elemCount C + elemCount D :=
  List.countP_append

@[simp] theorem oracleCount_append {m w : ℕ} (C D : OracleCircuit m w) :
    oracleCount (C ++ D) = oracleCount C + oracleCount D :=
  List.countP_append

@[simp] theorem ctrlOracleCount_append {m w : ℕ} (C D : OracleCircuit m w) :
    ctrlOracleCount (C ++ D) = ctrlOracleCount C + ctrlOracleCount D :=
  List.countP_append

@[simp] theorem elemCount_mapWires {m w w' : ℕ} (e : Fin w ↪ Fin w') (C : OracleCircuit m w) :
    elemCount (mapWires e C) = elemCount C := by
  induction C with
  | nil => rfl
  | cons op C ih => cases op <;> simp [mapWires, elemCount, OracleOp.mapWires] at ih ⊢ <;> omega

@[simp] theorem oracleCount_mapWires {m w w' : ℕ} (e : Fin w ↪ Fin w') (C : OracleCircuit m w) :
    oracleCount (mapWires e C) = oracleCount C := by
  induction C with
  | nil => rfl
  | cons op C ih => cases op <;> simp [mapWires, oracleCount, OracleOp.mapWires] at ih ⊢ <;> omega

@[simp] theorem ctrlOracleCount_mapWires {m w w' : ℕ} (e : Fin w ↪ Fin w')
    (C : OracleCircuit m w) : ctrlOracleCount (mapWires e C) = ctrlOracleCount C := by
  induction C with
  | nil => rfl
  | cons op C ih =>
    cases op <;> simp [mapWires, ctrlOracleCount, OracleOp.mapWires] at ih ⊢ <;> omega

@[simp] theorem elemCount_adjoint {m w : ℕ} (C : OracleCircuit m w) :
    elemCount C.adjoint = elemCount C := by
  simp only [adjoint, elemCount, List.countP_reverse, List.countP_map]
  congr 1
  ext op
  cases op <;> rfl

@[simp] theorem oracleCount_adjoint {m w : ℕ} (C : OracleCircuit m w) :
    oracleCount C.adjoint = oracleCount C := by
  simp only [adjoint, oracleCount, List.countP_reverse, List.countP_map]
  congr 1
  ext op
  cases op <;> rfl

@[simp] theorem ctrlOracleCount_adjoint {m w : ℕ} (C : OracleCircuit m w) :
    ctrlOracleCount C.adjoint = ctrlOracleCount C := by
  simp only [adjoint, ctrlOracleCount, List.countP_reverse, List.countP_map]
  congr 1
  ext op
  cases op <;> rfl

/-- The unitary of `C.adjoint` equals the star (adjoint) of the unitary of `C`. -/
theorem matrix_toCircuit_adjoint {m w : ℕ} (U : Gate m) (C : OracleCircuit m w) :
    Circuit.matrix (toCircuit U (adjoint C)) = star (Circuit.matrix (toCircuit U C)) := by
  induction C with
  | nil =>
    simp [adjoint, toCircuit]
  | cons op C ih =>
    have hstep : toCircuit U (adjoint (op :: C)) =
        toCircuit U (adjoint C) ++ [op.adjoint.toPlacedGate U] := by
      simp [adjoint, toCircuit]
    rw [hstep, Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, ih,
      OracleOp.matrix_adjoint]
    simp [toCircuit, star_mul]

/-- `toCircuit` commutes with `mapWires`. -/
theorem toCircuit_mapWires {m w w' : ℕ} (U : Gate m) (e : Fin w ↪ Fin w')
    (C : OracleCircuit m w) :
    toCircuit U (mapWires e C) = Circuit.mapWires e (toCircuit U C) := by
  induction C with
  | nil => rfl
  | cons op C ih =>
    simp [toCircuit, mapWires, Circuit.mapWires, OracleOp.toPlacedGate_mapWires]

/-- Every gate in `toCircuit U C` lies in the gate set of elementary (`≤ 2`-qubit) gates together
with `U`, `U†`, `ctrl-U`, and `ctrl-U†`. -/
theorem isOver_toCircuit {m w : ℕ} (U : Gate m) (C : OracleCircuit m w) :
    Circuit.IsOver
      ({p | p.1 ≤ 2} ∪ {⟨m, U⟩, ⟨m, star U⟩, ⟨m + 1, ctrl1Gate U⟩, ⟨m + 1, ctrl1Gate (star U)⟩})
      (toCircuit U C) := by
  intro g hg
  obtain ⟨op, _, rfl⟩ := List.mem_map.mp hg
  cases op with
  | elem pg hpg => exact Or.inl hpg
  | oracle inv wires =>
    cases inv
    · exact Or.inr (by simp [OracleOp.toPlacedGate])
    · exact Or.inr (by simp [OracleOp.toPlacedGate])
  | ctrlOracle inv wires =>
    cases inv
    · exact Or.inr (by simp [OracleOp.toPlacedGate])
    · exact Or.inr (by simp [OracleOp.toPlacedGate])

end OracleCircuit

/-- A circuit `C` on `m + s` qubits cleanly implements the `m`-qubit unitary `V` with `s` clean
work ancillas if `C` acts as `V` on the first `m` qubits whenever the `s` work ancillas start in
`|0⟩^⊗s`, returning all work ancillas identically to `|0⟩^⊗s`. -/
def ImplementsWithAncillas {m s : ℕ} (C : Circuit (m + s)) (V : Gate m) : Prop :=
  ∀ ψ : Qubits m, C.eval (rightZeroAncState m s ψ) = rightZeroAncState m s (unitaryEquiv V ψ)

/-- The empty circuit cleanly implements the identity unitary. -/
theorem implementsWithAncillas_nil (m s : ℕ) :
    ImplementsWithAncillas ([] : Circuit (m + s)) (1 : Gate m) := by
  intro ψ
  simp

/-- Sequential composition of cleanly implemented unitaries. -/
theorem ImplementsWithAncillas.append {m s : ℕ} {C₁ C₂ : Circuit (m + s)} {V₁ V₂ : Gate m}
    (h₁ : ImplementsWithAncillas C₁ V₁) (h₂ : ImplementsWithAncillas C₂ V₂) :
    ImplementsWithAncillas (C₁ ++ C₂) (V₂ * V₁) := by
  intro ψ
  rw [Circuit.eval_append, h₁, h₂, unitaryEquiv_mul]

/-- Adjoint of a cleanly implemented unitary. -/
theorem ImplementsWithAncillas.adjoint {k m s : ℕ} {U : Gate k} {C : OracleCircuit k (m + s)}
    {V : Gate m} (h : ImplementsWithAncillas (OracleCircuit.toCircuit U C) V) :
    ImplementsWithAncillas (OracleCircuit.toCircuit U (OracleCircuit.adjoint C)) (star V) := by
  intro ψ
  have h1 := h (unitaryEquiv (star V) ψ)
  rw [← unitaryEquiv_mul, Unitary.mul_star_self, unitaryEquiv_one] at h1
  have h2 := congrArg (Circuit.eval (OracleCircuit.toCircuit U (OracleCircuit.adjoint C))) h1
  rw [← Circuit.eval_append] at h2
  have hmat : Circuit.matrix
      (OracleCircuit.toCircuit U C ++ OracleCircuit.toCircuit U (OracleCircuit.adjoint C)) = 1 := by
    rw [Circuit.matrix_append, OracleCircuit.matrix_toCircuit_adjoint, Unitary.star_mul_self]
  have heval : Circuit.eval
      (OracleCircuit.toCircuit U C ++ OracleCircuit.toCircuit U (OracleCircuit.adjoint C))
      (rightZeroAncState m s (unitaryEquiv (star V) ψ)) =
      rightZeroAncState m s (unitaryEquiv (star V) ψ) := by
    simp [Circuit.eval, hmat]
  exact h2.symm.trans heval

/-- To prove `ImplementsWithAncillas C V`, it suffices to check it on computational basis states
`ket x`. -/
theorem implementsWithAncillas_of_ket {m s : ℕ} {C : Circuit (m + s)} {V : Gate m}
    (hket : ∀ x : Fin m → Bool,
      C.eval (ket (rightZeroAncEmbed m s x)) =
        rightZeroAncState m s (unitaryEquiv V (ket x))) :
    ImplementsWithAncillas C V := by
  intro ψ
  rw [← sum_smul_ket ψ]
  have hlin1 : rightZeroAncState m s (∑ x : Fin m → Bool, ψ.ofLp x • ket x) =
      ∑ x : Fin m → Bool, ψ.ofLp x • ket (rightZeroAncEmbed m s x) := by
    calc rightZeroAncState m s (∑ x : Fin m → Bool, ψ.ofLp x • ket x)
        = rightZeroAncIsometry m s (∑ x : Fin m → Bool, ψ.ofLp x • ket x) := rfl
      _ = ∑ x : Fin m → Bool, rightZeroAncIsometry m s (ψ.ofLp x • ket x) := map_sum _ _ _
      _ = ∑ x : Fin m → Bool, ψ.ofLp x • ket (rightZeroAncEmbed m s x) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_smul, rightZeroAncIsometry_apply, rightZeroAncState_ket]
  have hlin2 : rightZeroAncState m s
      (unitaryEquiv V (∑ x : Fin m → Bool, ψ.ofLp x • ket x)) =
      ∑ x : Fin m → Bool, ψ.ofLp x • rightZeroAncState m s (unitaryEquiv V (ket x)) := by
    calc rightZeroAncState m s (unitaryEquiv V (∑ x : Fin m → Bool, ψ.ofLp x • ket x))
        = (rightZeroAncIsometry m s).comp (unitaryEquiv V).toLinearIsometry
            (∑ x : Fin m → Bool, ψ.ofLp x • ket x) := rfl
      _ = ∑ x : Fin m → Bool,
            (rightZeroAncIsometry m s).comp (unitaryEquiv V).toLinearIsometry
              (ψ.ofLp x • ket x) := map_sum _ _ _
      _ = ∑ x : Fin m → Bool, ψ.ofLp x • rightZeroAncState m s (unitaryEquiv V (ket x)) := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [map_smul]
          rfl
  rw [hlin1, map_sum, hlin2]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, hket]

/-- A circuit implementing `V` with `s` clean work ancillas also implements `V` with `s' ≥ s`
clean work ancillas by embedding the `m + s` wires at the front of `m + s'`. -/
theorem ImplementsWithAncillas.padAncillas {m s s' : ℕ} (hs : s ≤ s')
    {C : Circuit (m + s)} {V : Gate m} (h : ImplementsWithAncillas C V) :
    ImplementsWithAncillas
      (Circuit.mapWires (Fin.castLEEmb (Nat.add_le_add_left hs m)) C) V := by
  set e : Fin (m + s) ↪ Fin (m + s') := Fin.castLEEmb (Nat.add_le_add_left hs m)
  refine implementsWithAncillas_of_ket fun x ↦ ?_
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
  by_cases hagree : AgreeOff e y (rightZeroAncEmbed m s' x)
  · simp only [hagree, ↓reduceIte]
    have hxcomp : rightZeroAncEmbed m s' x ∘ e = rightZeroAncEmbed m s x := by
      ext i
      refine Fin.addCases ?_ ?_ i
      · intro r
        have h1 : e (Fin.castAdd s r) = Fin.castAdd s' r := Fin.ext rfl
        simp only [Function.comp_apply, h1, rightZeroAncEmbed, Fin.append_left]
      · intro r
        have h1 : e (Fin.natAdd m r) = Fin.natAdd m (Fin.castLE hs r) := Fin.ext rfl
        simp only [Function.comp_apply, h1, rightZeroAncEmbed, Fin.append_right, zeroBits]
    rw [hxcomp, ← Circuit.eval_ket_apply, ← rightZeroAncState_ket, h (ket x)]
    simp only [rightZeroAncState_apply]
    have htail : ∀ j : Fin s', s ≤ j.1 → y (Fin.natAdd m j) = false := by
      intro j hj
      have hnot : ∀ i : Fin (m + s), e i ≠ Fin.natAdd m j := by
        intro i hi
        have := congrArg Fin.val hi
        simp [e] at this
        omega
      have := hagree (Fin.natAdd m j) hnot
      simpa [rightZeroAncEmbed, Fin.append_right, zeroBits] using this
    by_cases hy2 : (splitBitsEquiv m s (y ∘ e)).2 = zeroBits s
    · have hy2' : (splitBitsEquiv m s' y).2 = zeroBits s' := by
        ext j
        by_cases hj : j.1 < s
        · have := congrFun hy2 ⟨j.1, hj⟩
          have h1 : e (Fin.natAdd m ⟨j.1, hj⟩) = Fin.natAdd m j := Fin.ext rfl
          change y (Fin.natAdd m j) = false
          rw [← h1]
          exact this
        · exact htail j (Nat.le_of_not_lt hj)
      have hy1_eq : (splitBitsEquiv m s (y ∘ e)).1 = (splitBitsEquiv m s' y).1 := by
        ext i
        have h1 : e (Fin.castAdd s i) = Fin.castAdd s' i := Fin.ext rfl
        simp [splitBitsEquiv, h1]
      simp [hy2, hy2', hy1_eq]
    · have hy2' : (splitBitsEquiv m s' y).2 ≠ zeroBits s' := by
        intro heq
        apply hy2
        ext j
        have := congrFun heq (Fin.castLE hs j)
        have h1 : e (Fin.natAdd m j) = Fin.natAdd m (Fin.castLE hs j) := Fin.ext rfl
        change y (e (Fin.natAdd m j)) = false
        rw [h1]
        exact this
      simp [hy2, hy2']
  · simp only [hagree, ↓reduceIte, rightZeroAncState_apply]
    have hne : (splitBitsEquiv m s' y).2 ≠ zeroBits s' := by
      intro heq
      apply hagree
      intro j hj
      have hjge : m + s ≤ j.1 := by
        by_contra hlt
        exact hj ⟨j.1, Nat.lt_of_not_le hlt⟩ (Fin.ext rfl)
      have hjm : j = Fin.natAdd m ⟨j.1 - m, by omega⟩ := Fin.ext (by simp; omega)
      rw [hjm]
      have h1 : y (Fin.natAdd m ⟨j.1 - m, by omega⟩) = false := congrFun heq ⟨j.1 - m, by omega⟩
      have h2 : rightZeroAncEmbed m s' x (Fin.natAdd m ⟨j.1 - m, by omega⟩) = false := by
        unfold rightZeroAncEmbed
        rw [Fin.append_right]
        rfl
      rw [h1, h2]
    simp [hne]

/-- Direct zero-ancilla implementation when a circuit's matrix equals `V`. -/
theorem implementsWithAncillas_zero {m : ℕ} {C : Circuit m} {V : Gate m}
    (h : C.matrix = V) : ImplementsWithAncillas (s := 0) C V := by
  intro ψ
  have hr : ∀ φ : Qubits m, rightZeroAncState m 0 φ = φ := by
    intro φ
    ext x
    have h2 : (splitBitsEquiv m 0 x).2 = zeroBits 0 := by ext i; exact Fin.elim0 i
    have h1 : (splitBitsEquiv m 0 x).1 = x := by ext i; rfl
    simp [rightZeroAncState_apply, h2, h1]
  rw [hr, hr]
  simp [Circuit.eval, h]

/-- Helper embedding lifting `k + s` wires into `m + s` wires via `e : Fin k ↪ Fin m` on the
first `k` wires and the identity on the `s` work ancillas. -/
def liftWorkAncEmb {k m s : ℕ} (e : Fin k ↪ Fin m) : Fin (k + s) ↪ Fin (m + s) where
  toFun := Fin.addCases (fun i ↦ Fin.castAdd s (e i)) (fun j ↦ Fin.natAdd m j)
  inj' a b hab := by
    revert hab
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) a
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun j₂ h ↦ ?_) b
      · simp only [Fin.addCases_left] at h
        exact congrArg (Fin.castAdd s) (e.injective (Fin.castAdd_injective m s h))
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
    · refine Fin.addCases (fun i₂ h ↦ ?_) (fun j₂ h ↦ ?_) b
      · simp only [Fin.addCases_left, Fin.addCases_right] at h
        have hv := congrArg Fin.val h
        simp only [Fin.val_castAdd, Fin.val_natAdd] at hv
        omega
      · simp only [Fin.addCases_right] at h
        exact congrArg (Fin.natAdd k) (Fin.natAdd_injective s m h)

/-- Evaluation of `liftWorkAncEmb` on a system wire. -/
@[simp] theorem liftWorkAncEmb_castAdd {k m s : ℕ} (e : Fin k ↪ Fin m) (i : Fin k) :
    liftWorkAncEmb (s := s) e (Fin.castAdd s i) = Fin.castAdd s (e i) := by
  change Fin.addCases (motive := fun _ ↦ Fin (m + s))
    (fun i ↦ Fin.castAdd s (e i)) (fun j ↦ Fin.natAdd m j) (Fin.castAdd s i) = _
  exact Fin.addCases_left i

/-- Evaluation of `liftWorkAncEmb` on a work-ancilla wire. -/
@[simp] theorem liftWorkAncEmb_natAdd {k m s : ℕ} (e : Fin k ↪ Fin m) (j : Fin s) :
    liftWorkAncEmb (s := s) e (Fin.natAdd k j) = Fin.natAdd m j := by
  change Fin.addCases (motive := fun _ ↦ Fin (m + s))
    (fun i ↦ Fin.castAdd s (e i)) (fun j ↦ Fin.natAdd m j) (Fin.natAdd k j) = _
  exact Fin.addCases_right j

/-- Placing a unitary `V` on wires `e : Fin k ↪ Fin m` is cleanly implemented by lifting a
circuit `C` that implements `V` with `s` clean work ancillas. -/
theorem ImplementsWithAncillas.placeLift {k m s : ℕ} (e : Fin k ↪ Fin m)
    {C : Circuit (k + s)} {V : Gate k} (h : ImplementsWithAncillas C V) :
    ImplementsWithAncillas (Circuit.mapWires (liftWorkAncEmb e) C) (place e V) := by
  set liftEmb := liftWorkAncEmb (s := s) e
  refine implementsWithAncillas_of_ket fun x ↦ ?_
  ext y
  rw [Circuit.eval_ket_apply, Circuit.matrix_mapWires]
  have hcomp_x : rightZeroAncEmbed m s x ∘ liftEmb = rightZeroAncEmbed k s (x ∘ e) := by
    ext i
    refine Fin.addCases ?_ ?_ i
    · intro r
      simp [liftEmb, rightZeroAncEmbed, Fin.append_left]
    · intro r
      simp [liftEmb, rightZeroAncEmbed, Fin.append_right]
  have hagree_iff : AgreeOff liftEmb y (rightZeroAncEmbed m s x) ↔
      ∀ j : Fin m, (¬∃ i : Fin k, e i = j) → y (Fin.castAdd s j) = x j := by
    constructor
    · intro hag j hj
      have hnot : ∀ r : Fin (k + s), liftEmb r ≠ Fin.castAdd s j := by
        intro r hr
        revert hr
        refine Fin.addCases (fun i hr ↦ ?_) (fun t hr ↦ ?_) r
        · simp only [liftEmb, liftWorkAncEmb_castAdd] at hr
          exact hj ⟨i, Fin.castAdd_injective m s hr⟩
        · simp only [liftEmb, liftWorkAncEmb_natAdd] at hr
          have hv := congrArg Fin.val hr
          simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
          omega
      simpa [rightZeroAncEmbed, Fin.append_left] using hag (Fin.castAdd s j) hnot
    · intro hrest j hj
      revert hj
      refine Fin.addCases (fun r hr ↦ ?_) (fun t ht ↦ ?_) j
      · have hnot : ¬∃ i : Fin k, e i = r := by
          rintro ⟨i, rfl⟩
          exact hr (Fin.castAdd s i) (liftWorkAncEmb_castAdd e i)
        simpa [rightZeroAncEmbed, Fin.append_left] using hrest r hnot
      · exfalso
        exact ht (Fin.natAdd k t) (liftWorkAncEmb_natAdd e t)
  by_cases hagree : AgreeOff liftEmb y (rightZeroAncEmbed m s x)
  · simp only [hagree, ↓reduceIte]
    rw [hcomp_x, ← Circuit.eval_ket_apply, ← rightZeroAncState_ket, h (ket (x ∘ e))]
    simp only [rightZeroAncState_apply, unitaryEquiv_apply, mulVec, dotProduct, ket_apply,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      place_apply]
    have hy2_eq : (splitBitsEquiv k s (y ∘ liftEmb)).2 = (splitBitsEquiv m s y).2 := by
      ext j; simp [splitBitsEquiv, liftEmb]
    have hy1_eq : (splitBitsEquiv k s (y ∘ liftEmb)).1 = (splitBitsEquiv m s y).1 ∘ e := by
      ext i; simp [splitBitsEquiv, liftEmb]
    rw [hy2_eq, hy1_eq]
    split_ifs with hy2 hrest
    · rfl
    · exact absurd (hagree_iff.mp hagree) hrest
    · rfl
  · simp only [hagree, ↓reduceIte, rightZeroAncState_apply, unitaryEquiv_apply, mulVec,
      dotProduct, ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      place_apply]
    have hnotrest : ¬∀ j : Fin m, (¬∃ i : Fin k, e i = j) →
        (splitBitsEquiv m s y).1 j = x j := hagree_iff.not.mp hagree
    split_ifs <;> simp_all

end Papers.arxiv_2107_10764
