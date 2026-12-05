module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.Spark
public import Papers.arxiv_2104_11396.Gates

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Fourier Transform Circuit and Exact Rank-1 Basis Simulation

This module formalizes Section 5.1 (`qft.tex`) of `arXiv:2104.11396v1`
under standard Lean axioms: MSB-first binary indexing (`bitVecToNat`, `bitVecEquivFin`), the
$n$-qubit QFT isometry `qftLinearIsometry` built from the shared normalized unitary DFT matrix
`Matrix.dftMatrix` (`PaperLib.LinearAlgebra.Matrix.Spark`) and its Coppersmith product
formula, the elementary QFT and $\mathrm{QFT}^{-1}$ gate sequences (`qftGateList`,
`invQftGateList`), exact gate-count identities and the `qft.tex:34` gate-count counterexample
witness, circuit correctness, Theorem 5.1 (`cpRank_qftCircuit_ket_eq_one`), and its $l$-sparse
and inverse-QFT extensions.

## Main declarations

- `Papers.arxiv_2104_11396.bitVecToNat`, `Papers.arxiv_2104_11396.bitVecEquivFin`,
  `Papers.arxiv_2104_11396.qftLinearIsometry`, `Papers.arxiv_2104_11396.qftGateList`,
  `Papers.arxiv_2104_11396.invQftGateList`,
  `Papers.arxiv_2104_11396.qftSwapGates_length`,
  `Papers.arxiv_2104_11396.sum_qftStagePhaseGates_length`,
  `Papers.arxiv_2104_11396.qftPreSwapGates_length`,
  `Papers.arxiv_2104_11396.qftGateList_length`,
  `Papers.arxiv_2104_11396.qft_qfttex_gateCount_witness`,
  `Papers.arxiv_2104_11396.qftCircuit_output_eq`,
  `Papers.arxiv_2104_11396.cpRank_qftCircuit_ket_eq_one`,
  `Papers.arxiv_2104_11396.cpRank_invQftCircuit_of_output_sum_ket_le`.

## Source correspondence

- `qft.tex` (`\label{subsec:qft}`, eq.
  `\label{dftmat}`): reuses shared `Matrix.dftMatrix` (for eq.
  `\label{dftmat}`), together with `bitVecToNat`, `bitVecEquivFin`, `qftLinearIsometry`,
  `qftLinearIsometry_ket`, `qftGateList`, `qftSwapGates_length`, `sum_qftStagePhaseGates_length`,
  `qftPreSwapGates_length`, `qftGateList_length`, `qft_qfttex_gateCount_witness`,
  `qftCircuit_output_eq`, `cpRank_qftCircuit_ket_eq_one`, `cpRank_qftCircuit_sum_ket_le`,
  `invQftGateList`, `invQftCircuit_eq_qftCircuit_rev`, `cpRank_invQftCircuit_of_output_ket_eq_one`.

## Formalization Notes

- **`qft.tex:34` (`arXiv:2104.11396v1`, QFT gate counts)**: The text states that an $n$-qubit QFT
  circuit consists of $n$ 1-qubit Hadamard gates, $\lfloor N/2 \rfloor$ SWAP gates (with
  $N = 2^n$), and $n - 1$ controlled unitary ($R_i$) gates. In fact, the circuit in
  `\label{fig:qft_circuit}` uses $\lfloor n/2 \rfloor$ SWAP gates (`qftSwapGates_length`) and
  $n(n - 1)/2$ controlled-$R_i$ gates (`sum_qftStagePhaseGates_length`). At $n = 3$,
  `qft_qfttex_gateCount_witness` proves `(qftSwapGates 3).length = 1 ≠ 2 ^ 3 / 2` and
  `∑ i : Fin 3, (qftStagePhaseGates 3 i).length = 3 ≠ 3 - 1`.
-/

public section

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix TensorProduct

/-! ### 1. MSB-first binary indexing and discrete Fourier transform matrix -/

/-- Most-significant-bit-first natural-number value $\sum_{i=0}^{n-1} x_i 2^{n-1-i}$ of an $n$-bit
register $x : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def bitVecToNat {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, (if x i then 1 else 0) * 2 ^ (n - 1 - i.1)
theorem bitVecToNat_def {n : ℕ} (x : Fin n → Bool) :
    bitVecToNat x = ∑ i : Fin n, (if x i then 1 else 0) * 2 ^ (n - 1 - i.1) := by rw [bitVecToNat]
@[simp] theorem bitVecToNat_false (n : ℕ) : bitVecToNat (fun _ : Fin n ↦ false) = 0 := by
  simp [bitVecToNat_def]

/-- Splitting off the least-significant bit `Fin.last n` from `bitVecToNat`. -/
theorem bitVecToNat_castSucc_last {n : ℕ} (x : Fin (n + 1) → Bool) :
    bitVecToNat x = 2 * bitVecToNat (x ∘ Fin.castSucc) + if x (Fin.last n) then 1 else 0 := by
  rw [bitVecToNat_def, Fin.sum_univ_castSucc, bitVecToNat_def, Finset.mul_sum,
    show n + 1 - 1 - (Fin.last n).1 = 0 by simp, pow_zero, mul_one]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [show n + 1 - 1 - (Fin.castSucc i).1 = (n - 1 - i.1) + 1 by simp; omega, pow_succ,
    Function.comp_apply]; ring

/-- Upper bound `bitVecToNat x < 2 ^ n` for every $n$-bit string. -/
theorem bitVecToNat_lt {n : ℕ} (x : Fin n → Bool) : bitVecToNat x < 2 ^ n := by
  induction n with
  | zero => simp [bitVecToNat_def]
  | succ n ih =>
    rw [bitVecToNat_castSucc_last, pow_succ]
    have := ih (x ∘ Fin.castSucc); cases x (Fin.last n) <;> simp <;> omega

private lemma bitVecToNat_injective : ∀ {n : ℕ}, Function.Injective (@bitVecToNat n)
  | 0, x, y, _ => Subsingleton.elim x y
  | n + 1, x, y, h => by
    rw [bitVecToNat_castSucc_last x, bitVecToNat_castSucc_last y] at h
    have hlast : x (Fin.last n) = y (Fin.last n) := by
      cases hx : x (Fin.last n) <;> cases hy : y (Fin.last n) <;> simp_all <;> omega
    have hinit : x ∘ Fin.castSucc = y ∘ Fin.castSucc :=
      bitVecToNat_injective (by rw [hlast] at h; omega)
    ext i; exact Fin.lastCases hlast (congr_fun hinit) i

/-- Bijection between `Fin n → Bool` and `Fin (2 ^ n)` under MSB-first binary encoding. -/
noncomputable def bitVecEquivFin (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) :=
  Equiv.ofBijective (fun x ↦ ⟨bitVecToNat x, bitVecToNat_lt x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ bitVecToNat_injective (congr_arg Fin.val h), by simp⟩)
@[simp, grind =] theorem bitVecEquivFin_val (n : ℕ) (x : Fin n → Bool) :
    (bitVecEquivFin n x).1 = bitVecToNat x := by rw [bitVecEquivFin]; rfl
@[simp] theorem bitVecToNat_bitVecEquivFin_symm (n : ℕ) (k : Fin (2 ^ n)) :
    bitVecToNat ((bitVecEquivFin n).symm k) = k.1 :=
  congr_arg Fin.val ((bitVecEquivFin n).apply_symm_apply k)

private noncomputable def qftMatrixMap {n : ℕ} (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 fun x ↦
    ∑ y : Fin n → Bool, M (bitVecEquivFin n x) (bitVecEquivFin n y) * ψ.ofLp y
  map_add' ψ φ := by ext x; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ψ := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma qftMatrixMap_comp {n : ℕ} (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ : QubitSpace n) : qftMatrixMap A (qftMatrixMap B ψ) = qftMatrixMap (A * B) ψ := by
  ext x; simp only [qftMatrixMap, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
  calc _ = ∑ y : Fin n → Bool, ∑ z : Fin n → Bool, A (bitVecEquivFin n x) (bitVecEquivFin n y) *
          B (bitVecEquivFin n y) (bitVecEquivFin n z) * ψ.ofLp z :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ z : Fin n → Bool, ∑ y : Fin n → Bool, _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
        rw [← Finset.sum_mul, Matrix.mul_apply, ← (bitVecEquivFin n).sum_comp]
private lemma qftMatrixMap_one (n : ℕ) (ψ : QubitSpace n) :
    qftMatrixMap (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) ψ = ψ := by
  ext x; simp [qftMatrixMap, Matrix.one_apply, (bitVecEquivFin n).injective.eq_iff]
private lemma inner_qftMatrixMap_left {n : ℕ} (A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (ψ φ : QubitSpace n) : ⟪qftMatrixMap A ψ, φ⟫_ℂ = ⟪ψ, qftMatrixMap Aᴴ φ⟫_ℂ := by
  simp only [qftMatrixMap, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, RCLike.inner_apply,
    Matrix.conjTranspose_apply, Complex.star_def, map_sum, map_mul]
  calc _ = ∑ x : Fin n → Bool, ∑ y : Fin n → Bool,
          φ.ofLp x * (starRingEnd ℂ (A (bitVecEquivFin n x) (bitVecEquivFin n y)) *
            starRingEnd ℂ (ψ.ofLp y)) := Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
    _ = ∑ y : Fin n → Bool, ∑ x : Fin n → Bool, _ := Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma dftMatrix_conjTranspose_mul_twoPow (n : ℕ) :
    (Matrix.dftMatrix (2 ^ n))ᴴ * Matrix.dftMatrix (2 ^ n) = 1 :=
  have : NeZero (2 ^ n) := ⟨pow_ne_zero n two_ne_zero⟩
  Matrix.dftMatrix_conjTranspose_mul_self (2 ^ n)

private lemma dftMatrix_mul_conjTranspose_twoPow (n : ℕ) :
    Matrix.dftMatrix (2 ^ n) * (Matrix.dftMatrix (2 ^ n))ᴴ = 1 :=
  mul_eq_one_comm.mpr (dftMatrix_conjTranspose_mul_twoPow n)

/-- Unitary $n$-qubit Quantum Fourier Transform `QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n` acting on
computational basis coordinates via `Matrix.dftMatrix (2 ^ n)` along `bitVecEquivFin n`. -/
noncomputable def qftLinearIsometry (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (qftMatrixMap (Matrix.dftMatrix (2 ^ n)))
      (qftMatrixMap (Matrix.dftMatrix (2 ^ n))ᴴ)
      (LinearMap.ext fun ψ ↦ by
        change qftMatrixMap _ (qftMatrixMap _ ψ) = ψ
        rw [qftMatrixMap_comp, dftMatrix_mul_conjTranspose_twoPow, qftMatrixMap_one])
      (LinearMap.ext fun ψ ↦ by
        change qftMatrixMap _ (qftMatrixMap _ ψ) = ψ
        rw [qftMatrixMap_comp, dftMatrix_conjTranspose_mul_twoPow, qftMatrixMap_one]))
    fun ψ φ ↦ by
      change ⟪qftMatrixMap (Matrix.dftMatrix (2 ^ n)) ψ,
        qftMatrixMap (Matrix.dftMatrix (2 ^ n)) φ⟫_ℂ = ⟪ψ, φ⟫_ℂ
      rw [inner_qftMatrixMap_left, qftMatrixMap_comp, dftMatrix_conjTranspose_mul_twoPow,
        qftMatrixMap_one]
@[simp, grind =] theorem qftLinearIsometry_apply (n : ℕ) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (qftLinearIsometry n ψ).ofLp x =
      ∑ y : Fin n → Bool,
        Matrix.dftMatrix (2 ^ n) (bitVecEquivFin n x) (bitVecEquivFin n y) * ψ.ofLp y :=
  by rw [qftLinearIsometry]; rfl
@[simp, grind =] theorem qftLinearIsometry_symm_apply (n : ℕ) (ψ : QubitSpace n)
    (x : Fin n → Bool) : ((qftLinearIsometry n).symm ψ).ofLp x =
      ∑ y : Fin n → Bool,
        (Matrix.dftMatrix (2 ^ n))ᴴ (bitVecEquivFin n x) (bitVecEquivFin n y) * ψ.ofLp y := by
  rw [qftLinearIsometry]; rfl
private lemma sqrt_two_pow_eq (n : ℕ) : Real.sqrt ((2 ^ n : ℕ) : ℝ) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_mul, Real.sqrt_mul (by positivity), ih, Nat.cast_ofNat, pow_succ]

/-- Coppersmith rank-$1$ tensor product formula for `qftLinearIsometry n` on `ket x`. -/
theorem qftLinearIsometry_ket (n : ℕ) (x : Fin n → Bool) :
    qftLinearIsometry n (ket x) = pureQubitState fun i b ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
      if b then Complex.exp (-((2 * Real.pi * (bitVecToNat x : ℝ) /
        (2 ^ (i.1 + 1) : ℝ) : ℝ) : ℂ) * Complex.I) else 1 := by
  ext y; rw [qftLinearIsometry_apply, pureQubitState_apply, Finset.prod_mul_distrib]
  simp only [ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Matrix.dftMatrix_apply, bitVecEquivFin_val]
  rw [show (∏ _i : Fin n, (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ((Real.sqrt (2 ^ n : ℕ) : ℂ)⁻¹) by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact_mod_cast (by rw [sqrt_two_pow_eq, inv_pow] :
      ((Real.sqrt 2)⁻¹) ^ n = (Real.sqrt ((2 ^ n : ℕ) : ℝ))⁻¹)]
  simp_rw [show ∀ (b : Bool) (z : ℂ), (if b then Complex.exp z else 1) =
    Complex.exp ((if b then (1 : ℂ) else 0) * z) from fun b _ ↦ by cases b <;> simp]
  rw [← Complex.exp_sum]; congr 2
  have hreal : (∑ i : Fin n, (if y i then (1 : ℝ) else 0) *
      (2 * Real.pi * (bitVecToNat x : ℝ) / (2 ^ (i.1 + 1) : ℝ))) =
      2 * Real.pi * ((bitVecToNat y * bitVecToNat x : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ) := by
    rw [Nat.cast_mul]
    conv_rhs => rw [bitVecToNat_def, Nat.cast_sum, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ (n - 1 - i.1) * (2 : ℝ) ^ (i.1 + 1) by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← pow_add]
        exact congr_arg ((2 : ℝ) ^ ·) (by have := i.2; omega),
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    cases y i
    · simp
    · simp; field_simp [show ((2 : ℝ) ^ (i.1 + 1)) ≠ 0 by positivity]
  have hC := congr_arg (fun r : ℝ ↦ -(r : ℂ) * Complex.I) hreal
  push_cast at hC ⊢
  rw [show (-2 * ↑Real.pi * Complex.I * ↑(bitVecToNat y) * ↑(bitVecToNat x) / 2 ^ n : ℂ) =
      -(2 * ↑Real.pi * (↑(bitVecToNat y) * ↑(bitVecToNat x)) / 2 ^ n) * Complex.I by ring, ← hC]
  simp only [Finset.sum_mul, neg_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases y i <;> simp

/-! ### 2. Explicit gate-by-gate QFT circuit and unitary prefix/reversal API -/

private lemma controlledGate_eq_multiControlledGate {n : ℕ} (c t : Fin n)
    (U : Matrix Bool Bool ℂ) : controlledGate c t U = multiControlledGate [(c, true)] t U := by
  ext ψ x; rw [controlledGate_eq_proj_sum]
  simp only [LinearMap.add_apply, LinearMap.comp_apply, PiLp.add_apply, singleQubitGate_apply,
    projBitMat_apply, Fintype.sum_bool, multiControlledGate_apply, List.all_cons, List.all_nil,
    Bool.and_true]
  cases hc : x c
  · simp [show Function.update x c false = x from funext fun j ↦ by
      by_cases hj : j = c <;> simp [hj, hc]]
  · simp [show Function.update x c true = x from funext fun j ↦ by
      by_cases hj : j = c <;> simp [hj, hc]]
@[simp, grind =] theorem controlledGate_apply {n : ℕ} (c t : Fin n) (U : Matrix Bool Bool ℂ)
    (ψ : QubitSpace n) (x : Fin n → Bool) : (controlledGate c t U ψ).ofLp x =
      if x c then ∑ b : Bool, U (x t) b * ψ.ofLp (Function.update x t b) else ψ.ofLp x := by
  rw [controlledGate_eq_multiControlledGate]; simp
private lemma controlledGate_comp_same {n : ℕ} {c t : Fin n} (hct : c ≠ t)
    (U V : Matrix Bool Bool ℂ) (ψ : QubitSpace n) :
    controlledGate c t U (controlledGate c t V ψ) = controlledGate c t (U * V) ψ := by
  rw [controlledGate_eq_multiControlledGate, controlledGate_eq_multiControlledGate,
    controlledGate_eq_multiControlledGate, multiControlledGate_comp_same _ t (by simp [hct])]

/-- Bundled unitary `LinearIsometryEquiv` on `QubitSpace n` for `controlledGate c t U` when
$c \ne t$ and $U^{\mathrm{H}} U = I_2$. -/
noncomputable def controlledGateUnitary {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (controlledGate c t U) (controlledGate c t Uᴴ)
      (LinearMap.ext fun ψ ↦ by
        change controlledGate c t U (controlledGate c t Uᴴ ψ) = ψ
        rw [controlledGate_comp_same hct, mul_eq_one_comm.mpr hU,
          controlledGate_eq_multiControlledGate, multiControlledGate_one]; rfl)
      (LinearMap.ext fun ψ ↦ by
        change controlledGate c t Uᴴ (controlledGate c t U ψ) = ψ
        rw [controlledGate_comp_same hct, hU, controlledGate_eq_multiControlledGate,
          multiControlledGate_one]; rfl))
    fun ψ φ ↦ by
      change ⟪controlledGate c t U ψ, controlledGate c t U φ⟫_ℂ = ⟪ψ, φ⟫_ℂ
      rw [controlledGate_eq_multiControlledGate,
        inner_multiControlledGate_of_unitary _ t (by simp [hct]) hU]
@[simp] theorem controlledGateUnitary_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (ψ : QubitSpace n) :
    controlledGateUnitary c t hct U hU ψ = controlledGate c t U ψ := by
  rw [controlledGateUnitary]; rfl
@[simp] theorem controlledGateUnitary_symm_apply {n : ℕ} (c t : Fin n) (hct : c ≠ t)
    (U : Matrix Bool Bool ℂ) (hU : Uᴴ * U = 1) (ψ : QubitSpace n) :
    (controlledGateUnitary c t hct U hU).symm ψ = controlledGate c t Uᴴ ψ := by
  rw [controlledGateUnitary]; rfl

/-- Bundled unitary prefix $U^{(k)} \cdots U^{(1)}$ of the first $k$ gates in a unitary gate list
on `QubitSpace n`. -/
noncomputable def circuitUnitaryPrefix {n : ℕ}
    (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (k : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n :=
  (L.take k).foldl LinearIsometryEquiv.trans (.refl ℂ (QubitSpace n))
private lemma foldl_trans_apply {n : ℕ} :
    ∀ (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (e : QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)
      (ψ : QubitSpace n), (L.foldl LinearIsometryEquiv.trans e) ψ =
        (L.foldl LinearIsometryEquiv.trans (.refl ℂ (QubitSpace n))) (e ψ)
  | [], _, _ => rfl
  | g :: L, e, ψ => by
    simp only [List.foldl_cons]; rw [foldl_trans_apply L (e.trans g),
      foldl_trans_apply L ((LinearIsometryEquiv.refl ℂ (QubitSpace n)).trans g)]; rfl
@[simp] theorem circuitUnitaryPrefix_zero {n : ℕ} (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) :
    circuitUnitaryPrefix L 0 = .refl ℂ (QubitSpace n) := by rw [circuitUnitaryPrefix]; rfl
theorem circuitUnitaryPrefix_succ {n : ℕ} (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n))
    {k : ℕ} (hk : k < L.length) (ψ : QubitSpace n) :
    circuitUnitaryPrefix L (k + 1) ψ = L[k] (circuitUnitaryPrefix L k ψ) := by
  rw [circuitUnitaryPrefix, circuitUnitaryPrefix, List.take_add_one, List.getElem?_eq_getElem hk,
    Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]; rfl

/-- Evaluating `circuitEvolution` on a unitary gate list agrees at every layer $k \le D$ with
`circuitUnitaryPrefix`. -/
theorem circuitEvolution_eq_unitaryPrefix {n : ℕ} (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n))
    (ψ₀ : QubitSpace n) (k : ℕ) (hk : k ≤ L.length) :
    circuitEvolution L.length (fun m ↦ ⇑L[m]) ψ₀ k hk = circuitUnitaryPrefix L k ψ₀ := by
  induction k with
  | zero => simp
  | succ k ih => rw [circuitEvolution_succ, ih (Nat.le_of_succ_le hk),
      circuitUnitaryPrefix_succ L (Nat.lt_of_succ_le hk)]; rfl

/-- Prefix evolution on `L₁ ++ L₂` for $k \le L_1.\mathrm{length}$ depends only on `L₁`. -/
theorem circuitUnitaryPrefix_append_left {n : ℕ}
    (L₁ L₂ : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) {k : ℕ} (hk : k ≤ L₁.length) :
    circuitUnitaryPrefix (L₁ ++ L₂) k = circuitUnitaryPrefix L₁ k := by
  simp [circuitUnitaryPrefix, List.take_append_of_le_length hk]

/-- Suffix evolution on `L₁ ++ L₂` at step `L₁.length + k` continues from the output of `L₁`. -/
theorem circuitUnitaryPrefix_append_add {n : ℕ}
    (L₁ L₂ : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (k : ℕ) (ψ : QubitSpace n) :
    circuitUnitaryPrefix (L₁ ++ L₂) (L₁.length + k) ψ =
      circuitUnitaryPrefix L₂ k (circuitUnitaryPrefix L₁ L₁.length ψ) := by
  simp only [circuitUnitaryPrefix, List.take_append, Nat.add_sub_cancel_left,
    List.take_of_length_le (Nat.le_add_right L₁.length k), List.foldl_append, List.take_length]
  exact foldl_trans_apply (L₂.take k) _ ψ
/-- If a predicate holds along both `L₁` starting from `ψ₀` and `L₂` starting from the output of
`L₁`, it holds at every prefix of `L₁ ++ L₂`. -/
theorem circuitUnitaryPrefix_append_forall {n : ℕ}
    (L₁ L₂ : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (ψ₀ : QubitSpace n) (P : QubitSpace n → Prop)
    (h₁ : ∀ k ≤ L₁.length, P (circuitUnitaryPrefix L₁ k ψ₀))
    (h₂ : ∀ k ≤ L₂.length, P (circuitUnitaryPrefix L₂ k (circuitUnitaryPrefix L₁ L₁.length ψ₀)))
    {k : ℕ} (hk : k ≤ (L₁ ++ L₂).length) : P (circuitUnitaryPrefix (L₁ ++ L₂) k ψ₀) := by
  by_cases hk₁ : k ≤ L₁.length
  · rw [circuitUnitaryPrefix_append_left L₁ L₂ hk₁]; exact h₁ k hk₁
  · rw [show k = L₁.length + (k - L₁.length) by omega, circuitUnitaryPrefix_append_add]
    exact h₂ (k - L₁.length) (by simp at hk; omega)

/-- Reversing a unitary gate list and inverting each gate reverses the intermediate states. -/
theorem circuitUnitaryPrefix_reverse_symm {n : ℕ}
    (L : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n)) (ψ₀ : QubitSpace n) {k : ℕ} (hk : k ≤ L.length) :
    circuitUnitaryPrefix (L.reverse.map LinearIsometryEquiv.symm) k
        (circuitUnitaryPrefix L L.length ψ₀) = circuitUnitaryPrefix L (L.length - k) ψ₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt_rev : k < (L.reverse.map LinearIsometryEquiv.symm).length := by simp; omega
    have hlt_sub : L.length - 1 - k < L.length := by omega
    rw [circuitUnitaryPrefix_succ _ hlt_rev, ih (Nat.le_of_succ_le hk),
      show L.length - k = (L.length - 1 - k) + 1 by omega, circuitUnitaryPrefix_succ L hlt_sub,
      show (L.reverse.map LinearIsometryEquiv.symm)[k] = (L[L.length - 1 - k]).symm by
        simp [List.getElem_reverse],
      LinearIsometryEquiv.symm_apply_apply, show L.length - 1 - k = L.length - (k + 1) by omega]

/-- Index distinctness for QFT stage controlled-phase gates: $i + 1 + d \ne i$. -/
theorem fin_stage_ne {n : ℕ} (i : Fin n) (d : ℕ) (hd : i.1 + 1 + d < n) :
    (⟨i.1 + 1 + d, hd⟩ : Fin n) ≠ i := fun h ↦ by have := congr_arg Fin.val h; dsimp at this; omega
/-- Unitarity $(R_k)^{\mathrm{H}} R_k = I_2$ of the phase gate `phaseGateMat k`. -/
theorem phaseGateMat_unitary (k : ℕ) : (phaseGateMat k)ᴴ * phaseGateMat k = 1 := by
  ext b₁ b₂
  simpa [Matrix.mul_apply] using congr_fun (congr_fun (conjTranspose_phaseGateMat_mul_self k) b₁) b₂

/-- Controlled-phase gates of stage `i` in the $n$-qubit QFT circuit. -/
noncomputable def qftStagePhaseGates (n : ℕ) (i : Fin n) :
    List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  List.map (fun d : Fin (n - (i.1 + 1)) ↦
    let hd : i.1 + 1 + d.1 < n := by have := i.2; have := d.2; omega
    controlledGateUnitary ⟨i.1 + 1 + d.1, hd⟩ i (fin_stage_ne i d.1 hd)
      (phaseGateMat ((i.1 + 1 + d.1) - i.1 + 1))
      (phaseGateMat_unitary ((i.1 + 1 + d.1) - i.1 + 1))) (List.finRange (n - (i.1 + 1)))
theorem qftStagePhaseGates_def (n : ℕ) (i : Fin n) :
    qftStagePhaseGates n i = List.map (fun d : Fin (n - (i.1 + 1)) ↦
      let hd : i.1 + 1 + d.1 < n := by have := i.2; have := d.2; omega
      controlledGateUnitary ⟨i.1 + 1 + d.1, hd⟩ i (fin_stage_ne i d.1 hd)
        (phaseGateMat ((i.1 + 1 + d.1) - i.1 + 1))
        (phaseGateMat_unitary ((i.1 + 1 + d.1) - i.1 + 1))) (List.finRange (n - (i.1 + 1))) := by
  rw [qftStagePhaseGates]
/-- Full gate list for stage `i` of the QFT circuit. -/
noncomputable def qftStageGates (n : ℕ) (i : Fin n) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  singleQubitUnitary i hadamardMat conjTranspose_hadamardMat_mul_self :: qftStagePhaseGates n i
theorem qftStageGates_def (n : ℕ) (i : Fin n) :
    qftStageGates n i =
      singleQubitUnitary i hadamardMat conjTranspose_hadamardMat_mul_self ::
        qftStagePhaseGates n i := by
  rw [qftStageGates]
/-- Concatenation of all $n$ Hadamard-and-controlled-phase stages before wire reversal. -/
noncomputable def qftPreSwapGates (n : ℕ) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  (List.finRange n).flatMap (qftStageGates n)
theorem qftPreSwapGates_def (n : ℕ) :
    qftPreSwapGates n = (List.finRange n).flatMap (qftStageGates n) := by
  rw [qftPreSwapGates]
/-- Final $\lfloor n / 2 \rfloor$ wire-reversal `SWAP` gates of the $n$-qubit QFT circuit. -/
noncomputable def qftSwapGates (n : ℕ) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  List.map (fun k : Fin (n / 2) ↦
    swapQubits ⟨k.1, by have := k.2; omega⟩ ⟨n - 1 - k.1, by have := k.2; omega⟩)
    (List.finRange (n / 2))
theorem qftSwapGates_def (n : ℕ) :
    qftSwapGates n = List.map (fun k : Fin (n / 2) ↦
      swapQubits ⟨k.1, by have := k.2; omega⟩ ⟨n - 1 - k.1, by have := k.2; omega⟩)
      (List.finRange (n / 2)) := by
  rw [qftSwapGates]
/-- Complete elementary gate list of the $n$-qubit QFT circuit. -/
noncomputable def qftGateList (n : ℕ) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  qftPreSwapGates n ++ qftSwapGates n
theorem qftGateList_def (n : ℕ) : qftGateList n = qftPreSwapGates n ++ qftSwapGates n := by
  rw [qftGateList]
/-- Inverse $n$-qubit QFT gate list $\mathrm{QFT}^{-1} = U^{(D)-1} \cdots U^{(1)-1}$. -/
noncomputable def invQftGateList (n : ℕ) : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
  (qftGateList n).reverse.map LinearIsometryEquiv.symm
theorem invQftGateList_def (n : ℕ) :
    invQftGateList n = (qftGateList n).reverse.map LinearIsometryEquiv.symm := by
  rw [invQftGateList]

/-- Exact number of controlled-$R_i$ gates in stage `i` of `qftGateList n`. -/
@[simp] theorem qftStagePhaseGates_length (n : ℕ) (i : Fin n) :
    (qftStagePhaseGates n i).length = n - (i.1 + 1) := by
  simp [qftStagePhaseGates]

/-- Total number of controlled-$R_i$ gates across all stages of `qftGateList n` is
$n(n - 1)/2$. -/
theorem sum_qftStagePhaseGates_length (n : ℕ) :
    ∑ i : Fin n, (qftStagePhaseGates n i).length = n * (n - 1) / 2 := by
  simp_rw [qftStagePhaseGates_length]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, Fin.val_last, Nat.sub_self, add_zero]
    have hcongr : ∑ i : Fin n, (n + 1 - ((Fin.castSucc i).1 + 1)) =
        (∑ i : Fin n, (n - (i.1 + 1))) + n := by
      calc ∑ i : Fin n, (n + 1 - ((Fin.castSucc i).1 + 1))
          = ∑ i : Fin n, ((n - (i.1 + 1)) + 1) :=
            Finset.sum_congr rfl fun i _ ↦ by simp only [Fin.val_castSucc]; have := i.2; omega
        _ = (∑ i : Fin n, (n - (i.1 + 1))) + n := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
    rw [hcongr, ih, Nat.add_sub_cancel]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring]
      cases k with
      | zero => simp
      | succ k =>
        rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega,
          show 2 * (k + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
          Nat.mul_div_right _ two_pos,
          show (2 * (k + 1) + 1) * (2 * (k + 1)) = 2 * ((2 * k + 3) * (k + 1)) by ring,
          Nat.mul_div_right _ two_pos]
        ring
    · rw [show 2 * k + 1 - 1 = 2 * k by omega,
        show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
        Nat.mul_div_right _ two_pos,
        show (2 * k + 1 + 1) * (2 * k + 1) = 2 * ((k + 1) * (2 * k + 1)) by ring,
        Nat.mul_div_right _ two_pos]
      ring

/-- Exact number of pre-`SWAP` elementary gates in `qftPreSwapGates n` ($n$ Hadamards plus
$n(n - 1)/2$ controlled-$R_i$ gates). -/
theorem qftPreSwapGates_length (n : ℕ) :
    (qftPreSwapGates n).length = n + n * (n - 1) / 2 := by
  rw [qftPreSwapGates_def, List.length_flatMap,
    ← Fin.sum_univ_def (fun i : Fin n ↦ (qftStageGates n i).length)]
  simp only [qftStageGates_def, List.length_cons, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    sum_qftStagePhaseGates_length, add_comm]

/-- Exact number of `SWAP` gates in `qftSwapGates n` is $\lfloor n / 2 \rfloor$. -/
@[simp] theorem qftSwapGates_length (n : ℕ) : (qftSwapGates n).length = n / 2 := by
  simp [qftSwapGates]

/-- Total number of elementary gates in `qftGateList n`:
$n + n(n - 1)/2 + \lfloor n / 2 \rfloor$. -/
theorem qftGateList_length (n : ℕ) :
    (qftGateList n).length = n + n * (n - 1) / 2 + n / 2 := by
  rw [qftGateList_def, List.length_append, qftPreSwapGates_length, qftSwapGates_length]

/-- Erratum witness for `qft.tex:34` (`arXiv:2104.11396v1`): for $n = 3$ ($N = 2^3 = 8$), the QFT
circuit uses $\lfloor 3/2 \rfloor = 1 \ne \lfloor N/2 \rfloor$ SWAP gates and $3(3-1)/2 = 3 \ne 3-1$
controlled-$R_i$ gates. -/
theorem qft_qfttex_gateCount_witness :
    (qftSwapGates 3).length = 1 ∧ (qftSwapGates 3).length ≠ 2 ^ 3 / 2 ∧
      (∑ i : Fin 3, (qftStagePhaseGates 3 i).length) = 3 ∧
      (∑ i : Fin 3, (qftStagePhaseGates 3 i).length) ≠ 3 - 1 := by
  rw [qftSwapGates_length, sum_qftStagePhaseGates_length]
  norm_num

/-! ### 3. Circuit correctness, rank-1 basis simulation, and inverse QFT -/

private noncomputable def preSwapFactor {n : ℕ} (x : Fin n → Bool) (s : ℕ) (m : Fin n)
    (b : Bool) : ℂ :=
  if m.1 < s then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    if b then Complex.exp (-((2 * Real.pi * (bitVecToNat x : ℝ) /
      (2 ^ (n - m.1) : ℝ) : ℝ) : ℂ) * Complex.I) else 1
  else qubitBasisVec (x m) b

private noncomputable def stageFactor {n : ℕ} (x : Fin n → Bool) (i : Fin n) (t : ℕ)
    (m : Fin n) (b : Bool) : ℂ :=
  if m = i then (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
    if b then Complex.exp (-((2 * Real.pi * (∑ j : Fin n, if i ≤ j ∧ j.1 ≤ i.1 + t then
      (if x j then (1 : ℝ) else 0) / (2 ^ (j.1 - i.1 + 1) : ℝ) else 0) : ℝ) : ℂ) * Complex.I)
    else 1
  else preSwapFactor x i.1 m b

private lemma preSwapFactor_ne_zero {n : ℕ} (x : Fin n → Bool) (s : ℕ) (m : Fin n) :
    preSwapFactor x s m ≠ 0 := fun h0 ↦ by
  by_cases hm : m.1 < s
  · have h := congr_fun h0 false
    simp [preSwapFactor, hm, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] at h
  · have h := congr_fun h0 (x m); simp [preSwapFactor, hm] at h

private lemma stageFactor_ne_zero {n : ℕ} (x : Fin n → Bool) (i : Fin n) (t : ℕ) (m : Fin n) :
    stageFactor x i t m ≠ 0 := fun h0 ↦ by
  by_cases hm : m = i
  · subst hm; have h := congr_fun h0 false
    simp [stageFactor, ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))] at h
  · exact preSwapFactor_ne_zero x i.1 m
      (funext fun b ↦ by simpa [stageFactor, hm] using congr_fun h0 b)

private lemma hadamard_preSwapFactor {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    singleQubitGate i hadamardMat (pureQubitState (preSwapFactor x i.1)) =
      pureQubitState (stageFactor x i 0) := by
  rw [singleQubitGate_pureQubitState]
  refine congr_arg pureQubitState (funext fun m ↦ funext fun b ↦ ?_)
  by_cases hm : m = i
  · subst hm
    have hcond : ∀ j : Fin n, (m ≤ j ∧ j.1 ≤ m.1 + 0) ↔ j = m := fun j ↦
      ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (by rw [Fin.le_def] at h1; omega), fun h ↦ by subst h; simp⟩
    simp only [Function.update_self, stageFactor, ↓reduceIte, hcond, Finset.sum_ite_eq',
      Finset.mem_univ, Nat.sub_self, zero_add, pow_one, Matrix.mulVec, dotProduct, Fintype.sum_bool,
      preSwapFactor, lt_irrefl, qubitBasisVec_apply, hadamardMat_apply]
    cases x m <;> cases b
    · simp
    · simp
    · simp
    · simp only [Bool.and_self, Bool.and_false, ↓reduceIte, Bool.false_eq_true, mul_one, mul_zero,
        add_zero]
      congr 1; rw [show -((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I =
          -((Real.pi : ℂ) * Complex.I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  · simp [stageFactor, hm]

private lemma phaseGates_stageFactor_step {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    ∀ {t : ℕ}, t ≤ (qftStagePhaseGates n i).length →
      circuitUnitaryPrefix (qftStagePhaseGates n i) t (pureQubitState (stageFactor x i 0)) =
        pureQubitState (stageFactor x i t)
  | 0, _ => rfl
  | t + 1, ht => by
    have ht_len : t + 1 ≤ n - (i.1 + 1) := by simpa [qftStagePhaseGates] using ht
    rw [circuitUnitaryPrefix_succ _ (Nat.lt_of_succ_le ht),
      phaseGates_stageFactor_step x i (Nat.le_of_succ_le ht)]
    let j : Fin n := ⟨i.1 + 1 + t, by have := i.2; omega⟩
    have hji : j ≠ i := fin_stage_ne i t (by have := i.2; omega)
    rw [show (qftStagePhaseGates n i)[t] = controlledGateUnitary j i hji
        (phaseGateMat (j.1 - i.1 + 1)) (phaseGateMat_unitary (j.1 - i.1 + 1)) by
      simp [qftStagePhaseGates, j], controlledGateUnitary_apply]
    have hj_factor : stageFactor x i t j = qubitBasisVec (x j) := by
      ext b; simp [stageFactor, hji, preSwapFactor, show ¬ j.1 < i.1 by dsimp [j]; omega]
    have hsplit_sum :
        (∑ u : Fin n, if i ≤ u ∧ u.1 ≤ i.1 + (t + 1) then
          (if x u then (1 : ℝ) else 0) / (2 ^ (u.1 - i.1 + 1) : ℝ) else 0) =
        (∑ u : Fin n, if i ≤ u ∧ u.1 ≤ i.1 + t then
          (if x u then (1 : ℝ) else 0) / (2 ^ (u.1 - i.1 + 1) : ℝ) else 0) +
          (if x j then (1 : ℝ) else 0) / (2 ^ (j.1 - i.1 + 1) : ℝ) := by
      rw [show (if x j then (1 : ℝ) else 0) / (2 ^ (j.1 - i.1 + 1) : ℝ) =
          ∑ u : Fin n, if u = j then (if x j then (1 : ℝ) else 0) / (2 ^ (j.1 - i.1 + 1) : ℝ)
            else 0 by simp, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      have hjv : j.1 = i.1 + 1 + t := rfl
      split_ifs with h1 h2 h3 <;> simp_all [Fin.ext_iff] <;> omega
    cases hxj : x j
    · rw [controlledGate_pureQubitState_of_true_eq_zero hji _ (by rw [hj_factor, hxj]; simp)]
      refine congr_arg pureQubitState (funext fun m ↦ funext fun b ↦ ?_)
      by_cases hm : m = i
      · subst hm; simp [stageFactor, hsplit_sum, hxj]
      · simp [stageFactor, hm]
    · rw [controlledGate_pureQubitState_of_false_eq_zero hji _ (by rw [hj_factor, hxj]; simp)]
      refine congr_arg pureQubitState (funext fun m ↦ funext fun b ↦ ?_)
      by_cases hm : m = i
      · subst hm; rw [Function.update_self]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_bool, phaseGateMat_apply, stageFactor,
          ↓reduceIte, hsplit_sum, hxj]
        cases b
        · simp
        · simp only [Bool.true_eq_false, ↓reduceIte, zero_mul, add_zero]
          rw [mul_left_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      · simp [stageFactor, hm]

private lemma stageFactor_end_eq_preSwapFactor {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    stageFactor x i (n - (i.1 + 1)) = preSwapFactor x (i.1 + 1) := by
  ext m b
  by_cases hm : m = i
  · subst hm; simp only [stageFactor, ↓reduceIte, preSwapFactor, Nat.lt_succ_self]
    cases b
    · rfl
    · simp only [↓reduceIte]; congr 1
      simp_rw [show ∀ j : Fin n, (m ≤ j ∧ j.1 ≤ m.1 + (n - (m.1 + 1))) ↔ m.1 ≤ j.1 from
        fun j ↦ ⟨fun h ↦ Fin.le_def.mp h.1, fun h ↦ ⟨Fin.le_def.mpr h, by have := j.2; omega⟩⟩]
      let q : ℤ := ∑ j : Fin n,
        if j.1 < m.1 then (if x j then (1 : ℤ) else 0) * (2 : ℤ) ^ (m.1 - 1 - j.1) else 0
      have hdiff : (bitVecToNat x : ℝ) / (2 ^ (n - m.1) : ℝ) = (q : ℝ) + ∑ j : Fin n,
          if m.1 ≤ j.1 then (if x j then (1 : ℝ) else 0) / (2 ^ (j.1 - m.1 + 1) : ℝ) else 0 := by
        rw [div_eq_iff (by positivity : ((2 ^ (n - m.1) : ℝ)) ≠ 0), add_mul, Finset.sum_mul,
          bitVecToNat_def, Nat.cast_sum]
        dsimp [q]; rw [Int.cast_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hjm : j.1 < m.1
        · simp only [hjm, show ¬ m.1 ≤ j.1 by omega, ↓reduceIte, zero_mul, add_zero]
          push_cast; rw [mul_assoc, ← pow_add, show m.1 - 1 - j.1 + (n - m.1) = n - 1 - j.1 by
            have := m.2; omega]
        · simp only [hjm, show m.1 ≤ j.1 by omega, ↓reduceIte, Int.cast_zero, zero_mul, zero_add]
          push_cast; rw [show (2 : ℝ) ^ (n - m.1) =
              (2 : ℝ) ^ (j.1 - m.1 + 1) * (2 : ℝ) ^ (n - 1 - j.1) by
            rw [← pow_add]; exact congr_arg ((2 : ℝ) ^ ·) (by have := j.2; omega)]
          field_simp [show ((2 : ℝ) ^ (j.1 - m.1 + 1)) ≠ 0 by positivity]
      rw [mul_div_assoc, hdiff, show -((2 * Real.pi * ((q : ℝ) + ∑ j : Fin n,
          if m.1 ≤ j.1 then (if x j then (1 : ℝ) else 0) / (2 ^ (j.1 - m.1 + 1) : ℝ)
          else 0) : ℝ) : ℂ) * Complex.I = ((-q : ℤ) : ℂ) * (2 * Real.pi * Complex.I) +
          (-((2 * Real.pi * (∑ j : Fin n, if m.1 ≤ j.1 then
            (if x j then (1 : ℝ) else 0) / (2 ^ (j.1 - m.1 + 1) : ℝ) else 0) : ℝ) : ℂ) *
            Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  · have hval : m.1 ≠ i.1 := fun h ↦ hm (Fin.ext h)
    simp [stageFactor, hm, preSwapFactor, show m.1 < i.1 + 1 ↔ m.1 < i.1 by omega]

private def IsNonzeroPure {n : ℕ} (φ : QubitSpace n) : Prop :=
  ∃ a : Fin n → Bool → ℂ, (∀ m, a m ≠ 0) ∧ φ = pureQubitState a
private lemma stageGates_evolution_pure {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (∀ k ≤ (qftStageGates n i).length,
      IsNonzeroPure (circuitUnitaryPrefix (qftStageGates n i) k
        (pureQubitState (preSwapFactor x i.1)))) ∧
    circuitUnitaryPrefix (qftStageGates n i) (qftStageGates n i).length
      (pureQubitState (preSwapFactor x i.1)) = pureQubitState (preSwapFactor x (i.1 + 1)) := by
  let hG : List (QubitSpace n ≃ₗᵢ[ℂ] QubitSpace n) :=
    [singleQubitUnitary i hadamardMat conjTranspose_hadamardMat_mul_self]
  let Lph := qftStagePhaseGates n i
  have hh_out : circuitUnitaryPrefix hG hG.length (pureQubitState (preSwapFactor x i.1)) =
      pureQubitState (stageFactor x i 0) := by
    rw [show hG.length = 1 from rfl, circuitUnitaryPrefix_succ hG (by simp [hG])]
    simpa [hG] using hadamard_preSwapFactor x i
  change (∀ k ≤ (hG ++ Lph).length, IsNonzeroPure (circuitUnitaryPrefix (hG ++ Lph) k _)) ∧
    circuitUnitaryPrefix (hG ++ Lph) (hG ++ Lph).length _ = _
  exact ⟨fun k hk ↦ circuitUnitaryPrefix_append_forall hG Lph _ IsNonzeroPure
      (fun r hr ↦ (Nat.le_one_iff_eq_zero_or_eq_one.mp hr).elim
        (fun h ↦ h ▸ ⟨preSwapFactor x i.1, preSwapFactor_ne_zero x i.1, rfl⟩)
        (fun h ↦ h ▸ ⟨stageFactor x i 0, stageFactor_ne_zero x i 0, hh_out⟩))
      (fun r hr ↦ ⟨stageFactor x i r, stageFactor_ne_zero x i r,
        by rw [hh_out, phaseGates_stageFactor_step x i hr]⟩) hk,
    by rw [List.length_append, circuitUnitaryPrefix_append_add, hh_out,
        phaseGates_stageFactor_step x i le_rfl, show Lph.length = n - (i.1 + 1) by
          simp [Lph, qftStagePhaseGates], stageFactor_end_eq_preSwapFactor]⟩
private lemma preSwapPrefix_evolution {n : ℕ} (x : Fin n → Bool) :
    ∀ {s : ℕ}, s ≤ n → let Ls := ((List.finRange n).take s).flatMap (qftStageGates n)
      (∀ k ≤ Ls.length, IsNonzeroPure (circuitUnitaryPrefix Ls k (ket x))) ∧
      circuitUnitaryPrefix Ls Ls.length (ket x) = pureQubitState (preSwapFactor x s)
  | 0, _ => by
    have h0 : ket x = pureQubitState (preSwapFactor x 0) := by
      rw [ket_eq_pureQubitState]
      exact congr_arg pureQubitState (funext fun m ↦ funext fun b ↦ by simp [preSwapFactor])
    exact ⟨fun k hk ↦ ⟨preSwapFactor x 0, preSwapFactor_ne_zero x 0,
      by rw [show k = 0 by simp at hk; omega]; exact h0⟩, h0⟩
  | s + 1, hs => by
    obtain ⟨ih_mid, ih_out⟩ := preSwapPrefix_evolution x (Nat.le_of_succ_le hs)
    let Ls := ((List.finRange n).take s).flatMap (qftStageGates n)
    let i : Fin n := ⟨s, hs⟩
    have hflat : ((List.finRange n).take (s + 1)).flatMap (qftStageGates n) =
        Ls ++ qftStageGates n i := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), Option.toList_some,
        List.flatMap_append]; simp [Ls, i]
    obtain ⟨st_mid, st_out⟩ := stageGates_evolution_pure x i; dsimp only; rw [hflat]
    exact ⟨fun k hk ↦ circuitUnitaryPrefix_append_forall Ls (qftStageGates n i) (ket x)
        IsNonzeroPure ih_mid (fun r hr ↦ by rw [ih_out]; exact st_mid r hr) hk,
      by rw [List.length_append, circuitUnitaryPrefix_append_add, ih_out, st_out]⟩
private def partialSwapFactor {n : ℕ} (a : Fin n → Bool → ℂ) (s : ℕ) (m : Fin n) : Bool → ℂ :=
  if m.1 < s ∨ n - s ≤ m.1 then a ⟨n - 1 - m.1, by have := m.2; omega⟩ else a m
private lemma swapGates_evolution_pure {n : ℕ} (a : Fin n → Bool → ℂ) :
    ∀ {s : ℕ}, s ≤ (qftSwapGates n).length →
      circuitUnitaryPrefix (qftSwapGates n) s (pureQubitState a) =
        pureQubitState (partialSwapFactor a s)
  | 0, _ => congr_arg pureQubitState (funext fun m ↦ by simp [partialSwapFactor])
  | s + 1, hs => by
    have hs_div : s + 1 ≤ n / 2 := by simpa [qftSwapGates] using hs
    rw [circuitUnitaryPrefix_succ _ (Nat.lt_of_succ_le hs),
      swapGates_evolution_pure a (Nat.le_of_succ_le hs)]
    let p : Fin n := ⟨s, by omega⟩
    let q : Fin n := ⟨n - 1 - s, by omega⟩
    rw [show (qftSwapGates n)[s] = swapQubits p q by simp [qftSwapGates, p, q],
      swapQubits_pureQubitState]
    refine congr_arg pureQubitState (funext fun m ↦ ?_)
    by_cases hmp : m = p
    · subst hmp
      have hq_not : ¬ (q.1 < s ∨ n - s ≤ q.1) := by dsimp [q]; omega
      have hyes : p.1 < s + 1 ∨ n - (s + 1) ≤ p.1 := Or.inl (by dsimp [p]; omega)
      simp only [Function.comp_apply, Equiv.swap_apply_left, partialSwapFactor,
        ite_eq_right_iff.mpr fun h ↦ (hq_not h).elim, ite_eq_left_iff.mpr fun h ↦ (h hyes).elim]
      rfl
    · by_cases hmq : m = q
      · subst hmq
        have hp_not : ¬ (p.1 < s ∨ n - s ≤ p.1) := by dsimp [p]; omega
        have hyes : q.1 < s + 1 ∨ n - (s + 1) ≤ q.1 := Or.inr (by dsimp [q]; omega)
        simp only [Function.comp_apply, Equiv.swap_apply_right, partialSwapFactor,
          ite_eq_right_iff.mpr fun h ↦ (hp_not h).elim, ite_eq_left_iff.mpr fun h ↦ (h hyes).elim]
        exact congr_arg a (Fin.ext (by simp [p, q]; omega))
      · have hmvp : m.1 ≠ s := fun h ↦ hmp (Fin.ext h)
        have hmvq : m.1 ≠ n - 1 - s := fun h ↦ hmq (Fin.ext h)
        have hiff : (m.1 < s + 1 ∨ n - (s + 1) ≤ m.1) ↔ (m.1 < s ∨ n - s ≤ m.1) := by omega
        simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hmp hmq, partialSwapFactor]
        by_cases hc : m.1 < s ∨ n - s ≤ m.1
        · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim,
            ite_eq_left_iff.mpr fun h ↦ (h (hiff.mpr hc)).elim]
        · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hc (hiff.mp h)).elim]

/-- Every intermediate state of `qftGateList n` on `ket x` is a pure product state with nonzero
factors, and the final state equals `qftLinearIsometry n (ket x)`. -/
theorem qftCircuit_ket_pure_and_output (n : ℕ) (x : Fin n → Bool) :
    (∀ (k : ℕ) (hk : k ≤ (qftGateList n).length), ∃ a : Fin n → Bool → ℂ, (∀ m, a m ≠ 0) ∧
      circuitEvolution (qftGateList n).length (fun m ↦ ⇑(qftGateList n)[m]) (ket x) k hk =
        pureQubitState a) ∧
    circuitEvolution (qftGateList n).length (fun m ↦ ⇑(qftGateList n)[m]) (ket x)
      (qftGateList n).length le_rfl = qftLinearIsometry n (ket x) := by
  obtain ⟨pre_mid, pre_out⟩ := preSwapPrefix_evolution x (le_rfl : n ≤ n)
  have htake_all : ((List.finRange n).take n).flatMap (qftStageGates n) = qftPreSwapGates n := by
    rw [List.take_of_length_le (by simp), qftPreSwapGates]
  rw [htake_all] at pre_mid pre_out
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [circuitEvolution_eq_unitaryPrefix, qftGateList_def]
    exact circuitUnitaryPrefix_append_forall (qftPreSwapGates n) (qftSwapGates n) (ket x)
      IsNonzeroPure pre_mid (fun r hr ↦ by
        rw [pre_out, swapGates_evolution_pure _ hr]
        refine ⟨partialSwapFactor (preSwapFactor x n) r, fun m ↦ ?_, rfl⟩
        dsimp [partialSwapFactor]; split_ifs <;> exact preSwapFactor_ne_zero x n _)
      (qftGateList_def n ▸ hk)
  · rw [circuitEvolution_eq_unitaryPrefix, qftGateList_def, List.length_append,
      circuitUnitaryPrefix_append_add, pre_out, swapGates_evolution_pure _ le_rfl,
      qftLinearIsometry_ket]
    refine congr_arg pureQubitState (funext fun i ↦ funext fun b ↦ ?_)
    have hlen2 : (qftSwapGates n).length = n / 2 := by simp [qftSwapGates]
    have hrev_idx : partialSwapFactor (preSwapFactor x n) (qftSwapGates n).length i b =
        preSwapFactor x n ⟨n - 1 - i.1, by have := i.2; omega⟩ b := by
      dsimp [partialSwapFactor]; split_ifs with h
      · rfl
      · rw [hlen2] at h
        exact congr_fun (congr_arg (preSwapFactor x n) (Fin.ext (by simp; have := i.2; omega))) b
    rw [hrev_idx]; simp [preSwapFactor, show n - 1 - i.1 < n by have := i.2; omega,
      show n - (n - 1 - i.1) = i.1 + 1 by have := i.2; omega]

/-- The elementary gate sequence `qftGateList n` implements `qftLinearIsometry n` on every state
$\psi \in \mathrm{QubitSpace}(n)$. -/
theorem qftCircuit_output_eq (n : ℕ) (ψ : QubitSpace n) :
    circuitEvolution (qftGateList n).length (fun k ↦ ⇑(qftGateList n)[k]) ψ
      (qftGateList n).length le_rfl = qftLinearIsometry n ψ := by
  have hbasis : ψ = ∑ x : Fin n → Bool, ψ.ofLp x • ket x := by ext y; simp [ket_apply]
  conv_lhs => rw [hbasis]
  conv_rhs => rw [hbasis]
  rw [circuitEvolution_eq_unitaryPrefix, map_sum, map_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_smul, map_smul, ← circuitEvolution_eq_unitaryPrefix _ _ _ le_rfl,
    (qftCircuit_ket_pure_and_output n x).2]

/-- For $n \ge 1$ and any computational basis input $|x\rangle$, every intermediate state of the
$n$-qubit QFT circuit `qftGateList n` has exact CP rank $1$. -/
theorem cpRank_qftCircuit_ket_eq_one {n : ℕ} [NeZero n] (x : Fin n → Bool)
    (k : ℕ) (hk : k ≤ (qftGateList n).length) :
    cpRank (circuitEvolution (qftGateList n).length (fun m ↦ ⇑(qftGateList n)[m]) (ket x) k hk) =
      1 := by
  obtain ⟨a, ha, heq⟩ := (qftCircuit_ket_pure_and_output n x).1 k hk
  rw [heq]; exact cpRank_pureQubitState_eq_one ha

/-- If the input to `qftGateList n` ($n \ge 1$) is a linear combination of $s.\mathrm{card}$
computational basis states, every intermediate state in the QFT circuit has CP rank at most
$s.\mathrm{card}$. -/
theorem cpRank_qftCircuit_sum_ket_le {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (x : ι → Fin n → Bool) (k : ℕ) (hk : k ≤ (qftGateList n).length) :
    cpRank (circuitEvolution (qftGateList n).length (fun m ↦ ⇑(qftGateList n)[m])
      (∑ r ∈ s, c r • ket (x r)) k hk) ≤ s.card := by
  rw [circuitEvolution_eq_unitaryPrefix, map_sum]
  calc cpRank (∑ r ∈ s, circuitUnitaryPrefix (qftGateList n) k (c r • ket (x r)))
      ≤ ∑ r ∈ s, cpRank (c r • circuitUnitaryPrefix (qftGateList n) k (ket (x r))) := by
        simp_rw [map_smul]; exact cpRank_sum_le s _
    _ ≤ ∑ _r ∈ s, 1 := Finset.sum_le_sum fun r _ ↦ (cpRank_smul_le _ _).trans
          (by rw [← circuitEvolution_eq_unitaryPrefix _ _ k hk, cpRank_qftCircuit_ket_eq_one])
    _ = s.card := by simp

/-- Intermediate states of `invQftGateList n` on `qftLinearIsometry n ψ₀` reverse those of
`qftGateList n` on `ψ₀`. -/
theorem invQftCircuit_eq_qftCircuit_rev (n : ℕ) (ψ₀ : QubitSpace n)
    (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m])
      (qftLinearIsometry n ψ₀) k hk = circuitEvolution (qftGateList n).length
        (fun m ↦ ⇑(qftGateList n)[m]) ψ₀ ((qftGateList n).length - k) (Nat.sub_le _ _) := by
  rw [circuitEvolution_eq_unitaryPrefix, circuitEvolution_eq_unitaryPrefix,
    ← qftCircuit_output_eq n ψ₀, circuitEvolution_eq_unitaryPrefix, invQftGateList_def]
  exact circuitUnitaryPrefix_reverse_symm _ ψ₀ (by rw [invQftGateList_def] at hk; simpa using hk)

/-- `invQftGateList n` implements the inverse QFT `(qftLinearIsometry n).symm`. -/
theorem invQftCircuit_output_eq (n : ℕ) (ψ : QubitSpace n) :
    circuitEvolution (invQftGateList n).length (fun k ↦ ⇑(invQftGateList n)[k]) ψ
      (invQftGateList n).length le_rfl = (qftLinearIsometry n).symm ψ := by
  have h := invQftCircuit_eq_qftCircuit_rev n ((qftLinearIsometry n).symm ψ) _ le_rfl
  rw [LinearIsometryEquiv.apply_symm_apply] at h; rw [h, circuitEvolution_eq_unitaryPrefix,
    show (qftGateList n).length - (invQftGateList n).length = 0 by rw [invQftGateList_def]; simp]
  simp

/-- If `(qftLinearIsometry n).symm ψ = ket x` ($n \ge 1$), every intermediate state of
`invQftGateList n` on `ψ` has exact CP rank $1$. -/
theorem cpRank_invQftCircuit_of_output_ket_eq_one {n : ℕ} [NeZero n] {ψ : QubitSpace n}
    (x : Fin n → Bool) (hout : (qftLinearIsometry n).symm ψ = ket x)
    (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    cpRank (circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m]) ψ k hk) =
      1 := by
  rw [(LinearIsometryEquiv.symm_apply_eq _).mp hout, invQftCircuit_eq_qftCircuit_rev]
  exact cpRank_qftCircuit_ket_eq_one x _ _

/-- If `(qftLinearIsometry n).symm ψ` ($n \ge 1$) is a sum of $s.\mathrm{card}$ basis kets, every
intermediate state of `invQftGateList n` on `ψ` has CP rank at most $s.\mathrm{card}$. -/
theorem cpRank_invQftCircuit_of_output_sum_ket_le {n : ℕ} [NeZero n] {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (x : ι → Fin n → Bool) {ψ : QubitSpace n}
    (hout : (qftLinearIsometry n).symm ψ = ∑ r ∈ s, c r • ket (x r))
    (k : ℕ) (hk : k ≤ (invQftGateList n).length) :
    cpRank (circuitEvolution (invQftGateList n).length (fun m ↦ ⇑(invQftGateList n)[m]) ψ k hk) ≤
      s.card := by
  rw [(LinearIsometryEquiv.symm_apply_eq _).mp hout, invQftCircuit_eq_qftCircuit_rev]
  exact cpRank_qftCircuit_sum_ket_le s c x _ _

end Papers.arxiv_2104_11396
