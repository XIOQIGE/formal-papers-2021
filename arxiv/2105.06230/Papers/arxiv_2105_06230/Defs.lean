module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shengbin Wang, Zhimin Wang, Guolong Cui,
   Shangshang Shi, Ruimin Shang, Lixin Fan, Wendong Li, Zhiqiang Wei, Yongjian Gu, "Fast
   Black-Box Quantum State Preparation Based on Linear Combination of Unitaries",
   arXiv:2105.06230, https://arxiv.org/abs/2105.06230, DOI:
   https://doi.org/10.1007/s11128-021-03203-z. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import CslibFrontier.Computability.Circuit.Quantum.PhaseGates
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for LCU-Based Black-Box Quantum State Preparation (`arXiv:2105.06230`)

This module defines the shared mathematical objects and elementary quantum circuit primitives for
Wang et al., *"Fast Black-Box Quantum State Preparation Based on Linear Combination of Unitaries"*
(`arXiv:2105.06230`):

- Fixed-point `n`-bit binary amplitude encoding `binaryValue` and normalization constant
  `lcuNormConst n = (2 ^ n - 1) / 2 ^ n` (Sections 1–2).
- Big-endian bitstring indexing `bigEndianEquiv`, built directly from `Cslib.BitString.equivFin`.
- The involutive black-box data oracle `dataOracle` (Eq. (1)) and normalized target state
  `targetState` (Eq. (2)) on `EuclideanSpace ℂ (Fin d)`.
- Elementary quantum gates extending `Cslib.Quantum.Gate` (`ryGate`, `mcnotGate`, `circuitAdj`),
  basis-state evaluation lemmas for `ryPlaced`, `chPlaced`, `cryPlaced`, an exact 1-CNOT
  decomposition of `Gate.controlled Gate.hadamard`, and semantic `Toffoli`/`CNOT` gate counters
  on `Cslib.Quantum.Circuit`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2105_06230

open Cslib.Quantum Matrix Finset Real
open scoped Kronecker

/-! ### Fixed-point binary encoding and normalization constant -/

/-- The dyadic weight `2^{-(i+1)}` of the `i`-th bit (counting from the most significant bit)
in an `n`-bit fixed-point binary fraction `x_j = ∑_{i=0}^{n-1} 2^{-(i+1)} x_{j, n-1-i}`. -/
noncomputable def bitWeight (i : ℕ) : ℝ :=
  (2 : ℝ)⁻¹ ^ (i + 1)

/-- The `n`-bit fixed-point value in `[0, 1)` encoded by a big-endian bitstring
`bits : Fin n → Bool`, namely `∑_{i=0}^{n-1} 2^{-(i+1)} * bits i`. -/
noncomputable def binaryValue {n : ℕ} (bits : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if bits i then bitWeight i.val else 0

/-- The LCU normalization constant `a = (2^n - 1) / 2^n = ∑_{i=0}^{n-1} 2^{-(i+1)}` from
Section 2 of `arXiv:2105.06230`. -/
noncomputable def lcuNormConst (n : ℕ) : ℝ :=
  ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n

/-- Every dyadic bit weight is strictly positive. -/
theorem bitWeight_pos (i : ℕ) : 0 < bitWeight i := by
  unfold bitWeight
  positivity

/-- Expansion of `binaryValue bits` as `∑ i : Fin n, if bits i then bitWeight i else 0`. -/
theorem binaryValue_eq_sum {n : ℕ} (bits : Fin n → Bool) :
    binaryValue bits = ∑ i : Fin n, if bits i then bitWeight i.val else 0 := by
  rfl

/-- Explicit formula `bitWeight i = (2 : ℝ)⁻¹ ^ (i + 1)`. -/
theorem bitWeight_eq (i : ℕ) : bitWeight i = (2 : ℝ)⁻¹ ^ (i + 1) := by
  rfl

/-- Explicit formula `lcuNormConst n = (2 ^ n - 1) / 2 ^ n`. -/
theorem lcuNormConst_eq (n : ℕ) : lcuNormConst n = ((2 : ℝ) ^ n - 1) / (2 : ℝ) ^ n := by
  rfl

/-- The sum of the first `n` dyadic weights equals `lcuNormConst n = (2^n - 1) / 2^n`. -/
theorem sum_bitWeight_eq_lcuNormConst (n : ℕ) :
    (∑ i : Fin n, bitWeight i.val) = lcuNormConst n := by
  induction n with
  | zero =>
    simp [lcuNormConst]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    simp only [bitWeight, lcuNormConst]
    have hpow : (2 : ℝ) ^ k ≠ 0 := by positivity
    rw [pow_succ, inv_pow]
    field_simp [hpow]
    ring

/-- The LCU normalization constant satisfies `lcuNormConst n = 1 - 2^{-n}`. -/
theorem lcuNormConst_eq_one_sub (n : ℕ) :
    lcuNormConst n = 1 - ((2 : ℝ) ^ n)⁻¹ := by
  unfold lcuNormConst
  have hpow : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [hpow]

/-- For `n ≥ 1`, the LCU normalization constant `a = (2^n - 1) / 2^n` is strictly positive. -/
theorem lcuNormConst_pos {n : ℕ} (hn : 1 ≤ n) : 0 < lcuNormConst n := by
  unfold lcuNormConst
  have hpow : (1 : ℝ) < (2 : ℝ) ^ n := by
    calc (1 : ℝ) < (2 : ℝ) ^ 1 := by norm_num
      _ ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  exact div_pos (sub_pos.mpr hpow) (by positivity)

/-- For every `n`, `lcuNormConst n < 1`. -/
theorem lcuNormConst_lt_one (n : ℕ) : lcuNormConst n < 1 := by
  rw [lcuNormConst_eq_one_sub]
  have h : (0 : ℝ) < ((2 : ℝ) ^ n)⁻¹ := by positivity
  linarith

/-- Every fixed-point binary value is nonnegative. -/
theorem binaryValue_nonneg {n : ℕ} (bits : Fin n → Bool) : 0 ≤ binaryValue bits := by
  unfold binaryValue
  exact Finset.sum_nonneg fun i _ => by
    split_ifs
    · exact le_of_lt (bitWeight_pos i.val)
    · exact le_refl 0

/-- Every `n`-bit binary value is bounded above by `lcuNormConst n = (2^n - 1) / 2^n`. -/
theorem binaryValue_le_lcuNormConst {n : ℕ} (bits : Fin n → Bool) :
    binaryValue bits ≤ lcuNormConst n := by
  rw [← sum_bitWeight_eq_lcuNormConst]
  unfold binaryValue
  exact Finset.sum_le_sum fun i _ => by
    split_ifs
    · exact le_refl _
    · exact le_of_lt (bitWeight_pos i.val)

/-- Every `n`-bit binary value lies strictly below `1`. -/
theorem binaryValue_lt_one {n : ℕ} (bits : Fin n → Bool) : binaryValue bits < 1 :=
  lt_of_le_of_lt (binaryValue_le_lcuNormConst bits) (lcuNormConst_lt_one n)

/-- The all-zero bitstring encodes `0`. -/
@[simp]
theorem binaryValue_false (n : ℕ) : binaryValue (fun _ : Fin n => false) = 0 := by
  simp [binaryValue]

/-- The all-one bitstring encodes `lcuNormConst n`. -/
@[simp]
theorem binaryValue_true (n : ℕ) : binaryValue (fun _ : Fin n => true) = lcuNormConst n := by
  simp [binaryValue, sum_bitWeight_eq_lcuNormConst]

/-! ### Big-endian bitstring equivalence -/

/-- Big-endian equivalence between `m`-bit strings `Fin m → Bool` and `Fin (2 ^ m)`, obtained by
reversing qubit order and applying `Cslib.BitString.equivFin`. -/
def bigEndianEquiv (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  (Equiv.arrowCongr Fin.revPerm (Equiv.refl Bool)).trans (Cslib.BitString.equivFin m)

/-- The natural number value of `bigEndianEquiv m b` is `∑ i, (b i).toNat * 2 ^ (m - 1 - i)`. -/
theorem val_bigEndianEquiv (m : ℕ) (b : Fin m → Bool) :
    (bigEndianEquiv m b : ℕ) = ∑ i : Fin m, (b i).toNat * 2 ^ (m - 1 - i.val) := by
  simp only [bigEndianEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Cslib.BitString.val_equivFin_eq_sum]
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
  have hval : (Fin.rev i).val = m - (i.val + 1) := Fin.val_rev i
  have hback : m - 1 - (Fin.rev i).val = i.val := by
    have hi : i.val < m := i.isLt
    omega
  simp only [Fin.revPerm_apply, hback, Function.comp_apply, Equiv.refl_apply]
  rfl

/-- The all-false bitstring maps to `0` under `bigEndianEquiv`. -/
theorem val_bigEndianEquiv_false (m : ℕ) :
    (bigEndianEquiv m (fun _ => false) : ℕ) = 0 := by
  simp [val_bigEndianEquiv]

private theorem sum_range_pow_two (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    omega

/-- The all-true bitstring maps to `2 ^ m - 1` under `bigEndianEquiv`. -/
theorem val_bigEndianEquiv_true (m : ℕ) :
    (bigEndianEquiv m (fun _ => true) : ℕ) = 2 ^ m - 1 := by
  rw [val_bigEndianEquiv]
  have h : (∑ i : Fin m, (true : Bool).toNat * 2 ^ (m - 1 - i.val)) =
      ∑ j : Fin m, 2 ^ j.val := by
    refine Fintype.sum_equiv Fin.revPerm _ _ fun i => ?_
    have hi : i.val < m := i.isLt
    have hval : (Fin.rev i).val = m - (i.val + 1) := Fin.val_rev i
    have hsub : m - 1 - i.val = (Fin.rev i).val := by omega
    simp [hsub]
  rw [h, Fin.sum_univ_eq_sum_range (fun j => 2 ^ j) m]
  exact sum_range_pow_two m

/-- Prepending a most significant bit `b₀` shifts the big-endian integer value by `b₀ * 2 ^ m`. -/
theorem val_bigEndianEquiv_cons {m : ℕ} (b₀ : Bool) (rest : Fin m → Bool) :
    (bigEndianEquiv (m + 1) (Fin.cons b₀ rest) : ℕ) =
      b₀.toNat * 2 ^ m + (bigEndianEquiv m rest : ℕ) := by
  rw [val_bigEndianEquiv, Fin.sum_univ_succ, val_bigEndianEquiv]
  simp only [Fin.cons_zero, Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero, Fin.cons_succ,
    Fin.val_succ]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi : i.val < m := i.isLt
  have hsub : m - (i.val + 1) = m - 1 - i.val := by omega
  rw [hsub]

/-- Splitting an `(m + 1)`-bit string into its MSB and tail preserves `bigEndianEquiv`. -/
theorem val_bigEndianEquiv_succ {m : ℕ} (b : Fin (m + 1) → Bool) :
    (bigEndianEquiv (m + 1) b : ℕ) =
      (b 0).toNat * 2 ^ m + (bigEndianEquiv m (Fin.tail b) : ℕ) := by
  simpa only [Fin.cons_self_tail] using val_bigEndianEquiv_cons (b 0) (Fin.tail b)

/-! ### Amplitude vector, target state (Eq. 2), and data oracle (Eq. 1) -/

/-- The Euclidean `ℓ²`-norm `‖x‖₂ = √(∑_j x_j²)` of the amplitude vector `x`. -/
noncomputable def ampNorm {d n : ℕ} (x : Fin d → Fin n → Bool) : ℝ :=
  Real.sqrt (∑ j : Fin d, binaryValue (x j) ^ 2)

/-- The Euclidean norm `ampNorm x` is nonnegative. -/
theorem ampNorm_nonneg {d n : ℕ} (x : Fin d → Fin n → Bool) : 0 ≤ ampNorm x :=
  Real.sqrt_nonneg _

/-- The square of `ampNorm x` equals `∑_j x_j²`. -/
theorem ampNorm_sq {d n : ℕ} (x : Fin d → Fin n → Bool) :
    ampNorm x ^ 2 = ∑ j : Fin d, binaryValue (x j) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `ampNorm x` is strictly positive iff at least one amplitude `x_j` is nonzero. -/
theorem ampNorm_pos_iff {d n : ℕ} (x : Fin d → Fin n → Bool) :
    0 < ampNorm x ↔ ∃ j : Fin d, binaryValue (x j) ≠ 0 := by
  unfold ampNorm
  rw [Real.sqrt_pos, Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  constructor
  · rintro ⟨j, _, hj⟩
    exact ⟨j, by intro h; rw [h] at hj; norm_num at hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩

/-- The normalized target quantum state `|target⟩ = (1 / ‖x‖₂) ∑_{j=0}^{d-1} x_j |j⟩`
from Eq. (2) of `arXiv:2105.06230`. -/
noncomputable def targetState {d n : ℕ} (x : Fin d → Fin n → Bool) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 fun j => ((binaryValue (x j) / ampNorm x : ℝ) : ℂ)

/-- Coordinate formula for `targetState x`. -/
theorem targetState_apply {d n : ℕ} (x : Fin d → Fin n → Bool) (j : Fin d) :
    (targetState x).ofLp j = ((binaryValue (x j) / ampNorm x : ℝ) : ℂ) := by
  rfl

/-- Expansion of `targetState x` as `(1 / ‖x‖₂) ∑_j x_j |j⟩` (Eq. (2)). -/
theorem targetState_eq_sum {d n : ℕ} (x : Fin d → Fin n → Bool) :
    targetState x =
      ((ampNorm x : ℂ)⁻¹) • ∑ j : Fin d, (binaryValue (x j) : ℂ) • ket j := by
  ext j
  simp only [targetState_apply, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
    ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]

/-- When `ampNorm x ≠ 0`, `targetState x` is a unit vector. -/
theorem norm_targetState {d n : ℕ} (x : Fin d → Fin n → Bool) (hx : ampNorm x ≠ 0) :
    ‖targetState x‖ = 1 := by
  have hsq : ‖targetState x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [targetState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
    rw [← Finset.sum_div, ← ampNorm_sq, div_self (pow_ne_zero 2 hx)]
  have h1 : ‖targetState x‖ ^ 2 = 1 ^ 2 := by simpa using hsq
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp h1

/-- The uniform initial state `(1 / √d) ∑_{j=0}^{d-1} |j⟩ |0^n⟩` fed into the oracle `U_o`
in Eq. (1). -/
noncomputable def uniformDataInit (d n : ℕ) : EuclideanSpace ℂ (Fin d × (Fin n → Bool)) :=
  (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • ∑ j : Fin d, ket (j, fun _ : Fin n => false)

/-- The oracle-loaded state `(1 / √d) ∑_{j=0}^{d-1} |j⟩ |x_j⟩` produced by `U_o` in Eq. (1). -/
noncomputable def oracleEncodedState {d n : ℕ} (x : Fin d → Fin n → Bool) :
    EuclideanSpace ℂ (Fin d × (Fin n → Bool)) :=
  (((Real.sqrt d)⁻¹ : ℝ) : ℂ) • ∑ j : Fin d, ket (j, x j)

/-- The uniform initial state is normalized when `0 < d`. -/
theorem norm_uniformDataInit {d n : ℕ} (hd : 0 < d) : ‖uniformDataInit d n‖ = 1 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hsq : ‖uniformDataInit d n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformDataInit, PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul,
      ket_apply]
    rw [Fintype.sum_prod_type]
    have hinner : ∀ j : Fin d, ∑ y : Fin n → Bool,
        ‖(((Real.sqrt d)⁻¹ : ℝ) : ℂ) *
          ∑ j' : Fin d, if (j, y) = (j', fun _ => false) then (1 : ℂ) else 0‖ ^ 2 =
        (d : ℝ)⁻¹ := by
      intro j
      rw [Finset.sum_eq_single (fun _ : Fin n => false)]
      · have hsum : (∑ j' : Fin d,
            if (j, fun _ : Fin n => false) = (j', fun _ : Fin n => false)
            then (1 : ℂ) else 0) = 1 := by
          simp
        rw [hsum, mul_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), inv_pow,
          Real.sq_sqrt (le_of_lt hd_pos)]
      · intro y _ hy
        have hsum : (∑ j' : Fin d,
            if (j, y) = (j', fun _ : Fin n => false) then (1 : ℂ) else 0) = 0 := by
          refine Finset.sum_eq_zero fun j' _ => ?_
          simp [hy]
        rw [hsum, mul_zero, norm_zero, zero_pow (by norm_num)]
      · simp
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (ne_of_gt hd_pos)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)

private def dataOracleFun {d n : ℕ} (x : Fin d → Fin n → Bool) :
    Fin d × (Fin n → Bool) → Fin d × (Fin n → Bool) :=
  fun p => (p.1, fun i => xor (p.2 i) (x p.1 i))

private theorem dataOracleFun_involutive {d n : ℕ} (x : Fin d → Fin n → Bool) :
    Function.Involutive (dataOracleFun x) := by
  intro ⟨j, y⟩
  ext
  · rfl
  · simp [dataOracleFun]

/-- The involutive XOR data oracle `U_o |j⟩ |y⟩ = |j⟩ |y ⊕ x_j⟩` from Eq. (1). -/
noncomputable def dataOracle {d n : ℕ} (x : Fin d → Fin n → Bool) :
    unitaryGroup (Fin d × (Fin n → Bool)) ℂ :=
  ⟨((dataOracleFun_involutive x).toPerm (dataOracleFun x))⁻¹.permMatrix ℂ, by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_permMatrix,
      ← permMatrix_mul, inv_mul_cancel, permMatrix_one]⟩

/-- Action of `dataOracle x` on computational basis states: `U_o |j, y⟩ = |j, y ⊕ x_j⟩`. -/
theorem dataOracle_ket {d n : ℕ} (x : Fin d → Fin n → Bool) (j : Fin d) (y : Fin n → Bool) :
    unitaryEquiv (dataOracle x) (ket (j, y)) = ket (j, fun i => xor (y i) (x j i)) := by
  ext ⟨j', y'⟩
  simp only [dataOracle, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  let σ := (dataOracleFun_involutive x).toPerm (dataOracleFun x)
  change (σ⁻¹.permMatrix ℂ) (j', y') (j, y) = _
  have hiff : σ⁻¹ (j', y') = (j, y) ↔ (j', y') = σ (j, y) := by
    change σ.symm (j', y') = (j, y) ↔ (j', y') = σ (j, y)
    rw [Equiv.symm_apply_eq]
  have hmat : (σ⁻¹.permMatrix ℂ) (j', y') (j, y) = if σ⁻¹ (j', y') = (j, y) then 1 else 0 := by
    simp [Equiv.Perm.permMatrix]
  rw [hmat, if_congr hiff rfl rfl]
  rfl

/-- The data oracle `U_o` is self-inverse (`U_o * U_o = 1`), enabling Data register reset. -/
theorem dataOracle_mul_self {d n : ℕ} (x : Fin d → Fin n → Bool) :
    dataOracle x * dataOracle x = 1 := by
  apply Subtype.ext
  ext p q
  have h := congrArg (fun ψ : EuclideanSpace ℂ (Fin d × (Fin n → Bool)) => ψ.ofLp p)
    (unitaryEquiv_mul (dataOracle x) (dataOracle x) (ket q))
  rw [dataOracle_ket, dataOracle_ket] at h
  have hq : (q.1, fun i => xor (xor (q.2 i) (x q.1 i)) (x q.1 i)) = q := by
    rcases q with ⟨j, y⟩
    ext
    · rfl
    · simp
  rw [hq] at h
  simpa only [Submonoid.coe_mul, unitaryEquiv_apply, mulVec, dotProduct, ket_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    Submonoid.coe_one, Matrix.one_apply] using h

/-- **Eq. (1) of `arXiv:2105.06230`**: applying `U_o` to the uniform state produces
`(1 / √d) ∑_{j=0}^{d-1} |j⟩ |x_j⟩`. -/
theorem dataOracle_apply_uniform {d n : ℕ} (x : Fin d → Fin n → Bool) :
    unitaryEquiv (dataOracle x) (uniformDataInit d n) = oracleEncodedState x := by
  unfold uniformDataInit oracleEncodedState
  rw [map_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [dataOracle_ket]
  congr 1
  ext i
  · rfl
  · simp

/-- Re-applying `U_o` resets the Data register: `U_o |j, x_j⟩ = |j, 0^n⟩`. -/
theorem dataOracle_uncompute_ket {d n : ℕ} (x : Fin d → Fin n → Bool) (j : Fin d) :
    unitaryEquiv (dataOracle x) (ket (j, x j)) = ket (j, fun _ => false) := by
  rw [dataOracle_ket]
  congr 1
  ext i
  · rfl
  · simp

/-- Uncomputing the Data register on any weighted superposition `∑_j c_j |j, x_j⟩` yields
`(∑_j c_j |j⟩) ⊗ |0^n⟩`. -/
theorem dataOracle_uncompute_sum {d n : ℕ} (x : Fin d → Fin n → Bool) (c : Fin d → ℂ) :
    unitaryEquiv (dataOracle x) (∑ j : Fin d, c j • ket (j, x j)) =
      prodState (WithLp.toLp 2 c) (ket (fun _ : Fin n => false)) := by
  rw [map_sum]
  ext ⟨j, y⟩
  simp only [map_smul, dataOracle_uncompute_ket, WithLp.ofLp_sum, Finset.sum_apply,
    PiLp.smul_apply, smul_eq_mul, ket_apply, prodState_apply]
  by_cases hy : y = fun _ => false
  · subst hy
    simp
  · simp [hy]

/-! ### Elementary rotation, multi-controlled, and adjoint quantum gates -/

/-- The single-qubit Pauli-`Y` rotation gate
`R_y(α) = [[cos (α / 2), -sin (α / 2)], [sin (α / 2), cos (α / 2)]]`. -/
noncomputable def ryGate (α : ℝ) : Gate 1 :=
  ⟨Matrix.of fun y x =>
      match y 0, x 0 with
      | false, false => (Real.cos (α / 2) : ℂ)
      | false, true => (-Real.sin (α / 2) : ℂ)
      | true, false => (Real.sin (α / 2) : ℂ)
      | true, true => (Real.cos (α / 2) : ℂ), by
    rw [mem_unitaryGroup_iff]
    ext y x
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
    have hsum :
        (∑ z : Fin 1 → Bool,
          (match y 0, z 0 with
          | false, false => (Real.cos (α / 2) : ℂ)
          | false, true => (-Real.sin (α / 2) : ℂ)
          | true, false => (Real.sin (α / 2) : ℂ)
          | true, true => (Real.cos (α / 2) : ℂ)) *
          star (match x 0, z 0 with
          | false, false => (Real.cos (α / 2) : ℂ)
          | false, true => (-Real.sin (α / 2) : ℂ)
          | true, false => (Real.sin (α / 2) : ℂ)
          | true, true => (Real.cos (α / 2) : ℂ))) =
        ∑ b : Bool,
          (match y 0, b with
          | false, false => (Real.cos (α / 2) : ℂ)
          | false, true => (-Real.sin (α / 2) : ℂ)
          | true, false => (Real.sin (α / 2) : ℂ)
          | true, true => (Real.cos (α / 2) : ℂ)) *
          star (match x 0, b with
          | false, false => (Real.cos (α / 2) : ℂ)
          | false, true => (-Real.sin (α / 2) : ℂ)
          | true, false => (Real.sin (α / 2) : ℂ)
          | true, true => (Real.cos (α / 2) : ℂ)) :=
      Fintype.sum_equiv eqv1 _ _ fun _ => rfl
    rw [hsum, Fintype.sum_bool, if_congr (show (y = x) ↔ y 0 = x 0 from
      ⟨fun h => congrFun h 0, fun h => funext fun i => by rw [Fin.eq_zero i, h]⟩) rfl rfl]
    have hcs : (Real.cos (α / 2) : ℂ) ^ 2 + (Real.sin (α / 2) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq (α / 2)
    cases y 0 <;> cases x 0 <;>
      simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
        star_neg, RCLike.star_def, Complex.conj_ofReal]
    · linear_combination hcs
    · ring
    · ring
    · linear_combination hcs⟩

/-- Matrix entry evaluation for `ryGate α`. -/
theorem ryGate_apply (α : ℝ) (y x : Fin 1 → Bool) :
    (ryGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x =
      match y 0, x 0 with
      | false, false => (Real.cos (α / 2) : ℂ)
      | false, true => (-Real.sin (α / 2) : ℂ)
      | true, false => (Real.sin (α / 2) : ℂ)
      | true, true => (Real.cos (α / 2) : ℂ) := by
  rfl

/-- Applying `R_y(2θ)` to `|0⟩` produces `cos θ |0⟩ + sin θ |1⟩`. -/
theorem ryGate_apply_false (θ : ℝ) (y : Fin 1 → Bool) :
    (ryGate (2 * θ) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ => false) =
      if y 0 then (Real.sin θ : ℂ) else (Real.cos θ : ℂ) := by
  rw [ryGate_apply]
  have h2 : 2 * θ / 2 = θ := by ring
  cases h : y 0 <;> simp [h2]

/-- The adjoint of `R_y(α)` is `R_y(-α)`. -/
theorem star_ryGate (α : ℝ) : star (ryGate α) = ryGate (-α) := by
  apply Subtype.ext
  ext y x
  change star ((ryGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) x y) =
    (ryGate (-α) : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x
  have hneg : -α / 2 = -(α / 2) := by ring
  rw [ryGate_apply, ryGate_apply]
  cases y 0 <;> cases x 0 <;>
    simp only [hneg, Real.cos_neg, Real.sin_neg, RCLike.star_def, star_neg,
      Complex.conj_ofReal, Complex.ofReal_neg, neg_neg]

/-- Product of `R_y` rotations adds their angles: `R_y(α) * R_y(β) = R_y(α + β)`. -/
theorem ryGate_mul (α β : ℝ) : ryGate α * ryGate β = ryGate (α + β) := by
  apply Subtype.ext
  ext y x
  rw [Submonoid.coe_mul, Matrix.mul_apply]
  let eqv1 : (Fin 1 → Bool) ≃ Bool := Equiv.funUnique (Fin 1) Bool
  have hsum : (∑ z : Fin 1 → Bool,
      (ryGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y z *
        (ryGate β : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) z x) =
      ∑ b : Bool,
        (ryGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y (fun _ => b) *
          (ryGate β : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => b) x := by
    refine Fintype.sum_equiv eqv1 _ _ fun z => ?_
    have hz : z = fun _ : Fin 1 => eqv1 z := funext fun i => by rw [Fin.eq_zero i]; rfl
    rw [← hz]
  rw [hsum, Fintype.sum_bool]
  have hadd : (α + β) / 2 = α / 2 + β / 2 := by ring
  cases hy : y 0 <;> cases hx : x 0 <;>
    simp only [ryGate_apply, hy, hx, hadd, Real.cos_add, Real.sin_add,
      Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul] <;> ring

/-- Adjoint of a placed gate: replaces its unitary matrix by its conjugate transpose. -/
noncomputable def placedGateAdj {n : ℕ} (g : PlacedGate n) : PlacedGate n :=
  ⟨g.arity, star g.gate, g.wires⟩

/-- The matrix of `placedGateAdj g` is `star g.matrix`. -/
theorem matrix_placedGateAdj {n : ℕ} (g : PlacedGate n) :
    (placedGateAdj g).matrix = star g.matrix := by
  apply Subtype.ext
  ext y x
  change ((placedGateAdj g).matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) y x =
    star ((g.matrix : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) x y)
  simp only [placedGateAdj, PlacedGate.matrix_apply]
  split_ifs with h1 h2 h3
  · rfl
  · exfalso; exact h2 fun j hj => (h1 j hj).symm
  · exfalso; exact h1 fun j hj => (h3 j hj).symm
  · simp

/-- Adjoint (inverse) of a quantum circuit: reverses gate order and takes each gate's adjoint. -/
noncomputable def circuitAdj {n : ℕ} (C : Circuit n) : Circuit n :=
  C.reverse.map placedGateAdj

/-- The length of `circuitAdj C` equals `C.length`. -/
@[simp]
theorem length_circuitAdj {n : ℕ} (C : Circuit n) : (circuitAdj C).length = C.length := by
  simp [circuitAdj]

/-- The matrix of `circuitAdj C` is the adjoint `star (Circuit.matrix C)`. -/
theorem matrix_circuitAdj {n : ℕ} (C : Circuit n) :
    Circuit.matrix (circuitAdj C) = star (Circuit.matrix C) := by
  induction C with
  | nil => simp [circuitAdj]
  | cons g C ih =>
    simp only [circuitAdj, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      Circuit.matrix_append, Circuit.matrix_cons, Circuit.matrix_nil, one_mul, star_mul]
    rw [matrix_placedGateAdj]
    simpa [circuitAdj] using congrArg (fun M => star g.matrix * M) ih

/-- Wire embedding for a single qubit `w : Fin n`. -/
def wire1 {n : ℕ} (w : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => w, fun i j _ => Subsingleton.elim i j⟩

@[simp] theorem wire1_apply {n : ℕ} (w : Fin n) (i : Fin 1) : wire1 w i = w := by rfl

/-- Wire embedding for two distinct qubits `w₀ w₁ : Fin n`. -/
def wire2 {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : Fin 2 ↪ Fin n :=
  ⟨fun i => if i = 0 then w₀ else w₁, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire2_zero {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : wire2 w₀ w₁ h 0 = w₀ := by rfl

@[simp] theorem wire2_one {n : ℕ} (w₀ w₁ : Fin n) (h : w₀ ≠ w₁) : wire2 w₀ w₁ h 1 = w₁ := by rfl

/-- Wire embedding for three pairwise distinct qubits `w₀ w₁ w₂ : Fin n`. -/
def wire3 {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂) (h12 : w₁ ≠ w₂) :
    Fin 3 ↪ Fin n :=
  ⟨fun i => if i = 0 then w₀ else if i = 1 then w₁ else w₂, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] theorem wire3_zero {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂)
    (h12 : w₁ ≠ w₂) : wire3 w₀ w₁ w₂ h01 h02 h12 0 = w₀ := by rfl

@[simp] theorem wire3_one {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂)
    (h12 : w₁ ≠ w₂) : wire3 w₀ w₁ w₂ h01 h02 h12 1 = w₁ := by rfl

@[simp] theorem wire3_two {n : ℕ} (w₀ w₁ w₂ : Fin n) (h01 : w₀ ≠ w₁) (h02 : w₀ ≠ w₂)
    (h12 : w₁ ≠ w₂) : wire3 w₀ w₁ w₂ h01 h02 h12 2 = w₂ := by rfl

/-- A placed single-qubit `X` (NOT) gate on wire `w`. -/
noncomputable def notPlaced {n : ℕ} (w : Fin n) : PlacedGate n :=
  ⟨1, Gate.not, wire1 w⟩

/-- A placed single-qubit `R_y(α)` gate on wire `w`. -/
noncomputable def ryPlaced {n : ℕ} (α : ℝ) (w : Fin n) : PlacedGate n :=
  ⟨1, ryGate α, wire1 w⟩

/-- A placed `CNOT` gate with control `ctrl` and target `tgt`. -/
noncomputable def cnotPlaced {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) : PlacedGate n :=
  ⟨2, Gate.cnot, wire2 ctrl tgt h⟩

/-- A placed `Toffoli` gate with controls `c₀, c₁` and target `tgt`. -/
noncomputable def toffoliPlaced {n : ℕ} (c₀ c₁ tgt : Fin n)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ tgt) (h1t : c₁ ≠ tgt) : PlacedGate n :=
  ⟨3, Gate.toffoli, wire3 c₀ c₁ tgt h01 h0t h1t⟩

/-- A placed controlled-`H` gate with control `ctrl` and target `tgt`. -/
noncomputable def chPlaced {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) : PlacedGate n :=
  ⟨2, Gate.controlled Gate.hadamard, wire2 ctrl tgt h⟩

/-- A placed controlled-`R_y(α)` gate with control `ctrl` and target `tgt`. -/
noncomputable def cryPlaced {n : ℕ} (α : ℝ) (ctrl tgt : Fin n) (h : ctrl ≠ tgt) : PlacedGate n :=
  ⟨2, Gate.controlled (ryGate α), wire2 ctrl tgt h⟩

private theorem not_involutive :
    Function.Involutive (fun (z : Fin 1 → Bool) _ => !z 0) := fun z => by
  funext i; fin_cases i; simp

private theorem cnot_involutive :
    Function.Involutive (fun z : Fin 2 → Bool => Function.update z 1 (xor (z 1) (z 0))) :=
  fun z => by funext i; fin_cases i <;> simp

private theorem toffoli_involutive :
    Function.Involutive
      (fun z : Fin 3 → Bool => Function.update z 2 (xor (z 2) (z 0 && z 1))) :=
  fun z => by funext i; fin_cases i <;> simp

/-- Action of a placed `NOT` gate on a computational basis state: flips bit `w`. -/
theorem eval_notPlaced_ket {n : ℕ} (w : Fin n) (x : Fin n → Bool) :
    (notPlaced w).eval (ket x) = ket (Function.update x w (!x w)) := by
  let f : (Fin 1 → Bool) → Fin 1 → Bool := fun z _ => !z 0
  have h := PlacedGate.eval_ofPerm_ket (not_involutive.toPerm f) (wire1 w) x
  change (PlacedGate.mk 1 (Gate.ofPerm _) (wire1 w)).eval (ket x) = _
  rw [h]
  congr 1
  funext j
  by_cases hj : j = w
  · subst hj
    have hw := splitEquiv_symm_apply_wire (wire1 j)
      (not_involutive.toPerm f (x ∘ wire1 j)) (splitEquiv (wire1 j) x).2 0
    simpa [f] using hw
  · have hnot : ¬∃ i, wire1 w i = j := by rintro ⟨i, hi⟩; exact hj hi.symm
    rw [splitEquiv_symm_apply_of_not _ _ _ j hnot]
    simp [hj]

/-- Action of a placed `CNOT` gate on a computational basis state: flips `tgt` iff `x ctrl`. -/
theorem eval_cnotPlaced_ket {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) (x : Fin n → Bool) :
    (cnotPlaced ctrl tgt h).eval (ket x) =
      ket (Function.update x tgt (xor (x tgt) (x ctrl))) := by
  let f : (Fin 2 → Bool) → Fin 2 → Bool := fun z => Function.update z 1 (xor (z 1) (z 0))
  have hperm := PlacedGate.eval_ofPerm_ket (cnot_involutive.toPerm f) (wire2 ctrl tgt h) x
  change (PlacedGate.mk 2 (Gate.ofPerm _) (wire2 ctrl tgt h)).eval (ket x) = _
  rw [hperm]
  congr 1
  funext j
  by_cases hjc : j = ctrl
  · subst hjc
    have h0 := splitEquiv_symm_apply_wire (wire2 j tgt h)
      (cnot_involutive.toPerm f (x ∘ wire2 j tgt h)) (splitEquiv (wire2 j tgt h) x).2 0
    simpa [f, h] using h0
  · by_cases hjt : j = tgt
    · subst hjt
      have h1 := splitEquiv_symm_apply_wire (wire2 ctrl j h)
        (cnot_involutive.toPerm f (x ∘ wire2 ctrl j h)) (splitEquiv (wire2 ctrl j h) x).2 1
      simpa [f] using h1
    · have hnot : ¬∃ i, wire2 ctrl tgt h i = j := by
        rintro ⟨i, hi⟩; fin_cases i
        · exact hjc hi.symm
        · exact hjt hi.symm
      rw [splitEquiv_symm_apply_of_not _ _ _ j hnot]
      simp [hjt]

/-- Action of a placed `Toffoli` gate on a computational basis state:
flips `tgt` iff `x c₀ && x c₁`. -/
theorem eval_toffoliPlaced_ket {n : ℕ} (c₀ c₁ tgt : Fin n)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ tgt) (h1t : c₁ ≠ tgt) (x : Fin n → Bool) :
    (toffoliPlaced c₀ c₁ tgt h01 h0t h1t).eval (ket x) =
      ket (Function.update x tgt (xor (x tgt) (x c₀ && x c₁))) := by
  let f : (Fin 3 → Bool) → Fin 3 → Bool :=
    fun z => Function.update z 2 (xor (z 2) (z 0 && z 1))
  have hperm := PlacedGate.eval_ofPerm_ket
    (toffoli_involutive.toPerm f) (wire3 c₀ c₁ tgt h01 h0t h1t) x
  change (PlacedGate.mk 3 (Gate.ofPerm _) (wire3 c₀ c₁ tgt h01 h0t h1t)).eval (ket x) = _
  rw [hperm]
  congr 1
  funext j
  by_cases hj0 : j = c₀
  · subst hj0
    have hw := splitEquiv_symm_apply_wire (wire3 j c₁ tgt h01 h0t h1t)
      (toffoli_involutive.toPerm f (x ∘ wire3 j c₁ tgt h01 h0t h1t))
      (splitEquiv (wire3 j c₁ tgt h01 h0t h1t) x).2 0
    simpa [f, h0t] using hw
  · by_cases hj1 : j = c₁
    · subst hj1
      have hw := splitEquiv_symm_apply_wire (wire3 c₀ j tgt h01 h0t h1t)
        (toffoli_involutive.toPerm f (x ∘ wire3 c₀ j tgt h01 h0t h1t))
        (splitEquiv (wire3 c₀ j tgt h01 h0t h1t) x).2 1
      simpa [f, h1t] using hw
    · by_cases hjt : j = tgt
      · subst hjt
        have hw := splitEquiv_symm_apply_wire (wire3 c₀ c₁ j h01 h0t h1t)
          (toffoli_involutive.toPerm f (x ∘ wire3 c₀ c₁ j h01 h0t h1t))
          (splitEquiv (wire3 c₀ c₁ j h01 h0t h1t) x).2 2
        simpa [f] using hw
      · have hnot : ¬∃ i, wire3 c₀ c₁ tgt h01 h0t h1t i = j := by
          rintro ⟨i, hi⟩; fin_cases i
          · exact hj0 hi.symm
          · exact hj1 hi.symm
          · exact hjt hi.symm
        rw [splitEquiv_symm_apply_of_not _ _ _ j hnot]
        simp [hjt]

/-- Action of any single-qubit gate `V` placed on wire `w` on a computational basis state `|x⟩`. -/
theorem eval_singleGate_ket {n : ℕ} (V : Gate 1) (w : Fin n) (x : Fin n → Bool) :
    (PlacedGate.mk 1 V (wire1 w)).eval (ket x) =
      ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x w)) •
        ket (Function.update x w false) +
      ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x w)) •
        ket (Function.update x w true) := by
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  split_ifs with hoff
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hoff' : ∀ j, j ≠ w → z j = x j := fun j hj =>
      hoff j (by rintro ⟨i, hi⟩; exact hj (by simpa using hi.symm))
    have hzf : (z = Function.update x w false) ↔ z w = false := by
      constructor
      · intro hz; rw [hz]; simp
      · intro hz; funext j; by_cases hj : j = w
        · subst hj; simpa using hz
        · simp [hj, hoff' j hj]
    have hzt : (z = Function.update x w true) ↔ z w = true := by
      constructor
      · intro hz; rw [hz]; simp
      · intro hz; funext j; by_cases hj : j = w
        · subst hj; simpa using hz
        · simp [hj, hoff' j hj]
    rw [if_congr hzf rfl rfl, if_congr hzt rfl rfl]
    have hzw : z ∘ wire1 w = fun _ => z w := funext fun _ => rfl
    have hxw : x ∘ wire1 w = fun _ => x w := funext fun _ => rfl
    change (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (z ∘ wire1 w) (x ∘ wire1 w) = _
    rw [hzw, hxw]
    cases hz : z w <;> simp
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    have hnf : z ≠ Function.update x w false := by
      intro hz; apply hoff; intro j hj
      have hjw : j ≠ w := fun h1 => hj ⟨0, by simp [h1]⟩
      rw [hz, Function.update_of_ne hjw]
    have hnt : z ≠ Function.update x w true := by
      intro hz; apply hoff; intro j hj
      have hjw : j ≠ w := fun h1 => hj ⟨0, by simp [h1]⟩
      rw [hz, Function.update_of_ne hjw]
    simp only [hnf, hnt, ↓reduceIte, mul_zero, add_zero]

/-- Action of a placed `R_y(α)` gate on a computational basis state `|x⟩`. -/
theorem eval_ryPlaced_ket {n : ℕ} (α : ℝ) (w : Fin n) (x : Fin n → Bool) :
    (ryPlaced α w).eval (ket x) =
      (if x w then (-Real.sin (α / 2) : ℂ) else (Real.cos (α / 2) : ℂ)) •
        ket (Function.update x w false) +
      (if x w then (Real.cos (α / 2) : ℂ) else (Real.sin (α / 2) : ℂ)) •
        ket (Function.update x w true) := by
  have h := eval_singleGate_ket (ryGate α) w x
  change (PlacedGate.mk 1 (ryGate α) (wire1 w)).eval (ket x) = _
  rw [h, ryGate_apply, ryGate_apply]
  cases x w <;> simp

/-- Action of a placed controlled-`V` gate on a computational basis state `|x⟩`. -/
theorem eval_controlled_ket {n : ℕ} (V : Gate 1) (ctrl tgt : Fin n) (h : ctrl ≠ tgt)
    (x : Fin n → Bool) :
    (PlacedGate.mk 2 (Gate.controlled V) (wire2 ctrl tgt h)).eval (ket x) =
      if x ctrl then
        ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => false) (fun _ => x tgt)) •
          ket (Function.update x tgt false) +
        ((V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => true) (fun _ => x tgt)) •
          ket (Function.update x tgt true)
      else ket x := by
  ext z
  rw [PlacedGate.eval_ket_apply, PlacedGate.matrix_apply]
  split_ifs with hoff hxc hxc'
  · have hcomp : (Gate.controlled V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (z ∘ wire2 ctrl tgt h) (x ∘ wire2 ctrl tgt h) =
        if z ctrl = x ctrl then
          (V : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) (fun _ => z tgt) (fun _ => x tgt)
        else 0 := by
      rw [Gate.controlled_apply]
      simp [hxc]
    change (Gate.controlled V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (z ∘ wire2 ctrl tgt h) (x ∘ wire2 ctrl tgt h) = _
    rw [hcomp]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ket_apply]
    by_cases hzc : z ctrl = x ctrl
    · simp only [hzc, ↓reduceIte]
      have hzf : (z = Function.update x tgt false) ↔ z tgt = false := by
        constructor
        · intro hz; rw [hz]; simp
        · intro hz; funext j
          by_cases hjt : j = tgt
          · subst hjt; simpa using hz
          · rw [Function.update_of_ne hjt]
            by_cases hjc : j = ctrl
            · subst hjc; exact hzc
            · exact hoff j (by rintro ⟨i, hi⟩; fin_cases i <;> simp_all)
      have hzt : (z = Function.update x tgt true) ↔ z tgt = true := by
        constructor
        · intro hz; rw [hz]; simp
        · intro hz; funext j
          by_cases hjt : j = tgt
          · subst hjt; simpa using hz
          · rw [Function.update_of_ne hjt]
            by_cases hjc : j = ctrl
            · subst hjc; exact hzc
            · exact hoff j (by rintro ⟨i, hi⟩; fin_cases i <;> simp_all)
      rw [if_congr hzf rfl rfl, if_congr hzt rfl rfl]
      cases hz : z tgt <;> simp
    · simp only [hzc, ↓reduceIte]
      have hnf : z ≠ Function.update x tgt false := by
        intro hz; apply hzc; rw [hz, Function.update_of_ne h]
      have hnt : z ≠ Function.update x tgt true := by
        intro hz; apply hzc; rw [hz, Function.update_of_ne h]
      simp [hnf, hnt]
  · have hxcf : x ctrl = false := Bool.eq_false_iff.mpr hxc
    have hcomp : (Gate.controlled V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (z ∘ wire2 ctrl tgt h) (x ∘ wire2 ctrl tgt h) =
        if z ctrl = x ctrl then if z tgt = x tgt then 1 else 0 else 0 := by
      rw [Gate.controlled_apply]
      simp [hxcf]
    change (Gate.controlled V : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ)
        (z ∘ wire2 ctrl tgt h) (x ∘ wire2 ctrl tgt h) = _
    rw [hcomp, ket_apply]
    by_cases hzc : z ctrl = x ctrl
    · simp only [hzc, ↓reduceIte]
      have hzx : (z = x) ↔ z tgt = x tgt := by
        constructor
        · intro hz; rw [hz]
        · intro hz; funext j
          by_cases hjt : j = tgt
          · subst hjt; exact hz
          · by_cases hjc : j = ctrl
            · subst hjc; exact hzc
            · exact hoff j (by rintro ⟨i, hi⟩; fin_cases i <;> simp_all)
      rw [if_congr hzx rfl rfl]
    · have hnx : z ≠ x := by intro hz; apply hzc; rw [hz]
      simp [hzc, hnx]
  · have hnf : z ≠ Function.update x tgt false := by
      intro hz; apply hoff; intro j hj
      have hjt : j ≠ tgt := fun h1 => hj ⟨1, by simp [h1]⟩
      rw [hz, Function.update_of_ne hjt]
    have hnt : z ≠ Function.update x tgt true := by
      intro hz; apply hoff; intro j hj
      have hjt : j ≠ tgt := fun h1 => hj ⟨1, by simp [h1]⟩
      rw [hz, Function.update_of_ne hjt]
    simp [hnf, hnt]
  · have hnx : z ≠ x := by intro hz; apply hoff; intro j _; rw [hz]
    simp [hnx]

/-- Action of a placed controlled-Hadamard gate on a computational basis state `|x⟩`. -/
theorem eval_chPlaced_ket {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) (x : Fin n → Bool) :
    (chPlaced ctrl tgt h).eval (ket x) =
      if x ctrl then
        ((Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => false) (fun _ => x tgt)) •
          ket (Function.update x tgt false) +
        ((Gate.hadamard : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => true) (fun _ => x tgt)) •
          ket (Function.update x tgt true)
      else ket x :=
  eval_controlled_ket Gate.hadamard ctrl tgt h x

/-- Action of a placed controlled-`R_y(α)` gate on a computational basis state `|x⟩`. -/
theorem eval_cryPlaced_ket {n : ℕ} (α : ℝ) (ctrl tgt : Fin n) (h : ctrl ≠ tgt)
    (x : Fin n → Bool) :
    (cryPlaced α ctrl tgt h).eval (ket x) =
      if x ctrl then
        ((ryGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => false) (fun _ => x tgt)) •
          ket (Function.update x tgt false) +
        ((ryGate α : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
            (fun _ => true) (fun _ => x tgt)) •
          ket (Function.update x tgt true)
      else ket x :=
  eval_controlled_ket (ryGate α) ctrl tgt h x

/-- Exact 1-CNOT decomposition of a controlled-Hadamard gate:
`CH(ctrl, tgt) = R_y(-π/4)[tgt] ∘ CNOT(ctrl, tgt) ∘ R_y(π/4)[tgt]`,
giving `1` CNOT gate per `CH` (and hence `4n` CNOTs in Table 1 for Modified-LCU). -/
noncomputable def chDecompCircuit {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) : Circuit n :=
  [ryPlaced (π / 4) tgt, cnotPlaced ctrl tgt h, ryPlaced (-(π / 4)) tgt]

/-- The 1-CNOT decomposition `chDecompCircuit` has the exact same unitary matrix as
`Gate.controlled Gate.hadamard`. -/
theorem matrix_chDecompCircuit {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    Circuit.matrix (chDecompCircuit ctrl tgt h) = (chPlaced ctrl tgt h).matrix := by
  have hpi4 : Real.sin (π / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.sin_pi_div_four]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [h2]
    rw [Real.sq_sqrt (by norm_num)]
  have hpi4_cos : Real.cos (π / 4) = (Real.sqrt 2)⁻¹ := by
    rw [Real.cos_pi_div_four, ← Real.sin_pi_div_four, hpi4]
  have h2sin : 2 * Real.sin (π / 8) * Real.cos (π / 8) = (Real.sqrt 2)⁻¹ := by
    have hmul : 2 * (π / 8) = π / 4 := by ring
    rw [← Real.sin_two_mul, hmul, hpi4]
  have h2cos : Real.cos (π / 8) ^ 2 - Real.sin (π / 8) ^ 2 = (Real.sqrt 2)⁻¹ := by
    have hmul : 2 * (π / 8) = π / 4 := by ring
    rw [← Real.cos_two_mul', hmul, hpi4_cos]
  have hcs : Real.cos (π / 8) ^ 2 + Real.sin (π / 8) ^ 2 = 1 := Real.cos_sq_add_sin_sq (π / 8)
  have hdiv : -(π / 4) / 2 = -(π / 8) := by ring
  have hdiv2 : π / 4 / 2 = π / 8 := by ring
  have heval : ∀ x : Fin n → Bool,
      Circuit.eval (chDecompCircuit ctrl tgt h) (ket x) = (chPlaced ctrl tgt h).eval (ket x) := by
    intro x
    simp only [chDecompCircuit, Circuit.eval_cons, Circuit.eval_nil]
    rw [eval_ryPlaced_ket, map_add, map_smul, map_smul, eval_cnotPlaced_ket, eval_cnotPlaced_ket]
    simp only [Function.update_of_ne h, Function.update_self, Function.update_idem,
      map_add, map_smul]
    rw [eval_ryPlaced_ket, eval_ryPlaced_ket]
    have hch := eval_controlled_ket Gate.hadamard ctrl tgt h x
    change _ = (PlacedGate.mk 2 (Gate.controlled Gate.hadamard) (wire2 ctrl tgt h)).eval (ket x)
    rw [hch]
    simp only [Function.update_self, Function.update_idem, hdiv, hdiv2, Real.cos_neg, Real.sin_neg,
      Gate.hadamard_apply]
    cases hxc : x ctrl <;> cases hxt : x tgt <;>
      simp only [Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte,
        one_mul, neg_one_mul, Complex.ofReal_neg, Complex.ofReal_inv, neg_neg]
    · have hu : Function.update x tgt false = x := Function.update_eq_self_iff.mpr hxt.symm
      rw [hu, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      ext z
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (Real.cos (π / 8) : ℂ) * (Real.cos (π / 8) : ℂ) +
          (Real.sin (π / 8) : ℂ) * (Real.sin (π / 8) : ℂ) = 1 := by
        exact_mod_cast (by linarith [hcs] :
          Real.cos (π / 8) * Real.cos (π / 8) + Real.sin (π / 8) * Real.sin (π / 8) = 1)
      linear_combination (ket x).ofLp z * h1
    · have hu : Function.update x tgt true = x := Function.update_eq_self_iff.mpr hxt.symm
      rw [hu, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      ext z
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h1 : (Real.sin (π / 8) : ℂ) * (Real.sin (π / 8) : ℂ) +
          (Real.cos (π / 8) : ℂ) * (Real.cos (π / 8) : ℂ) = 1 := by
        exact_mod_cast (by linarith [hcs] :
          Real.sin (π / 8) * Real.sin (π / 8) + Real.cos (π / 8) * Real.cos (π / 8) = 1)
      linear_combination (ket x).ofLp z * h1
    · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      ext z
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ha : (Real.cos (π / 8) : ℂ) * (Real.sin (π / 8) : ℂ) +
          (Real.sin (π / 8) : ℂ) * (Real.cos (π / 8) : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
        exact_mod_cast (by linarith [h2sin] :
          Real.cos (π / 8) * Real.sin (π / 8) + Real.sin (π / 8) * Real.cos (π / 8) =
            (Real.sqrt 2)⁻¹)
      have hb : (Real.cos (π / 8) : ℂ) * (Real.cos (π / 8) : ℂ) +
          (Real.sin (π / 8) : ℂ) * (-(Real.sin (π / 8) : ℂ)) = ((Real.sqrt 2)⁻¹ : ℂ) := by
        exact_mod_cast (by linarith [h2cos] :
          Real.cos (π / 8) * Real.cos (π / 8) + Real.sin (π / 8) * (-Real.sin (π / 8)) =
            (Real.sqrt 2)⁻¹)
      linear_combination (ket (Function.update x tgt false)).ofLp z * ha +
        (ket (Function.update x tgt true)).ofLp z * hb
    · rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      ext z
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have ha' : (-(Real.sin (π / 8) : ℂ)) * (Real.sin (π / 8) : ℂ) +
          (Real.cos (π / 8) : ℂ) * (Real.cos (π / 8) : ℂ) = ((Real.sqrt 2)⁻¹ : ℂ) := by
        exact_mod_cast (by linarith [h2cos] :
          (-Real.sin (π / 8)) * Real.sin (π / 8) + Real.cos (π / 8) * Real.cos (π / 8) =
            (Real.sqrt 2)⁻¹)
      have hb : (-(Real.sin (π / 8) : ℂ)) * (Real.cos (π / 8) : ℂ) +
          (Real.cos (π / 8) : ℂ) * (-(Real.sin (π / 8) : ℂ)) = -((Real.sqrt 2)⁻¹ : ℂ) := by
        exact_mod_cast (by linarith [h2sin] :
          (-Real.sin (π / 8)) * Real.cos (π / 8) + Real.cos (π / 8) * (-Real.sin (π / 8)) =
            -(Real.sqrt 2)⁻¹)
      linear_combination (ket (Function.update x tgt false)).ofLp z * ha' +
        (ket (Function.update x tgt true)).ofLp z * hb
  apply Subtype.ext
  ext y x
  have hxy := congrArg (fun ψ : Qubits n => ψ.ofLp y) (heval x)
  simpa only [Circuit.eval_ket_apply, PlacedGate.eval_ket_apply] using hxy

/-- Multi-controlled NOT gate on `k + 1` qubits (`k` controls matching `pat`, flipping
qubit `k`). -/
noncomputable def mcnotGate (k : ℕ) (pat : Fin k → Bool) : Gate (k + 1) :=
  Gate.ofInvolutive
    (fun x => Function.update x (Fin.last k)
      (xor (x (Fin.last k)) (decide (∀ i : Fin k, x i.castSucc = pat i))))
    (by
      intro x
      funext j
      by_cases hj : j = Fin.last k
      · subst hj
        simp
      · simp [hj])

/-- Action of `mcnotGate k pat` placed on `A : Fin (k + 1) ↪ Fin n` on a basis state `|x⟩`. -/
theorem eval_mcnotGate_ket {n k : ℕ} (pat : Fin k → Bool) (A : Fin (k + 1) ↪ Fin n)
    (x : Fin n → Bool) :
    (PlacedGate.mk (k + 1) (mcnotGate k pat) A).eval (ket x) =
      ket (Function.update x (A (Fin.last k))
        (xor (x (A (Fin.last k))) (decide (∀ i : Fin k, x (A i.castSucc) = pat i)))) := by
  unfold mcnotGate Gate.ofInvolutive
  rw [PlacedGate.eval_ofPerm_ket]
  congr 1
  funext j
  by_cases hj : ∃ i : Fin (k + 1), A i = j
  · rcases hj with ⟨i, rfl⟩
    rw [splitEquiv_symm_apply_wire]
    by_cases hi : i = Fin.last k
    · subst hi
      simp [Function.Involutive.toPerm]
    · have hne : A i ≠ A (Fin.last k) := fun h => hi (A.injective h)
      simp [Function.Involutive.toPerm, hi, hne]
  · rw [splitEquiv_symm_apply_of_not _ _ _ j hj]
    have hne : j ≠ A (Fin.last k) := fun h => hj ⟨Fin.last k, h.symm⟩
    simp [hne]

/-! ### Semantic gate counters on `Cslib.Quantum.Circuit` -/

/-- The number of `Toffoli` gates (`Cslib.Quantum.Gate.toffoli`) in a quantum circuit `C`. -/
noncomputable def toffoliCount {n : ℕ} (C : Circuit n) : ℕ := by
  classical
  exact C.countP fun g => decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨3, Gate.toffoli⟩)

/-- The number of `CNOT` gates (`Cslib.Quantum.Gate.cnot`) in a quantum circuit `C`. -/
noncomputable def cnotCount {n : ℕ} (C : Circuit n) : ℕ := by
  classical
  exact C.countP fun g => decide ((⟨g.arity, g.gate⟩ : Σ k, Gate k) = ⟨2, Gate.cnot⟩)

/-- `toffoliCount` on the empty circuit is `0`. -/
@[simp]
theorem toffoliCount_nil {n : ℕ} : toffoliCount ([] : Circuit n) = 0 := by
  simp [toffoliCount]

/-- `cnotCount` on the empty circuit is `0`. -/
@[simp]
theorem cnotCount_nil {n : ℕ} : cnotCount ([] : Circuit n) = 0 := by
  simp [cnotCount]

/-- `toffoliCount` is additive under circuit concatenation. -/
@[simp]
theorem toffoliCount_append {n : ℕ} (C D : Circuit n) :
    toffoliCount (C ++ D) = toffoliCount C + toffoliCount D := by
  classical
  simp [toffoliCount, List.countP_append]

/-- `cnotCount` is additive under circuit concatenation. -/
@[simp]
theorem cnotCount_append {n : ℕ} (C D : Circuit n) :
    cnotCount (C ++ D) = cnotCount C + cnotCount D := by
  classical
  simp [cnotCount, List.countP_append]

/-- `toffoliCount` is invariant under wire reindexing `Circuit.mapWires`. -/
@[simp]
theorem toffoliCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    toffoliCount (Circuit.mapWires e C) = toffoliCount C := by
  classical
  change (C.map (PlacedGate.mapWires e)).countP _ = C.countP _
  rw [List.countP_map]
  rfl

/-- `cnotCount` is invariant under wire reindexing `Circuit.mapWires`. -/
@[simp]
theorem cnotCount_mapWires {m N : ℕ} (e : Fin m ↪ Fin N) (C : Circuit m) :
    cnotCount (Circuit.mapWires e C) = cnotCount C := by
  classical
  change (C.map (PlacedGate.mapWires e)).countP _ = C.countP _
  rw [List.countP_map]
  rfl

private theorem star_ofInvolutive {k : ℕ} (f : (Fin k → Bool) → Fin k → Bool)
    (hf : Function.Involutive f) :
    star (Gate.ofInvolutive f hf) = Gate.ofInvolutive f hf := by
  apply Subtype.ext
  ext y x
  change star ((Gate.ofPerm (hf.toPerm f) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) x y) =
    (Gate.ofPerm (hf.toPerm f) : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) y x
  rw [Gate.ofPerm_apply, Gate.ofPerm_apply]
  split_ifs with h1 h2 h3
  · simp
  · exfalso; exact h2 (by rw [h1]; exact (hf y).symm)
  · exfalso; exact h1 (by rw [h3]; exact (hf x).symm)
  · simp

/-- `Gate.toffoli` is self-adjoint (`star Gate.toffoli = Gate.toffoli`). -/
theorem star_toffoli : star Gate.toffoli = Gate.toffoli :=
  star_ofInvolutive _ toffoli_involutive

/-- `Gate.cnot` is self-adjoint (`star Gate.cnot = Gate.cnot`). -/
theorem star_cnot : star Gate.cnot = Gate.cnot :=
  star_ofInvolutive _ cnot_involutive

private theorem sigma_star_eq_iff {n k : ℕ} {U : Gate k} (hU : star U = U) (g : PlacedGate n) :
    ((⟨(placedGateAdj g).arity, (placedGateAdj g).gate⟩ : Σ j, Gate j) = ⟨k, U⟩) ↔
      ((⟨g.arity, g.gate⟩ : Σ j, Gate j) = ⟨k, U⟩) := by
  rcases g with ⟨m, gate, wires⟩
  simp only [placedGateAdj, Sigma.mk.inj_iff]
  constructor
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [heq_eq_eq] at h ⊢
    calc gate = star (star gate) := (star_star gate).symm
      _ = star U := congrArg star h
      _ = U := hU
  · rintro ⟨rfl, h⟩
    refine ⟨rfl, ?_⟩
    rw [heq_eq_eq] at h ⊢
    rw [h, hU]

/-- `toffoliCount` is preserved by `circuitAdj`. -/
@[simp]
theorem toffoliCount_circuitAdj {n : ℕ} (C : Circuit n) :
    toffoliCount (circuitAdj C) = toffoliCount C := by
  classical
  simp only [toffoliCount, circuitAdj, List.countP_map, List.countP_reverse]
  refine List.countP_congr fun g _ => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact sigma_star_eq_iff star_toffoli g

/-- `cnotCount` is preserved by `circuitAdj`. -/
@[simp]
theorem cnotCount_circuitAdj {n : ℕ} (C : Circuit n) :
    cnotCount (circuitAdj C) = cnotCount C := by
  classical
  simp only [cnotCount, circuitAdj, List.countP_map, List.countP_reverse]
  refine List.countP_congr fun g _ => ?_
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact sigma_star_eq_iff star_cnot g

/-- A single placed `Toffoli` gate has `toffoliCount = 1`. -/
@[simp]
theorem toffoliCount_toffoliPlaced {n : ℕ} (c₀ c₁ tgt : Fin n)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ tgt) (h1t : c₁ ≠ tgt) :
    toffoliCount [toffoliPlaced c₀ c₁ tgt h01 h0t h1t] = 1 := by
  classical
  simp [toffoliCount, toffoliPlaced]

/-- A single placed `Toffoli` gate has `cnotCount = 0`. -/
@[simp]
theorem cnotCount_toffoliPlaced {n : ℕ} (c₀ c₁ tgt : Fin n)
    (h01 : c₀ ≠ c₁) (h0t : c₀ ≠ tgt) (h1t : c₁ ≠ tgt) :
    cnotCount [toffoliPlaced c₀ c₁ tgt h01 h0t h1t] = 0 := by
  classical
  simp [cnotCount, toffoliPlaced]

/-- A single placed `CNOT` gate has `cnotCount = 1`. -/
@[simp]
theorem cnotCount_cnotPlaced {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    cnotCount [cnotPlaced ctrl tgt h] = 1 := by
  classical
  simp [cnotCount, cnotPlaced]

/-- A single placed `CNOT` gate has `toffoliCount = 0`. -/
@[simp]
theorem toffoliCount_cnotPlaced {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    toffoliCount [cnotPlaced ctrl tgt h] = 0 := by
  classical
  simp [toffoliCount, cnotPlaced]

/-- A single placed `NOT` gate has `toffoliCount = 0`. -/
@[simp]
theorem toffoliCount_notPlaced {n : ℕ} (w : Fin n) :
    toffoliCount [notPlaced w] = 0 := by
  classical
  simp [toffoliCount, notPlaced]

/-- A single placed `NOT` gate has `cnotCount = 0`. -/
@[simp]
theorem cnotCount_notPlaced {n : ℕ} (w : Fin n) :
    cnotCount [notPlaced w] = 0 := by
  classical
  simp [cnotCount, notPlaced]

/-- A single placed `R_y` gate has `toffoliCount = 0`. -/
@[simp]
theorem toffoliCount_ryPlaced {n : ℕ} (α : ℝ) (w : Fin n) :
    toffoliCount [ryPlaced α w] = 0 := by
  classical
  simp [toffoliCount, ryPlaced]

/-- A single placed `R_y` gate has `cnotCount = 0`. -/
@[simp]
theorem cnotCount_ryPlaced {n : ℕ} (α : ℝ) (w : Fin n) :
    cnotCount [ryPlaced α w] = 0 := by
  classical
  simp [cnotCount, ryPlaced]

/-- The 1-CNOT `CH` decomposition uses `0` Toffoli gates. -/
@[simp]
theorem toffoliCount_chDecompCircuit {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    toffoliCount (chDecompCircuit ctrl tgt h) = 0 := by
  classical
  simp [chDecompCircuit, toffoliCount, ryPlaced, cnotPlaced]

/-- The 1-CNOT `CH` decomposition uses exactly `1` CNOT gate. -/
@[simp]
theorem cnotCount_chDecompCircuit {n : ℕ} (ctrl tgt : Fin n) (h : ctrl ≠ tgt) :
    cnotCount (chDecompCircuit ctrl tgt h) = 1 := by
  classical
  simp [chDecompCircuit, cnotCount, ryPlaced, cnotPlaced]

end Papers.arxiv_2105_06230
