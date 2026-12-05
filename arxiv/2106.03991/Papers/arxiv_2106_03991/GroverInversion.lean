module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Draper, "Quantum Computers Can
   Find Quadratic Nonresidues in Deterministic Polynomial Time", arXiv:2106.03991,
   https://arxiv.org/abs/2106.03991. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
public import CslibFrontier.Computability.Circuit.Quantum.PhaseOracle
public import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Grover's Inversion About the Mean on Complex States

Formalizes Section 3 (`main.tex`, lines 177–249) of
Thomas G. Draper, *Quantum Computers Can Find Quadratic Nonresidues in Deterministic Polynomial
Time* (`arXiv:2106.03991`):

## Main definitions

* `Papers.arxiv_2106_03991.bitInnerNat`: binary inner product `x · y` on `n`-bit strings.
* `Papers.arxiv_2106_03991.amplitudeMean`: the mean `(1 / 2 ^ n) ∑ x, α_x` of an `n`-qubit
  complex quantum state (`main.tex:186`).
* `Papers.arxiv_2106_03991.uniformQubits`: the equal superposition `2 ^ (-n / 2) ∑ |x⟩`.
* `Papers.arxiv_2106_03991.hadamardTransform`: the `n`-qubit Quantum Hadamard Transform
  `H^{⊗ n}` via `Cslib.Quantum.hadamardCodes`.
* `Papers.arxiv_2106_03991.negateZero`: the operator negating `|0^n⟩` (`main.tex:195-198`).
* `Papers.arxiv_2106_03991.invertAboutMean`: the 5-step complex inversion about the mean
  (`main.tex:188-210`).
* `Papers.arxiv_2106_03991.groverDiffusionCodes`, `groverInversionCircuit`: explicit
  `Cslib.Quantum.Circuit` implementations using `hadamardCodes`, `reflectZeroCodes`, and global
  phase `-1`.

## Main results

* `eval_hadamardCodes_ket_general`: general action of a Hadamard layer on an arbitrary basis
  state `|X⟩` (`main.tex:192-194`).
* `hadamardTransform_apply`: explicit formula for Step 2 (`main.tex:192-194`).
* `negateZero_hadamardTransform_apply`: explicit formula for Step 3 (`main.tex:195-198`).
* `hadamardTransform_negateZero_hadamardTransform_apply`: explicit formula for Step 4
  (`main.tex:199-202`).
* `invertAboutMean_apply`: Step 5 (`main.tex:203-210`), proving `α_x ↦ 2 * ᾱ - α_x` for all
  complex quantum states.
* `eval_groverInversionCircuit_apply`: exact circuit realization of inversion about the mean on
  the first `n` qubits of an `m`-qubit register with `n + 1` zeroed scratch qubits.
* `grover_four_states_mean`, `grover_four_states_final`, `grover_four_states_measure_two`:
  Section 3.2 (`main.tex:213-249`), verifying Grover's algorithm on `4` states with marked
  state `|2⟩` yields `|2⟩` with probability `1` after a single iteration.
-/

public section

namespace Papers.arxiv_2106_03991

open Cslib.Quantum Cslib.BitString Finset

/-! ### Binary inner product and amplitude mean -/

/-- The binary inner product `x · y` (as a natural number, counting positions where both bits
are `true`). -/
def bitInnerNat {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i && y i).card

/-- `bitInnerNat` is symmetric. -/
theorem bitInnerNat_comm {n : ℕ} (x y : Fin n → Bool) : bitInnerNat x y = bitInnerNat y x := by
  simp only [bitInnerNat, Bool.and_comm]

/-- `bitInnerNat` with the all-false string is `0`. -/
@[simp] theorem bitInnerNat_false_left {n : ℕ} (y : Fin n → Bool) :
    bitInnerNat (fun _ ↦ false) y = 0 := by
  simp [bitInnerNat]

/-- `bitInnerNat` with the all-false string on the right is `0`. -/
@[simp] theorem bitInnerNat_false_right {n : ℕ} (x : Fin n → Bool) :
    bitInnerNat x (fun _ ↦ false) = 0 := by
  simp [bitInnerNat]

private theorem neg_one_pow_bitInnerNat_eq_prod {n : ℕ} (x y : Fin n → Bool) :
    (-1 : ℂ) ^ bitInnerNat x y = ∏ i : Fin n, (if x i && y i then (-1 : ℂ) else 1) := by
  rw [bitInnerNat, ← Finset.prod_filter, Finset.prod_const]

private theorem sum_neg_one_pow_bitInnerNat {n : ℕ} (x y : Fin n → Bool) :
    ∑ z : Fin n → Bool, (-1 : ℂ) ^ bitInnerNat x z * (-1 : ℂ) ^ bitInnerNat z y =
      if x = y then ((2 ^ n : ℕ) : ℂ) else 0 := by
  have hterm (z : Fin n → Bool) :
      (-1 : ℂ) ^ bitInnerNat x z * (-1 : ℂ) ^ bitInnerNat z y =
        ∏ i : Fin n, (if (x i ^^ y i) && z i then (-1 : ℂ) else 1) := by
    rw [neg_one_pow_bitInnerNat_eq_prod, neg_one_pow_bitInnerNat_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    cases x i <;> cases y i <;> cases z i <;> norm_num
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin n) (b : Bool) ↦ if (x i ^^ y i) && b then (-1 : ℂ) else 1)]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Bool.xor_self, Bool.false_and, Fintype.sum_bool]
    norm_num
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin n, x i ≠ y i := by
      by_contra hall
      push Not at hall
      exact hxy (funext hall)
    obtain ⟨i, hi⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hxor : (x i ^^ y i) = true := by cases hx : x i <;> cases hy : y i <;> simp_all
    simp [hxor]

/-- The mean of the complex amplitudes of an `n`-qubit quantum state (`main.tex:186`):
`ᾱ = (1 / 2 ^ n) ∑ x, α_x`. -/
noncomputable def amplitudeMean {n : ℕ} (ψ : Qubits n) : ℂ :=
  ((2 ^ n : ℕ) : ℂ)⁻¹ * ∑ x : Fin n → Bool, ψ.ofLp x

/-- Explicit sum characterization of `amplitudeMean`. -/
theorem amplitudeMean_eq_inv_mul_sum {n : ℕ} (ψ : Qubits n) :
    amplitudeMean ψ = ((2 ^ n : ℕ) : ℂ)⁻¹ * ∑ x : Fin n → Bool, ψ.ofLp x := by
  rfl

/-- The equal superposition `2 ^ (-n / 2) ∑_{x} |x⟩` on `n` qubits. -/
noncomputable def uniformQubits (n : ℕ) : Qubits n :=
  WithLp.toLp 2 fun _ : Fin n → Bool ↦ (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ)

/-- Coordinate value of `uniformQubits n`. -/
@[simp] theorem uniformQubits_apply (n : ℕ) (x : Fin n → Bool) :
    (uniformQubits n).ofLp x = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  rfl

/-- `uniformQubits n` is a unit vector. -/
theorem norm_uniformQubits (n : ℕ) : ‖uniformQubits n‖ = 1 := by
  have hsq : ‖uniformQubits n‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [uniformQubits_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_bool]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
      Nat.cast_ofNat]
    have h2 : ((2 : ℝ) ^ n) ≠ 0 := by positivity
    field_simp [h2]
  nlinarith [norm_nonneg (uniformQubits n)]

private theorem real_sqrt_two_pow (n : ℕ) : Real.sqrt ((2 : ℝ) ^ n) = (Real.sqrt 2) ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, Real.sqrt_mul (by positivity), ih, pow_succ]

/-- `uniformQubits n` expressed via `((√2)⁻¹) ^ n`. -/
theorem uniformQubits_apply_eq_pow (n : ℕ) (x : Fin n → Bool) :
    (uniformQubits n).ofLp x = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n := by
  rw [uniformQubits_apply, ← Complex.ofReal_pow, inv_pow, ← real_sqrt_two_pow]

private theorem inv_sqrt_two_pow (n : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = (((Real.sqrt (2 ^ n))⁻¹ : ℝ) : ℂ) := by
  rw [← Complex.ofReal_pow, inv_pow, ← real_sqrt_two_pow]

private theorem inv_sqrt_two_pow_mul_self (n : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n = ((2 ^ n : ℕ) : ℂ)⁻¹ := by
  rw [inv_sqrt_two_pow, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n)]
  push_cast
  rfl

/-! ### Step 2: General action of the Quantum Hadamard Transform -/

private theorem neg_one_pow_bitInnerNat_snoc {k : ℕ} (u v : Fin k → Bool) (a b : Bool) :
    (-1 : ℂ) ^ bitInnerNat (Fin.snoc u a) (Fin.snoc v b) =
      (-1 : ℂ) ^ bitInnerNat u v * (if a && b then (-1 : ℂ) else 1) := by
  rw [neg_one_pow_bitInnerNat_eq_prod, neg_one_pow_bitInnerNat_eq_prod, Fin.prod_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Action of `Cslib.Quantum.hadamardCodes o k` on an arbitrary basis state `|X⟩`
(`main.tex:192-194`): applies `H^{⊗ k}` to the block `o, …, o + k - 1`, introducing the sign
`(-1) ^ (X_block · r)`. -/
theorem eval_hadamardCodes_ket_general {N o k : ℕ} (h : o + k ≤ N) (X : Fin N → Bool) :
    Circuit.eval (Circuit.ofCodes N (hadamardCodes o k)) (ket X) =
      ∑ r : Fin k → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
          (-1 : ℂ) ^ bitInnerNat (fun i : Fin k ↦ X (blockEmb o h i)) r) •
          ket (glue (blockEmb o h) r X) := by
  induction k with
  | zero =>
    have hg (r : Fin 0 → Bool) : glue (blockEmb o h) r X = X := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun hi ↦ by omega
    have hbit (r : Fin 0 → Bool) : bitInnerNat (fun i : Fin 0 ↦ X (blockEmb o h i)) r = 0 := by
      simp [bitInnerNat]
    simp [hadamardCodes, hg, hbit]
  | succ k ih =>
    have h' : o + k ≤ N := by omega
    have ht : o + k < N := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append]
    rw [show (List.range k).map (fun j ↦ ((true, o + j, []) : GateCode)) = hadamardCodes o k
      from rfl, ih h']
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? N (true, o + k, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨ht, rfl⟩)
    have hC : Circuit.ofCodes N [(true, o + k, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    rw [List.map_singleton, hC, map_sum]
    simp only [map_smul, Circuit.eval_cons, Circuit.eval_nil,
      GateCode.eval_toPlacedGate_hadamard_ket hg ht]
    have hlast (r : Fin k → Bool) :
        glue (blockEmb o h') r X ⟨o + k, ht⟩ = X (blockEmb o h (Fin.last k)) := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
      congr 1
      ext
      simp [blockEmb_apply_val]
      omega
    have hupd (r : Fin k → Bool) (c : Bool) :
        Function.update (glue (blockEmb o h') r X) ⟨o + k, ht⟩ c =
          glue (blockEmb o h) (Fin.snoc r c) X := by
      funext i
      by_cases hi : (i : ℕ) = o + k
      · rw [show i = ⟨o + k, ht⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun h0 ↦ hi (congrArg Fin.val h0)), glue_blockEmb_apply,
          glue_blockEmb_apply]
        by_cases hi' : o ≤ (i : ℕ) ∧ (i : ℕ) < o + k
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - o, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i - o, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    have hXsnoc : (fun i : Fin (k + 1) ↦ X (blockEmb o h i)) =
        Fin.snoc (fun i : Fin k ↦ X (blockEmb o h' i)) (X (blockEmb o h (Fin.last k))) := by
      funext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]
        congr 1
    simp_rw [hlast, hupd, Finset.smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    dsimp only [Fin.snocEquiv, Equiv.coe_fn_mk]
    congr 1
    rw [hXsnoc, neg_one_pow_bitInnerNat_snoc]
    ring

/-- The `n`-qubit Quantum Hadamard Transform `H^{⊗ n}` as a linear isometry equivalence on
`Qubits n`, realized by `Cslib.Quantum.hadamardCodes 0 n`. -/
noncomputable def hadamardTransform (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 n))

/-- Step 2 (`main.tex:192-194`): coordinate formula for `hadamardTransform n` on any complex
state `ψ : Qubits n`. -/
theorem hadamardTransform_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    (hadamardTransform n ψ).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ x : Fin n → Bool, (-1 : ℂ) ^ bitInnerNat x y * ψ.ofLp x := by
  have hket (x : Fin n → Bool) :
      hadamardTransform n (ket x) =
        ∑ r : Fin n → Bool,
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (-1 : ℂ) ^ bitInnerNat x r) • ket r := by
    have h := eval_hadamardCodes_ket_general (N := n) (o := 0) (k := n) (by omega) x
    have hg (r : Fin n → Bool) : glue (blockEmb (N := n) 0 (by omega)) r x = r := by
      funext i
      rw [glue_blockEmb_apply]
      have hi : 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + n := ⟨Nat.zero_le _, by simp⟩
      rw [dite_eq_left hi]
      congr 1
    simp only [hadamardTransform]
    rw [h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hg r]
    congr 2
  conv_lhs => rw [← sum_smul_ket ψ]
  rw [map_sum]
  simp_rw [map_smul, hket]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ket_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

/-- `hadamardTransform n` maps `|0^n⟩` to the equal superposition `uniformQubits n`. -/
theorem hadamardTransform_ket_zero (n : ℕ) :
    hadamardTransform n (ket (fun _ : Fin n ↦ false)) = uniformQubits n := by
  ext y
  rw [hadamardTransform_apply, uniformQubits_apply, inv_sqrt_two_pow]
  simp [ket_apply]

/-- `hadamardTransform n` is its own inverse. -/
theorem hadamardTransform_involutive {n : ℕ} (ψ : Qubits n) :
    hadamardTransform n (hadamardTransform n ψ) = ψ := by
  ext y
  rw [hadamardTransform_apply]
  simp_rw [hadamardTransform_apply]
  calc (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
        ∑ z : Fin n → Bool, (-1 : ℂ) ^ bitInnerNat z y *
          ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n *
            ∑ x : Fin n → Bool, (-1 : ℂ) ^ bitInnerNat x z * ψ.ofLp x)
      = ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n) *
          ∑ x : Fin n → Bool,
            (∑ z : Fin n → Bool, (-1 : ℂ) ^ bitInnerNat x z * (-1 : ℂ) ^ bitInnerNat z y) *
              ψ.ofLp x := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        ring
    _ = ((2 ^ n : ℕ) : ℂ)⁻¹ *
          ∑ x : Fin n → Bool, (if x = y then ((2 ^ n : ℕ) : ℂ) else 0) * ψ.ofLp x := by
        rw [inv_sqrt_two_pow_mul_self]
        congr 1
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [sum_neg_one_pow_bitInnerNat]
    _ = ψ.ofLp y := by
        simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have h2 : ((2 ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
        field_simp [h2]

/-! ### Steps 3–5: Negate `|0⟩` and Complex Inversion About the Mean -/

/-- Unitary matrix negating `|0^n⟩` and fixing every other basis state (`main.tex:195-198`). -/
noncomputable def negateZeroMatrix (n : ℕ) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨Matrix.diagonal fun y ↦ if y = (fun _ ↦ false) then (-1 : ℂ) else 1, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1 with y : 1
    by_cases h : y = (fun _ ↦ false) <;> simp [h]⟩

/-- Step 3 (`main.tex:195-198`): the unitary operator negating `|0^n⟩`. -/
noncomputable def negateZero (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  unitaryEquiv (negateZeroMatrix n)

/-- Coordinate formula for `negateZero`. -/
@[simp] theorem negateZero_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    (negateZero n ψ).ofLp y = (if y = (fun _ ↦ false) then (-1 : ℂ) else 1) * ψ.ofLp y := by
  simp [negateZero, negateZeroMatrix, Matrix.mulVec_diagonal]

/-- Step 3 (`main.tex:195-198`): applying `negateZero` after `hadamardTransform` subtracts
`2 * (∑ α_x / 2 ^ (n / 2)) |0⟩`. -/
theorem negateZero_hadamardTransform_apply {n : ℕ} (ψ : Qubits n) (y : Fin n → Bool) :
    (negateZero n (hadamardTransform n ψ)).ofLp y =
      (hadamardTransform n ψ).ofLp y -
        (if y = (fun _ ↦ false) then
          2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * ∑ x : Fin n → Bool, ψ.ofLp x)
        else 0) := by
  rw [negateZero_apply]
  by_cases hy : y = (fun _ ↦ false)
  · subst hy
    simp only [↓reduceIte]
    rw [hadamardTransform_apply]
    simp only [bitInnerNat_false_right, pow_zero, one_mul]
    ring
  · simp [hy]

/-- Step 4 (`main.tex:199-202`): applying `hadamardTransform`, `negateZero`, and `hadamardTransform`
maps each complex amplitude `α_x` to `α_x - 2 * ᾱ`. -/
theorem hadamardTransform_negateZero_hadamardTransform_apply {n : ℕ} (ψ : Qubits n)
    (x : Fin n → Bool) :
    (hadamardTransform n (negateZero n (hadamardTransform n ψ))).ofLp x =
      ψ.ofLp x - 2 * amplitudeMean ψ := by
  have hsub : negateZero n (hadamardTransform n ψ) =
      hadamardTransform n ψ -
        (2 * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * ∑ z : Fin n → Bool, ψ.ofLp z)) •
          ket (fun _ : Fin n ↦ false) := by
    ext y
    rw [negateZero_hadamardTransform_apply, WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul,
      Pi.smul_apply, ket_apply, smul_eq_mul]
    by_cases hy : y = (fun _ ↦ false) <;> simp [hy]
  rw [hsub, map_sub, map_smul, hadamardTransform_involutive, hadamardTransform_ket_zero]
  simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, uniformQubits_apply,
    smul_eq_mul, amplitudeMean]
  rw [← inv_sqrt_two_pow]
  have hsq := inv_sqrt_two_pow_mul_self n
  linear_combination -(2 * ∑ z : Fin n → Bool, ψ.ofLp z) * hsq

/-- Step 5 (`main.tex:203-210`): Grover's complex **inversion about the mean** operator
`-(H^{⊗ n} ∘ negateZero ∘ H^{⊗ n}) = 2 |s⟩⟨s| - I`. -/
noncomputable def invertAboutMean (n : ℕ) : Qubits n ≃ₗᵢ[ℂ] Qubits n :=
  (hadamardTransform n).trans
    ((negateZero n).trans
      ((hadamardTransform n).trans (LinearIsometryEquiv.neg ℂ)))

/-- Steps 1–5 (`main.tex:188-210`): complex inversion about the mean maps every amplitude
`α_x ↦ 2 * ᾱ - α_x`. -/
theorem invertAboutMean_apply {n : ℕ} (ψ : Qubits n) (x : Fin n → Bool) :
    (invertAboutMean n ψ).ofLp x = 2 * amplitudeMean ψ - ψ.ofLp x := by
  change -(hadamardTransform n (negateZero n (hadamardTransform n ψ))).ofLp x = _
  rw [hadamardTransform_negateZero_hadamardTransform_apply]
  ring

/-! ### Explicit `Cslib.Quantum.Circuit` realization of inversion about the mean -/

/-- Single-qubit global-phase `-I` gate (`diag(-1, -1)`), realizing Step 5 (`main.tex:203-206`). -/
noncomputable def negIdGate : Gate 1 :=
  ⟨-1, by simp [Matrix.mem_unitaryGroup_iff]⟩

/-- Matrix entries of `negIdGate`. -/
theorem negIdGate_apply (y x : Fin 1 → Bool) :
    (negIdGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) y x = if y = x then -1 else 0 := by
  by_cases h : y = x <;> simp [negIdGate, h]

/-- Placed global-phase `-I` gate on qubit `0` of a register of width `m > 0`. -/
@[expose] noncomputable def negIdPlacedGate {m : ℕ} (hm : 0 < m) : PlacedGate m :=
  ⟨1, negIdGate, ⟨![⟨0, hm⟩], fun i j _ ↦ Subsingleton.elim i j⟩⟩

/-- Placing `negIdGate` on qubit `0` negates every amplitude of a quantum state. -/
theorem eval_negIdPlacedGate {m : ℕ} (hm : 0 < m) (ψ : Qubits m) :
    (negIdPlacedGate hm).eval ψ = -ψ := by
  have hdiag : (negIdGate : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      Matrix.diagonal (fun _ ↦ (-1 : ℂ)) := by
    ext y x
    rw [negIdGate_apply, Matrix.diagonal_apply]
  ext y
  dsimp only [PlacedGate.eval, PlacedGate.matrix, negIdPlacedGate]
  rw [unitaryEquiv_place_of_diagonal _ _ _ hdiag ψ y]
  simp

/-- Pure `GateCode` circuit implementing Steps 2–4 (`H^{⊗ n}`, reflect `|0^n⟩` via
`Cslib.Quantum.GateCode.reflectZeroCodes`, `H^{⊗ n}`) on qubits `0, …, n - 1` using scratch
qubits `w, …, w + n`. -/
def groverDiffusionCodes (n w : ℕ) : List GateCode :=
  hadamardCodes 0 n ++ GateCode.reflectZeroCodes (List.range n) w ++ hadamardCodes 0 n

/-- All gate codes in `groverDiffusionCodes n w` are well-formed on `m` qubits when `n ≤ w`
and `w + n < m`. -/
theorem wellFormed_groverDiffusionCodes {m n w : ℕ} (hnw : n ≤ w) (hwm : w + n < m) :
    ∀ g ∈ groverDiffusionCodes n w, g.WellFormed m := by
  have hzc : GateCode.IsClassical m (GateCode.zeroTestCodes (List.range n) w) :=
    GateCode.isClassical_zeroTestCodes
      (fun c hc ↦ by have := List.mem_range.mp hc; omega)
      (by simp only [List.length_range]; exact hwm)
  intro g hg
  simp only [groverDiffusionCodes, List.mem_append] at hg
  rcases hg with (hg | hg) | hg
  · exact wellFormed_hadamardCodes (by omega) g hg
  · simp only [GateCode.reflectZeroCodes, GateCode.phaseOracleCodes, List.mem_append] at hg
    rcases hg with (hg | hg) | hg
    · exact (hzc g hg).2
    · exact GateCode.wellFormed_zCodes (by omega) g hg
    · exact (hzc g (List.mem_reverse.mp hg)).2
  · exact wellFormed_hadamardCodes (by omega) g hg

/-- Gate count of `groverDiffusionCodes n w` is `O(n)` (`6 * n + 5`). -/
theorem length_groverDiffusionCodes (n w : ℕ) :
    (groverDiffusionCodes n w).length = 6 * n + 5 := by
  have hand (cs : List ℕ) (u : ℕ) : (GateCode.andCodes cs u).length = cs.length + 1 := by
    induction cs generalizing u with
    | nil => simp [GateCode.andCodes]
    | cons c cs ih => simp [GateCode.andCodes, ih]
  simp only [groverDiffusionCodes, GateCode.reflectZeroCodes, GateCode.phaseOracleCodes,
    GateCode.zeroTestCodes, GateCode.zCodes, hadamardCodes, List.length_append, List.length_map,
    List.length_range, List.length_reverse, hand, List.length_cons, List.length_nil]
  omega

/-- Full 5-step `Cslib.Quantum.Circuit` for complex inversion about the mean on qubits
`0, …, n - 1` using scratch qubits `w, …, w + n` (with `0 < m`). -/
noncomputable def groverInversionCircuit {m : ℕ} (hm : 0 < m) (n w : ℕ) : Circuit m :=
  Circuit.ofCodes m (groverDiffusionCodes n w) ++ [negIdPlacedGate hm]

/-- Decomposition of `groverDiffusionCodes` into Hadamard layers and `reflectZeroCodes`. -/
theorem groverDiffusionCodes_eq (n w : ℕ) :
    groverDiffusionCodes n w =
      hadamardCodes 0 n ++ GateCode.reflectZeroCodes (List.range n) w ++ hadamardCodes 0 n := by
  rfl

/-- `groverInversionCircuit` consists of `groverDiffusionCodes` followed by `negIdPlacedGate`. -/
theorem eval_groverInversionCircuit_eq {m : ℕ} (hm : 0 < m) (n w : ℕ) (ψ : Qubits m) :
    Circuit.eval (groverInversionCircuit hm n w) ψ =
      Circuit.eval [negIdPlacedGate hm]
        (Circuit.eval (Circuit.ofCodes m (groverDiffusionCodes n w)) ψ) :=
  Circuit.eval_append _ _ ψ

/-- Embed an `n`-qubit state `ψ` into an `m`-qubit register (`n ≤ m`) with ancillas `n, …, m - 1`
in state `|0⟩`. -/
noncomputable def padZeros {n m : ℕ} (hnm : n ≤ m) (ψ : Qubits n) : Qubits m :=
  WithLp.toLp 2 fun y : Fin m → Bool ↦
    if ∀ j : Fin m, n ≤ (j : ℕ) → y j = false then
      ψ.ofLp (fun i : Fin n ↦ y ⟨i, lt_of_lt_of_le i.2 hnm⟩)
    else 0

/-- Coordinate evaluation of `padZeros`. -/
@[simp] theorem padZeros_apply {n m : ℕ} (hnm : n ≤ m) (ψ : Qubits n) (y : Fin m → Bool) :
    (padZeros hnm ψ).ofLp y =
      if ∀ j : Fin m, n ≤ (j : ℕ) → y j = false then
        ψ.ofLp (fun i : Fin n ↦ y ⟨i, lt_of_lt_of_le i.2 hnm⟩)
      else 0 := by
  rfl

private theorem padZeros_eq_sum_ket {n m : ℕ} (hnm : n ≤ m) (ψ : Qubits n) :
    padZeros hnm ψ =
      ∑ x : Fin n → Bool,
        ψ.ofLp x • ket (glue (blockEmb (N := m) 0 (by omega : 0 + n ≤ m)) x (fun _ ↦ false)) := by
  ext y
  rw [padZeros_apply, WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, ket_apply, smul_eq_mul]
  by_cases hy : ∀ j : Fin m, n ≤ (j : ℕ) → y j = false
  · rw [ite_eq_left hy]
    let x₀ : Fin n → Bool := fun i ↦ y ⟨i, lt_of_lt_of_le i.2 hnm⟩
    rw [Finset.sum_eq_single x₀]
    · have hglue : glue (blockEmb (N := m) 0 (by omega)) x₀ (fun _ ↦ false) = y := by
        funext j
        rw [glue_blockEmb_apply]
        by_cases hj : (j : ℕ) < n
        · have hj' : 0 ≤ (j : ℕ) ∧ (j : ℕ) < 0 + n := ⟨Nat.zero_le _, by omega⟩
          rw [dite_eq_left hj']
          simp only [x₀, Nat.sub_zero]
        · have hj' : ¬ (0 ≤ (j : ℕ) ∧ (j : ℕ) < 0 + n) := by omega
          rw [dite_eq_right hj']
          exact (hy j (by omega)).symm
      rw [ite_eq_left hglue.symm, mul_one]
    · intro x _ hne
      have hne' : y ≠ glue (blockEmb (N := m) 0 (by omega)) x (fun _ ↦ false) := by
        intro hEq
        apply hne
        funext i
        have h1 := congrFun hEq ⟨i, lt_of_lt_of_le i.2 hnm⟩
        rw [glue_blockEmb_apply] at h1
        have hi' : 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + n := ⟨Nat.zero_le _, by omega⟩
        rw [dite_eq_left hi'] at h1
        simpa [x₀] using h1.symm
      simp only [hne', ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  · simp only [hy, ↓reduceIte]
    refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
    have hne' : y ≠ glue (blockEmb (N := m) 0 (by omega)) x (fun _ ↦ false) := by
      intro hEq
      apply hy
      intro j hj
      rw [hEq, glue_blockEmb_apply, dite_eq_right (by omega)]
    simp only [hne', ↓reduceIte, mul_zero]

private theorem eval_hadamardCodes_padZeros {n m : ℕ} (hnm : n ≤ m) (ψ : Qubits n) :
    Circuit.eval (Circuit.ofCodes m (hadamardCodes 0 n)) (padZeros hnm ψ) =
      padZeros hnm (hadamardTransform n ψ) := by
  have h1 := padZeros_eq_sum_ket hnm ψ
  have h2 := padZeros_eq_sum_ket hnm (hadamardTransform n ψ)
  rw [h1, h2, map_sum]
  simp_rw [map_smul, eval_hadamardCodes_ket_general (N := m) (o := 0) (k := n) (by omega)]
  have hblock (x : Fin n → Bool) :
      (fun i : Fin n ↦ glue (blockEmb (N := m) 0 (by omega)) x (fun _ ↦ false)
        (blockEmb (N := m) 0 (by omega) i)) = x := by
    funext i
    rw [glue_apply_emb]
  have hglue2 (x r : Fin n → Bool) :
      glue (blockEmb (N := m) 0 (by omega)) r
        (glue (blockEmb (N := m) 0 (by omega)) x (fun _ ↦ false)) =
        glue (blockEmb (N := m) 0 (by omega)) r (fun _ ↦ false) := by
    funext j
    by_cases hj : 0 ≤ (j : ℕ) ∧ (j : ℕ) < 0 + n
    · rw [glue_blockEmb_apply, dite_eq_left hj, glue_blockEmb_apply, dite_eq_left hj]
    · rw [glue_blockEmb_apply, dite_eq_right hj, glue_blockEmb_apply, dite_eq_right hj,
        glue_blockEmb_apply, dite_eq_right hj]
  simp_rw [hblock, hglue2, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [← Finset.sum_smul, hadamardTransform_apply, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  ring

private theorem eval_reflectZeroCodes_padZeros {n m w : ℕ} (hnw : n ≤ w) (hwm : w + n < m)
    (ψ : Qubits n) :
    Circuit.eval (Circuit.ofCodes m (GateCode.reflectZeroCodes (List.range n) w))
      (padZeros (by omega : n ≤ m) ψ) =
      padZeros (by omega : n ≤ m) (negateZero n ψ) := by
  have hnm : n ≤ m := by omega
  ext y
  by_cases hy : ∀ j : Fin m, n ≤ (j : ℕ) → y j = false
  · have hscratch : ∀ i, w ≤ i → i ≤ w + (List.range n).length → readBit y i = false := by
      intro i hi1 hi2
      rw [List.length_range] at hi2
      rw [readBit_of_lt y (by omega)]
      exact hy ⟨i, by omega⟩ (show n ≤ i by omega)
    rw [Circuit.eval_ofCodes_reflectZeroCodes (List.nodup_range)
      (fun c hc ↦ by have := List.mem_range.mp hc; omega)
      (by rw [List.length_range]; exact hwm) _ y hscratch]
    rw [padZeros_apply, padZeros_apply, ite_eq_left hy, ite_eq_left hy, negateZero_apply]
    have hall : ((List.range n).all fun c ↦ !readBit y c) =
        decide ((fun i : Fin n ↦ y ⟨i, lt_of_lt_of_le i.2 hnm⟩) = (fun _ ↦ false)) := by
      rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, funext_iff]
      constructor
      · intro h i
        have hi := h i.val (List.mem_range.mpr i.2)
        rw [readBit_of_lt y (lt_of_lt_of_le i.2 hnm)] at hi
        simpa using hi
      · intro h c hc
        have hc' := List.mem_range.mp hc
        rw [readBit_of_lt y (lt_of_lt_of_le hc' hnm)]
        simpa using h ⟨c, hc'⟩
    rw [hall]
    by_cases h0 : (fun i : Fin n ↦ y ⟨i, lt_of_lt_of_le i.2 hnm⟩) = (fun _ ↦ false) <;> simp [h0]
  · rw [GateCode.reflectZeroCodes, Circuit.eval_ofCodes_phaseOracleCodes
      (GateCode.isClassical_zeroTestCodes
        (fun c hc ↦ by have := List.mem_range.mp hc; omega)
        (by rw [List.length_range]; exact hwm)) (by omega)]
    simp only [padZeros_apply, hy, ↓reduceIte, mul_zero]

/-- Exact circuit realization of Steps 2–4 (`groverDiffusionCodes`): on any `n`-qubit state
padded with zeros on wires `n, …, m - 1`, `groverDiffusionCodes n w` leaves all ancillas zero
and maps each amplitude `α_x ↦ α_x - 2 * ᾱ`. -/
theorem eval_groverDiffusionCodes_padZeros {n m w : ℕ} (hnw : n ≤ w) (hwm : w + n < m)
    (ψ : Qubits n) :
    Circuit.eval (Circuit.ofCodes m (groverDiffusionCodes n w))
      (padZeros (by omega : n ≤ m) ψ) =
      padZeros (by omega : n ≤ m) (-(invertAboutMean n ψ)) := by
  have hneg : -(invertAboutMean n ψ) =
    hadamardTransform n (negateZero n (hadamardTransform n ψ)) := by
    ext x
    simp only [WithLp.ofLp_neg, Pi.neg_apply, invertAboutMean_apply,
      hadamardTransform_negateZero_hadamardTransform_apply]
    ring
  rw [hneg, groverDiffusionCodes, Circuit.ofCodes_append, Circuit.ofCodes_append,
    Circuit.eval_append, Circuit.eval_append,
    eval_hadamardCodes_padZeros (by omega), eval_reflectZeroCodes_padZeros hnw hwm,
    eval_hadamardCodes_padZeros (by omega)]

/-- Exact circuit realization of the full 5-step inversion about the mean
(`groverInversionCircuit`): on any `n`-qubit state padded with zeros on wires `n, …, m - 1`, it
produces `padZeros (invertAboutMean n ψ)` with exact amplitudes `2 * ᾱ - α_x`. -/
theorem eval_groverInversionCircuit_padZeros {n m w : ℕ} (hm : 0 < m) (hnw : n ≤ w)
    (hwm : w + n < m) (ψ : Qubits n) :
    Circuit.eval (groverInversionCircuit hm n w) (padZeros (by omega : n ≤ m) ψ) =
      padZeros (by omega : n ≤ m) (invertAboutMean n ψ) := by
  rw [groverInversionCircuit, Circuit.eval_append, eval_groverDiffusionCodes_padZeros hnw hwm,
    Circuit.eval_cons, Circuit.eval_nil, eval_negIdPlacedGate]
  ext y
  simp only [WithLp.ofLp_neg, Pi.neg_apply, padZeros_apply]
  split_ifs <;> simp

/-! ### Section 3.2: Example — Grover's algorithm on four states -/

/-- The 2-qubit basis string representing `2` (`|2⟩` in LSB-first binary: `false, true`). -/
def ketTwoBits : Fin 2 → Bool :=
  (equivFin 2).symm ⟨2, by norm_num⟩

/-- State of Section 3.2 after Step 2 (`main.tex:226`): equal superposition on 4 states with the
phase of `|2⟩` negated. -/
noncomputable def groverFourNegated : Qubits 2 :=
  WithLp.toLp 2 fun x : Fin 2 → Bool ↦
    if x = ketTwoBits then -((1 / 2 : ℝ) : ℂ) else ((1 / 2 : ℝ) : ℂ)

/-- Section 3.2 Step 3 (`main.tex:235`): the mean of the 4 amplitudes after negating `|2⟩`
is `1 / 4`. -/
theorem grover_four_states_mean : amplitudeMean groverFourNegated = (1 / 4 : ℂ) := by
  rw [amplitudeMean]
  have hsum : (∑ x : Fin 2 → Bool, groverFourNegated.ofLp x) = 1 := by
    let e : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun x ↦ (x 0, x 1)
        invFun := fun p i ↦ if i = 0 then p.1 else p.2
        left_inv := fun x ↦ by funext i; fin_cases i <;> rfl
        right_inv := fun p ↦ by ext <;> rfl }
    rw [Fintype.sum_equiv e _ (fun p ↦ groverFourNegated.ofLp (e.symm p))
      (fun x ↦ by rw [Equiv.symm_apply_apply])]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, groverFourNegated, ketTwoBits, PiLp.toLp_apply, e,
      Equiv.coe_fn_symm_mk]
    have h00 : (fun i : Fin 2 ↦ if i =
      0 then false else false) ≠ (equivFin 2).symm ⟨2, by norm_num⟩ := by
      intro h; have := congrFun h 1; revert this; decide
    have h01 : (fun i : Fin 2 ↦ if i = 0 then false else true) =
      (equivFin 2).symm ⟨2, by norm_num⟩ := by
      funext i; fin_cases i <;> decide
    have h10 : (fun i : Fin 2 ↦ if i =
      0 then true else false) ≠ (equivFin 2).symm ⟨2, by norm_num⟩ := by
      intro h; have := congrFun h 0; revert this; decide
    have h11 : (fun i : Fin 2 ↦ if i =
      0 then true else true) ≠ (equivFin 2).symm ⟨2, by norm_num⟩ := by
      intro h; have := congrFun h 0; revert this; decide
    simp only [h00, h01, h10, h11, ↓reduceIte]
    norm_num
  rw [hsum]
  norm_num

/-- Section 3.2 Step 4 (`main.tex:243-248`): after inverting about the mean `1 / 4`, only `|2⟩`
has nonzero amplitude (equal to `1`), so the final state is literally `ket ketTwoBits`. -/
theorem grover_four_states_final :
    invertAboutMean 2 groverFourNegated = ket ketTwoBits := by
  ext x
  rw [invertAboutMean_apply, grover_four_states_mean, ket_apply]
  simp only [groverFourNegated, PiLp.toLp_apply]
  by_cases hx : x = ketTwoBits <;> simp [hx] <;> norm_num

/-- Section 3.2 (`main.tex:246-248`): measuring after one Grover iteration on 4 states yields
`|2⟩` with probability `1` and every other state with probability `0`. -/
theorem grover_four_states_measure_two :
    measureProb (invertAboutMean 2 groverFourNegated) {ketTwoBits} = 1 ∧
      ∀ x : Fin 2 → Bool, x ≠ ketTwoBits →
        measureProb (invertAboutMean 2 groverFourNegated) {x} = 0 := by
  rw [grover_four_states_final]
  refine ⟨by simp [measureProb_ket], fun x hx ↦ by simp [measureProb_ket, hx.symm]⟩

end Papers.arxiv_2106_03991
