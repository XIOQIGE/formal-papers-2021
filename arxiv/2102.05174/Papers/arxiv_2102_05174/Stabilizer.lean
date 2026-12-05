module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aravind Gollakota, Daniel Liang, "On the
   Hardness of PAC-learning Stabilizer States with Noise", arXiv:2102.05174,
   https://arxiv.org/abs/2102.05174, DOI: https://doi.org/10.22331/q-2022-02-02-640. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Papers.arxiv_2102_05174.SQLowerBounds
import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer States, Pauli Measurements, and Pairwise Correlations

This module formalizes Section 4.1, Lemma 4.3, Lemma 4.4, Proposition 4.2, and Proposition 4.8 of
arXiv:2102.05174:

* `SignedPauli n`: the `2 · 4^n` signed Hermitian `n`-qubit Pauli operators
  `𝒫_n = {±1} · {I, X, Y, Z}^{⊗ n}`, constructed directly over `Cslib.Quantum.pauliString`.
* `StabilizerGroup n` and `StabilizerGroup.projector` (Definition 4.1): abelian subgroups
  `S ⊂ 𝒫_n \ {-I^{⊗ n}}` of order `2^n`, and their unique rank-`1` pure stabilizer states
  `ρ_S = (1 / 2^n) ∑_{P ∈ S} P` (`exists_unitVec_projector`).
* `stabilizer_intersection_card_le` (Proposition 4.2 / `prop:stabilizer_intersection`):
  `|S ∩ S'| ≤ 2^{n-1}` for distinct stabilizer states.
* `pauli_measure_trace_eq` (Lemma 4.3 / `lemma:pauli_measure_trace`):
  `Tr(E_P ρ) ∈ {0, 1/2, 1}` characterizing membership of `±P` in `S`.
* `stabilizer_self_corr`, `stabilizer_abs_corr_le`, `stabilizer_corr_tight`
  (Lemma 4.4 / `lemma:stabilizer_correlations`): `‖f_ρ‖_D^2 = 1 / 2^n`,
  `|⟨f_ρ, f_{ρ'}⟩_D| ≤ 1 / 2^{n+1}` for `ρ ≠ ρ'`, and tightness via `|0⟩^{⊗ n}` vs
  `|0⟩^{⊗ (n-1)} ⊗ |+⟩`.
* `maximally_mixed_error_eq` (Proposition 4.8 / `prop:maximally_mixed_error`):
  `‖f_ρ‖_D^2 = ‖f_ρ - f_{I/2^n}‖_D^2 + 1 / 4^n`.

The Aaronson–Gottesman exact state count (`Proposition 4.5`), `SDA` computation (`Theorem 4.6`),
and exponential SQ lower bound (`Corollary 4.7`) live in `StabilizerCount`.
-/

public section

namespace Papers.arxiv_2102_05174

open Matrix Finset
open Cslib Cslib.Quantum Cslib.MachineLearning.StatisticalQuery Cslib.Probability Cslib.BitString
open scoped BigOperators ComplexOrder

private theorem bool_zero_eq_false : (0 : Bool) = false := rfl
private theorem bool_mul_false (b : Bool) : b * false = false := by cases b <;> rfl
private theorem bool_false_mul (b : Bool) : false * b = false := by cases b <;> rfl
private theorem bool_add_self (b : Bool) : b + b = false := by cases b <;> rfl
private theorem bool_add_eq_false_iff (a b : Bool) : a + b = false ↔ a = b := by
  cases a <;> cases b <;> decide

/-! ### Signed `n`-qubit Hermitian Pauli operators `𝒫_n` -/

/-- A signed `n`-qubit Hermitian Pauli operator in `𝒫_n = {±1} · {I, X, Y, Z}^{⊗ n}`, encoded by
its sign `s : Bool` (`false ↦ +1`, `true ↦ -1`) and binary `(x, z)` string. -/
@[ext] structure SignedPauli (n : ℕ) where
  /-- Sign bit: `false` for `+1`, `true` for `-1`. -/
  sign : Bool
  /-- `X`-support string. -/
  x : Fin n → Bool
  /-- `Z`-support string. -/
  z : Fin n → Bool
  deriving DecidableEq

namespace SignedPauli

/-- Equivalence `SignedPauli n ≃ Bool × (Fin n → Bool) × (Fin n → Bool)`. -/
def equivProd (n : ℕ) : SignedPauli n ≃ Bool × (Fin n → Bool) × (Fin n → Bool) where
  toFun P := (P.sign, P.x, P.z)
  invFun t := ⟨t.1, t.2.1, t.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n : ℕ) : Fintype (SignedPauli n) :=
  Fintype.ofEquiv _ (equivProd n).symm

/-- The identity Pauli `+I^{⊗ n}`. -/
@[expose] def one (n : ℕ) : SignedPauli n := ⟨false, 0, 0⟩

theorem one_sign (n : ℕ) : (one n).sign = false := rfl

/-- The negated identity `-I^{⊗ n}`. -/
@[expose] def negOne (n : ℕ) : SignedPauli n := ⟨true, 0, 0⟩

theorem negOne_sign (n : ℕ) : (negOne n).sign = true := rfl

instance (n : ℕ) : Nonempty (SignedPauli n) := ⟨one n⟩

theorem card_eq (n : ℕ) : Fintype.card (SignedPauli n) = 2 * 4 ^ n := by
  rw [Fintype.card_congr (equivProd n), Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have h4 : (2 : ℕ) ^ n * 2 ^ n = 4 ^ n := by
    rw [← mul_pow]
    rfl
  rw [h4]

/-- Negating a signed Pauli operator (`P ↦ -P`). -/
@[expose] def neg {n : ℕ} (P : SignedPauli n) : SignedPauli n := ⟨!P.sign, P.x, P.z⟩

theorem neg_sign {n : ℕ} (P : SignedPauli n) : P.neg.sign = !P.sign := rfl

theorem neg_neg {n : ℕ} (P : SignedPauli n) : P.neg.neg = P := by
  cases P; simp [neg]

theorem neg_injective {n : ℕ} : Function.Injective (neg (n := n)) :=
  Function.Involutive.injective neg_neg

theorem neg_ne_self {n : ℕ} (P : SignedPauli n) : P.neg ≠ P := by
  intro h
  have hs := congrArg SignedPauli.sign h
  cases P.sign <;> simp [neg] at hs

/-- Number of coordinates where both `a` and `b` are `true` (the `Y`-weight). -/
def overlapCount {n : ℕ} (a b : Fin n → Bool) : ℕ :=
  (Finset.univ.filter fun i => a i = true ∧ b i = true).card

theorem overlapCount_zero_left {n : ℕ} (z : Fin n → Bool) : overlapCount 0 z = 0 := by
  rw [overlapCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp [bool_zero_eq_false]

private theorem neg_one_pow_overlapCount {n : ℕ} (a b : Fin n → Bool) :
    ((-1 : ℂ) ^ overlapCount a b) = (signVal (a ⬝ᵥ b) : ℂ) := by
  have hgen : ∀ s : Finset (Fin n),
      ((-1 : ℂ) ^ (s.filter fun i => a i = true ∧ b i = true).card) =
        (signVal (∑ i ∈ s, a i * b i) : ℂ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.filter_empty, Finset.card_empty, pow_zero, Finset.sum_empty,
        bool_zero_eq_false, signVal_false, Complex.ofReal_one]
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.filter_insert]
      have hxor : (signVal (a j * b j + ∑ i ∈ s, a i * b i) : ℂ) =
          (signVal (a j * b j) : ℂ) * (signVal (∑ i ∈ s, a i * b i) : ℂ) := by
        exact_mod_cast signVal_xor (a j * b j) (∑ i ∈ s, a i * b i)
      rw [hxor, ← ih]
      by_cases hjb : a j = true ∧ b j = true
      · rw [ite_eq_left hjb, Finset.card_insert_of_notMem (fun h => hj (Finset.mem_filter.mp h).1),
          pow_succ', hjb.1, hjb.2]
        have h1 : (true : Bool) * true = true := rfl
        rw [h1, signVal_true]
        norm_num
      · rw [ite_eq_right hjb]
        have h0 : a j * b j = false := by
          cases ha : a j <;> cases hb : b j
          · rfl
          · rfl
          · rfl
          · exact absurd ⟨ha, hb⟩ hjb
        rw [h0, signVal_false]
        norm_num
  simpa [overlapCount, dotProduct] using hgen Finset.univ

/-- The `2^n × 2^n` Hermitian Pauli matrix `(-1)^s · i^{wt(x ∧ z)} · X^x Z^z`. -/
noncomputable def toMatrix {n : ℕ} (P : SignedPauli n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z) • pauliString P.x P.z

theorem toMatrix_eq {n : ℕ} (P : SignedPauli n) :
    P.toMatrix =
      ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z) • pauliString P.x P.z := by
  rfl

theorem toMatrix_one (n : ℕ) : (one n).toMatrix = 1 := by
  simp [toMatrix, one, overlapCount, signVal_false, pauliString, pauliXPow_zero, pauliZPow_zero]

theorem toMatrix_negOne (n : ℕ) : (negOne n).toMatrix = -1 := by
  simp [toMatrix, negOne, overlapCount, signVal_true, pauliString, pauliXPow_zero, pauliZPow_zero]

theorem toMatrix_neg {n : ℕ} (P : SignedPauli n) : P.neg.toMatrix = -P.toMatrix := by
  simp only [toMatrix, neg, signVal_not, Complex.ofReal_neg, neg_mul, neg_smul]

/-- Every signed Pauli matrix in `𝒫_n` is Hermitian. -/
theorem isHermitian_toMatrix {n : ℕ} (P : SignedPauli n) : P.toMatrix.IsHermitian := by
  rw [Matrix.IsHermitian, toMatrix, Matrix.conjTranspose_smul]
  have hps : (pauliString P.x P.z)ᴴ =
      (signVal (P.x ⬝ᵥ P.z) : ℂ) • pauliString P.x P.z := by
    rw [pauliString, Matrix.conjTranspose_mul, (pauliXPow_isHermitian P.x).eq,
      (pauliZPow_isHermitian P.z).eq, pauliZPow_mul_pauliXPow]
  rw [hps, smul_smul]
  congr 1
  have hstar_I : star (Complex.I ^ overlapCount P.x P.z) =
      (-1 : ℂ) ^ overlapCount P.x P.z * Complex.I ^ overlapCount P.x P.z := by
    rw [star_pow, Complex.star_def, Complex.conj_I, ← mul_pow, neg_one_mul]
  rw [star_mul', hstar_I, Complex.star_def, Complex.conj_ofReal, neg_one_pow_overlapCount]
  have hsq : (signVal (P.x ⬝ᵥ P.z) : ℂ) * (signVal (P.x ⬝ᵥ P.z) : ℂ) = 1 := by
    exact_mod_cast signVal_mul_self (P.x ⬝ᵥ P.z)
  linear_combination (signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z * hsq

/-- Every signed Pauli matrix squares to the identity (`P^2 = I`). -/
theorem toMatrix_mul_self {n : ℕ} (P : SignedPauli n) : P.toMatrix * P.toMatrix = 1 := by
  rw [toMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hps2 : pauliString P.x P.z * pauliString P.x P.z =
      (signVal (P.x ⬝ᵥ P.z) : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
    calc pauliString P.x P.z * pauliString P.x P.z
        = pauliXPow P.x * (pauliZPow P.z * pauliXPow P.x) * pauliZPow P.z := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow P.x * ((signVal (P.x ⬝ᵥ P.z) : ℂ) • (pauliXPow P.x * pauliZPow P.z)) *
            pauliZPow P.z := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (P.x ⬝ᵥ P.z) : ℂ) •
            ((pauliXPow P.x * pauliXPow P.x) * (pauliZPow P.z * pauliZPow P.z)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (P.x ⬝ᵥ P.z) : ℂ) • 1 := by
            rw [pauliXPow_mul_self, pauliZPow_mul_self, Matrix.mul_one]
  rw [hps2, smul_smul]
  have hcoeff : ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z) *
      ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z) *
        (signVal (P.x ⬝ᵥ P.z) : ℂ) = 1 := by
    have hI2 : Complex.I ^ overlapCount P.x P.z * Complex.I ^ overlapCount P.x P.z =
        (-1 : ℂ) ^ overlapCount P.x P.z := by
      rw [← mul_pow, Complex.I_mul_I]
    have hs2 : (signVal P.sign : ℂ) * (signVal P.sign : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self P.sign
    have hd2 : (signVal (P.x ⬝ᵥ P.z) : ℂ) * (signVal (P.x ⬝ᵥ P.z) : ℂ) = 1 := by
      exact_mod_cast signVal_mul_self (P.x ⬝ᵥ P.z)
    rw [← neg_one_pow_overlapCount] at hd2
    calc ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z) *
          ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z) *
            (signVal (P.x ⬝ᵥ P.z) : ℂ)
        = ((signVal P.sign : ℂ) * (signVal P.sign : ℂ)) *
          ((Complex.I ^ overlapCount P.x P.z * Complex.I ^ overlapCount P.x P.z) *
            ((-1 : ℂ) ^ overlapCount P.x P.z)) := by
          rw [neg_one_pow_overlapCount]; ring
      _ = 1 := by rw [hs2, hI2, hd2, mul_one]
  rw [hcoeff, one_smul]

/-- Trace of a signed Pauli matrix: `±2^n` on `±I`, and `0` for all other Paulis. -/
theorem trace_toMatrix {n : ℕ} (P : SignedPauli n) :
    P.toMatrix.trace =
      if P.x = 0 ∧ P.z = 0 then (signVal P.sign : ℂ) * (2 : ℂ) ^ n else 0 := by
  have htr_ps : (pauliString P.x P.z).trace =
      if P.x = 0 ∧ P.z = 0 then (2 : ℂ) ^ n else 0 := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, pauliString_apply]
    by_cases hx : P.x = 0
    · rw [hx]
      simp only [add_zero, ↓reduceIte, true_and]
      have hsum := sum_signVal_dotProduct_mul_signVal_dotProduct P.z (0 : Fin n → Bool)
      have hcast : ∑ y : Fin n → Bool, (signVal (P.z ⬝ᵥ y) : ℂ) =
          ((∑ y : Fin n → Bool,
            signVal (P.z ⬝ᵥ y) * signVal ((0 : Fin n → Bool) ⬝ᵥ y) : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [bool_zero_eq_false, signVal_false]
      rw [hcast, hsum]
      split_ifs <;> simp [Fintype.card_fin]
    · have hne : ∀ y : Fin n → Bool, y ≠ y + P.x := fun y hy => by
        have h0 : P.x = 0 := by
          have := congrArg (y + ·) hy
          simpa using this.symm
        exact hx h0
      simp only [hx, false_and, ↓reduceIte]
      exact Finset.sum_eq_zero fun y _ => by simp [hne y]
  rw [toMatrix, Matrix.trace_smul, htr_ps, smul_eq_mul]
  split_ifs with h
  · rcases h with ⟨hx, hz⟩
    rw [hx, hz]
    simp [overlapCount]
  · simp

/-- Product of two signed Pauli matrices is a scalar multiple of the Pauli matrix with summed
`(x, z)` labels. -/
theorem toMatrix_mul_eq_smul {n : ℕ} (P Q : SignedPauli n) :
    ∃ c : ℂ, c ≠ 0 ∧
      P.toMatrix * Q.toMatrix = c • (⟨false, P.x + Q.x, P.z + Q.z⟩ : SignedPauli n).toMatrix := by
  have hps : pauliString P.x P.z * pauliString Q.x Q.z =
      (signVal (Q.x ⬝ᵥ P.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
    calc pauliString P.x P.z * pauliString Q.x Q.z
        = pauliXPow P.x * (pauliZPow P.z * pauliXPow Q.x) * pauliZPow Q.z := by
            simp only [pauliString, Matrix.mul_assoc]
      _ = pauliXPow P.x * ((signVal (Q.x ⬝ᵥ P.z) : ℂ) • (pauliXPow Q.x * pauliZPow P.z)) *
            pauliZPow Q.z := by rw [pauliZPow_mul_pauliXPow]
      _ = (signVal (Q.x ⬝ᵥ P.z) : ℂ) •
            ((pauliXPow P.x * pauliXPow Q.x) * (pauliZPow P.z * pauliZPow Q.z)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = (signVal (Q.x ⬝ᵥ P.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
            rw [pauliXPow_mul, pauliZPow_mul, pauliString]
  let c : ℂ :=
    ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z) *
    ((signVal Q.sign : ℂ) * Complex.I ^ overlapCount Q.x Q.z) *
    (signVal (Q.x ⬝ᵥ P.z) : ℂ) * (Complex.I ^ overlapCount (P.x + Q.x) (P.z + Q.z))⁻¹
  have hc_ne : c ≠ 0 := by
    have hsign_ne (b : Bool) : (signVal b : ℂ) ≠ 0 := by
      cases b <;> simp [signVal_false, signVal_true]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hsign_ne P.sign)
      (pow_ne_zero _ Complex.I_ne_zero)) (mul_ne_zero (hsign_ne Q.sign)
      (pow_ne_zero _ Complex.I_ne_zero))) (hsign_ne _))
      (inv_ne_zero (pow_ne_zero _ Complex.I_ne_zero))
  refine ⟨c, hc_ne, ?_⟩
  simp only [toMatrix, Matrix.smul_mul, Matrix.mul_smul, hps, smul_smul, signVal_false,
    Complex.ofReal_one, one_mul]
  congr 1
  dsimp only [c]
  have hI : Complex.I ^ overlapCount (P.x + Q.x) (P.z + Q.z) ≠ 0 :=
    pow_ne_zero _ Complex.I_ne_zero
  field_simp [hI]

/-- Commutation of two signed Pauli matrices is characterized by the symplectic inner product
`P.x · Q.z + P.z · Q.x = false`. -/
theorem commute_iff_symplectic {n : ℕ} (P Q : SignedPauli n) :
    P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix ↔
      (P.x ⬝ᵥ Q.z + P.z ⬝ᵥ Q.x) = false := by
  have h1 : P.toMatrix * Q.toMatrix =
      ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z *
        ((signVal Q.sign : ℂ) * Complex.I ^ overlapCount Q.x Q.z) *
        (signVal (Q.x ⬝ᵥ P.z) : ℂ)) • pauliString (P.x + Q.x) (P.z + Q.z) := by
    simp only [toMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hps : pauliString P.x P.z * pauliString Q.x Q.z =
        (signVal (Q.x ⬝ᵥ P.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
      calc pauliString P.x P.z * pauliString Q.x Q.z
          = pauliXPow P.x * (pauliZPow P.z * pauliXPow Q.x) * pauliZPow Q.z := by
              simp only [pauliString, Matrix.mul_assoc]
        _ = pauliXPow P.x * ((signVal (Q.x ⬝ᵥ P.z) : ℂ) • (pauliXPow Q.x * pauliZPow P.z)) *
              pauliZPow Q.z := by rw [pauliZPow_mul_pauliXPow]
        _ = (signVal (Q.x ⬝ᵥ P.z) : ℂ) •
              ((pauliXPow P.x * pauliXPow Q.x) * (pauliZPow P.z * pauliZPow Q.z)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (signVal (Q.x ⬝ᵥ P.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
              rw [pauliXPow_mul, pauliZPow_mul, pauliString]
    rw [hps, smul_smul]
    congr 1
    ring
  have h2 : Q.toMatrix * P.toMatrix =
      ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z *
        ((signVal Q.sign : ℂ) * Complex.I ^ overlapCount Q.x Q.z) *
        (signVal (P.x ⬝ᵥ Q.z) : ℂ)) • pauliString (P.x + Q.x) (P.z + Q.z) := by
    simp only [toMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hps : pauliString Q.x Q.z * pauliString P.x P.z =
        (signVal (P.x ⬝ᵥ Q.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
      calc pauliString Q.x Q.z * pauliString P.x P.z
          = pauliXPow Q.x * (pauliZPow Q.z * pauliXPow P.x) * pauliZPow P.z := by
              simp only [pauliString, Matrix.mul_assoc]
        _ = pauliXPow Q.x * ((signVal (P.x ⬝ᵥ Q.z) : ℂ) • (pauliXPow P.x * pauliZPow Q.z)) *
              pauliZPow P.z := by rw [pauliZPow_mul_pauliXPow]
        _ = (signVal (P.x ⬝ᵥ Q.z) : ℂ) •
              ((pauliXPow Q.x * pauliXPow P.x) * (pauliZPow Q.z * pauliZPow P.z)) := by
              simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = (signVal (P.x ⬝ᵥ Q.z) : ℂ) • pauliString (P.x + Q.x) (P.z + Q.z) := by
              rw [pauliXPow_mul, pauliZPow_mul, add_comm Q.x P.x, add_comm Q.z P.z, pauliString]
    rw [hps, smul_smul]
  have hps_ne : pauliString (P.x + Q.x) (P.z + Q.z) ≠ 0 := by
    intro h0
    have hent := congrArg (fun M => M 0 (P.x + Q.x)) h0
    simp only [pauliString_apply, zero_add, ↓reduceIte, Matrix.zero_apply] at hent
    have hne : (signVal ((P.z + Q.z) ⬝ᵥ (P.x + Q.x)) : ℂ) ≠ 0 := by
      cases ((P.z + Q.z) ⬝ᵥ (P.x + Q.x)) <;> simp [signVal_false, signVal_true]
    exact hne hent
  have hpre_ne : (signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z *
      ((signVal Q.sign : ℂ) * Complex.I ^ overlapCount Q.x Q.z) ≠ 0 := by
    have hsign_ne (b : Bool) : (signVal b : ℂ) ≠ 0 := by
      cases b <;> simp [signVal_false, signVal_true]
    exact mul_ne_zero (mul_ne_zero (hsign_ne P.sign) (pow_ne_zero _ Complex.I_ne_zero))
      (mul_ne_zero (hsign_ne Q.sign) (pow_ne_zero _ Complex.I_ne_zero))
  rw [h1, h2]
  constructor
  · intro heq
    have hcoeff : ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z *
        ((signVal Q.sign : ℂ) * Complex.I ^ overlapCount Q.x Q.z) *
        (signVal (Q.x ⬝ᵥ P.z) : ℂ)) =
        ((signVal P.sign : ℂ) * Complex.I ^ overlapCount P.x P.z *
        ((signVal Q.sign : ℂ) * Complex.I ^ overlapCount Q.x Q.z) *
        (signVal (P.x ⬝ᵥ Q.z) : ℂ)) :=
      smul_left_injective ℂ hps_ne heq
    have hs := mul_left_cancel₀ hpre_ne hcoeff
    rw [dotProduct_comm Q.x P.z] at hs
    cases h1b : P.x ⬝ᵥ Q.z <;> cases h2b : P.z ⬝ᵥ Q.x
    · rfl
    · rw [h1b, h2b] at hs; simp [signVal_false, signVal_true] at hs; norm_num at hs
    · rw [h1b, h2b] at hs; simp [signVal_false, signVal_true] at hs; norm_num at hs
    · rfl
  · intro hsymp
    rw [dotProduct_comm Q.x P.z]
    have heqb : P.z ⬝ᵥ Q.x = P.x ⬝ᵥ Q.z :=
      ((bool_add_eq_false_iff _ _).mp hsymp).symm
    rw [heqb]

/-- If two signed Paulis commute, their matrix product is again a signed Pauli in `𝒫_n`. -/
theorem exists_mul_of_commute {n : ℕ} {P Q : SignedPauli n}
    (hcomm : P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix) :
    ∃ R : SignedPauli n, R.x = P.x + Q.x ∧ R.z = P.z + Q.z ∧
      R.toMatrix = P.toMatrix * Q.toMatrix := by
  obtain ⟨c, -, hc⟩ := toMatrix_mul_eq_smul P Q
  set U : SignedPauli n := ⟨false, P.x + Q.x, P.z + Q.z⟩
  have hsq : (P.toMatrix * Q.toMatrix) * (P.toMatrix * Q.toMatrix) = 1 := by
    calc (P.toMatrix * Q.toMatrix) * (P.toMatrix * Q.toMatrix)
        = P.toMatrix * (Q.toMatrix * P.toMatrix) * Q.toMatrix := by simp only [Matrix.mul_assoc]
      _ = P.toMatrix * (P.toMatrix * Q.toMatrix) * Q.toMatrix := by rw [← hcomm]
      _ = (P.toMatrix * P.toMatrix) * (Q.toMatrix * Q.toMatrix) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [P.toMatrix_mul_self, Q.toMatrix_mul_self, Matrix.mul_one]
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, U.toMatrix_mul_self] at hsq
  have hc2 : c * c = 1 := by
    have h1 : ((c * c) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)) 0 0 =
        (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) 0 0 := congrArg (fun M => M 0 0) hsq
    simpa using h1
  rcases mul_self_eq_one_iff.mp hc2 with rfl | rfl
  · exact ⟨U, rfl, rfl, by rw [hc, one_smul]⟩
  · refine ⟨U.neg, rfl, rfl, ?_⟩
    rw [toMatrix_neg, hc, neg_one_smul]

/-- Trace of the product of two signed Pauli matrices. -/
theorem trace_toMatrix_mul {n : ℕ} (P Q : SignedPauli n) :
    (P.toMatrix * Q.toMatrix).trace =
      if P = Q then (2 : ℂ) ^ n else if P = Q.neg then -((2 : ℂ) ^ n) else 0 := by
  by_cases hPQ : P = Q
  · subst hPQ
    rw [ite_eq_left rfl, P.toMatrix_mul_self, Matrix.trace_one]
    simp [Fintype.card_bool, Fintype.card_fin]
  · rw [ite_eq_right hPQ]
    by_cases hneg : P = Q.neg
    · subst hneg
      rw [ite_eq_left rfl, toMatrix_neg, Matrix.neg_mul, Q.toMatrix_mul_self, Matrix.trace_neg,
        Matrix.trace_one]
      simp [Fintype.card_bool, Fintype.card_fin]
    · rw [ite_eq_right hneg]
      obtain ⟨c, -, hc⟩ := toMatrix_mul_eq_smul P Q
      rw [hc, Matrix.trace_smul, trace_toMatrix]
      have hne : ¬ (P.x + Q.x = 0 ∧ P.z + Q.z = 0) := by
        rintro ⟨hx, hz⟩
        have hx' : P.x = Q.x := by
          funext i
          exact (bool_add_eq_false_iff (P.x i) (Q.x i)).mp (congrFun hx i)
        have hz' : P.z = Q.z := by
          funext i
          exact (bool_add_eq_false_iff (P.z i) (Q.z i)).mp (congrFun hz i)
        cases hs1 : P.sign <;> cases hs2 : Q.sign
        · exact hPQ (SignedPauli.ext (hs1.trans hs2.symm) hx' hz')
        · exact hneg (SignedPauli.ext (by simp [neg, hs1, hs2]) hx' hz')
        · exact hneg (SignedPauli.ext (by simp [neg, hs1, hs2]) hx' hz')
        · exact hPQ (SignedPauli.ext (hs1.trans hs2.symm) hx' hz')
      simp [hne]

/-- `SignedPauli.toMatrix` is injective: distinct signed Paulis yield distinct matrices. -/
theorem toMatrix_injective {n : ℕ} : Function.Injective (toMatrix (n := n)) := by
  intro P Q hPQ
  have h1 := trace_toMatrix_mul P Q
  rw [hPQ, Q.toMatrix_mul_self, Matrix.trace_one] at h1
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
    Nat.cast_ofNat] at h1
  by_contra hne
  rw [ite_eq_right hne] at h1
  have h2pos : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  split_ifs at h1
  · have h2eq : (2 : ℂ) * (2 : ℂ) ^ n = 0 := by linear_combination h1
    exact mul_ne_zero (by norm_num) h2pos h2eq
  · exact h2pos h1

/-- The two-outcome Pauli POVM `E_P = (I + P) / 2` associated to `P ∈ 𝒫_n`. -/
noncomputable def toPOVM {n : ℕ} (P : SignedPauli n) : TwoOutcomePOVM n :=
  POVM.ofObservable P.toMatrix P.isHermitian_toMatrix P.toMatrix_mul_self

theorem quantumPConcept_toPOVM {n : ℕ} {ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ}
    (hρ : IsDensityMatrix ρ) (P : SignedPauli n) :
    quantumPConcept ρ P.toPOVM = (P.toMatrix * ρ).trace.re := by
  rw [quantumPConcept_eq_observable_trace hρ, toPOVM, POVM.observable_ofObservable]

/-- The uniform distribution over `n`-qubit Pauli measurements `E_Pauli`. -/
noncomputable def uniformPMF (n : ℕ) : PMF (SignedPauli n) :=
  PMF.uniformOfFintype (SignedPauli n)

theorem uniformPMF_apply (n : ℕ) (P : SignedPauli n) :
    uniformPMF n P = ((2 * 4 ^ n : ℕ) : ENNReal)⁻¹ := by
  rw [uniformPMF, PMF.uniformOfFintype_apply, card_eq]

end SignedPauli

/-! ### Definition 4.1: Stabilizer groups and stabilizer states -/

/-- **Definition 4.1 (Stabilizer group)**: an abelian subgroup `S ⊂ 𝒫_n \ {-I^{⊗ n}}` of order
`2^n` under matrix multiplication. -/
@[ext] structure StabilizerGroup (n : ℕ) where
  /-- The underlying finite set of signed Pauli operators. -/
  elems : Finset (SignedPauli n)
  /-- `+I^{⊗ n} ∈ S`. -/
  one_mem : SignedPauli.one n ∈ elems
  /-- `-I^{⊗ n} ∉ S`. -/
  negOne_notMem : SignedPauli.negOne n ∉ elems
  /-- Elements of `S` pairwise commute. -/
  commute : ∀ P ∈ elems, ∀ Q ∈ elems, P.toMatrix * Q.toMatrix = Q.toMatrix * P.toMatrix
  /-- `S` is closed under matrix multiplication. -/
  mul_mem : ∀ P ∈ elems, ∀ Q ∈ elems, ∃ R ∈ elems, R.toMatrix = P.toMatrix * Q.toMatrix
  /-- `|S| = 2^n`. -/
  card_eq : elems.card = 2 ^ n

namespace StabilizerGroup

noncomputable instance (n : ℕ) : Fintype (StabilizerGroup n) :=
  Fintype.ofInjective StabilizerGroup.elems (fun _ _ h => StabilizerGroup.ext h)

/-- No stabilizer group can contain both `P` and `-P`. -/
theorem neg_notMem {n : ℕ} (S : StabilizerGroup n) {P : SignedPauli n} (hP : P ∈ S.elems) :
    P.neg ∉ S.elems := by
  intro hneg
  obtain ⟨R, hR, hRmat⟩ := S.mul_mem P hP P.neg hneg
  rw [SignedPauli.toMatrix_neg, Matrix.mul_neg, P.toMatrix_mul_self,
    ← SignedPauli.toMatrix_negOne] at hRmat
  have hReq : R = SignedPauli.negOne n := SignedPauli.toMatrix_injective hRmat
  exact S.negOne_notMem (hReq ▸ hR)

/-- The density matrix (rank-1 orthogonal projector) `ρ_S = (1 / 2^n) ∑_{P ∈ S} P` of a stabilizer
group `S`. -/
noncomputable def projector {n : ℕ} (S : StabilizerGroup n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • ∑ P ∈ S.elems, P.toMatrix

theorem projector_eq {n : ℕ} (S : StabilizerGroup n) :
    S.projector = ((2 : ℂ) ^ n)⁻¹ • ∑ P ∈ S.elems, P.toMatrix := by
  rfl

/-- Left multiplication by any `Q ∈ S` permutes `S.elems`, leaving `S.projector` invariant. -/
theorem mul_projector {n : ℕ} (S : StabilizerGroup n) {Q : SignedPauli n} (hQ : Q ∈ S.elems) :
    Q.toMatrix * S.projector = S.projector := by
  classical
  rw [projector, Matrix.mul_smul, Finset.mul_sum]
  congr 1
  choose f hf_mem hf_mat using fun (P : S.elems) => S.mul_mem Q hQ P.1 P.2
  have hf_inj : ∀ P₁ P₂ : S.elems, f P₁ = f P₂ → P₁ = P₂ := by
    intro P₁ P₂ heq
    apply Subtype.ext
    apply SignedPauli.toMatrix_injective
    have h1 := hf_mat P₁
    have h2 := hf_mat P₂
    rw [heq] at h1
    have hm : Q.toMatrix * P₁.1.toMatrix = Q.toMatrix * P₂.1.toMatrix := h1.symm.trans h2
    calc P₁.1.toMatrix = (Q.toMatrix * Q.toMatrix) * P₁.1.toMatrix := by
          rw [Q.toMatrix_mul_self, Matrix.one_mul]
      _ = Q.toMatrix * (Q.toMatrix * P₁.1.toMatrix) := by rw [Matrix.mul_assoc]
      _ = Q.toMatrix * (Q.toMatrix * P₂.1.toMatrix) := by rw [hm]
      _ = (Q.toMatrix * Q.toMatrix) * P₂.1.toMatrix := by rw [Matrix.mul_assoc]
      _ = P₂.1.toMatrix := by rw [Q.toMatrix_mul_self, Matrix.one_mul]
  let e : S.elems ≃ S.elems :=
    Equiv.ofBijective (fun P => ⟨f P, hf_mem P⟩)
      (Finite.injective_iff_bijective.mp fun P₁ P₂ h => hf_inj P₁ P₂ (congrArg Subtype.val h))
  calc ∑ P ∈ S.elems, Q.toMatrix * P.toMatrix
      = ∑ P : S.elems, Q.toMatrix * P.1.toMatrix := (Finset.sum_attach S.elems _).symm
    _ = ∑ P : S.elems, (e P).1.toMatrix := by
        refine Finset.sum_congr rfl fun P _ => (hf_mat P).symm
    _ = ∑ P : S.elems, P.1.toMatrix := Equiv.sum_comp e (fun P : S.elems => P.1.toMatrix)
    _ = ∑ P ∈ S.elems, P.toMatrix := Finset.sum_attach S.elems _

theorem isHermitian_projector {n : ℕ} (S : StabilizerGroup n) : S.projector.IsHermitian := by
  rw [Matrix.IsHermitian, projector, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have hstar : star (((2 : ℂ) ^ n)⁻¹) = ((2 : ℂ) ^ n)⁻¹ := by simp
  rw [hstar]
  congr 1
  exact Finset.sum_congr rfl fun P _ => P.isHermitian_toMatrix.eq

theorem projector_mul_self {n : ℕ} (S : StabilizerGroup n) :
    S.projector * S.projector = S.projector := by
  calc S.projector * S.projector
      = ((2 : ℂ) ^ n)⁻¹ • ((∑ Q ∈ S.elems, Q.toMatrix) * S.projector) := by
          conv_lhs => arg 1; rw [projector]
          rw [Matrix.smul_mul]
    _ = ((2 : ℂ) ^ n)⁻¹ • ∑ Q ∈ S.elems, (Q.toMatrix * S.projector) := by
          rw [Finset.sum_mul]
    _ = ((2 : ℂ) ^ n)⁻¹ • ∑ _Q ∈ S.elems, S.projector := by
          congr 1
          exact Finset.sum_congr rfl fun Q hQ => S.mul_projector hQ
    _ = (((2 : ℂ) ^ n)⁻¹ * (S.elems.card : ℂ)) • S.projector := by
          rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    _ = S.projector := by
          rw [S.card_eq]
          push_cast
          rw [inv_mul_cancel₀ (pow_ne_zero n (by norm_num)), one_smul]

theorem trace_projector {n : ℕ} (S : StabilizerGroup n) : S.projector.trace = 1 := by
  rw [projector, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  rw [Finset.sum_eq_single (SignedPauli.one n)]
  · rw [SignedPauli.trace_toMatrix]
    simp [SignedPauli.one, signVal_false]
  · intro P hP hP1
    rw [SignedPauli.trace_toMatrix]
    split_ifs with h0
    · exfalso
      cases hs : P.sign
      · have hPeq : P = SignedPauli.one n := SignedPauli.ext hs h0.1 h0.2
        exact hP1 hPeq
      · have hPneg : P = SignedPauli.negOne n := SignedPauli.ext hs h0.1 h0.2
        exact S.negOne_notMem (hPneg ▸ hP)
    · rfl
  · intro h; exact absurd S.one_mem h

/-- Every stabilizer projector is a valid density matrix. -/
theorem isDensityMatrix_projector {n : ℕ} (S : StabilizerGroup n) :
    IsDensityMatrix S.projector := by
  refine ⟨?_, S.trace_projector⟩
  have h : S.projector = S.projectorᴴ * S.projector := by
    rw [S.isHermitian_projector.eq, S.projector_mul_self]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self S.projector

/-- The stabilizer state as a `QuantumState n`. -/
noncomputable def toState {n : ℕ} (S : StabilizerGroup n) : QuantumState n :=
  ⟨S.projector, S.isDensityMatrix_projector⟩

theorem toState_val {n : ℕ} (S : StabilizerGroup n) : S.toState.val = S.projector := by
  rfl

/-- **Pure-state characterization (Definition 4.1)**: `S.projector` is a rank-1 pure state
`|ψ⟩⟨ψ|` for a unit vector `ψ` stabilized by every `P ∈ S.elems`. -/
theorem exists_unitVec_projector {n : ℕ} (S : StabilizerGroup n) :
    ∃ ψ : EuclideanSpace ℂ (Fin n → Bool), ‖ψ‖ = 1 ∧
      S.projector = pureState ψ ∧
      ∀ P ∈ S.elems, P.toMatrix *ᵥ ψ.ofLp = ψ.ofLp := by
  have hH := S.isHermitian_projector
  have hsq := S.projector_mul_self
  have heig01 : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hv := hH.mulVec_eigenvectorBasis i
    have h2 : S.projector *ᵥ (S.projector *ᵥ (hH.eigenvectorBasis i).ofLp) =
        (hH.eigenvalues i * hH.eigenvalues i) • (hH.eigenvectorBasis i).ofLp := by
      rw [hv, Matrix.mulVec_smul, hv, smul_smul]
    rw [Matrix.mulVec_mulVec, hsq, hv] at h2
    have hne : (hH.eigenvectorBasis i).ofLp ≠ 0 := by
      intro h0
      have hnorm : ‖hH.eigenvectorBasis i‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
      have : hH.eigenvectorBasis i = 0 := by
        ext x; exact congrFun h0 x
      rw [this, norm_zero] at hnorm
      norm_num at hnorm
    have hre : hH.eigenvalues i = hH.eigenvalues i * hH.eigenvalues i :=
      smul_left_injective ℝ hne h2
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum_eig : ∑ i, hH.eigenvalues i = 1 := by
    have htr := hH.trace_eq_sum_eigenvalues
    rw [S.trace_projector] at htr
    have hre := congrArg Complex.re htr
    simp only [Complex.one_re, Complex.re_sum] at hre
    exact hre.symm
  have hex : ∃ i₀, hH.eigenvalues i₀ = 1 := by
    by_contra hnone
    push Not at hnone
    have hall0 : ∀ i, hH.eigenvalues i = 0 := fun i =>
      (heig01 i).resolve_right (hnone i)
    simp [hall0] at hsum_eig
  obtain ⟨i₀, hi₀⟩ := hex
  have hother : ∀ i, i ≠ i₀ → hH.eigenvalues i = 0 := by
    intro i hi
    rcases heig01 i with h0 | h1
    · exact h0
    · exfalso
      have hge : hH.eigenvalues i₀ + hH.eigenvalues i ≤ ∑ j, hH.eigenvalues j := by
        have hsub : ({i₀, i} : Finset (Fin n → Bool)) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ =>
          S.isDensityMatrix_projector.posSemidef.eigenvalues_nonneg j
        rw [Finset.sum_pair hi.symm] at hle
        exact hle
      linarith
  set ψ := hH.eigenvectorBasis i₀
  have hψ_norm : ‖ψ‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i₀
  have hproj_eq : S.projector = pureState ψ := by
    rw [hH.spectral_theorem]
    ext a b
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      pureState_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose]
    rw [Finset.sum_eq_single i₀]
    · simp only [mul_ite, mul_zero]
      rw [Finset.sum_eq_single i₀]
      · simp [hi₀, ψ]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · intro j _ hj
      have hj0 : hH.eigenvalues j = 0 := hother j hj
      simp [hj0]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  refine ⟨ψ, hψ_norm, hproj_eq, fun P hP => ?_⟩
  have hPproj : P.toMatrix * S.projector = S.projector := S.mul_projector hP
  have hmul := congrArg (fun M => M *ᵥ ψ.ofLp) hPproj
  rw [← Matrix.mulVec_mulVec] at hmul
  have hself : S.projector *ᵥ ψ.ofLp = ψ.ofLp := by
    have := hH.mulVec_eigenvectorBasis i₀
    simpa [ψ, hi₀] using this
  rwa [hself] at hmul

/-- **Lemma 4.3 (`lemma:pauli_measure_trace`, trace form)**:
for any `P ∈ 𝒫_n` and stabilizer group `S`,
`Tr(P · ρ_S)` equals `1` if `P ∈ S`, `-1` if `-P ∈ S`, and `0` otherwise. -/
theorem trace_pauli_mul_projector {n : ℕ} (S : StabilizerGroup n) (P : SignedPauli n) :
    (P.toMatrix * S.projector).trace =
      if P ∈ S.elems then 1 else if P.neg ∈ S.elems then -1 else 0 := by
  rw [projector, Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hterm : ∀ Q ∈ S.elems, (P.toMatrix * Q.toMatrix).trace =
      if P = Q then (2 : ℂ) ^ n else if P = Q.neg then -((2 : ℂ) ^ n) else 0 :=
    fun Q _ => SignedPauli.trace_toMatrix_mul P Q
  rw [Finset.sum_congr rfl hterm]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  by_cases hP : P ∈ S.elems
  · rw [ite_eq_left hP, Finset.sum_eq_single P]
    · rw [ite_eq_left rfl, inv_mul_cancel₀ h2ne]
    · intro Q hQ hQP
      rw [ite_eq_right hQP.symm]
      have hne : P ≠ Q.neg := by
        intro heq
        have hQneg : P.neg = Q := by rw [heq, SignedPauli.neg_neg]
        exact S.neg_notMem hP (hQneg ▸ hQ)
      rw [ite_eq_right hne]
    · intro h; exact absurd hP h
  · rw [ite_eq_right hP]
    by_cases hPn : P.neg ∈ S.elems
    · rw [ite_eq_left hPn, Finset.sum_eq_single P.neg]
      · rw [ite_eq_right P.neg_ne_self.symm, ite_eq_left P.neg_neg.symm, mul_neg,
          inv_mul_cancel₀ h2ne]
      · intro Q hQ hQPn
        have h1 : P ≠ Q := fun h => hP (h ▸ hQ)
        have h2 : P ≠ Q.neg := fun h => hQPn (by rw [h, SignedPauli.neg_neg])
        rw [ite_eq_right h1, ite_eq_right h2]
      · intro h; exact absurd hPn h
    · rw [ite_eq_right hPn]
      have hzero : ∑ Q ∈ S.elems,
          (if P = Q then (2 : ℂ) ^ n else if P = Q.neg then -((2 : ℂ) ^ n) else 0) = 0 := by
        refine Finset.sum_eq_zero fun Q hQ => ?_
        have h1 : P ≠ Q := fun h => hP (h ▸ hQ)
        have h2 : P ≠ Q.neg := fun h => hPn (by rw [h, SignedPauli.neg_neg]; exact hQ)
        rw [ite_eq_right h1, ite_eq_right h2]
      rw [hzero, mul_zero]

/-- **Lemma 4.3 (`lemma:pauli_measure_trace`, POVM acceptance probability form)**:
for `E = (I + P) / 2` and stabilizer state `ρ_S`:
* `Tr(E ρ_S) = 1 ↔ P ∈ S`,
* `Tr(E ρ_S) = 1/2 ↔ P ∉ S ∧ -P ∉ S`,
* `Tr(E ρ_S) = 0 ↔ -P ∈ S`. -/
theorem pauli_measure_trace_eq {n : ℕ} (S : StabilizerGroup n) (P : SignedPauli n) :
    (P.toPOVM.densityProb S.projector false = 1 ↔ P ∈ S.elems) ∧
    (P.toPOVM.densityProb S.projector false = 1 / 2 ↔ P ∉ S.elems ∧ P.neg ∉ S.elems) ∧
    (P.toPOVM.densityProb S.projector false = 0 ↔ P.neg ∈ S.elems) := by
  have hf : quantumPConcept S.projector P.toPOVM =
      if P ∈ S.elems then (1 : ℝ) else if P.neg ∈ S.elems then -1 else 0 := by
    rw [SignedPauli.quantumPConcept_toPOVM S.isDensityMatrix_projector,
      S.trace_pauli_mul_projector]
    split_ifs <;> simp
  have hp : P.toPOVM.densityProb S.projector false =
      (1 + quantumPConcept S.projector P.toPOVM) / 2 := by
    rw [quantumPConcept_eq]; ring
  rw [hp, hf]
  by_cases hP : P ∈ S.elems
  · have hPn : P.neg ∉ S.elems := S.neg_notMem hP
    simp only [hP, ↓reduceIte, hPn, not_true_eq_false, false_and]
    constructor <;> [norm_num; constructor <;> norm_num]
  · by_cases hPn : P.neg ∈ S.elems
    · simp only [hP, ↓reduceIte, hPn, not_true_eq_false, and_false]
      constructor <;> [norm_num; constructor <;> norm_num]
    · simp only [hP, ↓reduceIte, hPn, not_false_eq_true, and_self]
      constructor <;> [norm_num; constructor <;> norm_num]

/-- Distinct stabilizer groups yield distinct stabilizer states. -/
theorem projector_injective {n : ℕ} : Function.Injective (projector (n := n)) := by
  intro S₁ S₂ h
  ext P
  have h1 := (S₁.pauli_measure_trace_eq P).1
  have h2 := (S₂.pauli_measure_trace_eq P).1
  rw [h] at h1
  exact h1.symm.trans h2

/-- A stabilizer group's elements form a finite group under Pauli multiplication. -/
noncomputable def mulElem {n : ℕ} (S : StabilizerGroup n) (P Q : S.elems) : S.elems :=
  let h := S.mul_mem P.1 P.2 Q.1 Q.2
  ⟨h.choose, h.choose_spec.1⟩

private theorem toMatrix_mulElem {n : ℕ} (S : StabilizerGroup n) (P Q : S.elems) :
    (S.mulElem P Q).1.toMatrix = P.1.toMatrix * Q.1.toMatrix :=
  (S.mul_mem P.1 P.2 Q.1 Q.2).choose_spec.2

/-- **Proposition 4.2 (`prop:stabilizer_intersection`)**:
for any two distinct `n`-qubit stabilizer states `ρ_S ≠ ρ_{S'}`, the intersection of their
stabilizer groups satisfies `2 · |S ∩ S'| ≤ 2^n` (and `|S ∩ S'| ≤ 2^{n - 1}`). -/
theorem stabilizer_intersection_card_le {n : ℕ} {S S' : StabilizerGroup n}
    (hne : S.projector ≠ S'.projector) :
    2 * (S.elems ∩ S'.elems).card ≤ 2 ^ n ∧ (S.elems ∩ S'.elems).card ≤ 2 ^ (n - 1) := by
  classical
  let _ : Group S.elems :=
    { mul := S.mulElem
      one := ⟨SignedPauli.one n, S.one_mem⟩
      inv := id
      mul_assoc := fun a b c => by
        apply Subtype.ext; apply SignedPauli.toMatrix_injective
        change (S.mulElem (S.mulElem a b) c).1.toMatrix = (S.mulElem a (S.mulElem b c)).1.toMatrix
        rw [S.toMatrix_mulElem, S.toMatrix_mulElem, S.toMatrix_mulElem, S.toMatrix_mulElem,
          Matrix.mul_assoc]
      one_mul := fun a => by
        apply Subtype.ext; apply SignedPauli.toMatrix_injective
        change (S.mulElem ⟨SignedPauli.one n, S.one_mem⟩ a).1.toMatrix = a.1.toMatrix
        rw [S.toMatrix_mulElem, SignedPauli.toMatrix_one, Matrix.one_mul]
      mul_one := fun a => by
        apply Subtype.ext; apply SignedPauli.toMatrix_injective
        change (S.mulElem a ⟨SignedPauli.one n, S.one_mem⟩).1.toMatrix = a.1.toMatrix
        rw [S.toMatrix_mulElem, SignedPauli.toMatrix_one, Matrix.mul_one]
      inv_mul_cancel := fun a => by
        apply Subtype.ext; apply SignedPauli.toMatrix_injective
        change (S.mulElem a a).1.toMatrix = (SignedPauli.one n).toMatrix
        rw [S.toMatrix_mulElem, a.1.toMatrix_mul_self, SignedPauli.toMatrix_one] }
  let H : Subgroup S.elems :=
    { carrier := { P | P.1 ∈ S'.elems }
      mul_mem' := by
        intro a b ha hb
        obtain ⟨R, hR, hRmat⟩ := S'.mul_mem a.1 ha b.1 hb
        have heq : (a * b).1 = R :=
          SignedPauli.toMatrix_injective ((S.toMatrix_mulElem a b).trans hRmat.symm)
        change (a * b).1 ∈ S'.elems
        rw [heq]
        exact hR
      one_mem' := S'.one_mem
      inv_mem' := fun {a} ha => ha }
  have hcard_H : Fintype.card H = (S.elems ∩ S'.elems).card := by
    have e : H ≃ { P : SignedPauli n // P ∈ S.elems ∩ S'.elems } :=
      { toFun := fun ⟨⟨P, hP⟩, hP'⟩ => ⟨P, Finset.mem_inter.mpr ⟨hP, hP'⟩⟩
        invFun := fun ⟨P, hP⟩ => ⟨⟨P, (Finset.mem_inter.mp hP).1⟩, (Finset.mem_inter.mp hP).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  have hdvd : (S.elems ∩ S'.elems).card ∣ 2 ^ n := by
    have hlag := Subgroup.card_subgroup_dvd_card H
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hcard_H, Fintype.card_coe,
      S.card_eq] at hlag
    exact hlag
  have hlt : (S.elems ∩ S'.elems).card < 2 ^ n := by
    have hle : (S.elems ∩ S'.elems).card ≤ 2 ^ n := by
      rw [← S.card_eq]
      exact Finset.card_le_card Finset.inter_subset_left
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hlt
    · exfalso
      have hsub : S.elems ⊆ S'.elems := by
        have hinter : S.elems ∩ S'.elems = S.elems :=
          Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [S.card_eq, heq])
        intro P hP
        exact (Finset.mem_inter.mp (hinter.symm ▸ hP)).2
      have heq_elems : S.elems = S'.elems :=
        Finset.eq_of_subset_of_card_le hsub (by rw [S.card_eq, S'.card_eq])
      exact hne (congrArg StabilizerGroup.projector (StabilizerGroup.ext heq_elems))
  obtain ⟨k, hk⟩ := hdvd
  have hk2 : 2 ≤ k := by
    by_contra hklt
    interval_cases k
    · simp at hk
    · omega
  have hmul : 2 * (S.elems ∩ S'.elems).card ≤ 2 ^ n := by
    calc 2 * (S.elems ∩ S'.elems).card ≤ k * (S.elems ∩ S'.elems).card :=
          Nat.mul_le_mul_right _ hk2
      _ = 2 ^ n := by rw [mul_comm, ← hk]
  refine ⟨hmul, ?_⟩
  have hpos : 1 ≤ (S.elems ∩ S'.elems).card :=
    Finset.card_pos.mpr ⟨SignedPauli.one n, Finset.mem_inter.mpr ⟨S.one_mem, S'.one_mem⟩⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso; omega
  · have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
    omega

/-! ### Lemma 4.4 (`lemma:stabilizer_correlations`) -/

/-- Exact correlation formula for two stabilizer states under uniform Pauli measurements:
`⟨f_{ρ_S}, f_{ρ_{S'}}⟩_D = (|S ∩ S'| - |S ∩ (-S')|) / 4^n`. -/
theorem stabilizer_inner_eq {n : ℕ} (S S' : StabilizerGroup n) :
    pconceptInner (SignedPauli.uniformPMF n)
      (fun P => quantumPConcept S.projector P.toPOVM)
      (fun P => quantumPConcept S'.projector P.toPOVM) =
      (((S.elems ∩ S'.elems).card : ℝ) -
        ((S.elems ∩ S'.elems.image SignedPauli.neg).card : ℝ)) / (4 : ℝ) ^ n := by
  classical
  have hf (T : StabilizerGroup n) (P : SignedPauli n) :
      quantumPConcept T.projector P.toPOVM =
        if P ∈ T.elems then (1 : ℝ) else if P.neg ∈ T.elems then -1 else 0 := by
    rw [SignedPauli.quantumPConcept_toPOVM T.isDensityMatrix_projector,
      T.trace_pauli_mul_projector]
    split_ifs <;> simp
  rw [pconceptInner_eq_sum]
  simp_rw [SignedPauli.uniformPMF_apply]
  rw [← Finset.mul_sum]
  have hwt : ((((2 * 4 ^ n : ℕ) : ENNReal)⁻¹).toReal) = (2 * (4 : ℝ) ^ n)⁻¹ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
    push_cast
    rfl
  rw [hwt]
  have hsum : ∑ P : SignedPauli n,
      quantumPConcept S.projector P.toPOVM * quantumPConcept S'.projector P.toPOVM =
      2 * (((S.elems ∩ S'.elems).card : ℝ) -
        ((S.elems ∩ S'.elems.image SignedPauli.neg).card : ℝ)) := by
    have hsplit (P : SignedPauli n) :
        quantumPConcept S.projector P.toPOVM * quantumPConcept S'.projector P.toPOVM =
          (if P ∈ S.elems ∩ S'.elems then (1 : ℝ) else 0) +
          (if P.neg ∈ S.elems ∩ S'.elems then (1 : ℝ) else 0) -
          (if P ∈ S.elems ∩ S'.elems.image SignedPauli.neg then (1 : ℝ) else 0) -
          (if P.neg ∈ S.elems ∩ S'.elems.image SignedPauli.neg then (1 : ℝ) else 0) := by
      rw [hf S P, hf S' P]
      have hmem_neg (T : StabilizerGroup n) (Q : SignedPauli n) :
          Q ∈ T.elems.image SignedPauli.neg ↔ Q.neg ∈ T.elems := by
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨R, hR, rfl⟩; rwa [SignedPauli.neg_neg]
        · intro h; exact ⟨Q.neg, h, SignedPauli.neg_neg Q⟩
      simp only [Finset.mem_inter, hmem_neg, SignedPauli.neg_neg]
      by_cases h1 : P ∈ S.elems <;> by_cases h2 : P ∈ S'.elems
      · have h1n := S.neg_notMem h1
        have h2n := S'.neg_notMem h2
        simp [h1, h2, h1n, h2n]
      · by_cases h2n : P.neg ∈ S'.elems
        · have h1n := S.neg_notMem h1
          simp [h1, h2, h1n, h2n]
        · have h1n := S.neg_notMem h1
          simp [h1, h2, h1n, h2n]
      · by_cases h1n : P.neg ∈ S.elems
        · have h2n := S'.neg_notMem h2
          simp [h1, h2, h1n, h2n]
        · have h2n := S'.neg_notMem h2
          simp [h1, h2, h1n, h2n]
      · by_cases h1n : P.neg ∈ S.elems <;> by_cases h2n : P.neg ∈ S'.elems <;>
          simp [h1, h2, h1n, h2n]
    simp_rw [hsplit]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hcard_univ (A : Finset (SignedPauli n)) :
        (∑ P : SignedPauli n, if P ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
      simp
    have hcard_neg (A : Finset (SignedPauli n)) :
        (∑ P : SignedPauli n, if P.neg ∈ A then (1 : ℝ) else 0) = (A.card : ℝ) := by
      let e : SignedPauli n ≃ SignedPauli n :=
        ⟨SignedPauli.neg, SignedPauli.neg, SignedPauli.neg_neg, SignedPauli.neg_neg⟩
      change (∑ P : SignedPauli n, if e P ∈ A then (1 : ℝ) else 0) = (A.card : ℝ)
      rw [Equiv.sum_comp e (fun P => if P ∈ A then (1 : ℝ) else 0)]
      simp
    rw [hcard_univ, hcard_neg, hcard_univ, hcard_neg]
    ring
  rw [hsum]
  have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  field_simp [h4ne]

/-- Either `S ∩ (-S')` is empty or it has the same cardinality as `S ∩ S'`. -/
theorem card_inter_neg_eq_zero_or_eq {n : ℕ} (S S' : StabilizerGroup n) :
    (S.elems ∩ S'.elems.image SignedPauli.neg).card = 0 ∨
      (S.elems ∩ S'.elems.image SignedPauli.neg).card = (S.elems ∩ S'.elems).card := by
  classical
  rcases (S.elems ∩ S'.elems.image SignedPauli.neg).eq_empty_or_nonempty with hemp | ⟨P₀, hP₀⟩
  · exact Or.inl (by rw [hemp, Finset.card_empty])
  · right
    have hP₀S : P₀ ∈ S.elems := (Finset.mem_inter.mp hP₀).1
    have hP₀S' : P₀.neg ∈ S'.elems := by
      obtain ⟨R, hR, hRP⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hP₀).2
      have : P₀.neg = R := by rw [← hRP, SignedPauli.neg_neg]
      exact this ▸ hR
    let A := S.elems ∩ S'.elems.image SignedPauli.neg
    let B := S.elems ∩ S'.elems
    have hmap : ∀ Q ∈ A, ∃ R ∈ B, R.toMatrix = P₀.toMatrix * Q.toMatrix := by
      intro Q hQ
      have hQS : Q ∈ S.elems := (Finset.mem_inter.mp hQ).1
      have hQS' : Q.neg ∈ S'.elems := by
        obtain ⟨W, hW, hWQ⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hQ).2
        have : Q.neg = W := by rw [← hWQ, SignedPauli.neg_neg]
        exact this ▸ hW
      obtain ⟨R, hRS, hRmat⟩ := S.mul_mem P₀ hP₀S Q hQS
      obtain ⟨R', hR'S', hR'mat⟩ := S'.mul_mem P₀.neg hP₀S' Q.neg hQS'
      have hRR' : R = R' := by
        apply SignedPauli.toMatrix_injective
        rw [hRmat, hR'mat, SignedPauli.toMatrix_neg, SignedPauli.toMatrix_neg, neg_mul_neg]
      exact ⟨R, Finset.mem_inter.mpr ⟨hRS, hRR' ▸ hR'S'⟩, hRmat⟩
    have hmap_back : ∀ R ∈ B, ∃ Q ∈ A, Q.toMatrix = P₀.toMatrix * R.toMatrix := by
      intro R hR
      have hRS : R ∈ S.elems := (Finset.mem_inter.mp hR).1
      have hRS' : R ∈ S'.elems := (Finset.mem_inter.mp hR).2
      obtain ⟨Q, hQS, hQmat⟩ := S.mul_mem P₀ hP₀S R hRS
      obtain ⟨W, hWS', hWmat⟩ := S'.mul_mem P₀.neg hP₀S' R hRS'
      have hQW : Q.neg = W := by
        apply SignedPauli.toMatrix_injective
        rw [SignedPauli.toMatrix_neg, hQmat, hWmat, SignedPauli.toMatrix_neg, neg_mul]
      refine ⟨Q, Finset.mem_inter.mpr ⟨hQS, Finset.mem_image.mpr ⟨W, hWS', ?_⟩⟩, hQmat⟩
      rw [← hQW, SignedPauli.neg_neg]
    choose f hfB hfmat using fun (Q : { x // x ∈ A }) => hmap Q.1 Q.2
    choose g hgA hgmat using fun (R : { x // x ∈ B }) => hmap_back R.1 R.2
    have e : { x // x ∈ A } ≃ { x // x ∈ B } :=
      { toFun := fun Q => ⟨f Q, hfB Q⟩
        invFun := fun R => ⟨g R, hgA R⟩
        left_inv := fun Q => by
          apply Subtype.ext; apply SignedPauli.toMatrix_injective
          rw [hgmat ⟨f Q, hfB Q⟩, hfmat Q, ← Matrix.mul_assoc, P₀.toMatrix_mul_self,
            Matrix.one_mul]
        right_inv := fun R => by
          apply Subtype.ext; apply SignedPauli.toMatrix_injective
          rw [hfmat ⟨g R, hgA R⟩, hgmat R, ← Matrix.mul_assoc, P₀.toMatrix_mul_self,
            Matrix.one_mul] }
    have hc := Fintype.card_congr e
    simpa only [Fintype.card_coe] using hc

/-- **Lemma 4.4 (`lemma:stabilizer_correlations`, self-correlation)**:
for every `n`-qubit stabilizer state `ρ_S`, `‖f_{ρ_S}‖_D^2 = 1 / 2^n`. -/
theorem stabilizer_self_corr {n : ℕ} (S : StabilizerGroup n) :
    pconceptNormSq (SignedPauli.uniformPMF n) (fun P => quantumPConcept S.projector P.toPOVM) =
      1 / (2 : ℝ) ^ n := by
  rw [pconceptNormSq_eq_inner, stabilizer_inner_eq]
  have hdisj : S.elems ∩ S.elems.image SignedPauli.neg = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    have h1 := (Finset.mem_inter.mp hP).1
    obtain ⟨Q, hQ, hQP⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hP).2
    have hPneg : P.neg = Q := by rw [← hQP, SignedPauli.neg_neg]
    exact S.neg_notMem h1 (hPneg ▸ hQ)
  rw [Finset.inter_self, hdisj, Finset.card_empty, S.card_eq]
  push_cast
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have h2ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [h4, sub_zero]
  field_simp [h2ne]

/-- **Lemma 4.4 (`lemma:stabilizer_correlations`, off-diagonal correlation bound)**:
for any two distinct `n`-qubit stabilizer states `ρ_S ≠ ρ_{S'}`,
`|⟨f_{ρ_S}, f_{ρ_{S'}}⟩_D| ≤ 1 / 2^{n + 1}`. -/
theorem stabilizer_abs_corr_le {n : ℕ} {S S' : StabilizerGroup n}
    (hne : S.projector ≠ S'.projector) :
    |pconceptInner (SignedPauli.uniformPMF n)
      (fun P => quantumPConcept S.projector P.toPOVM)
      (fun P => quantumPConcept S'.projector P.toPOVM)| ≤ 1 / (2 : ℝ) ^ (n + 1) := by
  rw [stabilizer_inner_eq]
  rcases card_inter_neg_eq_zero_or_eq S S' with h0 | heq
  · rw [h0, Nat.cast_zero, sub_zero, abs_of_nonneg (by positivity)]
    have hinter := (stabilizer_intersection_card_le hne).1
    have hinterR : (2 : ℝ) * (S.elems ∩ S'.elems).card ≤ (2 : ℝ) ^ n := by exact_mod_cast hinter
    have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [h4, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rw [heq, sub_self, zero_div, abs_zero]
    positivity

/-- The computational basis state `|0⟩^{⊗ n}` stabilizer group `{ +Z^b : b ∈ {0, 1}^n }`. -/
def allZero (n : ℕ) : StabilizerGroup n where
  elems := Finset.univ.image fun b : Fin n → Bool => ⟨false, 0, b⟩
  one_mem := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
  negOne_notMem := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro b h
    have := congrArg SignedPauli.sign h
    simp [SignedPauli.negOne] at this
  commute := by
    intro P hP Q hQ
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hQ
    rw [SignedPauli.commute_iff_symplectic]
    simp [bool_zero_eq_false]
  mul_mem := by
    intro P hP Q hQ
    obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hP
    obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hQ
    refine ⟨⟨false, 0, b₁ + b₂⟩, Finset.mem_image.mpr ⟨b₁ + b₂, Finset.mem_univ _, rfl⟩, ?_⟩
    simp [SignedPauli.toMatrix, SignedPauli.overlapCount, signVal_false, pauliString,
      pauliXPow_zero, pauliZPow_mul]
  card_eq := by
    rw [Finset.card_image_of_injective]
    · simp [Fintype.card_bool, Fintype.card_fin]
    · intro b₁ b₂ h; exact congrArg SignedPauli.z h

/-- The stabilizer group of `|0⟩^{⊗ (n - 1)} ⊗ |+⟩` (for `n ≥ 1`): `Z` on the first `n - 1`
qubits and `X` on the last qubit. -/
def lastPlus (n : ℕ) (hn : 1 ≤ n) : StabilizerGroup n :=
  let last : Fin n := ⟨n - 1, by omega⟩
  let gen : (Fin n → Bool) → SignedPauli n := fun b =>
    ⟨false, fun i => if i = last then b last else false,
      fun i => if i = last then false else b i⟩
  { elems := Finset.univ.image gen
    one_mem := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by
      ext i <;> simp [gen, SignedPauli.one, bool_zero_eq_false]⟩
    negOne_notMem := by
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro b h
      have := congrArg SignedPauli.sign h
      simp [gen, SignedPauli.negOne] at this
    commute := by
      intro P hP Q hQ
      obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hQ
      rw [SignedPauli.commute_iff_symplectic]
      have hdot (u v : Fin n → Bool) :
          (fun i => if i = last then u last else false) ⬝ᵥ
            (fun i => if i = last then false else v i) = false := by
        rw [dotProduct, ← bool_zero_eq_false]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : i = last
        · rw [ite_eq_left hi, ite_eq_left hi]; exact mul_zero _
        · rw [ite_eq_right hi, ite_eq_right hi]; exact zero_mul _
      have hdot' (u v : Fin n → Bool) :
          (fun i => if i = last then false else u i) ⬝ᵥ
            (fun i => if i = last then v last else false) = false := by
        rw [dotProduct_comm]; exact hdot v u
      change ((fun i => if i = last then b₁ last else false) ⬝ᵥ
          (fun i => if i = last then false else b₂ i) +
        (fun i => if i = last then false else b₁ i) ⬝ᵥ
          (fun i => if i = last then b₂ last else false)) = false
      rw [hdot b₁ b₂, hdot' b₁ b₂]
      rfl
    mul_mem := by
      intro P hP Q hQ
      obtain ⟨b₁, _, rfl⟩ := Finset.mem_image.mp hP
      obtain ⟨b₂, _, rfl⟩ := Finset.mem_image.mp hQ
      refine ⟨gen (b₁ + b₂), Finset.mem_image.mpr ⟨b₁ + b₂, Finset.mem_univ _, rfl⟩, ?_⟩
      have hov (b : Fin n → Bool) : SignedPauli.overlapCount (gen b).x (gen b).z = 0 := by
        rw [SignedPauli.overlapCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _
        by_cases hi : i = last <;> simp [gen, hi]
      have hzx : (gen b₁).z ⬝ᵥ (gen b₂).x = false := by
        rw [dotProduct, ← bool_zero_eq_false]
        refine Finset.sum_eq_zero fun i _ => ?_
        dsimp only [gen]
        by_cases hi : i = last
        · rw [ite_eq_left hi, ite_eq_left hi]; exact zero_mul _
        · rw [ite_eq_right hi, ite_eq_right hi]; exact mul_zero _
      have hxadd : (gen b₁).x + (gen b₂).x = (gen (b₁ + b₂)).x := by
        funext i
        dsimp only [gen, Pi.add_apply]
        by_cases hi : i = last
        · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, bool_add_self]
      have hzadd : (gen b₁).z + (gen b₂).z = (gen (b₁ + b₂)).z := by
        funext i
        dsimp only [gen, Pi.add_apply]
        by_cases hi : i = last
        · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi, bool_add_self]
        · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi]
      have hsign (b : Fin n → Bool) : (gen b).sign = false := rfl
      simp only [SignedPauli.toMatrix, hov, pow_zero, hsign, signVal_false, Complex.ofReal_one,
        one_mul, one_smul, pauliString]
      calc pauliXPow (gen (b₁ + b₂)).x * pauliZPow (gen (b₁ + b₂)).z
          = (pauliXPow (gen b₁).x * pauliXPow (gen b₂).x) *
              (pauliZPow (gen b₁).z * pauliZPow (gen b₂).z) := by
            rw [← hxadd, ← hzadd, pauliXPow_mul, pauliZPow_mul]
        _ = pauliXPow (gen b₁).x * (pauliXPow (gen b₂).x * pauliZPow (gen b₁).z) *
              pauliZPow (gen b₂).z := by simp only [Matrix.mul_assoc]
        _ = pauliXPow (gen b₁).x * (pauliZPow (gen b₁).z * pauliXPow (gen b₂).x) *
              pauliZPow (gen b₂).z := by
            rw [pauliZPow_mul_pauliXPow, dotProduct_comm, hzx, signVal_false,
              Complex.ofReal_one, one_smul]
        _ = (pauliXPow (gen b₁).x * pauliZPow (gen b₁).z) *
              (pauliXPow (gen b₂).x * pauliZPow (gen b₂).z) := by simp only [Matrix.mul_assoc]
    card_eq := by
      rw [Finset.card_image_of_injective]
      · simp [Fintype.card_bool, Fintype.card_fin]
      · intro b₁ b₂ h
        funext i
        by_cases hi : i = last
        · subst hi
          have hx := congrFun (congrArg SignedPauli.x h) last
          simpa [gen] using hx
        · have hz := congrFun (congrArg SignedPauli.z h) i
          simpa [gen, hi] using hz }

/-- **Lemma 4.4 (`lemma:stabilizer_correlations`, tightness)**:
for every `n ≥ 1`, `ρ = |0⟩⟨0|^{⊗ n}` and `ρ' = |0⟩⟨0|^{⊗ (n-1)} ⊗ |+⟩⟨+|` are distinct
stabilizer states achieving `|⟨f_ρ, f_{ρ'}⟩_D| = 1 / 2^{n + 1}`. -/
theorem stabilizer_corr_tight {n : ℕ} (hn : 1 ≤ n) :
    (allZero n).projector ≠ (lastPlus n hn).projector ∧
    |pconceptInner (SignedPauli.uniformPMF n)
      (fun P => quantumPConcept (allZero n).projector P.toPOVM)
      (fun P => quantumPConcept (lastPlus n hn).projector P.toPOVM)| = 1 / (2 : ℝ) ^ (n + 1) := by
  classical
  let last : Fin n := ⟨n - 1, by omega⟩
  have hne : (allZero n).projector ≠ (lastPlus n hn).projector := by
    intro heq
    have hS : allZero n = lastPlus n hn := projector_injective heq
    have hmem : (⟨false, 0, fun i => decide (i = last)⟩ : SignedPauli n) ∈ (allZero n).elems :=
      Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    rw [hS] at hmem
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hmem
    have hz := congrFun (congrArg SignedPauli.z hb) last
    simp [last] at hz
  refine ⟨hne, ?_⟩
  rw [stabilizer_inner_eq]
  have hneg_empty :
      (allZero n).elems ∩ (lastPlus n hn).elems.image SignedPauli.neg = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro P hP
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hP).1
    obtain ⟨Q, hQ, hQP⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hP).2
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hQ
    have hs := congrArg SignedPauli.sign hQP
    simp [SignedPauli.neg] at hs
  have hinter_eq : (allZero n).elems ∩ (lastPlus n hn).elems =
      (Finset.univ.filter fun b : Fin n → Bool => b last = false).image
        (fun b => (⟨false, 0, b⟩ : SignedPauli n)) := by
    ext P
    simp only [Finset.mem_inter, allZero, lastPlus, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter]
    constructor
    · rintro ⟨⟨b, rfl⟩, ⟨c, hc⟩⟩
      have hclast : c last = false := by
        have hx := congrFun (congrArg SignedPauli.x hc) last
        simpa [last, bool_zero_eq_false] using hx
      have hcb : b = c := by
        funext i
        have hz := congrFun (congrArg SignedPauli.z hc) i
        by_cases hi : i = last
        · subst hi
          have hzb : b last = false := by
            have := hz.symm
            simpa [last] using this
          rw [hzb, hclast]
        · simpa [last, hi] using hz.symm
      exact ⟨b, hcb ▸ hclast, rfl⟩
    · rintro ⟨b, hblast, rfl⟩
      refine ⟨⟨b, rfl⟩, ⟨b, ?_⟩⟩
      ext i
      · rfl
      · by_cases hi : i = last
        · simp [last, hi, hblast, bool_zero_eq_false]
        · simp [last, hi, bool_zero_eq_false]
      · by_cases hi : i = last
        · simp [last, hi, hblast]
        · simp [last, hi]
  have hcard_inter : ((allZero n).elems ∩ (lastPlus n hn).elems).card = 2 ^ (n - 1) := by
    rw [hinter_eq, Finset.card_image_of_injective _ (fun _ _ h => congrArg SignedPauli.z h)]
    have heq : (Finset.univ.filter fun b : Fin n → Bool => b last = false).card * 2 =
        Fintype.card (Fin n → Bool) := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n → Bool))) (p := fun b => b last = false)
      have hbij : (Finset.univ.filter fun b : Fin n → Bool => ¬ b last = false).card =
          (Finset.univ.filter fun b : Fin n → Bool => b last = false).card := by
        refine Finset.card_bij (fun b _ => Function.update b last (!b last))
          (fun b hb => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            cases hbl : b last <;> simp_all)
          (fun b₁ _ b₂ _ h => by
            funext i
            by_cases hi : i = last
            · subst hi
              have := congrFun h last
              simpa using this
            · have := congrFun h i
              simpa [Function.update_of_ne hi] using this)
          (fun b hb => by
            refine ⟨Function.update b last (!b last), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              simp [hb]
            · funext i
              by_cases hi : i = last
              · subst hi; simp
              · simp [Function.update_of_ne hi])
      rw [hbij, Finset.card_univ] at hpart
      omega
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at heq
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    omega
  rw [hneg_empty, Finset.card_empty, hcard_inter, Nat.cast_zero, sub_zero,
    abs_of_nonneg (by positivity)]
  push_cast
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by rw [← mul_pow]; norm_num
  have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ, mul_comm]
  have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
  rw [h4, pow_succ, h2n]
  field_simp [h2ne]

/-! ### Proposition 4.8 (`prop:maximally_mixed_error`) -/

/-- **Proposition 4.8 (`prop:maximally_mixed_error`)**:
under the uniform distribution `D` over `n`-qubit Pauli measurements, for any `n`-qubit density
matrix `ρ`, `‖f_ρ‖_D^2 = ‖f_ρ - f_{I/2^n}‖_D^2 + 1 / 4^n`. -/
theorem maximally_mixed_error_eq {n : ℕ} (ρ : QuantumState n) :
    pconceptNormSq (SignedPauli.uniformPMF n) (fun P => quantumPConcept ρ.val P.toPOVM) =
      pconceptSqLoss (SignedPauli.uniformPMF n)
        (fun P => quantumPConcept ρ.val P.toPOVM)
        (fun P => quantumPConcept (maximallyMixedMatrix n) P.toPOVM) +
      1 / (4 : ℝ) ^ n := by
  have hmm (P : SignedPauli n) :
      quantumPConcept (maximallyMixedMatrix n) P.toPOVM =
        if P.x = 0 ∧ P.z = 0 then signVal P.sign else 0 := by
    rw [SignedPauli.quantumPConcept_toPOVM (isDensityMatrix_maximallyMixedMatrix n),
      maximallyMixedMatrix_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      SignedPauli.trace_toMatrix, smul_eq_mul]
    split_ifs with h
    · have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hmul : ((2 : ℂ) ^ n)⁻¹ * ((signVal P.sign : ℂ) * (2 : ℂ) ^ n) =
          (signVal P.sign : ℂ) := by
        rw [mul_left_comm, inv_mul_cancel₀ h2ne, mul_one]
      rw [hmul, Complex.ofReal_re]
    · simp
  have hrho_pm (P : SignedPauli n) (h0 : P.x = 0 ∧ P.z = 0) :
      quantumPConcept ρ.val P.toPOVM = signVal P.sign := by
    rw [SignedPauli.quantumPConcept_toPOVM ρ.prop]
    have hPmat : P.toMatrix =
        (signVal P.sign : ℂ) • (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
      simp [SignedPauli.toMatrix, h0.1, h0.2, SignedPauli.overlapCount, pauliString,
        pauliXPow_zero, pauliZPow_zero]
    rw [hPmat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, ρ.prop.trace_eq_one,
      smul_eq_mul, mul_one, Complex.ofReal_re]
  have hdiff : pconceptNormSq (SignedPauli.uniformPMF n)
        (fun P => quantumPConcept ρ.val P.toPOVM) -
      pconceptSqLoss (SignedPauli.uniformPMF n)
        (fun P => quantumPConcept ρ.val P.toPOVM)
        (fun P => quantumPConcept (maximallyMixedMatrix n) P.toPOVM) =
      1 / (4 : ℝ) ^ n := by
    rw [pconceptNormSq_eq_sum, pconceptSqLoss_eq_sum]
    simp_rw [SignedPauli.uniformPMF_apply]
    rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_sub, ← Finset.sum_sub_distrib]
    have hwt : ((((2 * 4 ^ n : ℕ) : ENNReal)⁻¹).toReal) = (2 * (4 : ℝ) ^ n)⁻¹ := by
      rw [ENNReal.toReal_inv, ENNReal.toReal_natCast]
      push_cast
      rfl
    rw [hwt]
    have hterm : ∀ P : SignedPauli n,
        quantumPConcept ρ.val P.toPOVM * quantumPConcept ρ.val P.toPOVM -
          (quantumPConcept ρ.val P.toPOVM - quantumPConcept (maximallyMixedMatrix n) P.toPOVM) *
          (quantumPConcept ρ.val P.toPOVM - quantumPConcept (maximallyMixedMatrix n) P.toPOVM) =
        if P = SignedPauli.one n ∨ P = SignedPauli.negOne n then (1 : ℝ) else 0 := by
      intro P
      rw [hmm P]
      by_cases h0 : P.x = 0 ∧ P.z = 0
      · have hor : P = SignedPauli.one n ∨ P = SignedPauli.negOne n := by
          cases hs : P.sign
          · exact Or.inl (SignedPauli.ext hs h0.1 h0.2)
          · exact Or.inr (SignedPauli.ext hs h0.1 h0.2)
        rw [ite_eq_left h0, ite_eq_left hor, hrho_pm P h0, sub_self, mul_zero, sub_zero,
          signVal_mul_self]
      · have hnor : ¬ (P = SignedPauli.one n ∨ P = SignedPauli.negOne n) := by
          rintro (rfl | rfl) <;> exact h0 ⟨rfl, rfl⟩
        rw [ite_eq_right h0, ite_eq_right hnor, sub_zero, sub_self]
    simp_rw [hterm]
    have hcard : (∑ P : SignedPauli n,
        if P = SignedPauli.one n ∨ P = SignedPauli.negOne n then (1 : ℝ) else 0) = 2 := by
      have hset : (Finset.univ.filter fun P : SignedPauli n =>
          P = SignedPauli.one n ∨ P = SignedPauli.negOne n) =
          {SignedPauli.one n, SignedPauli.negOne n} := by
        ext P; simp
      have hne1 : SignedPauli.one n ≠ SignedPauli.negOne n := by
        intro h
        have := congrArg SignedPauli.sign h
        simp [SignedPauli.one, SignedPauli.negOne] at this
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hset, Finset.sum_pair hne1]
      norm_num
    rw [hcard]
    have h4ne : (4 : ℝ) ^ n ≠ 0 := by positivity
    field_simp [h4ne]
  linarith

end StabilizerGroup

end Papers.arxiv_2102_05174
