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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Fejér–Riesz Polynomial Factorization and Quantum Signal Processing (QSP)

This module proves the algebraic core of Quantum Signal Processing (Gilyén–Su–Low–Wiebe 2019,
Theorems 3–4 and Corollary 10) unconditionally under standard Lean axioms:

1. **Real definite-parity Fejér–Riesz / Markov–Lukács factorization**: every real polynomial
   `P_re ∈ ℝ[X]` of degree `≤ d` and parity `d % 2` satisfying `|P_re(x)| ≤ 1` on `[-1, 1]` admits
   real parity-matched polynomials `A, B ∈ ℝ[X]` with `P_re^2 + A^2 + (1 - X^2) B^2 = 1`,
   `deg A ≤ d`, `deg B ≤ d - 1`, `HasParity d A`, and `HasParity (d - 1) B`.
2. **Reflection-convention QSP angle extraction**: every polynomial pair `(P, Q) ∈ ℂ[X]^2`
   satisfying the QSP normalization `P * P* + (1 - X^2) * Q * Q* = 1` with matching degree and
   parity bounds is realized by a finite phase vector `Φ : Fin (d + 1) → ℝ` via the `2 × 2`
   unitary product `qspEval Φ x = Z(Φ 0) R(x) Z(Φ 1) ⋯ R(x) Z(Φ d)`, where
   `R(x) = [[x, √(1 - x^2)], [√(1 - x^2), -x]]` and `Z(φ) = diag(e^{i φ}, e^{-i φ})`.

## Main definitions

* `Papers.«arxiv-2107.10764».HasParity`: definite-parity predicate on polynomials.
* `Papers.«arxiv-2107.10764».qspSignal`, `Papers.«arxiv-2107.10764».qspPhase`,
  `Papers.«arxiv-2107.10764».qspEval`: reflection-convention `2 × 2` QSP matrices.

## Main results

* `Papers.«arxiv-2107.10764».exists_qsp_phases_of_real_poly`: real definite-parity QSP existence
  theorem with explicit conjugate-phase real-part extraction
  `(qspEval Φ x 0 0 + qspEval (-Φ) x 0 0) / 2 = P_re(x)`.
-/

public section

namespace Papers.arxiv_2107_10764

open Polynomial Matrix

/-! ### Polynomial Parity and Conjugation -/

/-- A polynomial `P` has definite parity `d % 2` when all coefficients of opposite parity vanish. -/
def HasParity {R : Type*} [Semiring R] (d : ℕ) (P : R[X]) : Prop :=
  ∀ n : ℕ, n % 2 ≠ d % 2 → P.coeff n = 0

/-- Characterization of `HasParity`. -/
theorem hasParity_iff {R : Type*} [Semiring R] {d : ℕ} {P : R[X]} :
    HasParity d P ↔ ∀ n : ℕ, n % 2 ≠ d % 2 → P.coeff n = 0 := by
  unfold HasParity; rfl

/-- Coefficient-wise complex conjugation of a complex polynomial. -/
noncomputable def polyConj (P : ℂ[X]) : ℂ[X] :=
  P.map (starRingEnd ℂ)

/-- Real-to-complex embedding of a real polynomial. -/
noncomputable def polyOfReal (P : ℝ[X]) : ℂ[X] :=
  P.map (algebraMap ℝ ℂ)

theorem hasParity_zero {R : Type*} [Semiring R] (d : ℕ) : HasParity d (0 : R[X]) := by
  intro n _; simp

theorem hasParity_C {R : Type*} [Semiring R] (c : R) : HasParity 0 (C c) := by
  intro n hn
  cases n with
  | zero => exact absurd rfl hn
  | succ k => simp

theorem hasParity_X {R : Type*} [Semiring R] : HasParity 1 (X : R[X]) := by
  intro n hn
  rcases n with _ | _ | k
  · simp
  · exact absurd rfl hn
  · simp [coeff_X]

theorem hasParity_of_mod_eq {R : Type*} [Semiring R] {d₁ d₂ : ℕ} {P : R[X]}
    (hmod : d₁ % 2 = d₂ % 2) (hP : HasParity d₁ P) : HasParity d₂ P :=
  fun n hn ↦ hP n (by omega)

theorem hasParity_add {R : Type*} [Semiring R] {d : ℕ} {P Q : R[X]}
    (hP : HasParity d P) (hQ : HasParity d Q) : HasParity d (P + Q) := by
  intro n hn
  rw [coeff_add, hP n hn, hQ n hn, add_zero]

theorem hasParity_sub {R : Type*} [Ring R] {d : ℕ} {P Q : R[X]}
    (hP : HasParity d P) (hQ : HasParity d Q) : HasParity d (P - Q) := by
  intro n hn
  rw [coeff_sub, hP n hn, hQ n hn, sub_zero]

theorem hasParity_neg {R : Type*} [Ring R] {d : ℕ} {P : R[X]}
    (hP : HasParity d P) : HasParity d (-P) := by
  intro n hn
  rw [coeff_neg, hP n hn, neg_zero]

theorem hasParity_C_mul {R : Type*} [Semiring R] {d : ℕ} (c : R) {P : R[X]}
    (hP : HasParity d P) : HasParity d (C c * P) := by
  intro n hn
  rw [coeff_C_mul, hP n hn, mul_zero]

theorem hasParity_mul {R : Type*} [Semiring R] {d₁ d₂ : ℕ} {P Q : R[X]}
    (hP : HasParity d₁ P) (hQ : HasParity d₂ Q) : HasParity (d₁ + d₂) (P * Q) := by
  intro n hn
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  by_cases h1 : p.1 % 2 = d₁ % 2
  · have h2 : p.2 % 2 ≠ d₂ % 2 := by omega
    rw [hQ p.2 h2, mul_zero]
  · rw [hP p.1 h1, zero_mul]

theorem hasParity_X_sq {R : Type*} [Semiring R] : HasParity 0 (X ^ 2 : R[X]) :=
  hasParity_of_mod_eq (d₁ := 1 + 1) (by decide)
    (by simpa [sq] using hasParity_mul (hasParity_X (R := R)) (hasParity_X (R := R)))

theorem hasParity_map {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) {d : ℕ} {P : R[X]}
    (hP : HasParity d P) : HasParity d (P.map f) := by
  intro n hn
  rw [coeff_map, hP n hn, map_zero]

theorem eval_neg_of_hasParity {R : Type*} [CommRing R] {d : ℕ} {P : R[X]}
    (hP : HasParity d P) (x : R) : P.eval (-x) = (-1 : R) ^ d * P.eval x := by
  rw [eval_eq_sum_range, eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hmod : n % 2 = d % 2
  · rw [neg_eq_neg_one_mul, mul_pow]
    have hpow : (-1 : R) ^ n = (-1 : R) ^ d := by
      have hdiv_n : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
      have hdiv_d : d = 2 * (d / 2) + d % 2 := (Nat.div_add_mod d 2).symm
      rw [hdiv_n, hdiv_d, pow_add, pow_add, pow_mul, pow_mul, hmod]
      norm_num
    rw [hpow]
    ring
  · rw [hP n hmod]; ring

theorem hasParity_even_of_eval_neg {R : Type*} [Field R] [CharZero R] {P : R[X]}
    (h : ∀ x : R, P.eval (-x) = P.eval x) : HasParity 0 P := by
  have hcomp : P.comp (-X) = P := by
    apply Polynomial.funext
    intro x
    simp [eval_comp, h x]
  intro n hn
  have hcoeff := congrArg (fun q : R[X] ↦ q.coeff n) hcomp
  have hneg : (P.comp (-X)).coeff n = (-1 : R) ^ n * P.coeff n := by
    rw [show (-X : R[X]) = C (-1 : R) * X by simp, comp_C_mul_X_coeff]
    ring
  rw [hneg] at hcoeff
  have hodd : n % 2 = 1 := by omega
  have hpow : (-1 : R) ^ n = -1 := by
    have hdiv : n = 2 * (n / 2) + 1 := by omega
    rw [hdiv, pow_add, pow_mul]
    norm_num
  rw [hpow] at hcoeff
  have h2 : (2 : R) * P.coeff n = 0 := by
    have : -P.coeff n = P.coeff n := by simpa using hcoeff
    linear_combination -this
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

theorem hasParity_even_of_mul_left {P Q : ℝ[X]} (hP : HasParity 0 P) (hP0 : P ≠ 0)
    (hPQ : HasParity 0 (P * Q)) : HasParity 0 Q := by
  apply hasParity_even_of_eval_neg
  intro x
  have hsub : (Q.comp (-X) - Q) = 0 := by
    have hmul : P * (Q.comp (-X) - Q) = 0 := by
      apply Polynomial.funext
      intro y
      simp only [eval_mul, eval_sub, eval_comp, eval_neg, eval_X, eval_zero]
      have h1 := eval_neg_of_hasParity hPQ y
      have h2 := eval_neg_of_hasParity hP y
      simp only [pow_zero, one_mul, eval_mul] at h1 h2
      rw [h2] at h1
      linear_combination h1
    exact (mul_eq_zero.mp hmul).resolve_left hP0
  have := congrArg (fun f : ℝ[X] ↦ f.eval x) hsub
  simp only [eval_sub, eval_comp, eval_neg, eval_X, eval_zero, sub_eq_zero] at this
  exact this

@[simp] theorem polyConj_eval_ofReal (P : ℂ[X]) (x : ℝ) :
    (polyConj P).eval (x : ℂ) = star (P.eval (x : ℂ)) := by
  have hx : (x : ℂ) = starRingEnd ℂ (x : ℂ) := (Complex.conj_ofReal x).symm
  rw [polyConj, hx, Polynomial.eval_map_apply, ← hx]
  rfl

@[simp] theorem polyOfReal_eval (P : ℝ[X]) (x : ℝ) :
    (polyOfReal P).eval (x : ℂ) = Complex.ofReal (P.eval x) :=
  Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) x

@[simp] theorem polyOfReal_coeff (P : ℝ[X]) (k : ℕ) :
    (polyOfReal P).coeff k = Complex.ofReal (P.coeff k) := by
  rw [polyOfReal, Polynomial.coeff_map]
  rfl

@[simp] theorem polyOfReal_add (P Q : ℝ[X]) :
    polyOfReal (P + Q) = polyOfReal P + polyOfReal Q :=
  Polynomial.map_add _

@[simp] theorem polyOfReal_mul (P Q : ℝ[X]) :
    polyOfReal (P * Q) = polyOfReal P * polyOfReal Q :=
  Polynomial.map_mul _

@[simp] theorem polyOfReal_C (c : ℝ) :
    polyOfReal (C c) = C (Complex.ofReal c) := by
  rw [polyOfReal, Polynomial.map_C]
  rfl

@[simp] theorem polyConj_polyOfReal (P : ℝ[X]) : polyConj (polyOfReal P) = polyOfReal P := by
  ext n
  simp [polyConj, polyOfReal, Complex.conj_ofReal]

@[simp] theorem polyConj_add (P Q : ℂ[X]) : polyConj (P + Q) = polyConj P + polyConj Q :=
  Polynomial.map_add _

@[simp] theorem polyConj_sub (P Q : ℂ[X]) : polyConj (P - Q) = polyConj P - polyConj Q :=
  Polynomial.map_sub _

@[simp] theorem polyConj_mul (P Q : ℂ[X]) : polyConj (P * Q) = polyConj P * polyConj Q :=
  Polynomial.map_mul _

@[simp] theorem polyConj_pow (P : ℂ[X]) (n : ℕ) : polyConj (P ^ n) = polyConj P ^ n :=
  Polynomial.map_pow _ _

@[simp] theorem polyConj_C (c : ℂ) : polyConj (C c) = C (star c) :=
  Polynomial.map_C _

@[simp] theorem polyConj_X : polyConj (X : ℂ[X]) = X :=
  Polynomial.map_X _

@[simp] theorem polyConj_one : polyConj (1 : ℂ[X]) = 1 :=
  Polynomial.map_one _

@[simp] theorem polyConj_zero : polyConj (0 : ℂ[X]) = 0 :=
  Polynomial.map_zero _

theorem polyConj_natDegree (P : ℂ[X]) : (polyConj P).natDegree = P.natDegree := by
  refine natDegree_map_eq_of_injective (RingHom.injective (starRingEnd ℂ)) P

/-! ### Part 1: Real Definite-Parity Fejér–Riesz / Markov–Lukács Factorization -/

/-- A parity-matched pair `(A, B)` of parity-degree `k` satisfies `deg A ≤ k`, `deg B ≤ k - 1`
(with `B = 0` when `k = 0`), `HasParity k A`, and `HasParity (k - 1) B` (when `k ≥ 1`). -/
private def IsParityPair (k : ℕ) (A B : ℝ[X]) : Prop :=
  A.natDegree ≤ k ∧ HasParity k A ∧
    (if k = 0 then B = 0 else B.natDegree ≤ k - 1 ∧ HasParity (k - 1) B)

/-- Product of two parity-matched pairs via the Brahmagupta–Fibonacci identity in
`ℝ[X][√(-(1 - X^2))]`. -/
private theorem isParityPair_mul {k₁ k₂ : ℕ} {A₁ B₁ A₂ B₂ : ℝ[X]}
    (h₁ : IsParityPair k₁ A₁ B₁) (h₂ : IsParityPair k₂ A₂ B₂) :
    IsParityPair (k₁ + k₂) (A₁ * A₂ - (1 - X ^ 2) * (B₁ * B₂)) (A₁ * B₂ + A₂ * B₁) ∧
      (A₁ * A₂ - (1 - X ^ 2) * (B₁ * B₂)) ^ 2 + (1 - X ^ 2) * (A₁ * B₂ + A₂ * B₁) ^ 2 =
        (A₁ ^ 2 + (1 - X ^ 2) * B₁ ^ 2) * (A₂ ^ 2 + (1 - X ^ 2) * B₂ ^ 2) := by
  refine ⟨?_, by ring⟩
  rcases h₁ with ⟨hdA₁, hpA₁, hB₁⟩
  rcases h₂ with ⟨hdA₂, hpA₂, hB₂⟩
  have h1X2_deg : ((1 : ℝ[X]) - X ^ 2).natDegree ≤ 2 := by
    calc ((1 : ℝ[X]) - X ^ 2).natDegree
        ≤ max (1 : ℝ[X]).natDegree (X ^ 2 : ℝ[X]).natDegree := natDegree_sub_le _ _
      _ ≤ 2 := by simp
  have h1X2_par : HasParity 0 ((1 : ℝ[X]) - X ^ 2) :=
    hasParity_sub (by simpa using hasParity_C (1 : ℝ)) hasParity_X_sq
  refine ⟨?_, ?_, ?_⟩
  · refine le_trans (natDegree_sub_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_mul_le (p := A₁) (q := A₂)) (by omega)
    · by_cases hk1 : k₁ = 0
      · simp only [hk1, ↓reduceIte] at hB₁; simp [hB₁]
      · by_cases hk2 : k₂ = 0
        · simp only [hk2, ↓reduceIte] at hB₂; simp [hB₂]
        · simp only [hk1, hk2, ↓reduceIte] at hB₁ hB₂
          calc (((1 : ℝ[X]) - X ^ 2) * (B₁ * B₂)).natDegree
              ≤ ((1 : ℝ[X]) - X ^ 2).natDegree + (B₁ * B₂).natDegree := natDegree_mul_le
            _ ≤ 2 + (B₁.natDegree + B₂.natDegree) := by
                have := natDegree_mul_le (p := B₁) (q := B₂); omega
            _ ≤ k₁ + k₂ := by omega
  · refine hasParity_sub (hasParity_mul hpA₁ hpA₂) ?_
    by_cases hk1 : k₁ = 0
    · simp only [hk1, ↓reduceIte] at hB₁; simp [hB₁, hasParity_zero]
    · by_cases hk2 : k₂ = 0
      · simp only [hk2, ↓reduceIte] at hB₂; simp [hB₂, hasParity_zero]
      · simp only [hk1, hk2, ↓reduceIte] at hB₁ hB₂
        have hmul := hasParity_mul h1X2_par (hasParity_mul hB₁.2 hB₂.2)
        exact hasParity_of_mod_eq (by omega) hmul
  · split_ifs with hk
    · have hk1 : k₁ = 0 := by omega
      have hk2 : k₂ = 0 := by omega
      simp only [hk1, ↓reduceIte] at hB₁
      simp only [hk2, ↓reduceIte] at hB₂
      simp [hB₁, hB₂]
    · constructor
      · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
        · by_cases hk2 : k₂ = 0
          · simp only [hk2, ↓reduceIte] at hB₂; simp [hB₂]
          · simp only [hk2, ↓reduceIte] at hB₂
            exact le_trans (natDegree_mul_le (p := A₁) (q := B₂)) (by omega)
        · by_cases hk1 : k₁ = 0
          · simp only [hk1, ↓reduceIte] at hB₁; simp [hB₁]
          · simp only [hk1, ↓reduceIte] at hB₁
            exact le_trans (natDegree_mul_le (p := A₂) (q := B₁)) (by omega)
      · refine hasParity_add ?_ ?_
        · by_cases hk2 : k₂ = 0
          · simp only [hk2, ↓reduceIte] at hB₂; simp [hB₂, hasParity_zero]
          · simp only [hk2, ↓reduceIte] at hB₂
            exact hasParity_of_mod_eq (by omega) (hasParity_mul hpA₁ hB₂.2)
        · by_cases hk1 : k₁ = 0
          · simp only [hk1, ↓reduceIte] at hB₁; simp [hB₁, hasParity_zero]
          · simp only [hk1, ↓reduceIte] at hB₁
            exact hasParity_of_mod_eq (by omega) (hasParity_mul hpA₂ hB₁.2)

/-- Lifting a parity-matched pair from parity-degree `k` to `k + m` by multiplying by the norm-`1`
unit `(X, 1)` `m` times. -/
private theorem isParityPair_bump {k : ℕ} (m : ℕ) {A B : ℝ[X]} (h : IsParityPair k A B) :
    ∃ A' B' : ℝ[X], IsParityPair (k + m) A' B' ∧
      A' ^ 2 + (1 - X ^ 2) * B' ^ 2 = A ^ 2 + (1 - X ^ 2) * B ^ 2 := by
  induction m with
  | zero => exact ⟨A, B, h, rfl⟩
  | succ m ih =>
    obtain ⟨A', B', h', heq'⟩ := ih
    have hunit : IsParityPair 1 X 1 := by
      refine ⟨by simp, hasParity_X, ?_⟩
      simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, natDegree_one, le_refl, true_and]
      simpa using hasParity_C (1 : ℝ)
    obtain ⟨hpair, hnorm⟩ := isParityPair_mul h' hunit
    refine ⟨A' * X - (1 - X ^ 2) * (B' * 1), A' * 1 + X * B',
      by simpa [Nat.add_assoc] using hpair, ?_⟩
    rw [hnorm, heq']
    ring

/-- Monic quadratic factor `(X - a)^2 + b^2` divides `R : ℝ[X]` whenever `a + b * I` (`b ≠ 0`) is
a root of `polyOfReal R`. -/
private theorem real_quadratic_dvd_of_root {R : ℝ[X]} {a b : ℝ} (hb : b ≠ 0)
    (hroot : (polyOfReal R).eval (⟨a, b⟩ : ℂ) = 0) :
    ((X - C a) ^ 2 + C (b ^ 2)) ∣ R := by
  set q : ℝ[X] := (X - C a) ^ 2 + C (b ^ 2)
  have hq_eq : q = X ^ 2 + (C (-2 * a) * X + C (a ^ 2 + b ^ 2)) := by
    simp only [q, map_add, map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hlin_deg : (C (-2 * a) * X + C (a ^ 2 + b ^ 2) : ℝ[X]).degree < (2 : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_mul_le (C (-2 * a)) X) ?_
      calc (C (-2 * a) : ℝ[X]).degree + (X : ℝ[X]).degree
          ≤ 0 + 1 := add_le_add degree_C_le (by simp)
        _ < 2 := by norm_num
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hq_deg : q.degree = 2 := by
    rw [hq_eq, degree_add_eq_left_of_degree_lt (by simpa using hlin_deg)]
    simp
  have hq_natDeg : q.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hq_deg
  have hq_monic : q.Monic := by
    rw [Monic, leadingCoeff, hq_natDeg, hq_eq]
    have hcoeff_lin : (C (-2 * a) * X + C (a ^ 2 + b ^ 2) : ℝ[X]).coeff 2 = 0 :=
      coeff_eq_zero_of_degree_lt hlin_deg
    simp only [coeff_add, coeff_X_pow, ↓reduceIte, hcoeff_lin, add_zero]
  set rem := R %ₘ q
  have hdiv : rem + q * (R /ₘ q) = R := Polynomial.modByMonic_add_div R q
  have hrem_deg : rem.degree < 2 := hq_deg ▸ Polynomial.degree_modByMonic_lt R hq_monic
  have hrem_form : rem = C (rem.coeff 0) + C (rem.coeff 1) * X := by
    ext n
    rcases n with _ | _ | k
    · simp
    · simp
    · simp only [coeff_add, coeff_C, coeff_C_mul_X, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, zero_add]
      have hgt : rem.degree < (k + 2 : ℕ) :=
        lt_of_lt_of_le hrem_deg (by exact_mod_cast (by omega : 2 ≤ k + 2))
      exact coeff_eq_zero_of_degree_lt hgt
  have hqz : (polyOfReal q).eval (⟨a, b⟩ : ℂ) = 0 := by
    simp only [polyOfReal, q, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, eval_add, eval_pow, eval_sub, eval_X, eval_C]
    apply Complex.ext <;> simp [sq]
  have hremz : (polyOfReal rem).eval (⟨a, b⟩ : ℂ) = 0 := by
    have hmap := congrArg (fun f : ℝ[X] ↦ (polyOfReal f).eval (⟨a, b⟩ : ℂ)) hdiv
    simp only [polyOfReal, Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul] at hmap
    change (polyOfReal rem).eval ⟨a, b⟩ +
      (polyOfReal q).eval ⟨a, b⟩ * (polyOfReal (R /ₘ q)).eval ⟨a, b⟩ =
      (polyOfReal R).eval ⟨a, b⟩ at hmap
    rw [hqz, zero_mul, add_zero, hroot] at hmap
    exact hmap
  rw [hrem_form] at hremz
  simp only [polyOfReal, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
    Polynomial.map_X, eval_add, eval_mul, eval_C, eval_X] at hremz
  have him : rem.coeff 1 * b = 0 := by
    have := congrArg Complex.im hremz
    simpa using this
  have hc1 : rem.coeff 1 = 0 := (mul_eq_zero.mp him).resolve_right hb
  have hre : rem.coeff 0 + rem.coeff 1 * a = 0 := by
    have := congrArg Complex.re hremz
    simpa using this
  have hc0 : rem.coeff 0 = 0 := by rw [hc1] at hre; linarith
  have hrem0 : rem = 0 := by rw [hrem_form, hc0, hc1]; simp
  rw [hrem0, zero_add] at hdiv
  exact ⟨R /ₘ q, hdiv.symm⟩

/-- Continuity helper: if `S : ℝ[X]` is nonnegative on `(-1, 1) \ {r, -r}` then `S` is nonnegative
on all of `[-1, 1]`. -/
private theorem poly_nonneg_on_Icc_of_punctured {S : ℝ[X]} (r : ℝ)
    (hS : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, x ≠ r → x ≠ -r → 0 ≤ S.eval x) :
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ S.eval x := by
  intro x hx
  by_contra hlt
  push Not at hlt
  have hcont : ContinuousAt (fun y : ℝ ↦ S.eval y) x := S.continuous.continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont (-S.eval x) (by linarith)
  have hex : ∃ y ∈ Set.Ioo (-1 : ℝ) 1, y ≠ r ∧ y ≠ -r ∧ |y - x| < δ := by
    set L : ℝ := max (-1 : ℝ) (x - δ)
    set U : ℝ := min (1 : ℝ) (x + δ)
    have hLU : L < U := by
      simp only [L, U, max_lt_iff, lt_min_iff]
      exact ⟨⟨by norm_num, by linarith [hx.2, hδpos]⟩,
        ⟨by linarith [hx.1, hδpos], by linarith [hδpos]⟩⟩
    set y₁ := (3 * L + U) / 4
    set y₂ := (L + U) / 2
    set y₃ := (L + 3 * U) / 4
    have hin : ∀ y, L < y → y < U → y ∈ Set.Ioo (-1 : ℝ) 1 ∧ |y - x| < δ := by
      intro y hyL hyU
      have hL1 : -1 ≤ L := le_max_left _ _
      have hL2 : x - δ ≤ L := le_max_right _ _
      have hU1 : U ≤ 1 := min_le_left _ _
      have hU2 : U ≤ x + δ := min_le_right _ _
      exact ⟨⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
    have hy1 := hin y₁ (by dsimp [y₁]; linarith) (by dsimp [y₁]; linarith)
    have hy2 := hin y₂ (by dsimp [y₂]; linarith) (by dsimp [y₂]; linarith)
    have hy3 := hin y₃ (by dsimp [y₃]; linarith) (by dsimp [y₃]; linarith)
    have h12 : y₁ ≠ y₂ := by intro h; dsimp [y₁, y₂] at h; linarith
    have h13 : y₁ ≠ y₃ := by intro h; dsimp [y₁, y₃] at h; linarith
    have h23 : y₂ ≠ y₃ := by intro h; dsimp [y₂, y₃] at h; linarith
    by_cases h1 : y₁ ≠ r ∧ y₁ ≠ -r
    · exact ⟨y₁, hy1.1, h1.1, h1.2, hy1.2⟩
    · by_cases h2 : y₂ ≠ r ∧ y₂ ≠ -r
      · exact ⟨y₂, hy2.1, h2.1, h2.2, hy2.2⟩
      · refine ⟨y₃, hy3.1, ?_, ?_, hy3.2⟩
        · intro heq; push Not at h1 h2
          rcases eq_or_ne y₁ r with h1r | h1nr
          · exact h13 (h1r.trans heq.symm)
          · have h1m := h1 h1nr
            rcases eq_or_ne y₂ r with h2r | h2nr
            · exact h23 (h2r.trans heq.symm)
            · exact h12 (h1m.trans (h2 h2nr).symm)
        · intro heq; push Not at h1 h2
          rcases eq_or_ne y₁ r with h1r | h1nr
          · rcases eq_or_ne y₂ r with h2r | h2nr
            · exact h12 (h1r.trans h2r.symm)
            · exact h23 ((h2 h2nr).trans heq.symm)
          · exact h13 ((h1 h1nr).trans heq.symm)
  obtain ⟨y, hy_mem, hyr, hymr, hydist⟩ := hex
  have hclose : |S.eval y - S.eval x| < -S.eval x := by
    simpa [Real.dist_eq] using hδ (by simpa [Real.dist_eq] using hydist)
  have hneg : S.eval y < 0 := by linarith [(abs_lt.mp hclose).2]
  linarith [hS y hy_mem hyr hymr]

/-- A root `r ∈ (-1, 1)` of a polynomial `R : ℝ[X]` nonnegative on `[-1, 1]` must be a root of
multiplicity at least `2`, i.e., `(X - C r) ^ 2 ∣ R`. -/
private theorem sq_linear_dvd_of_nonneg {R : ℝ[X]} {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hnonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R.eval x) (hroot : R.eval r = 0) :
    (X - C r) ^ 2 ∣ R := by
  obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  suffices hSr : S.eval r = 0 by
    obtain ⟨T, hST⟩ := Polynomial.dvd_iff_isRoot.mpr hSr
    exact ⟨T, by rw [hRS, hST]; ring⟩
  by_contra hne
  have hcont : ContinuousAt (fun y : ℝ ↦ S.eval y) r := S.continuous.continuousAt
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcont |S.eval r| (abs_pos.mpr hne)
  set ε : ℝ := min (δ / 2) (min ((1 - r) / 2) ((r + 1) / 2))
  have hεpos : 0 < ε := by
    simp only [ε, lt_min_iff]
    exact ⟨by linarith, by linarith [hr.2], by linarith [hr.1]⟩
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hplus_in : r + ε ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : ε ≤ (1 - r) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε ≤ (r + 1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hminus_in : r - ε ∈ Set.Icc (-1 : ℝ) 1 := by
    have h1 : ε ≤ (1 - r) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have h2 : ε ≤ (r + 1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hplus_close : |S.eval (r + ε) - S.eval r| < |S.eval r| := by
    have hd : dist (r + ε) r < δ := by
      rw [Real.dist_eq, show r + ε - r = ε by ring, abs_of_pos hεpos]
      exact hε_lt_δ
    simpa [Real.dist_eq] using hδ hd
  have hminus_close : |S.eval (r - ε) - S.eval r| < |S.eval r| := by
    have hd : dist (r - ε) r < δ := by
      rw [Real.dist_eq, show r - ε - r = -ε by ring, abs_neg, abs_of_pos hεpos]
      exact hε_lt_δ
    simpa [Real.dist_eq] using hδ hd
  have hRplus : 0 ≤ ε * S.eval (r + ε) := by
    have := hnonneg (r + ε) hplus_in
    rw [hRS] at this
    simpa using this
  have hRminus : 0 ≤ (-ε) * S.eval (r - ε) := by
    have := hnonneg (r - ε) hminus_in
    rw [hRS] at this
    simpa using this
  rcases lt_or_gt_of_ne hne with hSneg | hSpos
  · rw [abs_of_neg hSneg] at hplus_close
    have hSp : S.eval (r + ε) < 0 := by linarith [(abs_lt.mp hplus_close).2]
    nlinarith
  · rw [abs_of_pos hSpos] at hminus_close
    have hSm : 0 < S.eval (r - ε) := by linarith [(abs_lt.mp hminus_close).1]
    nlinarith

/-- Degree of a shifted real quadratic `(X - C a)^2 + C (b^2)` is `2`. -/
private theorem natDegree_shift_sq_add (a b : ℝ) :
    ((X - C a) ^ 2 + C (b ^ 2) : ℝ[X]).natDegree = 2 := by
  have hq_eq : (X - C a) ^ 2 + C (b ^ 2) = X ^ 2 + (C (-2 * a) * X + C (a ^ 2 + b ^ 2)) := by
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]; ring
  have hlin_deg : (C (-2 * a) * X + C (a ^ 2 + b ^ 2) : ℝ[X]).degree < (2 : WithBot ℕ) := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (degree_mul_le (C (-2 * a)) X) ?_
      calc (C (-2 * a) : ℝ[X]).degree + (X : ℝ[X]).degree
          ≤ 0 + 1 := add_le_add degree_C_le (by simp)
        _ < 2 := by norm_num
    · exact lt_of_le_of_lt degree_C_le (by norm_num)
  have hdeg : ((X - C a) ^ 2 + C (b ^ 2) : ℝ[X]).degree = 2 := by
    rw [hq_eq, degree_add_eq_left_of_degree_lt (by simpa using hlin_deg)]; simp
  exact Polynomial.natDegree_eq_of_degree_eq_some hdeg

/-- Parity-degree-2 representation of the non-real quartet `((X - a)^2 + b^2)((X + a)^2 + b^2)`
for `b ≠ 0`. -/
private theorem quartet_parityPair (a b : ℝ) (hb : b ≠ 0) :
    ∃ A B : ℝ[X], IsParityPair 2 A B ∧
      A ^ 2 + (1 - X ^ 2) * B ^ 2 = ((X - C a) ^ 2 + C (b ^ 2)) * ((X + C a) ^ 2 + C (b ^ 2)) := by
  set D : ℝ := (1 + a ^ 2 + b ^ 2) ^ 2 - 4 * a ^ 2
  have hD_nonneg : 0 ≤ D := by
    have : D = (1 - a ^ 2 + b ^ 2) ^ 2 + 4 * a ^ 2 * b ^ 2 := by simp only [D]; ring
    rw [this]; positivity
  set t : ℝ := ((1 + a ^ 2 + b ^ 2) + Real.sqrt D) / 2
  have ht_gt_one : 1 < t := by
    have hD_gt : (1 - a ^ 2 - b ^ 2) ^ 2 < D := by
      have : D - (1 - a ^ 2 - b ^ 2) ^ 2 = 4 * b ^ 2 := by simp only [D]; ring
      have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
      linarith
    have hsqrt_gt : |1 - a ^ 2 - b ^ 2| < Real.sqrt D := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hD_gt
    have h1 : 1 - a ^ 2 - b ^ 2 < Real.sqrt D := lt_of_le_of_lt (le_abs_self _) hsqrt_gt
    have h2 : -(1 - a ^ 2 - b ^ 2) < Real.sqrt D := lt_of_le_of_lt (neg_le_abs _) hsqrt_gt
    simp only [t]
    linarith
  have ht_pos : 0 < t := by linarith
  have ht_eq : t ^ 2 - (1 + a ^ 2 + b ^ 2) * t + a ^ 2 = 0 := by
    have hsq : (Real.sqrt D) ^ 2 = D := Real.sq_sqrt hD_nonneg
    simp only [t]
    linear_combination hsq / 4
  set c : ℝ := Real.sqrt t
  set f : ℝ := Real.sqrt (t - 1)
  set e : ℝ := -a / c
  have hc_sq : c ^ 2 = t := Real.sq_sqrt ht_pos.le
  have hf_sq : f ^ 2 = t - 1 := Real.sq_sqrt (by linarith)
  have hc_ne : c ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
  have hcf : c ^ 2 - f ^ 2 = 1 := by linarith
  have hce : c * e = -a := by simp only [e]; field_simp [hc_ne]
  have hef : e ^ 2 + f ^ 2 = a ^ 2 + b ^ 2 := by
    have he_sq : e ^ 2 = a ^ 2 / t := by
      simp only [e]; rw [div_pow, neg_sq, hc_sq]
    rw [he_sq, hf_sq]
    have ht_ne : t ≠ 0 := ht_pos.ne'
    field_simp [ht_ne]
    linear_combination ht_eq
  set A : ℝ[X] := C (c ^ 2 + f ^ 2) * X ^ 2 - C (e ^ 2 + f ^ 2)
  set B : ℝ[X] := C (2 * c * f) * X
  refine ⟨A, B, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · refine le_trans (natDegree_sub_le _ _) (max_le ?_ (by rw [natDegree_C]; exact Nat.zero_le _))
      refine le_trans (natDegree_mul_le (p := C (c ^ 2 + f ^ 2)) (q := X ^ 2)) ?_
      rw [natDegree_C, natDegree_X_pow]
    · exact hasParity_of_mod_eq (d₁ := 0) (by decide)
        (hasParity_sub (hasParity_C_mul _ hasParity_X_sq) (hasParity_C _))
    · simp only [OfNat.ofNat_ne_zero, ↓reduceIte]
      refine ⟨le_trans (natDegree_mul_le (p := C (2 * c * f)) (q := X))
        (by rw [natDegree_C, natDegree_X]), hasParity_C_mul _ hasParity_X⟩
  · have hplus : (C c * X + C e) ^ 2 + (1 - X ^ 2) * (C f) ^ 2 = (X - C a) ^ 2 + C (b ^ 2) := by
      have h1 : (C (c ^ 2 - f ^ 2) : ℝ[X]) = 1 := by rw [hcf, map_one]
      have h2 : (C (c * e) : ℝ[X]) = C (-a) := by rw [hce]
      have h3 : (C (e ^ 2 + f ^ 2) : ℝ[X]) = C (a ^ 2 + b ^ 2) := by rw [hef]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg] at h1 h2 h3 ⊢
      linear_combination X ^ 2 * h1 + 2 * X * h2 + h3
    have hminus : (C c * X - C e) ^ 2 + (1 - X ^ 2) * (C f) ^ 2 = (X + C a) ^ 2 + C (b ^ 2) := by
      have h1 : (C (c ^ 2 - f ^ 2) : ℝ[X]) = 1 := by rw [hcf, map_one]
      have h2 : (C (c * e) : ℝ[X]) = C (-a) := by rw [hce]
      have h3 : (C (e ^ 2 + f ^ 2) : ℝ[X]) = C (a ^ 2 + b ^ 2) := by rw [hef]
      simp only [map_sub, map_add, map_mul, map_pow, map_neg] at h1 h2 h3 ⊢
      linear_combination X ^ 2 * h1 - 2 * X * h2 + h3
    rw [← hplus, ← hminus]
    simp only [A, B, map_add, map_mul, map_pow, map_ofNat]
    ring

/-- Core Markov–Lukács / Fejér–Riesz factorization: every nonzero even real polynomial `R : ℝ[X]`
that is nonnegative on `[-1, 1]` admits a parity-matched pair `(A, B)` of parity-degree
`R.natDegree / 2` with `A ^ 2 + (1 - X ^ 2) * B ^ 2 = R`. -/
private theorem even_nonneg_poly_factorization :
    ∀ n : ℕ, ∀ R : ℝ[X], R.natDegree ≤ n → R ≠ 0 → HasParity 0 R →
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R.eval x) →
      ∃ A B : ℝ[X], IsParityPair (R.natDegree / 2) A B ∧
        A ^ 2 + (1 - X ^ 2) * B ^ 2 = R := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro R hdeg hR0 hReven hRnn
    by_cases hdeg0 : R.natDegree = 0
    · have hRC : R = C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hdeg0
      have hc_nn : 0 ≤ R.coeff 0 := by
        have := hRnn 0 (by constructor <;> norm_num)
        rw [hRC, eval_C] at this
        exact this
      refine ⟨C (Real.sqrt (R.coeff 0)), 0, ?_, ?_⟩
      · rw [hdeg0]
        refine ⟨by simp, hasParity_C _, by simp⟩
      · rw [zero_pow two_ne_zero, mul_zero, add_zero, ← map_pow, Real.sq_sqrt hc_nn, ← hRC]
    · -- `R` is nonconstant; pick a complex root `z` of `polyOfReal R`
      have hmap_deg : 0 < (polyOfReal R).degree := by
        rw [polyOfReal, degree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
        rw [degree_eq_natDegree hR0]
        exact_mod_cast Nat.pos_of_ne_zero hdeg0
      obtain ⟨z, hz⟩ := Complex.exists_root hmap_deg
      rw [IsRoot] at hz
      by_cases hzim : z.im = 0
      · -- Real root `r = z.re`
        set r : ℝ := z.re
        have hz_eq : z = (r : ℂ) := Complex.ext rfl hzim
        have hRr : R.eval r = 0 := by
          rw [hz_eq, polyOfReal_eval] at hz
          exact_mod_cast hz
        have hRmr : R.eval (-r) = 0 := by
          have := eval_neg_of_hasParity hReven r
          simpa [hRr] using this
        by_cases hr0 : r = 0
        · -- Subcase 2a: `r = 0`, so `X ^ 2 ∣ R`
          have hc0 : R.coeff 0 = 0 := by
            rw [Polynomial.coeff_zero_eq_eval_zero]
            rw [hr0] at hRr
            exact hRr
          have hc1 : R.coeff 1 = 0 := hReven 1 (by decide)
          have hX2_dvd : (X ^ 2 : ℝ[X]) ∣ R := by
            rw [X_pow_dvd_iff]
            intro k hk
            interval_cases k
            · exact hc0
            · exact hc1
          obtain ⟨R₁, hR₁⟩ := hX2_dvd
          have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hR₁, h, mul_zero])
          have hR₁_even : HasParity 0 R₁ :=
            hasParity_even_of_mul_left hasParity_X_sq (pow_ne_zero 2 X_ne_zero) (hR₁ ▸ hReven)
          have hR₁_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R₁.eval x := by
            refine poly_nonneg_on_Icc_of_punctured 0 fun x hx hx0 _ ↦ ?_
            have hge := hRnn x ⟨hx.1.le, hx.2.le⟩
            rw [hR₁, eval_mul, eval_pow, eval_X] at hge
            exact nonneg_of_mul_nonneg_right hge (sq_pos_of_ne_zero hx0)
          have hR_deg_eq : R.natDegree = R₁.natDegree + 2 := by
            rw [hR₁, natDegree_mul (pow_ne_zero 2 X_ne_zero) hR₁0, natDegree_X_pow, add_comm]
          obtain ⟨A₁, B₁, hp₁, heq₁⟩ := ih R₁.natDegree (by omega) R₁ le_rfl hR₁0 hR₁_even hR₁_nn
          have hX_pair : IsParityPair 1 X 0 := ⟨by simp, hasParity_X, by simp [hasParity_zero]⟩
          obtain ⟨hpair, hnorm⟩ := isParityPair_mul hp₁ hX_pair
          rw [hR_deg_eq, show (R₁.natDegree + 2) / 2 = R₁.natDegree / 2 + 1 by omega]
          exact ⟨_, _, hpair, by rw [hnorm, heq₁, hR₁]; ring⟩
        · by_cases hr1 : |r| = 1
          · -- Subcase 2b: `|r| = 1`, so `(1 - X ^ 2) ∣ R`
            have h1 : R.eval 1 = 0 := by
              rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hr1 with h | h
              · simpa [h] using hRr
              · simpa [h] using hRmr
            have hm1 : R.eval (-1) = 0 := by
              have := eval_neg_of_hasParity hReven 1
              simpa [h1] using this
            obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr h1
            have hSm1 : S.eval (-1) = 0 := by
              have := congrArg (fun f : ℝ[X] ↦ f.eval (-1)) hS
              simp only [hm1, eval_mul, eval_sub, eval_X, eval_C] at this
              have hne2 : (-1 : ℝ) - 1 ≠ 0 := by norm_num
              exact (mul_eq_zero.mp this.symm).resolve_left hne2
            obtain ⟨T, hT⟩ := Polynomial.dvd_iff_isRoot.mpr hSm1
            set R₁ : ℝ[X] := -T
            have hR₁ : R = (1 - X ^ 2) * R₁ := by
              rw [hS, hT]; simp only [R₁, map_neg, map_one]; ring
            have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hR₁, h, mul_zero])
            have hfac_ne : (1 - X ^ 2 : ℝ[X]) ≠ 0 := by
              intro h; have := congrArg (fun f : ℝ[X] ↦ f.eval 0) h; norm_num at this
            have hfac_par : HasParity 0 (1 - X ^ 2 : ℝ[X]) :=
              hasParity_sub (by simpa using hasParity_C (1 : ℝ)) hasParity_X_sq
            have hR₁_even : HasParity 0 R₁ :=
              hasParity_even_of_mul_left hfac_par hfac_ne (hR₁ ▸ hReven)
            have hR₁_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R₁.eval x := by
              refine poly_nonneg_on_Icc_of_punctured 1 fun x hx _ _ ↦ ?_
              have hge := hRnn x ⟨hx.1.le, hx.2.le⟩
              rw [hR₁, eval_mul, eval_sub, eval_one, eval_pow, eval_X] at hge
              have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
              exact nonneg_of_mul_nonneg_right hge hpos
            have hfac_deg : (1 - X ^ 2 : ℝ[X]).natDegree = 2 := by
              have : (1 - X ^ 2 : ℝ[X]) = -X ^ 2 + 1 := by ring
              rw [this, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_neg,
                natDegree_X_pow]
            have hR_deg_eq : R.natDegree = R₁.natDegree + 2 := by
              rw [hR₁, natDegree_mul hfac_ne hR₁0, hfac_deg, add_comm]
            obtain ⟨A₁, B₁, hp₁, heq₁⟩ :=
              ih R₁.natDegree (by omega) R₁ le_rfl hR₁0 hR₁_even hR₁_nn
            have hfac_pair : IsParityPair 1 0 1 := by
              refine ⟨by simp, hasParity_zero 1, ?_⟩
              simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, natDegree_one, le_refl,
                true_and]
              simpa using hasParity_C (1 : ℝ)
            obtain ⟨hpair, hnorm⟩ := isParityPair_mul hp₁ hfac_pair
            rw [hR_deg_eq, show (R₁.natDegree + 2) / 2 = R₁.natDegree / 2 + 1 by omega]
            exact ⟨_, _, hpair, by rw [hnorm, heq₁, hR₁]; ring⟩
          · rcases lt_or_gt_of_ne hr1 with hr_lt | hr_gt
            · -- Subcase 2d: `0 < |r| < 1`, so `(X^2 - r^2)^2 ∣ R`
              have hr_in : r ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hr_lt
              have hmr_in : -r ∈ Set.Ioo (-1 : ℝ) 1 := by
                exact ⟨by linarith [hr_in.2], by linarith [hr_in.1]⟩
              have hdvd1 : (X - C r) ^ 2 ∣ R := sq_linear_dvd_of_nonneg hr_in hRnn hRr
              obtain ⟨S, hRS⟩ := hdvd1
              have hS_mr : S.eval (-r) = 0 := by
                have h1 := congrArg (fun f : ℝ[X] ↦ f.eval (-r)) hRS
                simp only [hRmr, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h1
                have hne : (-r - r) ^ 2 ≠ 0 := pow_ne_zero 2 (fun h ↦ hr0 (by linarith))
                exact (mul_eq_zero.mp h1.symm).resolve_left hne
              have hS_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ S.eval x := by
                refine poly_nonneg_on_Icc_of_punctured r fun x hx hxr _ ↦ ?_
                have hge := hRnn x ⟨hx.1.le, hx.2.le⟩
                rw [hRS, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hge
                exact nonneg_of_mul_nonneg_right hge (sq_pos_of_ne_zero (sub_ne_zero.mpr hxr))
              obtain ⟨R₁, hSR₁⟩ := sq_linear_dvd_of_nonneg hmr_in hS_nn hS_mr
              set q : ℝ[X] := (X ^ 2 - C (r ^ 2)) ^ 2
              have hR₁ : R = q * R₁ := by
                rw [hRS, hSR₁]
                simp only [q, map_neg, map_pow]
                ring
              have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hR₁, h, mul_zero])
              have hq_ne : q ≠ 0 := by
                intro h
                have := congrArg (fun f : ℝ[X] ↦ f.eval (r + 2)) h
                simp only [q, eval_pow, eval_sub, eval_X, eval_C, eval_zero] at this
                have h3 : (r + 2) ^ 2 - r ^ 2 = 4 * r + 4 := by ring
                rw [h3] at this
                have h4 : 4 * r + 4 ≠ 0 := by linarith [hr_in.1]
                exact h4 (eq_zero_of_pow_eq_zero this)
              have hq_par : HasParity 0 q := by
                have hbase : HasParity 0 (X ^ 2 - C (r ^ 2) : ℝ[X]) :=
                  hasParity_sub hasParity_X_sq (hasParity_C _)
                simpa [q, sq] using hasParity_mul hbase hbase
              have hR₁_even : HasParity 0 R₁ :=
                hasParity_even_of_mul_left hq_par hq_ne (hR₁ ▸ hReven)
              have hR₁_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R₁.eval x := by
                refine poly_nonneg_on_Icc_of_punctured r fun x hx hxr hxmr ↦ ?_
                have hge := hRnn x ⟨hx.1.le, hx.2.le⟩
                rw [hR₁, eval_mul] at hge
                have hqpos : 0 < q.eval x := by
                  simp only [q, eval_pow, eval_sub, eval_X, eval_C]
                  have hne : x ^ 2 - r ^ 2 ≠ 0 := by
                    intro heq
                    have hmul : (x - r) * (x + r) = 0 := by linarith
                    rcases mul_eq_zero.mp hmul with h1 | h2
                    · exact hxr (by linarith)
                    · exact hxmr (by linarith)
                  exact sq_pos_of_ne_zero hne
                exact nonneg_of_mul_nonneg_right hge hqpos
              have hq_deg : q.natDegree = 4 := by
                have hbase_deg : (X ^ 2 - C (r ^ 2) : ℝ[X]).natDegree = 2 := by
                  rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simp),
                    natDegree_X_pow]
                simp only [q, natDegree_pow, hbase_deg]
              have hR_deg_eq : R.natDegree = R₁.natDegree + 4 := by
                rw [hR₁, natDegree_mul hq_ne hR₁0, hq_deg, add_comm]
              obtain ⟨A₁, B₁, hp₁, heq₁⟩ :=
                ih R₁.natDegree (by omega) R₁ le_rfl hR₁0 hR₁_even hR₁_nn
              have hq_pair : IsParityPair 2 (X ^ 2 - C (r ^ 2)) 0 := by
                refine ⟨?_, ?_, ?_⟩
                · exact le_trans (natDegree_sub_le _ _) (by simp)
                · exact hasParity_of_mod_eq (d₁ := 0) (by decide)
                    (hasParity_sub hasParity_X_sq (hasParity_C _))
                · simp [hasParity_zero]
              obtain ⟨hpair, hnorm⟩ := isParityPair_mul hp₁ hq_pair
              rw [hR_deg_eq, show (R₁.natDegree + 4) / 2 = R₁.natDegree / 2 + 2 by omega]
              exact ⟨_, _, hpair, by rw [hnorm, heq₁, hR₁]; simp only [q]; ring⟩
            · -- Subcase 2c: `|r| > 1`, so `(C (r^2) - X^2) ∣ R`
              obtain ⟨S, hRS⟩ := Polynomial.dvd_iff_isRoot.mpr hRr
              have hSmr : S.eval (-r) = 0 := by
                have h1 := congrArg (fun f : ℝ[X] ↦ f.eval (-r)) hRS
                simp only [hRmr, eval_mul, eval_sub, eval_X, eval_C] at h1
                exact (mul_eq_zero.mp h1.symm).resolve_left (fun h ↦ hr0 (by linarith))
              obtain ⟨T, hST⟩ := Polynomial.dvd_iff_isRoot.mpr hSmr
              set R₁ : ℝ[X] := -T
              set q : ℝ[X] := C (r ^ 2) - X ^ 2
              have hR₁ : R = q * R₁ := by
                rw [hRS, hST]; simp only [R₁, q, map_neg, map_pow]; ring
              have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hR₁, h, mul_zero])
              have hr2_gt : 1 < r ^ 2 := by
                have : 1 ^ 2 < |r| ^ 2 := sq_lt_sq' (by linarith) hr_gt
                simpa using this
              have hq_ne : q ≠ 0 := by
                intro h
                have := congrArg (fun f : ℝ[X] ↦ f.eval 0) h
                simp only [q, eval_sub, eval_C, eval_pow, eval_X, zero_pow two_ne_zero, sub_zero,
                  eval_zero] at this
                linarith
              have hq_par : HasParity 0 q := hasParity_sub (hasParity_C _) hasParity_X_sq
              have hR₁_even : HasParity 0 R₁ :=
                hasParity_even_of_mul_left hq_par hq_ne (hR₁ ▸ hReven)
              have hR₁_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R₁.eval x := by
                intro x hx
                have hge := hRnn x hx
                rw [hR₁, eval_mul] at hge
                have hqpos : 0 < q.eval x := by
                  simp only [q, eval_sub, eval_C, eval_pow, eval_X]
                  nlinarith [hx.1, hx.2, hr2_gt]
                exact nonneg_of_mul_nonneg_right hge hqpos
              have hq_deg : q.natDegree = 2 := by
                have : q = -X ^ 2 + C (r ^ 2) := by simp only [q]; ring
                rw [this, natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_neg,
                  natDegree_X_pow]
              have hR_deg_eq : R.natDegree = R₁.natDegree + 2 := by
                rw [hR₁, natDegree_mul hq_ne hR₁0, hq_deg, add_comm]
              obtain ⟨A₁, B₁, hp₁, heq₁⟩ :=
                ih R₁.natDegree (by omega) R₁ le_rfl hR₁0 hR₁_even hR₁_nn
              have hq_pair : IsParityPair 1 (C (Real.sqrt (r ^ 2 - 1)) * X) (C r) := by
                refine ⟨le_trans natDegree_mul_le (by simp), hasParity_C_mul _ hasParity_X, ?_⟩
                simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, natDegree_C, le_refl,
                  true_and]
                exact hasParity_C r
              obtain ⟨hpair, hnorm⟩ := isParityPair_mul hp₁ hq_pair
              rw [hR_deg_eq, show (R₁.natDegree + 2) / 2 = R₁.natDegree / 2 + 1 by omega]
              refine ⟨_, _, hpair, ?_⟩
              rw [hnorm, heq₁, hR₁]
              have hsq : (C (Real.sqrt (r ^ 2 - 1)) : ℝ[X]) ^ 2 = C (r ^ 2 - 1) := by
                rw [← map_pow, Real.sq_sqrt (by linarith)]
              simp only [q, map_sub, map_one, map_pow] at hsq ⊢
              linear_combination R₁ * X ^ 2 * hsq
      · -- Non-real root `z = a + b * I` with `b ≠ 0`
        set a : ℝ := z.re
        set b : ℝ := z.im
        have hz_mk : (⟨a, b⟩ : ℂ) = z := Complex.eta z
        have hroot_z : (polyOfReal R).eval (⟨a, b⟩ : ℂ) = 0 := hz_mk ▸ hz
        have hb2_pos : 0 < b ^ 2 := sq_pos_of_ne_zero hzim
        by_cases ha0 : a = 0
        · -- Subcase 1a: purely imaginary root `± i b`, so `(X^2 + C (b^2)) ∣ R`
          have hdvd := real_quadratic_dvd_of_root hzim hroot_z
          have hq_eq : (X - C a) ^ 2 + C (b ^ 2) = X ^ 2 + C (b ^ 2) := by simp [ha0]
          rw [hq_eq] at hdvd
          obtain ⟨R₁, hR₁⟩ := hdvd
          set q : ℝ[X] := X ^ 2 + C (b ^ 2)
          have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hR₁, h, mul_zero])
          have hq_ne : q ≠ 0 := by
            intro h
            have := congrArg (fun f : ℝ[X] ↦ f.eval 0) h
            simp only [q, eval_add, eval_pow, eval_X, zero_pow two_ne_zero, zero_add, eval_C,
              eval_zero] at this
            linarith
          have hq_par : HasParity 0 q := hasParity_add hasParity_X_sq (hasParity_C _)
          have hR₁_even : HasParity 0 R₁ :=
            hasParity_even_of_mul_left hq_par hq_ne (hR₁ ▸ hReven)
          have hR₁_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R₁.eval x := by
            intro x hx
            have hge := hRnn x hx
            rw [hR₁, eval_mul] at hge
            have hqpos : 0 < q.eval x := by
              simp only [q, eval_add, eval_pow, eval_X, eval_C]
              positivity
            exact nonneg_of_mul_nonneg_right hge hqpos
          have hq_deg : q.natDegree = 2 := by
            rw [show q = X ^ 2 + C (b ^ 2) from rfl,
              natDegree_add_eq_left_of_natDegree_lt (by simp), natDegree_X_pow]
          have hR_deg_eq : R.natDegree = R₁.natDegree + 2 := by
            rw [hR₁, natDegree_mul hq_ne hR₁0, hq_deg, add_comm]
          obtain ⟨A₁, B₁, hp₁, heq₁⟩ :=
            ih R₁.natDegree (by omega) R₁ le_rfl hR₁0 hR₁_even hR₁_nn
          have hq_pair : IsParityPair 1 (C (Real.sqrt (b ^ 2 + 1)) * X) (C b) := by
            refine ⟨le_trans natDegree_mul_le (by simp), hasParity_C_mul _ hasParity_X, ?_⟩
            simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, natDegree_C, le_refl, true_and]
            exact hasParity_C b
          obtain ⟨hpair, hnorm⟩ := isParityPair_mul hp₁ hq_pair
          rw [hR_deg_eq, show (R₁.natDegree + 2) / 2 = R₁.natDegree / 2 + 1 by omega]
          refine ⟨_, _, hpair, ?_⟩
          rw [hnorm, heq₁, hR₁]
          have hsq : (C (Real.sqrt (b ^ 2 + 1)) : ℝ[X]) ^ 2 = C (b ^ 2 + 1) := by
            rw [← map_pow, Real.sq_sqrt (by positivity)]
          simp only [q, map_add, map_one, map_pow] at hsq ⊢
          linear_combination R₁ * X ^ 2 * hsq
        · -- Subcase 1b: non-real quartet `{z, z*, -z, -z*}` with `a ≠ 0, b ≠ 0`
          obtain ⟨S, hRS⟩ := real_quadratic_dvd_of_root hzim hroot_z
          have hR_negz : (polyOfReal R).eval (-z) = 0 := by
            have h1 := eval_neg_of_hasParity (hasParity_map (algebraMap ℝ ℂ) hReven) z
            change (polyOfReal R).eval (-z) = (-1 : ℂ) ^ 0 * (polyOfReal R).eval z at h1
            rw [h1, hz, mul_zero]
          have hqplus_negz : (polyOfReal ((X - C a) ^ 2 + C (b ^ 2))).eval (-z) ≠ 0 := by
            intro heq
            simp only [polyOfReal, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
              Polynomial.map_X, Polynomial.map_C, eval_add, eval_pow, eval_sub, eval_X, eval_C,
              Complex.coe_algebraMap] at heq
            have him := congrArg Complex.im heq
            have hre_z : (-z).re = -a := by simp [a]
            have him_z : (-z).im = -b := by simp [b]
            have him_calc : (((-z - (a : ℂ)) ^ 2 + ((b ^ 2 : ℝ) : ℂ)).im) = 4 * a * b := by
              simp [sq, hre_z, him_z]; ring
            rw [him_calc] at him
            have h4ab : 4 * a * b ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) ha0) hzim
            exact h4ab (by simpa using him)
          have hS_negz : (polyOfReal S).eval (⟨-a, -b⟩ : ℂ) = 0 := by
            have hneg_mk : (⟨-a, -b⟩ : ℂ) = -z := Complex.ext (by simp [a]) (by simp [b])
            rw [hneg_mk]
            have h1 := congrArg (fun f : ℝ[X] ↦ (polyOfReal f).eval (-z)) hRS
            simp only [polyOfReal, Polynomial.map_mul, eval_mul] at h1
            change (polyOfReal R).eval (-z) =
              (polyOfReal ((X - C a) ^ 2 + C (b ^ 2))).eval (-z) * (polyOfReal S).eval (-z) at h1
            rw [hR_negz] at h1
            exact (mul_eq_zero.mp h1.symm).resolve_left hqplus_negz
          obtain ⟨R₁, hSR₁⟩ := real_quadratic_dvd_of_root (neg_ne_zero.mpr hzim) hS_negz
          set q : ℝ[X] := ((X - C a) ^ 2 + C (b ^ 2)) * ((X + C a) ^ 2 + C (b ^ 2))
          have hR₁ : R = q * R₁ := by
            rw [hRS, hSR₁]
            simp only [q, map_neg, neg_sq, sub_neg_eq_add]
            ring
          have hR₁0 : R₁ ≠ 0 := fun h ↦ hR0 (by rw [hR₁, h, mul_zero])
          have hq_pos : ∀ x : ℝ, 0 < q.eval x := by
            intro x
            simp only [q, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C]
            exact mul_pos (by positivity) (by positivity)
          have hq_ne : q ≠ 0 := fun h ↦ by
            have := hq_pos 0; rw [h, eval_zero] at this; linarith
          have hq_par : HasParity 0 q := by
            apply hasParity_even_of_eval_neg
            intro x
            simp only [q, eval_mul, eval_add, eval_pow, eval_sub, eval_X, eval_C]
            ring
          have hR₁_even : HasParity 0 R₁ :=
            hasParity_even_of_mul_left hq_par hq_ne (hR₁ ▸ hReven)
          have hR₁_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R₁.eval x := by
            intro x hx
            have hge := hRnn x hx
            rw [hR₁, eval_mul] at hge
            exact nonneg_of_mul_nonneg_right hge (hq_pos x)
          have hq_deg : q.natDegree = 4 := by
            have hd1 : ((X - C a) ^ 2 + C (b ^ 2) : ℝ[X]).natDegree = 2 :=
              natDegree_shift_sq_add a b
            have hd2 : ((X + C a) ^ 2 + C (b ^ 2) : ℝ[X]).natDegree = 2 := by
              have h := natDegree_shift_sq_add (-a) b
              simpa [map_neg, sub_neg_eq_add] using h
            have hne1 : ((X - C a) ^ 2 + C (b ^ 2) : ℝ[X]) ≠ 0 := by
              intro h; rw [h, natDegree_zero] at hd1; omega
            have hne2 : ((X + C a) ^ 2 + C (b ^ 2) : ℝ[X]) ≠ 0 := by
              intro h; rw [h, natDegree_zero] at hd2; omega
            rw [show q = _ from rfl, natDegree_mul hne1 hne2, hd1, hd2]
          have hR_deg_eq : R.natDegree = R₁.natDegree + 4 := by
            rw [hR₁, natDegree_mul hq_ne hR₁0, hq_deg, add_comm]
          obtain ⟨A₁, B₁, hp₁, heq₁⟩ :=
            ih R₁.natDegree (by omega) R₁ le_rfl hR₁0 hR₁_even hR₁_nn
          obtain ⟨Aq, Bq, hpq, heqq⟩ := quartet_parityPair a b hzim
          obtain ⟨hpair, hnorm⟩ := isParityPair_mul hp₁ hpq
          rw [hR_deg_eq, show (R₁.natDegree + 4) / 2 = R₁.natDegree / 2 + 2 by omega]
          exact ⟨_, _, hpair, by rw [hnorm, heq₁, heqq, hR₁]; ring⟩

/-- Real definite-parity QSP polynomial completion (Fejér–Riesz corollary): given `P_re ∈ ℝ[X]` of
degree `≤ d`, parity `d % 2`, and `|P_re(x)| ≤ 1` on `[-1, 1]`, there exist `P, Q ∈ ℂ[X]` with
`Re(P(x)) = P_re(x)` on `ℝ`, `deg P ≤ d`, `deg Q ≤ d - 1` (`Q = 0` for `d = 0`), matching parities,
and `P * P* + (1 - X^2) * Q * Q* = 1`. -/
theorem exists_qsp_completion (d : ℕ) (P_re : ℝ[X]) (hdeg : P_re.natDegree ≤ d)
    (hpar : HasParity d P_re) (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_re.eval x| ≤ 1) :
    ∃ P Q : ℂ[X],
      P.natDegree ≤ d ∧ HasParity d P ∧
      (if d = 0 then Q = 0 else Q.natDegree ≤ d - 1 ∧ HasParity (d - 1) Q) ∧
      (∀ x : ℝ, (P.eval (x : ℂ)).re = P_re.eval x) ∧
      P * polyConj P + (1 - X ^ 2) * (Q * polyConj Q) = 1 := by
  set R : ℝ[X] := 1 - P_re ^ 2
  have hR_deg : R.natDegree ≤ 2 * d := by
    refine le_trans (natDegree_sub_le _ _) (max_le (by simp) ?_)
    exact le_trans (natDegree_pow_le (p := P_re) (n := 2)) (by omega)
  have hR_even : HasParity 0 R := by
    refine hasParity_sub (by simpa using hasParity_C (1 : ℝ)) ?_
    exact hasParity_of_mod_eq (d₁ := d + d) (by omega)
      (by simpa [sq] using hasParity_mul hpar hpar)
  have hR_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ R.eval x := by
    intro x hx
    simp only [R, eval_sub, eval_one, eval_pow]
    have hsq : (P_re.eval x) ^ 2 ≤ 1 := by
      have hab := hbd x hx
      nlinarith [abs_le.mp hab]
    linarith
  have hexAB : ∃ A B : ℝ[X], IsParityPair d A B ∧ A ^ 2 + (1 - X ^ 2) * B ^ 2 = R := by
    by_cases hR0 : R = 0
    · refine ⟨0, 0, ⟨by simp, hasParity_zero d, by split_ifs <;> simp [hasParity_zero]⟩, ?_⟩
      simp [hR0]
    · obtain ⟨A₀, B₀, hp₀, heq₀⟩ :=
        even_nonneg_poly_factorization (2 * d) R hR_deg hR0 hR_even hR_nn
      have hle : R.natDegree / 2 ≤ d := by omega
      obtain ⟨A, B, hp, heq⟩ := isParityPair_bump (d - R.natDegree / 2) hp₀
      have hsum : R.natDegree / 2 + (d - R.natDegree / 2) = d := Nat.add_sub_of_le hle
      exact ⟨A, B, hsum ▸ hp, heq.trans heq₀⟩
  obtain ⟨A, B, ⟨hdA, hpA, hB⟩, hAB⟩ := hexAB
  set P : ℂ[X] := polyOfReal P_re + C Complex.I * polyOfReal A
  set Q : ℂ[X] := polyOfReal B
  refine ⟨P, Q, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · rw [polyOfReal, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]; exact hdeg
    · refine le_trans (natDegree_mul_le (p := C Complex.I) (q := polyOfReal A)) ?_
      rw [natDegree_C, zero_add, polyOfReal,
        natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact hdA
  · exact hasParity_add (hasParity_map (algebraMap ℝ ℂ) hpar)
      (hasParity_C_mul Complex.I (hasParity_map (algebraMap ℝ ℂ) hpA))
  · split_ifs with hd0
    · simp only [hd0, ↓reduceIte] at hB
      simp [Q, hB, polyOfReal]
    · simp only [hd0, ↓reduceIte] at hB
      refine ⟨?_, hasParity_map (algebraMap ℝ ℂ) hB.2⟩
      dsimp only [Q]
      rw [polyOfReal, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective]
      exact hB.1
  · intro x
    simp [P, polyOfReal_eval]
  · have hPconj : polyConj P = polyOfReal P_re - C Complex.I * polyOfReal A := by
      simp [P, sub_eq_add_neg]
    have hQconj : polyConj Q = polyOfReal B := polyConj_polyOfReal B
    rw [hPconj, hQconj]
    have hmap := congrArg polyOfReal hAB
    simp only [R, polyOfReal, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_one, Polynomial.map_X] at hmap
    have hI2 : (C Complex.I : ℂ[X]) ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    simp only [P, Q, polyOfReal]
    linear_combination -((Polynomial.map (algebraMap ℝ ℂ) A) ^ 2 * hI2) + hmap

/-! ### Part 2: Reflection-Convention 2×2 QSP Angle Extraction -/

/-- Reflection signal matrix `R(x) = [[x, √(1 - x^2)], [√(1 - x^2), -x]]`. -/
noncomputable def qspSignal (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(x : ℂ), (Real.sqrt (1 - x ^ 2) : ℂ);
     (Real.sqrt (1 - x ^ 2) : ℂ), (-x : ℂ)]

/-- Phase rotation matrix `Z(φ) = diag(e^{i φ}, e^{-i φ})`. -/
noncomputable def qspPhase (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.exp (Complex.I * φ), 0;
     0, Complex.exp (-(Complex.I * φ))]

/-- Reflection-convention QSP matrix product
`Z(Φ 0) R(x) Z(Φ 1) ⋯ R(x) Z(Φ d)` for `Φ : Fin (d + 1) → ℝ`. -/
noncomputable def qspEval : {d : ℕ} → (Fin (d + 1) → ℝ) → ℝ → Matrix (Fin 2) (Fin 2) ℂ
  | 0, Φ, _ => qspPhase (Φ 0)
  | d + 1, Φ, x =>
      qspEval (fun i : Fin (d + 1) ↦ Φ i.castSucc) x * qspSignal x *
        qspPhase (Φ (Fin.last (d + 1)))

/-- Entry formulas for `qspSignal`. -/
theorem qspSignal_apply (x : ℝ) :
    qspSignal x 0 0 = (x : ℂ) ∧ qspSignal x 0 1 = (Real.sqrt (1 - x ^ 2) : ℂ) ∧
    qspSignal x 1 0 = (Real.sqrt (1 - x ^ 2) : ℂ) ∧ qspSignal x 1 1 = (-x : ℂ) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Entry formulas for `qspPhase`. -/
theorem qspPhase_apply (φ : ℝ) :
    qspPhase φ 0 0 = Complex.exp (Complex.I * (φ : ℂ)) ∧ qspPhase φ 0 1 = 0 ∧
    qspPhase φ 1 0 = 0 ∧ qspPhase φ 1 1 = Complex.exp (-(Complex.I * (φ : ℂ))) := by
  refine ⟨rfl, rfl, rfl, rfl⟩

/-- Base case of `qspEval` at degree `0`. -/
theorem qspEval_zero (Φ : Fin 1 → ℝ) (x : ℝ) : qspEval Φ x = qspPhase (Φ 0) := by rfl

/-- Step equation for `qspEval` at degree `d + 1`. -/
theorem qspEval_succ {d : ℕ} (Φ : Fin (d + 2) → ℝ) (x : ℝ) :
    qspEval Φ x =
      qspEval (fun i : Fin (d + 1) ↦ Φ i.castSucc) x * qspSignal x *
        qspPhase (Φ (Fin.last (d + 1))) := by rfl

@[simp] theorem qspPhase_zero : qspPhase 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qspPhase]

theorem qspPhase_mul (φ₁ φ₂ : ℝ) : qspPhase φ₁ * qspPhase φ₂ = qspPhase (φ₁ + φ₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspPhase, Matrix.mul_apply, Fin.sum_univ_two, ← Complex.exp_add] <;> ring_nf

theorem qspPhase_conj (φ : ℝ) : (qspPhase φ).map (starRingEnd ℂ) = qspPhase (-φ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qspPhase, ← Complex.exp_conj, Complex.conj_ofReal]

theorem qspSignal_conj (x : ℝ) : (qspSignal x).map (starRingEnd ℂ) = qspSignal x := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qspSignal, Complex.conj_ofReal]

theorem qspSignal_sq {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) : qspSignal x * qspSignal x = 1 := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : ((Real.sqrt (1 - x ^ 2) : ℂ)) * (Real.sqrt (1 - x ^ 2) : ℂ) = 1 - (x : ℂ) ^ 2 := by
    norm_cast
    rw [Real.mul_self_sqrt h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [qspSignal, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
      Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply]
  · simp only [↓reduceIte]; rw [hsq]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; ring
  · simp only [Fin.reduceEq, ↓reduceIte]; ring
  · simp only [↓reduceIte]; rw [hsq]; ring

/-- Negating every QSP phase conjugates the entire `2 × 2` QSP matrix. -/
theorem qspEval_neg_phases : ∀ {d : ℕ} (Φ : Fin (d + 1) → ℝ) (x : ℝ),
    qspEval (fun i ↦ -Φ i) x = (qspEval Φ x).map (starRingEnd ℂ)
  | 0, Φ, _ => (qspPhase_conj (Φ 0)).symm
  | d + 1, Φ, x => by
    simp only [qspEval, Matrix.map_mul, ← qspEval_neg_phases, qspSignal_conj, qspPhase_conj]

/-- Standard `2 × 2` QSP matrix parameterized by polynomials `(P, Q)` of parity-degree `d`. -/
private noncomputable def qspPolyMatrix (d : ℕ) (P Q : ℂ[X]) (x : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![P.eval (x : ℂ), Q.eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ);
     (-1 : ℂ) ^ (d + 1) * (polyConj Q).eval (x : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ),
     (-1 : ℂ) ^ d * (polyConj P).eval (x : ℂ)]

/-- Helper: right-multiplying `qspPolyMatrix d P Q x` by `R(x) Z(φ)`. -/
private theorem qspPolyMatrix_mul_step (d : ℕ) (P Q : ℂ[X]) (φ : ℝ) {x : ℝ}
    (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    qspPolyMatrix d P Q x * qspSignal x * qspPhase φ =
      qspPolyMatrix (d + 1)
        (C (Complex.exp (Complex.I * φ)) * (X * P + (1 - X ^ 2) * Q))
        (C (Complex.exp (-(Complex.I * φ))) * (P - X * Q)) x := by
  have h1 : 0 ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have hsq : (Real.sqrt (1 - x ^ 2) : ℂ) * (Real.sqrt (1 - x ^ 2) : ℂ) = 1 - (x : ℂ) ^ 2 := by
    norm_cast
    rw [Real.mul_self_sqrt h1]
  have hconj_e1 :
      star (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-(Complex.I * (φ : ℂ))) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hconj_e2 :
      star (Complex.exp (-(Complex.I * (φ : ℂ)))) = Complex.exp (Complex.I * (φ : ℂ)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
  have hstarx : star ((x : ℂ) ^ 2) = (x : ℂ) ^ 2 := by
    rw [RCLike.star_def, map_pow, Complex.conj_ofReal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [qspPolyMatrix, qspSignal, qspPhase, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, eval_pow,
      polyConj_mul, polyConj_add, polyConj_sub, polyConj_C, polyConj_X, polyConj_one,
      polyConj_eval_ofReal, hconj_e1, hconj_e2, hstarx]
  · linear_combination Q.eval (x : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * hsq
  · ring
  · rw [pow_succ (-1 : ℂ) (d + 1), pow_succ (-1 : ℂ) d]; ring
  · rw [pow_succ (-1 : ℂ) d]
    linear_combination -((-1 : ℂ) ^ d * star (Q.eval (x : ℂ)) *
      Complex.exp (-(Complex.I * (φ : ℂ))) * hsq)

/-- Exact QSP phase extraction (GSLW19 Theorem 4): every polynomial pair `(P, Q) ∈ ℂ[X]^2`
satisfying the QSP degree, parity, and unit-norm conditions of degree `d` is realized by a phase
vector `Φ : Fin (d + 1) → ℝ` with `qspEval Φ x = qspPolyMatrix d P Q x` for all `x ∈ [-1, 1]`. -/
private theorem exists_qsp_phases_of_pair :
    ∀ d : ℕ, ∀ P Q : ℂ[X],
      P.natDegree ≤ d → HasParity d P →
      (if d = 0 then Q = 0 else Q.natDegree ≤ d - 1 ∧ HasParity (d - 1) Q) →
      P * polyConj P + (1 - X ^ 2) * (Q * polyConj Q) = 1 →
      ∃ Φ : Fin (d + 1) → ℝ, ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        qspEval Φ x = qspPolyMatrix d P Q x := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P Q hdP hpP hQ hnorm
    cases d with
    | zero =>
      simp only [↓reduceIte] at hQ
      subst hQ
      set c₀ : ℂ := P.coeff 0
      have hPC : P = C c₀ := Polynomial.eq_C_of_natDegree_le_zero hdP
      have hc_norm : ‖c₀‖ = 1 := by
        have h0 := congrArg (fun f : ℂ[X] ↦ f.eval 0) hnorm
        rw [hPC] at h0
        simp only [polyConj_C, polyConj_zero, eval_mul, eval_C, eval_one,
          mul_zero, add_zero] at h0
        have hsq : ‖c₀‖ ^ 2 = 1 := by
          have := congrArg Complex.re h0
          rw [RCLike.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re] at this
          simpa using this
        nlinarith [norm_nonneg c₀]
      set φ₀ : ℝ := Complex.arg c₀
      have hexp : Complex.exp (Complex.I * (φ₀ : ℂ)) = c₀ := by
        have h := Complex.norm_mul_exp_arg_mul_I c₀
        rw [hc_norm, Complex.ofReal_one, one_mul, mul_comm] at h
        exact h
      have hexp_conj : Complex.exp (-(Complex.I * (φ₀ : ℂ))) = star c₀ := by
        rw [← hexp, RCLike.star_def, ← Complex.exp_conj]
        simp [Complex.conj_ofReal]
      refine ⟨fun _ ↦ φ₀, fun x _ ↦ ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [qspEval, qspPhase, qspPolyMatrix, hPC, hexp, hexp_conj]
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hQ
      rcases hQ with ⟨hdQ, hpQ⟩
      set pd : ℂ := P.coeff (m + 1)
      set qd : ℂ := Q.coeff m
      -- Extract `‖pd‖ = ‖qd‖` from the degree `2*(m+1)` coefficient of `hnorm`
      have hnorm_top : ‖pd‖ = ‖qd‖ := by
        have hcoeff := congrArg (fun f : ℂ[X] ↦ f.coeff (2 * (m + 1))) hnorm
        have h1 : (1 : ℂ[X]).coeff (2 * (m + 1)) = 0 := by
          rw [coeff_one]; simp
        have hPtop : (P * polyConj P).coeff (2 * (m + 1)) = pd * star pd := by
          rw [coeff_mul]
          rw [Finset.sum_eq_single (m + 1, m + 1)]
          · simp [pd, polyConj, coeff_map]
          · intro p hp hne
            have hsum := Finset.mem_antidiagonal.mp hp
            have hgt : m + 1 < p.1 ∨ m + 1 < p.2 := by
              by_contra hle; push Not at hle
              exact hne (Prod.ext (by omega) (by omega))
            rcases hgt with h1' | h2'
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdP h1'), zero_mul]
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by rwa [polyConj_natDegree]) h2'),
                mul_zero]
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
        have hQ2m : (Q * polyConj Q).coeff (2 * m) = qd * star qd := by
          rw [coeff_mul]
          rw [Finset.sum_eq_single (m, m)]
          · simp [qd, polyConj, coeff_map]
          · intro p hp hne
            have hsum := Finset.mem_antidiagonal.mp hp
            have hgt : m < p.1 ∨ m < p.2 := by
              by_contra hle; push Not at hle
              exact hne (Prod.ext (by omega) (by omega))
            rcases hgt with h1' | h2'
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ h1'), zero_mul]
            · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by rwa [polyConj_natDegree]) h2'),
                mul_zero]
          · intro hnot
            exact absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot
        have hQ_gt : (Q * polyConj Q).coeff (2 * (m + 1)) = 0 := by
          apply coeff_eq_zero_of_natDegree_lt
          calc (Q * polyConj Q).natDegree
              ≤ Q.natDegree + (polyConj Q).natDegree := natDegree_mul_le
            _ = 2 * Q.natDegree := by rw [polyConj_natDegree]; omega
            _ < 2 * (m + 1) := by omega
        have hQtop : ((1 - X ^ 2) * (Q * polyConj Q)).coeff (2 * (m + 1)) = -(qd * star qd) := by
          rw [sub_mul, one_mul, coeff_sub, hQ_gt, zero_sub,
            show 2 * (m + 1) = 2 * m + 2 by omega, coeff_X_pow_mul, hQ2m]
        rw [coeff_add, hPtop, hQtop, h1] at hcoeff
        have hre := congrArg Complex.re hcoeff
        simp only [Complex.add_re, Complex.neg_re, RCLike.star_def, Complex.mul_conj',
          ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
        nlinarith [norm_nonneg pd, norm_nonneg qd]
      by_cases hpd : pd = 0
      · -- Case B: `pd = 0` (hence `qd = 0`); degree actually drops by 2, append `[0, 0]`!
        have hqd : qd = 0 := by
          rw [hpd, norm_zero] at hnorm_top
          exact norm_eq_zero.mp hnorm_top.symm
        cases m with
        | zero =>
          exfalso
          have hP0 : P = 0 := by
            ext k
            rcases k with _ | _ | k'
            · exact hpP 0 (by decide)
            · exact hpd
            · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdP (by omega))
          have hQ0 : Q = 0 := by
            ext k
            rcases k with _ | k'
            · exact hqd
            · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ (by omega))
          rw [hP0, hQ0] at hnorm
          simp at hnorm
        | succ k =>
          have hdP' : P.natDegree ≤ k := by
            rw [natDegree_le_iff_coeff_eq_zero]
            intro n hn
            by_cases hn1 : n = k + 1
            · rw [hn1]; exact hpP (k + 1) (by omega)
            · by_cases hn2 : n = k + 2
              · rw [hn2]; exact hpd
              · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdP (by omega))
          have hpP' : HasParity k P := hasParity_of_mod_eq (by omega) hpP
          have hQ' : if k = 0 then Q = 0 else Q.natDegree ≤ k - 1 ∧ HasParity (k - 1) Q := by
            split_ifs with hk0
            · subst hk0
              ext n
              rcases n with _ | _ | n'
              · exact hpQ 0 (by decide)
              · exact hqd
              · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ (by omega))
            · refine ⟨?_, hasParity_of_mod_eq (by omega) hpQ⟩
              rw [natDegree_le_iff_coeff_eq_zero]
              intro n hn
              by_cases hn1 : n = k
              · rw [hn1]; exact hpQ k (by omega)
              · by_cases hn2 : n = k + 1
                · rw [hn2]; exact hqd
                · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ (by omega))
          obtain ⟨Φ', hΦ'⟩ := ih k (by omega) P Q hdP' hpP' hQ' hnorm
          let Φ : Fin (k + 3) → ℝ := fun i ↦
            if h : i.1 < k + 1 then Φ' ⟨i.1, h⟩ else 0
          refine ⟨Φ, fun x hx ↦ ?_⟩
          have h1 : (fun i : Fin (k + 1) ↦ Φ i.castSucc.castSucc) = Φ' := by
            ext i
            dsimp only [Φ]
            split_ifs with h
            · rfl
            · exact absurd i.2 h
          have hlast1 : Φ (Fin.last (k + 1)).castSucc = 0 := by simp [Φ]
          have hlast2 : Φ (Fin.last (k + 2)) = 0 := by simp [Φ]
          change qspEval (fun i : Fin (k + 1) ↦ Φ i.castSucc.castSucc) x * qspSignal x *
              qspPhase (Φ (Fin.last (k + 1)).castSucc) * qspSignal x *
              qspPhase (Φ (Fin.last (k + 2))) = qspPolyMatrix (k + 2) P Q x
          rw [h1, hlast1, hlast2, qspPhase_zero, mul_one, mul_one, Matrix.mul_assoc,
            qspSignal_sq hx, mul_one, hΦ' x hx]
          ext i j
          fin_cases i <;> fin_cases j <;>
            simp [qspPolyMatrix, show (-1 : ℂ) ^ (k + 2) = (-1 : ℂ) ^ k by
              rw [pow_add]; norm_num, show (-1 : ℂ) ^ (k + 3) = (-1 : ℂ) ^ (k + 1) by
              rw [show k + 3 = (k + 1) + 2 by omega, pow_add]; norm_num]
      · -- Case A: `pd ≠ 0` (hence `qd ≠ 0`); peel off one phase `φ`!
        have hqd : qd ≠ 0 := fun h ↦ hpd (norm_eq_zero.mp (by rw [hnorm_top, h, norm_zero]))
        set w : ℂ := pd / qd
        have hw_norm : ‖w‖ = 1 := by
          simp [w, hnorm_top, norm_ne_zero_iff.mpr hqd]
        set φ : ℝ := Complex.arg w / 2
        have hexp2 : Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) = w := by
          have h := Complex.norm_mul_exp_arg_mul_I w
          rw [hw_norm, Complex.ofReal_one, one_mul, mul_comm] at h
          have h2 : 2 * φ = Complex.arg w := by simp only [φ]; ring
          rw [h2]
          exact h
        have hcancel_top : Complex.exp (-(Complex.I * (φ : ℂ))) * pd -
            Complex.exp (Complex.I * (φ : ℂ)) * qd = 0 := by
          have hmul :
              Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = w := by
            rw [← Complex.exp_add]
            simpa [show (Complex.I * (φ : ℂ) + Complex.I * (φ : ℂ)) =
              Complex.I * ((2 * φ : ℝ) : ℂ) by push_cast; ring] using hexp2
          have hinv : Complex.exp (-(Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ)) =
              1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          have hpd_eq : pd = w * qd := (div_mul_cancel₀ pd hqd).symm
          rw [hpd_eq, ← hmul]
          linear_combination Complex.exp (Complex.I * (φ : ℂ)) * qd * hinv
        set ePos : ℂ := Complex.exp (Complex.I * (φ : ℂ))
        set eNeg : ℂ := Complex.exp (-(Complex.I * (φ : ℂ)))
        have he_mul : ePos * eNeg = 1 := by
          simp only [ePos, eNeg, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        have he_conj1 : star ePos = eNeg := by
          simp only [ePos, eNeg, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
            Complex.conj_ofReal, neg_mul]
        have he_conj2 : star eNeg = ePos := by
          simp only [ePos, eNeg, RCLike.star_def, ← Complex.exp_conj, map_neg, map_mul,
            Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
        set P' : ℂ[X] := C eNeg * (X * P) + C ePos * ((1 - X ^ 2) * Q)
        set Q' : ℂ[X] := C eNeg * P - C ePos * (X * Q)
        have hpP' : HasParity m P' := by
          refine hasParity_add ?_ ?_
          · exact hasParity_of_mod_eq (by omega)
              (hasParity_C_mul eNeg (hasParity_mul hasParity_X hpP))
          · refine hasParity_C_mul ePos ?_
            have h1X2 : HasParity 0 (1 - X ^ 2 : ℂ[X]) :=
              hasParity_sub (by simpa using hasParity_C (1 : ℂ)) hasParity_X_sq
            exact hasParity_of_mod_eq (by omega) (hasParity_mul h1X2 hpQ)
        have hdP' : P'.natDegree ≤ m := by
          rw [natDegree_le_iff_coeff_eq_zero]
          intro n hn
          by_cases hnm1 : n = m + 1
          · rw [hnm1]; exact hpP' (m + 1) (by omega)
          · by_cases hnm2 : n = m + 2
            · rw [hnm2]
              have hQ_gt : Q.coeff (m + 2) = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ (by omega))
              simp only [P', coeff_add, coeff_C_mul, sub_mul, one_mul, coeff_sub, hQ_gt, zero_sub]
              rw [coeff_X_mul, coeff_X_pow_mul]
              change eNeg * pd + ePos * -qd = 0
              linear_combination hcancel_top
            · have hPgt : P.coeff (n - 1) = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdP (by omega))
              have hQgt1 : Q.coeff n = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ (by omega))
              have hQgt2 : Q.coeff (n - 2) = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ (by omega))
              have hn1 : n = (n - 1) + 1 := by omega
              have hn2 : n = (n - 2) + 2 := by omega
              simp only [P', coeff_add, coeff_C_mul, sub_mul, one_mul, coeff_sub]
              rw [hn1, coeff_X_mul, hPgt, mul_zero, zero_add, ← hn1, hQgt1, zero_sub, hn2,
                coeff_X_pow_mul, hQgt2, neg_zero, mul_zero]
        have hpQ'_gen : HasParity (m + 1) Q' := by
          refine hasParity_sub (hasParity_C_mul eNeg hpP) ?_
          exact hasParity_of_mod_eq (by omega)
            (hasParity_C_mul ePos (hasParity_mul hasParity_X hpQ))
        have hQ'_coeff_ge : ∀ n, m ≤ n → Q'.coeff n = 0 := by
          intro n hn
          by_cases hnm : n = m
          · rw [hnm]; exact hpQ'_gen m (by omega)
          · by_cases hnm1 : n = m + 1
            · rw [hnm1]
              simp only [Q', coeff_sub, coeff_C_mul, coeff_X_mul]
              exact hcancel_top
            · have hPgt : P.coeff n = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdP (by omega))
              have hQgt : Q.coeff (n - 1) = 0 :=
                coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdQ (by omega))
              have hn1 : n = (n - 1) + 1 := by omega
              simp only [Q', coeff_sub, coeff_C_mul, hPgt, mul_zero, zero_sub]
              rw [hn1, coeff_X_mul, hQgt, mul_zero, neg_zero]
        have hQ' : if m = 0 then Q' = 0 else Q'.natDegree ≤ m - 1 ∧ HasParity (m - 1) Q' := by
          split_ifs with hm0
          · subst hm0
            ext n; exact hQ'_coeff_ge n (Nat.zero_le n)
          · refine ⟨?_, hasParity_of_mod_eq (by omega) hpQ'_gen⟩
            rw [natDegree_le_iff_coeff_eq_zero]
            intro n hn
            exact hQ'_coeff_ge n (by omega)
        have hnorm' : P' * polyConj P' + (1 - X ^ 2) * (Q' * polyConj Q') = 1 := by
          have hP'c :
              polyConj P' = C ePos * (X * polyConj P) + C eNeg * ((1 - X ^ 2) * polyConj Q) := by
            simp [P', he_conj1, he_conj2]
          have hQ'c : polyConj Q' = C ePos * polyConj P - C eNeg * (X * polyConj Q) := by
            simp [Q', he_conj1, he_conj2]
          have hCmul : (C ePos : ℂ[X]) * C eNeg = 1 := by rw [← map_mul, he_mul, map_one]
          rw [hP'c, hQ'c]
          simp only [P', Q']
          linear_combination
            (P * polyConj P + (1 - X ^ 2) * (Q * polyConj Q)) * hCmul + hnorm
        obtain ⟨Φ', hΦ'⟩ := ih m (Nat.lt_succ_self m) P' Q' hdP' hpP' hQ' hnorm'
        let Φ : Fin (m + 2) → ℝ := Fin.snoc Φ' φ
        refine ⟨Φ, fun x hx ↦ ?_⟩
        have hinit : (fun i : Fin (m + 1) ↦ Φ i.castSucc) = Φ' := by
          ext i; simp [Φ, Fin.snoc_castSucc]
        have hlast : Φ (Fin.last (m + 1)) = φ := by simp [Φ, Fin.snoc_last]
        rw [qspEval, hinit, hlast, hΦ' x hx, qspPolyMatrix_mul_step m P' Q' φ hx]
        have hrecP : C ePos * (X * P' + (1 - X ^ 2) * Q') = P := by
          have hCmul : (C ePos : ℂ[X]) * C eNeg = 1 := by rw [← map_mul, he_mul, map_one]
          simp only [P', Q']
          linear_combination P * hCmul
        have hrecQ : C eNeg * (P' - X * Q') = Q := by
          have hCmul : (C ePos : ℂ[X]) * C eNeg = 1 := by rw [← map_mul, he_mul, map_one]
          simp only [P', Q']
          linear_combination Q * hCmul
        change qspPolyMatrix (m + 1) (C ePos * (X * P' + (1 - X ^ 2) * Q'))
            (C eNeg * (P' - X * Q')) x = qspPolyMatrix (m + 1) P Q x
        rw [hrecP, hrecQ]

/-! ### Main Real Definite-Parity QSP Theorem -/

/-- Real definite-parity Quantum Signal Processing (GSLW19 Corollary 10): for every real polynomial
`P_re ∈ ℝ[X]` of degree `≤ d`, parity `d % 2`, and `|P_re(x)| ≤ 1` on `[-1, 1]`, there exists a
phase vector `Φ : Fin (d + 1) → ℝ` and complex polynomial `P ∈ ℂ[X]` such that for all
`x ∈ [-1, 1]`, `qspEval Φ x 0 0 = P(x)`, `qspEval (-Φ) x 0 0 = star (P(x))`, and
`(qspEval Φ x 0 0 + qspEval (-Φ) x 0 0) / 2 = P_re(x)`. -/
theorem exists_qsp_phases_of_real_poly (d : ℕ) (P_re : ℝ[X]) (hdeg : P_re.natDegree ≤ d)
    (hpar : HasParity d P_re) (hbd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, |P_re.eval x| ≤ 1) :
    ∃ (Φ : Fin (d + 1) → ℝ) (P : ℂ[X]),
      P.natDegree ≤ d ∧ HasParity d P ∧
      (∀ x : ℝ, (P.eval (x : ℂ)).re = P_re.eval x) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspEval Φ x 0 0 = P.eval (x : ℂ)) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, qspEval (fun i ↦ -Φ i) x 0 0 = star (P.eval (x : ℂ))) ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1,
        (qspEval Φ x 0 0 + qspEval (fun i ↦ -Φ i) x 0 0) / 2 = Complex.ofReal (P_re.eval x)) := by
  obtain ⟨P, Q, hdP, hpP, hQ, hre, hnorm⟩ := exists_qsp_completion d P_re hdeg hpar hbd
  obtain ⟨Φ, hΦ⟩ := exists_qsp_phases_of_pair d P Q hdP hpP hQ hnorm
  refine ⟨Φ, P, hdP, hpP, hre, ?_, ?_, ?_⟩
  · intro x hx
    rw [hΦ x hx]
    simp [qspPolyMatrix]
  · intro x hx
    rw [qspEval_neg_phases, Matrix.map_apply, hΦ x hx]
    simp [qspPolyMatrix, RCLike.star_def]
  · intro x hx
    rw [qspEval_neg_phases, Matrix.map_apply, hΦ x hx]
    simp only [qspPolyMatrix, Matrix.of_apply, Matrix.cons_val_zero, Fin.isValue]
    have hadd : P.eval (x : ℂ) + (starRingEnd ℂ) (P.eval (x : ℂ)) =
        2 * ((P.eval (x : ℂ)).re : ℂ) := by
      rw [Complex.add_conj]
      push_cast
      rfl
    rw [hadd, hre x]
    ring

end Papers.arxiv_2107_10764
