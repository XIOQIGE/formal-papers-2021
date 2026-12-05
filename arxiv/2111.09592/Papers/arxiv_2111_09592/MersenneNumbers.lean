module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munesh Kumari, Jagmohan Tanti, Kalika
   Prasad, "On some new families of k-Mersenne and generalized k-Gaussian Mersenne numbers and
   their polynomials", arXiv:2111.09592, https://arxiv.org/abs/2111.09592. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.Topology.Algebra.InfiniteSum.LinearRecurrence

/-!
# Classical Mersenne Numbers and Generalized `k`-Mersenne Numbers

This module formalizes the classical Mersenne sequence and generalized `k`-Mersenne numbers from
Sections 1 and 2.1 of Munesh Kumari, Jagmohan Tanti, and Kalika Prasad, *"On some new families of
`k`-Mersenne and generalized `k`-Gaussian Mersenne numbers and their polynomials"*
(`arXiv:2111.09592v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2111_09592.mersenneSeq`: the integer Mersenne sequence defined by `M_0 = 0`,
  `M_1 = 1`, and `M_{n + 2} = 3 * M_{n + 1} - 2 * M_n`, together with bridges to `mersenne`,
  `LinearRecurrence.orderTwo`, and `LinearRecurrence.lucasU`.
* `Papers.arxiv_2111_09592.mersenneCharPoly`,
  `Papers.arxiv_2111_09592.mersenneSeq_binet`: the characteristic polynomial `X ^ 2 - 3 * X + 2`,
  root characterization `{2, 1}`, and Binet formula `M_n = 2 ^ n - 1 ^ n`.
* `Papers.arxiv_2111_09592.mersenneSeq_cassini`: Cassini's identity
  `M_n ^ 2 - M_{n + 1} * M_{n - 1} = 2 ^ (n - 1)` for `1 ≤ n`.
* `Papers.arxiv_2111_09592.mersennePowerSeries`,
  `Papers.arxiv_2111_09592.hasSum_mersenneSeq_mul_pow_real`,
  `Papers.arxiv_2111_09592.hasSum_mersenneSeq_mul_pow_complex`: formal power series and analytic
  generating functions over `ℚ`, `ℝ`, and `ℂ` on the disk of radius `1 / 2`.
* `Papers.arxiv_2111_09592.genMersenne`: the generalized `k`-Mersenne sequence `M_n^{(k)}`,
  Euclidean-division characterization, specialization at `k = 1`, `2`, `3`, power-difference and
  shifted-Cassini identities, and the general `k`-Mersenne Cassini identity.

## Source correspondence

* Section 1, Eq. (1.1) (``): `mersenneSeq`, `mersenneSeq_eq_two_pow_sub_one`,
  `mersenneSeq_eq_natCast_mersenne`, `nat_mersenne_add_two`, `isSolution_orderTwo_mersenneSeq`,
  `mersenneSeq_eq_lucasU`.
* Section 1, Eq. (1.2) (``) and Eq. (1.3) (``): `mersenneCharPoly`,
  `charPoly_orderTwo_eq_mersenneCharPoly`, `mersenneCharPoly_eval_eq_zero_iff`,
  `mersenneCharPoly_typo_not_root_two`, `mersenneSeq_binet`.
* Section 1, Theorem 1.1 (``): `mersenneSeq_cassini`.
* Section 1, Theorem 1.2 (``): `mersennePowerSeries`,
  `mul_mersennePowerSeries`, `hasSum_mersenneSeq_mul_pow_real`, `tsum_mersenneSeq_mul_pow_real`,
  `hasSum_mersenneSeq_mul_pow_complex`, `tsum_mersenneSeq_mul_pow_complex`.
* Section 2.1, Definition 2.1 (``), Eq. (2.2) (``), and Table 1:
  `existsUnique_mersenne_div_mod`, `genMersenne`, `genMersenne_eq_div_mod`,
  `genMersenne_eq_mersenneSeq_pow`, `genMersenne_one`, `genMersenne_table_one`.
* Section 2.1, Enumerated identities (1)–(7): `genMersenne_two_two_mul`,
  `genMersenne_two_two_mul_add_one`, `genMersenne_two_two_mul_add_one_rec`,
  `genMersenne_three_three_mul`, `genMersenne_three_three_mul_add_one`,
  `genMersenne_three_three_mul_add_one_rec`, `genMersenne_three_three_mul_add_two`.
* Section 2.1, Proposition 1 (``): `genMersenne_mul`, `genMersenne_mul'`.
* Section 2.1, Theorems 2.1–2.4: `genMersenne_mul_add_one`, `mersenneSeq_succ_pow_sub_pow`,
  `genMersenne_two_sub_mul`, `genMersenne_cassini`, `genMersenne_cassini_general`,
  `genMersenne_cassini_unbounded_counterexample`.

## Formalization Notes

* In Section 1, Eq. (1.2) (``) in `arXiv:2111.09592v1` prints the characteristic
  equation as `\lambda^2 - 3\lambda + 2\lambda = 0`, a typographical slip for
  `\lambda^2 - 3\lambda + 2 = 0` (`mersenneCharPoly_typo_not_root_two` shows `\lambda = 2` is not a
  root of `\lambda^2 - 3\lambda + 2\lambda`, whereas `charPoly_orderTwo_eq_mersenneCharPoly` and
  `mersenneCharPoly_eval_eq_zero_iff` confirm `\lambda^2 - 3\lambda + 2 = 0` has roots `2` and `1`).
* In Section 2.1, Theorem 2.4 in `arXiv:2111.09592v1` omits the remainder-range bound `0 ≤ a ≤ k`
  on the offset `a` in `M_{nk + a}^{(k)} * M_{nk + a - 2}^{(k)} - (M_{nk + a - 1}^{(k)})^2`: when
  `a` is unrestricted, every `a ≡ 1 (mod k)` produces a nonzero Cassini defect
  (`genMersenne_cassini_unbounded_counterexample` exhibits `n = 2`, `k = 2`, `a = 3`, where the
  left-hand side equals `-196 ≠ 0`). Both the bounded statement for `a ≤ k` (`genMersenne_cassini`)
  and the exact periodic formula for all `a : ℕ` (`genMersenne_cassini_general`) are proved below.
-/

open scoped Polynomial

@[expose] public section

namespace Papers.arxiv_2111_09592

/-! ### Section 1: Classical Mersenne sequence, Binet formula, Cassini, and generating function -/

/-- The classical Mersenne sequence `M_n` over `ℤ`, defined recursively by `M_0 = 0`, `M_1 = 1`,
and `M_{n + 2} = 3 * M_{n + 1} - 2 * M_n`. -/
def mersenneSeq : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * mersenneSeq (n + 1) - 2 * mersenneSeq n

/-- Explicit recursive unfolding equation for `mersenneSeq`. -/
theorem mersenneSeq_def (n : ℕ) :
    mersenneSeq n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => 3 * mersenneSeq (n + 1) - 2 * mersenneSeq n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Initial value `M_0 = 0` of `mersenneSeq`. -/
@[simp, grind =]
theorem mersenneSeq_zero : mersenneSeq 0 = 0 :=
  rfl

/-- Initial value `M_1 = 1` of `mersenneSeq`. -/
@[simp, grind =]
theorem mersenneSeq_one : mersenneSeq 1 = 1 :=
  rfl

/-- Second-order linear recurrence `M_{n + 2} = 3 * M_{n + 1} - 2 * M_n` for `mersenneSeq`. -/
@[simp, grind =]
theorem mersenneSeq_add_two (n : ℕ) :
    mersenneSeq (n + 2) = 3 * mersenneSeq (n + 1) - 2 * mersenneSeq n :=
  rfl

/-- `mersenneSeq` solves the homogeneous second-order recurrence `LinearRecurrence.orderTwo 3 2`
over `ℤ`. -/
theorem isSolution_orderTwo_mersenneSeq :
    (LinearRecurrence.orderTwo (3 : ℤ) 2).IsSolution mersenneSeq :=
  (LinearRecurrence.isSolution_orderTwo_iff (3 : ℤ) 2).mpr mersenneSeq_add_two

/-- `mersenneSeq` coincides with the Lucas sequence of the first kind `U_n(3, 2)` over `ℤ`. -/
theorem mersenneSeq_eq_lucasU (n : ℕ) :
    mersenneSeq n = LinearRecurrence.lucasU 3 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih0 ih1 =>
    rw [mersenneSeq_add_two, LinearRecurrence.lucasU_add_two, ih0, ih1]

/-- Closed-form representation `M_n = 2 ^ n - 1` of `mersenneSeq` in `ℤ`. -/
theorem mersenneSeq_eq_two_pow_sub_one (n : ℕ) :
    mersenneSeq n = (2 : ℤ) ^ n - 1 := by
  have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (2 : ℤ) 1 n
  norm_num [← mersenneSeq_eq_lucasU] at h
  exact h

/-- Ring-cast evaluation of `mersenneSeq n` as `2 ^ n - 1` in any ring `R`. -/
theorem cast_mersenneSeq {R : Type*} [Ring R] (n : ℕ) :
    (mersenneSeq n : R) = (2 : R) ^ n - 1 := by
  rw [mersenneSeq_eq_two_pow_sub_one]
  push_cast
  rfl

/-- `mersenneSeq` agrees with Mathlib's natural-number `mersenne` function cast to `ℤ`. -/
theorem mersenneSeq_eq_natCast_mersenne (n : ℕ) :
    mersenneSeq n = (mersenne n : ℤ) := by
  rw [mersenneSeq_eq_two_pow_sub_one, mersenne]
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
  rw [Int.ofNat_sub hpow]
  push_cast
  rfl

/-- Second-order recurrence `mersenne (n + 2) = 3 * mersenne (n + 1) - 2 * mersenne n` in `ℕ` for
Mathlib's `mersenne` sequence. -/
theorem nat_mersenne_add_two (n : ℕ) :
    mersenne (n + 2) = 3 * mersenne (n + 1) - 2 * mersenne n := by
  have hle : 2 * mersenne n ≤ 3 * mersenne (n + 1) := by
    rw [mersenne_succ]
    omega
  apply Nat.cast_injective (R := ℤ)
  rw [Nat.cast_sub hle]
  push_cast
  simp only [← mersenneSeq_eq_natCast_mersenne]
  exact mersenneSeq_add_two n

/-- The characteristic polynomial `X ^ 2 - 3 * X + 2` in `ℤ[X]` associated with the Mersenne
recurrence `M_{n + 2} = 3 * M_{n + 1} - 2 * M_n`. -/
noncomputable def mersenneCharPoly : ℤ[X] :=
  Polynomial.X ^ 2 - 3 * Polynomial.X + 2

/-- Unfolding identity for `mersenneCharPoly`. -/
theorem mersenneCharPoly_def :
    mersenneCharPoly = Polynomial.X ^ 2 - 3 * Polynomial.X + 2 :=
  rfl

/-- The characteristic polynomial `(LinearRecurrence.orderTwo (3 : ℤ) 2).charPoly` equals
`mersenneCharPoly`. -/
theorem charPoly_orderTwo_eq_mersenneCharPoly :
    (LinearRecurrence.orderTwo (3 : ℤ) 2).charPoly = mersenneCharPoly := by
  rw [LinearRecurrence.charPoly_orderTwo, mersenneCharPoly_def]
  simp

/-- Pointwise evaluation formula `mersenneCharPoly.eval r = r ^ 2 - 3 * r + 2` over `ℤ`. -/
@[simp, grind =]
theorem mersenneCharPoly_eval (r : ℤ) :
    mersenneCharPoly.eval r = r ^ 2 - 3 * r + 2 := by
  simp [mersenneCharPoly_def]

/-- `2` is a root of `mersenneCharPoly`. -/
theorem mersenneCharPoly_eval_two : mersenneCharPoly.eval 2 = 0 := by
  simp

/-- `1` is a root of `mersenneCharPoly`. -/
theorem mersenneCharPoly_eval_one : mersenneCharPoly.eval 1 = 0 := by
  simp

/-- Complete root characterization of `mersenneCharPoly` over `ℤ`: its roots are precisely `2`
and `1`. -/
theorem mersenneCharPoly_eval_eq_zero_iff (r : ℤ) :
    mersenneCharPoly.eval r = 0 ↔ r = 2 ∨ r = 1 := by
  rw [mersenneCharPoly_eval]
  have hfac : r ^ 2 - 3 * r + 2 = (r - 2) * (r - 1) := by ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]

/-- Discrepancy witness for the literal expression `\lambda ^ 2 - 3 * \lambda + 2 * \lambda`:
evaluating at `\lambda = 2` gives `2 ≠ 0`, so `2` is not a root of the unedited polynomial. -/
theorem mersenneCharPoly_typo_not_root_two :
    ((2 : ℤ) ^ 2 - 3 * 2 + 2 * 2) ≠ 0 := by
  decide

/-- Binet formula `M_n = 2 ^ n - 1 ^ n` expressing `mersenneSeq` in terms of the characteristic
roots `\lambda_1 = 2` and `\lambda_2 = 1`. -/
theorem mersenneSeq_binet (n : ℕ) :
    mersenneSeq n = (2 : ℤ) ^ n - (1 : ℤ) ^ n := by
  rw [mersenneSeq_eq_two_pow_sub_one, one_pow]

/-- Cassini's identity for the classical Mersenne sequence: for `1 ≤ n`,
`M_n ^ 2 - M_{n + 1} * M_{n - 1} = 2 ^ (n - 1)`. -/
theorem mersenneSeq_cassini {n : ℕ} (hn : 1 ≤ n) :
    mersenneSeq n ^ 2 - mersenneSeq (n + 1) * mersenneSeq (n - 1) = (2 : ℤ) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [Nat.add_sub_cancel, mersenneSeq_eq_lucasU]
  exact LinearRecurrence.lucasU_sq_sub_mul (3 : ℤ) 2 m

/-- Formal power series generating function `∑_{i ≥ 0} M_i X ^ i` of `mersenneSeq` in
`PowerSeries ℚ`. -/
noncomputable def mersennePowerSeries : PowerSeries ℚ :=
  PowerSeries.mk fun i ↦ (mersenneSeq i : ℚ)

/-- Unfolding identity for `mersennePowerSeries`. -/
theorem mersennePowerSeries_def :
    mersennePowerSeries = PowerSeries.mk fun i ↦ (mersenneSeq i : ℚ) :=
  rfl

/-- Coefficient extraction for `mersennePowerSeries`. -/
@[simp, grind =]
theorem coeff_mersennePowerSeries (i : ℕ) :
    PowerSeries.coeff i mersennePowerSeries = (mersenneSeq i : ℚ) :=
  PowerSeries.coeff_mk i _

/-- Constant coefficient `M_0 = 0` of `mersennePowerSeries`. -/
@[simp, grind =]
theorem constantCoeff_mersennePowerSeries :
    PowerSeries.constantCoeff mersennePowerSeries = 0 := by
  simp [mersennePowerSeries_def]

/-- Rational formal power series identity
`(1 - 3 * X + 2 * X ^ 2) * mersennePowerSeries = X` in `PowerSeries ℚ`. -/
theorem mul_mersennePowerSeries :
    (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * mersennePowerSeries = PowerSeries.X := by
  ext n
  cases n with
  | zero =>
    simp
  | succ n =>
    cases n with
    | zero =>
      simp [sub_mul, add_mul, sq, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_X_mul,
        show (3 : PowerSeries ℚ) = PowerSeries.C 3 from rfl,
        show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl]
    | succ m =>
      have hX2 :
          PowerSeries.coeff (m + 2) (PowerSeries.X ^ 2 * mersennePowerSeries) =
            (mersenneSeq m : ℚ) := by
        rw [sq, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
          coeff_mersennePowerSeries]
      have hX1 :
          PowerSeries.coeff (m + 2) (PowerSeries.X * mersennePowerSeries) =
            (mersenneSeq (m + 1) : ℚ) := by
        rw [PowerSeries.coeff_succ_X_mul, coeff_mersennePowerSeries]
      have hrec :
          (mersenneSeq (m + 2) : ℚ) - 3 * (mersenneSeq (m + 1) : ℚ) + 2 * (mersenneSeq m : ℚ) =
            0 := by
        have h := congrArg (Int.cast (R := ℚ)) (mersenneSeq_add_two m)
        push_cast at h
        linarith
      have hm : m + 1 + 1 ≠ 1 := by omega
      simp only [sub_mul, add_mul, one_mul, map_add, map_sub, mul_assoc,
        show (3 : PowerSeries ℚ) = PowerSeries.C 3 from rfl,
        show (2 : PowerSeries ℚ) = PowerSeries.C 2 from rfl,
        PowerSeries.coeff_C_mul, coeff_mersennePowerSeries, hX1, hX2, PowerSeries.coeff_X, hm,
        ↓reduceIte]
      exact hrec

/-- The denominator `1 - 3 * X + 2 * X ^ 2` is a unit in `PowerSeries ℚ`. -/
theorem isUnit_mersenneDenomPowerSeries :
    IsUnit (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℚ) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

/-- Explicit formal power series quotient identity expressing `mersennePowerSeries` as `X` times
the inverse of `1 - 3 * X + 2 * X ^ 2`. -/
theorem mersennePowerSeries_eq_X_mul_inv :
    mersennePowerSeries =
      (PowerSeries.X : PowerSeries ℚ) *
        ((isUnit_mersenneDenomPowerSeries.unit⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ) := by
  let u : (PowerSeries ℚ)ˣ := isUnit_mersenneDenomPowerSeries.unit
  let v : PowerSeries ℚ := ((u⁻¹ : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)
  have hinv : (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℚ) * v = 1 := by
    have h : (u : PowerSeries ℚ) * v = 1 := Units.mul_inv u
    rwa [IsUnit.unit_spec] at h
  calc
    mersennePowerSeries
      = 1 * mersennePowerSeries := (one_mul _).symm
    _ = ((1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℚ) * v) *
          mersennePowerSeries := by rw [hinv]
    _ = ((1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 : PowerSeries ℚ) *
          mersennePowerSeries) * v := by ring
    _ = (PowerSeries.X : PowerSeries ℚ) * v := by rw [mul_mersennePowerSeries]

/-- For `x : ℝ` with `|x| < 1 / 2`, the denominator `1 - 3 * x + 2 * x ^ 2` is nonzero. -/
theorem mersenneDenom_ne_zero_real {x : ℝ} (hx : |x| < (1 / 2 : ℝ)) :
    1 - 3 * x + 2 * x ^ 2 ≠ 0 := by
  have hfac : 1 - 3 * x + 2 * x ^ 2 = (1 - x) * (1 - 2 * x) := by ring
  rw [hfac]
  have hlt := abs_lt.mp hx
  have hpos : 0 < (1 - x) * (1 - 2 * x) := mul_pos (by linarith) (by linarith)
  exact ne_of_gt hpos

/-- For `x : ℝ` with `|x| < 1 / 2`, the power series `∑ M_i * x ^ i` is summable. -/
theorem summable_mersenneSeq_mul_pow_real {x : ℝ} (hx : |x| < (1 / 2 : ℝ)) :
    Summable (fun i : ℕ ↦ (mersenneSeq i : ℝ) * x ^ i) := by
  have h2x : ‖(2 * x : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hx1 : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs]
    linarith
  have hsub :
      (fun i : ℕ ↦ (mersenneSeq i : ℝ) * x ^ i) = fun i : ℕ ↦ (2 * x) ^ i - x ^ i := by
    ext i
    rw [cast_mersenneSeq, sub_mul, one_mul, mul_pow]
  rw [hsub]
  exact (summable_geometric_of_norm_lt_one h2x).sub (summable_geometric_of_norm_lt_one hx1)

/-- Analytic generating function over `ℝ`: for `|x| < 1 / 2`, the series `∑_{i ≥ 0} M_i * x ^ i`
has sum `x / (1 - 3 * x + 2 * x ^ 2)`. -/
theorem hasSum_mersenneSeq_mul_pow_real {x : ℝ} (hx : |x| < (1 / 2 : ℝ)) :
    HasSum (fun i : ℕ ↦ (mersenneSeq i : ℝ) * x ^ i) (x / (1 - 3 * x + 2 * x ^ 2)) := by
  have hsum := (summable_mersenneSeq_mul_pow_real hx).hasSum
  have hrec (r : ℕ) :
      (mersenneSeq (r + 2) : ℝ) * x ^ (r + 2) =
        (3 * x) * ((mersenneSeq (r + 1) : ℝ) * x ^ (r + 1)) -
          (2 * x ^ 2) * ((mersenneSeq r : ℝ) * x ^ r) := by
    have hm := congrArg (Int.cast (R := ℝ)) (mersenneSeq_add_two r)
    push_cast at hm
    rw [hm]
    ring
  have hlin := hsum.one_sub_add_mul_eq_of_linearRec₂ (D := 3 * x) (S := 2 * x ^ 2) hrec
  simp only [mersenneSeq_zero, Int.cast_zero, zero_mul, mersenneSeq_one, Int.cast_one, pow_one,
    one_mul, mul_zero, sub_zero, zero_add] at hlin
  have hdenom := mersenneDenom_ne_zero_real hx
  have hval : (∑' i : ℕ, (mersenneSeq i : ℝ) * x ^ i) = x / (1 - 3 * x + 2 * x ^ 2) := by
    rw [eq_div_iff hdenom, mul_comm]
    exact hlin
  rwa [hval] at hsum

/-- Topological sum formula `∑' i, M_i * x ^ i = x / (1 - 3 * x + 2 * x ^ 2)` over `ℝ` for
`|x| < 1 / 2`. -/
theorem tsum_mersenneSeq_mul_pow_real {x : ℝ} (hx : |x| < (1 / 2 : ℝ)) :
    (∑' i : ℕ, (mersenneSeq i : ℝ) * x ^ i) = x / (1 - 3 * x + 2 * x ^ 2) :=
  (hasSum_mersenneSeq_mul_pow_real hx).tsum_eq

/-- For `z : ℂ` with `‖z‖ < 1 / 2`, the denominator `1 - 3 * z + 2 * z ^ 2` is nonzero. -/
theorem mersenneDenom_ne_zero_complex {z : ℂ} (hz : ‖z‖ < (1 / 2 : ℝ)) :
    1 - 3 * z + 2 * z ^ 2 ≠ 0 := by
  have hfac : 1 - 3 * z + 2 * z ^ 2 = (1 - z) * (1 - 2 * z) := by ring
  rw [hfac, mul_ne_zero_iff]
  refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
  · have hz1 : z = 1 := by linear_combination -h1
    rw [hz1, norm_one] at hz
    linarith
  · have hz2 : (2 : ℂ) * z = 1 := by linear_combination -h2
    have hnorm := congrArg norm hz2
    rw [norm_mul, Complex.norm_ofNat, norm_one] at hnorm
    linarith

/-- For `z : ℂ` with `‖z‖ < 1 / 2`, the power series `∑ M_i * z ^ i` is summable. -/
theorem summable_mersenneSeq_mul_pow_complex {z : ℂ} (hz : ‖z‖ < (1 / 2 : ℝ)) :
    Summable (fun i : ℕ ↦ (mersenneSeq i : ℂ) * z ^ i) := by
  have h2z : ‖(2 : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_ofNat]
    linarith
  have hz1 : ‖z‖ < 1 := by linarith
  have hsub :
      (fun i : ℕ ↦ (mersenneSeq i : ℂ) * z ^ i) = fun i : ℕ ↦ ((2 : ℂ) * z) ^ i - z ^ i := by
    ext i
    rw [cast_mersenneSeq, sub_mul, one_mul, mul_pow]
  rw [hsub]
  exact (summable_geometric_of_norm_lt_one h2z).sub (summable_geometric_of_norm_lt_one hz1)

/-- Analytic generating function over `ℂ`: for `‖z‖ < 1 / 2`, the series `∑_{i ≥ 0} M_i * z ^ i`
has sum `z / (1 - 3 * z + 2 * z ^ 2)`. -/
theorem hasSum_mersenneSeq_mul_pow_complex {z : ℂ} (hz : ‖z‖ < (1 / 2 : ℝ)) :
    HasSum (fun i : ℕ ↦ (mersenneSeq i : ℂ) * z ^ i) (z / (1 - 3 * z + 2 * z ^ 2)) := by
  have hsum := (summable_mersenneSeq_mul_pow_complex hz).hasSum
  have hrec (r : ℕ) :
      (mersenneSeq (r + 2) : ℂ) * z ^ (r + 2) =
        (3 * z) * ((mersenneSeq (r + 1) : ℂ) * z ^ (r + 1)) -
          (2 * z ^ 2) * ((mersenneSeq r : ℂ) * z ^ r) := by
    have hm := congrArg (Int.cast (R := ℂ)) (mersenneSeq_add_two r)
    push_cast at hm
    rw [hm]
    ring
  have hlin := hsum.one_sub_add_mul_eq_of_linearRec₂ (D := 3 * z) (S := 2 * z ^ 2) hrec
  simp only [mersenneSeq_zero, Int.cast_zero, zero_mul, mersenneSeq_one, Int.cast_one, pow_one,
    one_mul, mul_zero, sub_zero, zero_add] at hlin
  have hdenom := mersenneDenom_ne_zero_complex hz
  have hval : (∑' i : ℕ, (mersenneSeq i : ℂ) * z ^ i) = z / (1 - 3 * z + 2 * z ^ 2) := by
    rw [eq_div_iff hdenom, mul_comm]
    exact hlin
  rwa [hval] at hsum

/-- Topological sum formula `∑' i, M_i * z ^ i = z / (1 - 3 * z + 2 * z ^ 2)` over `ℂ` for
`‖z‖ < 1 / 2`. -/
theorem tsum_mersenneSeq_mul_pow_complex {z : ℂ} (hz : ‖z‖ < (1 / 2 : ℝ)) :
    (∑' i : ℕ, (mersenneSeq i : ℂ) * z ^ i) = z / (1 - 3 * z + 2 * z ^ 2) :=
  (hasSum_mersenneSeq_mul_pow_complex hz).tsum_eq

/-! ### Section 2.1: Generalized `k`-Mersenne numbers and their identities -/

private theorem div_eq_of_eq_mul_add {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k) :
    n / k = s := by
  have hk : 0 < k := Nat.zero_lt_of_lt hr
  rw [hn, add_comm, Nat.add_mul_div_right r s hk, Nat.div_eq_of_lt hr, zero_add]

private theorem mod_eq_of_eq_mul_add {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k) :
    n % k = r := by
  rw [hn, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- Existence and uniqueness of the Euclidean division decomposition `n = s * k + r` with `r < k`
for every `0 < k` and `n : ℕ`. -/
theorem existsUnique_mersenne_div_mod {k : ℕ} (hk : 0 < k) (n : ℕ) :
    ∃! sr : ℕ × ℕ, n = sr.1 * k + sr.2 ∧ sr.2 < k := by
  refine ⟨(n / k, n % k), ⟨?_, Nat.mod_lt n hk⟩, ?_⟩
  · have h := Nat.div_add_mod n k
    rw [mul_comm] at h
    exact h.symm
  · rintro ⟨s, r⟩ ⟨hn, hr⟩
    ext
    · exact (div_eq_of_eq_mul_add hn hr).symm
    · exact (mod_eq_of_eq_mul_add hn hr).symm

/-- Generalized `k`-Mersenne numbers `M_n^{(k)}`, defined via the Euclidean quotient `s = n / k`
and remainder `r = n % k` by `(2 ^ s - 1 ^ s) ^ (k - r) * (2 ^ (s + 1) - 1 ^ (s + 1)) ^ r`. -/
def genMersenne (k n : ℕ) : ℤ :=
  ((2 : ℤ) ^ (n / k) - 1 ^ (n / k)) ^ (k - n % k) *
    ((2 : ℤ) ^ (n / k + 1) - 1 ^ (n / k + 1)) ^ (n % k)

/-- Unfolding identity for `genMersenne`. -/
theorem genMersenne_def (k n : ℕ) :
    genMersenne k n =
      ((2 : ℤ) ^ (n / k) - 1 ^ (n / k)) ^ (k - n % k) *
        ((2 : ℤ) ^ (n / k + 1) - 1 ^ (n / k + 1)) ^ (n % k) :=
  rfl

/-- Representation of `genMersenne k n` in terms of `mersenneSeq` at quotient `n / k` and
remainder `n % k`. -/
theorem genMersenne_eq_div_mod (k n : ℕ) :
    genMersenne k n = mersenneSeq (n / k) ^ (k - n % k) * mersenneSeq (n / k + 1) ^ (n % k) := by
  rw [genMersenne_def, ← mersenneSeq_binet (n / k), ← mersenneSeq_binet (n / k + 1)]

/-- Fundamental relation `M_n^{(k)} = M_s ^ (k - r) * M_{s + 1} ^ r` whenever `n = s * k + r`
with `r < k`. -/
theorem genMersenne_eq_mersenneSeq_pow {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k) :
    genMersenne k n = mersenneSeq s ^ (k - r) * mersenneSeq (s + 1) ^ r := by
  rw [genMersenne_eq_div_mod, div_eq_of_eq_mul_add hn hr, mod_eq_of_eq_mul_add hn hr]

/-- At `k = 1`, the generalized `1`-Mersenne sequence coincides with the classical Mersenne
sequence `mersenneSeq`. -/
@[simp, grind =]
theorem genMersenne_one (n : ℕ) : genMersenne 1 n = mersenneSeq n := by
  rw [genMersenne_eq_mersenneSeq_pow (s := n) (r := 0) (by simp) Nat.one_pos]
  simp

/-- Verification of all 30 values of `genMersenne k n` for `k ∈ {1, 2, 3, 4, 5}` and
`n ∈ {0, 1, 2, 3, 4, 5}`. -/
theorem genMersenne_table_one :
    (genMersenne 1 0 = 0 ∧ genMersenne 2 0 = 0 ∧ genMersenne 3 0 = 0 ∧
      genMersenne 4 0 = 0 ∧ genMersenne 5 0 = 0) ∧
    (genMersenne 1 1 = 1 ∧ genMersenne 2 1 = 0 ∧ genMersenne 3 1 = 0 ∧
      genMersenne 4 1 = 0 ∧ genMersenne 5 1 = 0) ∧
    (genMersenne 1 2 = 3 ∧ genMersenne 2 2 = 1 ∧ genMersenne 3 2 = 0 ∧
      genMersenne 4 2 = 0 ∧ genMersenne 5 2 = 0) ∧
    (genMersenne 1 3 = 7 ∧ genMersenne 2 3 = 3 ∧ genMersenne 3 3 = 1 ∧
      genMersenne 4 3 = 0 ∧ genMersenne 5 3 = 0) ∧
    (genMersenne 1 4 = 15 ∧ genMersenne 2 4 = 9 ∧ genMersenne 3 4 = 3 ∧
      genMersenne 4 4 = 1 ∧ genMersenne 5 4 = 0) ∧
    (genMersenne 1 5 = 31 ∧ genMersenne 2 5 = 21 ∧ genMersenne 3 5 = 9 ∧
      genMersenne 4 5 = 3 ∧ genMersenne 5 5 = 1) := by
  decide

/-- Along multiples `s * k`, the generalized `k`-Mersenne number equals the `k`-th power `M_s ^ k`
of the `s`-th Mersenne number. -/
theorem genMersenne_mul (k s : ℕ) : genMersenne k (s * k) = mersenneSeq s ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [genMersenne_eq_div_mod]
  · rw [genMersenne_eq_mersenneSeq_pow (s := s) (r := 0) (by simp) (Nat.pos_of_ne_zero hk)]
    simp

/-- Commuted-index multiple formula `M_{k * s}^{(k)} = M_s ^ k`. -/
theorem genMersenne_mul' (k s : ℕ) : genMersenne k (k * s) = mersenneSeq s ^ k := by
  rw [mul_comm, genMersenne_mul]

/-- Step-across-multiple recurrence
`M_{s * n + 1}^{(s)} = 3 * M_{s * n}^{(s)} - 2 * M_{s * n - 1}^{(s)}` for `1 ≤ n` and `1 ≤ s`. -/
theorem genMersenne_mul_add_one {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    genMersenne s (s * n + 1) = 3 * genMersenne s (s * n) - 2 * genMersenne s (s * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [one_mul, genMersenne_one, Nat.add_sub_cancel]
    exact mersenneSeq_add_two m
  · have h1 :
        genMersenne s (s * (m + 1) + 1) =
          mersenneSeq (m + 1) ^ (s - 1) * mersenneSeq (m + 2) := by
      rw [genMersenne_eq_mersenneSeq_pow (s := m + 1) (r := 1) (by ring) hs2, pow_one]
    have h0 : genMersenne s (s * (m + 1)) = mersenneSeq (m + 1) ^ s :=
      genMersenne_mul' s (m + 1)
    have hm1 : s * (m + 1) - 1 = m * s + (s - 1) := by
      have hmul : s * (m + 1) = m * s + s := by ring
      omega
    have hprev :
        genMersenne s (s * (m + 1) - 1) = mersenneSeq m * mersenneSeq (m + 1) ^ (s - 1) := by
      rw [genMersenne_eq_mersenneSeq_pow hm1 (by omega)]
      have hsub : s - (s - 1) = 1 := by omega
      rw [hsub, pow_one]
    have hpow : mersenneSeq (m + 1) ^ s = mersenneSeq (m + 1) ^ (s - 1) * mersenneSeq (m + 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hs, pow_succ]
    rw [h1, h0, hprev, hpow, mersenneSeq_add_two m]
    ring

/-- Even-index `2`-Mersenne identity `M_{2 * n}^{(2)} = M_n ^ 2`. -/
theorem genMersenne_two_two_mul (n : ℕ) :
    genMersenne 2 (2 * n) = mersenneSeq n ^ 2 :=
  genMersenne_mul' 2 n

/-- Odd-index `2`-Mersenne identity `M_{2 * n + 1}^{(2)} = M_n * M_{n + 1}`. -/
theorem genMersenne_two_two_mul_add_one (n : ℕ) :
    genMersenne 2 (2 * n + 1) = mersenneSeq n * mersenneSeq (n + 1) := by
  rw [genMersenne_eq_mersenneSeq_pow (s := n) (r := 1) (by ring) (by decide)]
  simp

/-- Three-term relation `M_{2 * n + 1}^{(2)} = 3 * M_{2 * n}^{(2)} - 2 * M_{2 * n - 1}^{(2)}`
for `1 ≤ n`. -/
theorem genMersenne_two_two_mul_add_one_rec {n : ℕ} (hn : 1 ≤ n) :
    genMersenne 2 (2 * n + 1) = 3 * genMersenne 2 (2 * n) - 2 * genMersenne 2 (2 * n - 1) :=
  genMersenne_mul_add_one hn (by decide)

/-- Multiple-of-`3` identity `M_{3 * n}^{(3)} = M_n ^ 3` for `3`-Mersenne numbers. -/
theorem genMersenne_three_three_mul (n : ℕ) :
    genMersenne 3 (3 * n) = mersenneSeq n ^ 3 :=
  genMersenne_mul' 3 n

/-- Remainder-`1` identity `M_{3 * n + 1}^{(3)} = M_n ^ 2 * M_{n + 1}` for `3`-Mersenne numbers. -/
theorem genMersenne_three_three_mul_add_one (n : ℕ) :
    genMersenne 3 (3 * n + 1) = mersenneSeq n ^ 2 * mersenneSeq (n + 1) := by
  rw [genMersenne_eq_mersenneSeq_pow (s := n) (r := 1) (by ring) (by decide)]
  simp

/-- Three-term relation `M_{3 * n + 1}^{(3)} = 3 * M_{3 * n}^{(3)} - 2 * M_{3 * n - 1}^{(3)}`
for `1 ≤ n`. -/
theorem genMersenne_three_three_mul_add_one_rec {n : ℕ} (hn : 1 ≤ n) :
    genMersenne 3 (3 * n + 1) = 3 * genMersenne 3 (3 * n) - 2 * genMersenne 3 (3 * n - 1) :=
  genMersenne_mul_add_one hn (by decide)

/-- Remainder-`2` identity `M_{3 * n + 2}^{(3)} = M_n * M_{n + 1} ^ 2` for `3`-Mersenne numbers. -/
theorem genMersenne_three_three_mul_add_two (n : ℕ) :
    genMersenne 3 (3 * n + 2) = mersenneSeq n * mersenneSeq (n + 1) ^ 2 := by
  rw [genMersenne_eq_mersenneSeq_pow (s := n) (r := 2) (by ring) (by decide)]
  simp

/-- Consecutive `k`-th power difference `M_{s + 1} ^ k - M_s ^ k` expressed as the generalized
`k`-Mersenne difference `M_{s * k + k}^{(k)} - M_{s * k}^{(k)}`. -/
theorem mersenneSeq_succ_pow_sub_pow (k s : ℕ) :
    mersenneSeq (s + 1) ^ k - mersenneSeq s ^ k =
      genMersenne k (s * k + k) - genMersenne k (s * k) := by
  have hadd : s * k + k = (s + 1) * k := by ring
  rw [hadd, genMersenne_mul, genMersenne_mul]

/-- Shifted Cassini identity for `2`-Mersenne numbers: for `1 < n + m`,
`M_{2 * (n + m - 1)}^{(2)} - M_{n + m} * M_{n + m - 2} = 2 ^ (n + m - 2)`. -/
theorem genMersenne_two_sub_mul {n m : ℕ} (hnm : 1 < n + m) :
    genMersenne 2 (2 * (n + m - 1)) - mersenneSeq (n + m) * mersenneSeq (n + m - 2) =
      (2 : ℤ) ^ (n + m - 2) := by
  obtain ⟨t, ht⟩ : ∃ t, n + m = t + 2 := ⟨n + m - 2, by omega⟩
  rw [ht]
  simp only [Nat.add_sub_cancel, show t + 2 - 1 = t + 1 by omega, genMersenne_two_two_mul]
  simpa using mersenneSeq_cassini (n := t + 1) (by omega)

private theorem genMersenne_cassini_of_lt {n k a : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : a < k) :
    genMersenne k (n * k + a) * genMersenne k (n * k + a - 2) -
        genMersenne k (n * k + a - 1) ^ 2 =
      if a = 1 then -((2 : ℤ) ^ (n - 1) * mersenneSeq n ^ (2 * k - 2)) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  rcases a with _ | _ | b
  · simp only [add_zero]
    have h0 : genMersenne k ((m + 1) * k) = mersenneSeq (m + 1) ^ k :=
      genMersenne_mul k (m + 1)
    have h2 : (m + 1) * k - 2 = m * k + (k - 2) := by
      have hmul : (m + 1) * k = m * k + k := by ring
      omega
    have h1 : (m + 1) * k - 1 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := by ring
      omega
    rw [h0, genMersenne_eq_mersenneSeq_pow h2 (by omega),
      genMersenne_eq_mersenneSeq_pow h1 (by omega)]
    have hk2 : k - (k - 2) = 2 := by omega
    have hk1 : k - (k - 1) = 1 := by omega
    rw [hk2, hk1]
    have hpow : mersenneSeq (m + 1) ^ k * (mersenneSeq m ^ 2 * mersenneSeq (m + 1) ^ (k - 2)) =
        (mersenneSeq m ^ 1 * mersenneSeq (m + 1) ^ (k - 1)) ^ 2 := by
      calc
        mersenneSeq (m + 1) ^ k * (mersenneSeq m ^ 2 * mersenneSeq (m + 1) ^ (k - 2))
          = mersenneSeq m ^ 2 * mersenneSeq (m + 1) ^ (k + (k - 2)) := by
              rw [pow_add]
              ring
        _ = mersenneSeq m ^ 2 * mersenneSeq (m + 1) ^ ((k - 1) + (k - 1)) := by
              congr 2
              omega
        _ = (mersenneSeq m ^ 1 * mersenneSeq (m + 1) ^ (k - 1)) ^ 2 := by
              rw [pow_add]
              ring
    rw [hpow, sub_self]
    simp
  · simp only [↓reduceIte, Nat.add_sub_cancel]
    have ha1 :
        genMersenne k ((m + 1) * k + 1) =
          mersenneSeq (m + 1) ^ (k - 1) * mersenneSeq (m + 2) := by
      rw [genMersenne_eq_mersenneSeq_pow (s := m + 1) (r := 1) rfl hk, pow_one]
    have hm1 : (m + 1) * k + 1 - 2 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := by ring
      omega
    have ha_prev : genMersenne k ((m + 1) * k + 1 - 2) =
        mersenneSeq m * mersenneSeq (m + 1) ^ (k - 1) := by
      rw [genMersenne_eq_mersenneSeq_pow hm1 (by omega)]
      have hk1 : k - (k - 1) = 1 := by omega
      rw [hk1, pow_one]
    have ha0 : genMersenne k ((m + 1) * k) = mersenneSeq (m + 1) ^ k :=
      genMersenne_mul k (m + 1)
    have hcass := mersenneSeq_cassini (n := m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hcass
    rw [ha1, ha_prev, ha0]
    have hpow1 : mersenneSeq (m + 1) ^ (k - 1) * mersenneSeq (m + 2) *
        (mersenneSeq m * mersenneSeq (m + 1) ^ (k - 1)) =
        mersenneSeq (m + 1) ^ (2 * k - 2) * (mersenneSeq (m + 2) * mersenneSeq m) := by
      have hexp : (k - 1) + (k - 1) = 2 * k - 2 := by omega
      calc
        mersenneSeq (m + 1) ^ (k - 1) * mersenneSeq (m + 2) *
            (mersenneSeq m * mersenneSeq (m + 1) ^ (k - 1))
          = (mersenneSeq (m + 1) ^ (k - 1) * mersenneSeq (m + 1) ^ (k - 1)) *
              (mersenneSeq (m + 2) * mersenneSeq m) := by ring
        _ = mersenneSeq (m + 1) ^ (2 * k - 2) * (mersenneSeq (m + 2) * mersenneSeq m) := by
              rw [← pow_add, hexp]
    have hpow2 : (mersenneSeq (m + 1) ^ k) ^ 2 =
        mersenneSeq (m + 1) ^ (2 * k - 2) * mersenneSeq (m + 1) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    rw [hpow1, hpow2]
    calc
      mersenneSeq (m + 1) ^ (2 * k - 2) * (mersenneSeq (m + 2) * mersenneSeq m) -
          mersenneSeq (m + 1) ^ (2 * k - 2) * mersenneSeq (m + 1) ^ 2
        = -(mersenneSeq (m + 1) ^ (2 * k - 2) *
            (mersenneSeq (m + 1) ^ 2 - mersenneSeq (m + 2) * mersenneSeq m)) := by ring
      _ = -((2 : ℤ) ^ m * mersenneSeq (m + 1) ^ (2 * k - 2)) := by
            rw [hcass]
            ring
  · have hb1 : b + 2 ≠ 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hb1 h).elim]
    have hidx2 : (m + 1) * k + (b + 2) - 2 = (m + 1) * k + b := by omega
    have hidx1 : (m + 1) * k + (b + 2) - 1 = (m + 1) * k + (b + 1) := by omega
    rw [hidx2, hidx1,
      genMersenne_eq_mersenneSeq_pow (s := m + 1) (r := b + 2) rfl ha,
      genMersenne_eq_mersenneSeq_pow (s := m + 1) (r := b) rfl (by omega),
      genMersenne_eq_mersenneSeq_pow (s := m + 1) (r := b + 1) rfl (by omega)]
    have hexp1 : (k - (b + 2)) + (k - b) = 2 * (k - (b + 1)) := by omega
    have hexp2 : (b + 2) + b = 2 * (b + 1) := by omega
    calc
      mersenneSeq (m + 1) ^ (k - (b + 2)) * mersenneSeq (m + 2) ^ (b + 2) *
          (mersenneSeq (m + 1) ^ (k - b) * mersenneSeq (m + 2) ^ b) -
          (mersenneSeq (m + 1) ^ (k - (b + 1)) * mersenneSeq (m + 2) ^ (b + 1)) ^ 2
        = (mersenneSeq (m + 1) ^ (k - (b + 2)) * mersenneSeq (m + 1) ^ (k - b)) *
            (mersenneSeq (m + 2) ^ (b + 2) * mersenneSeq (m + 2) ^ b) -
            mersenneSeq (m + 1) ^ (2 * (k - (b + 1))) * mersenneSeq (m + 2) ^ (2 * (b + 1)) := by
              rw [mul_pow, ← pow_mul, ← pow_mul]
              ring
      _ = 0 := by
            rw [← pow_add, ← pow_add, hexp1, hexp2, sub_self]

/-- General periodic Cassini identity for `k`-Mersenne numbers (`2 ≤ n`, `2 ≤ k`, arbitrary `a`):
`M_{n * k + a}^{(k)} * M_{n * k + a - 2}^{(k)} - (M_{n * k + a - 1}^{(k)}) ^ 2` equals
`-2 ^ (n + a / k - 1) * M_{n + a / k} ^ (2 * k - 2)` when `a % k = 1`, and `0` otherwise. -/
theorem genMersenne_cassini_general {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (a : ℕ) :
    genMersenne k (n * k + a) * genMersenne k (n * k + a - 2) -
        genMersenne k (n * k + a - 1) ^ 2 =
      if a % k = 1 then -((2 : ℤ) ^ (n + a / k - 1) * mersenneSeq (n + a / k) ^ (2 * k - 2))
      else 0 := by
  have hk0 : 0 < k := by omega
  have hdiv : n * k + a = (n + a / k) * k + a % k := by
    have h := Nat.div_add_mod a k
    calc
      n * k + a = n * k + (k * (a / k) + a % k) := by rw [h]
      _ = (n + a / k) * k + a % k := by ring
  rw [hdiv]
  exact genMersenne_cassini_of_lt (hn.trans (Nat.le_add_right n (a / k))) hk (Nat.mod_lt a hk0)

/-- Cassini's identity for generalized `k`-Mersenne numbers in the remainder range `a ≤ k`
(`2 ≤ n`, `2 ≤ k`): the Cassini expression equals `-2 ^ (n - 1) * M_n ^ (2 * k - 2)` if `a = 1`
and `0` otherwise. -/
theorem genMersenne_cassini {n k a : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : a ≤ k) :
    genMersenne k (n * k + a) * genMersenne k (n * k + a - 2) -
        genMersenne k (n * k + a - 1) ^ 2 =
      if a = 1 then -((2 : ℤ) ^ (n - 1) * mersenneSeq n ^ (2 * k - 2)) else 0 := by
  rcases eq_or_lt_of_le ha with hka | hlt
  · subst hka
    rw [genMersenne_cassini_general hn hk a, Nat.mod_self]
    have ha1 : a ≠ 1 := by omega
    simp [ha1]
  · exact genMersenne_cassini_of_lt hn hk hlt

/-- Counterexample showing that the `a ≠ 1` branch of the generalized `k`-Mersenne Cassini
identity does not vanish without the remainder-range bound `a ≤ k`: at `n = 2`, `k = 2`, `a = 3`
(`a ≡ 1 (mod 2)`), the Cassini expression evaluates to `-196 ≠ 0`. -/
theorem genMersenne_cassini_unbounded_counterexample :
    (2 ≤ 2 ∧ 2 ≤ 2 ∧ (3 : ℕ) ≠ 1) ∧
      genMersenne 2 (2 * 2 + 3) * genMersenne 2 (2 * 2 + 3 - 2) -
        genMersenne 2 (2 * 2 + 3 - 1) ^ 2 ≠ 0 := by
  decide

/-- Explicit evaluation of the `n = 2`, `k = 2`, `a = 3` generalized `2`-Mersenne Cassini defect:
`M_7^{(2)} * M_5^{(2)} - (M_6^{(2)}) ^ 2 = -196`. -/
theorem genMersenne_cassini_unbounded_eval :
    genMersenne 2 (2 * 2 + 3) * genMersenne 2 (2 * 2 + 3 - 2) -
      genMersenne 2 (2 * 2 + 3 - 1) ^ 2 = -196 := by
  decide

end Papers.arxiv_2111_09592
