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
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Mersenne Polynomials and Generalized `k`-Mersenne Polynomials

This module formalizes Section 2.2 of Kumari, Tanti, and Prasad (`arXiv:2111.09592v1`) under
standard Lean axioms. Over any commutative ring `R`, we define the Mersenne polynomial sequence
`mersennePoly : ℕ → R[X]` via `M_0(X) = 0`, `M_1(X) = 1`, and
`M_{n + 2}(X) = 3 * X * M_{n + 1}(X) - 2 * M_n(X)`, identify it with the Lucas sequence
`LinearRecurrence.lucasU (3 * X) 2`, establish its complex characteristic roots and Binet
formulas (both division-free on all of `ℂ` and as a quotient away from the repeated-root locus
`9 * x ^ 2 - 8 = 0`), prove the polynomial Cassini identity, and develop the generalized
`k`-Mersenne polynomials `genMersennePoly k n` together with their Binet product evaluation,
explicit low-index table, recurrence relations, power-difference law, and generalized Cassini
identities.

## Main declarations

* `Papers.arxiv_2111_09592.mersennePoly`: the Mersenne polynomial sequence `M_n(X) ∈ R[X]`.
* `Papers.arxiv_2111_09592.map_mersennePoly`,
  `Papers.arxiv_2111_09592.isSolution_orderTwo_mersennePoly`,
  `Papers.arxiv_2111_09592.mersennePoly_eq_lucasU`,
  `Papers.arxiv_2111_09592.mersennePoly_eval_eq_lucasU`: ring-homomorphism functoriality and
  identification with `LinearRecurrence.orderTwo` and `LinearRecurrence.lucasU`.
* `Papers.arxiv_2111_09592.mersennePolyRoot1`,
  `Papers.arxiv_2111_09592.mersennePolyRoot2`: complex characteristic root functions
  `(3 * x ± (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2`.
* `Papers.arxiv_2111_09592.sub_mul_mersennePoly_eval`,
  `Papers.arxiv_2111_09592.sub_mul_mersennePoly_eval_complex`,
  `Papers.arxiv_2111_09592.mersennePoly_eval_binet`,
  `Papers.arxiv_2111_09592.mersennePoly_eval_binet_zpow`: universal division-free, complex
  division-free, and distinct-root quotient Binet formulas for `mersennePoly`.
* `Papers.arxiv_2111_09592.mersennePoly_cassini`: the Cassini identity
  `M_n(X)^2 - M_{n + 1}(X) * M_{n - 1}(X) = 2 ^ (n - 1)` for `1 ≤ n`.
* `Papers.arxiv_2111_09592.genMersennePoly`: the generalized `k`-Mersenne polynomials
  `M_n^{(k)}(X) = M_{n / k}(X) ^ (k - n % k) * M_{n / k + 1}(X) ^ (n % k)`.
* `Papers.arxiv_2111_09592.genMersennePoly_eq_mersennePoly_pow`,
  `Papers.arxiv_2111_09592.genMersennePoly_eval_binet`,
  `Papers.arxiv_2111_09592.genMersennePoly_one`: Euclidean-division factorization, complex
  Binet product evaluation, and `k = 1` specialization.
* `Papers.arxiv_2111_09592.genMersennePoly_mul`,
  `Papers.arxiv_2111_09592.genMersennePoly_mul_add_one`,
  `Papers.arxiv_2111_09592.mersennePoly_succ_pow_sub_pow`,
  `Papers.arxiv_2111_09592.genMersennePoly_cassini`,
  `Papers.arxiv_2111_09592.genMersennePoly_cassini_general`: multiple-index power identity,
  three-term step relation, consecutive `k`-th power difference, and Cassini identities for
  `genMersennePoly`.

## Source correspondence

* `MersenneSequence.tex` (`arXiv:2111.09592v1`, Section 2.2):
  * Definition 2.2, `` (`mersennePoly`, `mersennePoly_def`,
    `mersennePoly_zero`, `mersennePoly_one`, `mersennePoly_add_two`, `map_mersennePoly`,
    `isSolution_orderTwo_mersennePoly`, `mersennePoly_eq_lucasU`,
    `mersennePoly_eval_eq_lucasU`)
  * Eq. (2.5), `` (`mersennePolyRoot1`, `mersennePolyRoot2`,
    `mersennePolyRoot1_char_eq`, `mersennePolyRoot2_char_eq`,
    `mersennePoly_char_typo_counterexample`)
  * Theorem 2.5, `` (`sub_mul_mersennePoly_eval`, `mersennePoly_eval_eq_div`,
    `sub_mul_mersennePoly_eval_complex`, `mersennePoly_eval_binet`,
    `mersennePoly_eval_binet_zpow`)
  * Theorem 2.6, `` (`mersennePoly_cassini`)
  * Definition 2.3, `` (`genMersennePoly`, `genMersennePoly_def`,
    `map_genMersennePoly`, `genMersennePoly_eval_binet`)
  * Eq. (2.11), `` and `k = 1` specialization
    (`genMersennePoly_eq_mersennePoly_pow`, `genMersennePoly_one`)
  * Table 2, `` (`genMersennePoly_one_zero` through `genMersennePoly_five_five`)
  * Section 2.2 enumerated list 1--7 (`genMersennePoly_two_two_mul`,
    `genMersennePoly_two_two_mul_add_one`, `genMersennePoly_two_recurrence`,
    `genMersennePoly_three_three_mul`, `genMersennePoly_three_three_mul_add_one`,
    `genMersennePoly_three_recurrence`, `genMersennePoly_three_three_mul_add_two`,
    `genMersennePoly_two_recurrence_typo_counterexample`,
    `genMersennePoly_three_recurrence_typo_counterexample`)
  * Proposition 2, `` (`genMersennePoly_mul`, `genMersennePoly_mul_right`)
  * Theorem 2.7 (`genMersennePoly_mul_add_one`)
  * Theorem 2.8 (`mersennePoly_succ_pow_sub_pow`)
  * Theorem 2.9 (`genMersennePoly_cassini`, `genMersennePoly_cassini_general`,
    `genMersennePoly_cassini_unbounded_counterexample`)

## Formalization Notes

* Eq. (2.5) (``, line 223 of `MersenneSequence.tex` in `arXiv:2111.09592v1`)
  writes `\lambda^2 - 3x\lambda + 2\lambda = 0` rather than `\lambda^2 - 3x\lambda + 2 = 0`.
  Evaluating the root formula `\lambda_1(x)` from line 230 at `x = 1` gives `\lambda_1(1) = 2`,
  for which `2^2 - 3(1)(2) + 2(2) = 2 ≠ 0` (`mersennePoly_char_typo_counterexample`). The
  characteristic equation `\lambda^2 - 3x\lambda + 2 = 0` matching the recurrence is proved in
  `mersennePolyRoot1_char_eq` and `mersennePolyRoot2_char_eq`.
* Items 3 and 6 of the Section 2.2 enumerated list (lines 332 and 335) omit the factor `x` on
  the middle term, writing `M_{2n+1}^{(2)}(x) = 3 M_{2n}^{(2)}(x) - 2 M_{2n-1}^{(2)}(x)` and
  `M_{3n+1}^{(3)}(x) = 3 M_{3n}^{(3)}(x) - 2 M_{3n-1}^{(3)}(x)` (whereas Theorem 2.7 on line
  347 includes `3x`). At `n = 1` both left-hand sides equal `3X` while both `X`-omitted
  right-hand sides equal `3` (`genMersennePoly_two_recurrence_typo_counterexample`,
  `genMersennePoly_three_recurrence_typo_counterexample`). The identities with `3 * X` hold for
  all `1 ≤ n` (`genMersennePoly_two_recurrence`, `genMersennePoly_three_recurrence`).
* Theorem 2.9 (lines 380--387) states that
  `M_{nk+a}^{(k)}(x) M_{nk+a-2}^{(k)}(x) - (M_{nk+a-1}^{(k)}(x))^2 = 0` for all `a ≠ 1` without
  bounding `a` to a single `k`-block `a ≤ k`. Because `nk + (q k + 1) = (n + q) k + 1`, the
  expression is nonzero whenever `a ≡ 1 (mod k)` (`n = 2, k = 2, a = 3` gives `-4 (9X^2 - 2)^2 ≠ 0`
  in `genMersennePoly_cassini_unbounded_counterexample`). `genMersennePoly_cassini` proves the
  stated two-branch formula for `a ≤ k`, and `genMersennePoly_cassini_general` gives the exact
  periodic identity for arbitrary `a : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2111_09592

open scoped Polynomial

/-! ### Mersenne polynomials -/

section MersennePoly

variable {R : Type*} [CommRing R]

/-- The Mersenne polynomial sequence `M_n(X) ∈ R[X]` over a commutative ring `R`, defined by
`M_0(X) = 0`, `M_1(X) = 1`, and `M_{n + 2}(X) = 3 * X * M_{n + 1}(X) - 2 * M_n(X)`. -/
noncomputable def mersennePoly : ℕ → R[X]
  | 0 => 0
  | 1 => 1
  | n + 2 => 3 * Polynomial.X * mersennePoly (n + 1) - 2 * mersennePoly n

/-- Recursive unfolding equation for `mersennePoly`. -/
theorem mersennePoly_def (n : ℕ) :
    (mersennePoly n : R[X]) = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => 3 * Polynomial.X * mersennePoly (n + 1) - 2 * mersennePoly n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem mersennePoly_zero : (mersennePoly 0 : R[X]) = 0 :=
  rfl

@[simp, grind =]
theorem mersennePoly_one : (mersennePoly 1 : R[X]) = 1 :=
  rfl

@[simp, grind =]
theorem mersennePoly_add_two (n : ℕ) :
    (mersennePoly (n + 2) : R[X]) =
      3 * Polynomial.X * mersennePoly (n + 1) - 2 * mersennePoly n :=
  rfl

/-- Explicit polynomial expansion `M_2(X) = 3X`. -/
theorem mersennePoly_two : (mersennePoly 2 : R[X]) = 3 * Polynomial.X := by
  simp

/-- Explicit polynomial expansion `M_3(X) = 9X^2 - 2`. -/
theorem mersennePoly_three : (mersennePoly 3 : R[X]) = 9 * Polynomial.X ^ 2 - 2 := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, mersennePoly_add_two, mersennePoly_two, mersennePoly_one]
  ring

/-- Explicit polynomial expansion `M_4(X) = 27X^3 - 12X`. -/
theorem mersennePoly_four :
    (mersennePoly 4 : R[X]) = 27 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
  rw [show (4 : ℕ) = 2 + 2 from rfl, mersennePoly_add_two, mersennePoly_three, mersennePoly_two]
  ring

/-- Explicit polynomial expansion `M_5(X) = 81X^4 - 54X^2 + 4`. -/
theorem mersennePoly_five :
    (mersennePoly 5 : R[X]) = 81 * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 2 + 4 := by
  rw [show (5 : ℕ) = 3 + 2 from rfl, mersennePoly_add_two, mersennePoly_four, mersennePoly_three]
  ring

/-- Mapping coefficients of `mersennePoly n` along any ring homomorphism `f : R →+* S` yields
`mersennePoly n` over `S`. -/
theorem map_mersennePoly {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ) :
    (mersennePoly n).map f = mersennePoly n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [mersennePoly_add_two, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_X, ih0, ih1]

/-- The sequence `mersennePoly` solves the second-order linear recurrence
`LinearRecurrence.orderTwo (3 * X) 2` in `R[X]`. -/
theorem isSolution_orderTwo_mersennePoly :
    (LinearRecurrence.orderTwo (3 * Polynomial.X : R[X]) 2).IsSolution mersennePoly :=
  (LinearRecurrence.isSolution_orderTwo_iff (3 * Polynomial.X : R[X]) 2).mpr mersennePoly_add_two

/-- Identification of `mersennePoly n` with the Lucas sequence of the first kind
`LinearRecurrence.lucasU (3 * X) 2 n` in `R[X]`. -/
theorem mersennePoly_eq_lucasU (n : ℕ) :
    (mersennePoly n : R[X]) = LinearRecurrence.lucasU (3 * Polynomial.X) 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 => rw [mersennePoly_add_two, LinearRecurrence.lucasU_add_two, ih0, ih1]

/-- Evaluating `mersennePoly n` at any `x : R` produces `LinearRecurrence.lucasU (3 * x) 2 n`. -/
theorem mersennePoly_eval_eq_lucasU (x : R) (n : ℕ) :
    (mersennePoly n).eval x = LinearRecurrence.lucasU (3 * x) 2 n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [mersennePoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, LinearRecurrence.lucasU_add_two, ih0, ih1]

/-- Evaluating `mersennePoly n` at `1` recovers the classical Mersenne expression `2 ^ n - 1`
in any commutative ring `R`. -/
theorem mersennePoly_eval_one (n : ℕ) :
    (mersennePoly n : R[X]).eval 1 = 2 ^ n - 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => norm_num
  | more n ih0 ih1 =>
    simp only [mersennePoly_add_two, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_ofNat, Polynomial.eval_X, ih0, ih1]
    ring

/-- **Universal division-free Binet formula for `mersennePoly`.** Over any commutative ring `R`,
if `r₁ + r₂ = 3 * x` and `r₁ * r₂ = 2`, then `(r₁ - r₂) * M_n(x) = r₁ ^ n - r₂ ^ n`. -/
theorem sub_mul_mersennePoly_eval {x r₁ r₂ : R}
    (hsum : r₁ + r₂ = 3 * x) (hmul : r₁ * r₂ = 2) (n : ℕ) :
    (r₁ - r₂) * (mersennePoly n).eval x = r₁ ^ n - r₂ ^ n := by
  rw [mersennePoly_eval_eq_lucasU, ← hsum, ← hmul, LinearRecurrence.sub_mul_lucasU_eq_sub_pow]

/-- **Cassini identity for `mersennePoly`.** Over any commutative ring `R` and any `1 ≤ n`,
`M_n(X)^2 - M_{n + 1}(X) * M_{n - 1}(X) = 2 ^ (n - 1)`. -/
theorem mersennePoly_cassini {n : ℕ} (hn : 1 ≤ n) :
    (mersennePoly n : R[X]) ^ 2 - mersennePoly (n + 1) * mersennePoly (n - 1) =
      (2 : R[X]) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa only [Nat.add_sub_cancel, mersennePoly_eq_lucasU] using
    LinearRecurrence.lucasU_sq_sub_mul (3 * Polynomial.X : R[X]) 2 m

end MersennePoly

section FieldBinet

variable {K : Type*} [Field K]

/-- **Field Binet formula for `mersennePoly`.** Over any field `K`, if `r₁ + r₂ = 3 * x`,
`r₁ * r₂ = 2`, and `r₁ ≠ r₂`, then `M_n(x) = (r₁ ^ n - r₂ ^ n) / (r₁ - r₂)`. -/
theorem mersennePoly_eval_eq_div {x r₁ r₂ : K}
    (hsum : r₁ + r₂ = 3 * x) (hmul : r₁ * r₂ = 2) (hne : r₁ ≠ r₂) (n : ℕ) :
    (mersennePoly n).eval x = (r₁ ^ n - r₂ ^ n) / (r₁ - r₂) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, sub_mul_mersennePoly_eval hsum hmul n]

end FieldBinet

/-! ### Complex characteristic roots and complex Binet formulas -/

/-- First complex characteristic root `(3 * x + (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2` associated
with the Mersenne polynomial recurrence at `x : ℂ`. -/
noncomputable def mersennePolyRoot1 (x : ℂ) : ℂ :=
  (3 * x + (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2

/-- Second complex characteristic root `(3 * x - (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2` associated
with the Mersenne polynomial recurrence at `x : ℂ`. -/
noncomputable def mersennePolyRoot2 (x : ℂ) : ℂ :=
  (3 * x - (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2

/-- Definitional formula for `mersennePolyRoot1`. -/
theorem mersennePolyRoot1_def (x : ℂ) :
    mersennePolyRoot1 x = (3 * x + (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2 :=
  rfl

/-- Definitional formula for `mersennePolyRoot2`. -/
theorem mersennePolyRoot2_def (x : ℂ) :
    mersennePolyRoot2 x = (3 * x - (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2 :=
  rfl

private theorem cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (by norm_num : (1 / 2 : ℂ) ≠ 0)]
    norm_num
  · rw [Complex.cpow_def_of_ne_zero hz, sq, ← Complex.exp_add]
    have hlog : Complex.log z * (1 / 2 : ℂ) + Complex.log z * (1 / 2 : ℂ) = Complex.log z := by
      ring
    rw [hlog, Complex.exp_log hz]

/-- Vieta sum relation `λ₁(x) + λ₂(x) = 3 * x` for all `x : ℂ`. -/
theorem mersennePolyRoot1_add_mersennePolyRoot2 (x : ℂ) :
    mersennePolyRoot1 x + mersennePolyRoot2 x = 3 * x := by
  rw [mersennePolyRoot1_def, mersennePolyRoot2_def]
  ring

/-- Vieta product relation `λ₁(x) * λ₂(x) = 2` for all `x : ℂ`. -/
theorem mersennePolyRoot1_mul_mersennePolyRoot2 (x : ℂ) :
    mersennePolyRoot1 x * mersennePolyRoot2 x = 2 := by
  rw [mersennePolyRoot1_def, mersennePolyRoot2_def]
  calc
    (3 * x + (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2 *
        ((3 * x - (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) / 2)
      = ((3 * x) ^ 2 - ((9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)) ^ 2) / 4 := by ring
    _ = ((3 * x) ^ 2 - (9 * x ^ 2 - 8)) / 4 := by rw [cpow_half_sq]
    _ = 2 := by ring

/-- Root difference formula `λ₁(x) - λ₂(x) = (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ)` for all `x : ℂ`. -/
theorem mersennePolyRoot1_sub_mersennePolyRoot2 (x : ℂ) :
    mersennePolyRoot1 x - mersennePolyRoot2 x = (9 * x ^ 2 - 8) ^ (1 / 2 : ℂ) := by
  rw [mersennePolyRoot1_def, mersennePolyRoot2_def]
  ring

/-- Squared root difference `(λ₁(x) - λ₂(x)) ^ 2 = 9 * x ^ 2 - 8` for all `x : ℂ`. -/
theorem mersennePolyRoot1_sub_mersennePolyRoot2_sq (x : ℂ) :
    (mersennePolyRoot1 x - mersennePolyRoot2 x) ^ 2 = 9 * x ^ 2 - 8 := by
  rw [mersennePolyRoot1_sub_mersennePolyRoot2, cpow_half_sq]

/-- The characteristic roots `mersennePolyRoot1 x` and `mersennePolyRoot2 x` are distinct if and
only if the discriminant `9 * x ^ 2 - 8` is nonzero. -/
theorem mersennePolyRoot1_ne_mersennePolyRoot2_iff (x : ℂ) :
    mersennePolyRoot1 x ≠ mersennePolyRoot2 x ↔ 9 * x ^ 2 - 8 ≠ 0 := by
  rw [← sub_ne_zero, ← mersennePolyRoot1_sub_mersennePolyRoot2_sq x]
  exact ⟨fun h ↦ pow_ne_zero 2 h, fun h h0 ↦ h (by rw [h0]; norm_num)⟩

/-- For every `x : ℂ`, the first characteristic root `mersennePolyRoot1 x` is nonzero. -/
theorem mersennePolyRoot1_ne_zero (x : ℂ) : mersennePolyRoot1 x ≠ 0 := by
  intro h
  have hmul := mersennePolyRoot1_mul_mersennePolyRoot2 x
  rw [h, zero_mul] at hmul
  norm_num at hmul

/-- For every `x : ℂ`, the second characteristic root `mersennePolyRoot2 x` is nonzero. -/
theorem mersennePolyRoot2_ne_zero (x : ℂ) : mersennePolyRoot2 x ≠ 0 := by
  intro h
  have hmul := mersennePolyRoot1_mul_mersennePolyRoot2 x
  rw [h, mul_zero] at hmul
  norm_num at hmul

/-- Negative-one integer power difference identity
`λ₁(x)⁻¹ - λ₂(x)⁻¹ = -(λ₁(x) - λ₂(x)) / 2` for all `x : ℂ`. -/
theorem mersennePolyRoot1_zpow_neg_one_sub (x : ℂ) :
    mersennePolyRoot1 x ^ (-1 : ℤ) - mersennePolyRoot2 x ^ (-1 : ℤ) =
      -(mersennePolyRoot1 x - mersennePolyRoot2 x) / 2 := by
  have h1 := mersennePolyRoot1_ne_zero x
  have h2 := mersennePolyRoot2_ne_zero x
  have hmul := mersennePolyRoot1_mul_mersennePolyRoot2 x
  rw [zpow_neg_one, zpow_neg_one, inv_sub_inv h1 h2, hmul]
  ring

/-- Quotient identity `(λ₁(x) ^ (-1 : ℤ) - λ₂(x) ^ (-1 : ℤ)) / (λ₁(x) - λ₂(x)) = -1 / 2`
away from the repeated-root locus `9 * x ^ 2 - 8 = 0`. -/
theorem mersennePolyRoot1_zpow_neg_one_sub_div {x : ℂ} (hx : 9 * x ^ 2 - 8 ≠ 0) :
    (mersennePolyRoot1 x ^ (-1 : ℤ) - mersennePolyRoot2 x ^ (-1 : ℤ)) /
        (mersennePolyRoot1 x - mersennePolyRoot2 x) = -1 / 2 := by
  have hne : mersennePolyRoot1 x - mersennePolyRoot2 x ≠ 0 :=
    sub_ne_zero.mpr ((mersennePolyRoot1_ne_mersennePolyRoot2_iff x).mpr hx)
  rw [mersennePolyRoot1_zpow_neg_one_sub]
  field_simp [hne]

/-- The first root `mersennePolyRoot1 x` satisfies the quadratic characteristic equation
`λ ^ 2 - 3 * x * λ + 2 = 0` for all `x : ℂ`. -/
theorem mersennePolyRoot1_char_eq (x : ℂ) :
    mersennePolyRoot1 x ^ 2 - 3 * x * mersennePolyRoot1 x + 2 = 0 := by
  rw [← mersennePolyRoot1_add_mersennePolyRoot2 x, ← mersennePolyRoot1_mul_mersennePolyRoot2 x]
  ring

/-- The second root `mersennePolyRoot2 x` satisfies the quadratic characteristic equation
`λ ^ 2 - 3 * x * λ + 2 = 0` for all `x : ℂ`. -/
theorem mersennePolyRoot2_char_eq (x : ℂ) :
    mersennePolyRoot2 x ^ 2 - 3 * x * mersennePolyRoot2 x + 2 = 0 := by
  rw [← mersennePolyRoot1_add_mersennePolyRoot2 x, ← mersennePolyRoot1_mul_mersennePolyRoot2 x]
  ring

/-- At `x = 1`, the first complex characteristic root evaluates to `2`. -/
theorem mersennePolyRoot1_one : mersennePolyRoot1 1 = 2 := by
  rw [mersennePolyRoot1_def]
  have hdisc : (9 * (1 : ℂ) ^ 2 - 8) = 1 := by norm_num
  rw [hdisc, Complex.one_cpow]
  norm_num

/-- At `x = 1`, the second complex characteristic root evaluates to `1`. -/
theorem mersennePolyRoot2_one : mersennePolyRoot2 1 = 1 := by
  rw [mersennePolyRoot2_def]
  have hdisc : (9 * (1 : ℂ) ^ 2 - 8) = 1 := by norm_num
  rw [hdisc, Complex.one_cpow]
  norm_num

/-- Counterexample showing that `mersennePolyRoot1 1 = 2` does not satisfy the equation
`λ ^ 2 - 3 * x * λ + 2 * λ = 0` with an extra factor of `λ` on the constant term. -/
theorem mersennePoly_char_typo_counterexample :
    mersennePolyRoot1 1 ^ 2 - 3 * (1 : ℂ) * mersennePolyRoot1 1 + 2 * mersennePolyRoot1 1 ≠
      0 := by
  rw [mersennePolyRoot1_one]
  norm_num

/-- **Division-free complex Binet formula for `mersennePoly`.** For all `x : ℂ` and `n : ℕ`
(including repeated-root points where `9 * x ^ 2 - 8 = 0`),
`(λ₁(x) - λ₂(x)) * M_n(x) = λ₁(x) ^ n - λ₂(x) ^ n`. -/
theorem sub_mul_mersennePoly_eval_complex (x : ℂ) (n : ℕ) :
    (mersennePolyRoot1 x - mersennePolyRoot2 x) * (mersennePoly n : ℂ[X]).eval x =
      mersennePolyRoot1 x ^ n - mersennePolyRoot2 x ^ n :=
  sub_mul_mersennePoly_eval (mersennePolyRoot1_add_mersennePolyRoot2 x)
    (mersennePolyRoot1_mul_mersennePolyRoot2 x) n

/-- **Complex Binet formula for `mersennePoly`.** Whenever `9 * x ^ 2 - 8 ≠ 0` and `n : ℕ`,
`M_n(x) = (λ₁(x) ^ n - λ₂(x) ^ n) / (λ₁(x) - λ₂(x))`. -/
theorem mersennePoly_eval_binet {x : ℂ} (hx : 9 * x ^ 2 - 8 ≠ 0) (n : ℕ) :
    (mersennePoly n : ℂ[X]).eval x =
      (mersennePolyRoot1 x ^ n - mersennePolyRoot2 x ^ n) /
        (mersennePolyRoot1 x - mersennePolyRoot2 x) :=
  mersennePoly_eval_eq_div (mersennePolyRoot1_add_mersennePolyRoot2 x)
    (mersennePolyRoot1_mul_mersennePolyRoot2 x)
    ((mersennePolyRoot1_ne_mersennePolyRoot2_iff x).mpr hx) n

/-- Integer-exponent `zpow` form of the complex Binet formula for `mersennePoly`, valid whenever
`9 * x ^ 2 - 8 ≠ 0` and `n : ℕ`. -/
theorem mersennePoly_eval_binet_zpow {x : ℂ} (hx : 9 * x ^ 2 - 8 ≠ 0) (n : ℕ) :
    (mersennePoly n : ℂ[X]).eval x =
      (mersennePolyRoot1 x ^ (n : ℤ) - mersennePolyRoot2 x ^ (n : ℤ)) /
        (mersennePolyRoot1 x - mersennePolyRoot2 x) := by
  simpa only [zpow_natCast] using mersennePoly_eval_binet hx n

/-! ### Generalized `k`-Mersenne polynomials -/

section GenMersennePoly

variable {R : Type*} [CommRing R]

/-- The generalized `k`-Mersenne polynomial `M_n^{(k)}(X) ∈ R[X]` over a commutative ring `R`,
defined via Euclidean division of `n` by `k` as
`M_{n / k}(X) ^ (k - n % k) * M_{n / k + 1}(X) ^ (n % k)`. -/
noncomputable def genMersennePoly (k n : ℕ) : R[X] :=
  mersennePoly (n / k) ^ (k - n % k) * mersennePoly (n / k + 1) ^ (n % k)

/-- Definitional formula for `genMersennePoly`. -/
theorem genMersennePoly_def (k n : ℕ) :
    (genMersennePoly k n : R[X]) =
      mersennePoly (n / k) ^ (k - n % k) * mersennePoly (n / k + 1) ^ (n % k) :=
  rfl

/-- Mapping coefficients of `genMersennePoly k n` along a ring homomorphism `f : R →+* S` yields
`genMersennePoly k n` over `S`. -/
theorem map_genMersennePoly {S : Type*} [CommRing S] (f : R →+* S) (k n : ℕ) :
    (genMersennePoly k n).map f = genMersennePoly k n := by
  simp only [genMersennePoly_def, Polynomial.map_mul, Polynomial.map_pow, map_mersennePoly]

/-- **Euclidean-division factorization of `genMersennePoly`.** Whenever `n = s * k + r` with
`r < k`, `M_n^{(k)}(X) = M_s(X) ^ (k - r) * M_{s + 1}(X) ^ r`. -/
theorem genMersennePoly_eq_mersennePoly_pow {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k) :
    (genMersennePoly k n : R[X]) = mersennePoly s ^ (k - r) * mersennePoly (s + 1) ^ r := by
  subst hn
  have hk : 0 < k := Nat.zero_lt_of_lt hr
  have hdiv : (s * k + r) / k = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (s * k + r) % k = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [genMersennePoly_def, hdiv, hmod]

@[simp, grind =]
theorem genMersennePoly_one (n : ℕ) :
    (genMersennePoly 1 n : R[X]) = mersennePoly n := by
  simp [genMersennePoly_def, Nat.mod_one]

/-- Whenever `n < k`, the generalized `k`-Mersenne polynomial `M_n^{(k)}(X)` vanishes because
`M_0(X) = 0` appears with positive exponent `k - n`. -/
theorem genMersennePoly_eq_zero_of_lt {k n : ℕ} (h : n < k) :
    (genMersennePoly k n : R[X]) = 0 := by
  have hn : n = 0 * k + n := by simp
  rw [genMersennePoly_eq_mersennePoly_pow hn h, mersennePoly_zero,
    zero_pow (Nat.sub_ne_zero_of_lt h), zero_mul]

/-- Diagonal identity `M_k^{(k)}(X) = 1` for every `k : ℕ`. -/
theorem genMersennePoly_self (k : ℕ) :
    (genMersennePoly k k : R[X]) = 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [genMersennePoly_def]
  · have hn : k = 1 * k + 0 := by simp
    rw [genMersennePoly_eq_mersennePoly_pow hn (Nat.pos_of_ne_zero hk)]
    simp

/-- Superdiagonal identity `M_{k + 1}^{(k)}(X) = 3 * X` for every `2 ≤ k`. -/
theorem genMersennePoly_add_one_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    (genMersennePoly k (k + 1) : R[X]) = 3 * Polynomial.X := by
  have hn : k + 1 = 1 * k + 1 := by ring
  rw [genMersennePoly_eq_mersennePoly_pow hn (by omega), mersennePoly_one, mersennePoly_two]
  simp

/-- Second superdiagonal identity `M_{k + 2}^{(k)}(X) = 9 * X ^ 2` for every `3 ≤ k`. -/
theorem genMersennePoly_add_two_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    (genMersennePoly k (k + 2) : R[X]) = 9 * Polynomial.X ^ 2 := by
  have hn : k + 2 = 1 * k + 2 := by ring
  rw [genMersennePoly_eq_mersennePoly_pow hn (by omega), mersennePoly_one, mersennePoly_two]
  ring

/-! ### Explicit low-index polynomials (`k ∈ {1..5}`, `n ∈ {0..5}`) -/

/-- Value `M_0^{(1)}(X) = 0`. -/
theorem genMersennePoly_one_zero : (genMersennePoly 1 0 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_1^{(1)}(X) = 1`. -/
theorem genMersennePoly_one_one : (genMersennePoly 1 1 : R[X]) = 1 :=
  genMersennePoly_self 1

/-- Value `M_2^{(1)}(X) = 3X`. -/
theorem genMersennePoly_one_two : (genMersennePoly 1 2 : R[X]) = 3 * Polynomial.X := by
  rw [genMersennePoly_one, mersennePoly_two]

/-- Value `M_3^{(1)}(X) = 9X^2 - 2`. -/
theorem genMersennePoly_one_three : (genMersennePoly 1 3 : R[X]) = 9 * Polynomial.X ^ 2 - 2 := by
  rw [genMersennePoly_one, mersennePoly_three]

/-- Value `M_4^{(1)}(X) = 27X^3 - 12X`. -/
theorem genMersennePoly_one_four :
    (genMersennePoly 1 4 : R[X]) = 27 * Polynomial.X ^ 3 - 12 * Polynomial.X := by
  rw [genMersennePoly_one, mersennePoly_four]

/-- Value `M_5^{(1)}(X) = 81X^4 - 54X^2 + 4`. -/
theorem genMersennePoly_one_five :
    (genMersennePoly 1 5 : R[X]) = 81 * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 2 + 4 := by
  rw [genMersennePoly_one, mersennePoly_five]

/-- Value `M_0^{(2)}(X) = 0`. -/
theorem genMersennePoly_two_zero : (genMersennePoly 2 0 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_1^{(2)}(X) = 0`. -/
theorem genMersennePoly_two_one : (genMersennePoly 2 1 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_2^{(2)}(X) = 1`. -/
theorem genMersennePoly_two_two : (genMersennePoly 2 2 : R[X]) = 1 :=
  genMersennePoly_self 2

/-- Value `M_3^{(2)}(X) = 3X`. -/
theorem genMersennePoly_two_three : (genMersennePoly 2 3 : R[X]) = 3 * Polynomial.X :=
  genMersennePoly_add_one_of_two_le (by decide)

/-- Value `M_4^{(2)}(X) = 9X^2`. -/
theorem genMersennePoly_two_four : (genMersennePoly 2 4 : R[X]) = 9 * Polynomial.X ^ 2 := by
  rw [genMersennePoly_eq_mersennePoly_pow (s := 2) (r := 0) rfl (by decide), mersennePoly_two]
  ring

/-- Value `M_5^{(2)}(X) = 27X^3 - 6X`. -/
theorem genMersennePoly_two_five :
    (genMersennePoly 2 5 : R[X]) = 27 * Polynomial.X ^ 3 - 6 * Polynomial.X := by
  rw [genMersennePoly_eq_mersennePoly_pow (s := 2) (r := 1) rfl (by decide), mersennePoly_two,
    mersennePoly_three]
  ring

/-- Value `M_0^{(3)}(X) = 0`. -/
theorem genMersennePoly_three_zero : (genMersennePoly 3 0 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_1^{(3)}(X) = 0`. -/
theorem genMersennePoly_three_one : (genMersennePoly 3 1 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_2^{(3)}(X) = 0`. -/
theorem genMersennePoly_three_two : (genMersennePoly 3 2 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_3^{(3)}(X) = 1`. -/
theorem genMersennePoly_three_three : (genMersennePoly 3 3 : R[X]) = 1 :=
  genMersennePoly_self 3

/-- Value `M_4^{(3)}(X) = 3X`. -/
theorem genMersennePoly_three_four : (genMersennePoly 3 4 : R[X]) = 3 * Polynomial.X :=
  genMersennePoly_add_one_of_two_le (by decide)

/-- Value `M_5^{(3)}(X) = 9X^2`. -/
theorem genMersennePoly_three_five : (genMersennePoly 3 5 : R[X]) = 9 * Polynomial.X ^ 2 :=
  genMersennePoly_add_two_of_three_le (by decide)

/-- Value `M_0^{(4)}(X) = 0`. -/
theorem genMersennePoly_four_zero : (genMersennePoly 4 0 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_1^{(4)}(X) = 0`. -/
theorem genMersennePoly_four_one : (genMersennePoly 4 1 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_2^{(4)}(X) = 0`. -/
theorem genMersennePoly_four_two : (genMersennePoly 4 2 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_3^{(4)}(X) = 0`. -/
theorem genMersennePoly_four_three : (genMersennePoly 4 3 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_4^{(4)}(X) = 1`. -/
theorem genMersennePoly_four_four : (genMersennePoly 4 4 : R[X]) = 1 :=
  genMersennePoly_self 4

/-- Value `M_5^{(4)}(X) = 3X`. -/
theorem genMersennePoly_four_five : (genMersennePoly 4 5 : R[X]) = 3 * Polynomial.X :=
  genMersennePoly_add_one_of_two_le (by decide)

/-- Value `M_0^{(5)}(X) = 0`. -/
theorem genMersennePoly_five_zero : (genMersennePoly 5 0 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_1^{(5)}(X) = 0`. -/
theorem genMersennePoly_five_one : (genMersennePoly 5 1 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_2^{(5)}(X) = 0`. -/
theorem genMersennePoly_five_two : (genMersennePoly 5 2 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_3^{(5)}(X) = 0`. -/
theorem genMersennePoly_five_three : (genMersennePoly 5 3 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_4^{(5)}(X) = 0`. -/
theorem genMersennePoly_five_four : (genMersennePoly 5 4 : R[X]) = 0 :=
  genMersennePoly_eq_zero_of_lt (by decide)

/-- Value `M_5^{(5)}(X) = 1`. -/
theorem genMersennePoly_five_five : (genMersennePoly 5 5 : R[X]) = 1 :=
  genMersennePoly_self 5

/-! ### Power, recurrence, difference, and Cassini identities for `genMersennePoly` -/

/-- Multiple-index power identity `M_{k * n}^{(k)}(X) = M_n(X) ^ k` for all `k, n : ℕ`. -/
theorem genMersennePoly_mul (k n : ℕ) :
    (genMersennePoly k (k * n) : R[X]) = mersennePoly n ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [genMersennePoly_def]
  · have hn : k * n = n * k + 0 := by ring
    rw [genMersennePoly_eq_mersennePoly_pow hn (Nat.pos_of_ne_zero hk)]
    simp

/-- Right-multiple-index power identity `M_{n * k}^{(k)}(X) = M_n(X) ^ k` for all `k, n : ℕ`. -/
theorem genMersennePoly_mul_right (k n : ℕ) :
    (genMersennePoly k (n * k) : R[X]) = mersennePoly n ^ k := by
  rw [Nat.mul_comm, genMersennePoly_mul]

/-- Three-term step relation
`M_{s * n + 1}^{(s)}(X) = 3 * X * M_{s * n}^{(s)}(X) - 2 * M_{s * n - 1}^{(s)}(X)`
for all `1 ≤ n` and `1 ≤ s`. -/
theorem genMersennePoly_mul_add_one {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    (genMersennePoly s (s * n + 1) : R[X]) =
      3 * Polynomial.X * genMersennePoly s (s * n) - 2 * genMersennePoly s (s * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [one_mul, genMersennePoly_one]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, show m + 1 + 1 = m + 2 from rfl, mersennePoly_add_two]
  · have h1 : s * (m + 1) + 1 = (m + 1) * s + 1 := by ring
    have hprev : s * (m + 1) - 1 = m * s + (s - 1) := by
      have hsplit : s * (m + 1) = m * s + s := by ring
      omega
    have hpow : (mersennePoly (m + 1) : R[X]) ^ s =
        mersennePoly (m + 1) ^ (s - 1) * mersennePoly (m + 1) := by
      conv_lhs => rw [show s = s - 1 + 1 by omega]
      rw [pow_succ]
    rw [genMersennePoly_eq_mersennePoly_pow h1 hs2, genMersennePoly_mul,
      genMersennePoly_eq_mersennePoly_pow hprev (by omega : s - 1 < s),
      show s - (s - 1) = 1 by omega, pow_one, hpow,
      show m + 1 + 1 = m + 2 from rfl, mersennePoly_add_two]
    ring

/-- Even-index specialization `M_{2 * n}^{(2)}(X) = M_n(X) ^ 2`. -/
theorem genMersennePoly_two_two_mul (n : ℕ) :
    (genMersennePoly 2 (2 * n) : R[X]) = mersennePoly n ^ 2 :=
  genMersennePoly_mul 2 n

/-- Odd-index specialization `M_{2 * n + 1}^{(2)}(X) = M_n(X) * M_{n + 1}(X)`. -/
theorem genMersennePoly_two_two_mul_add_one (n : ℕ) :
    (genMersennePoly 2 (2 * n + 1) : R[X]) = mersennePoly n * mersennePoly (n + 1) := by
  have hn : 2 * n + 1 = n * 2 + 1 := by ring
  rw [genMersennePoly_eq_mersennePoly_pow hn (by decide)]
  simp

/-- Three-term step specialization for `k = 2`: for `1 ≤ n`,
`M_{2 * n + 1}^{(2)}(X) = 3 * X * M_{2 * n}^{(2)}(X) - 2 * M_{2 * n - 1}^{(2)}(X)`. -/
theorem genMersennePoly_two_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (genMersennePoly 2 (2 * n + 1) : R[X]) =
      3 * Polynomial.X * genMersennePoly 2 (2 * n) - 2 * genMersennePoly 2 (2 * n - 1) :=
  genMersennePoly_mul_add_one hn (by decide)

/-- Multiple-of-three specialization `M_{3 * n}^{(3)}(X) = M_n(X) ^ 3`. -/
theorem genMersennePoly_three_three_mul (n : ℕ) :
    (genMersennePoly 3 (3 * n) : R[X]) = mersennePoly n ^ 3 :=
  genMersennePoly_mul 3 n

/-- Remainder-one specialization `M_{3 * n + 1}^{(3)}(X) = M_n(X) ^ 2 * M_{n + 1}(X)`. -/
theorem genMersennePoly_three_three_mul_add_one (n : ℕ) :
    (genMersennePoly 3 (3 * n + 1) : R[X]) = mersennePoly n ^ 2 * mersennePoly (n + 1) := by
  have hn : 3 * n + 1 = n * 3 + 1 := by ring
  rw [genMersennePoly_eq_mersennePoly_pow hn (by decide)]
  simp

/-- Three-term step specialization for `k = 3`: for `1 ≤ n`,
`M_{3 * n + 1}^{(3)}(X) = 3 * X * M_{3 * n}^{(3)}(X) - 2 * M_{3 * n - 1}^{(3)}(X)`. -/
theorem genMersennePoly_three_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (genMersennePoly 3 (3 * n + 1) : R[X]) =
      3 * Polynomial.X * genMersennePoly 3 (3 * n) - 2 * genMersennePoly 3 (3 * n - 1) :=
  genMersennePoly_mul_add_one hn (by decide)

/-- Remainder-two specialization `M_{3 * n + 2}^{(3)}(X) = M_n(X) * M_{n + 1}(X) ^ 2`. -/
theorem genMersennePoly_three_three_mul_add_two (n : ℕ) :
    (genMersennePoly 3 (3 * n + 2) : R[X]) = mersennePoly n * mersennePoly (n + 1) ^ 2 := by
  have hn : 3 * n + 2 = n * 3 + 2 := by ring
  rw [genMersennePoly_eq_mersennePoly_pow hn (by decide)]
  simp

/-- Consecutive `k`-th power difference identity
`M_{s + 1}(X) ^ k - M_s(X) ^ k = M_{s * k + k}^{(k)}(X) - M_{s * k}^{(k)}(X)`. -/
theorem mersennePoly_succ_pow_sub_pow (k s : ℕ) :
    (mersennePoly (s + 1) : R[X]) ^ k - mersennePoly s ^ k =
      genMersennePoly k (s * k + k) - genMersennePoly k (s * k) := by
  have h : s * k + k = (s + 1) * k := by ring
  rw [h, genMersennePoly_mul_right, genMersennePoly_mul_right]

private theorem genMersennePoly_cassini_block {q k r : ℕ} (hq : 1 ≤ q) (hk : 2 ≤ k)
    (hr : r < k) :
    (genMersennePoly k (q * k + r) : R[X]) * genMersennePoly k (q * k + r - 2) -
        genMersennePoly k (q * k + r - 1) ^ 2 =
      if r = 1 then -((2 : R[X]) ^ (q - 1) * mersennePoly q ^ (2 * k - 2)) else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  rcases r with _ | _ | r'
  · -- Case `r = 0`: `N = (m + 1) * k`
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), Nat.add_zero]
    have h1 : (m + 1) * k - 1 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := Nat.succ_mul m k
      omega
    have h2 : (m + 1) * k - 2 = m * k + (k - 2) := by
      have hmul : (m + 1) * k = m * k + k := Nat.succ_mul m k
      omega
    rw [h1, h2, genMersennePoly_mul_right,
      genMersennePoly_eq_mersennePoly_pow rfl (by omega : k - 1 < k),
      genMersennePoly_eq_mersennePoly_pow rfl (by omega : k - 2 < k),
      show k - (k - 1) = 1 by omega, show k - (k - 2) = 2 by omega]
    have hpow : (mersennePoly (m + 1) : R[X]) ^ k * mersennePoly (m + 1) ^ (k - 2) =
        (mersennePoly (m + 1) ^ (k - 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    calc
      (mersennePoly (m + 1) : R[X]) ^ k *
            (mersennePoly m ^ 2 * mersennePoly (m + 1) ^ (k - 2)) -
          (mersennePoly m ^ 1 * mersennePoly (m + 1) ^ (k - 1)) ^ 2
        = mersennePoly m ^ 2 *
            (mersennePoly (m + 1) ^ k * mersennePoly (m + 1) ^ (k - 2) -
              (mersennePoly (m + 1) ^ (k - 1)) ^ 2) := by ring
      _ = 0 := by rw [hpow, sub_self, mul_zero]
  · -- Case `r = 1`: `N = (m + 1) * k + 1`
    rw [Nat.zero_add] at hr ⊢
    rw [ite_eq_left rfl]
    have h1 : (m + 1) * k + 1 - 1 = (m + 1) * k := by omega
    have h2 : (m + 1) * k + 1 - 2 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := Nat.succ_mul m k
      omega
    rw [h1, h2, genMersennePoly_eq_mersennePoly_pow rfl hr,
      genMersennePoly_mul_right,
      genMersennePoly_eq_mersennePoly_pow rfl (by omega : k - 1 < k),
      show k - (k - 1) = 1 by omega, pow_one, pow_one, Nat.add_sub_cancel]
    have hcass := mersennePoly_cassini (R := R) (n := m + 1) (by omega)
    rw [Nat.add_sub_cancel] at hcass
    have hpow1 : ((mersennePoly (m + 1) : R[X]) ^ (k - 1)) ^ 2 =
        mersennePoly (m + 1) ^ (2 * k - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hpow2 : ((mersennePoly (m + 1) : R[X]) ^ k) ^ 2 =
        mersennePoly (m + 1) ^ (2 * k - 2) * mersennePoly (m + 1) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    calc
      (mersennePoly (m + 1) : R[X]) ^ (k - 1) * mersennePoly (m + 1 + 1) *
            (mersennePoly m * mersennePoly (m + 1) ^ (k - 1)) -
          (mersennePoly (m + 1) ^ k) ^ 2
        = ((mersennePoly (m + 1)) ^ (k - 1)) ^ 2 *
            (mersennePoly (m + 1 + 1) * mersennePoly m) -
          (mersennePoly (m + 1) ^ k) ^ 2 := by ring
      _ = mersennePoly (m + 1) ^ (2 * k - 2) *
            (mersennePoly (m + 1 + 1) * mersennePoly m) -
          mersennePoly (m + 1) ^ (2 * k - 2) * mersennePoly (m + 1) ^ 2 := by
          rw [hpow1, hpow2]
      _ = -(mersennePoly (m + 1) ^ (2 * k - 2) *
            (mersennePoly (m + 1) ^ 2 - mersennePoly (m + 1 + 1) * mersennePoly m)) := by ring
      _ = -((2 : R[X]) ^ m * mersennePoly (m + 1) ^ (2 * k - 2)) := by
          rw [hcass]
          ring
  · -- Case `r = r' + 2`: `N = (m + 1) * k + (r' + 2)`
    rw [ite_eq_right (by omega : r' + 2 ≠ 1)]
    have h1 : (m + 1) * k + (r' + 2) - 1 = (m + 1) * k + (r' + 1) := by omega
    have h2 : (m + 1) * k + (r' + 2) - 2 = (m + 1) * k + r' := by omega
    rw [h1, h2, genMersennePoly_eq_mersennePoly_pow rfl hr,
      genMersennePoly_eq_mersennePoly_pow rfl (by omega : r' + 1 < k),
      genMersennePoly_eq_mersennePoly_pow rfl (by omega : r' < k)]
    have hpowM : (mersennePoly (m + 1) : R[X]) ^ (k - (r' + 2)) *
        mersennePoly (m + 1) ^ (k - r') =
          (mersennePoly (m + 1) ^ (k - (r' + 1))) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    have hpowM1 : (mersennePoly (m + 1 + 1) : R[X]) ^ (r' + 2) *
        mersennePoly (m + 1 + 1) ^ r' =
          (mersennePoly (m + 1 + 1) ^ (r' + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    calc
      (mersennePoly (m + 1) : R[X]) ^ (k - (r' + 2)) * mersennePoly (m + 1 + 1) ^ (r' + 2) *
            (mersennePoly (m + 1) ^ (k - r') * mersennePoly (m + 1 + 1) ^ r') -
          (mersennePoly (m + 1) ^ (k - (r' + 1)) * mersennePoly (m + 1 + 1) ^ (r' + 1)) ^ 2
        = (mersennePoly (m + 1) ^ (k - (r' + 2)) * mersennePoly (m + 1) ^ (k - r')) *
            (mersennePoly (m + 1 + 1) ^ (r' + 2) * mersennePoly (m + 1 + 1) ^ r') -
          (mersennePoly (m + 1) ^ (k - (r' + 1))) ^ 2 *
            (mersennePoly (m + 1 + 1) ^ (r' + 1)) ^ 2 := by ring
      _ = 0 := by rw [hpowM, hpowM1, sub_self]

/-- **Periodic Cassini identity for `genMersennePoly` across all shifts `a : ℕ`.** For `2 ≤ n`,
`2 ≤ k`, and any `a : ℕ`, `M_{n * k + a}^{(k)}(X) * M_{n * k + a - 2}^{(k)}(X) -
M_{n * k + a - 1}^{(k)}(X) ^ 2` equals `-2 ^ (n + a / k - 1) * M_{n + a / k}(X) ^ (2 * k - 2)`
when `a % k = 1`, and `0` otherwise. -/
theorem genMersennePoly_cassini_general {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (a : ℕ) :
    (genMersennePoly k (n * k + a) : R[X]) * genMersennePoly k (n * k + a - 2) -
        genMersennePoly k (n * k + a - 1) ^ 2 =
      if a % k = 1 then
        -((2 : R[X]) ^ (n + a / k - 1) * mersennePoly (n + a / k) ^ (2 * k - 2))
      else 0 := by
  have hdecomp : n * k + a = (n + a / k) * k + a % k := by
    have hdiv := (Nat.div_add_mod a k).symm
    calc
      n * k + a = n * k + (k * (a / k) + a % k) := by rw [← hdiv]
      _ = (n + a / k) * k + a % k := by ring
  have hq : 1 ≤ n + a / k :=
    Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans hn (Nat.le_add_right n (a / k)))
  rw [hdecomp]
  exact genMersennePoly_cassini_block hq hk (Nat.mod_lt a (by omega))

/-- **Cassini identity for `genMersennePoly` on a single `k`-block `a ≤ k`.** For `2 ≤ n`,
`2 ≤ k`, and `a ≤ k`, `M_{n * k + a}^{(k)}(X) * M_{n * k + a - 2}^{(k)}(X) -
M_{n * k + a - 1}^{(k)}(X) ^ 2` equals `-2 ^ (n - 1) * M_n(X) ^ (2 * k - 2)` if `a = 1`, and `0`
otherwise. -/
theorem genMersennePoly_cassini {n k a : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : a ≤ k) :
    (genMersennePoly k (n * k + a) : R[X]) * genMersennePoly k (n * k + a - 2) -
        genMersennePoly k (n * k + a - 1) ^ 2 =
      if a = 1 then -((2 : R[X]) ^ (n - 1) * mersennePoly n ^ (2 * k - 2)) else 0 := by
  rw [genMersennePoly_cassini_general hn hk a]
  rcases eq_or_lt_of_le ha with rfl | hlt
  · rw [Nat.mod_self, ite_eq_right (by decide : (0 : ℕ) ≠ 1), ite_eq_right (by omega : a ≠ 1)]
  · rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, add_zero]

end GenMersennePoly

/-! ### Complex Binet product evaluation and source-discrepancy counterexamples -/

/-- **Complex Binet product evaluation for `genMersennePoly`.** Whenever `n = s * k + r` with
`r < k` and `9 * x ^ 2 - 8 ≠ 0`, `M_n^{(k)}(x)` evaluates to the product of `(k - r)`-th and
`r`-th powers of the complex Binet quotients at `s` and `s + 1`. -/
theorem genMersennePoly_eval_binet {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k)
    {x : ℂ} (hx : 9 * x ^ 2 - 8 ≠ 0) :
    (genMersennePoly k n : ℂ[X]).eval x =
      ((mersennePolyRoot1 x ^ s - mersennePolyRoot2 x ^ s) /
          (mersennePolyRoot1 x - mersennePolyRoot2 x)) ^ (k - r) *
        ((mersennePolyRoot1 x ^ (s + 1) - mersennePolyRoot2 x ^ (s + 1)) /
          (mersennePolyRoot1 x - mersennePolyRoot2 x)) ^ r := by
  rw [genMersennePoly_eq_mersennePoly_pow hn hr]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, mersennePoly_eval_binet hx]

/-- Counterexample over `ℤ[X]` at `n = 1` disproving the `X`-omitted `k = 2` relation
`M_3^{(2)}(X) = 3 * M_2^{(2)}(X) - 2 * M_1^{(2)}(X)`. -/
theorem genMersennePoly_two_recurrence_typo_counterexample :
    (genMersennePoly 2 3 : ℤ[X]) ≠ 3 * genMersennePoly 2 2 - 2 * genMersennePoly 2 1 := by
  rw [genMersennePoly_two_three, genMersennePoly_two_two, genMersennePoly_two_one]
  intro h
  have heval := congrArg (Polynomial.eval 0) h
  norm_num at heval

/-- Counterexample over `ℂ[X]` at `n = 1` disproving the `X`-omitted `k = 2` relation
`M_3^{(2)}(X) = 3 * M_2^{(2)}(X) - 2 * M_1^{(2)}(X)`. -/
theorem genMersennePoly_two_recurrence_typo_counterexample_complex :
    (genMersennePoly 2 3 : ℂ[X]) ≠ 3 * genMersennePoly 2 2 - 2 * genMersennePoly 2 1 := by
  rw [genMersennePoly_two_three, genMersennePoly_two_two, genMersennePoly_two_one]
  intro h
  have heval := congrArg (Polynomial.eval 0) h
  norm_num at heval

/-- Counterexample over `ℤ[X]` at `n = 1` disproving the `X`-omitted `k = 3` relation
`M_4^{(3)}(X) = 3 * M_3^{(3)}(X) - 2 * M_2^{(3)}(X)`. -/
theorem genMersennePoly_three_recurrence_typo_counterexample :
    (genMersennePoly 3 4 : ℤ[X]) ≠ 3 * genMersennePoly 3 3 - 2 * genMersennePoly 3 2 := by
  rw [genMersennePoly_three_four, genMersennePoly_three_three, genMersennePoly_three_two]
  intro h
  have heval := congrArg (Polynomial.eval 0) h
  norm_num at heval

/-- Counterexample over `ℂ[X]` at `n = 1` disproving the `X`-omitted `k = 3` relation
`M_4^{(3)}(X) = 3 * M_3^{(3)}(X) - 2 * M_2^{(3)}(X)`. -/
theorem genMersennePoly_three_recurrence_typo_counterexample_complex :
    (genMersennePoly 3 4 : ℂ[X]) ≠ 3 * genMersennePoly 3 3 - 2 * genMersennePoly 3 2 := by
  rw [genMersennePoly_three_four, genMersennePoly_three_three, genMersennePoly_three_two]
  intro h
  have heval := congrArg (Polynomial.eval 0) h
  norm_num at heval

/-- Counterexample over `ℤ[X]` at `n = 2, k = 2, a = 3` (`2 ≤ n`, `2 ≤ k`, `a ≠ 1`, with `a > k`)
showing that `M_{n * k + a}^{(k)}(X) * M_{n * k + a - 2}^{(k)}(X) - M_{n * k + a - 1}^{(k)}(X) ^ 2`
is nonzero when `a` is not restricted to `a ≤ k`. -/
theorem genMersennePoly_cassini_unbounded_counterexample :
    (2 ≤ 2 ∧ 2 ≤ 2 ∧ (3 : ℕ) ≠ 1) ∧
      (genMersennePoly 2 (2 * 2 + 3) : ℤ[X]) * genMersennePoly 2 (2 * 2 + 3 - 2) -
          genMersennePoly 2 (2 * 2 + 3 - 1) ^ 2 ≠ 0 := by
  refine ⟨by decide, ?_⟩
  rw [genMersennePoly_cassini_general (n := 2) (k := 2) (by decide) (by decide) 3]
  norm_num [mersennePoly_three]
  intro h
  have heval := congrArg (Polynomial.eval 0) h
  norm_num at heval

end Papers.arxiv_2111_09592
