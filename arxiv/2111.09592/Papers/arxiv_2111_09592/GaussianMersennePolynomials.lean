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

public import Papers.arxiv_2111_09592.MersenneNumbers
public import Papers.arxiv_2111_09592.MersennePolynomials

/-!
# Gaussian Mersenne Polynomials and Generalized `k`-Gaussian Mersenne Polynomials

This module formalizes Sections 3.3 and 3.4 of Munesh Kumari, Jagmohan Tanti, and Kalika Prasad,
*"On some new families of `k`-Mersenne and generalized `k`-Gaussian Mersenne numbers and their
polynomials"* (`arXiv:2111.09592v1`), under standard Lean axioms. Over `ℂ[X]`, we define the
Gaussian Mersenne polynomial sequence `gaussMersennePoly : ℕ → ℂ[X]` by `GM_0(X) = -i / 2`,
`GM_1(X) = 1`, and `GM_{k + 2}(X) = 3 * X * GM_{k + 1}(X) - 2 * GM_k(X)`, establish its linear
recurrence membership and decomposition `GM_{k + 1}(X) = M_{k + 1}(X) + i * M_k(X)` in terms of
Mersenne polynomials, prove the complex Binet formulas (including `n = 0` via integer exponents
and a universal division-free identity valid on all of `ℂ`) and Cassini's identity, and develop
the generalized `k`-Gaussian Mersenne polynomials `genGaussMersennePoly k n` together with their
Binet product evaluation, explicit low-index table, step recurrence, power-difference identity,
and shifted and generalized Cassini identities. We also record the specialization bridges
evaluating `mersennePoly` and `genMersennePoly` at `X = 1`.

## Main declarations

* `Papers.arxiv_2111_09592.mersennePoly_eval_one_eq_mersenneSeq`,
  `Papers.arxiv_2111_09592.genMersennePoly_eval_one_eq_genMersenne`: specialization bridges
  evaluating `mersennePoly` and `genMersennePoly` at `1` to `mersenneSeq` and `genMersenne`.
* `Papers.arxiv_2111_09592.gaussMersennePoly`: the Gaussian Mersenne polynomial sequence
  `GM_n(X) ∈ ℂ[X]`.
* `Papers.arxiv_2111_09592.isSolution_orderTwo_gaussMersennePoly`,
  `Papers.arxiv_2111_09592.gaussMersennePoly_succ_eq_mersennePoly`,
  `Papers.arxiv_2111_09592.gaussMersennePoly_add_two_eq_mersennePoly`: second-order linear
  recurrence membership and decomposition into real and imaginary `mersennePoly` components.
* `Papers.arxiv_2111_09592.sub_mul_gaussMersennePoly_succ_eval`,
  `Papers.arxiv_2111_09592.sub_mul_gaussMersennePoly_eval`,
  `Papers.arxiv_2111_09592.gaussMersennePoly_eval_binet`,
  `Papers.arxiv_2111_09592.gaussMersennePoly_eval_binet_of_one_le`: universal division-free
  and distinct-root quotient Binet formulas for `gaussMersennePoly`.
* `Papers.arxiv_2111_09592.gaussMersennePoly_cassini`: Cassini's identity
  `GM_{n + 1}(X) * GM_{n - 1}(X) - GM_n(X) ^ 2 =`
  `(2 ^ (n - 2) - 2 ^ (n - 1)) - i * (3 * 2 ^ (n - 2) * X)` for `1 ≤ n`.
* `Papers.arxiv_2111_09592.genGaussMersennePoly`: the generalized `k`-Gaussian Mersenne
  polynomials `GM_n^{(k)}(X) = GM_{n / k}(X) ^ (k - n % k) * GM_{n / k + 1}(X) ^ (n % k)`.
* `Papers.arxiv_2111_09592.genGaussMersennePoly_eq_gaussMersennePoly_pow`,
  `Papers.arxiv_2111_09592.genGaussMersennePoly_eval_binet`,
  `Papers.arxiv_2111_09592.genGaussMersennePoly_one`: Euclidean-division factorization,
  complex Binet quotient product evaluation, and `k = 1` specialization.
* `Papers.arxiv_2111_09592.genGaussMersennePoly_mul`,
  `Papers.arxiv_2111_09592.genGaussMersennePoly_mul_add_one`,
  `Papers.arxiv_2111_09592.gaussMersennePoly_succ_pow_sub_pow`,
  `Papers.arxiv_2111_09592.genGaussMersennePoly_two_sub_mul`,
  `Papers.arxiv_2111_09592.genGaussMersennePoly_cassini`,
  `Papers.arxiv_2111_09592.genGaussMersennePoly_cassini_general`: multiple-index power law,
  three-term step relation, consecutive `k`-th power difference, shifted `k = 2` Cassini
  identity, and single-block and periodic Cassini identities for `genGaussMersennePoly`.

## Source correspondence

* `MersenneSequence.tex` (`arXiv:2111.09592v1`, Sections 3.3–3.4):
  * Specialization at `x = 1` (`mersennePoly_eval_one_eq_mersenneSeq`,
    `genMersennePoly_eval_one_eq_genMersenne`, `gaussMersennePoly_eval_one`)
  * Section 3.3, Definition 3.3, `` and relation with `M_k(x)`
    (`gaussMersennePoly`, `gaussMersennePoly_def`, `gaussMersennePoly_zero`,
    `gaussMersennePoly_one`, `gaussMersennePoly_add_two`,
    `isSolution_orderTwo_gaussMersennePoly`, `gaussMersennePoly_succ_eq_mersennePoly`,
    `gaussMersennePoly_add_two_eq_mersennePoly`, `gaussMersennePoly_two` through
    `gaussMersennePoly_five`)
  * Section 3.3, Theorem 3.10, `` (`sub_mul_gaussMersennePoly_succ_eval`,
    `sub_mul_gaussMersennePoly_eval`, `gaussMersennePoly_eval_binet`,
    `gaussMersennePoly_eval_binet_of_one_le`)
  * Section 3.3, Theorem 3.11, `` (`gaussMersennePoly_cassini`,
    `gaussMersennePoly_cassini_of_two_le`)
  * Section 3.4, Definition 3.4, `` and Eq. (3.19),
    `` (`genGaussMersennePoly`, `genGaussMersennePoly_def`,
    `genGaussMersennePoly_eq_gaussMersennePoly_pow`, `genGaussMersennePoly_eval_binet`,
    `genGaussMersennePoly_one`)
  * Section 3.4 enumerated list 1--7 (`genGaussMersennePoly_two_two_mul`,
    `genGaussMersennePoly_two_two_mul_add_one`, `genGaussMersennePoly_two_recurrence`,
    `genGaussMersennePoly_three_three_mul`, `genGaussMersennePoly_three_three_mul_add_one`,
    `genGaussMersennePoly_three_recurrence`, `genGaussMersennePoly_three_three_mul_add_two`)
  * Section 3.4, Table 4 (`genGaussMersennePoly_one_zero` through
    `genGaussMersennePoly_five_five`, `genGaussMersennePoly_five_three_ne_paper_typo`,
    `genGaussMersennePoly_two_five_ne_paper_typo`)
  * Section 3.4, Proposition 4, `` (`genGaussMersennePoly_mul`,
    `genGaussMersennePoly_mul_right`)
  * Section 3.4, Theorem 3.12 (`genGaussMersennePoly_mul_add_one`)
  * Section 3.4, Theorem 3.13 (`gaussMersennePoly_succ_pow_sub_pow`)
  * Section 3.4, Theorem 3.14 (`genGaussMersennePoly_two_sub_mul`,
    `genGaussMersennePoly_two_sub_mul_typo_counterexample`)
  * Section 3.4, Theorem 3.15 (`genGaussMersennePoly_cassini`,
    `genGaussMersennePoly_cassini_general`, `genGaussMersennePoly_cassini_unbounded_counterexample`,
    `genGaussMersennePoly_cassini_missing_superscript_counterexample`)

## Formalization Notes

* Table 4 (lines 729 and 733 of `MersenneSequence.tex` in `arXiv:2111.09592v1`) contains two
  algebraic slips:
  * For `n = 3, k = 5` (line 729), Table 4 prints `-i / 4`, whereas Eq. (3.19) gives
    `GM_3^{(5)}(X) = GM_0(X) ^ 2 * GM_1(X) ^ 3 = (-i / 2) ^ 2 = -1 / 4`
    (`genGaussMersennePoly_five_three`, `genGaussMersennePoly_five_three_ne_paper_typo`).
  * For `n = 5, k = 2` (line 733), Table 4 prints `(27 X^3 - 3 X^2 - 6 X) + i (18 X^2 - 2)`,
    whereas Eq. (3.19) gives `GM_5^{(2)}(X) = GM_2(X) * GM_3(X) =`
    `(3 X + i)((9 X^2 - 2) + i (3 X)) = (27 X^3 - 9 X) + i (18 X^2 - 2)`
    (`genGaussMersennePoly_two_five`, `genGaussMersennePoly_two_five_ne_paper_typo`).
* Theorem 3.14 (lines 764--777 of `MersenneSequence.tex` in `arXiv:2111.09592v1`) states that for
  `n, m ≥ 0` with `n + m > 1`, `GM_{2(n + m - 1)}^{(2)}(x) - GM_{n + m}(x) GM_{n + m - 2}(x) =`
  `(2^{n + m - 1} - 2^{n + m - 2}) + i (x 3 · 2^{n + m - 2})`. Applying Theorem 3.11
  (``) at index `N = n + m - 1` shifts the powers of `2` down by `1` to
  `N - 1 = n + m - 2` and `N - 2 = n + m - 3`: at `n = 2, m = 1` the left-hand side is
  `1 + 3 i X` while the unshifted right-hand side is `2 + 6 i X`
  (`genGaussMersennePoly_two_sub_mul_typo_counterexample`). The sharp identity with exponents
  `n + m - 2` and `n + m - 3` is proved in `genGaussMersennePoly_two_sub_mul`.
* Theorem 3.15 (lines 778--803 of `MersenneSequence.tex` in `arXiv:2111.09592v1`) omits the
  superscript `(k)` on `GM_{nk + a - 1}^2(x)` in line 780 (the proof on lines 789 and 796 uses
  `(GM_{nk + a - 1}^{(k)}(x))^2`; `genGaussMersennePoly_cassini_missing_superscript_counterexample`
  shows the literal unsuperscripted expression is nonzero at `n = 2, k = 2, a = 2`) and omits the
  single-block bound `a ≤ k` on the `a ≠ 1` branch
  (`genGaussMersennePoly_cassini_unbounded_counterexample` shows the expression is nonzero at
  `n = 2, k = 2, a = 3`). Both the bounded statement for `a ≤ k` (`genGaussMersennePoly_cassini`)
  and the periodic formula for arbitrary `a : ℕ` (`genGaussMersennePoly_cassini_general`) are
  proved below.
-/

@[expose] public section

namespace Papers.arxiv_2111_09592

open scoped Polynomial

/-! ### Specialization bridges at `x = 1` -/

/-- Evaluating the integer Mersenne polynomial `mersennePoly n` at `1` recovers `mersenneSeq n`. -/
theorem mersennePoly_eval_one_eq_mersenneSeq (n : ℕ) :
    (mersennePoly n : ℤ[X]).eval 1 = mersenneSeq n := by
  rw [mersennePoly_eval_one, mersenneSeq_eq_two_pow_sub_one]

/-- Evaluating the generalized `k`-Mersenne polynomial `genMersennePoly k n` at `1` over `ℤ`
recovers the generalized `k`-Mersenne number `genMersenne k n`. -/
theorem genMersennePoly_eval_one_eq_genMersenne (k n : ℕ) :
    (genMersennePoly k n : ℤ[X]).eval 1 = genMersenne k n := by
  rw [genMersennePoly_def, genMersenne_eq_div_mod, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_pow, mersennePoly_eval_one_eq_mersenneSeq,
    mersennePoly_eval_one_eq_mersenneSeq]

/-! ### Gaussian Mersenne polynomials -/

private theorem C_I_sq : (Polynomial.C Complex.I : ℂ[X]) ^ 2 = -1 := by
  rw [← map_pow, Complex.I_sq, map_neg, map_one]

/-- The Gaussian Mersenne polynomial sequence `GM_n(X) ∈ ℂ[X]`, defined by `GM_0(X) = -i / 2`,
`GM_1(X) = 1`, and `GM_{k + 2}(X) = 3 * X * GM_{k + 1}(X) - 2 * GM_k(X)`. -/
noncomputable def gaussMersennePoly : ℕ → ℂ[X]
  | 0 => Polynomial.C (-Complex.I / 2)
  | 1 => 1
  | k + 2 => 3 * Polynomial.X * gaussMersennePoly (k + 1) - 2 * gaussMersennePoly k

/-- Recursive unfolding equation for `gaussMersennePoly`. -/
theorem gaussMersennePoly_def (n : ℕ) :
    gaussMersennePoly n = match n with
      | 0 => Polynomial.C (-Complex.I / 2)
      | 1 => 1
      | k + 2 => 3 * Polynomial.X * gaussMersennePoly (k + 1) - 2 * gaussMersennePoly k := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

/-- Initial value `GM_0(X) = -i / 2` of `gaussMersennePoly`. -/
@[simp, grind =]
theorem gaussMersennePoly_zero : gaussMersennePoly 0 = Polynomial.C (-Complex.I / 2) :=
  rfl

/-- Initial value `GM_1(X) = 1` of `gaussMersennePoly`. -/
@[simp, grind =]
theorem gaussMersennePoly_one : gaussMersennePoly 1 = 1 :=
  rfl

/-- Second-order linear recurrence `GM_{k + 2}(X) = 3 * X * GM_{k + 1}(X) - 2 * GM_k(X)` for
`gaussMersennePoly`. -/
@[simp, grind =]
theorem gaussMersennePoly_add_two (k : ℕ) :
    gaussMersennePoly (k + 2) =
      3 * Polynomial.X * gaussMersennePoly (k + 1) - 2 * gaussMersennePoly k :=
  rfl

/-- The sequence `gaussMersennePoly` solves the second-order linear recurrence
`LinearRecurrence.orderTwo (3 * X) 2` in `ℂ[X]`. -/
theorem isSolution_orderTwo_gaussMersennePoly :
    (LinearRecurrence.orderTwo (3 * Polynomial.X : ℂ[X]) 2).IsSolution gaussMersennePoly :=
  (LinearRecurrence.isSolution_orderTwo_iff (3 * Polynomial.X : ℂ[X]) 2).mpr
    gaussMersennePoly_add_two

/-- Decomposition of `gaussMersennePoly (k + 1)` into Mersenne polynomials:
`GM_{k + 1}(X) = M_{k + 1}(X) + i * M_k(X)` for every `k : ℕ`. -/
theorem gaussMersennePoly_succ_eq_mersennePoly (k : ℕ) :
    gaussMersennePoly (k + 1) =
      (mersennePoly (k + 1) : ℂ[X]) + Polynomial.C Complex.I * (mersennePoly k : ℂ[X]) := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [show (1 + 1 : ℕ) = 0 + 2 from rfl, gaussMersennePoly_add_two, gaussMersennePoly_one,
      gaussMersennePoly_zero, mersennePoly_two, mersennePoly_one]
    have hC : (2 : ℂ[X]) * Polynomial.C (-Complex.I / 2) = -Polynomial.C Complex.I := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul, ← map_neg]
      congr 1
      ring
    rw [hC]
    ring
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, gaussMersennePoly_add_two, ih1, ih0,
      mersennePoly_add_two (n + 1), mersennePoly_add_two n]
    ring

/-- Shifted decomposition `GM_{k + 2}(X) = M_{k + 2}(X) + i * M_{k + 1}(X)` for every `k : ℕ`. -/
theorem gaussMersennePoly_add_two_eq_mersennePoly (k : ℕ) :
    gaussMersennePoly (k + 2) =
      (mersennePoly (k + 2) : ℂ[X]) +
        Polynomial.C Complex.I * (mersennePoly (k + 1) : ℂ[X]) :=
  gaussMersennePoly_succ_eq_mersennePoly (k + 1)

/-- Explicit polynomial expansion `GM_2(X) = 3 X + i`. -/
theorem gaussMersennePoly_two :
    gaussMersennePoly 2 = 3 * Polynomial.X + Polynomial.C Complex.I := by
  rw [gaussMersennePoly_succ_eq_mersennePoly 1, mersennePoly_two, mersennePoly_one, mul_one]

/-- Explicit polynomial expansion `GM_3(X) = (9 X^2 - 2) + i (3 X)`. -/
theorem gaussMersennePoly_three :
    gaussMersennePoly 3 =
      (9 * Polynomial.X ^ 2 - 2) + Polynomial.C Complex.I * (3 * Polynomial.X) := by
  rw [gaussMersennePoly_succ_eq_mersennePoly 2, mersennePoly_three, mersennePoly_two]

/-- Explicit polynomial expansion `GM_4(X) = (27 X^3 - 12 X) + i (9 X^2 - 2)`. -/
theorem gaussMersennePoly_four :
    gaussMersennePoly 4 =
      (27 * Polynomial.X ^ 3 - 12 * Polynomial.X) +
        Polynomial.C Complex.I * (9 * Polynomial.X ^ 2 - 2) := by
  rw [gaussMersennePoly_succ_eq_mersennePoly 3, mersennePoly_four, mersennePoly_three]

/-- Explicit polynomial expansion `GM_5(X) = (81 X^4 - 54 X^2 + 4) + i (27 X^3 - 12 X)`. -/
theorem gaussMersennePoly_five :
    gaussMersennePoly 5 =
      (81 * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 2 + 4) +
        Polynomial.C Complex.I * (27 * Polynomial.X ^ 3 - 12 * Polynomial.X) := by
  rw [gaussMersennePoly_succ_eq_mersennePoly 4, mersennePoly_five, mersennePoly_four]

/-- Evaluating `gaussMersennePoly n` at `1` yields the closed-form Gaussian Mersenne expression
`(2 ^ n - 1) + i * (2 ^ (n - 1) - 1)` for every `n : ℕ` (including `n = 0`). -/
theorem gaussMersennePoly_eval_one (n : ℕ) :
    (gaussMersennePoly n).eval 1 =
      ((2 : ℂ) ^ (n : ℤ) - 1) + Complex.I * ((2 : ℂ) ^ ((n : ℤ) - 1) - 1) := by
  cases n with
  | zero =>
    simp only [gaussMersennePoly_zero, Polynomial.eval_C, Nat.cast_zero, zpow_zero, zero_sub,
      zpow_neg_one]
    norm_num
    ring
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hk, zpow_natCast, zpow_natCast, gaussMersennePoly_succ_eq_mersennePoly,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, mersennePoly_eval_one,
      mersennePoly_eval_one]

/-! ### Complex Binet formulas and Cassini's identity for `gaussMersennePoly` -/

/-- **Universal division-free complex Binet identity for `gaussMersennePoly (n + 1)`.** For every
`x : ℂ` (including repeated-root points where `9 * x ^ 2 - 8 = 0`) and every `n : ℕ`,
`(λ₁(x) - λ₂(x)) * GM_{n + 1}(x) =`
`(λ₁(x) ^ (n + 1) - λ₂(x) ^ (n + 1)) + i * (λ₁(x) ^ n - λ₂(x) ^ n)`. -/
theorem sub_mul_gaussMersennePoly_succ_eval (x : ℂ) (n : ℕ) :
    (mersennePolyRoot1 x - mersennePolyRoot2 x) * (gaussMersennePoly (n + 1)).eval x =
      (mersennePolyRoot1 x ^ (n + 1) - mersennePolyRoot2 x ^ (n + 1)) +
        Complex.I * (mersennePolyRoot1 x ^ n - mersennePolyRoot2 x ^ n) := by
  rw [gaussMersennePoly_succ_eq_mersennePoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  have h1 := sub_mul_mersennePoly_eval_complex x (n + 1)
  have h0 := sub_mul_mersennePoly_eval_complex x n
  linear_combination h1 + Complex.I * h0

/-- **Universal division-free integer-exponent Binet identity for `gaussMersennePoly n`.** For
every `x : ℂ` and every `n : ℕ` (including `n = 0` and repeated-root points),
`(λ₁(x) - λ₂(x)) * GM_n(x) = (λ₁(x) ^ n - λ₂(x) ^ n) + i * (λ₁(x) ^ (n - 1) - λ₂(x) ^ (n - 1))`. -/
theorem sub_mul_gaussMersennePoly_eval (x : ℂ) (n : ℕ) :
    (mersennePolyRoot1 x - mersennePolyRoot2 x) * (gaussMersennePoly n).eval x =
      (mersennePolyRoot1 x ^ (n : ℤ) - mersennePolyRoot2 x ^ (n : ℤ)) +
        Complex.I *
          (mersennePolyRoot1 x ^ ((n : ℤ) - 1) - mersennePolyRoot2 x ^ ((n : ℤ) - 1)) := by
  cases n with
  | zero =>
    simp only [gaussMersennePoly_zero, Polynomial.eval_C, Nat.cast_zero, zpow_zero, sub_self,
      zero_sub, zero_add]
    rw [mersennePolyRoot1_zpow_neg_one_sub x]
    ring
  | succ k =>
    have hk : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hk, zpow_natCast, zpow_natCast]
    exact sub_mul_gaussMersennePoly_succ_eval x k

/-- **Binet formula for `gaussMersennePoly`.** Whenever `9 * x ^ 2 - 8 ≠ 0` and `n : ℕ` (including
`n = 0`), `GM_n(x) = (λ₁(x) ^ n - λ₂(x) ^ n) / (λ₁(x) - λ₂(x)) +
i * ((λ₁(x) ^ (n - 1) - λ₂(x) ^ (n - 1)) / (λ₁(x) - λ₂(x)))`. -/
theorem gaussMersennePoly_eval_binet {x : ℂ} (hx : 9 * x ^ 2 - 8 ≠ 0) (n : ℕ) :
    (gaussMersennePoly n).eval x =
      (mersennePolyRoot1 x ^ (n : ℤ) - mersennePolyRoot2 x ^ (n : ℤ)) /
          (mersennePolyRoot1 x - mersennePolyRoot2 x) +
        Complex.I *
          ((mersennePolyRoot1 x ^ ((n : ℤ) - 1) - mersennePolyRoot2 x ^ ((n : ℤ) - 1)) /
            (mersennePolyRoot1 x - mersennePolyRoot2 x)) := by
  cases n with
  | zero =>
    simp only [gaussMersennePoly_zero, Polynomial.eval_C, Nat.cast_zero, zpow_zero, sub_self,
      zero_div, zero_sub, zero_add]
    rw [mersennePolyRoot1_zpow_neg_one_sub_div hx]
    ring
  | succ k =>
    rw [gaussMersennePoly_succ_eq_mersennePoly, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, mersennePoly_eval_binet_zpow hx (k + 1),
      mersennePoly_eval_binet_zpow hx k]
    push_cast
    rw [add_sub_cancel_right]

/-- Natural-exponent form of the Binet formula for `gaussMersennePoly` when `1 ≤ n` and
`9 * x ^ 2 - 8 ≠ 0`. -/
theorem gaussMersennePoly_eval_binet_of_one_le {x : ℂ} (hx : 9 * x ^ 2 - 8 ≠ 0)
    {n : ℕ} (hn : 1 ≤ n) :
    (gaussMersennePoly n).eval x =
      (mersennePolyRoot1 x ^ n - mersennePolyRoot2 x ^ n) /
          (mersennePolyRoot1 x - mersennePolyRoot2 x) +
        Complex.I *
          ((mersennePolyRoot1 x ^ (n - 1) - mersennePolyRoot2 x ^ (n - 1)) /
            (mersennePolyRoot1 x - mersennePolyRoot2 x)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, gaussMersennePoly_succ_eq_mersennePoly, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, mersennePoly_eval_binet hx (k + 1),
    mersennePoly_eval_binet hx k]

private theorem gaussMersennePoly_cassini_aux (k : ℕ) :
    gaussMersennePoly (k + 2) * gaussMersennePoly k - gaussMersennePoly (k + 1) ^ 2 =
      Polynomial.C ((2 : ℂ) ^ ((k : ℤ) - 1) - (2 : ℂ) ^ (k : ℤ)) -
        Polynomial.C Complex.I * (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ ((k : ℤ) - 1))) := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, gaussMersennePoly_two, gaussMersennePoly_zero, gaussMersennePoly_one]
    have h0 : Polynomial.C (-Complex.I / 2) =
        -Polynomial.C (1 / 2 : ℂ) * Polynomial.C Complex.I := by
      rw [← map_neg, ← map_mul]
      congr 1
      ring
    have hc1 : Polynomial.C ((2 : ℂ) ^ ((0 : ℤ) - 1) - (2 : ℂ) ^ (0 : ℤ)) =
        -Polynomial.C (1 / 2 : ℂ) := by
      rw [← map_neg]
      congr 1
      norm_num
    have hc2 : Polynomial.C (3 * (2 : ℂ) ^ ((0 : ℤ) - 1)) = 3 * Polynomial.C (1 / 2 : ℂ) := by
      rw [← map_ofNat Polynomial.C 3, ← map_mul]
      congr 1
      norm_num
    have hc3 : (2 : ℂ[X]) * Polynomial.C (1 / 2 : ℂ) = 1 := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]
      norm_num
    rw [h0, hc1, hc2]
    linear_combination -Polynomial.C (1 / 2 : ℂ) * C_I_sq + hc3
  | succ m ih =>
    have hrec_step :
        gaussMersennePoly (m + 1 + 2) * gaussMersennePoly (m + 1) -
            gaussMersennePoly (m + 1 + 1) ^ 2 =
          2 * (gaussMersennePoly (m + 2) * gaussMersennePoly m -
            gaussMersennePoly (m + 1) ^ 2) := by
      have h3 := gaussMersennePoly_add_two (m + 1)
      have h2 := gaussMersennePoly_add_two m
      linear_combination gaussMersennePoly (m + 1) * h3 - gaussMersennePoly (m + 2) * h2
    rw [hrec_step, ih]
    have hz1 : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    have hz2 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
    rw [hz1, hz2]
    have hp1 : (2 : ℂ) * (2 : ℂ) ^ ((m : ℤ) - 1) = (2 : ℂ) ^ (m : ℤ) := by
      calc
        (2 : ℂ) * (2 : ℂ) ^ ((m : ℤ) - 1) = (2 : ℂ) ^ (1 + ((m : ℤ) - 1)) :=
          (zpow_one_add₀ (by norm_num : (2 : ℂ) ≠ 0) ((m : ℤ) - 1)).symm
        _ = (2 : ℂ) ^ (m : ℤ) := by congr 1; omega
    have hp2 : (2 : ℂ) * (2 : ℂ) ^ (m : ℤ) = (2 : ℂ) ^ ((m : ℤ) + 1) := by
      calc
        (2 : ℂ) * (2 : ℂ) ^ (m : ℤ) = (2 : ℂ) ^ (1 + (m : ℤ)) :=
          (zpow_one_add₀ (by norm_num : (2 : ℂ) ≠ 0) (m : ℤ)).symm
        _ = (2 : ℂ) ^ ((m : ℤ) + 1) := by congr 1; omega
    have hC1 :
        (2 : ℂ[X]) * Polynomial.C ((2 : ℂ) ^ ((m : ℤ) - 1) - (2 : ℂ) ^ (m : ℤ)) =
          Polynomial.C ((2 : ℂ) ^ (m : ℤ) - (2 : ℂ) ^ ((m : ℤ) + 1)) := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]
      congr 1
      linear_combination hp1 - hp2
    have hC2 :
        (2 : ℂ[X]) * Polynomial.C (3 * (2 : ℂ) ^ ((m : ℤ) - 1)) =
          Polynomial.C (3 * (2 : ℂ) ^ (m : ℤ)) := by
      rw [← map_ofNat Polynomial.C 2, ← map_mul]
      congr 1
      linear_combination 3 * hp1
    linear_combination hC1 - Polynomial.C Complex.I * Polynomial.X * hC2

/-- **Cassini's identity for `gaussMersennePoly`.** For every `1 ≤ n`,
`GM_{n + 1}(X) * GM_{n - 1}(X) - GM_n(X) ^ 2 =`
`(2 ^ (n - 2) - 2 ^ (n - 1)) - i * (X * 3 * 2 ^ (n - 2))`. -/
theorem gaussMersennePoly_cassini {n : ℕ} (hn : 1 ≤ n) :
    gaussMersennePoly (n + 1) * gaussMersennePoly (n - 1) - gaussMersennePoly n ^ 2 =
      Polynomial.C ((2 : ℂ) ^ ((n : ℤ) - 2) - (2 : ℂ) ^ ((n : ℤ) - 1)) -
        Polynomial.C Complex.I * (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ ((n : ℤ) - 2))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hsub2 : ((k + 1 : ℕ) : ℤ) - 2 = (k : ℤ) - 1 := by omega
  have hsub1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
  rw [Nat.add_sub_cancel, hsub2, hsub1]
  exact gaussMersennePoly_cassini_aux k

/-- Natural-exponent specialization of `gaussMersennePoly_cassini` for `2 ≤ n`. -/
theorem gaussMersennePoly_cassini_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    gaussMersennePoly (n + 1) * gaussMersennePoly (n - 1) - gaussMersennePoly n ^ 2 =
      Polynomial.C ((2 : ℂ) ^ (n - 2) - (2 : ℂ) ^ (n - 1)) -
        Polynomial.C Complex.I * (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ (n - 2))) := by
  rw [gaussMersennePoly_cassini (by omega : 1 ≤ n)]
  have h2 : (n : ℤ) - 2 = ((n - 2 : ℕ) : ℤ) := by omega
  have h1 : (n : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [h2, h1, zpow_natCast, zpow_natCast]

/-! ### Generalized `k`-Gaussian Mersenne polynomials -/

/-- The generalized `k`-Gaussian Mersenne polynomial `GM_n^{(k)}(X) ∈ ℂ[X]`, defined via
Euclidean division of `n` by `k` as `GM_{n / k}(X) ^ (k - n % k) * GM_{n / k + 1}(X) ^ (n % k)`. -/
noncomputable def genGaussMersennePoly (k n : ℕ) : ℂ[X] :=
  gaussMersennePoly (n / k) ^ (k - n % k) * gaussMersennePoly (n / k + 1) ^ (n % k)

/-- Definitional formula for `genGaussMersennePoly`. -/
theorem genGaussMersennePoly_def (k n : ℕ) :
    genGaussMersennePoly k n =
      gaussMersennePoly (n / k) ^ (k - n % k) * gaussMersennePoly (n / k + 1) ^ (n % k) :=
  rfl

/-- **Euclidean-division factorization of `genGaussMersennePoly`.** Whenever `n = s * k + r` with
`r < k`, `GM_n^{(k)}(X) = GM_s(X) ^ (k - r) * GM_{s + 1}(X) ^ r`. -/
theorem genGaussMersennePoly_eq_gaussMersennePoly_pow {k n s r : ℕ}
    (hn : n = s * k + r) (hr : r < k) :
    genGaussMersennePoly k n =
      gaussMersennePoly s ^ (k - r) * gaussMersennePoly (s + 1) ^ r := by
  subst hn
  have hk : 0 < k := Nat.zero_lt_of_lt hr
  have hdiv : (s * k + r) / k = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (s * k + r) % k = r := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  rw [genGaussMersennePoly_def, hdiv, hmod]

/-- **Complex Binet quotient product evaluation of `genGaussMersennePoly`.** Whenever
`n = s * k + r` with `r < k` and `9 * x ^ 2 - 8 ≠ 0`, `GM_n^{(k)}(x)` evaluates to the product of
the `(k - r)`-th and `r`-th powers of the Gaussian Mersenne Binet quotients at `s` and `s + 1`. -/
theorem genGaussMersennePoly_eval_binet {k n s r : ℕ} (hn : n = s * k + r) (hr : r < k)
    {x : ℂ} (hx : 9 * x ^ 2 - 8 ≠ 0) :
    (genGaussMersennePoly k n).eval x =
      (((mersennePolyRoot1 x ^ (s : ℤ) - mersennePolyRoot2 x ^ (s : ℤ)) +
          Complex.I *
            (mersennePolyRoot1 x ^ ((s : ℤ) - 1) - mersennePolyRoot2 x ^ ((s : ℤ) - 1))) /
          (mersennePolyRoot1 x - mersennePolyRoot2 x)) ^ (k - r) *
        (((mersennePolyRoot1 x ^ ((s : ℤ) + 1) - mersennePolyRoot2 x ^ ((s : ℤ) + 1)) +
            Complex.I *
              (mersennePolyRoot1 x ^ (s : ℤ) - mersennePolyRoot2 x ^ (s : ℤ))) /
            (mersennePolyRoot1 x - mersennePolyRoot2 x)) ^ r := by
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn hr, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_pow, gaussMersennePoly_eval_binet hx s,
    gaussMersennePoly_eval_binet hx (s + 1)]
  push_cast
  rw [add_sub_cancel_right]
  congr 1
  · congr 1
    ring
  · congr 1
    ring

/-- At `k = 1`, `genGaussMersennePoly 1 n` coincides with `gaussMersennePoly n`. -/
@[simp, grind =]
theorem genGaussMersennePoly_one (n : ℕ) :
    genGaussMersennePoly 1 n = gaussMersennePoly n := by
  simp [genGaussMersennePoly_def, Nat.mod_one]

/-- Whenever `n < k`, `genGaussMersennePoly k n` equals the constant polynomial
`C ((-i / 2) ^ (k - n))`. -/
theorem genGaussMersennePoly_eq_pow_of_lt {k n : ℕ} (h : n < k) :
    genGaussMersennePoly k n = Polynomial.C ((-Complex.I / 2) ^ (k - n)) := by
  have hn : n = 0 * k + n := by simp
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn h, gaussMersennePoly_zero,
    gaussMersennePoly_one, one_pow, mul_one, ← map_pow]

/-- Diagonal identity `GM_k^{(k)}(X) = 1` for every `k : ℕ`. -/
theorem genGaussMersennePoly_self (k : ℕ) :
    genGaussMersennePoly k k = 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [genGaussMersennePoly_def]
  · have hn : k = 1 * k + 0 := by simp
    rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn (Nat.pos_of_ne_zero hk)]
    simp

/-- Superdiagonal identity `GM_{k + 1}^{(k)}(X) = 3 * X + i` for every `2 ≤ k`. -/
theorem genGaussMersennePoly_add_one_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    genGaussMersennePoly k (k + 1) = 3 * Polynomial.X + Polynomial.C Complex.I := by
  have hn : k + 1 = 1 * k + 1 := by ring
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn (by omega), gaussMersennePoly_one,
    gaussMersennePoly_two]
  simp

/-- Second superdiagonal identity `GM_{k + 2}^{(k)}(X) = (9 * X ^ 2 - 1) + i * (6 * X)` for
every `3 ≤ k`. -/
theorem genGaussMersennePoly_add_two_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    genGaussMersennePoly k (k + 2) =
      (9 * Polynomial.X ^ 2 - 1) + Polynomial.C Complex.I * (6 * Polynomial.X) := by
  have hn : k + 2 = 1 * k + 2 := by ring
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn (by omega), gaussMersennePoly_one,
    gaussMersennePoly_two, one_pow, one_mul]
  linear_combination C_I_sq

/-! ### Explicit low-index polynomials (`k ∈ {1..5}`, `n ∈ {0..5}`) and discrepancy witnesses -/

/-- Value `GM_0^{(1)}(X) = -i / 2`. -/
theorem genGaussMersennePoly_one_zero :
    genGaussMersennePoly 1 0 = Polynomial.C (-Complex.I / 2) := by
  rw [genGaussMersennePoly_one, gaussMersennePoly_zero]

/-- Value `GM_1^{(1)}(X) = 1`. -/
theorem genGaussMersennePoly_one_one : genGaussMersennePoly 1 1 = 1 :=
  genGaussMersennePoly_self 1

/-- Value `GM_2^{(1)}(X) = 3 X + i`. -/
theorem genGaussMersennePoly_one_two :
    genGaussMersennePoly 1 2 = 3 * Polynomial.X + Polynomial.C Complex.I := by
  rw [genGaussMersennePoly_one, gaussMersennePoly_two]

/-- Value `GM_3^{(1)}(X) = (9 X^2 - 2) + i (3 X)`. -/
theorem genGaussMersennePoly_one_three :
    genGaussMersennePoly 1 3 =
      (9 * Polynomial.X ^ 2 - 2) + Polynomial.C Complex.I * (3 * Polynomial.X) := by
  rw [genGaussMersennePoly_one, gaussMersennePoly_three]

/-- Value `GM_4^{(1)}(X) = (27 X^3 - 12 X) + i (9 X^2 - 2)`. -/
theorem genGaussMersennePoly_one_four :
    genGaussMersennePoly 1 4 =
      (27 * Polynomial.X ^ 3 - 12 * Polynomial.X) +
        Polynomial.C Complex.I * (9 * Polynomial.X ^ 2 - 2) := by
  rw [genGaussMersennePoly_one, gaussMersennePoly_four]

/-- Value `GM_5^{(1)}(X) = (81 X^4 - 54 X^2 + 4) + i (27 X^3 - 12 X)`. -/
theorem genGaussMersennePoly_one_five :
    genGaussMersennePoly 1 5 =
      (81 * Polynomial.X ^ 4 - 54 * Polynomial.X ^ 2 + 4) +
        Polynomial.C Complex.I * (27 * Polynomial.X ^ 3 - 12 * Polynomial.X) := by
  rw [genGaussMersennePoly_one, gaussMersennePoly_five]

private theorem neg_I_div_two_sq : (-Complex.I / 2) ^ 2 = -1 / 4 := by
  norm_num [sq, div_mul_div_comm]

private theorem neg_I_div_two_pow_three : (-Complex.I / 2) ^ 3 = Complex.I / 8 := by
  calc
    (-Complex.I / 2) ^ 3 = (-Complex.I / 2) ^ 2 * (-Complex.I / 2) := by ring
    _ = (-1 / 4) * (-Complex.I / 2) := by rw [neg_I_div_two_sq]
    _ = Complex.I / 8 := by ring

private theorem neg_I_div_two_pow_four : (-Complex.I / 2) ^ 4 = 1 / 16 := by
  calc
    (-Complex.I / 2) ^ 4 = ((-Complex.I / 2) ^ 2) ^ 2 := by ring
    _ = (-1 / 4 : ℂ) ^ 2 := by rw [neg_I_div_two_sq]
    _ = 1 / 16 := by norm_num

private theorem neg_I_div_two_pow_five : (-Complex.I / 2) ^ 5 = -Complex.I / 32 := by
  calc
    (-Complex.I / 2) ^ 5 = (-Complex.I / 2) ^ 4 * (-Complex.I / 2) := by ring
    _ = (1 / 16 : ℂ) * (-Complex.I / 2) := by rw [neg_I_div_two_pow_four]
    _ = -Complex.I / 32 := by ring

/-- Value `GM_0^{(2)}(X) = -1 / 4`. -/
theorem genGaussMersennePoly_two_zero :
    genGaussMersennePoly 2 0 = Polynomial.C (-1 / 4) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_sq]

/-- Value `GM_1^{(2)}(X) = -i / 2`. -/
theorem genGaussMersennePoly_two_one :
    genGaussMersennePoly 2 1 = Polynomial.C (-Complex.I / 2) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), pow_one]

/-- Value `GM_2^{(2)}(X) = 1`. -/
theorem genGaussMersennePoly_two_two : genGaussMersennePoly 2 2 = 1 :=
  genGaussMersennePoly_self 2

/-- Value `GM_3^{(2)}(X) = 3 X + i`. -/
theorem genGaussMersennePoly_two_three :
    genGaussMersennePoly 2 3 = 3 * Polynomial.X + Polynomial.C Complex.I :=
  genGaussMersennePoly_add_one_of_two_le (by decide)

/-- Value `GM_4^{(2)}(X) = (9 X^2 - 1) + i (6 X)`. -/
theorem genGaussMersennePoly_two_four :
    genGaussMersennePoly 2 4 =
      (9 * Polynomial.X ^ 2 - 1) + Polynomial.C Complex.I * (6 * Polynomial.X) := by
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow (s := 2) (r := 0) rfl (by decide),
    gaussMersennePoly_two, pow_zero, mul_one]
  linear_combination C_I_sq

/-- Value `GM_5^{(2)}(X) = (27 X^3 - 9 X) + i (18 X^2 - 2)`. -/
theorem genGaussMersennePoly_two_five :
    genGaussMersennePoly 2 5 =
      (27 * Polynomial.X ^ 3 - 9 * Polynomial.X) +
        Polynomial.C Complex.I * (18 * Polynomial.X ^ 2 - 2) := by
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow (s := 2) (r := 1) rfl (by decide),
    gaussMersennePoly_two, gaussMersennePoly_three, pow_one, pow_one]
  linear_combination (3 * Polynomial.X) * C_I_sq

/-- Value `GM_0^{(3)}(X) = i / 8`. -/
theorem genGaussMersennePoly_three_zero :
    genGaussMersennePoly 3 0 = Polynomial.C (Complex.I / 8) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_pow_three]

/-- Value `GM_1^{(3)}(X) = -1 / 4`. -/
theorem genGaussMersennePoly_three_one :
    genGaussMersennePoly 3 1 = Polynomial.C (-1 / 4) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_sq]

/-- Value `GM_2^{(3)}(X) = -i / 2`. -/
theorem genGaussMersennePoly_three_two :
    genGaussMersennePoly 3 2 = Polynomial.C (-Complex.I / 2) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), pow_one]

/-- Value `GM_3^{(3)}(X) = 1`. -/
theorem genGaussMersennePoly_three_three : genGaussMersennePoly 3 3 = 1 :=
  genGaussMersennePoly_self 3

/-- Value `GM_4^{(3)}(X) = 3 X + i`. -/
theorem genGaussMersennePoly_three_four :
    genGaussMersennePoly 3 4 = 3 * Polynomial.X + Polynomial.C Complex.I :=
  genGaussMersennePoly_add_one_of_two_le (by decide)

/-- Value `GM_5^{(3)}(X) = (9 X^2 - 1) + i (6 X)`. -/
theorem genGaussMersennePoly_three_five :
    genGaussMersennePoly 3 5 =
      (9 * Polynomial.X ^ 2 - 1) + Polynomial.C Complex.I * (6 * Polynomial.X) :=
  genGaussMersennePoly_add_two_of_three_le (by decide)

/-- Value `GM_0^{(4)}(X) = 1 / 16`. -/
theorem genGaussMersennePoly_four_zero :
    genGaussMersennePoly 4 0 = Polynomial.C (1 / 16) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_pow_four]

/-- Value `GM_1^{(4)}(X) = i / 8`. -/
theorem genGaussMersennePoly_four_one :
    genGaussMersennePoly 4 1 = Polynomial.C (Complex.I / 8) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_pow_three]

/-- Value `GM_2^{(4)}(X) = -1 / 4`. -/
theorem genGaussMersennePoly_four_two :
    genGaussMersennePoly 4 2 = Polynomial.C (-1 / 4) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_sq]

/-- Value `GM_3^{(4)}(X) = -i / 2`. -/
theorem genGaussMersennePoly_four_three :
    genGaussMersennePoly 4 3 = Polynomial.C (-Complex.I / 2) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), pow_one]

/-- Value `GM_4^{(4)}(X) = 1`. -/
theorem genGaussMersennePoly_four_four : genGaussMersennePoly 4 4 = 1 :=
  genGaussMersennePoly_self 4

/-- Value `GM_5^{(4)}(X) = 3 X + i`. -/
theorem genGaussMersennePoly_four_five :
    genGaussMersennePoly 4 5 = 3 * Polynomial.X + Polynomial.C Complex.I :=
  genGaussMersennePoly_add_one_of_two_le (by decide)

/-- Value `GM_0^{(5)}(X) = -i / 32`. -/
theorem genGaussMersennePoly_five_zero :
    genGaussMersennePoly 5 0 = Polynomial.C (-Complex.I / 32) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_pow_five]

/-- Value `GM_1^{(5)}(X) = 1 / 16`. -/
theorem genGaussMersennePoly_five_one :
    genGaussMersennePoly 5 1 = Polynomial.C (1 / 16) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_pow_four]

/-- Value `GM_2^{(5)}(X) = i / 8`. -/
theorem genGaussMersennePoly_five_two :
    genGaussMersennePoly 5 2 = Polynomial.C (Complex.I / 8) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_pow_three]

/-- Value `GM_3^{(5)}(X) = -1 / 4`. -/
theorem genGaussMersennePoly_five_three :
    genGaussMersennePoly 5 3 = Polynomial.C (-1 / 4) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), neg_I_div_two_sq]

/-- Value `GM_4^{(5)}(X) = -i / 2`. -/
theorem genGaussMersennePoly_five_four :
    genGaussMersennePoly 5 4 = Polynomial.C (-Complex.I / 2) := by
  rw [genGaussMersennePoly_eq_pow_of_lt (by decide), pow_one]

/-- Value `GM_5^{(5)}(X) = 1`. -/
theorem genGaussMersennePoly_five_five : genGaussMersennePoly 5 5 = 1 :=
  genGaussMersennePoly_self 5

/-- Discrepancy witness showing `GM_3^{(5)}(X) ≠ -i / 4`. -/
theorem genGaussMersennePoly_five_three_ne_paper_typo :
    genGaussMersennePoly 5 3 ≠ Polynomial.C (-Complex.I / 4) := by
  rw [genGaussMersennePoly_five_three]
  intro h
  have heval := congrArg (fun p : ℂ[X] ↦ (p.eval 0).re) h
  norm_num at heval

/-- Discrepancy witness showing `GM_5^{(2)}(X) ≠ (27 X^3 - 3 X^2 - 6 X) + i (18 X^2 - 2)`. -/
theorem genGaussMersennePoly_two_five_ne_paper_typo :
    genGaussMersennePoly 2 5 ≠
      (27 * Polynomial.X ^ 3 - 3 * Polynomial.X ^ 2 - 6 * Polynomial.X) +
        Polynomial.C Complex.I * (18 * Polynomial.X ^ 2 - 2) := by
  rw [genGaussMersennePoly_two_five]
  intro h
  have heval := congrArg (fun p : ℂ[X] ↦ (p.eval (-1)).re) h
  norm_num at heval

/-! ### Power, recurrence, difference, and Cassini identities for `genGaussMersennePoly` -/

/-- Multiple-index power identity `GM_{k * n}^{(k)}(X) = GM_n(X) ^ k` for all `k, n : ℕ`. -/
theorem genGaussMersennePoly_mul (k n : ℕ) :
    genGaussMersennePoly k (k * n) = gaussMersennePoly n ^ k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp [genGaussMersennePoly_def]
  · have hn : k * n = n * k + 0 := by ring
    rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn (Nat.pos_of_ne_zero hk)]
    simp

/-- Right-multiple-index power identity `GM_{n * k}^{(k)}(X) = GM_n(X) ^ k` for all `k, n : ℕ`. -/
theorem genGaussMersennePoly_mul_right (k n : ℕ) :
    genGaussMersennePoly k (n * k) = gaussMersennePoly n ^ k := by
  rw [Nat.mul_comm, genGaussMersennePoly_mul]

/-- Three-term step relation
`GM_{s * n + 1}^{(s)}(X) = 3 * X * GM_{s * n}^{(s)}(X) - 2 * GM_{s * n - 1}^{(s)}(X)`
for all `1 ≤ n` and `1 ≤ s`. -/
theorem genGaussMersennePoly_mul_add_one {n s : ℕ} (hn : 1 ≤ n) (hs : 1 ≤ s) :
    genGaussMersennePoly s (s * n + 1) =
      3 * Polynomial.X * genGaussMersennePoly s (s * n) -
        2 * genGaussMersennePoly s (s * n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rcases eq_or_lt_of_le hs with rfl | hs2
  · simp only [one_mul, genGaussMersennePoly_one]
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub, show m + 1 + 1 = m + 2 from rfl, gaussMersennePoly_add_two]
  · have h1 : s * (m + 1) + 1 = (m + 1) * s + 1 := by ring
    have hprev : s * (m + 1) - 1 = m * s + (s - 1) := by
      have hsplit : s * (m + 1) = m * s + s := by ring
      omega
    have hpow : gaussMersennePoly (m + 1) ^ s =
        gaussMersennePoly (m + 1) ^ (s - 1) * gaussMersennePoly (m + 1) := by
      conv_lhs => rw [show s = s - 1 + 1 by omega]
      rw [pow_succ]
    rw [genGaussMersennePoly_eq_gaussMersennePoly_pow h1 hs2, genGaussMersennePoly_mul,
      genGaussMersennePoly_eq_gaussMersennePoly_pow hprev (by omega : s - 1 < s),
      show s - (s - 1) = 1 by omega, pow_one, hpow,
      show m + 1 + 1 = m + 2 from rfl, gaussMersennePoly_add_two]
    ring

/-- Even-index specialization `GM_{2 * n}^{(2)}(X) = GM_n(X) ^ 2`. -/
theorem genGaussMersennePoly_two_two_mul (n : ℕ) :
    genGaussMersennePoly 2 (2 * n) = gaussMersennePoly n ^ 2 :=
  genGaussMersennePoly_mul 2 n

/-- Odd-index specialization `GM_{2 * n + 1}^{(2)}(X) = GM_n(X) * GM_{n + 1}(X)`. -/
theorem genGaussMersennePoly_two_two_mul_add_one (n : ℕ) :
    genGaussMersennePoly 2 (2 * n + 1) = gaussMersennePoly n * gaussMersennePoly (n + 1) := by
  have hn : 2 * n + 1 = n * 2 + 1 := by ring
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn (by decide)]
  simp

/-- Three-term step specialization for `k = 2`: for `1 ≤ n`,
`GM_{2 * n + 1}^{(2)}(X) = 3 * X * GM_{2 * n}^{(2)}(X) - 2 * GM_{2 * n - 1}^{(2)}(X)`. -/
theorem genGaussMersennePoly_two_recurrence {n : ℕ} (hn : 1 ≤ n) :
    genGaussMersennePoly 2 (2 * n + 1) =
      3 * Polynomial.X * genGaussMersennePoly 2 (2 * n) -
        2 * genGaussMersennePoly 2 (2 * n - 1) :=
  genGaussMersennePoly_mul_add_one hn (by decide)

/-- Multiple-of-three specialization `GM_{3 * n}^{(3)}(X) = GM_n(X) ^ 3`. -/
theorem genGaussMersennePoly_three_three_mul (n : ℕ) :
    genGaussMersennePoly 3 (3 * n) = gaussMersennePoly n ^ 3 :=
  genGaussMersennePoly_mul 3 n

/-- Remainder-one specialization `GM_{3 * n + 1}^{(3)}(X) = GM_n(X) ^ 2 * GM_{n + 1}(X)`. -/
theorem genGaussMersennePoly_three_three_mul_add_one (n : ℕ) :
    genGaussMersennePoly 3 (3 * n + 1) =
      gaussMersennePoly n ^ 2 * gaussMersennePoly (n + 1) := by
  have hn : 3 * n + 1 = n * 3 + 1 := by ring
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn (by decide)]
  simp

/-- Three-term step specialization for `k = 3`: for `1 ≤ n`,
`GM_{3 * n + 1}^{(3)}(X) = 3 * X * GM_{3 * n}^{(3)}(X) - 2 * GM_{3 * n - 1}^{(3)}(X)`. -/
theorem genGaussMersennePoly_three_recurrence {n : ℕ} (hn : 1 ≤ n) :
    genGaussMersennePoly 3 (3 * n + 1) =
      3 * Polynomial.X * genGaussMersennePoly 3 (3 * n) -
        2 * genGaussMersennePoly 3 (3 * n - 1) :=
  genGaussMersennePoly_mul_add_one hn (by decide)

/-- Remainder-two specialization `GM_{3 * n + 2}^{(3)}(X) = GM_n(X) * GM_{n + 1}(X) ^ 2`. -/
theorem genGaussMersennePoly_three_three_mul_add_two (n : ℕ) :
    genGaussMersennePoly 3 (3 * n + 2) =
      gaussMersennePoly n * gaussMersennePoly (n + 1) ^ 2 := by
  have hn : 3 * n + 2 = n * 3 + 2 := by ring
  rw [genGaussMersennePoly_eq_gaussMersennePoly_pow hn (by decide)]
  simp

/-- Consecutive `k`-th power difference identity
`GM_{s + 1}(X) ^ k - GM_s(X) ^ k = GM_{s * k + k}^{(k)}(X) - GM_{s * k}^{(k)}(X)`. -/
theorem gaussMersennePoly_succ_pow_sub_pow (k s : ℕ) :
    gaussMersennePoly (s + 1) ^ k - gaussMersennePoly s ^ k =
      genGaussMersennePoly k (s * k + k) - genGaussMersennePoly k (s * k) := by
  have h : s * k + k = (s + 1) * k := by ring
  rw [h, genGaussMersennePoly_mul_right, genGaussMersennePoly_mul_right]

/-- **Shifted Cassini identity for `2`-Gaussian Mersenne polynomials.** Whenever `1 < n + m`,
`GM_{2(n + m - 1)}^{(2)}(X) - GM_{n + m}(X) * GM_{n + m - 2}(X) =
(2 ^ (n + m - 2) - 2 ^ (n + m - 3)) + i * (X * 3 * 2 ^ (n + m - 3))`. -/
theorem genGaussMersennePoly_two_sub_mul {n m : ℕ} (hnm : 1 < n + m) :
    genGaussMersennePoly 2 (2 * (n + m - 1)) -
        gaussMersennePoly (n + m) * gaussMersennePoly (n + m - 2) =
      Polynomial.C ((2 : ℂ) ^ ((n : ℤ) + m - 2) - (2 : ℂ) ^ ((n : ℤ) + m - 3)) +
        Polynomial.C Complex.I *
          (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ ((n : ℤ) + m - 3))) := by
  have h1 : 1 ≤ n + m - 1 := by omega
  have hsucc : n + m - 1 + 1 = n + m := by omega
  have hpred : n + m - 1 - 1 = n + m - 2 := by omega
  have hcass := gaussMersennePoly_cassini (n := n + m - 1) h1
  rw [hsucc, hpred] at hcass
  have hz2 : ((n + m - 1 : ℕ) : ℤ) - 2 = (n : ℤ) + m - 3 := by omega
  have hz1 : ((n + m - 1 : ℕ) : ℤ) - 1 = (n : ℤ) + m - 2 := by omega
  rw [hz2, hz1] at hcass
  rw [genGaussMersennePoly_two_two_mul]
  have hneg :
      -Polynomial.C ((2 : ℂ) ^ ((n : ℤ) + m - 3) - (2 : ℂ) ^ ((n : ℤ) + m - 2)) =
        Polynomial.C ((2 : ℂ) ^ ((n : ℤ) + m - 2) - (2 : ℂ) ^ ((n : ℤ) + m - 3)) := by
    rw [← map_neg, neg_sub]
  linear_combination -hcass + hneg

/-- Counterexample at `n = 2, m = 1` (`1 < 2 + 1`) showing that the unshifted exponents
`n + m - 1` and `n + m - 2` do not match
`GM_{2(n + m - 1)}^{(2)}(X) - GM_{n + m}(X) * GM_{n + m - 2}(X)`. -/
theorem genGaussMersennePoly_two_sub_mul_typo_counterexample :
    (1 < 2 + 1) ∧
      genGaussMersennePoly 2 (2 * (2 + 1 - 1)) -
          gaussMersennePoly (2 + 1) * gaussMersennePoly (2 + 1 - 2) ≠
        Polynomial.C ((2 : ℂ) ^ ((2 : ℤ) + 1 - 1) - (2 : ℂ) ^ ((2 : ℤ) + 1 - 2)) +
          Polynomial.C Complex.I *
            (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ ((2 : ℤ) + 1 - 2))) := by
  refine ⟨by decide, ?_⟩
  rw [genGaussMersennePoly_two_sub_mul (n := 2) (m := 1) (by decide)]
  intro h
  have heval := congrArg (fun p : ℂ[X] ↦ (p.eval 0).re) h
  norm_num at heval

private theorem genGaussMersennePoly_cassini_block {q k r : ℕ} (hq : 2 ≤ q) (hk : 2 ≤ k)
    (hr : r < k) :
    genGaussMersennePoly k (q * k + r - 1) ^ 2 -
        genGaussMersennePoly k (q * k + r) * genGaussMersennePoly k (q * k + r - 2) =
      if r = 1 then
        gaussMersennePoly q ^ (2 * k - 2) *
          (Polynomial.C ((2 : ℂ) ^ (q - 1) - (2 : ℂ) ^ (q - 2)) +
            Polynomial.C Complex.I * (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ (q - 2))))
      else 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ q)
  rcases r with _ | _ | r'
  · -- Case `r = 0`: `N = (m + 1) * k`
    rw [ite_eq_right (by decide : (0 : ℕ) ≠ 1), Nat.add_zero]
    have h1 : (m + 1) * k - 1 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := Nat.succ_mul m k
      omega
    have h2 : (m + 1) * k - 2 = m * k + (k - 2) := by
      have hmul : (m + 1) * k = m * k + k := Nat.succ_mul m k
      omega
    rw [h1, h2, genGaussMersennePoly_mul_right,
      genGaussMersennePoly_eq_gaussMersennePoly_pow rfl (by omega : k - 1 < k),
      genGaussMersennePoly_eq_gaussMersennePoly_pow rfl (by omega : k - 2 < k),
      show k - (k - 1) = 1 by omega, show k - (k - 2) = 2 by omega]
    have hpow : gaussMersennePoly (m + 1) ^ k * gaussMersennePoly (m + 1) ^ (k - 2) =
        (gaussMersennePoly (m + 1) ^ (k - 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    calc
      (gaussMersennePoly m ^ 1 * gaussMersennePoly (m + 1) ^ (k - 1)) ^ 2 -
          gaussMersennePoly (m + 1) ^ k *
            (gaussMersennePoly m ^ 2 * gaussMersennePoly (m + 1) ^ (k - 2))
        = gaussMersennePoly m ^ 2 *
            ((gaussMersennePoly (m + 1) ^ (k - 1)) ^ 2 -
              gaussMersennePoly (m + 1) ^ k * gaussMersennePoly (m + 1) ^ (k - 2)) := by ring
      _ = 0 := by rw [hpow, sub_self, mul_zero]
  · -- Case `r = 1`: `N = (m + 1) * k + 1`
    rw [Nat.zero_add] at hr ⊢
    rw [ite_eq_left rfl]
    have h1 : (m + 1) * k + 1 - 1 = (m + 1) * k := by omega
    have h2 : (m + 1) * k + 1 - 2 = m * k + (k - 1) := by
      have hmul : (m + 1) * k = m * k + k := Nat.succ_mul m k
      omega
    rw [h1, h2, genGaussMersennePoly_eq_gaussMersennePoly_pow rfl hr,
      genGaussMersennePoly_mul_right,
      genGaussMersennePoly_eq_gaussMersennePoly_pow rfl (by omega : k - 1 < k),
      show k - (k - 1) = 1 by omega, pow_one, pow_one, Nat.add_sub_cancel]
    have hcass := gaussMersennePoly_cassini_of_two_le hq
    rw [Nat.add_sub_cancel] at hcass
    have hpow1 : (gaussMersennePoly (m + 1) ^ (k - 1)) ^ 2 =
        gaussMersennePoly (m + 1) ^ (2 * k - 2) := by
      rw [← pow_mul]
      congr 1
      omega
    have hpow2 : (gaussMersennePoly (m + 1) ^ k) ^ 2 =
        gaussMersennePoly (m + 1) ^ (2 * k - 2) * gaussMersennePoly (m + 1) ^ 2 := by
      rw [← pow_mul, ← pow_add]
      congr 1
      omega
    have hneg :
        -Polynomial.C ((2 : ℂ) ^ (m + 1 - 2) - (2 : ℂ) ^ m) =
          Polynomial.C ((2 : ℂ) ^ m - (2 : ℂ) ^ (m + 1 - 2)) := by
      rw [← map_neg, neg_sub]
    calc
      (gaussMersennePoly (m + 1) ^ k) ^ 2 -
          gaussMersennePoly (m + 1) ^ (k - 1) * gaussMersennePoly (m + 1 + 1) *
            (gaussMersennePoly m * gaussMersennePoly (m + 1) ^ (k - 1))
        = (gaussMersennePoly (m + 1) ^ k) ^ 2 -
            (gaussMersennePoly (m + 1) ^ (k - 1)) ^ 2 *
              (gaussMersennePoly (m + 1 + 1) * gaussMersennePoly m) := by ring
      _ = gaussMersennePoly (m + 1) ^ (2 * k - 2) * gaussMersennePoly (m + 1) ^ 2 -
            gaussMersennePoly (m + 1) ^ (2 * k - 2) *
              (gaussMersennePoly (m + 1 + 1) * gaussMersennePoly m) := by
          rw [hpow1, hpow2]
      _ = gaussMersennePoly (m + 1) ^ (2 * k - 2) *
            (-(gaussMersennePoly (m + 1 + 1) * gaussMersennePoly m -
              gaussMersennePoly (m + 1) ^ 2)) := by ring
      _ = gaussMersennePoly (m + 1) ^ (2 * k - 2) *
            (Polynomial.C ((2 : ℂ) ^ m - (2 : ℂ) ^ (m + 1 - 2)) +
              Polynomial.C Complex.I *
                (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ (m + 1 - 2)))) := by
          rw [hcass]
          linear_combination gaussMersennePoly (m + 1) ^ (2 * k - 2) * hneg
  · -- Case `r = r' + 2`: `N = (m + 1) * k + (r' + 2)`
    rw [ite_eq_right (by omega : r' + 2 ≠ 1)]
    have h1 : (m + 1) * k + (r' + 2) - 1 = (m + 1) * k + (r' + 1) := by omega
    have h2 : (m + 1) * k + (r' + 2) - 2 = (m + 1) * k + r' := by omega
    rw [h1, h2, genGaussMersennePoly_eq_gaussMersennePoly_pow rfl hr,
      genGaussMersennePoly_eq_gaussMersennePoly_pow rfl (by omega : r' + 1 < k),
      genGaussMersennePoly_eq_gaussMersennePoly_pow rfl (by omega : r' < k)]
    have hpowM : gaussMersennePoly (m + 1) ^ (k - (r' + 2)) *
        gaussMersennePoly (m + 1) ^ (k - r') =
          (gaussMersennePoly (m + 1) ^ (k - (r' + 1))) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    have hpowM1 : gaussMersennePoly (m + 1 + 1) ^ (r' + 2) *
        gaussMersennePoly (m + 1 + 1) ^ r' =
          (gaussMersennePoly (m + 1 + 1) ^ (r' + 1)) ^ 2 := by
      rw [← pow_add, ← pow_mul]
      congr 1
      omega
    calc
      (gaussMersennePoly (m + 1) ^ (k - (r' + 1)) *
            gaussMersennePoly (m + 1 + 1) ^ (r' + 1)) ^ 2 -
          gaussMersennePoly (m + 1) ^ (k - (r' + 2)) *
            gaussMersennePoly (m + 1 + 1) ^ (r' + 2) *
            (gaussMersennePoly (m + 1) ^ (k - r') * gaussMersennePoly (m + 1 + 1) ^ r')
        = (gaussMersennePoly (m + 1) ^ (k - (r' + 1))) ^ 2 *
            (gaussMersennePoly (m + 1 + 1) ^ (r' + 1)) ^ 2 -
          (gaussMersennePoly (m + 1) ^ (k - (r' + 2)) *
            gaussMersennePoly (m + 1) ^ (k - r')) *
            (gaussMersennePoly (m + 1 + 1) ^ (r' + 2) *
              gaussMersennePoly (m + 1 + 1) ^ r') := by ring
      _ = 0 := by rw [hpowM, hpowM1, sub_self]

/-- **Periodic Cassini identity for `genGaussMersennePoly` across all shifts `a : ℕ`.** For
`2 ≤ n`, `2 ≤ k`, and any `a : ℕ`, `GM_{n * k + a - 1}^{(k)}(X) ^ 2 -
GM_{n * k + a}^{(k)}(X) * GM_{n * k + a - 2}^{(k)}(X)` equals
`GM_{n + a / k}(X) ^ (2 * k - 2) * ((2 ^ (n + a / k - 1) - 2 ^ (n + a / k - 2)) +
i * (X * 3 * 2 ^ (n + a / k - 2)))` when `a % k = 1`, and `0` otherwise. -/
theorem genGaussMersennePoly_cassini_general {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (a : ℕ) :
    genGaussMersennePoly k (n * k + a - 1) ^ 2 -
        genGaussMersennePoly k (n * k + a) * genGaussMersennePoly k (n * k + a - 2) =
      if a % k = 1 then
        gaussMersennePoly (n + a / k) ^ (2 * k - 2) *
          (Polynomial.C ((2 : ℂ) ^ (n + a / k - 1) - (2 : ℂ) ^ (n + a / k - 2)) +
            Polynomial.C Complex.I *
              (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ (n + a / k - 2))))
      else 0 := by
  have hdecomp : n * k + a = (n + a / k) * k + a % k := by
    have hdiv := (Nat.div_add_mod a k).symm
    calc
      n * k + a = n * k + (k * (a / k) + a % k) := by rw [← hdiv]
      _ = (n + a / k) * k + a % k := by ring
  have hq : 2 ≤ n + a / k := Nat.le_trans hn (Nat.le_add_right n (a / k))
  rw [hdecomp]
  exact genGaussMersennePoly_cassini_block hq hk (Nat.mod_lt a (by omega))

/-- **Cassini's identity for `genGaussMersennePoly` on a single `k`-block `a ≤ k`.** For `2 ≤ n`,
`2 ≤ k`, and `a ≤ k`, `GM_{n * k + a - 1}^{(k)}(X) ^ 2 -
GM_{n * k + a}^{(k)}(X) * GM_{n * k + a - 2}^{(k)}(X)` equals
`GM_n(X) ^ (2 * k - 2) * ((2 ^ (n - 1) - 2 ^ (n - 2)) + i * (X * 3 * 2 ^ (n - 2)))` if `a = 1`,
and `0` otherwise. -/
theorem genGaussMersennePoly_cassini {n k a : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (ha : a ≤ k) :
    genGaussMersennePoly k (n * k + a - 1) ^ 2 -
        genGaussMersennePoly k (n * k + a) * genGaussMersennePoly k (n * k + a - 2) =
      if a = 1 then
        gaussMersennePoly n ^ (2 * k - 2) *
          (Polynomial.C ((2 : ℂ) ^ (n - 1) - (2 : ℂ) ^ (n - 2)) +
            Polynomial.C Complex.I * (Polynomial.X * Polynomial.C (3 * (2 : ℂ) ^ (n - 2))))
      else 0 := by
  rw [genGaussMersennePoly_cassini_general hn hk a]
  rcases eq_or_lt_of_le ha with rfl | hlt
  · rw [Nat.mod_self, ite_eq_right (by decide : (0 : ℕ) ≠ 1), ite_eq_right (by omega : a ≠ 1)]
  · rw [Nat.mod_eq_of_lt hlt, Nat.div_eq_of_lt hlt, add_zero]

/-- Counterexample at `n = 2, k = 2, a = 3` (`2 ≤ n`, `2 ≤ k`, `a ≠ 1`, with `a > k`) showing that
`GM_{n * k + a - 1}^{(k)}(X) ^ 2 - GM_{n * k + a}^{(k)}(X) * GM_{n * k + a - 2}^{(k)}(X)` does not
vanish when `a` is not bounded to `a ≤ k`. -/
theorem genGaussMersennePoly_cassini_unbounded_counterexample :
    (2 ≤ 2 ∧ 2 ≤ 2 ∧ (3 : ℕ) ≠ 1) ∧
      genGaussMersennePoly 2 (2 * 2 + 3 - 1) ^ 2 -
          genGaussMersennePoly 2 (2 * 2 + 3) * genGaussMersennePoly 2 (2 * 2 + 3 - 2) ≠
        0 := by
  refine ⟨by decide, ?_⟩
  rw [genGaussMersennePoly_cassini_general (n := 2) (k := 2) (by decide) (by decide) 3]
  intro h
  have heval := congrArg (fun p : ℂ[X] ↦ (p.eval 0).re) h
  norm_num [gaussMersennePoly_three] at heval

/-- Counterexample at `n = 2, k = 2, a = 2` (`a ≤ k`, `a ≠ 1`) showing that omitting the
superscript `(k)` on the squared middle term gives
`GM_{n * k + a - 1}(X) ^ 2 - GM_{n * k + a}^{(k)}(X) * GM_{n * k + a - 2}^{(k)}(X) ≠ 0`. -/
theorem genGaussMersennePoly_cassini_missing_superscript_counterexample :
    (2 ≤ 2 ∧ 2 ≤ 2 ∧ (2 : ℕ) ≤ 2 ∧ (2 : ℕ) ≠ 1) ∧
      gaussMersennePoly (2 * 2 + 2 - 1) ^ 2 -
          genGaussMersennePoly 2 (2 * 2 + 2) * genGaussMersennePoly 2 (2 * 2 + 2 - 2) ≠
        0 := by
  refine ⟨by decide, ?_⟩
  have h6 : genGaussMersennePoly 2 (2 * 2 + 2) = gaussMersennePoly 3 ^ 2 :=
    genGaussMersennePoly_two_two_mul 3
  have h4 : genGaussMersennePoly 2 (2 * 2 + 2 - 2) = gaussMersennePoly 2 ^ 2 :=
    genGaussMersennePoly_two_two_mul 2
  rw [show 2 * 2 + 2 - 1 = 5 from rfl, h6, h4, gaussMersennePoly_five, gaussMersennePoly_three,
    gaussMersennePoly_two]
  intro h
  have heval := congrArg (fun p : ℂ[X] ↦ (p.eval 0).re) h
  norm_num at heval

end Papers.arxiv_2111_09592
