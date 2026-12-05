module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Partial sums of Horadam
   sequences: sum-free representations via generating functions", arXiv:2112.02533v2 (2021-12-22),
   https://arxiv.org/abs/2112.02533. Original paper copyright (c) 2021 Helmut Prodinger,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import Mathlib.Analysis.RCLike.Sqrt

/-!
# Horadam Basis Sequences and Partial Sums (`arXiv:2112.02533`, Section 1)

This module formalizes Section 1 (Introduction) of Helmut Prodinger,
*Partial sums of Horadam sequences: sum-free representations via generating functions*
(`main.tex`, `arXiv:2112.02533v2`, 2021-12-22).

Building on `LinearRecurrence.horadam`, `LinearRecurrence.lucasU`, `LinearRecurrence.lucasV`,
`LinearRecurrence.horadamRootPlus`, `LinearRecurrence.horadamRootMinus`, and
`LinearRecurrence.orderTwo`, we develop:

* the Fibonacci- and Lucas-type Horadam basis sequences `horadamFib p q = horadam 0 1 p q` and
  `horadamLucas p q = horadam 2 p p q` over arbitrary semirings, together with their identification
  with `lucasU p (-q)` and `lucasV p (-q)` over commutative rings;
* the characteristic polynomial `horadamCharPoly p q = X ^ 2 - C p * X - C q`, its agreement
  with `(orderTwo p (-q)).charPoly`, Vieta factorizations, and root-vanishing identities;
* the complex characteristic roots `horadamComplexRootPlus` and `horadamComplexRootMinus` on `ℂ`
  defined via `(p ^ 2 + 4 * q).sqrt`, together with their Vieta relations, root vanishing,
  distinctness off `p ^ 2 + 4 * q = 0`, and compatibility with the real hyperbolic roots;
* algebraic, real, and complex Binet formulas for `horadamFib` and `horadamLucas`, the
  division-free and field-valued basis decompositions of `horadam a b p q`, and their explicit
  Binet-root expansions;
* the partial sums `horadamPartialSum` and consecutive window sums `horadamWindowSum`, including
  their boundary evaluations, recurrence steps, and difference representation.

## Main declarations

* `Papers.arxiv_2112_02533.horadamFib`, `Papers.arxiv_2112_02533.horadamFib_def`,
  `Papers.arxiv_2112_02533.horadamFib_apply`, `Papers.arxiv_2112_02533.horadamFib_zero`,
  `Papers.arxiv_2112_02533.horadamFib_one`, `Papers.arxiv_2112_02533.horadamFib_add_two`,
  `Papers.arxiv_2112_02533.horadamFib_eq_lucasU`: Fibonacci-type Horadam basis sequence `F_n`.
* `Papers.arxiv_2112_02533.horadamLucas`, `Papers.arxiv_2112_02533.horadamLucas_def`,
  `Papers.arxiv_2112_02533.horadamLucas_apply`, `Papers.arxiv_2112_02533.horadamLucas_zero`,
  `Papers.arxiv_2112_02533.horadamLucas_one`, `Papers.arxiv_2112_02533.horadamLucas_add_two`,
  `Papers.arxiv_2112_02533.horadamLucas_eq_lucasV`: Lucas-type Horadam basis sequence `L_n`.
* `Papers.arxiv_2112_02533.horadamCharPoly`, `Papers.arxiv_2112_02533.horadamCharPoly_def`,
  `Papers.arxiv_2112_02533.horadamCharPoly_eq_charPoly_orderTwo`,
  `horadamCharPoly_eq_mul_of_vieta`: characteristic polynomial `X^2 - p X - q`.
* `horadamComplexRootPlus`, `horadamComplexRootMinus`,
  `Papers.arxiv_2112_02533.horadamComplexRootPlus_def`,
  `Papers.arxiv_2112_02533.horadamComplexRootMinus_def`,
  `horadamComplexRootPlus_ne_horadamComplexRootMinus`: complex characteristic
  roots.
* `sub_mul_horadamFib_eq`, `horadamFib_eq_div_of_vieta`,
  `horadamFib_real_eq_div`, `horadamFib_complex_eq_div`,
  `Papers.arxiv_2112_02533.horadamLucas_eq_add_pow_of_vieta`,
  `Papers.arxiv_2112_02533.horadamLucas_real_eq_add_pow`,
  `Papers.arxiv_2112_02533.horadamLucas_complex_eq_add_pow`: Binet formulas for `F_n` and `L_n`.
* `Papers.arxiv_2112_02533.two_mul_horadam_eq`,
  `Papers.arxiv_2112_02533.horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas`,
  `Papers.arxiv_2112_02533.horadam_real_eq_sub_mul_horadamFib_add_mul_horadamLucas`,
  `Papers.arxiv_2112_02533.horadam_complex_eq_sub_mul_horadamFib_add_mul_horadamLucas`,
  `Papers.arxiv_2112_02533.horadam_rat_eq_sub_mul_horadamFib_add_mul_horadamLucas`,
  `Papers.arxiv_2112_02533.horadam_eq_binet_basis_of_vieta`,
  `Papers.arxiv_2112_02533.horadam_real_eq_binet_basis`,
  `Papers.arxiv_2112_02533.horadam_complex_eq_binet_basis`: basis decompositions of `W_n`.
* `Papers.arxiv_2112_02533.horadamPartialSum`, `Papers.arxiv_2112_02533.horadamPartialSum_def`,
  `horadamPartialSum_eq_sum_range`, `horadamPartialSum_zero`,
  `horadamPartialSum_one`, `horadamPartialSum_succ`: partial sums.
* `Papers.arxiv_2112_02533.horadamWindowSum`, `Papers.arxiv_2112_02533.horadamWindowSum_def`,
  `horadamWindowSum_zero_left`, `horadamWindowSum_succ_left`,
  `Papers.arxiv_2112_02533.horadamWindowSum_eq_sub`,
  `sum_Icc_horadam_eq_sub`: consecutive window sums and partial-sum differences.

## Source correspondence

* `main.tex` (`arXiv:2112.02533v2`, Section 1, Introduction):
  * Horadam recurrence `W_n = p W_{n-1} + q W_{n-2}`, `W_0 = a`, `W_1 = b`:
    reused directly via `LinearRecurrence.horadam`, `LinearRecurrence.horadam_zero`,
    `LinearRecurrence.horadam_one`, `LinearRecurrence.horadam_add_two`.
  * Characteristic equation `X^2 - p X - q = 0` and roots `λ, μ`:
    `Papers.arxiv_2112_02533.horadamCharPoly`, `LinearRecurrence.horadamRootPlus`,
    `LinearRecurrence.horadamRootMinus`, `Papers.arxiv_2112_02533.horadamComplexRootPlus`,
    `Papers.arxiv_2112_02533.horadamComplexRootMinus`.
  * Basis sequences `F_n = (λ^n - μ^n)/(λ - μ)` and `L_n = λ^n + μ^n` with
    `F_0 = 0`, `F_1 = 1`, `L_0 = 2`, `L_1 = p`:
    `Papers.arxiv_2112_02533.horadamFib`, `Papers.arxiv_2112_02533.horadamLucas`,
    `Papers.arxiv_2112_02533.horadamFib_eq_div_of_vieta`,
    `Papers.arxiv_2112_02533.horadamLucas_eq_add_pow_of_vieta`.
  * Basis decomposition `W_n = (b - ap/2) F_n + (a/2) L_n`:
    `Papers.arxiv_2112_02533.two_mul_horadam_eq`,
    `Papers.arxiv_2112_02533.horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas`,
    `Papers.arxiv_2112_02533.horadam_eq_binet_basis_of_vieta`.
  * Window sum `∑_{n ≤ k ≤ n+m} W_k = ∑_{0 ≤ k ≤ n+m} W_k - ∑_{0 ≤ k ≤ n-1} W_k` and `S_n`:
    `Papers.arxiv_2112_02533.horadamPartialSum`, `Papers.arxiv_2112_02533.horadamWindowSum`,
    `horadamWindowSum_eq_sub`, `sum_Icc_horadam_eq_sub`.
-/

@[expose] public section

open LinearRecurrence

namespace Papers.arxiv_2112_02533

/-! ### Fibonacci- and Lucas-type Horadam basis sequences -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The Fibonacci-type Horadam sequence `F_n(p, q) = W_n(0, 1; p, q)` over a semiring `R`,
satisfying `F_0 = 0`, `F_1 = 1`, and `F_{n + 2} = p * F_{n + 1} + q * F_n`. -/
def horadamFib (p q : R) : ℕ → R :=
  horadam 0 1 p q

/-- Function-level definitional identity for `horadamFib`. -/
theorem horadamFib_def (p q : R) : horadamFib p q = horadam 0 1 p q :=
  rfl

/-- Pointwise evaluation identity for `horadamFib`. -/
theorem horadamFib_apply (p q : R) (n : ℕ) : horadamFib p q n = horadam 0 1 p q n :=
  rfl

@[simp, grind =]
theorem horadamFib_zero (p q : R) : horadamFib p q 0 = 0 :=
  horadam_zero 0 1 p q

@[simp, grind =]
theorem horadamFib_one (p q : R) : horadamFib p q 1 = 1 :=
  horadam_one 0 1 p q

@[simp, grind =]
theorem horadamFib_add_two (p q : R) (n : ℕ) :
    horadamFib p q (n + 2) = p * horadamFib p q (n + 1) + q * horadamFib p q n :=
  horadam_add_two 0 1 p q n

/-- Functoriality of `horadamFib` under semiring homomorphisms. -/
theorem horadamFib_map {S : Type*} [Semiring S] (f : R →+* S) (p q : R) (n : ℕ) :
    f (horadamFib p q n) = horadamFib (f p) (f q) n := by
  simpa only [horadamFib_apply, map_zero, map_one] using horadam_map f 0 1 p q n

/-- The Lucas-type Horadam sequence `L_n(p, q) = W_n(2, p; p, q)` over a semiring `R`,
satisfying `L_0 = 2`, `L_1 = p`, and `L_{n + 2} = p * L_{n + 1} + q * L_n`. -/
def horadamLucas (p q : R) : ℕ → R :=
  horadam 2 p p q

/-- Function-level definitional identity for `horadamLucas`. -/
theorem horadamLucas_def (p q : R) : horadamLucas p q = horadam 2 p p q :=
  rfl

/-- Pointwise evaluation identity for `horadamLucas`. -/
theorem horadamLucas_apply (p q : R) (n : ℕ) : horadamLucas p q n = horadam 2 p p q n :=
  rfl

@[simp, grind =]
theorem horadamLucas_zero (p q : R) : horadamLucas p q 0 = 2 :=
  horadam_zero 2 p p q

@[simp, grind =]
theorem horadamLucas_one (p q : R) : horadamLucas p q 1 = p :=
  horadam_one 2 p p q

@[simp, grind =]
theorem horadamLucas_add_two (p q : R) (n : ℕ) :
    horadamLucas p q (n + 2) = p * horadamLucas p q (n + 1) + q * horadamLucas p q n :=
  horadam_add_two 2 p p q n

/-- Functoriality of `horadamLucas` under semiring homomorphisms. -/
theorem horadamLucas_map {S : Type*} [Semiring S] (f : R →+* S) (p q : R) (n : ℕ) :
    f (horadamLucas p q n) = horadamLucas (f p) (f q) n := by
  simpa only [horadamLucas_apply, map_ofNat] using horadam_map f 2 p p q n

end Semiring

section CommRingBasis

variable {R : Type*} [CommRing R]

/-- Identification of `horadamFib p q` with the Lucas sequence `lucasU p (-q)`. -/
theorem horadamFib_eq_lucasU (p q : R) (n : ℕ) :
    horadamFib p q n = lucasU p (-q) n :=
  horadam_zero_one_eq_lucasU p q n

/-- Identification of `horadamLucas p q` with the companion Lucas sequence `lucasV p (-q)`. -/
theorem horadamLucas_eq_lucasV (p q : R) (n : ℕ) :
    horadamLucas p q n = lucasV p (-q) n :=
  horadam_two_eq_lucasV p q n

/-- `horadamFib p q` is a solution of `orderTwo p (-q)`. -/
theorem isSolution_orderTwo_horadamFib (p q : R) :
    (orderTwo p (-q)).IsSolution (horadamFib p q) :=
  isSolution_orderTwo_horadam 0 1 p q

/-- `horadamLucas p q` is a solution of `orderTwo p (-q)`. -/
theorem isSolution_orderTwo_horadamLucas (p q : R) :
    (orderTwo p (-q)).IsSolution (horadamLucas p q) :=
  isSolution_orderTwo_horadam 2 p p q

/-- At `(p, q) = (1, 1)`, `horadamFib 1 1` coincides with the classical Fibonacci sequence
`Nat.fib` cast into `R`. -/
@[simp]
theorem horadamFib_one_one_eq_fib (n : ℕ) :
    horadamFib (1 : R) 1 n = (Nat.fib n : R) := by
  rw [horadamFib_eq_lucasU]
  exact lucasU_one_neg_one_eq_fib n

end CommRingBasis

/-! ### Characteristic polynomial and Vieta root relations -/

section CharPoly

variable {R : Type*} [CommRing R]

/-- The characteristic polynomial `X ^ 2 - C p * X - C q` of the Horadam recurrence
`W_{n + 2} = p * W_{n + 1} + q * W_n`. -/
noncomputable def horadamCharPoly (p q : R) : Polynomial R :=
  Polynomial.X ^ 2 - Polynomial.C p * Polynomial.X - Polynomial.C q

/-- Definitional formula for `horadamCharPoly`. -/
theorem horadamCharPoly_def (p q : R) :
    horadamCharPoly p q = Polynomial.X ^ 2 - Polynomial.C p * Polynomial.X - Polynomial.C q :=
  rfl

@[simp, grind =]
theorem horadamCharPoly_eval (p q x : R) :
    (horadamCharPoly p q).eval x = x ^ 2 - p * x - q := by
  rw [horadamCharPoly_def]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_C]

/-- A scalar `x` is a root of `horadamCharPoly p q` if and only if `x ^ 2 = p * x + q`. -/
theorem horadamCharPoly_eval_eq_zero_iff (p q x : R) :
    (horadamCharPoly p q).eval x = 0 ↔ x ^ 2 = p * x + q := by
  rw [horadamCharPoly_eval, sub_sub, sub_eq_zero]

/-- `horadamCharPoly p q` coincides with the characteristic polynomial of `orderTwo p (-q)`. -/
theorem horadamCharPoly_eq_charPoly_orderTwo (p q : R) :
    horadamCharPoly p q = (orderTwo p (-q)).charPoly := by
  rw [horadamCharPoly_def, charPoly_orderTwo, map_neg]
  ring

/-- `horadamCharPoly p q` is monic over any commutative ring `R`. -/
@[simp]
theorem horadamCharPoly_monic (p q : R) : (horadamCharPoly p q).Monic := by
  rw [horadamCharPoly_eq_charPoly_orderTwo]
  exact (orderTwo p (-q)).charPoly_monic

@[simp, grind =]
theorem horadamCharPoly_coeff_zero (p q : R) : (horadamCharPoly p q).coeff 0 = -q := by
  rw [horadamCharPoly_def]
  simp

@[simp, grind =]
theorem horadamCharPoly_coeff_one (p q : R) : (horadamCharPoly p q).coeff 1 = -p := by
  rw [horadamCharPoly_def]
  simp

@[simp, grind =]
theorem horadamCharPoly_coeff_two (p q : R) : (horadamCharPoly p q).coeff 2 = 1 := by
  rw [horadamCharPoly_def]
  simp [Polynomial.coeff_X_pow]

/-- Over any nontrivial commutative ring `R`, `horadamCharPoly p q` has degree `2`. -/
@[simp, grind =]
theorem horadamCharPoly_natDegree [Nontrivial R] (p q : R) :
    (horadamCharPoly p q).natDegree = 2 := by
  rw [horadamCharPoly_eq_charPoly_orderTwo]
  exact Polynomial.natDegree_eq_of_degree_eq_some (orderTwo p (-q)).charPoly_degree_eq_order

/-- Vieta factorization of `horadamCharPoly p q`: whenever `lam + mu = p` and `lam * mu = -q`,
`horadamCharPoly p q = (X - C lam) * (X - C mu)`. -/
theorem horadamCharPoly_eq_mul_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) :
    horadamCharPoly p q = (Polynomial.X - Polynomial.C lam) * (Polynomial.X - Polynomial.C mu) := by
  have hq : q = -(lam * mu) := by rw [← neg_neg q, ← hmul]
  rw [horadamCharPoly_def, ← hsum, hq]
  simp only [map_add, map_mul, map_neg]
  ring

/-- Left Vieta root vanishing: if `lam + mu = p` and `lam * mu = -q`, then `lam` is a root of
`horadamCharPoly p q`. -/
theorem horadamCharPoly_eval_left_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) :
    (horadamCharPoly p q).eval lam = 0 := by
  rw [horadamCharPoly_eq_mul_of_vieta hsum hmul]
  simp

/-- Right Vieta root vanishing: if `lam + mu = p` and `lam * mu = -q`, then `mu` is a root of
`horadamCharPoly p q`. -/
theorem horadamCharPoly_eval_right_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) :
    (horadamCharPoly p q).eval mu = 0 := by
  rw [horadamCharPoly_eq_mul_of_vieta hsum hmul]
  simp

end CharPoly

section RealCharPoly

/-- When `0 ≤ p ^ 2 + 4 * q`, `horadamCharPoly p q` factors over `ℝ` via `horadamRootPlus p q`
and `horadamRootMinus p q`. -/
theorem horadamCharPoly_eq_mul_real {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    horadamCharPoly p q =
      (Polynomial.X - Polynomial.C (horadamRootPlus p q)) *
        (Polynomial.X - Polynomial.C (horadamRootMinus p q)) :=
  horadamCharPoly_eq_mul_of_vieta
    (horadamRootPlus_add_horadamRootMinus p q)
    (horadamRootPlus_mul_horadamRootMinus hΔ)

/-- When `0 ≤ p ^ 2 + 4 * q`, `horadamRootPlus p q` is a root of `horadamCharPoly p q`. -/
theorem horadamCharPoly_eval_horadamRootPlus {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    (horadamCharPoly p q).eval (horadamRootPlus p q) = 0 :=
  horadamCharPoly_eval_left_of_vieta
    (horadamRootPlus_add_horadamRootMinus p q)
    (horadamRootPlus_mul_horadamRootMinus hΔ)

/-- When `0 ≤ p ^ 2 + 4 * q`, `horadamRootMinus p q` is a root of `horadamCharPoly p q`. -/
theorem horadamCharPoly_eval_horadamRootMinus {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    (horadamCharPoly p q).eval (horadamRootMinus p q) = 0 :=
  horadamCharPoly_eval_right_of_vieta
    (horadamRootPlus_add_horadamRootMinus p q)
    (horadamRootPlus_mul_horadamRootMinus hΔ)

end RealCharPoly

/-! ### Complex characteristic roots -/

section ComplexRoots

/-- The complex characteristic root `(p + √(p ^ 2 + 4 * q)) / 2` of the Horadam recurrence
`W_{n + 2} = p * W_{n + 1} + q * W_n` over `ℂ`, defined using the principal complex square root. -/
noncomputable def horadamComplexRootPlus (p q : ℂ) : ℂ :=
  (p + (p ^ 2 + 4 * q).sqrt) / 2

/-- The complex characteristic root `(p - √(p ^ 2 + 4 * q)) / 2` of the Horadam recurrence
`W_{n + 2} = p * W_{n + 1} + q * W_n` over `ℂ`, defined using the principal complex square root. -/
noncomputable def horadamComplexRootMinus (p q : ℂ) : ℂ :=
  (p - (p ^ 2 + 4 * q).sqrt) / 2

/-- Definitional formula for `horadamComplexRootPlus`. -/
theorem horadamComplexRootPlus_def (p q : ℂ) :
    horadamComplexRootPlus p q = (p + (p ^ 2 + 4 * q).sqrt) / 2 :=
  rfl

/-- Definitional formula for `horadamComplexRootMinus`. -/
theorem horadamComplexRootMinus_def (p q : ℂ) :
    horadamComplexRootMinus p q = (p - (p ^ 2 + 4 * q).sqrt) / 2 :=
  rfl

private lemma complex_sqrt_sq (z : ℂ) : z.sqrt ^ 2 = z := by
  rw [Complex.sqrt]
  simp

@[simp, grind =]
theorem horadamComplexRootPlus_add_horadamComplexRootMinus (p q : ℂ) :
    horadamComplexRootPlus p q + horadamComplexRootMinus p q = p := by
  rw [horadamComplexRootPlus_def, horadamComplexRootMinus_def]
  ring

@[simp, grind =]
theorem horadamComplexRootPlus_sub_horadamComplexRootMinus (p q : ℂ) :
    horadamComplexRootPlus p q - horadamComplexRootMinus p q = (p ^ 2 + 4 * q).sqrt := by
  rw [horadamComplexRootPlus_def, horadamComplexRootMinus_def]
  ring

@[simp, grind =]
theorem horadamComplexRootPlus_mul_horadamComplexRootMinus (p q : ℂ) :
    horadamComplexRootPlus p q * horadamComplexRootMinus p q = -q := by
  rw [horadamComplexRootPlus_def, horadamComplexRootMinus_def]
  have hsq : (p ^ 2 + 4 * q).sqrt ^ 2 = p ^ 2 + 4 * q := complex_sqrt_sq (p ^ 2 + 4 * q)
  linear_combination -(1 / 4 : ℂ) * hsq

/-- Unconditional complex factorization of `horadamCharPoly p q` over `ℂ`. -/
theorem horadamCharPoly_eq_mul_complex (p q : ℂ) :
    horadamCharPoly p q =
      (Polynomial.X - Polynomial.C (horadamComplexRootPlus p q)) *
        (Polynomial.X - Polynomial.C (horadamComplexRootMinus p q)) :=
  horadamCharPoly_eq_mul_of_vieta
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)

/-- Unconditional complex root vanishing: `horadamComplexRootPlus p q` is a root of
`horadamCharPoly p q`. -/
theorem horadamCharPoly_eval_horadamComplexRootPlus (p q : ℂ) :
    (horadamCharPoly p q).eval (horadamComplexRootPlus p q) = 0 :=
  horadamCharPoly_eval_left_of_vieta
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)

/-- Unconditional complex root vanishing: `horadamComplexRootMinus p q` is a root of
`horadamCharPoly p q`. -/
theorem horadamCharPoly_eval_horadamComplexRootMinus (p q : ℂ) :
    (horadamCharPoly p q).eval (horadamComplexRootMinus p q) = 0 :=
  horadamCharPoly_eval_right_of_vieta
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)

/-- The two complex characteristic roots coincide if and only if `p ^ 2 + 4 * q = 0`. -/
@[simp]
theorem horadamComplexRootPlus_eq_horadamComplexRootMinus_iff (p q : ℂ) :
    horadamComplexRootPlus p q = horadamComplexRootMinus p q ↔ p ^ 2 + 4 * q = 0 := by
  rw [← sub_eq_zero, horadamComplexRootPlus_sub_horadamComplexRootMinus]
  constructor
  · intro h
    have hsq : (p ^ 2 + 4 * q).sqrt ^ 2 = 0 := by rw [h, sq, zero_mul]
    rwa [complex_sqrt_sq] at hsq
  · intro h
    rw [h, Complex.sqrt_zero]

/-- When `p ^ 2 + 4 * q ≠ 0`, the two complex characteristic roots are distinct. -/
theorem horadamComplexRootPlus_ne_horadamComplexRootMinus {p q : ℂ} (hΔ : p ^ 2 + 4 * q ≠ 0) :
    horadamComplexRootPlus p q ≠ horadamComplexRootMinus p q :=
  (horadamComplexRootPlus_eq_horadamComplexRootMinus_iff p q).not.mpr hΔ

private lemma complex_sqrt_ofReal_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    ((x : ℂ).sqrt) = (Real.sqrt x : ℂ) := by
  open scoped ComplexOrder in
  have hx' : (0 : ℂ) ≤ (x : ℂ) := RCLike.ofReal_nonneg.mpr hx
  open scoped ComplexOrder in
  rw [Complex.sqrt_of_nonneg hx', Complex.ofReal_re]

/-- Compatibility of `horadamRootPlus` with `horadamComplexRootPlus` when `0 ≤ p ^ 2 + 4 * q`. -/
theorem ofReal_horadamRootPlus {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    (horadamRootPlus p q : ℂ) = horadamComplexRootPlus p q := by
  rw [horadamRootPlus_def, horadamComplexRootPlus_def]
  have heq : (p : ℂ) ^ 2 + 4 * (q : ℂ) = ((p ^ 2 + 4 * q : ℝ) : ℂ) := by push_cast; ring
  rw [heq, complex_sqrt_ofReal_of_nonneg hΔ]
  push_cast
  rfl

/-- Compatibility of `horadamRootMinus` with `horadamComplexRootMinus` when
`0 ≤ p ^ 2 + 4 * q`. -/
theorem ofReal_horadamRootMinus {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) :
    (horadamRootMinus p q : ℂ) = horadamComplexRootMinus p q := by
  rw [horadamRootMinus_def, horadamComplexRootMinus_def]
  have heq : (p : ℂ) ^ 2 + 4 * (q : ℂ) = ((p ^ 2 + 4 * q : ℝ) : ℂ) := by push_cast; ring
  rw [heq, complex_sqrt_ofReal_of_nonneg hΔ]
  push_cast
  rfl

end ComplexRoots

/-! ### Binet formulas for `horadamFib` and `horadamLucas` -/

section BinetCommRing

variable {R : Type*} [CommRing R]

/-- **Division-free Binet formula for `horadamFib`.** Over any commutative ring `R`, if
`lam + mu = p` and `lam * mu = -q`, then `(lam - mu) * horadamFib p q n = lam ^ n - mu ^ n`. -/
theorem sub_mul_horadamFib_eq {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) (n : ℕ) :
    (lam - mu) * horadamFib p q n = lam ^ n - mu ^ n := by
  have h := sub_mul_horadam_eq (0 : R) 1 lam mu n
  have hq : -(lam * mu) = q := by rw [hmul, neg_neg]
  rw [hsum, hq, ← horadamFib_apply] at h
  simpa using h

/-- **Binet formula for `horadamLucas`.** Over any commutative ring `R`, if `lam + mu = p` and
`lam * mu = -q`, then `horadamLucas p q n = lam ^ n + mu ^ n`. -/
theorem horadamLucas_eq_add_pow_of_vieta {p q lam mu : R}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) (n : ℕ) :
    horadamLucas p q n = lam ^ n + mu ^ n := by
  rw [horadamLucas_eq_lucasV, ← hsum, show -q = lam * mu from hmul.symm]
  exact lucasV_eq_add_pow lam mu n

end BinetCommRing

section BinetField

variable {K : Type*} [Field K]

/-- **Distinct-root Binet formula for `horadamFib` over a field `K`.** When `lam + mu = p`,
`lam * mu = -q`, and `lam ≠ mu`, `horadamFib p q n = (lam ^ n - mu ^ n) / (lam - mu)`. -/
theorem horadamFib_eq_div_of_vieta {p q lam mu : K}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) (hne : lam ≠ mu) (n : ℕ) :
    horadamFib p q n = (lam ^ n - mu ^ n) / (lam - mu) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, sub_mul_horadamFib_eq hsum hmul n]

/-- **Distinct-root Binet formula for general `horadam` over a field `K`.** When `lam + mu = p`,
`lam * mu = -q`, and `lam ≠ mu`,
`horadam a b p q n = ((b - a * mu) * lam ^ n - (b - a * lam) * mu ^ n) / (lam - mu)`. -/
theorem horadam_eq_binet_of_vieta (a b : K) {p q lam mu : K}
    (hsum : lam + mu = p) (hmul : lam * mu = -q) (hne : lam ≠ mu) (n : ℕ) :
    horadam a b p q n =
      ((b - a * mu) * lam ^ n - (b - a * lam) * mu ^ n) / (lam - mu) := by
  have h := horadam_eq_div_of_ne a b hne n
  have hq : -(lam * mu) = q := by rw [hmul, neg_neg]
  rwa [hsum, hq] at h

end BinetField

section BinetRealComplex

/-- **Real hyperbolic Binet formula for `horadamFib`.** When `0 < p ^ 2 + 4 * q`,
`horadamFib p q n = (horadamRootPlus p q ^ n - horadamRootMinus p q ^ n) /
  (horadamRootPlus p q - horadamRootMinus p q)`. -/
theorem horadamFib_real_eq_div {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    horadamFib p q n =
      (horadamRootPlus p q ^ n - horadamRootMinus p q ^ n) /
        (horadamRootPlus p q - horadamRootMinus p q) :=
  horadam_real_hyperbolic_zero_one hΔ n

/-- **Complex distinct-root Binet formula for `horadamFib`.** When `p ^ 2 + 4 * q ≠ 0`,
`horadamFib p q n = (horadamComplexRootPlus p q ^ n - horadamComplexRootMinus p q ^ n) /
  (horadamComplexRootPlus p q - horadamComplexRootMinus p q)`. -/
theorem horadamFib_complex_eq_div {p q : ℂ} (hΔ : p ^ 2 + 4 * q ≠ 0) (n : ℕ) :
    horadamFib p q n =
      (horadamComplexRootPlus p q ^ n - horadamComplexRootMinus p q ^ n) /
        (horadamComplexRootPlus p q - horadamComplexRootMinus p q) :=
  horadamFib_eq_div_of_vieta
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_ne_horadamComplexRootMinus hΔ) n

/-- **Real Binet formula for `horadamLucas`.** Whenever `0 ≤ p ^ 2 + 4 * q` (covering both
hyperbolic and parabolic regimes), `horadamLucas p q n = horadamRootPlus p q ^ n +
horadamRootMinus p q ^ n`. -/
theorem horadamLucas_real_eq_add_pow {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) (n : ℕ) :
    horadamLucas p q n = horadamRootPlus p q ^ n + horadamRootMinus p q ^ n :=
  horadamLucas_eq_add_pow_of_vieta
    (horadamRootPlus_add_horadamRootMinus p q)
    (horadamRootPlus_mul_horadamRootMinus hΔ) n

/-- **Complex Binet formula for `horadamLucas`.** For all `p, q : ℂ` and `n : ℕ`,
`horadamLucas p q n = horadamComplexRootPlus p q ^ n + horadamComplexRootMinus p q ^ n`. -/
theorem horadamLucas_complex_eq_add_pow (p q : ℂ) (n : ℕ) :
    horadamLucas p q n = horadamComplexRootPlus p q ^ n + horadamComplexRootMinus p q ^ n :=
  horadamLucas_eq_add_pow_of_vieta
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q) n

end BinetRealComplex

/-! ### Basis decomposition of Horadam sequences -/

section BasisDecomposition

/-- **Division-free basis decomposition of a Horadam sequence.** Over any commutative ring `R`,
`2 * horadam a b p q n = (2 * b - a * p) * horadamFib p q n + a * horadamLucas p q n`. -/
theorem two_mul_horadam_eq {R : Type*} [CommRing R] (a b p q : R) (n : ℕ) :
    2 * horadam a b p q n =
      (2 * b - a * p) * horadamFib p q n + a * horadamLucas p q n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simp only [horadam_zero, horadamFib_zero, horadamLucas_zero, mul_zero, zero_add]
    ring
  | one =>
    simp only [horadam_one, horadamFib_one, horadamLucas_one, mul_one]
    ring
  | more n ih0 ih1 =>
    rw [horadam_add_two, horadamFib_add_two, horadamLucas_add_two]
    linear_combination p * ih1 + q * ih0

/-- **Basis decomposition of a Horadam sequence over a field of characteristic `≠ 2`.** For any
field `K` with `(2 : K) ≠ 0`,
`horadam a b p q n = (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n`. -/
theorem horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas {K : Type*} [Field K]
    (h2 : (2 : K) ≠ 0) (a b p q : K) (n : ℕ) :
    horadam a b p q n =
      (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n := by
  apply mul_left_cancel₀ h2
  rw [two_mul_horadam_eq]
  field_simp [h2]

/-- Real basis decomposition of a Horadam sequence:
`horadam a b p q n = (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n`. -/
theorem horadam_real_eq_sub_mul_horadamFib_add_mul_horadamLucas (a b p q : ℝ) (n : ℕ) :
    horadam a b p q n =
      (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n :=
  horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas two_ne_zero a b p q n

/-- Complex basis decomposition of a Horadam sequence:
`horadam a b p q n = (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n`. -/
theorem horadam_complex_eq_sub_mul_horadamFib_add_mul_horadamLucas (a b p q : ℂ) (n : ℕ) :
    horadam a b p q n =
      (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n :=
  horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas two_ne_zero a b p q n

/-- Rational basis decomposition of a Horadam sequence:
`horadam a b p q n = (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n`. -/
theorem horadam_rat_eq_sub_mul_horadamFib_add_mul_horadamLucas (a b p q : ℚ) (n : ℕ) :
    horadam a b p q n =
      (b - a * p / 2) * horadamFib p q n + (a / 2) * horadamLucas p q n :=
  horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas two_ne_zero a b p q n

/-- **Explicit Binet-root basis decomposition over a field of characteristic `≠ 2`.** When
`(2 : K) ≠ 0`, `lam + mu = p`, `lam * mu = -q`, and `lam ≠ mu`, `horadam a b p q n` equals
`(b - a * p / 2) * ((lam ^ n - mu ^ n) / (lam - mu)) + (a / 2) * (lam ^ n + mu ^ n)`. -/
theorem horadam_eq_binet_basis_of_vieta {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (a b : K) {p q lam mu : K} (hsum : lam + mu = p) (hmul : lam * mu = -q)
    (hne : lam ≠ mu) (n : ℕ) :
    horadam a b p q n =
      (b - a * p / 2) * ((lam ^ n - mu ^ n) / (lam - mu)) + (a / 2) * (lam ^ n + mu ^ n) := by
  rw [horadam_eq_sub_mul_horadamFib_add_mul_horadamLucas h2,
    horadamFib_eq_div_of_vieta hsum hmul hne n,
    horadamLucas_eq_add_pow_of_vieta hsum hmul n]

/-- **Explicit real hyperbolic Binet-root basis decomposition.** When `0 < p ^ 2 + 4 * q`,
`horadam a b p q n` equals
`(b - a * p / 2) * ((λ ^ n - μ ^ n) / (λ - μ)) + (a / 2) * (λ ^ n + μ ^ n)`
for `λ = horadamRootPlus p q` and `μ = horadamRootMinus p q`. -/
theorem horadam_real_eq_binet_basis (a b : ℝ) {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) (n : ℕ) :
    horadam a b p q n =
      (b - a * p / 2) *
          ((horadamRootPlus p q ^ n - horadamRootMinus p q ^ n) /
            (horadamRootPlus p q - horadamRootMinus p q)) +
        (a / 2) * (horadamRootPlus p q ^ n + horadamRootMinus p q ^ n) :=
  horadam_eq_binet_basis_of_vieta two_ne_zero a b
    (horadamRootPlus_add_horadamRootMinus p q)
    (horadamRootPlus_mul_horadamRootMinus hΔ.le)
    (horadamRootPlus_ne_horadamRootMinus hΔ) n

/-- **Explicit complex distinct-root Binet-root basis decomposition.** When `p ^ 2 + 4 * q ≠ 0`,
`horadam a b p q n` equals
`(b - a * p / 2) * ((λ ^ n - μ ^ n) / (λ - μ)) + (a / 2) * (λ ^ n + μ ^ n)`
for `λ = horadamComplexRootPlus p q` and `μ = horadamComplexRootMinus p q`. -/
theorem horadam_complex_eq_binet_basis (a b : ℂ) {p q : ℂ} (hΔ : p ^ 2 + 4 * q ≠ 0) (n : ℕ) :
    horadam a b p q n =
      (b - a * p / 2) *
          ((horadamComplexRootPlus p q ^ n - horadamComplexRootMinus p q ^ n) /
            (horadamComplexRootPlus p q - horadamComplexRootMinus p q)) +
        (a / 2) * (horadamComplexRootPlus p q ^ n + horadamComplexRootMinus p q ^ n) :=
  horadam_eq_binet_basis_of_vieta two_ne_zero a b
    (horadamComplexRootPlus_add_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_mul_horadamComplexRootMinus p q)
    (horadamComplexRootPlus_ne_horadamComplexRootMinus hΔ) n

end BasisDecomposition

/-! ### Partial sums and consecutive window sums -/

section PartialAndWindowSums

section SemiringSums

variable {R : Type*} [Semiring R]

/-- The partial sum `S_n = ∑_{0 ≤ k ≤ n} W_k` of the Horadam sequence `horadam a b p q`. -/
def horadamPartialSum (a b p q : R) (n : ℕ) : R :=
  ∑ k ∈ Finset.Icc 0 n, horadam a b p q k

/-- Definitional formula for `horadamPartialSum`. -/
theorem horadamPartialSum_def (a b p q : R) (n : ℕ) :
    horadamPartialSum a b p q n = ∑ k ∈ Finset.Icc 0 n, horadam a b p q k :=
  rfl

/-- Equivalence between `horadamPartialSum` over `Finset.Icc 0 n` and `Finset.range (n + 1)`. -/
theorem horadamPartialSum_eq_sum_range (a b p q : R) (n : ℕ) :
    horadamPartialSum a b p q n = ∑ k ∈ Finset.range (n + 1), horadam a b p q k := by
  rw [horadamPartialSum_def, Nat.range_succ_eq_Icc_zero]

@[simp, grind =]
theorem horadamPartialSum_zero (a b p q : R) :
    horadamPartialSum a b p q 0 = a := by
  simp [horadamPartialSum_def]

@[simp, grind =]
theorem horadamPartialSum_one (a b p q : R) :
    horadamPartialSum a b p q 1 = a + b := by
  rw [horadamPartialSum_eq_sum_range, Finset.sum_range_succ, Finset.sum_range_one,
    horadam_zero, horadam_one]

/-- Step relation `S_{n + 1} = S_n + W_{n + 1}` for `horadamPartialSum`. -/
@[grind =]
theorem horadamPartialSum_succ (a b p q : R) (n : ℕ) :
    horadamPartialSum a b p q (n + 1) = horadamPartialSum a b p q n + horadam a b p q (n + 1) := by
  rw [horadamPartialSum_eq_sum_range, horadamPartialSum_eq_sum_range, Finset.sum_range_succ]

/-- Functoriality of `horadamPartialSum` under semiring homomorphisms. -/
theorem horadamPartialSum_map {S : Type*} [Semiring S] (f : R →+* S)
    (a b p q : R) (n : ℕ) :
    f (horadamPartialSum a b p q n) = horadamPartialSum (f a) (f b) (f p) (f q) n := by
  simp only [horadamPartialSum_def, map_sum, horadam_map]

/-- The consecutive window sum `∑_{n ≤ k ≤ n + m} W_k` of the Horadam sequence
`horadam a b p q`. -/
def horadamWindowSum (a b p q : R) (n m : ℕ) : R :=
  ∑ k ∈ Finset.Icc n (n + m), horadam a b p q k

/-- Definitional formula for `horadamWindowSum`. -/
theorem horadamWindowSum_def (a b p q : R) (n m : ℕ) :
    horadamWindowSum a b p q n m = ∑ k ∈ Finset.Icc n (n + m), horadam a b p q k :=
  rfl

@[simp, grind =]
theorem horadamWindowSum_zero_left (a b p q : R) (m : ℕ) :
    horadamWindowSum a b p q 0 m = horadamPartialSum a b p q m := by
  simp [horadamWindowSum_def, horadamPartialSum_def]

@[simp, grind =]
theorem horadamWindowSum_zero_right (a b p q : R) (n : ℕ) :
    horadamWindowSum a b p q n 0 = horadam a b p q n := by
  simp [horadamWindowSum_def]

/-- Right step relation for `horadamWindowSum`: extending the window length by `1` adds
`W_{n + m + 1}`. -/
@[grind =]
theorem horadamWindowSum_succ_right (a b p q : R) (n m : ℕ) :
    horadamWindowSum a b p q n (m + 1) =
      horadamWindowSum a b p q n m + horadam a b p q (n + m + 1) := by
  rw [horadamWindowSum_def, horadamWindowSum_def, show n + (m + 1) = (n + m) + 1 by omega,
    Finset.sum_Icc_succ_top (by omega)]

/-- Splitting off the leading term `W_n` from a positive-length window sum. -/
theorem horadam_add_horadamWindowSum_succ_left (a b p q : R) (n m : ℕ) :
    horadam a b p q n + horadamWindowSum a b p q (n + 1) m =
      horadamWindowSum a b p q n (m + 1) := by
  rw [horadamWindowSum_def, horadamWindowSum_def, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_eq_sum_Ico_succ_bot (by omega : n < n + (m + 1) + 1)]
  congr 2
  rw [show n + 1 + m + 1 = n + (m + 1) + 1 by omega]

/-- Functoriality of `horadamWindowSum` under semiring homomorphisms. -/
theorem horadamWindowSum_map {S : Type*} [Semiring S] (f : R →+* S)
    (a b p q : R) (n m : ℕ) :
    f (horadamWindowSum a b p q n m) = horadamWindowSum (f a) (f b) (f p) (f q) n m := by
  simp only [horadamWindowSum_def, map_sum, horadam_map]

end SemiringSums

section RingSums

variable {R : Type*} [Ring R]

/-- **Difference decomposition for `horadamWindowSum` at `n + 1`.** For all `n, m : ℕ`,
`horadamWindowSum a b p q (n + 1) m` equals
`horadamPartialSum a b p q (n + 1 + m) - horadamPartialSum a b p q n`. -/
@[grind =]
theorem horadamWindowSum_succ_left (a b p q : R) (n m : ℕ) :
    horadamWindowSum a b p q (n + 1) m =
      horadamPartialSum a b p q (n + 1 + m) - horadamPartialSum a b p q n := by
  rw [horadamWindowSum_def, horadamPartialSum_def, horadamPartialSum_def,
    ← Finset.Ico_add_one_right_eq_Icc, ← Finset.Ico_add_one_right_eq_Icc,
    ← Finset.Ico_add_one_right_eq_Icc]
  have hsplit := Finset.sum_Ico_consecutive (fun k ↦ horadam a b p q k)
    (Nat.zero_le (n + 1)) (by omega : n + 1 ≤ n + 1 + m + 1)
  exact eq_sub_of_add_eq' hsplit

/-- Left-shift step identity for `horadamWindowSum`:
`horadamWindowSum a b p q (n + 1) m = horadamWindowSum a b p q n (m + 1) - horadam a b p q n`. -/
theorem horadamWindowSum_succ_left_eq_sub (a b p q : R) (n m : ℕ) :
    horadamWindowSum a b p q (n + 1) m =
      horadamWindowSum a b p q n (m + 1) - horadam a b p q n := by
  exact eq_sub_of_add_eq' (horadam_add_horadamWindowSum_succ_left a b p q n m)

/-- **Difference representation of `horadamWindowSum` for `1 ≤ n`.** Whenever `1 ≤ n`,
`horadamWindowSum a b p q n m` equals
`horadamPartialSum a b p q (n + m) - horadamPartialSum a b p q (n - 1)`. -/
theorem horadamWindowSum_eq_sub (a b p q : R) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    horadamWindowSum a b p q n m =
      horadamPartialSum a b p q (n + m) - horadamPartialSum a b p q (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  simpa using horadamWindowSum_succ_left a b p q k m

/-- **Direct `Finset.Icc` window-sum decomposition.** For all `n, m : ℕ` with `1 ≤ n`,
`∑ k ∈ Finset.Icc n (n + m), horadam a b p q k` equals
`∑ k ∈ Finset.Icc 0 (n + m), horadam a b p q k - ∑ k ∈ Finset.Icc 0 (n - 1), horadam a b p q k`. -/
theorem sum_Icc_horadam_eq_sub (a b p q : R) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ∑ k ∈ Finset.Icc n (n + m), horadam a b p q k =
      ∑ k ∈ Finset.Icc 0 (n + m), horadam a b p q k -
        ∑ k ∈ Finset.Icc 0 (n - 1), horadam a b p q k := by
  simpa only [horadamWindowSum_def, horadamPartialSum_def] using
    horadamWindowSum_eq_sub a b p q hn m

end RingSums

end PartialAndWindowSums

/-! ### Non-vacuity and sanity checks -/

section Examples

/-- Fibonacci sanity check on `ℤ`: `horadamFib 1 1` matches `Nat.fib`, and the window sum from
`k = 2` to `k = 5` equals `S_5 - S_1 = 12 - 1 = 11`. -/
example :
    (∀ n, horadamFib (1 : ℤ) 1 n = Nat.fib n) ∧
      horadamPartialSum (0 : ℤ) 1 1 1 5 = 12 ∧
      horadamWindowSum (0 : ℤ) 1 1 1 2 3 = 11 := by
  refine ⟨horadamFib_one_one_eq_fib, ?_, ?_⟩
  · simp [horadamPartialSum_succ, horadam_add_two]
  · rw [horadamWindowSum_eq_sub _ _ _ _ (by decide : 1 ≤ 2) 3]
    simp [horadamPartialSum_succ, horadam_add_two]

/-- Lucas sanity check on `ℤ` and `ℝ`: `horadamLucas 1 1` matches the classical Lucas numbers
`2, 1, 3, 4, 7`, and `horadamLucas (1 : ℝ) 1 n = φ ^ n + ψ ^ n` with `φ = horadamRootPlus 1 1`
and `ψ = horadamRootMinus 1 1`. -/
example :
    horadamLucas (1 : ℤ) 1 4 = 7 ∧
      ∀ n, horadamLucas (1 : ℝ) 1 n =
        horadamRootPlus 1 1 ^ n + horadamRootMinus 1 1 ^ n := by
  refine ⟨by simp [horadamLucas_add_two], ?_⟩
  exact fun n ↦ horadamLucas_real_eq_add_pow (by norm_num) n

/-- Basis decomposition sanity check on `ℚ`: for `a = 3, b = 5, p = 1, q = 1`,
`horadam 3 5 1 1 n = (7 / 2) * horadamFib 1 1 n + (3 / 2) * horadamLucas 1 1 n`. -/
example (n : ℕ) :
    horadam (3 : ℚ) 5 1 1 n =
      (7 / 2 : ℚ) * horadamFib 1 1 n + (3 / 2 : ℚ) * horadamLucas 1 1 n := by
  have h := horadam_rat_eq_sub_mul_horadamFib_add_mul_horadamLucas 3 5 1 1 n
  linarith

/-- Hyperbolic real witness `(p, q) = (2, 1)` (`Δ = 8 > 0`, Pell / Pell-Lucas numbers):
characteristic roots are distinct, `horadamCharPoly` vanishes at both roots, and both Binet
formulas and the explicit Binet-root basis decomposition hold. -/
example (a b : ℝ) (n : ℕ) :
    horadamRootPlus 2 1 ≠ horadamRootMinus 2 1 ∧
      (horadamCharPoly (2 : ℝ) 1).eval (horadamRootPlus 2 1) = 0 ∧
      horadamFib (2 : ℝ) 1 n =
        (horadamRootPlus 2 1 ^ n - horadamRootMinus 2 1 ^ n) /
          (horadamRootPlus 2 1 - horadamRootMinus 2 1) ∧
      horadamLucas (2 : ℝ) 1 n = horadamRootPlus 2 1 ^ n + horadamRootMinus 2 1 ^ n ∧
      horadam a b (2 : ℝ) 1 n =
        (b - a * 2 / 2) *
            ((horadamRootPlus 2 1 ^ n - horadamRootMinus 2 1 ^ n) /
              (horadamRootPlus 2 1 - horadamRootMinus 2 1)) +
          (a / 2) * (horadamRootPlus 2 1 ^ n + horadamRootMinus 2 1 ^ n) :=
  ⟨horadamRootPlus_ne_horadamRootMinus (by norm_num),
    horadamCharPoly_eval_horadamRootPlus (by norm_num),
    horadamFib_real_eq_div (by norm_num) n,
    horadamLucas_real_eq_add_pow (by norm_num) n,
    horadam_real_eq_binet_basis a b (by norm_num) n⟩

/-- Parabolic witness `(p, q) = (4, -4)` (`Δ = 0`, repeated root `2`): the complex roots coalesce
to `2`, `horadamLucas 4 (-4) n = 2 ^ (n + 1)`, `horadamFib 4 (-4) (n + 1) = (n + 1) * 2 ^ n`, and
the basis decomposition holds without discriminant hypotheses. -/
example (a b : ℝ) (n : ℕ) :
    horadamComplexRootPlus 4 (-4) = horadamComplexRootMinus 4 (-4) ∧
      horadamLucas (4 : ℝ) (-4) n = 2 ^ (n + 1) ∧
      horadamFib (4 : ℝ) (-4) (n + 1) = (n + 1 : ℝ) * 2 ^ n ∧
      horadam a b (4 : ℝ) (-4) n =
        (b - a * 2) * horadamFib 4 (-4) n + (a / 2) * horadamLucas 4 (-4) n := by
  refine ⟨(horadamComplexRootPlus_eq_horadamComplexRootMinus_iff 4 (-4)).mpr (by norm_num),
    ?_, ?_, ?_⟩
  · have hL := horadamLucas_real_eq_add_pow (p := (4 : ℝ)) (q := -4) (by norm_num) n
    have hrp : horadamRootPlus 4 (-4) = 2 := by
      rw [horadamRootPlus_def]
      norm_num
    have hrm : horadamRootMinus 4 (-4) = 2 := by
      rw [horadamRootMinus_def]
      norm_num
    rw [hL, hrp, hrm]
    ring
  · rw [horadamFib_apply]
    have hpar := horadam_real_parabolic_zero_one_succ (s := (4 : ℝ)) (t := -4) (by norm_num) n
    norm_num at hpar
    exact hpar
  · have h := horadam_real_eq_sub_mul_horadamFib_add_mul_horadamLucas a b 4 (-4) n
    simpa [show a * 4 / 2 = a * 2 by ring] using h

/-- Elliptic complex witness `(p, q) = (1, -1)` (`Δ = -3 ≠ 0`): the complex characteristic roots
are distinct primitive sixth roots of unity, and the complex Binet formulas and Binet-root basis
decomposition apply. -/
example (a b : ℂ) (n : ℕ) :
    horadamComplexRootPlus 1 (-1) ≠ horadamComplexRootMinus 1 (-1) ∧
      horadamComplexRootPlus 1 (-1) ^ 6 = 1 ∧
      horadamFib (1 : ℂ) (-1) 3 = 0 ∧
      horadamLucas (1 : ℂ) (-1) 3 = -2 ∧
      horadam a b (1 : ℂ) (-1) n =
        (b - a * 1 / 2) *
            ((horadamComplexRootPlus 1 (-1) ^ n - horadamComplexRootMinus 1 (-1) ^ n) /
              (horadamComplexRootPlus 1 (-1) - horadamComplexRootMinus 1 (-1))) +
          (a / 2) * (horadamComplexRootPlus 1 (-1) ^ n + horadamComplexRootMinus 1 (-1) ^ n) := by
  refine ⟨horadamComplexRootPlus_ne_horadamComplexRootMinus (by norm_num), ?_, ?_, ?_,
    horadam_complex_eq_binet_basis a b (by norm_num) n⟩
  · have hrt : (horadamCharPoly (1 : ℂ) (-1)).eval (horadamComplexRootPlus 1 (-1)) = 0 :=
      horadamCharPoly_eval_horadamComplexRootPlus 1 (-1)
    rw [horadamCharPoly_eval] at hrt
    have hsq : horadamComplexRootPlus 1 (-1) ^ 2 = horadamComplexRootPlus 1 (-1) - 1 := by
      linear_combination hrt
    have h3 : horadamComplexRootPlus 1 (-1) ^ 3 = -1 := by
      calc horadamComplexRootPlus 1 (-1) ^ 3
          = horadamComplexRootPlus 1 (-1) * horadamComplexRootPlus 1 (-1) ^ 2 := by ring
        _ = horadamComplexRootPlus 1 (-1) * (horadamComplexRootPlus 1 (-1) - 1) := by rw [hsq]
        _ = horadamComplexRootPlus 1 (-1) ^ 2 - horadamComplexRootPlus 1 (-1) := by ring
        _ = -1 := by rw [hsq]; ring
    calc horadamComplexRootPlus 1 (-1) ^ 6
        = (horadamComplexRootPlus 1 (-1) ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [h3]
      _ = 1 := by norm_num
  · simp [horadamFib_add_two]
  · simp [horadamLucas_add_two]

end Examples

end Papers.arxiv_2112_02533
