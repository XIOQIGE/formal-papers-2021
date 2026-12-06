module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enno Diekema, "The orthogonal Shmaliy
   polynomials are Hahn polynomials", arXiv:2106.15455 (v1), https://arxiv.org/abs/2106.15455.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_15455.ThomaeTransformations

/-!
# Hahn Polynomials and Their 32 Hypergeometric Transformations

This module formalizes the discrete Hahn polynomials $Q_n(x; \alpha, \beta, N)$ following
Koekoek–Lesky–Swarttouw `(9.5.1)` as used in Sections 2 and 4 of Enno Diekema,
*"The orthogonal Shmaliy polynomials are Hahn polynomials"* (`arXiv:2106.15455v1`), together
with their discrete orthogonality weights, normalization factors, and all 32 transformation
identities listed in Appendix B:

- `Papers.«arxiv-2106.15455».hahnPoly`: the Hahn polynomial value $Q_n(x; \alpha, \beta, N)$
  defined via `terminating3F2One n (n + α + β + 1) (-x) (α + 1) (-N)`.
- `Papers.«arxiv-2106.15455».hahnPolynomial`: the univariate polynomial $Q_n(X; \alpha, \beta, N)
  \in K[X]$ of degree at most $n$.
- `Papers.«arxiv-2106.15455».hahnWeight` and `Papers.«arxiv-2106.15455».hahnLeadOverNorm`: the
  discrete orthogonality weight $w(x; \alpha, \beta, N)$ and leading-to-norm ratio $k_n / h_n$
  from Section 4.
- `Papers.«arxiv-2106.15455».hahn_transform_1` – `Papers.«arxiv-2106.15455».hahn_transform_32`:
  the 32 hypergeometric transformations of $Q_n(x; \alpha, \beta, N)$ from Appendix B.

## Main declarations

* `Papers.«arxiv-2106.15455».hahnPoly`: univariate Hahn polynomial evaluation
  $Q_n(x; \alpha, \beta, N)$.
* `Papers.«arxiv-2106.15455».hahnPolynomial`: bundled polynomial
  $Q_n(X; \alpha, \beta, N) \in K[X]$.
* `Papers.«arxiv-2106.15455».hahnWeight`, `Papers.«arxiv-2106.15455».hahnLeadOverNorm`: discrete
  orthogonality weight and normalization factor.
* `Papers.«arxiv-2106.15455».hahn_transform_1` – `Papers.«arxiv-2106.15455».hahn_transform_32`:
  the 32 transformations of Appendix B.

## Source correspondence

Source file: `Ufir.tex`
(`arXiv:2106.15455v1`, Sections 2 & 4, Appendix B):
* Section 2 (unlabelled display `(9.5.1)`): `Papers.«arxiv-2106.15455».hahnPoly`,
  `Papers.«arxiv-2106.15455».hahnPolynomial`.
* Section 4 (unlabelled displays for $w(x;\alpha,\beta,N)$ and $k_n/h_n$):
  `Papers.«arxiv-2106.15455».hahnWeight`, `Papers.«arxiv-2106.15455».hahnLeadOverNorm`.
* Appendix B (32 displayed transformations of $Q_n(x;\alpha,\beta,N)$):
  `Papers.«arxiv-2106.15455».hahn_transform_1` – `Papers.«arxiv-2106.15455».hahn_transform_32`.

## Formalization notes

* In Appendix B, the eight transformations derived from Thomae `(A.1)` (rows 4–8) and
  `(A.5)` (rows 21–24) omit a `- 1` shift in the parameter coming from $a + b - c - d - n + 1 =
  N - x + \beta + 1$ (e.g. writing $x - N - \beta$ instead of $x - N - \beta - 1$ in row 4,
  and $-N + x - \beta$ instead of $-N + x - \beta - 1$ in rows 6, 7, 23). Rows 6 and 7 are also
  identical duplicates in the preprint. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2106_15455

open Finset Polynomial Hypergeometric
open scoped Nat

section Definition

variable {K : Type*} [Field K]

/-- The Hahn polynomial $Q_n(x; \alpha, \beta, N) = {}_3F_2(-n, n + \alpha + \beta + 1, -x;
\alpha + 1, -N; 1)$ over `K` (Koekoek–Lesky–Swarttouw `(9.5.1)`). -/
noncomputable def hahnPoly (n : ℕ) (x α β N : K) : K :=
  terminating3F2One n (n + α + β + 1) (-x) (α + 1) (-N)

/-- Definitional expansion of `hahnPoly`. -/
theorem hahnPoly_def (n : ℕ) (x α β N : K) :
    hahnPoly n x α β N = terminating3F2One n (n + α + β + 1) (-x) (α + 1) (-N) := rfl

/-- Explicit finite-sum expansion of `hahnPoly`. -/
theorem hahnPoly_eq_sum (n : ℕ) (x α β N : K) :
    hahnPoly n x α β N =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer K k).eval (-(n : K)) *
          (ascPochhammer K k).eval (n + α + β + 1) *
          (ascPochhammer K k).eval (-x)) /
        ((k.factorial : K) * (ascPochhammer K k).eval (α + 1) *
          (ascPochhammer K k).eval (-N)) :=
  terminating3F2One_eq_sum n (n + α + β + 1) (-x) (α + 1) (-N)

/-- Degree-`0` Hahn polynomial: $Q_0(x; \alpha, \beta, N) = 1$. -/
@[simp, grind =]
theorem hahnPoly_zero (x α β N : K) : hahnPoly 0 x α β N = 1 :=
  terminating3F2One_zero _ _ _ _

/-- Origin evaluation: $Q_n(0; \alpha, \beta, N) = 1$. -/
@[simp, grind =]
theorem hahnPoly_eval_zero (n : ℕ) (α β N : K) : hahnPoly n 0 α β N = 1 := by
  rw [hahnPoly_def, neg_zero, terminating3F2One_def, terminatingGeneralized_def,
    sum_eq_single 0]
  · simp
  · intro k _ hk0
    rw [generalizedCoeff_def, Fin.prod_univ_three]
    simp [hk0]
  · simp

/-- The bundled univariate Hahn polynomial $Q_n(X; \alpha, \beta, N) \in K[X]$. -/
noncomputable def hahnPolynomial (n : ℕ) (α β N : K) : Polynomial K :=
  ∑ k ∈ range (n + 1),
    Polynomial.C (((ascPochhammer K k).eval (-(n : K)) *
        (ascPochhammer K k).eval (n + α + β + 1)) /
      ((k.factorial : K) * (ascPochhammer K k).eval (α + 1) *
        (ascPochhammer K k).eval (-N))) *
    (ascPochhammer K k).comp (-Polynomial.X)

/-- Evaluating `hahnPolynomial n α β N` at `x` yields `hahnPoly n x α β N`. -/
@[simp, grind =]
theorem hahnPolynomial_eval (n : ℕ) (α β N x : K) :
    (hahnPolynomial n α β N).eval x = hahnPoly n x α β N := by
  rw [hahnPolynomial, eval_finsetSum, hahnPoly_eq_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  simp only [eval_mul, eval_C, eval_comp, eval_neg, eval_X, div_mul_eq_mul_div]

/-- The degree of `hahnPolynomial n α β N` is at most `n`. -/
theorem hahnPolynomial_degree_le (n : ℕ) (α β N : K) :
    (hahnPolynomial n α β N).degree ≤ n := by
  rw [hahnPolynomial]
  refine (degree_sum_le (range (n + 1)) _).trans (Finset.sup_le fun k hk ↦ ?_)
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hcomp : ((ascPochhammer K k).comp (-Polynomial.X)).degree ≤ (k : WithBot ℕ) := by
    refine degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
    calc ((ascPochhammer K k).comp (-Polynomial.X)).natDegree
        ≤ (ascPochhammer K k).natDegree * (-Polynomial.X : K[X]).natDegree := natDegree_comp_le
      _ ≤ k * 1 := Nat.mul_le_mul (le_of_eq (ascPochhammer_natDegree (S := K) k))
          (by rw [natDegree_neg, natDegree_X])
      _ = k := Nat.mul_one k
  exact (degree_mul_le _ _).trans
    ((add_le_add degree_C_le hcomp).trans (by simpa using WithBot.coe_le_coe.mpr hkn))

/-- The `natDegree` of `hahnPolynomial n α β N` is at most `n`. -/
theorem hahnPolynomial_natDegree_le (n : ℕ) (α β N : K) :
    (hahnPolynomial n α β N).natDegree ≤ n :=
  natDegree_le_iff_degree_le.mpr (hahnPolynomial_degree_le n α β N)

/-- Discrete orthogonality weight
$w(x; \alpha, \beta, N) = \frac{(\alpha + 1)_x (\beta + 1)_{N - x}}{x!\,(N - x)!}$
for $0 \le x \le N$ (Section 4). -/
noncomputable def hahnWeight (x : ℕ) (α β : K) (N : ℕ) : K :=
  ((ascPochhammer K x).eval (α + 1) * (ascPochhammer K (N - x)).eval (β + 1)) /
    ((x.factorial : K) * ((N - x).factorial : K))

/-- Definitional expansion of `hahnWeight`. -/
theorem hahnWeight_def (x : ℕ) (α β : K) (N : ℕ) :
    hahnWeight x α β N =
      ((ascPochhammer K x).eval (α + 1) * (ascPochhammer K (N - x)).eval (β + 1)) /
        ((x.factorial : K) * ((N - x).factorial : K)) := rfl

/-- Leading-coefficient-to-squared-norm ratio $k_n / h_n$ for Hahn polynomials (Section 4). -/
noncomputable def hahnLeadOverNorm (n : ℕ) (α β : K) (N : ℕ) : K :=
  (-1 : K) ^ n * ((2 * (n : K) + α + β + 1) / (ascPochhammer K n).eval (β + 1)) *
    ((ascPochhammer K n).eval (n + α + β + 1) /
      (ascPochhammer K (N + 1)).eval (n + α + β + 1)) *
    ((N.factorial : K) / (n.factorial : K))

/-- Definitional expansion of `hahnLeadOverNorm`. -/
theorem hahnLeadOverNorm_def (n : ℕ) (α β : K) (N : ℕ) :
    hahnLeadOverNorm n α β N =
      (-1 : K) ^ n * ((2 * (n : K) + α + β + 1) / (ascPochhammer K n).eval (β + 1)) *
        ((ascPochhammer K n).eval (n + α + β + 1) /
          (ascPochhammer K (N + 1)).eval (n + α + β + 1)) *
        ((N.factorial : K) / (n.factorial : K)) := rfl

end Definition

section SwapTransformations

variable {K : Type*} [Field K]

/-- **Appendix B, row 1**: swapping the two non-`-n` upper parameters of $Q_n(x; \alpha, \beta, N)$
gives $Q_n(x; \alpha, \beta, N) = Q_n(-n - \alpha - \beta - 1; \alpha, -x - \alpha - 1 - n, N)$. -/
theorem hahn_transform_1 (n : ℕ) (x α β N : K) :
    hahnPoly n x α β N =
      hahnPoly n (-n - α - β - 1) α (-x - α - 1 - n) N := by
  rw [hahnPoly_def, hahnPoly_def, terminating3F2One_swap_upper]
  congr 1 <;> ring

/-- **Appendix B, row 2**: swapping the two lower parameters of $Q_n(x; \alpha, \beta, N)$ gives
$Q_n(x; \alpha, \beta, N) = Q_n(x; -N - 1, \alpha + \beta + 1 + N, -\alpha - 1)$. -/
theorem hahn_transform_2 (n : ℕ) (x α β N : K) :
    hahnPoly n x α β N =
      hahnPoly n x (-N - 1) (α + β + 1 + N) (-α - 1) := by
  rw [hahnPoly_def, hahnPoly_def, terminating3F2One_swap_lower]
  congr 1 <;> ring

/-- **Appendix B, row 3**: swapping both upper and lower parameters of $Q_n(x; \alpha, \beta, N)$
gives $Q_n(x; \alpha, \beta, N) = Q_n(-n - \alpha - \beta - 1; -N - 1, -x + N - n, -\alpha - 1)$. -/
theorem hahn_transform_3 (n : ℕ) (x α β N : K) :
    hahnPoly n x α β N =
      hahnPoly n (-n - α - β - 1) (-N - 1) (-x + N - n) (-α - 1) := by
  rw [hahn_transform_1, hahn_transform_2]
  congr 1; ring

end SwapTransformations

section AppendixBTransformations

variable {K : Type*} [Field K] [CharZero K]

/-- **Appendix B, row 4** (from Thomae `(A.1)`):
$Q_n(x; \alpha, \beta, N) = \frac{(-n-\beta)_n (-N-n-\alpha-\beta-1)_n}{(\alpha+1)_n (-N)_n}
Q_n(x - N - \beta - 1; \beta, \alpha, -N - \alpha - \beta - 2)$.
Note: the preprint omits the `- 1` shift in $x - N - \beta - 1$. -/
theorem hahn_transform_4 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) *
          (ascPochhammer K n).eval (-N - n - α - β - 1)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (x - N - β - 1) β α (-N - α - β - 2) := by
  rw [hahnPoly_def, hahnPoly_def,
    thomae_A1 n (n + α + β + 1) (-x) (α + 1) (-N) hα hN
      (by simpa only [show (n + α + β + 1) - (α + 1) - (n : K) + 1 = β + 1 by ring] using hβ)
      (by simpa only [show (n + α + β + 1) - (-N) - (n : K) + 1 = N + α + β + 2 by ring]
        using hNαβ)]
  congr 1
  · congr 1
    congr 1 <;> congr 1 <;> ring
  · congr 1 <;> ring

/-- **Appendix B, row 5** (from Thomae `(A.1)` with upper parameter swap):
$Q_n(x; \alpha, \beta, N) = \frac{(-n-\beta)_n (-N-n-\alpha-\beta-1)_n}{(\alpha+1)_n (-N)_n}
Q_n(-n - \alpha - \beta - 1; \beta, N - x - n, -N - \alpha - \beta - 2)$.
Note: the preprint writes $N - x - 1 - n$ due to the omitted `+ 1` shift in `(A.1)`. -/
theorem hahn_transform_5 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) *
          (ascPochhammer K n).eval (-N - n - α - β - 1)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-n - α - β - 1) β (N - x - n) (-N - α - β - 2) := by
  rw [hahn_transform_4 n x α β N hα hN hβ hNαβ, hahn_transform_1]
  congr 2 <;> ring

/-- **Appendix B, row 6** (from Thomae `(A.1)` with lower parameter swap):
$Q_n(x; \alpha, \beta, N) = \frac{(-n-\beta)_n (-N-n-\alpha-\beta-1)_n}{(\alpha+1)_n (-N)_n}
Q_n(-N + x - \beta - 1; N + \alpha + \beta + 1, -N - 1, -\beta - 1)$.
Note: the preprint omits the `- 1` shift in $-N + x - \beta - 1$. -/
theorem hahn_transform_6 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) *
          (ascPochhammer K n).eval (-N - n - α - β - 1)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-N + x - β - 1) (N + α + β + 1) (-N - 1) (-β - 1) := by
  rw [hahn_transform_4 n x α β N hα hN hβ hNαβ, hahn_transform_2]
  congr 2 <;> ring

/-- **Appendix B, row 7** (duplicate of row 6 in the preprint, from Thomae `(A.1)`):
$Q_n(x; \alpha, \beta, N) = \frac{(-n-\beta)_n (-N-n-\alpha-\beta-1)_n}{(\alpha+1)_n (-N)_n}
Q_n(-N + x - \beta - 1; N + \alpha + \beta + 1, -N - 1, -\beta - 1)$. -/
theorem hahn_transform_7 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) *
          (ascPochhammer K n).eval (-N - n - α - β - 1)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-N + x - β - 1) (N + α + β + 1) (-N - 1) (-β - 1) :=
  hahn_transform_6 n x α β N hα hN hβ hNαβ

/-- **Appendix B, row 8** (from Thomae `(A.1)` with both parameter swaps):
$Q_n(x; \alpha, \beta, N) = \frac{(-n-\beta)_n (-N-n-\alpha-\beta-1)_n}{(\alpha+1)_n (-N)_n}
Q_n(-n - \alpha - \beta - 1; N + \alpha + \beta + 1, -n - x - \alpha - 1, -\beta - 1)$.
Note: the preprint writes $-n - x - \alpha - 2$ due to the omitted `+ 1` shift in `(A.1)`. -/
theorem hahn_transform_8 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) *
          (ascPochhammer K n).eval (-N - n - α - β - 1)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-n - α - β - 1) (N + α + β + 1) (-n - x - α - 1) (-β - 1) := by
  rw [hahn_transform_4 n x α β N hα hN hβ hNαβ, hahn_transform_3]
  congr 2 <;> ring

/-- **Appendix B, row 9** (from Thomae `(A.2)`):
$Q_n(x; \alpha, \beta, N) =
\frac{(n + \alpha + \beta + 1)_n (x - n - N - \beta)_n}{(\alpha + 1)_n (-N)_n}
Q_n(N + n + \alpha + \beta + 1; -2n - \alpha - \beta - 1, \alpha, N + n - x + \beta)$. -/
theorem hahn_transform_9 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (n + α + β + 1) *
          (ascPochhammer K n).eval (x - n - N - β)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (N + n + α + β + 1) (-2 * n - α - β - 1) α (N + n - x + β) := by
  rw [hahnPoly_def, hahnPoly_def,
    thomae_A2 n (n + α + β + 1) (-x) (α + 1) (-N) hnαβ hα hN
      (by simpa only [show (α + 1) - (n + α + β + 1) = -n - β by ring] using hβ)
      (by simpa only [show (-N) - (n + α + β + 1) = -N - n - α - β - 1 by ring] using hNαβ)
      (by simpa only [show (α + 1) + (-N) - (n + α + β + 1) - (-x) = x - n - N - β by ring]
        using hx)]
  congr 1
  · congr 1
    congr 1; congr 1; ring
  · congr 1 <;> ring

/-- **Appendix B, row 10** (from Thomae `(A.2)` with upper parameter swap):
$Q_n(x; \alpha, \beta, N) =
\frac{(n + \alpha + \beta + 1)_n (x - n - N - \beta)_n}{(\alpha + 1)_n (-N)_n}
Q_n(n + \beta; -2n - \alpha - \beta - 1, -N - 1, N + n - x + \beta)$. -/
theorem hahn_transform_10 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (n + α + β + 1) *
          (ascPochhammer K n).eval (x - n - N - β)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (n + β) (-2 * n - α - β - 1) (-N - 1) (N + n - x + β) := by
  rw [hahn_transform_9 n x α β N hnαβ hα hN hβ hNαβ hx, hahn_transform_1]
  congr 2 <;> ring

/-- **Appendix B, row 11** (from Thomae `(A.2)` with lower parameter swap):
$Q_n(x; \alpha, \beta, N) =
\frac{(n + \alpha + \beta + 1)_n (x - n - N - \beta)_n}{(\alpha + 1)_n (-N)_n}
Q_n(N + n + \alpha + \beta + 1; x - n - N - \beta - 1, N - n - x, 2n + \alpha + \beta)$. -/
theorem hahn_transform_11 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (n + α + β + 1) *
          (ascPochhammer K n).eval (x - n - N - β)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (N + n + α + β + 1) (x - n - N - β - 1) (N - n - x) (2 * n + α + β) := by
  rw [hahn_transform_9 n x α β N hnαβ hα hN hβ hNαβ hx, hahn_transform_2]
  congr 2 <;> ring

/-- **Appendix B, row 12** (from Thomae `(A.2)` with both parameter swaps):
$Q_n(x; \alpha, \beta, N) =
\frac{(n + \alpha + \beta + 1)_n (x - n - N - \beta)_n}{(\alpha + 1)_n (-N)_n}
Q_n(n + \beta; x - n - N - \beta - 1, -n - x - \alpha - 1, 2n + \alpha + \beta)$. -/
theorem hahn_transform_12 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (n + α + β + 1) *
          (ascPochhammer K n).eval (x - n - N - β)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (n + β) (x - n - N - β - 1) (-n - x - α - 1) (2 * n + α + β) := by
  rw [hahn_transform_9 n x α β N hnαβ hα hN hβ hNαβ hx, hahn_transform_3]
  congr 2 <;> ring

/-- **Appendix B, row 13** (from Thomae `(A.3)`):
$Q_n(x; \alpha, \beta, N) = \frac{(x - n - N - \beta)_n}{(\alpha + 1)_n}
Q_n(N - x; -N - 1, -2n - \alpha - \beta - 1, N + n - x + \beta)$. -/
theorem hahn_transform_13 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (x - n - N - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (N - x) (-N - 1) (-2 * n - α - β - 1) (N + n - x + β) := by
  rw [hahnPoly_def, hahnPoly_def,
    thomae_A3 n (n + α + β + 1) (-x) (α + 1) (-N) hnαβ hα hN
      (by simpa only [show (α + 1) - (n + α + β + 1) = -n - β by ring] using hβ)
      (by simpa only [show (-N) - (n + α + β + 1) = -N - n - α - β - 1 by ring] using hNαβ)
      (by simpa only [show (α + 1) + (-N) - (n + α + β + 1) - (-x) = x - n - N - β by ring]
        using hx)]
  congr 1
  · congr 1
    congr 1; ring
  · congr 1 <;> ring

/-- **Appendix B, row 14** (from Thomae `(A.3)` with upper parameter swap):
$Q_n(x; \alpha, \beta, N) = \frac{(x - n - N - \beta)_n}{(\alpha + 1)_n}
Q_n(N + n + \alpha + \beta + 1; -N - 1, x - n, N + n - x + \beta)$. -/
theorem hahn_transform_14 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (x - n - N - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (N + n + α + β + 1) (-N - 1) (x - n) (N + n - x + β) := by
  rw [hahn_transform_13 n x α β N hnαβ hα hN hβ hNαβ hx, hahn_transform_1]
  congr 2 <;> ring

/-- **Appendix B, row 15** (from Thomae `(A.3)` with lower parameter swap):
$Q_n(x; \alpha, \beta, N) = \frac{(x - n - N - \beta)_n}{(\alpha + 1)_n}
Q_n(N - x; -N - n + x - \beta - 1, -n - x - \alpha - 1, N)$. -/
theorem hahn_transform_15 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (x - n - N - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (N - x) (-N - n + x - β - 1) (-n - x - α - 1) N := by
  rw [hahn_transform_13 n x α β N hnαβ hα hN hβ hNαβ hx, hahn_transform_2]
  congr 2 <;> ring

/-- **Appendix B, row 16** (from Thomae `(A.3)` with both parameter swaps):
$Q_n(x; \alpha, \beta, N) = \frac{(x - n - N - \beta)_n}{(\alpha + 1)_n}
Q_n(N + n + \alpha + \beta + 1; -N - n + x - \beta - 1, \beta, N)$. -/
theorem hahn_transform_16 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (-n - β) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (-N - n - α - β - 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (x - n - N - β) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (x - n - N - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (N + n + α + β + 1) (-N - n + x - β - 1) β N := by
  rw [hahn_transform_13 n x α β N hnαβ hα hN hβ hNαβ hx, hahn_transform_3]
  congr 2 <;> ring

/-- **Appendix B, row 17** (from Thomae `(A.4)`):
$Q_n(x; \alpha, \beta, N) = (-1)^n \frac{(n + \alpha + \beta + 1)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(n - N - 1; -2n - \alpha - \beta - 1, \beta, n - x - 1)$. -/
theorem hahn_transform_17 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (n + α + β + 1) * (ascPochhammer K n).eval (-x)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (n - N - 1) (-2 * n - α - β - 1) β (n - x - 1) := by
  rw [hahnPoly_def, hahnPoly_def,
    thomae_A4 n (n + α + β + 1) (-x) (α + 1) (-N) hnαβ hx hα hN]
  congr 2 <;> ring

/-- **Appendix B, row 18** (from Thomae `(A.4)` with upper parameter swap):
$Q_n(x; \alpha, \beta, N) = (-1)^n \frac{(n + \alpha + \beta + 1)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(n + \alpha; -2n - \alpha - \beta - 1, N + \alpha + \beta + 1, n - x - 1)$. -/
theorem hahn_transform_18 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (n + α + β + 1) * (ascPochhammer K n).eval (-x)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (n + α) (-2 * n - α - β - 1) (N + α + β + 1) (n - x - 1) := by
  rw [hahn_transform_17 n x α β N hnαβ hx hα hN, hahn_transform_1]
  congr 2 <;> ring

/-- **Appendix B, row 19** (from Thomae `(A.4)` with lower parameter swap):
$Q_n(x; \alpha, \beta, N) = (-1)^n \frac{(n + \alpha + \beta + 1)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(-N + n - 1; x - n, -n - x - \alpha - 1, 2n + \alpha + \beta)$. -/
theorem hahn_transform_19 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (n + α + β + 1) * (ascPochhammer K n).eval (-x)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-N + n - 1) (x - n) (-n - x - α - 1) (2 * n + α + β) := by
  rw [hahn_transform_17 n x α β N hnαβ hx hα hN, hahn_transform_2]
  congr 2 <;> ring

/-- **Appendix B, row 20** (from Thomae `(A.4)` with both parameter swaps):
$Q_n(x; \alpha, \beta, N) = (-1)^n \frac{(n + \alpha + \beta + 1)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(n + \alpha; x - n, N - n - x, 2n + \alpha + \beta)$. -/
theorem hahn_transform_20 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (n + α + β + 1) * (ascPochhammer K n).eval (-x)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (n + α) (x - n) (N - n - x) (2 * n + α + β) := by
  rw [hahn_transform_17 n x α β N hnαβ hx hα hN, hahn_transform_3]
  congr 2 <;> ring

/-- **Appendix B, row 21** (from Thomae `(A.5)`):
$Q_n(x; \alpha, \beta, N) =
(-1)^n \frac{(-N - n - \alpha - \beta - 1)_n (x - N)_n}{(\alpha + 1)_n (-N)_n}
Q_n(x - N - \beta - 1; N + \alpha + \beta + 1, -2n - \alpha - \beta - 1, n - N + x - 1)$.
Note: the preprint omits `- 1` in $x - N - \beta - 1$ due to the omitted `+ 1` in `(A.5)`. -/
theorem hahn_transform_21 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0)
    (hNx : (ascPochhammer K n).eval (N - x - n + 1) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (-N - n - α - β - 1) *
            (ascPochhammer K n).eval (x - N)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (x - N - β - 1) (N + α + β + 1) (-2 * n - α - β - 1) (n - N + x - 1) := by
  rw [hahnPoly_def, hahnPoly_def,
    thomae_A5 n (n + α + β + 1) (-x) (α + 1) (-N) hnαβ hα hN
      (by simpa only [show (n + α + β + 1) - (-N) - (n : K) + 1 = N + α + β + 2 by ring]
        using hNαβ)
      (by simpa only [show (-x) - (-N) - (n : K) + 1 = N - x - n + 1 by ring] using hNx)]
  congr 1
  · congr 1
    congr 1
    congr 1 <;> congr 1 <;> ring
  · congr 1 <;> ring

/-- **Appendix B, row 22** (from Thomae `(A.5)` with upper parameter swap):
$Q_n(x; \alpha, \beta, N) =
(-1)^n \frac{(-N - n - \alpha - \beta - 1)_n (x - N)_n}{(\alpha + 1)_n (-N)_n}
Q_n(-N + n - 1; N + \alpha + \beta + 1, -n - x - \alpha - 1, n - N + x - 1)$.
Note: the preprint writes $-n - x - \alpha - 2$ due to the omitted `+ 1` shift in `(A.5)`. -/
theorem hahn_transform_22 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0)
    (hNx : (ascPochhammer K n).eval (N - x - n + 1) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (-N - n - α - β - 1) *
            (ascPochhammer K n).eval (x - N)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-N + n - 1) (N + α + β + 1) (-n - x - α - 1) (n - N + x - 1) := by
  rw [hahn_transform_21 n x α β N hnαβ hα hN hNαβ hNx, hahn_transform_1]
  congr 2 <;> ring

/-- **Appendix B, row 23** (from Thomae `(A.5)` with lower parameter swap):
$Q_n(x; \alpha, \beta, N) =
(-1)^n \frac{(-N - n - \alpha - \beta - 1)_n (x - N)_n}{(\alpha + 1)_n (-N)_n}
Q_n(-N + x - \beta - 1; N - n - x, x - n, -N - \alpha - \beta - 2)$.
Note: the preprint omits the `- 1` shift in $-N + x - \beta - 1$. -/
theorem hahn_transform_23 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0)
    (hNx : (ascPochhammer K n).eval (N - x - n + 1) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (-N - n - α - β - 1) *
            (ascPochhammer K n).eval (x - N)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-N + x - β - 1) (N - n - x) (x - n) (-N - α - β - 2) := by
  rw [hahn_transform_21 n x α β N hnαβ hα hN hNαβ hNx, hahn_transform_2]
  congr 2 <;> ring

/-- **Appendix B, row 24** (from Thomae `(A.5)` with both parameter swaps):
$Q_n(x; \alpha, \beta, N) =
(-1)^n \frac{(-N - n - \alpha - \beta - 1)_n (x - N)_n}{(\alpha + 1)_n (-N)_n}
Q_n(-N + n - 1; N - n - x, \beta, -N - \alpha - \beta - 2)$.
Note: the preprint writes $\beta - 1$ instead of $\beta$ due to the omitted `+ 1` in `(A.5)`. -/
theorem hahn_transform_24 (n : ℕ) (x α β N : K)
    (hnαβ : (ascPochhammer K n).eval (n + α + β + 1) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hNαβ : (ascPochhammer K n).eval (N + α + β + 2) ≠ 0)
    (hNx : (ascPochhammer K n).eval (N - x - n + 1) ≠ 0) :
    hahnPoly n x α β N =
      (-1 : K) ^ n *
        (((ascPochhammer K n).eval (-N - n - α - β - 1) *
            (ascPochhammer K n).eval (x - N)) /
          ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (-N + n - 1) (N - n - x) β (-N - α - β - 2) := by
  rw [hahn_transform_21 n x α β N hnαβ hα hN hNαβ hNx, hahn_transform_3]
  congr 2 <;> ring

/-- **Appendix B, row 25** (from Sheppard's transformation `(A.6)`):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n}{(\alpha + 1)_n}
Q_n(N - x; -N - 1, \alpha + \beta + 1 + N, -\beta - 1)$. -/
theorem hahn_transform_25 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (-n - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (N - x) (-N - 1) (α + β + 1 + N) (-β - 1) := by
  rw [hahnPoly_def, hahnPoly_def,
    thomae_A6 n (n + α + β + 1) (-x) (α + 1) (-N) hα hN
      (by simpa only [show (n + α + β + 1) - (α + 1) - (n : K) + 1 = β + 1 by ring] using hβ)]
  congr 1
  · congr 1
    congr 1; ring
  · congr 1 <;> ring

/-- **Appendix B, row 26** (from Sheppard's transformation `(A.6)` with upper parameter swap):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n}{(\alpha + 1)_n}
Q_n(-n - \alpha - \beta - 1; -N - 1, x - n, -\beta - 1)$. -/
theorem hahn_transform_26 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (-n - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (-n - α - β - 1) (-N - 1) (x - n) (-β - 1) := by
  rw [hahn_transform_25 n x α β N hα hN hβ, hahn_transform_1]
  congr 2 <;> ring

/-- **Appendix B, row 27** (from Sheppard's transformation `(A.6)` with lower parameter swap;
classical Hahn reflection symmetry):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n}{(\alpha + 1)_n} Q_n(N - x; \beta, \alpha, N)$. -/
theorem hahn_transform_27 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (-n - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (N - x) β α N := by
  rw [hahn_transform_25 n x α β N hα hN hβ, hahn_transform_2]
  congr 2 <;> ring

/-- **Appendix B, row 28** (from Sheppard's transformation `(A.6)` with both parameter swaps):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n}{(\alpha + 1)_n}
Q_n(-n - \alpha - \beta - 1; \beta, x - n - N - \beta - 1, N)$. -/
theorem hahn_transform_28 (n : ℕ) (x α β N : K)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      ((ascPochhammer K n).eval (-n - β) / (ascPochhammer K n).eval (α + 1)) *
      hahnPoly n (-n - α - β - 1) β (x - n - N - β - 1) N := by
  rw [hahn_transform_25 n x α β N hα hN hβ, hahn_transform_3]
  congr 2 <;> ring

/-- **Appendix B, row 29** (from Thomae `(A.7)`):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(n + \alpha; x - n, -N - 1, -\beta - 1)$. -/
theorem hahn_transform_29 (n : ℕ) (x α β N : K)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) * (ascPochhammer K n).eval (-x)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (n + α) (x - n) (-N - 1) (-β - 1) := by
  rw [hahnPoly_def, hahnPoly_def,
    thomae_A7 n (n + α + β + 1) (-x) (α + 1) (-N) hx hα hN
      (by simpa only [show (n + α + β + 1) - (α + 1) - (n : K) + 1 = β + 1 by ring] using hβ)]
  congr 1
  · congr 1
    congr 1
    congr 1; ring
  · congr 1 <;> ring

/-- **Appendix B, row 30** (from Thomae `(A.7)` with upper parameter swap):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(N - x; x - n, -n - x - \alpha - 1, -\beta - 1)$. -/
theorem hahn_transform_30 (n : ℕ) (x α β N : K)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) * (ascPochhammer K n).eval (-x)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (N - x) (x - n) (-n - x - α - 1) (-β - 1) := by
  rw [hahn_transform_29 n x α β N hx hα hN hβ, hahn_transform_1]
  congr 2 <;> ring

/-- **Appendix B, row 31** (from Thomae `(A.7)` with lower parameter swap):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(n + \alpha; \beta, x - n - N - \beta - 1, n - x - 1)$. -/
theorem hahn_transform_31 (n : ℕ) (x α β N : K)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) * (ascPochhammer K n).eval (-x)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (n + α) β (x - n - N - β - 1) (n - x - 1) := by
  rw [hahn_transform_29 n x α β N hx hα hN hβ, hahn_transform_2]
  congr 2 <;> ring

/-- **Appendix B, row 32** (from Thomae `(A.7)` with both parameter swaps):
$Q_n(x; \alpha, \beta, N) = \frac{(-n - \beta)_n (-x)_n}{(\alpha + 1)_n (-N)_n}
Q_n(N - x; \beta, -2n - \alpha - \beta - 1, n - x - 1)$. -/
theorem hahn_transform_32 (n : ℕ) (x α β N : K)
    (hx : (ascPochhammer K n).eval (-x) ≠ 0)
    (hα : (ascPochhammer K n).eval (α + 1) ≠ 0)
    (hN : (ascPochhammer K n).eval (-N) ≠ 0)
    (hβ : (ascPochhammer K n).eval (β + 1) ≠ 0) :
    hahnPoly n x α β N =
      (((ascPochhammer K n).eval (-n - β) * (ascPochhammer K n).eval (-x)) /
        ((ascPochhammer K n).eval (α + 1) * (ascPochhammer K n).eval (-N))) *
      hahnPoly n (N - x) β (-2 * n - α - β - 1) (n - x - 1) := by
  rw [hahn_transform_29 n x α β N hx hα hN hβ, hahn_transform_3]
  congr 2 <;> ring

end AppendixBTransformations

end Papers.arxiv_2106_15455
